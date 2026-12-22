module

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Submodule.DirectSum

import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.Central
import TauCeti.Algebra.Lie.Whitehead

/-!
# $\delta$-Derivations of Lie Algebras with Values in Modules

This module develops the general theory of $\delta$-derivations of a Lie algebra $L$ with values
in an $L$-module $V$ over an arbitrary commutative ring $R$:

1. **Module-valued $\delta$-derivations**: `LieModule.IsDeltaDerivation`
   (`D ⁅x, y⁆ = δ • (⁅x, D y⁆ - ⁅y, D x⁆)`) and the $R$-submodule
   `LieModule.deltaDerivationSubmodule R L V δ`, bridged to `LieAlgebra.IsDeltaDerivation` when
   $V = L$ and to Mathlib's `LieDerivation R L V` at $\delta = 1$.
2. **Inner derivations and Whitehead's first lemma**: `LieModule.innerDeltaDerivation`, the map
   `LieModule.innerDeltaDerivationMap` with kernel `(LieModule.maxTrivSubmodule R L V).toSubmodule`,
   and over a characteristic-zero field with `[LieAlgebra.IsKilling K L]` and
   `[FiniteDimensional K V]`, surjectivity (`LieModule.exists_eq_inner_of_isDeltaDerivation_one`)
   and linear equivalences `LieModule.innerDeltaDerivationEquivQuot` and
   `LieModule.innerDeltaDerivationEquiv`.
3. **Vanishing on perfect Lie algebras**: vanishing of $0$-derivations, of $\delta$-derivations
   into trivial modules, and of maps simultaneously a $\delta$-derivation and a $1$-derivation when
   $\delta - 1$ is a unit.
4. **Functoriality, transport, and target decompositions**: postcomposition by a `LieModuleHom`,
   joint transport along Lie algebra and equivariant module equivalences, and decompositions across
   arbitrary products (`∀ i, V i`), finite external direct sums (`⨁ i, V i`), finite internal direct
   sums of Lie submodules, and binary products (`V × W`).
5. **Half-derivations and simple/irreducible rigidity**: relation between $L$-module homomorphisms
   $L \to V$ and $\delta$-derivations with $2\delta = 1$, and isomorphism with the adjoint module
   when $L$ is simple and $V$ is irreducible.
6. **Abelian Lie algebras acting semisimply**: for an abelian Lie algebra $H$ over a field $K$ and
   $\delta \neq 0$, exactness on any nonzero weight space (in particular on any one-dimensional
   weight space), and the decomposition $D(x) = \varphi(x) + [x, v]$ with
   $\varphi(x) \in V^H$ whenever $V$ is finite-dimensional and spanned by honest weight spaces
   (including every finite-dimensional semisimple $H$-module over an algebraically closed field).

## Main declarations

* `LieModule.IsDeltaDerivation`, `LieModule.isDeltaDerivation_iff`,
  `LieModule.isDeltaDerivation_iff_neg_add`, `LieModule.IsDeltaDerivation.map_lie`,
  `LieModule.IsDeltaDerivation.map_lie_eq_neg_add`, `LieModule.isDeltaDerivation_zero`,
  `LieModule.IsDeltaDerivation.add`, `LieModule.IsDeltaDerivation.neg`,
  `LieModule.IsDeltaDerivation.sub`, `LieModule.IsDeltaDerivation.smul`,
  `LieModule.deltaDerivationSubmodule`, `LieModule.deltaDerivationSubmodule_def`,
  `LieModule.mem_deltaDerivationSubmodule_iff`.
* `LieModule.isDeltaDerivation_self_iff_lieAlgebra`, `LieModule.deltaDerivationSubmoduleSelfEquiv`.
* `LieModule.IsDeltaDerivation.toLieDerivation`, `LieModule.isDeltaDerivation_one_of_lieDerivation`,
  `LieModule.isDeltaDerivation_one_iff_exists_lieDerivation`,
  `LieModule.deltaDerivationSubmoduleOneEquiv`, `LieModule.innerDeltaDerivation`,
  `LieModule.isDeltaDerivation_one_innerDeltaDerivation`, `LieModule.innerDeltaDerivationMap`,
  `LieModule.ker_innerDeltaDerivationMap`, `LieModule.exists_eq_inner_of_isDeltaDerivation_one`,
  `LieModule.surjective_innerDeltaDerivationMap`, `LieModule.innerDeltaDerivationEquivQuot`,
  `LieModule.innerDeltaDerivationEquiv`.
* `LieModule.IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top`,
  `LieModule.IsDeltaDerivation.eq_zero_of_isTrivial_of_derivedSeries_eq_top`,
  `LieModule.IsDeltaDerivation.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one`,
  `LieModule.IsDeltaDerivation.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one_of_ne`.
* `LieModule.IsDeltaDerivation.comp_lieModuleHom`, `LieModule.deltaDerivationSubmoduleMapRange`,
  `LieModule.deltaDerivationSubmoduleCongrRight`, `LieModule.IsDeltaDerivation.transport`,
  `LieModule.deltaDerivationSubmoduleCongr`.
* `LieModule.instLieRingModulePi`, `LieModule.instLieModulePi`, `LieModule.pi_lie_apply`,
  `LieModule.deltaDerivationSubmodulePiEquiv`, `LieModule.deltaDerivationSubmoduleDirectSumEquiv`,
  `LieModule.deltaDerivationSubmoduleIsInternalEquiv`,
  `LieModule.deltaDerivationSubmoduleProdEquiv`.
* `LieModule.isDeltaDerivation_of_two_mul_eq_one_of_map_lie_eq`,
  `LieModule.bijective_of_map_lie_eq_of_ne_zero`,
  `LieModule.nonempty_lieModuleEquiv_adjoint_of_map_lie_eq`,
  `LieModule.IsDeltaDerivation.map_lie_eq_of_two_mul_eq_one_of_lie_add_eq_zero`,
  `LieModule.IsDeltaDerivation.map_lie_eq_iff_lie_add_eq_zero_of_two_mul_eq_one`.
* `LieModule.IsDeltaDerivation.lie_apply_comm_of_isLieAbelian`,
  `LieModule.isDeltaDerivation_iff_one_of_isLieAbelian`,
  `LieModule.IsDeltaDerivation.exists_eq_inner_of_mem_weightSpace_of_isLieAbelian`,
  `LieModule.IsDeltaDerivation.exists_eq_inner_smul_of_mem_span_singleton_of_isLieAbelian`,
  `LieModule.IsDeltaDerivation.exists_add_inner_of_iSup_weightSpace_eq_top`,
  `LieModule.iSup_weightSpace_eq_top_of_isLieAbelian_of_isIrreducible_iSup`,
  `LieModule.iSup_weightSpace_eq_top_of_isLieAbelian_of_complementedLattice`,
  `LieModule.IsDeltaDerivation.exists_add_inner_of_isLieAbelian_of_isInternal_isIrreducible`,
  `LieModule.IsDeltaDerivation.exists_add_inner_of_isLieAbelian_of_complementedLattice`.

## References

* Arezoo Zohrabi, Pasha Zusmanovich, *A $\delta$-first Whitehead Lemma*, arXiv:2211.06645 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

namespace LieModule

/-! ### 1. Module-valued $\delta$-derivations -/

section Basic

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- An `R`-linear map `D : L →ₗ[R] V` from a Lie `R`-algebra `L` to an `L`-module `V` is a
*`δ`-derivation* (for `δ : R`) if `D ⁅x, y⁆ = δ • (⁅x, D y⁆ - ⁅y, D x⁆)` for all `x, y : L`. -/
def IsDeltaDerivation (δ : R) (D : L →ₗ[R] V) : Prop :=
  ∀ x y : L, D ⁅x, y⁆ = δ • (⁅x, D y⁆ - ⁅y, D x⁆)

/-- Characterization of `LieModule.IsDeltaDerivation`. -/
@[simp, grind =]
theorem isDeltaDerivation_iff {δ : R} {D : L →ₗ[R] V} :
    IsDeltaDerivation δ D ↔ ∀ x y : L, D ⁅x, y⁆ = δ • (⁅x, D y⁆ - ⁅y, D x⁆) := Iff.rfl

/-- Equivalent expanded form of `LieModule.IsDeltaDerivation`:
`D ⁅x, y⁆ = -(δ • ⁅y, D x⁆) + δ • ⁅x, D y⁆`. -/
theorem isDeltaDerivation_iff_neg_add {δ : R} {D : L →ₗ[R] V} :
    IsDeltaDerivation δ D ↔ ∀ x y : L, D ⁅x, y⁆ = -(δ • ⁅y, D x⁆) + δ • ⁅x, D y⁆ := by
  refine forall₂_congr fun x y ↦ ?_
  rw [smul_sub, sub_eq_neg_add]

/-- Apply a module-valued `δ`-derivation to a Lie bracket. -/
theorem IsDeltaDerivation.map_lie {δ : R} {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D)
    (x y : L) : D ⁅x, y⁆ = δ • (⁅x, D y⁆ - ⁅y, D x⁆) := hD x y

/-- Expanded form of applying a module-valued `δ`-derivation to a Lie bracket. -/
theorem IsDeltaDerivation.map_lie_eq_neg_add {δ : R} {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D)
    (x y : L) : D ⁅x, y⁆ = -(δ • ⁅y, D x⁆) + δ • ⁅x, D y⁆ :=
  isDeltaDerivation_iff_neg_add.mp hD x y

/-- The zero linear map is a `δ`-derivation for every `δ : R`. -/
theorem isDeltaDerivation_zero (δ : R) : IsDeltaDerivation δ (0 : L →ₗ[R] V) :=
  fun _ _ ↦ by simp

/-- The sum of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.add {δ : R} {D₁ D₂ : L →ₗ[R] V}
    (hD₁ : IsDeltaDerivation δ D₁) (hD₂ : IsDeltaDerivation δ D₂) :
    IsDeltaDerivation δ (D₁ + D₂) := fun x y ↦ by
  simp only [LinearMap.add_apply, hD₁ x y, hD₂ x y, lie_add, ← smul_add]
  congr 1
  abel

/-- The negation of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.neg {δ : R} {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D) :
    IsDeltaDerivation δ (-D) := fun x y ↦ by
  simp only [LinearMap.neg_apply, hD x y, lie_neg, ← smul_neg]
  congr 1
  abel

/-- The difference of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.sub {δ : R} {D₁ D₂ : L →ₗ[R] V}
    (hD₁ : IsDeltaDerivation δ D₁) (hD₂ : IsDeltaDerivation δ D₂) :
    IsDeltaDerivation δ (D₁ - D₂) := fun x y ↦ by
  simp only [LinearMap.sub_apply, hD₁ x y, hD₂ x y, lie_sub, ← smul_sub]
  congr 1
  abel

variable [LieModule R L V]

/-- A scalar multiple of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.smul {δ : R} (r : R) {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D) :
    IsDeltaDerivation δ (r • D) := fun x y ↦ by
  simp only [LinearMap.smul_apply, hD x y, lie_smul, ← smul_sub, smul_comm r δ]

variable (R L V) in
/-- The `R`-submodule of all `δ`-derivations from a Lie `R`-algebra `L` into an `L`-module `V`. -/
def deltaDerivationSubmodule (δ : R) : Submodule R (L →ₗ[R] V) where
  carrier := {D | IsDeltaDerivation δ D}
  zero_mem' := isDeltaDerivation_zero δ
  add_mem' hD₁ hD₂ := hD₁.add hD₂
  smul_mem' r _ hD := hD.smul r

variable (R L V) in
/-- Carrier set definition of `LieModule.deltaDerivationSubmodule`. -/
theorem deltaDerivationSubmodule_def (δ : R) :
    (deltaDerivationSubmodule R L V δ : Set (L →ₗ[R] V)) = {D | IsDeltaDerivation δ D} := rfl

/-- Membership characterization for `LieModule.deltaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_deltaDerivationSubmodule_iff {δ : R} {D : L →ₗ[R] V} :
    D ∈ deltaDerivationSubmodule R L V δ ↔ IsDeltaDerivation δ D := Iff.rfl

end Basic

/-! ### 2. Bridge to `LieAlgebra.IsDeltaDerivation` -/

section SelfBridge

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For the adjoint module `V = L`, module-valued `δ`-derivations coincide with
`LieAlgebra.IsDeltaDerivation`. -/
theorem isDeltaDerivation_self_iff_lieAlgebra {δ : R} {D : L →ₗ[R] L} :
    LieModule.IsDeltaDerivation δ D ↔ LieAlgebra.IsDeltaDerivation δ D := by
  refine forall₂_congr fun x y ↦ ?_
  have h : ⁅x, D y⁆ - ⁅y, D x⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
    rw [sub_eq_add_neg, lie_skew, add_comm]
  rw [h]

variable (R L) in
/-- The linear equivalence identifying `LieModule.deltaDerivationSubmodule R L L δ` with
`LieAlgebra.deltaDerivationSubmodule R L δ`. -/
def deltaDerivationSubmoduleSelfEquiv (δ : R) :
    LieModule.deltaDerivationSubmodule R L L δ ≃ₗ[R]
      LieAlgebra.deltaDerivationSubmodule R L δ where
  toFun D := ⟨D.val, isDeltaDerivation_self_iff_lieAlgebra.mp D.property⟩
  invFun D := ⟨D.val, isDeltaDerivation_self_iff_lieAlgebra.mpr D.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleSelfEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleSelfEquiv_apply (δ : R)
    (D : LieModule.deltaDerivationSubmodule R L L δ) (x : L) :
    (deltaDerivationSubmoduleSelfEquiv R L δ D : L →ₗ[R] L) x = D.val x := rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmoduleSelfEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleSelfEquiv_symm_apply (δ : R)
    (D : LieAlgebra.deltaDerivationSubmodule R L δ) (x : L) :
    ((deltaDerivationSubmoduleSelfEquiv R L δ).symm D : L →ₗ[R] L) x = D.val x := rfl

end SelfBridge

/-! ### 3. Bridge to `LieDerivation R L V` and Whitehead's first lemma -/

section OneBridge

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Package a module-valued `1`-derivation as a Mathlib `LieDerivation R L V`. -/
def IsDeltaDerivation.toLieDerivation {D : L →ₗ[R] V} (hD : IsDeltaDerivation (1 : R) D) :
    LieDerivation R L V where
  toLinearMap := D
  leibniz' x y := by simpa using hD x y

/-- Pointwise evaluation of `LieModule.IsDeltaDerivation.toLieDerivation`. -/
@[simp, grind =]
theorem IsDeltaDerivation.toLieDerivation_apply {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation (1 : R) D) (x : L) :
    hD.toLieDerivation x = D x := rfl

/-- Coercing `LieModule.IsDeltaDerivation.toLieDerivation` back to `L →ₗ[R] V` recovers `D`. -/
@[simp]
theorem IsDeltaDerivation.coe_toLieDerivation {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation (1 : R) D) :
    (hD.toLieDerivation : L →ₗ[R] V) = D := rfl

/-- Every Mathlib `LieDerivation R L V` has an underlying `1`-derivation. -/
theorem isDeltaDerivation_one_of_lieDerivation (D : LieDerivation R L V) :
    IsDeltaDerivation (1 : R) (D : L →ₗ[R] V) := fun x y ↦ by
  rw [one_smul]
  exact D.apply_lie_eq_sub x y

/-- A linear map `L →ₗ[R] V` is a `1`-derivation if and only if it is the underlying linear map of
a Mathlib `LieDerivation R L V`. -/
theorem isDeltaDerivation_one_iff_exists_lieDerivation {D : L →ₗ[R] V} :
    IsDeltaDerivation (1 : R) D ↔ ∃ D' : LieDerivation R L V, (D' : L →ₗ[R] V) = D :=
  ⟨fun h ↦ ⟨h.toLieDerivation, rfl⟩,
    fun ⟨D', hD'⟩ ↦ hD' ▸ isDeltaDerivation_one_of_lieDerivation D'⟩

variable (R L V) in
/-- The canonical `R`-linear equivalence between `1`-derivations `L → V` and Mathlib's
`LieDerivation R L V`. -/
def deltaDerivationSubmoduleOneEquiv :
    deltaDerivationSubmodule R L V (1 : R) ≃ₗ[R] LieDerivation R L V where
  toFun D := D.property.toLieDerivation
  invFun D := ⟨(D : L →ₗ[R] V), isDeltaDerivation_one_of_lieDerivation D⟩
  map_add' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_smul' _ _ := LieDerivation.ext fun _ ↦ rfl
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := LieDerivation.ext fun _ ↦ rfl

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleOneEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleOneEquiv_apply (D : deltaDerivationSubmodule R L V (1 : R))
    (x : L) :
    deltaDerivationSubmoduleOneEquiv R L V D x = D.val x := rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmoduleOneEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleOneEquiv_symm_apply (D : LieDerivation R L V) (x : L) :
    ((deltaDerivationSubmoduleOneEquiv R L V).symm D : L →ₗ[R] V) x = D x := rfl

variable (R L) in
/-- The inner derivation `x ↦ ⁅x, v⁆` associated with a vector `v : V`. -/
def innerDeltaDerivation (v : V) : L →ₗ[R] V :=
  (LieModule.toEnd R L V).flip v

/-- Pointwise evaluation of `LieModule.innerDeltaDerivation`. -/
@[simp, grind =]
theorem innerDeltaDerivation_apply (v : V) (x : L) :
    innerDeltaDerivation R L v x = ⁅x, v⁆ := rfl

/-- Every inner derivation `x ↦ ⁅x, v⁆` is a `1`-derivation. -/
theorem isDeltaDerivation_one_innerDeltaDerivation (v : V) :
    IsDeltaDerivation (1 : R) (innerDeltaDerivation R L v) := fun x y ↦ by
  rw [one_smul, innerDeltaDerivation_apply, innerDeltaDerivation_apply, innerDeltaDerivation_apply,
    lie_lie]

variable (R L V) in
/-- The `R`-linear map sending `v : V` to the inner `1`-derivation `x ↦ ⁅x, v⁆`. -/
def innerDeltaDerivationMap : V →ₗ[R] deltaDerivationSubmodule R L V (1 : R) where
  toFun v := ⟨innerDeltaDerivation R L v, isDeltaDerivation_one_innerDeltaDerivation v⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)

/-- Pointwise evaluation of `LieModule.innerDeltaDerivationMap`. -/
@[simp, grind =]
theorem innerDeltaDerivationMap_apply (v : V) (x : L) :
    (innerDeltaDerivationMap R L V v : L →ₗ[R] V) x = ⁅x, v⁆ := rfl

variable (R L V) in
/-- The kernel of `LieModule.innerDeltaDerivationMap` is the maximal trivial submodule
`LieModule.maxTrivSubmodule R L V`. -/
theorem ker_innerDeltaDerivationMap :
    LinearMap.ker (innerDeltaDerivationMap R L V) =
      (LieModule.maxTrivSubmodule R L V).toSubmodule := by
  ext v
  simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, LinearMap.ext_iff,
    LinearMap.zero_apply, innerDeltaDerivationMap_apply, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule]

end OneBridge

section Whitehead

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
  [LieModule K L V] [FiniteDimensional K V]

/-- By Whitehead's first lemma, over a characteristic-zero field every `1`-derivation from a
Killing Lie algebra into a finite-dimensional module is inner. -/
theorem exists_eq_inner_of_isDeltaDerivation_one {D : L →ₗ[K] V}
    (hD : IsDeltaDerivation (1 : K) D) :
    ∃ v : V, D = innerDeltaDerivation K L v := by
  obtain ⟨v, hv⟩ := LieDerivation.IsKilling.exists_eq_inner hD.toLieDerivation
  refine ⟨v, LinearMap.ext fun x ↦ ?_⟩
  have hx := LieDerivation.congr_fun hv x
  simpa using hx.symm

variable (K L V) in
/-- Over a characteristic-zero field, `LieModule.innerDeltaDerivationMap` is surjective for every
finite-dimensional module over a Killing Lie algebra. -/
theorem surjective_innerDeltaDerivationMap :
    Function.Surjective (innerDeltaDerivationMap K L V) := fun D ↦ by
  obtain ⟨v, hv⟩ := exists_eq_inner_of_isDeltaDerivation_one D.property
  exact ⟨v, Subtype.ext hv.symm⟩

variable (K L V) in
/-- Over a characteristic-zero field, for a Killing Lie algebra `L` and finite-dimensional
`L`-module `V`, the quotient `V ⧸ V^L` is linearly equivalent to `1`-derivations `L → V`. -/
noncomputable def innerDeltaDerivationEquivQuot :
    (V ⧸ (LieModule.maxTrivSubmodule K L V).toSubmodule) ≃ₗ[K]
      deltaDerivationSubmodule K L V (1 : K) :=
  (Submodule.quotEquivOfEq _ _ (ker_innerDeltaDerivationMap K L V).symm).trans
    ((innerDeltaDerivationMap K L V).quotKerEquivOfSurjective
      (surjective_innerDeltaDerivationMap K L V))

/-- Evaluation of `LieModule.innerDeltaDerivationEquivQuot` on a quotient coset. -/
@[simp]
theorem innerDeltaDerivationEquivQuot_mk (v : V) :
    innerDeltaDerivationEquivQuot K L V (Submodule.Quotient.mk v) =
      innerDeltaDerivationMap K L V v := rfl

variable (K L V) in
/-- When `V` has no nonzero `L`-invariants (`maxTrivSubmodule K L V = ⊥`), the inner derivation map
is a linear equivalence `V ≃ₗ[K] deltaDerivationSubmodule K L V 1`. -/
noncomputable def innerDeltaDerivationEquiv (h : LieModule.maxTrivSubmodule K L V = ⊥) :
    V ≃ₗ[K] deltaDerivationSubmodule K L V (1 : K) :=
  LinearEquiv.ofBijective (innerDeltaDerivationMap K L V)
    ⟨LinearMap.ker_eq_bot.mp (by rw [ker_innerDeltaDerivationMap, h]; rfl),
      surjective_innerDeltaDerivationMap K L V⟩

/-- Evaluation of `LieModule.innerDeltaDerivationEquiv`. -/
@[simp]
theorem innerDeltaDerivationEquiv_apply (h : LieModule.maxTrivSubmodule K L V = ⊥) (v : V) :
    innerDeltaDerivationEquiv K L V h v = innerDeltaDerivationMap K L V v := rfl

end Whitehead

/-! ### 4. Vanishing on perfect Lie algebras -/

section PerfectVanishing

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- On a perfect Lie algebra (`derivedSeries R L 1 = ⊤`), every `0`-derivation into any module
vanishes. -/
theorem IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top
    (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation (0 : R) D) : D = 0 := by
  have hker : (LieAlgebra.derivedSeries R L 1).toSubmodule ≤ LinearMap.ker D := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    simpa [LinearMap.mem_ker] using hD x y
  rw [hperf, LieSubmodule.top_toSubmodule, top_le_iff] at hker
  exact LinearMap.ker_eq_top.mp hker

/-- On a perfect Lie algebra (`derivedSeries R L 1 = ⊤`), every `δ`-derivation into a trivial
module vanishes for every `δ : R`. -/
theorem IsDeltaDerivation.eq_zero_of_isTrivial_of_derivedSeries_eq_top
    [LieModule.IsTrivial L V] (hperf : LieAlgebra.derivedSeries R L 1 = ⊤)
    {δ : R} {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D) : D = 0 := by
  refine IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top hperf fun x y ↦ ?_
  rw [hD x y, trivial_lie_zero, trivial_lie_zero, sub_self, smul_zero, zero_smul]

/-- On a perfect Lie algebra (`derivedSeries R L 1 = ⊤`), a linear map that is simultaneously a
`δ`-derivation and a `1`-derivation vanishes whenever `δ - 1` is a unit. -/
theorem IsDeltaDerivation.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one
    (hperf : LieAlgebra.derivedSeries R L 1 = ⊤) {δ : R} (hδ : IsUnit (δ - 1))
    {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D) (hD1 : IsDeltaDerivation (1 : R) D) :
    D = 0 := by
  refine IsDeltaDerivation.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top hperf fun x y ↦ ?_
  rw [zero_smul]
  have h1 : D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ := by simpa using hD1 x y
  have hsub : (δ - 1) • D ⁅x, y⁆ = 0 := by
    rw [sub_smul, one_smul, h1, ← hD x y, ← h1, sub_self]
  obtain ⟨u, hu⟩ := hδ
  rw [← hu] at hsub
  have hmul := congrArg (fun v : V ↦ (u⁻¹ : Rˣ) • v) hsub
  simpa [Units.smul_def, smul_smul] using hmul

end PerfectVanishing

/-- Over a field `K`, on a perfect Lie algebra (`derivedSeries K L 1 = ⊤`), a linear map that is
simultaneously a `δ`-derivation and a `1`-derivation with `δ ≠ 1` vanishes. -/
theorem IsDeltaDerivation.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one_of_ne
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V]
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤) {δ : K} (hδ : δ ≠ 1)
    {D : L →ₗ[K] V} (hD : IsDeltaDerivation δ D) (hD1 : IsDeltaDerivation (1 : K) D) :
    D = 0 :=
  hD.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one hperf
    (sub_ne_zero.mpr hδ).isUnit hD1

/-! ### 5. Functoriality and transport -/

section Functoriality

variable {R L L' V W V' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]
  [AddCommGroup W] [Module R W] [LieRingModule L W]

/-- Postcomposing a `δ`-derivation with a morphism of Lie modules yields a `δ`-derivation. -/
theorem IsDeltaDerivation.comp_lieModuleHom {δ : R} {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation δ D) (f : V →ₗ⁅R,L⁆ W) :
    IsDeltaDerivation δ ((f : V →ₗ[R] W).comp D) := fun x y ↦ by
  simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hD x y, map_smul, map_sub,
    f.map_lie]

/-- Postcomposition by a morphism of Lie modules induces an `R`-linear map on `δ`-derivation
submodules. -/
def deltaDerivationSubmoduleMapRange [LieModule R L V] [LieModule R L W]
    (f : V →ₗ⁅R,L⁆ W) (δ : R) :
    deltaDerivationSubmodule R L V δ →ₗ[R] deltaDerivationSubmodule R L W δ where
  toFun D := ⟨(f : V →ₗ[R] W).comp D.val, D.property.comp_lieModuleHom f⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ map_smul f _ _)

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleMapRange`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleMapRange_apply [LieModule R L V] [LieModule R L W]
    (f : V →ₗ⁅R,L⁆ W) (δ : R) (D : deltaDerivationSubmodule R L V δ) (x : L) :
    (deltaDerivationSubmoduleMapRange f δ D : L →ₗ[R] W) x = f (D.val x) := rfl

/-- An equivalence of Lie modules induces an `R`-linear equivalence on `δ`-derivation
submodules. -/
def deltaDerivationSubmoduleCongrRight [LieModule R L V] [LieModule R L W]
    (e : V ≃ₗ⁅R,L⁆ W) (δ : R) :
    deltaDerivationSubmodule R L V δ ≃ₗ[R] deltaDerivationSubmodule R L W δ where
  toFun := deltaDerivationSubmoduleMapRange (e : V →ₗ⁅R,L⁆ W) δ
  invFun := deltaDerivationSubmoduleMapRange (e.symm : W →ₗ⁅R,L⁆ V) δ
  map_add' := map_add (deltaDerivationSubmoduleMapRange (e : V →ₗ⁅R,L⁆ W) δ)
  map_smul' := map_smul (deltaDerivationSubmoduleMapRange (e : V →ₗ⁅R,L⁆ W) δ)
  left_inv D := Subtype.ext (LinearMap.ext fun x ↦ e.symm_apply_apply (D.val x))
  right_inv D := Subtype.ext (LinearMap.ext fun x ↦ e.apply_symm_apply (D.val x))

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleCongrRight`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleCongrRight_apply [LieModule R L V] [LieModule R L W]
    (e : V ≃ₗ⁅R,L⁆ W) (δ : R) (D : deltaDerivationSubmodule R L V δ) (x : L) :
    (deltaDerivationSubmoduleCongrRight e δ D : L →ₗ[R] W) x = e (D.val x) := rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmoduleCongrRight`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleCongrRight_symm_apply [LieModule R L V] [LieModule R L W]
    (e : V ≃ₗ⁅R,L⁆ W) (δ : R) (D : deltaDerivationSubmodule R L W δ) (x : L) :
    ((deltaDerivationSubmoduleCongrRight e δ).symm D : L →ₗ[R] V) x = e.symm (D.val x) := rfl

variable [LieRing L'] [LieAlgebra R L'] [AddCommGroup V'] [Module R V'] [LieRingModule L' V']

/-- Transporting a `δ`-derivation along a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'` and an
`e`-equivariant linear equivalence `f : V ≃ₗ[R] V'` yields a `δ`-derivation `L' →ₗ[R] V'`. -/
theorem IsDeltaDerivation.transport (e : L ≃ₗ⁅R⁆ L') (f : V ≃ₗ[R] V')
    (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) {δ : R} {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation δ D) :
    IsDeltaDerivation δ (f.toLinearMap.comp (D.comp e.symm.toLinearMap)) := fun x y ↦ by
  change f (D (e.symm ⁅x, y⁆)) =
    δ • (⁅x, f (D (e.symm y))⁆ - ⁅y, f (D (e.symm x))⁆)
  rw [e.symm.map_lie x y, hD (e.symm x) (e.symm y), map_smul, map_sub,
    hf (e.symm x), hf (e.symm y), e.apply_symm_apply, e.apply_symm_apply]

/-- Linear equivalence between `δ`-derivation submodules induced by a Lie algebra equivalence
`e : L ≃ₗ⁅R⁆ L'` and an `e`-equivariant linear equivalence `f : V ≃ₗ[R] V'`. -/
def deltaDerivationSubmoduleCongr [LieModule R L V] [LieModule R L' V']
    (e : L ≃ₗ⁅R⁆ L') (f : V ≃ₗ[R] V') (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) (δ : R) :
    deltaDerivationSubmodule R L V δ ≃ₗ[R] deltaDerivationSubmodule R L' V' δ where
  toFun D := ⟨f.toLinearMap.comp (D.val.comp e.symm.toLinearMap), D.property.transport e f hf⟩
  invFun D' :=
    ⟨f.symm.toLinearMap.comp (D'.val.comp e.toLinearMap),
      D'.property.transport e.symm f.symm fun x' v' ↦ f.injective (by
        rw [f.apply_symm_apply, hf, e.apply_symm_apply, f.apply_symm_apply])⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ map_smul f _ _)
  left_inv D := Subtype.ext (LinearMap.ext fun x ↦ by
    change f.symm (f (D.val (e.symm (e x)))) = D.val x
    rw [e.symm_apply_apply, f.symm_apply_apply])
  right_inv D' := Subtype.ext (LinearMap.ext fun x' ↦ by
    change f (f.symm (D'.val (e (e.symm x')))) = D'.val x'
    rw [e.apply_symm_apply, f.apply_symm_apply])

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleCongr`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleCongr_apply [LieModule R L V] [LieModule R L' V']
    (e : L ≃ₗ⁅R⁆ L') (f : V ≃ₗ[R] V') (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) (δ : R)
    (D : deltaDerivationSubmodule R L V δ) (x' : L') :
    (deltaDerivationSubmoduleCongr e f hf δ D : L' →ₗ[R] V') x' = f (D.val (e.symm x')) := rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmoduleCongr`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleCongr_symm_apply [LieModule R L V] [LieModule R L' V']
    (e : L ≃ₗ⁅R⁆ L') (f : V ≃ₗ[R] V') (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) (δ : R)
    (D' : deltaDerivationSubmodule R L' V' δ) (x : L) :
    ((deltaDerivationSubmoduleCongr e f hf δ).symm D' : L →ₗ[R] V) x = f.symm (D'.val (e x)) := rfl

end Functoriality

/-! ### 6. Direct product, direct sum, internal direct sum, and binary product decompositions -/

section TargetDecompositions

section Pi

variable {R L ι : Type*} {V : ι → Type*} [CommRing R] [LieRing L]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, LieRingModule L (V i)]

/-- Pointwise Lie ring module structure on an indexed product `∀ i, V i` of `L`-modules. -/
instance instLieRingModulePi : LieRingModule L (∀ i, V i) where
  bracket x v i := ⁅x, v i⁆
  add_lie x y v := funext fun i ↦ add_lie x y (v i)
  lie_add x v w := funext fun i ↦ lie_add x (v i) (w i)
  leibniz_lie x y v := funext fun i ↦ leibniz_lie x y (v i)

/-- Pointwise evaluation of the Lie bracket on a product of Lie modules. -/
@[simp]
theorem pi_lie_apply (x : L) (v : ∀ i, V i) (i : ι) : ⁅x, v⁆ i = ⁅x, v i⁆ := rfl

/-- Pointwise `LieModule` structure on an indexed product `∀ i, V i` of `L`-modules. -/
instance instLieModulePi [LieAlgebra R L] [∀ i, LieModule R L (V i)] :
    LieModule R L (∀ i, V i) where
  smul_lie r x v := funext fun i ↦ smul_lie r x (v i)
  lie_smul r x v := funext fun i ↦ lie_smul r x (v i)

variable (R L V) [LieAlgebra R L] [∀ i, LieModule R L (V i)]

/-- The space of `δ`-derivations into an arbitrary indexed product `∀ i, V i` decomposes as the
product of the spaces of `δ`-derivations into the factors `V i`. -/
def deltaDerivationSubmodulePiEquiv (δ : R) :
    deltaDerivationSubmodule R L (∀ i, V i) δ ≃ₗ[R]
      ∀ i, deltaDerivationSubmodule R L (V i) δ where
  toFun D i := ⟨(LinearMap.proj i).comp D.val, fun x y ↦ by
    simpa [LinearMap.proj_apply] using congrFun (D.property x y) i⟩
  invFun f := ⟨LinearMap.pi fun i ↦ (f i).val, fun x y ↦ by
    ext i
    exact (f i).property x y⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ funext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmodulePiEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmodulePiEquiv_apply (δ : R)
    (D : deltaDerivationSubmodule R L (∀ i, V i) δ) (i : ι) (x : L) :
    (deltaDerivationSubmodulePiEquiv R L V δ D i : L →ₗ[R] V i) x = D.val x i := rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmodulePiEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmodulePiEquiv_symm_apply (δ : R)
    (f : ∀ i, deltaDerivationSubmodule R L (V i) δ) (x : L) (i : ι) :
    ((deltaDerivationSubmodulePiEquiv R L V δ).symm f : L →ₗ[R] ∀ i, V i) x i = (f i).val x := rfl

end Pi

section DirectSum

variable (R L : Type*) {ι : Type*} (V : ι → Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, LieRingModule L (V i)]
  [∀ i, LieModule R L (V i)]

/-- The space of `δ`-derivations into a finite external direct sum `⨁ i, V i` decomposes as the
direct sum of the spaces of `δ`-derivations into the summands `V i`. -/
def deltaDerivationSubmoduleDirectSumEquiv [Fintype ι] (δ : R) :
    deltaDerivationSubmodule R L (⨁ i, V i) δ ≃ₗ[R]
      ⨁ i, deltaDerivationSubmodule R L (V i) δ :=
  let ePi : (⨁ i, V i) ≃ₗ⁅R,L⁆ (∀ i, V i) :=
    { DirectSum.linearEquivFunOnFintype R ι V with
      map_lie' := fun {x m} ↦ funext fun i ↦ DirectSum.lie_module_bracket_apply x m i }
  (deltaDerivationSubmoduleCongrRight ePi δ).trans
    ((deltaDerivationSubmodulePiEquiv R L V δ).trans
      (DirectSum.linearEquivFunOnFintype R ι
        (fun i ↦ deltaDerivationSubmodule R L (V i) δ)).symm)

/-- Pointwise evaluation of `LieModule.deltaDerivationSubmoduleDirectSumEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleDirectSumEquiv_apply [Fintype ι] (δ : R)
    (D : deltaDerivationSubmodule R L (⨁ i, V i) δ) (i : ι) (x : L) :
    (deltaDerivationSubmoduleDirectSumEquiv R L V δ D i : L →ₗ[R] V i) x = D.val x i := by
  let e := DirectSum.linearEquivFunOnFintype R ι
    (fun j ↦ deltaDerivationSubmodule R L (V j) δ)
  have h : ∀ g : ∀ j, deltaDerivationSubmodule R L (V j) δ, e.symm g i = g i := fun g ↦
    congrFun (e.apply_symm_apply g) i
  simp only [deltaDerivationSubmoduleDirectSumEquiv, LinearEquiv.trans_apply]
  change ((e.symm _ i : deltaDerivationSubmodule R L (V i) δ) : L →ₗ[R] V i) x = _
  rw [h]
  simp only [deltaDerivationSubmodulePiEquiv_apply, deltaDerivationSubmoduleCongrRight_apply]
  rfl

/-- Pointwise evaluation of the inverse of `LieModule.deltaDerivationSubmoduleDirectSumEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleDirectSumEquiv_symm_apply [Fintype ι] (δ : R)
    (f : ⨁ i, deltaDerivationSubmodule R L (V i) δ) (x : L) (i : ι) :
    ((deltaDerivationSubmoduleDirectSumEquiv R L V δ).symm f : L →ₗ[R] ⨁ i, V i) x i =
      (f i).val x := by
  have h : ∀ g : ∀ j, V j, (DirectSum.linearEquivFunOnFintype R ι V).symm g i = g i := fun g ↦
    congrFun ((DirectSum.linearEquivFunOnFintype R ι V).apply_symm_apply g) i
  simp only [deltaDerivationSubmoduleDirectSumEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, deltaDerivationSubmoduleCongrRight_symm_apply]
  change (DirectSum.linearEquivFunOnFintype R ι V).symm _ i = _
  rw [h]
  simp only [deltaDerivationSubmodulePiEquiv_symm_apply]
  rfl

end DirectSum

section IsInternal

variable (R L V : Type*) {ι : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- For a finite internal direct sum of Lie submodules `N : ι → LieSubmodule R L V`, the space of
`δ`-derivations `L → V` decomposes as the direct sum of the spaces of `δ`-derivations `L → N i`. -/
noncomputable def deltaDerivationSubmoduleIsInternalEquiv
    (N : ι → LieSubmodule R L V) (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) (δ : R) :
    deltaDerivationSubmodule R L V δ ≃ₗ[R]
      ⨁ i, deltaDerivationSubmodule R L (N i) δ :=
  (deltaDerivationSubmoduleCongrRight (DirectSum.lieModuleEquivOfIsInternal N hN).symm δ).trans
    (deltaDerivationSubmoduleDirectSumEquiv R L (fun i ↦ N i) δ)

/-- The `i`-th summand of `LieModule.deltaDerivationSubmoduleIsInternalEquiv` coincides with
postcomposing by the canonical equivariant summand projection. -/
@[simp]
theorem deltaDerivationSubmoduleIsInternalEquiv_apply_coe
    (N : ι → LieSubmodule R L V) (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) (δ : R)
    (D : deltaDerivationSubmodule R L V δ) (i : ι) (x : L) :
    ((deltaDerivationSubmoduleIsInternalEquiv R L V N hN δ D i : L →ₗ[R] N i) x : V) =
      hN.lieModuleProjection i (D.val x) := by
  change (((DirectSum.lieModuleEquivOfIsInternal N hN).symm (D.val x) i : N i) : V) = _
  rw [hN.lieModuleProjection_apply]
  have he := congrArg LinearEquiv.symm (DirectSum.lieModuleEquivOfIsInternal_toLinearEquiv N hN)
  exact congrArg (fun z : ⨁ j, N j ↦ ((z i : N i) : V)) (DFunLike.congr_fun he (D.val x))

/-- The inverse of `LieModule.deltaDerivationSubmoduleIsInternalEquiv` sums the component
`δ`-derivations inside `V`. -/
@[simp]
theorem deltaDerivationSubmoduleIsInternalEquiv_symm_apply
    (N : ι → LieSubmodule R L V) (hN : DirectSum.IsInternal fun i ↦ (N i).toSubmodule) (δ : R)
    (f : ⨁ i, deltaDerivationSubmodule R L (N i) δ) (x : L) :
    ((deltaDerivationSubmoduleIsInternalEquiv R L V N hN δ).symm f : L →ₗ[R] V) x =
      ∑ i, ((f i).val x : V) := by
  set z : ⨁ i, N i :=
    ((deltaDerivationSubmoduleDirectSumEquiv R L (fun i ↦ N i) δ).symm f).val x
  change DirectSum.lieModuleEquivOfIsInternal N hN z = _
  rw [DirectSum.lieModuleEquivOfIsInternal_apply, ← DirectSum.sum_univ_of z, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DirectSum.coeLieModuleHom_of]
  rfl

end IsInternal

section Prod

variable (R L V W : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]

/-- The space of `δ`-derivations into a binary product `V × W` of Lie modules decomposes as the
product of the spaces of `δ`-derivations into `V` and `W`. -/
def deltaDerivationSubmoduleProdEquiv (δ : R) :
    deltaDerivationSubmodule R L (V × W) δ ≃ₗ[R]
      deltaDerivationSubmodule R L V δ × deltaDerivationSubmodule R L W δ where
  toFun D :=
    (deltaDerivationSubmoduleMapRange (TauCeti.LieModuleHom.fst R L V W) δ D,
      deltaDerivationSubmoduleMapRange (TauCeti.LieModuleHom.snd R L V W) δ D)
  invFun p :=
    ⟨LinearMap.prod p.1.val p.2.val, fun x y ↦ Prod.ext (p.1.property x y) (p.2.property x y)⟩
  map_add' _ _ := Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
  map_smul' _ _ := Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp))
  right_inv _ := Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ by simp))
    (Subtype.ext (LinearMap.ext fun _ ↦ by simp))

/-- First coordinate of `LieModule.deltaDerivationSubmoduleProdEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleProdEquiv_apply_fst (δ : R)
    (D : deltaDerivationSubmodule R L (V × W) δ) (x : L) :
    ((deltaDerivationSubmoduleProdEquiv R L V W δ D).1 : L →ₗ[R] V) x = (D.val x).1 := by
  simp [deltaDerivationSubmoduleProdEquiv]

/-- Second coordinate of `LieModule.deltaDerivationSubmoduleProdEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleProdEquiv_apply_snd (δ : R)
    (D : deltaDerivationSubmodule R L (V × W) δ) (x : L) :
    ((deltaDerivationSubmoduleProdEquiv R L V W δ D).2 : L →ₗ[R] W) x = (D.val x).2 := by
  simp [deltaDerivationSubmoduleProdEquiv]

/-- Evaluation of the inverse of `LieModule.deltaDerivationSubmoduleProdEquiv`. -/
@[simp, grind =]
theorem deltaDerivationSubmoduleProdEquiv_symm_apply (δ : R)
    (p : deltaDerivationSubmodule R L V δ × deltaDerivationSubmodule R L W δ) (x : L) :
    ((deltaDerivationSubmoduleProdEquiv R L V W δ).symm p : L →ₗ[R] V × W) x =
      (p.1.val x, p.2.val x) := by
  rfl

end Prod

end TargetDecompositions

/-! ### 7. Half-derivations and simple/irreducible rigidity -/

section HalfDerivations

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- Every `L`-equivariant linear map `D : L →ₗ[R] V` (satisfying `D ⁅x, y⁆ = ⁅x, D y⁆`) is a
`δ`-derivation whenever `2 * δ = 1`. -/
theorem isDeltaDerivation_of_two_mul_eq_one_of_map_lie_eq {δ : R} (hδ : (2 : R) * δ = 1)
    {D : L →ₗ[R] V} (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆) :
    IsDeltaDerivation δ D := fun x y ↦ by
  have hskew : -⁅y, D x⁆ = D ⁅x, y⁆ := by
    rw [← hD y x, ← map_neg, lie_skew]
  rw [sub_eq_add_neg, ← hD x y, hskew, ← two_smul R, smul_smul, mul_comm, hδ, one_smul]

/-- If `L` is a simple Lie algebra and `V` is an irreducible `L`-module, then every nonzero
`L`-equivariant linear map `D : L →ₗ[R] V` is bijective. -/
theorem bijective_of_map_lie_eq_of_ne_zero [LieAlgebra.IsSimple R L]
    [LieModule.IsIrreducible R L V] {D : L →ₗ[R] V}
    (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆) (hDne : D ≠ 0) :
    Function.Bijective D := by
  let f : L →ₗ⁅R,L⁆ V := { toLinearMap := D, map_lie' := fun {x y} ↦ hD x y }
  have hf : f ≠ 0 := fun h ↦ hDne (LinearMap.ext fun x ↦ by
    simpa [f] using congrArg (fun g : L →ₗ⁅R,L⁆ V ↦ g x) h)
  exact TauCeti.LieModule.bijective_of_ne_zero hf

/-- If `L` is a simple Lie algebra, `V` is an irreducible `L`-module, and there exists a nonzero
`L`-equivariant linear map `D : L →ₗ[R] V`, then `V` is isomorphic to the adjoint module `L`. -/
theorem nonempty_lieModuleEquiv_adjoint_of_map_lie_eq [LieAlgebra.IsSimple R L]
    [LieModule.IsIrreducible R L V] {D : L →ₗ[R] V}
    (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆) (hDne : D ≠ 0) :
    Nonempty (L ≃ₗ⁅R,L⁆ V) := by
  let f : L →ₗ⁅R,L⁆ V := { toLinearMap := D, map_lie' := fun {x y} ↦ hD x y }
  have hf : f ≠ 0 := fun h ↦ hDne (LinearMap.ext fun x ↦ by
    simpa [f] using congrArg (fun g : L →ₗ⁅R,L⁆ V ↦ g x) h)
  exact TauCeti.LieModule.nonempty_lieModuleEquiv_of_ne_zero hf

/-- When `2 * δ = 1`, a `δ`-derivation `D : L →ₗ[R] V` satisfying `⁅x, D y⁆ + ⁅y, D x⁆ = 0` for
all `x, y : L` is `L`-equivariant (`D ⁅x, y⁆ = ⁅x, D y⁆`). -/
theorem IsDeltaDerivation.map_lie_eq_of_two_mul_eq_one_of_lie_add_eq_zero
    {δ : R} (hδ : (2 : R) * δ = 1) {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D)
    (hanti : ∀ x y : L, ⁅x, D y⁆ + ⁅y, D x⁆ = 0) (x y : L) :
    D ⁅x, y⁆ = ⁅x, D y⁆ := by
  have hneg : -⁅y, D x⁆ = ⁅x, D y⁆ := (eq_neg_of_add_eq_zero_left (hanti x y)).symm
  rw [hD x y, sub_eq_add_neg, hneg, ← two_smul R, smul_smul, mul_comm, hδ, one_smul]

/-- When `2 * δ = 1`, a `δ`-derivation `D : L →ₗ[R] V` is `L`-equivariant if and only if
`⁅x, D y⁆ + ⁅y, D x⁆ = 0` for all `x, y : L`. -/
theorem IsDeltaDerivation.map_lie_eq_iff_lie_add_eq_zero_of_two_mul_eq_one
    {δ : R} (hδ : (2 : R) * δ = 1) {D : L →ₗ[R] V} (hD : IsDeltaDerivation δ D) :
    (∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆) ↔ ∀ x y : L, ⁅x, D y⁆ + ⁅y, D x⁆ = 0 := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ hD.map_lie_eq_of_two_mul_eq_one_of_lie_add_eq_zero hδ h x y⟩
  rw [← h x y, ← h y x, ← map_add, ← lie_skew y x, add_neg_cancel, map_zero]

end HalfDerivations

/-! ### 8. Abelian Lie algebras acting semisimply -/

section Abelian

variable {K H V : Type*} [Field K] [LieRing H] [LieAlgebra K H] [IsLieAbelian H]
  [AddCommGroup V] [Module K V] [LieRingModule H V]

/-- For an abelian Lie algebra `H` over a field `K` and `δ ≠ 0`, every `δ`-derivation `D : H → V`
satisfies the symmetry relation `⁅x, D y⁆ = ⁅y, D x⁆`. -/
theorem IsDeltaDerivation.lie_apply_comm_of_isLieAbelian {δ : K} (hδ : δ ≠ 0)
    {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D) (x y : H) :
    ⁅x, D y⁆ = ⁅y, D x⁆ := by
  have h0 : δ • (⁅x, D y⁆ - ⁅y, D x⁆) = 0 := by
    rw [← hD x y, trivial_lie_zero, map_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hδ)

/-- For an abelian Lie algebra `H` over a field `K` and `δ ≠ 0`, a linear map `H →ₗ[K] V` is a
`δ`-derivation if and only if it is a `1`-derivation. -/
theorem isDeltaDerivation_iff_one_of_isLieAbelian {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} :
    IsDeltaDerivation δ D ↔ IsDeltaDerivation (1 : K) D := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [trivial_lie_zero, map_zero, h.lie_apply_comm_of_isLieAbelian hδ x y, sub_self, smul_zero]
  · rw [trivial_lie_zero, map_zero, h.lie_apply_comm_of_isLieAbelian one_ne_zero x y, sub_self,
      smul_zero]

variable [LieModule K H V]

/-- If `H` is abelian, `δ ≠ 0`, and a `δ`-derivation `D : H → V` lands in a weight space
`weightSpace V χ` for a nonzero weight `χ ≠ 0`, then `D` is inner (`D x = ⁅x, v⁆` for some
`v ∈ weightSpace V χ`), with no finiteness assumptions. -/
theorem IsDeltaDerivation.exists_eq_inner_of_mem_weightSpace_of_isLieAbelian
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D)
    {χ : H → K} (hχ : χ ≠ 0) (hmem : ∀ x : H, D x ∈ LieModule.weightSpace V χ) :
    ∃ v ∈ LieModule.weightSpace V χ, ∀ x : H, D x = ⁅x, v⁆ := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, χ h₀ ≠ 0 := Function.ne_iff.mp hχ
  refine ⟨(χ h₀)⁻¹ • D h₀, (LieModule.weightSpace V χ).smul_mem _ (hmem h₀), fun x ↦ ?_⟩
  rw [lie_smul, hD.lie_apply_comm_of_isLieAbelian hδ x h₀,
    (LieModule.mem_weightSpace χ (D x)).mp (hmem x) h₀, smul_smul, inv_mul_cancel₀ hh₀, one_smul]

/-- One-dimensional weight-space case (no finiteness): if `H` is abelian, `δ ≠ 0`, `v₀ : V` is a
simultaneous eigenvector of nonzero weight `χ : H →ₗ[K] K`, and `D x ∈ K ∙ v₀` for all `x : H`,
then `D x = ⁅x, c • v₀⁆` for some scalar `c : K`. -/
theorem IsDeltaDerivation.exists_eq_inner_smul_of_mem_span_singleton_of_isLieAbelian
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D)
    {χ : H →ₗ[K] K} (hχ : χ ≠ 0) {v₀ : V} (hv₀ : ∀ x : H, ⁅x, v₀⁆ = χ x • v₀)
    (hmem : ∀ x : H, D x ∈ K ∙ v₀) :
    ∃ c : K, ∀ x : H, D x = ⁅x, c • v₀⁆ := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, χ h₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hχ (LinearMap.ext h)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmem h₀)
  refine ⟨(χ h₀)⁻¹ * a, fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hmem x)
  rw [mul_smul, ha, lie_smul, hD.lie_apply_comm_of_isLieAbelian hδ x h₀, ← hb, lie_smul, hv₀ h₀,
    smul_comm b (χ h₀), smul_smul, inv_mul_cancel₀ hh₀, one_smul]

/-- Diagonalizable finite-dimensional case: if `H` is abelian, `V` is finite-dimensional and
spanned by its honest weight spaces `weightSpace V χ`, and `δ ≠ 0`, then every `δ`-derivation
`D : H → V` splits as `D x = φ x + ⁅x, v⁆` with `φ : H →ₗ[K] maxTrivSubmodule K H V` and
`v : V`. -/
theorem IsDeltaDerivation.exists_add_inner_of_iSup_weightSpace_eq_top
    [FiniteDimensional K V]
    (hspan : ⨆ χ : H → K, (LieModule.weightSpace V χ).toSubmodule = ⊤)
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D) :
    ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
      ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ := by
  classical
  have hindep : iSupIndep fun χ : H → K ↦ LieModule.weightSpace V χ :=
    (LieModule.iSupIndep_genWeightSpace K H V).mono (LieModule.weightSpace_le_genWeightSpace V)
  let S : Set (H → K) := {χ | LieModule.weightSpace V χ ≠ ⊥}
  have hSfin : S.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hindep
  have : Fintype S := hSfin.fintype
  let N : S → LieSubmodule K H V := fun χ ↦ LieModule.weightSpace V χ.val
  have hInt : DirectSum.IsInternal fun χ : S ↦ (N χ).toSubmodule := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [LieSubmodule.iSupIndep_toSubmodule]
      exact hindep.comp Subtype.val_injective
    · rw [eq_top_iff, ← hspan]
      refine iSup_le fun χ ↦ ?_
      by_cases hχ : LieModule.weightSpace V χ = ⊥
      · rw [hχ, LieSubmodule.bot_toSubmodule]
        exact bot_le
      · exact le_iSup (fun ψ : S ↦ (N ψ).toSubmodule) ⟨χ, hχ⟩
  have hproj_mem (χ : S)
      (m : V) : hInt.lieModuleProjection χ m ∈ LieModule.weightSpace V χ.val := by
    rw [hInt.lieModuleProjection_apply]
    exact Submodule.coe_mem _
  have hinner : ∀ χ : S, χ.val ≠ 0 → ∃ v : V, ∀ x : H,
      hInt.lieModuleProjection χ (D x) = ⁅x, v⁆ := fun χ hχ ↦ by
    have hDχ : IsDeltaDerivation δ ((hInt.lieModuleProjection χ : V →ₗ[K] V).comp D) :=
      hD.comp_lieModuleHom (hInt.lieModuleProjection χ)
    obtain ⟨v, _, hv⟩ := hDχ.exists_eq_inner_of_mem_weightSpace_of_isLieAbelian hδ hχ
      fun x ↦ hproj_mem χ (D x)
    exact ⟨v, hv⟩
  let vcomp : S → V := fun χ ↦ if hχ : χ.val = 0 then 0 else (hinner χ hχ).choose
  have hvcomp (χ : S) (hχ : χ.val ≠ 0) (x : H) :
      hInt.lieModuleProjection χ (D x) = ⁅x, vcomp χ⁆ := by
    simp only [vcomp, hχ, ↓reduceDIte]
    exact (hinner χ hχ).choose_spec x
  let φ0 : H →ₗ[K] V :=
    ∑ χ ∈ Finset.univ.filter (fun χ : S ↦ χ.val = 0),
      (hInt.lieModuleProjection χ : V →ₗ[K] V).comp D
  have hφ0_mem (x : H) : φ0 x ∈ LieModule.maxTrivSubmodule K H V := by
    rw [LinearMap.sum_apply]
    refine sum_mem fun χ hχ ↦ ?_
    have hχ0 : χ.val = 0 := (Finset.mem_filter.mp hχ).2
    have hm := hproj_mem χ (D x)
    rwa [hχ0, LieModule.weightSpace_zero] at hm
  refine ⟨φ0.codRestrict (LieModule.maxTrivSubmodule K H V).toSubmodule hφ0_mem,
    ∑ χ ∈ Finset.univ.filter (fun χ : S ↦ χ.val ≠ 0), vcomp χ, fun x ↦ ?_⟩
  rw [← hInt.sum_lieModuleProjection_apply (D x),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : S ↦ χ.val = 0), lie_sum]
  congr 1
  · change _ = φ0 x
    simp [φ0]
  · refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    exact hvcomp χ (Finset.mem_filter.mp hχ).2 x

/-- Over an algebraically closed field, a finite-dimensional `H`-module over an abelian Lie
algebra `H` spanned by irreducible `H`-submodules is spanned by its honest weight spaces. -/
theorem iSup_weightSpace_eq_top_of_isLieAbelian_of_isIrreducible_iSup
    [IsAlgClosed K] [FiniteDimensional K V] {ι : Type*} (N : ι → LieSubmodule K H V)
    (hsup : ⨆ i, (N i).toSubmodule = ⊤) (hirr : ∀ i, LieModule.IsIrreducible K H (N i)) :
    ⨆ χ : H → K, (LieModule.weightSpace V χ).toSubmodule = ⊤ := by
  rw [eq_top_iff, ← hsup]
  refine iSup_le fun i ↦ ?_
  have : LieModule.IsIrreducible K H (N i) := hirr i
  let χ : H → K := fun x ↦
    TauCeti.centralWeight K H (N i) ⟨x, fun y ↦ trivial_lie_zero H H y x⟩
  refine le_trans ?_ (le_iSup (fun ψ : H → K ↦ (LieModule.weightSpace V ψ).toSubmodule) χ)
  intro v hv
  rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
  intro x
  have h := congrArg Subtype.val
    (TauCeti.lie_eq_centralWeight_smul K H (N i) ⟨x, fun y ↦ trivial_lie_zero H H y x⟩ ⟨v, hv⟩)
  exact h

/-- Over an algebraically closed field, every finite-dimensional semisimple module (in the
complemented-lattice sense) over an abelian Lie algebra `H` is spanned by its honest weight
spaces. -/
theorem iSup_weightSpace_eq_top_of_isLieAbelian_of_complementedLattice
    [IsAlgClosed K] [FiniteDimensional K V] [ComplementedLattice (LieSubmodule K H V)] :
    ⨆ χ : H → K, (LieModule.weightSpace V χ).toSubmodule = ⊤ := by
  obtain ⟨k, N, hInt, hirr⟩ := TauCeti.exists_isInternal_isIrreducible K H V
  exact iSup_weightSpace_eq_top_of_isLieAbelian_of_isIrreducible_iSup N
    hInt.submodule_iSup_eq_top hirr

/-- Over an algebraically closed field, for an abelian Lie algebra `H`, a finite-dimensional module
`V` decomposed internally into irreducible `H`-submodules, and `δ ≠ 0`, every `δ`-derivation
`D : H → V` splits as `D x = φ x + ⁅x, v⁆` with `φ : H →ₗ[K] maxTrivSubmodule K H V` and
`v : V`. -/
theorem IsDeltaDerivation.exists_add_inner_of_isLieAbelian_of_isInternal_isIrreducible
    [IsAlgClosed K] [FiniteDimensional K V] {ι : Type*} [DecidableEq ι]
    (N : ι → LieSubmodule K H V) (hInt : DirectSum.IsInternal fun i ↦ (N i).toSubmodule)
    (hirr : ∀ i, LieModule.IsIrreducible K H (N i))
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D) :
    ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
      ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ :=
  hD.exists_add_inner_of_iSup_weightSpace_eq_top
    (iSup_weightSpace_eq_top_of_isLieAbelian_of_isIrreducible_iSup N
      hInt.submodule_iSup_eq_top hirr)
    hδ

/-- Over an algebraically closed field, for an abelian Lie algebra `H`, a finite-dimensional
semisimple `H`-module `V` (whose lattice of `H`-submodules is complemented), and `δ ≠ 0`, every
`δ`-derivation `D : H → V` splits as `D x = φ x + ⁅x, v⁆` with
`φ : H →ₗ[K] maxTrivSubmodule K H V` and `v : V`. -/
theorem IsDeltaDerivation.exists_add_inner_of_isLieAbelian_of_complementedLattice
    [IsAlgClosed K] [FiniteDimensional K V] [ComplementedLattice (LieSubmodule K H V)]
    {δ : K} (hδ : δ ≠ 0) {D : H →ₗ[K] V} (hD : IsDeltaDerivation δ D) :
    ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
      ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ :=
  hD.exists_add_inner_of_iSup_weightSpace_eq_top
    iSup_weightSpace_eq_top_of_isLieAbelian_of_complementedLattice hδ

end Abelian

end LieModule
