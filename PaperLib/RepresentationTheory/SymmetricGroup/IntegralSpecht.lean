module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.Symmetric.Specht.SelfDual
public import TauCeti.RepresentationTheory.Symmetric.Vanishing

import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Dominance
import TauCeti.RepresentationTheory.Symmetric.Factorization
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RepresentationTheory.Symmetric.Specht.Straightening

/-!
# Integral Specht Modules, Arbitrary-Ring Standard Basis, Base Change, and Modular Submodule Theory

This module develops the integral and arbitrary-characteristic theory of Specht modules
$S_R^\mu \subseteq M_R^\mu$ over any commutative ring $R$ and any field $k$ (including
characteristic $2$), following G. D. James, *The Representation Theory of the Symmetric Groups*,
Chapters 4, 7, and 8:

1. **Arbitrary-ring standard basis, freeness, and rank**: building on TauCeti's arbitrary-ring
   straightening (`TauCeti.spechtSubrepresentation_eq_span_standard`) and linear independence
   (`TauCeti.linearIndependent_polytabloid`), we package the explicit standard polytabloid
   $R$-basis of $S_R^\mu$, proving freeness, finiteness, and rank $f^\mu$ over any commutative
   ring $R$ (with `StrongRankCondition` for `finrank`).
2. **Base change, quotient reduction, and characteristic-zero absolute simplicity**: for any
   commutative algebra $R \to S$, we construct canonical $\mathfrak{S}_n$-equivariant isomorphisms
   $S \otimes_R S_R^\mu \simeq S_S^\mu$ and
   $S[\mathfrak{S}_n] \otimes_{R[\mathfrak{S}_n]} S_R^\mu \simeq S_S^\mu$ sending
   $1 \otimes e_t^R \mapsto e_t^S$, deduce quotient reductions $S_R^\mu / I S_R^\mu \simeq S_k^\mu$,
   and show that $S_K^\mu$ is simple with scalar endomorphism algebra over any field $K$ of
   characteristic zero.
3. **Arbitrary-characteristic James Lemma, Submodule Theorem, simple head $D_k^\mu$, and Dominance
   Lemma**: transferring integral antisymmetrizer vanishing along $\mathbb{Z} \to R$ avoids
   dividing by $2$ and gives $b_t \cdot v = \langle e_t, v \rangle e_t$ over any commutative ring
   $R$, yielding James's submodule theorem, the unique maximal submodule $\mathrm{rad}(S_k^\mu)$
   and simple head $D_k^\mu = S_k^\mu / \mathrm{rad}(S_k^\mu)$ over any field $k$, and James's
   dominance lemma over any commutative ring.

## Main declarations (`namespace RepresentationTheory.SymmetricGroup`)

* Arbitrary-ring basis & rank: `standardPolytabloidBasisRing`, `spechtModuleStandardBasisRing`,
  `moduleFree_spechtSubrepresentation`, `moduleFree_spechtModule`, `moduleFinite_spechtModule`,
  `finrank_spechtSubrepresentation_ring`, `finrank_spechtModule_ring`.
* Base change & char-zero simplicity: `spechtSubrepresentationBaseChangeEquiv`,
  `spechtModuleBaseChangeRepEquiv`, `spechtModuleBaseChangeEquiv`, `spechtModuleBaseChangeFDRepIso`,
  `spechtModuleBalancedExtensionEquiv`, `spechtModuleQuotientRepEquiv`, `spechtModuleQuotientEquiv`,
  `spechtModuleQuotSMulTopEquiv`, `isSimpleModule_spechtModule_of_charZero`,
  `exists_eq_smul_id_end_spechtModule_of_charZero`.
* Arbitrary-characteristic James theory & witnesses:
  `asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring`,
  `asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid`, `spechtModuleRadical`,
  `spechtSubrepresentation_le_or_le_orthogonal_field`, `le_spechtModuleRadical_of_lt_top`,
  `eq_spechtModuleRadical_of_isCoatom`, `spechtHead`, `isSimpleModule_spechtHead`,
  `asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring`,
  `finrank_spechtModule_two_one_int`, `finrank_spechtModule_two_one_zmodTwo`,
  `spechtModuleRadical_two_one_zmodTwo_ne_top`, `isSimpleModule_spechtHead_two_one_zmodTwo`.

## References

* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory TauCeti TauCeti.YoungTableau
open scoped BigOperators MonoidAlgebra Pointwise TensorProduct

namespace RepresentationTheory.SymmetricGroup

universe u v

/-! ### Private Scalar-Transport and Torsion-Freeness Helpers -/

section Helpers
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

private theorem nsmul_right_injective_monoidAlgebra_int {X : Type*} {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun w : MonoidAlgebra ℤ X ↦ k • w) := fun v w h ↦ by
  ext x; have hx := congrArg (fun u : MonoidAlgebra ℤ X ↦ u.coeff x) h
  simp only [MonoidAlgebra.coeff_smul, smul_apply, nsmul_eq_mul] at hx
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hx

private noncomputable def permModuleScalarMap {n : ℕ} (μ : n.Partition) :
    (permutationModule (R := R) μ).V →ₗ[R] (permutationModule (R := S) μ).V :=
  ((baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin n))
    (Equiv.Perm (Fin n) ⧸ youngSubgroup μ)).toLinearMap.restrictScalars R).comp
    (TensorProduct.mk R S (permutationModule (R := R) μ).V 1)

private theorem permModuleScalarMap_single {n : ℕ} (μ : n.Partition)
    (q : Equiv.Perm (Fin n) ⧸ youngSubgroup μ) (r : R) :
    permModuleScalarMap R S μ (MonoidAlgebra.single q r) =
      MonoidAlgebra.single q (algebraMap R S r) := by
  simp [permModuleScalarMap, Algebra.smul_def]

private theorem permModuleScalarMap_rho {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n))
    (v : (permutationModule (R := R) μ).V) :
    permModuleScalarMap R S μ ((permutationModule (R := R) μ).ρ σ v) =
      (permutationModule (R := S) μ).ρ σ (permModuleScalarMap R S μ v) := by
  have h := LinearMap.congr_fun ((baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin n))
    (Equiv.Perm (Fin n) ⧸ youngSubgroup μ)).isIntertwining' σ) (1 ⊗ₜ[R] v)
  simpa only [permModuleScalarMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, _root_.Representation.Equiv.coe_toLinearMap,
    _root_.Representation.baseChange_apply, LinearMap.baseChange_tmul] using h

private theorem permModuleScalarMap_polytabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    permModuleScalarMap R S (shapePartition μ) (polytabloid (R := R) t) =
      polytabloid (R := S) t := by
  classical
  rw [polytabloid_eq_sum, polytabloid_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul, permModuleScalarMap_single, map_one, ← algebraMap_smul S, map_intCast]

private theorem baseChangeOfMulActionEquiv_tmul_polytabloid {μ : YoungDiagram} (a : S)
    (t : YoungTableau μ) :
    baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        (a ⊗ₜ[R] polytabloid (R := R) t) = a • polytabloid (R := S) t := by
  have ht : a ⊗ₜ[R] polytabloid (R := R) t = a • (1 ⊗ₜ[R] polytabloid (R := R) t) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, map_smul]; exact congrArg (a • ·) (permModuleScalarMap_polytabloid R S t)

private theorem permModuleScalarMap_asAlgebraHom_columnAntisymmetrizer {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (v : (permutationModule (R := R) μ).V) :
    permModuleScalarMap R S μ
        ((permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v) =
      (permutationModule (R := S) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := S) t)
        (permModuleScalarMap R S μ v) := by
  classical
  rw [asAlgebraHom_columnAntisymmetrizer_apply, asAlgebraHom_columnAntisymmetrizer_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul, permModuleScalarMap_rho, ← algebraMap_smul S, map_intCast]

end Helpers

/-! ### Part 1: Standard Basis, Freeness, Finiteness, and Rank over Any Commutative Ring -/

section StandardBasisRing
variable (R : Type u) [CommRing R]

/-- **Standard polytabloid `R`-basis** of `spechtSubrepresentation (R := R) μ`. -/
noncomputable def standardPolytabloidBasisRing (μ : YoungDiagram) :
    Module.Basis (StandardYoungTableau μ) R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  (Module.Basis.span (linearIndependent_polytabloid (R := R) μ)).map
    (LinearEquiv.ofEq _ _ (spechtSubrepresentation_eq_span_standard (R := R) μ).symm)

/-- The basis element `standardPolytabloidBasisRing R μ T` is the polytabloid of `T`. -/
@[simp]
theorem coe_standardPolytabloidBasisRing (μ : YoungDiagram) (T : StandardYoungTableau μ) :
    (dsimp% only
      (standardPolytabloidBasisRing R μ T : (permutationModule (R := R) (shapePartition μ)).V)) =
      polytabloid (R := R) T.toTableau := by
  simp [standardPolytabloidBasisRing]

/-- **Standard polytabloid `R`-basis** of `spechtModule (R := R) μ` over any ring `R`. -/
noncomputable def spechtModuleStandardBasisRing {n : ℕ} (μ : n.Partition) :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition μ)) R (spechtModule (R := R) μ) :=
  standardPolytabloidBasisRing R (YoungDiagram.ofPartition μ)

/-- The basis element `spechtModuleStandardBasisRing R μ T` is the polytabloid of `T`. -/
@[simp]
theorem coe_spechtModuleStandardBasisRing {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (dsimp% only [FGModuleCat.of_carrier]
      (spechtModuleStandardBasisRing R μ T :
        (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition μ))).V)) =
      polytabloid (R := R) T.toTableau :=
  coe_standardPolytabloidBasisRing R (YoungDiagram.ofPartition μ) T

/-- The diagram-indexed Specht subrepresentation is a free `R`-module. -/
theorem moduleFree_spechtSubrepresentation (μ : YoungDiagram) :
    Module.Free R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  Module.Free.of_basis (standardPolytabloidBasisRing R μ)

/-- The partition-indexed Specht module is a free `R`-module. -/
theorem moduleFree_spechtModule {n : ℕ} (μ : n.Partition) :
    Module.Free R (spechtModule (R := R) μ) :=
  Module.Free.of_basis (spechtModuleStandardBasisRing R μ)

/-- The partition-indexed Specht module is finitely generated over `R`. -/
theorem moduleFinite_spechtModule {n : ℕ} (μ : n.Partition) :
    Module.Finite R (spechtModule (R := R) μ) :=
  Module.Finite.of_basis (spechtModuleStandardBasisRing R μ)

/-- Over any `StrongRankCondition` ring `R`, the rank of `spechtSubrepresentation μ` is `f^μ`. -/
theorem finrank_spechtSubrepresentation_ring [StrongRankCondition R] (μ : YoungDiagram) :
    Module.finrank R (spechtSubrepresentation (R := R) μ).toSubmodule = standardCount μ := by
  rw [standardCount_def]; exact Module.finrank_eq_card_basis (standardPolytabloidBasisRing R μ)

/-- Over any `StrongRankCondition` ring `R`, the rank of `spechtModule μ` is `f^μ`. -/
theorem finrank_spechtModule_ring [StrongRankCondition R] {n : ℕ} (μ : n.Partition) :
    Module.finrank R (spechtModule (R := R) μ) = standardCount (YoungDiagram.ofPartition μ) :=
  finrank_spechtSubrepresentation_ring R (YoungDiagram.ofPartition μ)

end StandardBasisRing

/-! ### Part 2: Base Change, Balanced Extension, Quotients, and Char-Zero Simplicity -/

section BaseChange
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def spechtBaseChangeAmbient (μ : YoungDiagram) :
    _root_.Representation.IntertwiningMap
      (_root_.Representation.baseChange S (spechtSubrepresentation (R := R) μ).toRepresentation)
      (permutationModule (R := S) (shapePartition μ)).ρ :=
  (baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
      (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))).toIntertwiningMap.comp
    ((spechtSubrepresentation (R := R) μ).subtype.baseChange S)

private theorem spechtBaseChangeAmbient_apply (μ : YoungDiagram)
    (x : S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    spechtBaseChangeAmbient R S μ x =
      baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        ((spechtSubrepresentation (R := R) μ).toSubmodule.subtype.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [spechtBaseChangeAmbient, _root_.Representation.IntertwiningMap.comp_apply,
      _root_.Representation.IntertwiningMap.baseChange_tmul, LinearMap.baseChange_tmul,
      _root_.Representation.Equiv.coe_toIntertwiningMap, Subrepresentation.coe_subtype,
      Submodule.coe_subtype]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem spechtBaseChange_basis_compat (μ : YoungDiagram) :
    (spechtSubrepresentation (R := S) μ).toSubmodule.subtype.comp
        (((standardPolytabloidBasisRing R μ).baseChange S).equiv
          (standardPolytabloidBasisRing S μ) (Equiv.refl _)).toLinearMap =
      (spechtBaseChangeAmbient R S μ).toLinearMap := by
  let b := (standardPolytabloidBasisRing R μ).baseChange S
  refine b.ext fun T ↦ ?_
  have h1 : (b.equiv (standardPolytabloidBasisRing S μ) (Equiv.refl _))
      (1 ⊗ₜ[R] standardPolytabloidBasisRing R μ T) = standardPolytabloidBasisRing S μ T := by
    simpa only [b, Module.Basis.baseChange_apply, Equiv.refl_apply] using
      b.equiv_apply T (standardPolytabloidBasisRing S μ) (Equiv.refl _)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.baseChange_apply, h1,
    Submodule.coe_subtype, coe_standardPolytabloidBasisRing,
    _root_.Representation.IntertwiningMap.coe_toLinearMap, spechtBaseChangeAmbient_apply,
    LinearMap.baseChange_tmul, Submodule.coe_subtype, coe_standardPolytabloidBasisRing,
    baseChangeOfMulActionEquiv_tmul_polytabloid, one_smul]

/-- **Canonical `S_n`-equivariant base-change equivalence on diagram-indexed Specht modules**:
`S ⊗[R] S_R^μ ≃ S_S^μ`, sending `1 ⊗ₜ e_t^R ↦ e_t^S` for every tableau `t`. -/
noncomputable def spechtSubrepresentationBaseChangeEquiv (μ : YoungDiagram) :
    _root_.Representation.Equiv
      (_root_.Representation.baseChange S (spechtSubrepresentation (R := R) μ).toRepresentation)
      (spechtSubrepresentation (R := S) μ).toRepresentation :=
  _root_.Representation.Equiv.mk
    (((standardPolytabloidBasisRing R μ).baseChange S).equiv
      (standardPolytabloidBasisRing S μ) (Equiv.refl _))
    fun σ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      have hcompat := fun y ↦ LinearMap.congr_fun (spechtBaseChange_basis_compat R S μ) y
      have hinter := LinearMap.congr_fun ((spechtBaseChangeAmbient R S μ).isIntertwining' σ) x
      exact (hcompat ((_root_.Representation.baseChange S
          (spechtSubrepresentation (R := R) μ).toRepresentation σ) x)).trans <|
        hinter.trans <| congrArg ((permutationModule (R := S) (shapePartition μ)).ρ σ)
          (hcompat x).symm

/-- Ambient formula for `spechtSubrepresentationBaseChangeEquiv` in `M_S^μ`. -/
theorem coe_spechtSubrepresentationBaseChangeEquiv (μ : YoungDiagram)
    (x : S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (spechtSubrepresentationBaseChangeEquiv R S μ x :
        (permutationModule (R := S) (shapePartition μ)).V) =
      baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card))
        (Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
        ((spechtSubrepresentation (R := R) μ).toSubmodule.subtype.baseChange S x) :=
  (LinearMap.congr_fun (spechtBaseChange_basis_compat R S μ) x).trans
    (spechtBaseChangeAmbient_apply R S μ x)

/-- For every tableau `t`, `spechtSubrepresentationBaseChangeEquiv` maps `a ⊗ₜ e_t^R` to
`a • e_t^S`. -/
@[simp]
theorem spechtSubrepresentationBaseChangeEquiv_tmul_polytabloid {μ : YoungDiagram} (a : S)
    (t : YoungTableau μ) :
    spechtSubrepresentationBaseChangeEquiv R S μ
        (a ⊗ₜ[R] ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) =
      a • ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  apply Subtype.ext; rw [coe_spechtSubrepresentationBaseChangeEquiv]
  simpa only [LinearMap.baseChange_tmul, Submodule.coe_subtype, SetLike.val_smul] using
    baseChangeOfMulActionEquiv_tmul_polytabloid R S a t

/-- **Canonical `S_n`-equivariant base-change equivalence on `spechtModule μ`**. -/
noncomputable def spechtModuleBaseChangeRepEquiv {n : ℕ} (μ : n.Partition) :
    _root_.Representation.Equiv (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)
      (spechtModule (R := S) μ).ρ :=
  _root_.Representation.Equiv.mk
    (spechtSubrepresentationBaseChangeEquiv R S (YoungDiagram.ofPartition μ)).toLinearEquiv
    fun σ ↦ by
      have h := (spechtSubrepresentationBaseChangeEquiv R S
        (YoungDiagram.ofPartition μ)).isIntertwining'
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom σ)
      simpa only [FDRep.of_ρ', _root_.Representation.baseChange_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom] using h

/-- For every tableau `t`, `spechtModuleBaseChangeRepEquiv` sends `a ⊗ₜ e_t^R` to `a • e_t^S`. -/
@[simp]
theorem spechtModuleBaseChangeRepEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition) (a : S)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBaseChangeRepEquiv R S μ
        (a ⊗ₜ[R] (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
          (spechtModule (R := R) μ).V)) =
      a • (⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ :
        (spechtModule (R := S) μ).V) :=
  spechtSubrepresentationBaseChangeEquiv_tmul_polytabloid R S a t

/-- **Canonical `S[S_n]`-linear base-change isomorphism** `(S ⊗[R] S_R^μ) ≃ₗ[S[S_n]] S_S^μ`. -/
noncomputable def spechtModuleBaseChangeEquiv {n : ℕ} (μ : n.Partition) :
    _root_.Representation.asModule
        (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)
      ≃ₗ[S[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtModule (R := S) μ).ρ :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv (spechtModuleBaseChangeRepEquiv R S μ)

/-- `spechtModuleBaseChangeEquiv` sends `a ⊗ₜ e_t^R` to `a • e_t^S` for every tableau `t`. -/
theorem spechtModuleBaseChangeEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition) (a : S)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBaseChangeEquiv R S μ
        ((_root_.Representation.asModuleEquiv
            (_root_.Representation.baseChange S (spechtModule (R := R) μ).ρ)).symm
          (a ⊗ₜ[R] (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            (spechtModule (R := R) μ).V))) =
      (_root_.Representation.asModuleEquiv (spechtModule (R := S) μ).ρ).symm
        (a • (⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ :
          (spechtModule (R := S) μ).V)) := by
  rw [spechtModuleBaseChangeEquiv, TauCeti.Representation.asModuleLinearEquivOfEquiv_apply,
    LinearEquiv.apply_symm_apply, spechtModuleBaseChangeRepEquiv_tmul_polytabloid]

/-! #### Balanced-Extension Compatibility (`S[S_n] ⊗_{R[S_n]} S_R^μ ≃ S_S^μ`) -/

private theorem algebraMap_monoidAlgebra_eq_single (A : Type*) [CommSemiring A] {G : Type*}
    [Monoid G] (a : A) : algebraMap A A[G] a = MonoidAlgebra.single (1 : G) a := by
  rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]

private noncomputable def balancedExtensionAsModuleEquivBaseChange {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : _root_.Representation R G V) :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap R S)) ρ.asModule
      ≃ₗ[S[G]] (_root_.Representation.baseChange S ρ).asModule := by
  let φ : R[G] →+* S[G] := MonoidAlgebra.mapRingHom G (algebraMap R S)
  let ρS := _root_.Representation.baseChange S ρ
  have hφ_alg (r : R) : φ (algebraMap R R[G] r) = algebraMap S S[G] (algebraMap R S r) := by
    rw [algebraMap_monoidAlgebra_eq_single, MonoidAlgebra.mapRingHom_single,
      algebraMap_monoidAlgebra_eq_single]
  let gSem : ρ.asModule →ₛₗ[φ] ρS.asModule :=
    { toFun := fun v ↦ ρS.asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v)
      map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add, map_add]
      map_smul' := fun a v ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, map_zero, map_zero, TensorProduct.tmul_zero, map_zero, zero_smul]
        | add _ _ hx hy =>
          rw [add_smul, map_add, TensorProduct.tmul_add, map_add, hx, hy, map_add, add_smul]
        | single g r =>
          apply ρS.asModuleEquiv.injective
          rw [LinearEquiv.apply_symm_apply, _root_.Representation.asModuleEquiv_map_smul,
            _root_.Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
            MonoidAlgebra.mapRingHom_single, _root_.Representation.asAlgebraHom_single,
            _root_.Representation.asAlgebraHom_single, _root_.Representation.baseChange_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  let fwd : BalancedExtension φ ρ.asModule →ₗ[S[G]] ρS.asModule := BalancedExtension.lift gSem
  let : Module R (BalancedExtension φ ρ.asModule) :=
    Module.compHom _ ((algebraMap S S[G]).comp (algebraMap R S))
  have hsymm_smul (r : R) (v : V) :
      ρ.asModuleEquiv.symm (r • v) = algebraMap R R[G] r • ρ.asModuleEquiv.symm v :=
    ρ.asModuleEquiv.injective <| by
      rw [LinearEquiv.apply_symm_apply, _root_.Representation.asModuleEquiv_map_smul,
        LinearEquiv.apply_symm_apply, AlgHom.commutes, Module.algebraMap_end_apply]
  let invR : (S ⊗[R] V) →ₗ[R] BalancedExtension φ ρ.asModule := TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun v ↦ BalancedExtension.tmul φ (algebraMap S S[G] s) (ρ.asModuleEquiv.symm v)
          map_add' := fun _ _ ↦ by rw [map_add, BalancedExtension.tmul_add]
          map_smul' := fun r v ↦ by
            rw [hsymm_smul, BalancedExtension.tmul_smul, hφ_alg, ← map_mul, mul_comm, map_mul,
              ← BalancedExtension.smul_tmul]; rfl }
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun _ ↦ by
        change BalancedExtension.tmul φ (algebraMap S S[G] (s₁ + s₂)) _ = _
        rw [map_add, BalancedExtension.add_tmul]; rfl
      map_smul' := fun r s ↦ LinearMap.ext fun _ ↦ by
        change BalancedExtension.tmul φ (algebraMap S S[G] (r • s)) _ =
          algebraMap S S[G] (algebraMap R S r) • _
        rw [Algebra.smul_def, map_mul, ← BalancedExtension.smul_tmul]; rfl }
  let inv : ρS.asModule →ₗ[S[G]] BalancedExtension φ ρ.asModule :=
    { toFun := fun x ↦ invR (ρS.asModuleEquiv x)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a x ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [RingHom.id_apply, zero_smul, map_zero, map_zero, zero_smul]
        | add _ _ h₁ h₂ =>
          rw [RingHom.id_apply, add_smul, map_add, map_add, h₁, h₂, RingHom.id_apply,
            RingHom.id_apply, add_smul]
        | single g s =>
          rw [RingHom.id_apply, _root_.Representation.asModuleEquiv_map_smul]
          induction ρS.asModuleEquiv x using TensorProduct.inductionOn with
          | tmul s' v =>
            simp only [ρS, _root_.Representation.asAlgebraHom_single, LinearMap.smul_apply,
              _root_.Representation.baseChange_apply, LinearMap.baseChange_tmul,
              TensorProduct.smul_tmul', smul_eq_mul, invR, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [_root_.Representation.asModuleEquiv_symm_map_rho, BalancedExtension.tmul_smul,
              BalancedExtension.smul_tmul, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
              map_one, algebraMap_monoidAlgebra_eq_single, algebraMap_monoidAlgebra_eq_single,
              MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
              mul_one]
          | add _ _ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, map_add, smul_add] }
  have hinv_tmul (s : S) (v : V) : inv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] v)) =
      BalancedExtension.tmul φ (algebraMap S S[G] s) (ρ.asModuleEquiv.symm v) := by
    change invR (ρS.asModuleEquiv (ρS.asModuleEquiv.symm (s ⊗ₜ[R] v))) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x ↦ ρS.asModuleEquiv.injective ?_)
    (BalancedExtension.hom_ext fun v ↦ ?_)
  · generalize hy : ρS.asModuleEquiv x = y
    rw [show x = ρS.asModuleEquiv.symm y by rw [← hy, LinearEquiv.symm_apply_apply]]; clear hy x
    induction y using TensorProduct.inductionOn with
    | tmul s v =>
      rw [LinearMap.comp_apply, hinv_tmul]
      change ρS.asModuleEquiv (BalancedExtension.lift gSem _) = _
      rw [BalancedExtension.lift_tmul, _root_.Representation.asModuleEquiv_map_smul,
        AlgHom.commutes]
      change s • ρS.asModuleEquiv (ρS.asModuleEquiv.symm
        (1 ⊗ₜ[R] ρ.asModuleEquiv (ρ.asModuleEquiv.symm v))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  · rw [LinearMap.comp_apply, LinearMap.id_apply]
    change inv (BalancedExtension.lift gSem (BalancedExtension.tmul φ 1 v)) = _
    rw [BalancedExtension.lift_tmul, one_smul]
    change inv (ρS.asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v)) = _
    rw [hinv_tmul, map_one, LinearEquiv.symm_apply_apply]

private theorem balancedExtensionAsModuleEquivBaseChange_tmul_one {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : _root_.Representation R G V) (v : ρ.asModule) :
    balancedExtensionAsModuleEquivBaseChange R S ρ
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap R S)) 1 v) =
      (_root_.Representation.baseChange S ρ).asModuleEquiv.symm (1 ⊗ₜ[R] ρ.asModuleEquiv v) := by
  change BalancedExtension.lift _ (BalancedExtension.tmul _ 1 v) = _
  rw [BalancedExtension.lift_tmul, one_smul]; rfl

/-- **Balanced-extension base-change isomorphism** `S[S_n] ⊗_{R[S_n]} S_R^μ ≃ₗ[S[S_n]] S_S^μ`. -/
noncomputable def spechtModuleBalancedExtensionEquiv {n : ℕ} (μ : n.Partition) :
    BalancedExtension (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R S))
        (_root_.Representation.asModule (spechtModule (R := R) μ).ρ)
      ≃ₗ[S[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtModule (R := S) μ).ρ :=
  (balancedExtensionAsModuleEquivBaseChange R S (spechtModule (R := R) μ).ρ).trans
    (spechtModuleBaseChangeEquiv R S μ)

/-- `spechtModuleBalancedExtensionEquiv` maps `1 ⊗ e_t^R` to `e_t^S` for every tableau `t`. -/
theorem spechtModuleBalancedExtensionEquiv_tmul_polytabloid {n : ℕ} (μ : n.Partition)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleBalancedExtensionEquiv R S μ
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (algebraMap R S)) 1
          ((_root_.Representation.asModuleEquiv (spechtModule (R := R) μ).ρ).symm
            ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩)) =
      (_root_.Representation.asModuleEquiv (spechtModule (R := S) μ).ρ).symm
        ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  rw [spechtModuleBalancedExtensionEquiv, LinearEquiv.trans_apply,
    balancedExtensionAsModuleEquivBaseChange_tmul_one, LinearEquiv.apply_symm_apply,
    spechtModuleBaseChangeEquiv_tmul_polytabloid, one_smul]

end BaseChange

/-- Categorical `FDRep` base-change isomorphism `(baseChangeFDRep S).obj S_R^μ ≅ S_S^μ`. -/
@[expose] noncomputable def spechtModuleBaseChangeFDRepIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (μ : n.Partition) :
    (baseChangeFDRep S).obj (spechtModule (R := R) μ) ≅ spechtModule (R := S) μ :=
  (spechtModuleBaseChangeRepEquiv R S μ).toLinearEquiv.toFDRepIso fun g x ↦ by
    have h := LinearMap.congr_fun ((spechtModuleBaseChangeRepEquiv R S μ).isIntertwining' g) x
    have hρ : ((baseChangeFDRep S).obj (spechtModule (R := R) μ)).ρ =
        _root_.Representation.baseChange S (spechtModule (R := R) μ).ρ := FDRep.of_ρ' _
    rw [hρ]; exact h

/-! #### Quotient Reduction Isomorphism (`S_R^μ ⧸ (I • ⊤) ≃ S_k^μ`) -/

section QuotientReduction

variable (R : Type u) (k : Type v) [CommRing R] [CommRing k] [Algebra R k]

/-- **Quotient reduction isomorphism (`Representation.Equiv` form)**: when `algebraMap R k` is
surjective with kernel `I`, `S_R^μ ⧸ (I • ⊤)` is equivariantly isomorphic to `S_k^μ`. -/
noncomputable def spechtModuleQuotientRepEquiv {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I) :
    _root_.Representation.Equiv
      (_root_.Representation.quotientSMulTop (spechtModule (R := R) μ).ρ I)
      (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) := by
  let V := (spechtModule (R := R) μ).V
  let eRk : (R ⧸ I) ≃ₐ[R] k := (Ideal.quotientEquivAlgOfEq R hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) hsurj)
  let e : (V ⧸ (I • (⊤ : Submodule R V))) ≃ₗ[R] (spechtModule (R := k) μ).V :=
    (TensorProduct.quotTensorEquivQuotSMul V I).symm ≪≫ₗ
      TensorProduct.congr eRk.toLinearEquiv (LinearEquiv.refl R V) ≪≫ₗ
      (spechtModuleBaseChangeRepEquiv R k μ).toLinearEquiv.restrictScalars R
  have he_mk (y : V) :
      e (Submodule.Quotient.mk y) = spechtModuleBaseChangeRepEquiv R k μ (1 ⊗ₜ[R] y) := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
      TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv, map_one, LinearEquiv.refl_apply,
      LinearEquiv.restrictScalars_apply, _root_.Representation.Equiv.toLinearEquiv_apply,
      _root_.Representation.Equiv.coe_toIntertwiningMap]
  refine _root_.Representation.Equiv.mk e fun σ ↦ LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x =>
  have h := LinearMap.congr_fun ((spechtModuleBaseChangeRepEquiv R k μ).isIntertwining' σ)
    (1 ⊗ₜ[R] x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    _root_.Representation.Equiv.coe_toLinearMap, _root_.Representation.baseChange_apply,
    LinearMap.baseChange_tmul, _root_.Representation.restrictScalars_apply,
    LinearMap.restrictScalars_apply, _root_.Representation.quotientSMulTop_apply_mk, he_mk] using h

/-- `spechtModuleQuotientRepEquiv` sends the class of `polytabloid_R t` to `polytabloid_k t`. -/
@[simp]
theorem spechtModuleQuotientRepEquiv_mk_polytabloid {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    spechtModuleQuotientRepEquiv R k μ I hsurj hker
        (Submodule.Quotient.mk
          (⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩ :
            (spechtModule (R := R) μ).V)) =
      (⟨polytabloid (R := k) t, polytabloid_mem_spechtSubrepresentation t⟩ :
        (spechtModule (R := k) μ).V) := by
  simp only [spechtModuleQuotientRepEquiv, _root_.Representation.Equiv.mk_apply,
    LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    TensorProduct.congr_tmul, AlgEquiv.coe_toLinearEquiv, map_one, LinearEquiv.refl_apply,
    LinearEquiv.restrictScalars_apply, _root_.Representation.Equiv.toLinearEquiv_apply,
    _root_.Representation.Equiv.coe_toIntertwiningMap]
  exact (spechtModuleBaseChangeRepEquiv_tmul_polytabloid R k μ 1 t).trans (one_smul _ _)

/-- **Quotient reduction isomorphism (`R[S_n]`-module form)**. -/
@[expose] noncomputable def spechtModuleQuotientEquiv {n : ℕ} (μ : n.Partition) (I : Ideal R)
    (hsurj : Function.Surjective (algebraMap R k)) (hker : RingHom.ker (algebraMap R k) = I) :
    _root_.Representation.asModule
        (_root_.Representation.quotientSMulTop (spechtModule (R := R) μ).ρ I)
      ≃ₗ[R[Equiv.Perm (Fin n)]] _root_.Representation.asModule
        (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv
    (spechtModuleQuotientRepEquiv R k μ I hsurj hker)

/-- **Principal-ideal quotient reduction isomorphism** (`QuotSMulTop r`). -/
@[expose] noncomputable def spechtModuleQuotSMulTopEquiv {n : ℕ} (μ : n.Partition) {r : R}
    (hsurj : Function.Surjective (algebraMap R k))
    (hker : RingHom.ker (algebraMap R k) = Ideal.span {r}) :
    _root_.Representation.Equiv (_root_.Representation.quotSMulTop (spechtModule (R := R) μ).ρ r)
      (_root_.Representation.restrictScalars R (spechtModule (R := k) μ).ρ) :=
  (_root_.Representation.quotientSMulTopSpanSingletonEquiv (spechtModule (R := R) μ).ρ r).symm.trans
    (spechtModuleQuotientRepEquiv R k μ (Ideal.span {r}) hsurj hker)

end QuotientReduction

/-! #### Absolute Simplicity over Any Field of Characteristic Zero -/

section CharZeroSimple
variable (K : Type u) [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, `End_{K[S_n]}(S_K^μ)` is one-dimensional. -/
theorem finrank_intertwiningMap_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    Module.finrank K
        (_root_.Representation.IntertwiningMap (spechtModule (R := K) μ).ρ
          (spechtModule (R := K) μ).ρ) = 1 := by
  let e := spechtModuleBaseChangeRepEquiv ℚ K μ
  let eHom : _root_.Representation.IntertwiningMap
        (_root_.Representation.baseChange K (spechtModule (R := ℚ) μ).ρ)
        (_root_.Representation.baseChange K (spechtModule (R := ℚ) μ).ρ) ≃ₗ[K]
      _root_.Representation.IntertwiningMap (spechtModule (R := K) μ).ρ
        (spechtModule (R := K) μ).ρ :=
    { toFun := fun f ↦ (e.toIntertwiningMap.comp f).comp e.symm.toIntertwiningMap
      invFun := fun f ↦ (e.symm.toIntertwiningMap.comp f).comp e.toIntertwiningMap
      map_add' := fun f g ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        map_add e (f (e.symm x)) (g (e.symm x)))
      map_smul' := fun c f ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        map_smul e c (f (e.symm x)))
      left_inv := fun _ ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [_root_.Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
          _root_.Representation.IntertwiningMap.coe_toLinearMap,
          _root_.Representation.Equiv.coe_toIntertwiningMap,
          _root_.Representation.Equiv.symm_apply_apply])
      right_inv := fun _ ↦ _root_.Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by
        simp only [_root_.Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
          _root_.Representation.IntertwiningMap.coe_toLinearMap,
          _root_.Representation.Equiv.coe_toIntertwiningMap,
          _root_.Representation.Equiv.apply_symm_apply]) }
  rw [← eHom.finrank_eq, _root_.Representation.finrank_intertwiningMap_baseChange,
    (spechtModuleIntertwiningEndAlgEquiv μ).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Over any field `K` of characteristic zero, `spechtModule (R := K) μ` is irreducible. -/
theorem isIrreducible_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    _root_.Representation.IsIrreducible (spechtModule (R := K) μ).ρ := by
  have : NeZero (Nat.card (Equiv.Perm (Fin n)) : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact _root_.Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (finrank_intertwiningMap_spechtModule_of_charZero K μ)

/-- Over any field `K` of characteristic zero, `S_K^μ` is a simple `K[S_n]`-module. -/
theorem isSimpleModule_spechtModule_of_charZero {n : ℕ} (μ : n.Partition) :
    IsSimpleModule K[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := K) μ).ρ) :=
  (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mp
    (isIrreducible_spechtModule_of_charZero K μ)

/-- **Absolute simplicity**: over any characteristic-zero field `K`, every `K[S_n]`-linear
endomorphism of `spechtModule (R := K) μ` is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_end_spechtModule_of_charZero {n : ℕ} (μ : n.Partition)
    (f : _root_.Representation.asModule (spechtModule (R := K) μ).ρ →ₗ[K[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtModule (R := K) μ).ρ) :
    ∃ c : K, f = c • LinearMap.id := by
  have hfin : Module.finrank K (Module.End K[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := K) μ).ρ)) = 1 := by
    rw [← (_root_.Representation.IntertwiningMap.equivAlgEnd
      (ρ := (spechtModule (R := K) μ).ρ)).toLinearEquiv.finrank_eq]
    exact finrank_intertwiningMap_spechtModule_of_charZero K μ
  have : Nontrivial (_root_.Representation.asModule (spechtModule (R := K) μ).ρ) :=
    (isSimpleModule_spechtModule_of_charZero K μ).nontrivial
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (LinearMap.id : Module.End K[Equiv.Perm (Fin n)] _) fun h0 ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : _root_.Representation.asModule (spechtModule (R := K) μ).ρ)
      exact hx (congrArg (fun g : Module.End _ _ ↦ g x) h0)).mp hfin f
  exact ⟨c, hc.symm⟩

end CharZeroSimple

/-! ### Part 3: Arbitrary-Characteristic James Lemma, Submodule Theorem, Simple Head, Dominance -/

section ArbitraryCharJames

section RingJames
variable (R : Type u) [CommRing R]

/-- **Arbitrary-ring column-antisymmetrizer vanishing** (including characteristic `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ) {p : Equiv.Perm (Fin lam.card)}
    (hp : p ∈ colSubgroup t) (hsign : Equiv.Perm.sign p = -1) (hfix : p • q = q) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q (1 : R)) = 0 := by
  classical
  have hmap := congrArg (permModuleScalarMap ℤ R μ) (by
    rw [columnAntisymmetrizer_eq_subgroupCharSum]
    exact asAlgebraHom_subgroupCharSum_apply_eq_zero _ _
      (nsmul_right_injective_monoidAlgebra_int two_ne_zero) _ hp (by simp [hsign])
      (by rw [Representation.ofMulAction_single, hfix]) :
    (permutationModule (R := ℤ) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := ℤ) t)
      (MonoidAlgebra.single q (1 : ℤ)) = 0)
  rw [permModuleScalarMap_asAlgebraHom_columnAntisymmetrizer, permModuleScalarMap_single, map_one,
    map_zero] at hmap; exact hmap

/-- **Row-meets-column-twice vanishing over any commutative ring `R`** (including char `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_zero_of_rowMeetsColumnTwice {μ : YoungDiagram}
    (s t : YoungTableau μ) (h : RowMeetsColumnTwice s t) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single (tabloid s) (1 : R)) = 0 := by
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def _ _).mp h
  exact asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring R t (shapePartition μ) (tabloid s)
    (swap_mem_colSubgroup hcol) (Equiv.Perm.sign_swap hxy)
    (smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow))

/-- **Exact James Lemma 4.6 on a tabloid over any commutative ring `R`** (including char `2`):
`b_t • {s} = ⟨e_t, {s}⟩ • e_t`. -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_tabloidForm_smul_polytabloid {μ : YoungDiagram}
    (t : YoungTableau μ) (X : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single X (1 : R)) =
      tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t)
          (MonoidAlgebra.single X (1 : R)) • polytabloid (R := R) t := by
  classical
  obtain ⟨s, rfl⟩ := tabloid_surjective X
  by_cases h : RowMeetsColumnTwice s t
  · rw [asAlgebraHom_columnAntisymmetrizer_single_eq_zero_of_rowMeetsColumnTwice R s t h]
    have hcoeff : (polytabloid (R := R) t).coeff (tabloid s) = 0 :=
      polytabloid_coeff_eq_zero_of_forall_ne t fun q hq hqtab ↦ by
        obtain ⟨x, y, hxy, hrow, hcol⟩ := (rowMeetsColumnTwice_def _ _).mp h
        have hri : rowIndex (relabel q t) = rowIndex s :=
          tabloid_eq_iff_rowIndex_eq.mp (by rw [tabloid_relabel, hqtab])
        have hrx : rowIndex t (q⁻¹ x) = rowIndex t (q⁻¹ y) := by
          have hx := congrFun hri x; have hy := congrFun hri y
          rw [rowIndex_relabel] at hx hy; exact hx.trans (hrow.trans hy.symm)
        have hqinv := mem_colSubgroup.mp (inv_mem hq)
        exact hxy (q⁻¹.injective (rowIndex_colIndex_injective t
          (Prod.ext hrx ((hqinv x).trans (hcol.trans (hqinv y).symm)))))
    rw [tabloidForm, permutationForm_single_right, hcoeff, zero_mul, zero_smul]
  · obtain ⟨σ, rfl⟩ := exists_relabel_eq t s
    rw [rowMeetsColumnTwice_relabel_left_iff] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice h)
    have htab : tabloid (relabel σ t) = q⁻¹ • tabloid t := by
      rw [tabloid_relabel, show σ = q⁻¹ * p⁻¹ by rw [← mul_inv_rev, hpq, inv_inv], mul_smul,
        smul_tabloid_eq_self_iff.mpr (inv_mem (SetLike.mem_coe.mp hp))]
    have hqinv : q⁻¹ ∈ colSubgroup t := inv_mem (SetLike.mem_coe.mp hq)
    rw [htab, tabloidForm, permutationForm_single_right, mul_one,
      polytabloid_coeff_smul_tabloid (R := R) t ⟨q⁻¹, hqinv⟩,
      ← Representation.ofMulAction_single (k := R) q⁻¹ (tabloid t) (1 : R),
      ← _root_.Representation.asAlgebraHom_single_one
        (permutationModule (R := R) (shapePartition μ)).ρ,
      ← mul_apply_eq_comp, ← map_mul, mul_columnAntisymmetrizer_right t ⟨q⁻¹, hqinv⟩,
      map_smul, LinearMap.smul_apply, ← polytabloid_def]

/-- **Exact James Lemma 4.6 over any commutative ring `R`** (including char `2`):
`b_t • v = ⟨e_t, v⟩ • e_t` for every vector `v ∈ M_R^μ`. -/
theorem asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid {μ : YoungDiagram}
    (t : YoungTableau μ) (v : (permutationModule (R := R) (shapePartition μ)).V) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (columnAntisymmetrizer (R := R) t) v =
      tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t) v •
        polytabloid (R := R) t := by
  have hv : v ∈ Submodule.span R (Set.range (permutationModuleBasis (R := R) (shapePartition μ))) :=
    by rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨X, rfl⟩ := hw; rw [MonoidAlgebra.basis_apply]
    exact asAlgebraHom_columnAntisymmetrizer_single_eq_tabloidForm_smul_polytabloid R t X
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, smul_eq_mul, mul_smul, hx]

/-- Existential form of James's Lemma 4.6 over any commutative ring `R`. -/
theorem exists_eq_smul_polytabloid_ring {μ : YoungDiagram} (t : YoungTableau μ)
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    ∃ c : R,
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (columnAntisymmetrizer (R := R) t) v = c • polytabloid (R := R) t :=
  ⟨tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t) v,
    asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid R t v⟩

/-- **The radical subrepresentation** `rad(S_R^μ) = S_R^μ ∩ (S_R^μ)ᗮ`. -/
noncomputable def spechtModuleRadical {n : ℕ} (μ : n.Partition) :
    Subrepresentation (spechtModule (R := R) μ).ρ where
  toSubmodule := (spechtModuleForm (R := R) μ).orthogonal ⊤
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢; intro w _
    have hinv := (isInvariantForm_spechtModuleForm (R := R) μ).apply g
      ((spechtModule (R := R) μ).ρ g⁻¹ w) v
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at hinv
    rw [hinv]; exact hv _ Submodule.mem_top

/-- Membership in `spechtModuleRadical R μ` is orthogonality to every vector of `S_R^μ`. -/
@[simp]
theorem mem_spechtModuleRadical_iff {n : ℕ} (μ : n.Partition) (v : spechtModule (R := R) μ) :
    v ∈ spechtModuleRadical R μ ↔ ∀ w : spechtModule (R := R) μ, spechtModuleForm μ w v = 0 := by
  change v ∈ (spechtModuleForm (R := R) μ).orthogonal ⊤ ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; simp

/-- The radical of `S_R^μ` is proper iff some pair of polytabloids pairs non-trivially. -/
theorem spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero {n : ℕ} (μ : n.Partition) :
    spechtModuleRadical R μ ≠ ⊤ ↔
      ∃ t₁ t₂ : YoungTableau (YoungDiagram.ofPartition μ),
        tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition μ))
          (polytabloid (R := R) t₁) (polytabloid (R := R) t₂) ≠ 0 := by
  let D := YoungDiagram.ofPartition μ
  constructor
  · intro hne; by_contra hzero; push Not at hzero; apply hne
    have hbilin : ∀ x ∈ Submodule.span R (Set.range (polytabloid (R := R) (μ := D))),
        ∀ y ∈ Submodule.span R (Set.range (polytabloid (R := R) (μ := D))),
        tabloidForm (R := R) (shapePartition D) x y = 0 := fun x hx y hy ↦ by
      induction hx using Submodule.span_induction with
      | mem _ hx' =>
        obtain ⟨t₁, rfl⟩ := hx'
        induction hy using Submodule.span_induction with
        | mem _ hy' => obtain ⟨t₂, rfl⟩ := hy'; exact hzero t₁ t₂
        | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h => simp [h]
      | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h => simp [h]
    refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro v _
    rw [Subrepresentation.mem_toSubmodule, mem_spechtModuleRadical_iff]; intro w
    rw [spechtModuleForm_apply]
    exact hbilin w.val (by rw [← spechtSubrepresentation_toSubmodule]; exact w.property) v.val
      (by rw [← spechtSubrepresentation_toSubmodule]; exact v.property)
  · rintro ⟨t₁, t₂, hne⟩ htop
    have h0 := (mem_spechtModuleRadical_iff R μ
      ⟨polytabloid (R := R) t₂, polytabloid_mem_spechtSubrepresentation t₂⟩).mp
      (htop.symm ▸ Submodule.mem_top)
      ⟨polytabloid (R := R) t₁, polytabloid_mem_spechtSubrepresentation t₁⟩
    rw [spechtModuleForm_apply] at h0; exact hne h0

/-- **Arbitrary-ring James Dominance Lemma (tabloid form)** (including char `2`). -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_single_ne_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ)
    (h : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q (1 : R)) ≠ 0) :
    (shapePartition lam).Dominates μ :=
  dominates_of_forall_swap_smul_ne t μ q fun _ _ hxy hcol hfix ↦
    h (asAlgebraHom_columnAntisymmetrizer_single_eq_zero_ring R t μ q
      (swap_mem_colSubgroup hcol) (Equiv.Perm.sign_swap hxy) hfix)

/-- **Arbitrary-ring James Dominance Lemma**: if `shapePartition lam` does not dominate `μ`, then
`b_t` annihilates `M_R^μ` over any commutative ring `R` (including char `2`). -/
theorem asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (h : ¬ (shapePartition lam).Dominates μ)
    (v : (permutationModule (R := R) μ).V) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v = 0 := by
  have hv : v ∈ Submodule.span R (Set.range (permutationModuleBasis (R := R) μ)) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨q, rfl⟩ := hw; rw [MonoidAlgebra.basis_apply]
    exact by_contra fun hne ↦
      h (dominates_of_asAlgebraHom_columnAntisymmetrizer_single_ne_zero_ring R t μ q hne)
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

/-- Contrapositive of the arbitrary-ring James Dominance Lemma for any vector in `M_R^μ`. -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero_ring {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) {v : (permutationModule (R := R) μ).V}
    (hv : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v ≠ 0) :
    (shapePartition lam).Dominates μ :=
  by_contra fun h ↦
    hv (asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring R t μ h v)

end RingJames

section FieldJames
variable (k : Type u) [Field k]

/-- **James's Submodule Theorem over an arbitrary field `k`** (including characteristic `2`):
every subrepresentation `U` of `M_k^μ` satisfies either `S_k^μ ≤ U` or `U ≤ (S_k^μ)ᗮ`. -/
theorem spechtSubrepresentation_le_or_le_orthogonal_field (μ : YoungDiagram)
    (U : Subrepresentation (permutationModule (R := k) (shapePartition μ)).ρ) :
    spechtSubrepresentation (R := k) μ ≤ U ∨
      U ≤ orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ) := by
  by_cases horth : U ≤ orthogonalSubrepresentation (spechtSubrepresentation (R := k) μ)
  · exact Or.inr horth
  · refine Or.inl ?_
    obtain ⟨t, v, hvU, hne⟩ : ∃ (t : YoungTableau μ)
        (v : (permutationModule (R := k) (shapePartition μ)).V), v ∈ U.toSubmodule ∧
        tabloidForm (R := k) (shapePartition μ) (polytabloid (R := k) t) v ≠ 0 := by
      by_contra hnone; push Not at hnone; apply horth
      rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
      intro v hv; rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro w hw
      rw [spechtSubrepresentation_toSubmodule] at hw
      induction hw using Submodule.span_induction with
      | mem _ hx => obtain ⟨t, rfl⟩ := hx; exact hnone t v hv
      | zero => simp | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
    set c : k := tabloidForm (R := k) (shapePartition μ) (polytabloid (R := k) t) v
    have hmem : polytabloid (R := k) t ∈ U.toSubmodule := by
      have hsmul : c • polytabloid (R := k) t ∈ U.toSubmodule := by
        rw [← asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid k t v]
        exact _root_.Representation.asAlgebraHom_mem_of_forall_mem _ U.toSubmodule
          (fun g _ hv ↦ U.apply_mem_toSubmodule g hv) v hvU (columnAntisymmetrizer (R := k) t)
      have hinv := U.toSubmodule.smul_mem c⁻¹ hsmul
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, spechtSubrepresentation_eq_span_orbit t,
      Submodule.span_le]
    rintro _ ⟨σ, rfl⟩; exact U.apply_mem_toSubmodule σ hmem

/-- **Every proper subrepresentation of `spechtModule (R := k) μ` lies in the radical**. -/
theorem le_spechtModuleRadical_of_lt_top {n : ℕ} (μ : n.Partition)
    {U : Subrepresentation (spechtModule (R := k) μ).ρ} (hU : U < ⊤) :
    U ≤ spechtModuleRadical k μ := by
  let D := YoungDiagram.ofPartition μ
  let eG := (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom
  let Uamb : Subrepresentation (permutationModule (R := k) (shapePartition D)).ρ :=
    { toSubmodule := U.toSubmodule.map (spechtSubrepresentation (R := k) D).toSubmodule.subtype
      apply_mem_toSubmodule g v hv := by
        obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
        refine Submodule.mem_map.mpr ⟨(spechtModule (R := k) μ).ρ (eG.symm g) u,
          U.apply_mem_toSubmodule (eG.symm g) hu, ?_⟩
        change ((spechtSubrepresentation (R := k) D).toRepresentation (eG (eG.symm g)) u :
            (permutationModule (R := k) (shapePartition D)).V) = _
        rw [MulEquiv.apply_symm_apply]; rfl }
  rcases spechtSubrepresentation_le_or_le_orthogonal_field k D Uamb with hle | horth
  · exfalso; apply hU.ne; apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]; intro x _
    obtain ⟨u, hu, hux⟩ := Submodule.mem_map.mp (hle x.property); exact Subtype.ext hux ▸ hu
  · intro u hu; rw [mem_spechtModuleRadical_iff]; intro w
    have hu' := horth (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [← Subrepresentation.mem_toSubmodule, toSubmodule_orthogonalSubrepresentation,
      LinearMap.BilinForm.mem_orthogonal_iff] at hu'
    rw [spechtModuleForm_apply]; exact hu' w.val w.property

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, the radical is a coatom of `spechtModule (R := k) μ`. -/
theorem isCoatom_spechtModuleRadical_of_ne_top {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) : IsCoatom (spechtModuleRadical k μ) :=
  ⟨hne, fun _ hgt ↦ by_contra fun htop ↦
    not_le_of_gt hgt (le_spechtModuleRadical_of_lt_top k μ (lt_top_iff_ne_top.mpr htop))⟩

/-- **Unique maximal subrepresentation**: whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtModuleRadical k μ`
is the unique maximal proper subrepresentation of `spechtModule (R := k) μ`. -/
theorem eq_spechtModuleRadical_of_isCoatom {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) {U : Subrepresentation (spechtModule (R := k) μ).ρ}
    (hU : IsCoatom U) : U = spechtModuleRadical k μ :=
  eq_of_le_of_not_lt (le_spechtModuleRadical_of_lt_top k μ (lt_top_iff_ne_top.mpr hU.1)) fun hlt ↦
    hne (hU.2 _ hlt)

/-- **James's head representation** `D_k^μ = S_k^μ ⧸ rad(S_k^μ)`. -/
noncomputable def spechtHead {n : ℕ} (μ : n.Partition) :
    _root_.Representation k (Equiv.Perm (Fin n))
      ((spechtModule (R := k) μ).V ⧸ (spechtModuleRadical k μ).toSubmodule) :=
  _root_.Representation.quotient (spechtModule (R := k) μ).ρ (spechtModuleRadical k μ).toSubmodule
    fun g _ hv ↦ (spechtModuleRadical k μ).apply_mem_toSubmodule g hv

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, the quotient `k[S_n]`-module `S_k^μ ⧸ rad(S_k^μ)` is simple. -/
theorem isSimpleModule_spechtModule_quotient_radical {n : ℕ} (μ : n.Partition)
    (hne : spechtModuleRadical k μ ≠ ⊤) :
    IsSimpleModule k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ ⧸
        (spechtModuleRadical k μ).asSubmodule) :=
  isSimpleModule_iff_isCoatom.mpr <|
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatom_iff _).mpr
      (isCoatom_spechtModuleRadical_of_ne_top k μ hne)
/-- Module equivalence identifying `(spechtHead k μ).asModule` with the Specht quotient. -/
@[expose] noncomputable def spechtHeadAsModuleEquivQuotient {n : ℕ} (μ : n.Partition) :
    _root_.Representation.asModule (spechtHead k μ) ≃ₗ[k[Equiv.Perm (Fin n)]]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ ⧸
        (spechtModuleRadical k μ).asSubmodule) := by
  let ρ : _root_.Representation k (Equiv.Perm (Fin n)) (spechtModule (R := k) μ).V :=
    (spechtModule (R := k) μ).ρ
  let S := spechtModuleRadical k μ; let ρq := spechtHead k μ
  let π : ρ.asModule →ₗ[k[Equiv.Perm (Fin n)]] ρq.asModule :=
    { toFun := fun x ↦ ρq.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x))
      map_add' := fun _ _ ↦ by rw [map_add, Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a x ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [RingHom.id_apply, zero_smul, map_zero, Submodule.Quotient.mk_zero, map_zero,
            zero_smul]
        | add _ _ h₁ h₂ =>
          rw [RingHom.id_apply, add_smul, map_add, Submodule.Quotient.mk_add, map_add, h₁, h₂,
            RingHom.id_apply, RingHom.id_apply, add_smul]
        | single g c =>
          apply ρq.asModuleEquiv.injective
          rw [RingHom.id_apply, LinearEquiv.apply_symm_apply,
            _root_.Representation.asModuleEquiv_map_smul,
            _root_.Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
            _root_.Representation.asAlgebraHom_single, _root_.Representation.asAlgebraHom_single,
            LinearMap.smul_apply, LinearMap.smul_apply, Submodule.Quotient.mk_smul]; rfl }
  refine ((Submodule.quotEquivOfEq _ _ (by
    ext x; rw [LinearMap.mem_ker]
    change ρq.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x)) = 0 ↔
      ρ.asModuleEquiv x ∈ S.toSubmodule
    rw [map_eq_zero_iff _ ρq.asModuleEquiv.symm.injective, Submodule.Quotient.mk_eq_zero] :
      LinearMap.ker π = S.asSubmodule)).symm.trans
    (LinearMap.quotKerEquivOfSurjective π fun y ↦ by
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective S.toSubmodule (ρq.asModuleEquiv y)
      refine ⟨ρ.asModuleEquiv.symm v, ρq.asModuleEquiv.injective ?_⟩
      change ρq.asModuleEquiv (ρq.asModuleEquiv.symm
        (Submodule.Quotient.mk (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v)))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hv])).symm

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtHead k μ` carries a simple `k[S_n]`-module. -/
theorem isSimpleModule_spechtHead {n : ℕ} (μ : n.Partition) (hne : spechtModuleRadical k μ ≠ ⊤) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (_root_.Representation.asModule (spechtHead k μ)) :=
  (spechtHeadAsModuleEquivQuotient k μ).isSimpleModule_iff.mpr
    (isSimpleModule_spechtModule_quotient_radical k μ hne)

/-- Whenever `rad(S_k^μ) ≠ S_k^μ`, `spechtHead k μ` is an irreducible representation. -/
theorem isIrreducible_spechtHead {n : ℕ} (μ : n.Partition) (hne : spechtModuleRadical k μ ≠ ⊤) :
    _root_.Representation.IsIrreducible (spechtHead k μ) :=
  (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    (isSimpleModule_spechtHead k μ hne)

end FieldJames
end ArbitraryCharJames

/-! ### Concrete Non-Vacuity Witnesses on `μ = (2, 1) ⊢ 3` over `ℤ` and `ZMod 2` -/

section NonVacuity

/-- Concrete witness: the integral Specht module `S_ℤ^{(2,1)}` has rank `2`. -/
theorem finrank_spechtModule_two_one_int :
    Module.finrank ℤ (spechtModule (R := ℤ) (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  rw [finrank_spechtModule_ring, ← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]

/-- Concrete witness in characteristic `2`: `S_{ZMod 2}^{(2,1)}` has dimension `2`. -/
theorem finrank_spechtModule_two_one_zmodTwo :
    Module.finrank (ZMod 2)
      (spechtModule (R := ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  rw [finrank_spechtModule_ring, ← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]

/-- Concrete witness in characteristic `2`: although every polytabloid of shape `(2, 1)` is
self-orthogonal mod `2`, two distinct polytabloids pair to `1`, so `rad(S_{ZMod 2}^{(2,1)}) ≠ ⊤`. -/
theorem spechtModuleRadical_two_one_zmodTwo_ne_top :
    spechtModuleRadical (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1) ≠ ⊤ := by
  classical
  let μ := TauCeti.Nat.Partition.singletonSecondRow 1; let D := YoungDiagram.ofPartition μ
  have h1 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_one 1
  have h2 := YoungDiagram.rowLen_ofPartition_singletonSecondRow_two 1
  obtain ⟨t⟩ := YoungTableau.nonempty D
  set a := firstColumnLabel h1 t with ha_def; set c := secondRowLabel h1 t with hc_def
  have hca : c ≠ a := secondRowLabel_ne_firstColumnLabel h1 t
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, c} : Finset (Fin D.card))) (t := Finset.univ)
    (by rw [Finset.card_pair hca.symm, Finset.card_univ, Fintype.card_fin,
      YoungDiagram.card_ofPartition μ]; omega)
  have hba : b ≠ a := fun h ↦ hb (by simp [h])
  have hbc : b ≠ c := fun h ↦ hb (by simp [h])
  let t' : YoungTableau D := relabel (Equiv.swap b c) t
  have hfc' : firstColumnLabel h1 t' = a := by
    rw [firstColumnLabel_relabel, Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm]
  have hsr' : secondRowLabel h1 t' = b := by rw [secondRowLabel_relabel, Equiv.swap_apply_right]
  have hne1 : tabloid t' ≠ tabloid t := fun h ↦
    hbc (by simpa [hsr'] using (tabloid_eq_iff_secondRowLabel_eq h1 h2).mp h)
  have hne2 : Equiv.swap a b • tabloid t' ≠ tabloid t := fun h ↦ by
    rw [← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2, secondRowLabel_relabel, hsr',
      Equiv.swap_apply_right] at h; exact hca.symm h
  have hne3 : tabloid t' ≠ Equiv.swap a c • tabloid t := fun h ↦ by
    rw [← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2, hsr', secondRowLabel_relabel,
      Equiv.swap_apply_right] at h; exact hba h
  have heq4 : Equiv.swap a b • tabloid t' = Equiv.swap a c • tabloid t := by
    rw [← tabloid_relabel, ← tabloid_relabel, tabloid_eq_iff_secondRowLabel_eq h1 h2,
      secondRowLabel_relabel, secondRowLabel_relabel, secondRowLabel_relabel,
      Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine (spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero (ZMod 2) μ).mpr ⟨t, t', ?_⟩
  rw [polytabloid_eq_single_sub_single (R := ZMod 2) h1 h2 t,
    polytabloid_eq_single_sub_single (R := ZMod 2) h1 h2 t', hfc', hsr', ← ha_def, ← hc_def]
  simp only [map_sub, LinearMap.sub_apply, tabloidForm, permutationForm_single_left,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne1.symm,
    ite_eq_right hne2.symm, ite_eq_right hne3.symm, ite_eq_left heq4.symm, mul_zero, mul_one,
    sub_zero, zero_sub, neg_neg]
  decide

/-- Concrete witness in characteristic `2`: `D_{ZMod 2}^{(2,1)}` is a simple
`(ZMod 2)[S_3]`-module. -/
theorem isSimpleModule_spechtHead_two_one_zmodTwo :
    IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)]
      (_root_.Representation.asModule
        (spechtHead (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1))) :=
  isSimpleModule_spechtHead (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)
    spechtModuleRadical_two_one_zmodTwo_ne_top

end NonVacuity
end RepresentationTheory.SymmetricGroup
