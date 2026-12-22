module

public import PaperLib.Algebra.Algebra.Length.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Hom

/-!
# Markova's Five Length-One Associative Algebra Types, Disjointness, and Isomorphism Classes

This module defines the five canonical Markova structural classes of finite-dimensional unital
associative algebras $A$ of length $l(A) = 1$ over an arbitrary field $F$, proves that every
algebra in any of the five classes has length $1$, establishes pairwise disjointness (and hence
pairwise non-isomorphism across distinct classes), classifies Type 4 and Type 5 algebras up to
$F$-algebra isomorphism by $F$-dimension, and constructs concrete non-vacuity witnesses for all five
types.

## Main declarations

- `Algebra.IsLengthOneAssocType1`, `Algebra.IsLengthOneAssocType2`,
  `Algebra.IsLengthOneAssocType3`, `Algebra.IsLengthOneAssocType4`,
  `Algebra.IsLengthOneAssocType5`: the five canonical structural predicates on a unital associative
  `F`-algebra `A`, with `_def` and `@[simp, grind =]` `_iff` lemmas and `AlgEquiv` invariance.
- `Algebra.algLength_eq_one_of_type1` through `Algebra.algLength_eq_one_of_type5`: sufficiency
  (`algLength F A = 1`) for each of the five Markova types.
- `Algebra.isLengthOneAssocTypes_pairwise_disjoint`: mutual exclusivity of all $\binom{5}{2} = 10$
  pairs of Markova types.
- `Algebra.nonempty_algEquiv_of_isLengthOneAssocType4`,
  `Algebra.nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType4`: classification of Type 4
  algebras up to `F`-algebra isomorphism by `Module.finrank F`.
- `Algebra.nonempty_algEquiv_of_isLengthOneAssocType5`,
  `Algebra.nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType5`: classification of Type 5
  algebras up to `F`-algebra isomorphism by `Module.finrank F`.
- `Algebra.isLengthOneAssocType1_prod_self`, `Algebra.isLengthOneAssocType2_real_complex`,
  `Algebra.isLengthOneAssocType3_zmod2`, `Algebra.isLengthOneAssocType4_trivSqZeroExt`,
  `Algebra.isLengthOneAssocType5_upperTriTwo`: concrete non-vacuity witnesses for all five types.

## References

* O. V. Markova, C. Martínez, R. L. Rodrigues, *Algebras of length one*, arXiv:2108.04109 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Algebra

/-! ### 1. The five Markova length-one associative algebra types and isomorphism invariance -/

section Definitions

variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- **Markova Type 1**: $A \cong_F F \times F$ as unital $F$-algebras. -/
@[expose]
def IsLengthOneAssocType1 : Prop :=
  Nonempty (A ≃ₐ[F] F × F)

/-- Definitional unfolding of `IsLengthOneAssocType1`. -/
theorem isLengthOneAssocType1_def :
    IsLengthOneAssocType1 F A = Nonempty (A ≃ₐ[F] F × F) := rfl

/-- Characterization of `IsLengthOneAssocType1`. -/
@[simp, grind =]
theorem isLengthOneAssocType1_iff :
    IsLengthOneAssocType1 F A ↔ Nonempty (A ≃ₐ[F] F × F) := Iff.rfl

/-- **Markova Type 2**: $A$ is a division algebra (in fact, a commutative field; see
`comm_of_isLengthOneAssocType2`) of dimension $\dim_F A = 2$. -/
@[expose]
def IsLengthOneAssocType2 : Prop :=
  Module.finrank F A = 2 ∧ ∀ x : A, x ≠ 0 → IsUnit x

/-- Definitional unfolding of `IsLengthOneAssocType2`. -/
theorem isLengthOneAssocType2_def :
    IsLengthOneAssocType2 F A = (Module.finrank F A = 2 ∧ ∀ x : A, x ≠ 0 → IsUnit x) := rfl

/-- Characterization of `IsLengthOneAssocType2`. -/
@[simp, grind =]
theorem isLengthOneAssocType2_iff :
    IsLengthOneAssocType2 F A ↔ Module.finrank F A = 2 ∧ ∀ x : A, x ≠ 0 → IsUnit x := Iff.rfl

/-- **Markova Type 3**: $|F| = 2$ and $A \cong_F F \times F \times F$ as unital $F$-algebras. -/
@[expose]
def IsLengthOneAssocType3 : Prop :=
  Nat.card F = 2 ∧ Nonempty (A ≃ₐ[F] F × F × F)

/-- Definitional unfolding of `IsLengthOneAssocType3`. -/
theorem isLengthOneAssocType3_def :
    IsLengthOneAssocType3 F A = (Nat.card F = 2 ∧ Nonempty (A ≃ₐ[F] F × F × F)) := rfl

/-- Characterization of `IsLengthOneAssocType3`. -/
@[simp, grind =]
theorem isLengthOneAssocType3_iff :
    IsLengthOneAssocType3 F A ↔ Nat.card F = 2 ∧ Nonempty (A ≃ₐ[F] F × F × F) := Iff.rfl

/-- **Markova Type 4**: $\dim_F(A / J(A)) = 1$, $J(A) \neq 0$, and $J(A)^2 = 0$. -/
@[expose]
def IsLengthOneAssocType4 : Prop :=
  Module.finrank F (A ⧸ Ring.jacobson A) = 1 ∧
    Ring.jacobson A ≠ ⊥ ∧
    Ring.jacobson A ^ 2 = ⊥

/-- Definitional unfolding of `IsLengthOneAssocType4`. -/
theorem isLengthOneAssocType4_def :
    IsLengthOneAssocType4 F A =
      (Module.finrank F (A ⧸ Ring.jacobson A) = 1 ∧
        Ring.jacobson A ≠ ⊥ ∧
        Ring.jacobson A ^ 2 = ⊥) := rfl

/-- Characterization of `IsLengthOneAssocType4`. -/
@[simp, grind =]
theorem isLengthOneAssocType4_iff :
    IsLengthOneAssocType4 F A ↔
      Module.finrank F (A ⧸ Ring.jacobson A) = 1 ∧
        Ring.jacobson A ≠ ⊥ ∧
        Ring.jacobson A ^ 2 = ⊥ := Iff.rfl

/-- **Markova Type 5**: there exist orthogonal idempotents $e, f \in A$ with $e + f = 1$,
$\dim_F(eAe) = 1$, $\dim_F(fAf) = 1$, $fAe = 0$, and $eAf \neq 0$. -/
@[expose]
def IsLengthOneAssocType5 : Prop :=
  ∃ e f : A,
    IsIdempotentElem e ∧ IsIdempotentElem f ∧
    e * f = 0 ∧ f * e = 0 ∧ e + f = 1 ∧
    Module.finrank F (TauCeti.cornerSubmodule F e e) = 1 ∧
    Module.finrank F (TauCeti.cornerSubmodule F f f) = 1 ∧
    TauCeti.cornerSubmodule F f e = ⊥ ∧
    TauCeti.cornerSubmodule F e f ≠ ⊥

/-- Definitional unfolding of `IsLengthOneAssocType5`. -/
theorem isLengthOneAssocType5_def :
    IsLengthOneAssocType5 F A =
      ∃ e f : A,
        IsIdempotentElem e ∧ IsIdempotentElem f ∧
        e * f = 0 ∧ f * e = 0 ∧ e + f = 1 ∧
        Module.finrank F (TauCeti.cornerSubmodule F e e) = 1 ∧
        Module.finrank F (TauCeti.cornerSubmodule F f f) = 1 ∧
        TauCeti.cornerSubmodule F f e = ⊥ ∧
        TauCeti.cornerSubmodule F e f ≠ ⊥ := rfl

/-- Characterization of `IsLengthOneAssocType5`. -/
@[simp, grind =]
theorem isLengthOneAssocType5_iff :
    IsLengthOneAssocType5 F A ↔
      ∃ e f : A,
        IsIdempotentElem e ∧ IsIdempotentElem f ∧
        e * f = 0 ∧ f * e = 0 ∧ e + f = 1 ∧
        Module.finrank F (TauCeti.cornerSubmodule F e e) = 1 ∧
        Module.finrank F (TauCeti.cornerSubmodule F f f) = 1 ∧
        TauCeti.cornerSubmodule F f e = ⊥ ∧
        TauCeti.cornerSubmodule F e f ≠ ⊥ := Iff.rfl

end Definitions

section EquivInvariance

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

/-- Every Type 2 algebra is commutative, hence a field extension of `F` of degree `2`. -/
theorem comm_of_isLengthOneAssocType2 (h : IsLengthOneAssocType2 F A) :
    ∀ x y : A, x * y = y * x := by
  have hd : Module.finrank F A = 2 := h.1
  have hfd : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  exact (NonAssocAlgebra.isAssociative_comm_of_finrank_le_two (F := F) (A := A) (by omega)).1

/-- Ring equivalences transport `Ring.jacobson` via `Ideal.map`. -/
private theorem map_jacobson_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    (Ring.jacobson R).map (e : R →+* S) = Ring.jacobson S := by
  rw [← Ideal.jacobson_bot, ← Ideal.jacobson_bot, Ideal.map_jacobson_of_bijective e.bijective,
    Ideal.map_bot]

/-- Transport of `TauCeti.cornerSubmodule` as a linear equivalence along `φ : A ≃ₐ[F] B`. -/
def cornerSubmoduleLinearEquiv (φ : A ≃ₐ[F] B) (e f : A) :
    TauCeti.cornerSubmodule F e f ≃ₗ[F] TauCeti.cornerSubmodule F (φ e) (φ f) where
  toFun x := ⟨φ x.val, by
    have hx : x.val ∈ LinearMap.range (LinearMap.mulLeftRight F (e, f)) :=
      TauCeti.cornerSubmodule_def F e f ▸ x.property
    rcases hx with ⟨a, ha⟩
    rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range]
    refine ⟨φ a, ?_⟩
    change φ e * φ a * φ f = φ x.val
    rw [← map_mul, ← map_mul, ← ha]
    rfl⟩
  invFun y := ⟨φ.symm y.val, by
    have hy : y.val ∈ LinearMap.range (LinearMap.mulLeftRight F (φ e, φ f)) :=
      TauCeti.cornerSubmodule_def F (φ e) (φ f) ▸ y.property
    rcases hy with ⟨b, hb⟩
    rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range]
    refine ⟨φ.symm b, ?_⟩
    change e * φ.symm b * f = φ.symm y.val
    apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply, ← hb]
    rfl⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add φ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul φ r x.val)

private theorem coe_cornerSubmoduleLinearEquiv_apply_aux (φ : A ≃ₐ[F] B) (e f : A)
    (x : TauCeti.cornerSubmodule F e f) :
    (cornerSubmoduleLinearEquiv φ e f x : B) = φ (x : A) := rfl

/-- Coercion evaluation of `cornerSubmoduleLinearEquiv`. -/
@[simp]
theorem coe_cornerSubmoduleLinearEquiv_apply (φ : A ≃ₐ[F] B) (e f : A)
    (x : TauCeti.cornerSubmodule F e f) :
    (cornerSubmoduleLinearEquiv φ e f x : B) = φ (x : A) :=
  coe_cornerSubmoduleLinearEquiv_apply_aux φ e f x

private theorem coe_cornerSubmoduleLinearEquiv_symm_apply_aux (φ : A ≃ₐ[F] B) (e f : A)
    (y : TauCeti.cornerSubmodule F (φ e) (φ f)) :
    ((cornerSubmoduleLinearEquiv φ e f).symm y : A) = φ.symm (y : B) := rfl

/-- Coercion evaluation of `(cornerSubmoduleLinearEquiv φ e f).symm`. -/
@[simp]
theorem coe_cornerSubmoduleLinearEquiv_symm_apply (φ : A ≃ₐ[F] B) (e f : A)
    (y : TauCeti.cornerSubmodule F (φ e) (φ f)) :
    ((cornerSubmoduleLinearEquiv φ e f).symm y : A) = φ.symm (y : B) :=
  coe_cornerSubmoduleLinearEquiv_symm_apply_aux φ e f y

/-- Isomorphism invariance of `IsLengthOneAssocType1`. -/
theorem isLengthOneAssocType1_congr (φ : A ≃ₐ[F] B) :
    IsLengthOneAssocType1 F A ↔ IsLengthOneAssocType1 F B :=
  ⟨fun ⟨e⟩ ↦ ⟨φ.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨φ.trans e⟩⟩

/-- Isomorphism invariance of `IsLengthOneAssocType2`. -/
theorem isLengthOneAssocType2_congr (φ : A ≃ₐ[F] B) :
    IsLengthOneAssocType2 F A ↔ IsLengthOneAssocType2 F B := by
  refine ⟨fun ⟨hd, hu⟩ ↦ ⟨LinearEquiv.finrank_eq φ.toLinearEquiv ▸ hd, fun y hy ↦ ?_⟩,
    fun ⟨hd, hu⟩ ↦ ⟨LinearEquiv.finrank_eq φ.toLinearEquiv ▸ hd, fun x hx ↦ ?_⟩⟩
  · have hx0 : φ.symm y ≠ 0 := fun h ↦ hy (by rw [← φ.apply_symm_apply y, h, map_zero])
    simpa using (hu (φ.symm y) hx0).map φ.toRingHom
  · have hy0 : φ x ≠ 0 := fun h ↦ hx (φ.injective (h.trans (map_zero φ).symm))
    simpa using (hu (φ x) hy0).map φ.symm.toRingHom

/-- Isomorphism invariance of `IsLengthOneAssocType3`. -/
theorem isLengthOneAssocType3_congr (φ : A ≃ₐ[F] B) :
    IsLengthOneAssocType3 F A ↔ IsLengthOneAssocType3 F B :=
  and_congr_right fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨φ.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨φ.trans e⟩⟩

private theorem isLengthOneAssocType4_map (φ : A ≃ₐ[F] B) (h : IsLengthOneAssocType4 F A) :
    IsLengthOneAssocType4 F B := by
  rcases h with ⟨hdim, hne, hsq⟩
  have hmap : Ring.jacobson B = (Ring.jacobson A).map (φ : A →+* B) :=
    (map_jacobson_ringEquiv φ.toRingEquiv).symm
  let qEquiv := Ideal.quotientEquivAlg (Ring.jacobson A) (Ring.jacobson B) φ hmap
  refine ⟨LinearEquiv.finrank_eq qEquiv.toLinearEquiv ▸ hdim, fun hbot ↦ hne ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have hmx : φ x ∈ Ring.jacobson B := hmap ▸ Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hmx
    exact φ.injective (hmx.trans (map_zero φ).symm)
  · rw [hmap, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
    have hsqA : Ring.jacobson A * Ring.jacobson A = ⊥ := by
      rwa [Submodule.pow_succ, Submodule.pow_one] at hsq
    intro u hu v hv
    rcases (Ideal.mem_map_iff_of_surjective (φ : A →+* B) φ.surjective).mp hu with ⟨x, hx, rfl⟩
    rcases (Ideal.mem_map_iff_of_surjective (φ : A →+* B) φ.surjective).mp hv with ⟨y, hy, rfl⟩
    change φ x * φ y ∈ (⊥ : Ideal B)
    rw [Ideal.mem_bot, ← map_mul]
    have hxy : x * y ∈ Ring.jacobson A * Ring.jacobson A := Ideal.mul_mem_mul hx hy
    rw [hsqA, Ideal.mem_bot] at hxy
    rw [hxy, map_zero]

/-- Isomorphism invariance of `IsLengthOneAssocType4`. -/
theorem isLengthOneAssocType4_congr (φ : A ≃ₐ[F] B) :
    IsLengthOneAssocType4 F A ↔ IsLengthOneAssocType4 F B :=
  ⟨isLengthOneAssocType4_map φ, isLengthOneAssocType4_map φ.symm⟩

private theorem isLengthOneAssocType5_map (φ : A ≃ₐ[F] B) (h : IsLengthOneAssocType5 F A) :
    IsLengthOneAssocType5 F B := by
  rcases h with ⟨e, f, he, hf, hef, hfe, hsum, hdee, hdff, hfe0, hef0⟩
  refine ⟨φ e, φ f, he.map φ, hf.map φ,
    by rw [← map_mul, hef, map_zero], by rw [← map_mul, hfe, map_zero],
    by rw [← map_add, hsum, map_one],
    (LinearEquiv.finrank_eq (cornerSubmoduleLinearEquiv φ e e)).symm.trans hdee,
    (LinearEquiv.finrank_eq (cornerSubmoduleLinearEquiv φ f f)).symm.trans hdff, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro y hy
    rcases (cornerSubmoduleLinearEquiv φ f e).surjective ⟨y, hy⟩ with ⟨x, hx⟩
    have hx_mem : x.val ∈ (⊥ : Submodule F A) := hfe0 ▸ x.property
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot F).mp hx_mem)
    rw [hx0, map_zero] at hx
    exact congrArg Subtype.val hx.symm
  · intro hbot
    apply hef0
    rw [eq_bot_iff]
    intro x hx
    have hy_mem : ((cornerSubmoduleLinearEquiv φ e f) ⟨x, hx⟩).val ∈ (⊥ : Submodule F B) :=
      hbot ▸ ((cornerSubmoduleLinearEquiv φ e f) ⟨x, hx⟩).property
    have hy0 : φ x = 0 := (Submodule.mem_bot F).mp hy_mem
    exact φ.injective (hy0.trans (map_zero φ).symm)

/-- Isomorphism invariance of `IsLengthOneAssocType5`. -/
theorem isLengthOneAssocType5_congr (φ : A ≃ₐ[F] B) :
    IsLengthOneAssocType5 F A ↔ IsLengthOneAssocType5 F B :=
  ⟨isLengthOneAssocType5_map φ, isLengthOneAssocType5_map φ.symm⟩

end EquivInvariance

/-! ### 2. Sufficiency: each of the five Markova types has algebra length `1` -/

section Sufficiency

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Every Markova Type 1 algebra has `algLength F A = 1`. -/
theorem algLength_eq_one_of_type1 (h : IsLengthOneAssocType1 F A) :
    NonAssocAlgebra.algLength F A = 1 := by
  rcases h with ⟨e⟩
  rw [NonAssocAlgebra.algLength_congr_algEquiv e]
  exact NonAssocAlgebra.algLength_eq_one_of_finrank_eq_two (by simp)

/-- Every Markova Type 2 algebra has `algLength F A = 1`. -/
theorem algLength_eq_one_of_type2 (h : IsLengthOneAssocType2 F A) :
    NonAssocAlgebra.algLength F A = 1 :=
  NonAssocAlgebra.algLength_eq_one_of_finrank_eq_two h.1

/-- Over a field `F` with `Nat.card F = 2`, every element `x : F` is `0` or `1`. -/
private theorem eq_zero_or_eq_one_of_card_eq_two (hc : Nat.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rcases (Nat.card_eq_two_iff' (0 : F)).mp hc with ⟨u, _, hu_uniq⟩
  have h1 : (1 : F) = u := hu_uniq 1 one_ne_zero
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((hu_uniq x hx).trans h1.symm)

/-- Over a field `F` with `Nat.card F = 2`, `F × F × F` has `algLength F (F × F × F) = 1`. -/
theorem algLength_prod3_of_card_eq_two (hc : Nat.card F = 2) :
    NonAssocAlgebra.algLength F (F × F × F) = 1 := by
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by simp, fun a b ↦ ?_⟩
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  have hchar2 : (1 : F) + 1 = 0 := by
    rcases eq_zero_or_eq_one_of_card_eq_two hc (1 + 1 : F) with h20 | h21
    · exact h20
    · exfalso; exact one_ne_zero (by linear_combination h21)
  have hmem3 : ∀ u v w : F × F × F,
      u ∈ ({1, (a₁, a₂, a₃), (b₁, b₂, b₃)} : Set (F × F × F)) →
      v ∈ ({1, (a₁, a₂, a₃), (b₁, b₂, b₃)} : Set (F × F × F)) →
      w ∈ ({1, (a₁, a₂, a₃), (b₁, b₂, b₃)} : Set (F × F × F)) →
      u + v + w ∈ Submodule.span F ({1, (a₁, a₂, a₃), (b₁, b₂, b₃)} : Set (F × F × F)) :=
    fun _ _ _ hu hv hw ↦ add_mem (add_mem (Submodule.subset_span hu)
      (Submodule.subset_span hv)) (Submodule.subset_span hw)
  have hcases : (a₁, a₂, a₃) * (b₁, b₂, b₃) = 0 ∨
      (a₁, a₂, a₃) * (b₁, b₂, b₃) = 1 ∨
      (a₁, a₂, a₃) * (b₁, b₂, b₃) = (a₁, a₂, a₃) ∨
      (a₁, a₂, a₃) * (b₁, b₂, b₃) = (b₁, b₂, b₃) ∨
      (a₁, a₂, a₃) * (b₁, b₂, b₃) = 1 + (a₁, a₂, a₃) + (b₁, b₂, b₃) := by
    change (a₁ * b₁, a₂ * b₂, a₃ * b₃) = ((0 : F), (0 : F), (0 : F)) ∨
      (a₁ * b₁, a₂ * b₂, a₃ * b₃) = ((1 : F), (1 : F), (1 : F)) ∨
      (a₁ * b₁, a₂ * b₂, a₃ * b₃) = (a₁, a₂, a₃) ∨
      (a₁ * b₁, a₂ * b₂, a₃ * b₃) = (b₁, b₂, b₃) ∨
      (a₁ * b₁, a₂ * b₂, a₃ * b₃) = (1 + a₁ + b₁, 1 + a₂ + b₂, 1 + a₃ + b₃)
    rcases eq_zero_or_eq_one_of_card_eq_two hc a₁ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_card_eq_two hc a₂ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_card_eq_two hc a₃ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_card_eq_two hc b₁ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_card_eq_two hc b₂ with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_card_eq_two hc b₃ with rfl | rfl <;>
    simp [hchar2]
  rcases hcases with h0 | h1 | ha | hb | hsum
  · rw [h0]; exact zero_mem _
  · rw [h1]; exact Submodule.subset_span (by simp)
  · rw [ha]; exact Submodule.subset_span (by simp)
  · rw [hb]; exact Submodule.subset_span (by simp)
  · rw [hsum]; exact hmem3 _ _ _ (by simp) (by simp) (by simp)

/-- Every Markova Type 3 algebra has `algLength F A = 1`. -/
theorem algLength_eq_one_of_type3 (h : IsLengthOneAssocType3 F A) :
    NonAssocAlgebra.algLength F A = 1 := by
  rcases h with ⟨hc, ⟨e⟩⟩
  rw [NonAssocAlgebra.algLength_congr_algEquiv e]
  exact algLength_prod3_of_card_eq_two hc

/-- Decomposition $A = F \cdot 1_A \oplus J(A)$ when $\dim_F(A / J(A)) = 1$. -/
theorem eq_smul_one_add_mem_jacobson_of_finrank_quotient_eq_one
    (hdim : Module.finrank F (A ⧸ Ring.jacobson A) = 1) (x : A) :
    ∃ r : F, x - r • (1 : A) ∈ Ring.jacobson A := by
  have hntQ : Nontrivial (A ⧸ Ring.jacobson A) :=
    Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have hfdQ : FiniteDimensional F (A ⧸ Ring.jacobson A) :=
    Module.finite_of_finrank_pos (by omega)
  have htopQ : Submodule.span F {(1 : A ⧸ Ring.jacobson A)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton (one_ne_zero : (1 : A ⧸ Ring.jacobson A) ≠ 0), hdim]
  have hmemQ : Ideal.Quotient.mk (Ring.jacobson A) x ∈
      Submodule.span F {(1 : A ⧸ Ring.jacobson A)} := htopQ.symm ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmemQ with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hr]
  change r • (1 : A ⧸ Ring.jacobson A) - Ideal.Quotient.mk (Ring.jacobson A) (r • 1) = 0
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_one, ← Ideal.Quotient.mk_algebraMap,
    mul_one, sub_self]

/-- Every finite-dimensional Markova Type 4 algebra has `algLength F A = 1`. -/
theorem algLength_eq_one_of_type4 [FiniteDimensional F A] (h : IsLengthOneAssocType4 F A) :
    NonAssocAlgebra.algLength F A = 1 := by
  rcases h with ⟨hdimQ, hJne, hJsq⟩
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨?_, fun a b ↦ ?_⟩
  · let Jsub : Submodule F A := (Ring.jacobson A).restrictScalars F
    have hJsub_ne : Jsub ≠ ⊥ := fun h0 ↦ hJne (by
      rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot F).mp (h0 ▸ hx))
    have hntJ : Nontrivial Jsub := Submodule.nontrivial_iff_ne_bot.mpr hJsub_ne
    have hposJ : 0 < Module.finrank F Jsub := Module.finrank_pos
    have hadd := Submodule.finrank_quotient_add_finrank Jsub
    have hquot : Module.finrank F (A ⧸ Jsub) = Module.finrank F (A ⧸ Ring.jacobson A) := rfl
    omega
  · rcases eq_smul_one_add_mem_jacobson_of_finrank_quotient_eq_one hdimQ a with ⟨α, haJ⟩
    rcases eq_smul_one_add_mem_jacobson_of_finrank_quotient_eq_one hdimQ b with ⟨β, hbJ⟩
    let j₁ := a - α • (1 : A)
    let j₂ := b - β • (1 : A)
    have hj₁₂ : j₁ * j₂ = 0 := by
      have hm : j₁ * j₂ ∈ Ring.jacobson A * Ring.jacobson A := Ideal.mul_mem_mul haJ hbJ
      have hsq' : Ring.jacobson A * Ring.jacobson A = ⊥ := by
        rwa [Submodule.pow_succ, Submodule.pow_one] at hJsq
      rwa [hsq', Ideal.mem_bot] at hm
    have ha : a = α • (1 : A) + j₁ := by simp [j₁]
    have hb : b = β • (1 : A) + j₂ := by simp [j₂]
    have hprod : a * b = (- (α * β)) • (1 : A) + β • a + α • b := by
      calc a * b = (α • (1 : A) + j₁) * (β • (1 : A) + j₂) := by rw [← ha, ← hb]
        _ = (α * β) • (1 : A) + α • j₂ + β • j₁ := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hj₁₂]
          module
        _ = (- (α * β)) • (1 : A) + β • (α • (1 : A) + j₁) + α • (β • (1 : A) + j₂) := by module
        _ = (- (α * β)) • (1 : A) + β • a + α • b := by rw [← ha, ← hb]
    rw [hprod]
    exact add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- In a Type 5 configuration, `e ≠ 0`, `f ≠ 0`, `TauCeti.cornerSubmodule F e e = F ∙ e`, and
`TauCeti.cornerSubmodule F f f = F ∙ f`. -/
private theorem type5_diagonal_spans {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hdee : Module.finrank F (TauCeti.cornerSubmodule F e e) = 1)
    (hdff : Module.finrank F (TauCeti.cornerSubmodule F f f) = 1) :
    e ≠ 0 ∧ f ≠ 0 ∧
      TauCeti.cornerSubmodule F e e = Submodule.span F {e} ∧
      TauCeti.cornerSubmodule F f f = Submodule.span F {f} := by
  have he0 : e ≠ 0 := fun h0 ↦ by
    have hbot : TauCeti.cornerSubmodule F e e = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hx
      rcases hx with ⟨a, rfl⟩
      change e * a * e = 0; simp [h0]
    rw [hbot, finrank_bot] at hdee; exact zero_ne_one hdee
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have hbot : TauCeti.cornerSubmodule F f f = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hx
      rcases hx with ⟨a, rfl⟩
      change f * a * f = 0; simp [h0]
    rw [hbot, finrank_bot] at hdff; exact zero_ne_one hdff
  have hfd_ee : FiniteDimensional F (TauCeti.cornerSubmodule F e e) :=
    Module.finite_of_finrank_pos (by omega)
  have hfd_ff : FiniteDimensional F (TauCeti.cornerSubmodule F f f) :=
    Module.finite_of_finrank_pos (by omega)
  have heMem : e ∈ TauCeti.cornerSubmodule F e e :=
    (TauCeti.mem_cornerSubmodule_iff F he he).mpr (by rw [he.eq, he.eq])
  have hfMem : f ∈ TauCeti.cornerSubmodule F f f :=
    (TauCeti.mem_cornerSubmodule_iff F hf hf).mpr (by rw [hf.eq, hf.eq])
  exact ⟨he0, hf0,
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem e _).mpr heMem)
      (by rw [finrank_span_singleton he0, hdee])).symm,
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem f _).mpr hfMem)
      (by rw [finrank_span_singleton hf0, hdff])).symm⟩

/-- Every finite-dimensional Markova Type 5 algebra has `algLength F A = 1`. -/
theorem algLength_eq_one_of_type5 [FiniteDimensional F A] (h : IsLengthOneAssocType5 F A) :
    NonAssocAlgebra.algLength F A = 1 := by
  rcases h with ⟨e, f, he, hf, hef, hfe, hsum, hdee, hdff, hfe0, hef0⟩
  rcases type5_diagonal_spans he hf hdee hdff with ⟨he0, hf0, hspan_e, hspan_f⟩
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨?_, fun a b ↦ ?_⟩
  · rcases Submodule.exists_mem_ne_zero_of_ne_bot hef0 with ⟨u, huMem, hu0⟩
    have hli : LinearIndependent F ![e, f, u] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • e + c 1 • f + c 2 • u = 0 at hc
      have heu : e * u = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule he huMem
      have huf : u * f = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf huMem
      have hue : u * e = 0 := by rw [← huf, mul_assoc, hfe, mul_zero]
      have hfu : f * u = 0 := by rw [← heu, ← mul_assoc, hfe, zero_mul]
      have hc0 : c 0 = 0 := by
        have hm := congrArg (fun z ↦ e * (z * e)) hc
        simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul,
          he.eq, hfe, hue, smul_zero, add_zero] at hm
        exact (smul_eq_zero.mp hm).resolve_right he0
      have hc1 : c 1 = 0 := by
        have hm := congrArg (fun z ↦ (f * z) * f) hc
        simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul,
          hf.eq, hfe, hfu, smul_zero, add_zero, zero_add] at hm
        exact (smul_eq_zero.mp hm).resolve_right hf0
      have hc2 : c 2 = 0 := by
        rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc
        exact (smul_eq_zero.mp hc).resolve_right hu0
      intro i; fin_cases i <;> assumption
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
    omega
  · have hdecomp : ∀ x : A, ∃ α₁ α₂ : F, ∃ u ∈ TauCeti.cornerSubmodule F e f,
        x = α₁ • e + α₂ • f + u := by
      intro x
      have hxe : e * x * e ∈ Submodule.span F {e} :=
        hspan_e ▸ TauCeti.mul_mul_mem_cornerSubmodule F e e x
      have hxf : f * x * f ∈ Submodule.span F {f} :=
        hspan_f ▸ TauCeti.mul_mul_mem_cornerSubmodule F f f x
      have hxfe : f * x * e = 0 := by
        have hm : f * x * e ∈ (⊥ : Submodule F A) :=
          hfe0 ▸ TauCeti.mul_mul_mem_cornerSubmodule F f e x
        exact (Submodule.mem_bot F).mp hm
      rcases Submodule.mem_span_singleton.mp hxe with ⟨α₁, hα₁⟩
      rcases Submodule.mem_span_singleton.mp hxf with ⟨α₂, hα₂⟩
      refine ⟨α₁, α₂, e * x * f, TauCeti.mul_mul_mem_cornerSubmodule F e f x, ?_⟩
      calc x = (e + f) * x * (e + f) := by rw [hsum, one_mul, mul_one]
        _ = e * x * e + f * x * f + e * x * f + f * x * e := by simp only [add_mul, mul_add]; abel
        _ = α₁ • e + α₂ • f + e * x * f := by rw [← hα₁, ← hα₂, hxfe, add_zero]
    rcases hdecomp a with ⟨α₁, α₂, u, hu, ha⟩
    rcases hdecomp b with ⟨β₁, β₂, v, hv, hb⟩
    have huf : u * f = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf hu
    have hev : e * v = v := TauCeti.mul_eq_self_of_mem_cornerSubmodule he hv
    have hue : u * e = 0 := by rw [← huf, mul_assoc, hfe, mul_zero]
    have hfv : f * v = 0 := by rw [← hev, ← mul_assoc, hfe, zero_mul]
    have huv : u * v = 0 := by rw [← huf, mul_assoc, hfv, mul_zero]
    have hprod : a * b = (- (α₁ * β₂)) • (1 : A) + β₂ • a + α₁ • b := by
      rw [ha, hb, show (1 : A) = e + f from hsum.symm]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        he.eq, hf.eq, hef, hfe, huf, hev, hue, hfv, huv]
      module
    rw [hprod]
    exact add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end Sufficiency

/-! ### 3. Pairwise disjointness and non-isomorphism of the five Markova types -/

section Disjointness

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private theorem type1_invariants (h : IsLengthOneAssocType1 F A) :
    Module.finrank F A = 2 ∧ Ring.jacobson A = ⊥ ∧
      (∀ x y : A, x * y = y * x) ∧ ∃ x : A, x ≠ 0 ∧ ¬ IsUnit x := by
  rcases h with ⟨e⟩
  have hdim : Module.finrank F A = 2 := by rw [LinearEquiv.finrank_eq e.toLinearEquiv]; simp
  have hSS_A : IsSemisimpleRing A := e.symm.toRingEquiv.isSemisimpleRing
  refine ⟨hdim, IsSemisimpleRing.jacobson_eq_bot A,
    fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm]), e.symm (1, 0), ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrArg Prod.fst (by simpa using congrArg e h0 : ((1 : F), (0 : F)) = 0))
  · intro hu
    have hu' : IsUnit ((1 : F), (0 : F)) := by simpa using hu.map e.toRingHom
    rcases hu' with ⟨u, huEq⟩
    have h2 : u.val.2 * u.inv.2 = 1 := congrArg Prod.snd u.val_inv
    rw [congrArg Prod.snd huEq, zero_mul] at h2
    exact one_ne_zero h2.symm

private theorem type2_invariants (h : IsLengthOneAssocType2 F A) :
    Module.finrank F A = 2 ∧ Ring.jacobson A = ⊥ ∧ (∀ x y : A, x * y = y * x) := by
  refine ⟨h.1, ?_, comm_of_isLengthOneAssocType2 h⟩
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]; by_contra hx0
  have hd : Module.finrank F A = 2 := h.1
  have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  exact (Ring.jacobson_lt_top A).ne (Ideal.eq_top_of_isUnit_mem _ hx (h.2 x hx0))

private theorem type3_invariants (h : IsLengthOneAssocType3 F A) :
    Module.finrank F A = 3 ∧ Ring.jacobson A = ⊥ ∧ (∀ x y : A, x * y = y * x) := by
  rcases h with ⟨_, ⟨e⟩⟩
  have hSS : IsSemisimpleRing A := e.symm.toRingEquiv.isSemisimpleRing
  exact ⟨by rw [LinearEquiv.finrank_eq e.toLinearEquiv]; simp,
    IsSemisimpleRing.jacobson_eq_bot A,
    fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩

private theorem type4_comm (h : IsLengthOneAssocType4 F A) : ∀ x y : A, x * y = y * x := by
  rcases h with ⟨hdimQ, _, hJsq⟩
  have hsq' : Ring.jacobson A * Ring.jacobson A = ⊥ := by
    rwa [Submodule.pow_succ, Submodule.pow_one] at hJsq
  intro x y
  rcases eq_smul_one_add_mem_jacobson_of_finrank_quotient_eq_one hdimQ x with ⟨α, hxJ⟩
  rcases eq_smul_one_add_mem_jacobson_of_finrank_quotient_eq_one hdimQ y with ⟨β, hyJ⟩
  let j₁ := x - α • (1 : A); let j₂ := y - β • (1 : A)
  have hj12 : j₁ * j₂ = 0 := by
    have hm : j₁ * j₂ ∈ Ring.jacobson A * Ring.jacobson A := Ideal.mul_mem_mul hxJ hyJ
    rwa [hsq', Ideal.mem_bot] at hm
  have hj21 : j₂ * j₁ = 0 := by
    have hm : j₂ * j₁ ∈ Ring.jacobson A * Ring.jacobson A := Ideal.mul_mem_mul hyJ hxJ
    rwa [hsq', Ideal.mem_bot] at hm
  rw [show x = α • (1 : A) + j₁ by simp [j₁], show y = β • (1 : A) + j₂ by simp [j₂]]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hj12, hj21]
  module

/-- Every Type 5 algebra is noncommutative (`∃ x y : A, x * y ≠ y * x`). -/
theorem type5_not_comm (h : IsLengthOneAssocType5 F A) : ∃ x y : A, x * y ≠ y * x := by
  rcases h with ⟨e, f, he, hf, _, hfe, _, _, _, _, hef0⟩
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hef0 with ⟨u, huMem, hu0⟩
  have heu : e * u = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule he huMem
  have huf : u * f = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf huMem
  refine ⟨e, u, ?_⟩
  rw [heu, show u * e = 0 by rw [← huf, mul_assoc, hfe, mul_zero]]
  exact hu0

/-- **Mutual exclusivity of all five Markova types**: no unital associative `F`-algebra `A`
can simultaneously belong to two distinct Markova types; by `AlgEquiv` invariance, algebras of
distinct types are pairwise non-isomorphic as `F`-algebras. -/
theorem isLengthOneAssocTypes_pairwise_disjoint :
    (¬ (IsLengthOneAssocType1 F A ∧ IsLengthOneAssocType2 F A)) ∧
    (¬ (IsLengthOneAssocType1 F A ∧ IsLengthOneAssocType3 F A)) ∧
    (¬ (IsLengthOneAssocType1 F A ∧ IsLengthOneAssocType4 F A)) ∧
    (¬ (IsLengthOneAssocType1 F A ∧ IsLengthOneAssocType5 F A)) ∧
    (¬ (IsLengthOneAssocType2 F A ∧ IsLengthOneAssocType3 F A)) ∧
    (¬ (IsLengthOneAssocType2 F A ∧ IsLengthOneAssocType4 F A)) ∧
    (¬ (IsLengthOneAssocType2 F A ∧ IsLengthOneAssocType5 F A)) ∧
    (¬ (IsLengthOneAssocType3 F A ∧ IsLengthOneAssocType4 F A)) ∧
    (¬ (IsLengthOneAssocType3 F A ∧ IsLengthOneAssocType5 F A)) ∧
    (¬ (IsLengthOneAssocType4 F A ∧ IsLengthOneAssocType5 F A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases (type1_invariants h1).2.2.2 with ⟨x, hx0, hnotu⟩; exact hnotu (h2.2 x hx0)
  · rintro ⟨h1, h3⟩; have := (type1_invariants h1).1; have := (type3_invariants h3).1; omega
  · rintro ⟨h1, h4⟩; exact h4.2.1 (type1_invariants h1).2.1
  · rintro ⟨h1, h5⟩
    rcases type5_not_comm h5 with ⟨x, y, hne⟩; exact hne ((type1_invariants h1).2.2.1 x y)
  · rintro ⟨h2, h3⟩; have := h2.1; have := (type3_invariants h3).1; omega
  · rintro ⟨h2, h4⟩; exact h4.2.1 (type2_invariants h2).2.1
  · rintro ⟨h2, h5⟩
    rcases type5_not_comm h5 with ⟨x, y, hne⟩; exact hne ((type2_invariants h2).2.2 x y)
  · rintro ⟨h3, h4⟩; exact h4.2.1 (type3_invariants h3).2.1
  · rintro ⟨h3, h5⟩
    rcases type5_not_comm h5 with ⟨x, y, hne⟩; exact hne ((type3_invariants h3).2.2 x y)
  · rintro ⟨h4, h5⟩
    rcases type5_not_comm h5 with ⟨x, y, hne⟩; exact hne (type4_comm h4 x y)

end Disjointness

/-! ### 4. Isomorphism classification within Type 4 and within Type 5 by dimension -/

section IsomorphismClassification

variable {F B C : Type*} [Field F] [Ring B] [Ring C] [Algebra F B] [Algebra F C]

private noncomputable def type4ScalarProj {E : Type*} [Ring E] [Algebra F E]
    (h : IsLengthOneAssocType4 F E) : E →ₐ[F] F :=
  (((Algebra.ofId F (E ⧸ Ring.jacobson E)).algEquivOfFinrankEq
    ((Module.finrank_self F).trans h.1.symm)).symm).toAlgHom.comp
    (Ideal.Quotient.mkₐ F (Ring.jacobson E))

private theorem type4ScalarProj_ker {E : Type*} [Ring E] [Algebra F E]
    (h : IsLengthOneAssocType4 F E) (x : E) :
    x - (type4ScalarProj h x) • (1 : E) ∈ Ring.jacobson E ∧
      (x ∈ Ring.jacobson E ↔ type4ScalarProj h x = 0) := by
  let e1 := ((Algebra.ofId F (E ⧸ Ring.jacobson E)).algEquivOfFinrankEq
    ((Module.finrank_self F).trans h.1.symm)).symm
  have hker : ∀ y : E, type4ScalarProj h y = 0 ↔ y ∈ Ring.jacobson E := fun y ↦ by
    change e1 (Ideal.Quotient.mk (Ring.jacobson E) y) = 0 ↔ y ∈ Ring.jacobson E
    rw [← map_zero e1, e1.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨?_, fun hx ↦ (hker x).mpr hx, fun hx ↦ (hker x).mp hx⟩
  rw [← hker, map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]

private noncomputable def type4RemLinearMap {E : Type*} [Ring E] [Algebra F E]
    (h : IsLengthOneAssocType4 F E) :
    E →ₗ[F] (Ring.jacobson E).restrictScalars F where
  toFun x := ⟨x - (type4ScalarProj h x) • 1, (type4ScalarProj_ker h x).1⟩
  map_add' x y := by
    ext; simp only [Submodule.coe_add, map_add, add_smul]; abel
  map_smul' r x := by
    ext; simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply,
      smul_sub, mul_smul]

/-- **Classification of Type 4 algebras by dimension**: two finite-dimensional Markova Type 4
algebras `B` and `C` over `F` with `Module.finrank F B = Module.finrank F C` are isomorphic as
unital `F`-algebras. -/
theorem nonempty_algEquiv_of_isLengthOneAssocType4 [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : IsLengthOneAssocType4 F B) (hC : IsLengthOneAssocType4 F C)
    (hdim : Module.finrank F B = Module.finrank F C) :
    Nonempty (B ≃ₐ[F] C) := by
  let JB : Submodule F B := (Ring.jacobson B).restrictScalars F
  let JC : Submodule F C := (Ring.jacobson C).restrictScalars F
  have haddB := Submodule.finrank_quotient_add_finrank JB
  have haddC := Submodule.finrank_quotient_add_finrank JC
  have hqB : Module.finrank F (B ⧸ JB) = Module.finrank F (B ⧸ Ring.jacobson B) := rfl
  have hqC : Module.finrank F (C ⧸ JC) = Module.finrank F (C ⧸ Ring.jacobson C) := rfl
  have hdimJ : Module.finrank F JB = Module.finrank F JC := by
    have := hB.1; have := hC.1; omega
  let ψ : JB ≃ₗ[F] JC := LinearEquiv.ofFinrankEq _ _ hdimJ
  let σB := type4ScalarProj hB; let σC := type4ScalarProj hC
  let ρB := type4RemLinearMap hB; let ρC := type4RemLinearMap hC
  let toFun : B → C := fun x ↦ (σB x) • (1 : C) + (ψ (ρB x)).val
  let invFun : C → B := fun y ↦ (σC y) • (1 : B) + (ψ.symm (ρC y)).val
  have hσC_toFun : ∀ x : B, σC (toFun x) = σB x := fun x ↦ by
    simp only [toFun, map_add, map_smul, map_one, smul_eq_mul, mul_one]
    have hmem : (ψ (ρB x)).val ∈ Ring.jacobson C := (ψ (ρB x)).property
    rw [(type4ScalarProj_ker hC _).2.mp hmem, add_zero]
  have hσB_invFun : ∀ y : C, σB (invFun y) = σC y := fun y ↦ by
    simp only [invFun, map_add, map_smul, map_one, smul_eq_mul, mul_one]
    have hmem : (ψ.symm (ρC y)).val ∈ Ring.jacobson B := (ψ.symm (ρC y)).property
    rw [(type4ScalarProj_ker hB _).2.mp hmem, add_zero]
  have hρC_toFun : ∀ x : B, ρC (toFun x) = ψ (ρB x) := fun x ↦ by
    ext
    change toFun x - σC (toFun x) • (1 : C) = (ψ (ρB x)).val
    rw [hσC_toFun x]
    simp [toFun]
  have hρB_invFun : ∀ y : C, ρB (invFun y) = ψ.symm (ρC y) := fun y ↦ by
    ext
    change invFun y - σB (invFun y) • (1 : B) = (ψ.symm (ρC y)).val
    rw [hσB_invFun y]
    simp [invFun]
  refine ⟨{
    toFun := toFun, invFun := invFun
    left_inv := fun x ↦ by
      change σC (toFun x) • (1 : B) + (ψ.symm (ρC (toFun x))).val = x
      rw [hσC_toFun x, hρC_toFun x, ψ.symm_apply_apply]
      change σB x • (1 : B) + (x - σB x • 1) = x
      abel
    right_inv := fun y ↦ by
      change σB (invFun y) • (1 : C) + (ψ (ρB (invFun y))).val = y
      rw [hσB_invFun y, hρB_invFun y, ψ.apply_symm_apply]
      change σC y • (1 : C) + (y - σC y • 1) = y
      abel
    map_add' := fun x y ↦ by
      simp only [toFun, map_add, Submodule.coe_add, add_smul]
      abel
    map_mul' := fun x y ↦ by
      have hjxy_B : (ρB x).val * (ρB y).val = 0 := by
        have hxJ : (ρB x).val ∈ Ring.jacobson B := (ρB x).property
        have hyJ : (ρB y).val ∈ Ring.jacobson B := (ρB y).property
        have hm : (ρB x).val * (ρB y).val ∈ Ring.jacobson B * Ring.jacobson B :=
          Ideal.mul_mem_mul hxJ hyJ
        have hsqB : Ring.jacobson B * Ring.jacobson B = ⊥ := by
          have h := hB.2.2; rwa [Submodule.pow_succ, Submodule.pow_one] at h
        rwa [hsqB, Ideal.mem_bot] at hm
      have hjxy_C : (ψ (ρB x)).val * (ψ (ρB y)).val = 0 := by
        have hxJ : (ψ (ρB x)).val ∈ Ring.jacobson C := (ψ (ρB x)).property
        have hyJ : (ψ (ρB y)).val ∈ Ring.jacobson C := (ψ (ρB y)).property
        have hm : (ψ (ρB x)).val * (ψ (ρB y)).val ∈ Ring.jacobson C * Ring.jacobson C :=
          Ideal.mul_mem_mul hxJ hyJ
        have hsqC : Ring.jacobson C * Ring.jacobson C = ⊥ := by
          have h := hC.2.2; rwa [Submodule.pow_succ, Submodule.pow_one] at h
        rwa [hsqC, Ideal.mem_bot] at hm
      have hρ_mul : ρB (x * y) = σB x • ρB y + σB y • ρB x := by
        ext
        change x * y - σB (x * y) • (1 : B) = σB x • (ρB y).val + σB y • (ρB x).val
        rw [map_mul]
        have hx_eq : x = σB x • (1 : B) + (ρB x).val := by
          change x = σB x • 1 + (x - σB x • 1); abel
        have hy_eq : y = σB y • (1 : B) + (ρB y).val := by
          change y = σB y • 1 + (y - σB y • 1); abel
        calc x * y - (σB x * σB y) • (1 : B)
            = (σB x • (1 : B) + (ρB x).val) * (σB y • (1 : B) + (ρB y).val) -
                (σB x * σB y) • 1 := by rw [← hx_eq, ← hy_eq]
          _ = σB x • (ρB y).val + σB y • (ρB x).val := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hjxy_B]
              module
      simp only [toFun, map_mul, hρ_mul, map_add, map_smul, Submodule.coe_add,
        Submodule.coe_smul_of_tower, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, hjxy_C]
      module
    map_smul' := fun r x ↦ by
      simp only [toFun, map_smul, smul_eq_mul, Submodule.coe_smul_of_tower, smul_add,
        mul_smul] }⟩

/-- Two finite-dimensional Type 4 `F`-algebras are isomorphic if and only if they have the same
`F`-dimension. -/
theorem nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType4
    [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : IsLengthOneAssocType4 F B) (hC : IsLengthOneAssocType4 F C) :
    Nonempty (B ≃ₐ[F] C) ↔ Module.finrank F B = Module.finrank F C :=
  ⟨fun ⟨e⟩ ↦ LinearEquiv.finrank_eq e.toLinearEquiv,
    nonempty_algEquiv_of_isLengthOneAssocType4 hB hC⟩

/-- Coordinate extraction on a 1-dimensional diagonal Peirce corner `F ∙ p`. -/
private noncomputable def singleSpanCoord {E : Type*} [Ring E] [Algebra F E]
    {p : E} (hp0 : p ≠ 0) (hspan : TauCeti.cornerSubmodule F p p = Submodule.span F {p})
    (x : E) : F :=
  (LinearEquiv.toSpanNonzeroSingleton F E p hp0).symm
    ⟨p * x * p, hspan ▸ TauCeti.mul_mul_mem_cornerSubmodule F p p x⟩

private theorem singleSpanCoord_spec {E : Type*} [Ring E] [Algebra F E]
    {p : E} (hp : IsIdempotentElem p) (hp0 : p ≠ 0)
    (hspan : TauCeti.cornerSubmodule F p p = Submodule.span F {p}) :
    (∀ x : E, singleSpanCoord hp0 hspan x • p = p * x * p) ∧
    (∀ x y : E, singleSpanCoord hp0 hspan (x + y) =
      singleSpanCoord hp0 hspan x + singleSpanCoord hp0 hspan y) ∧
    (∀ (r : F) (x : E), singleSpanCoord hp0 hspan (r • x) = r * singleSpanCoord hp0 hspan x) ∧
    singleSpanCoord hp0 hspan p = 1 ∧
    (∀ q : E, p * q = 0 → singleSpanCoord hp0 hspan q = 0) := by
  let φ := LinearEquiv.toSpanNonzeroSingleton F E p hp0
  have h1 : ∀ x : E, singleSpanCoord hp0 hspan x • p = p * x * p := fun x ↦ by
    have happ := φ.apply_symm_apply
      ⟨p * x * p, hspan ▸ TauCeti.mul_mul_mem_cornerSubmodule F p p x⟩
    exact congrArg Subtype.val happ
  refine ⟨h1, fun x y ↦ ?_, fun r x ↦ ?_, ?_, fun q hpq ↦ ?_⟩
  · refine smul_left_injective F hp0 ?_
    change singleSpanCoord hp0 hspan (x + y) • p =
      (singleSpanCoord hp0 hspan x + singleSpanCoord hp0 hspan y) • p
    rw [add_smul, h1, h1, h1, mul_add, add_mul]
  · refine smul_left_injective F hp0 ?_
    change singleSpanCoord hp0 hspan (r • x) • p = (r * singleSpanCoord hp0 hspan x) • p
    rw [mul_smul, h1, h1, mul_smul_comm, smul_mul_assoc]
  · refine smul_left_injective F hp0 ?_
    change singleSpanCoord hp0 hspan p • p = (1 : F) • p
    rw [one_smul, h1, hp.eq, hp.eq]
  · refine smul_left_injective F hp0 ?_
    change singleSpanCoord hp0 hspan q • p = (0 : F) • p
    rw [zero_smul, h1, hpq, zero_mul]

/-- Linear Peirce decomposition `((F × F) × TauCeti.cornerSubmodule F e f) ≃ₗ[F] E` for a Type 5
configuration `(e, f)` on `E`. -/
private noncomputable def type5PeirceLinearEquiv {E : Type*} [Ring E] [Algebra F E]
    {e f : E} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) (hsum : e + f = 1)
    (hdee : Module.finrank F (TauCeti.cornerSubmodule F e e) = 1)
    (hdff : Module.finrank F (TauCeti.cornerSubmodule F f f) = 1)
    (hfe0 : TauCeti.cornerSubmodule F f e = ⊥) :
    ((F × F) × TauCeti.cornerSubmodule F e f) ≃ₗ[F] E where
  toFun t := t.1.1 • e + t.1.2 • f + t.2.val
  invFun x :=
    let hd := type5_diagonal_spans he hf hdee hdff
    ((singleSpanCoord hd.1 hd.2.2.1 x, singleSpanCoord hd.2.1 hd.2.2.2 x),
      ⟨e * x * f, TauCeti.mul_mul_mem_cornerSubmodule F e f x⟩)
  left_inv := fun ⟨⟨α, β⟩, u⟩ ↦ by
    let hd := type5_diagonal_spans he hf hdee hdff
    rcases singleSpanCoord_spec he hd.1 hd.2.2.1 with ⟨hce_eq, hce_add, hce_smul, hce_self, hce_o⟩
    rcases singleSpanCoord_spec hf hd.2.1 hd.2.2.2 with ⟨hcf_eq, hcf_add, hcf_smul, hcf_self, hcf_o⟩
    have heu : e * u.val = u.val := TauCeti.mul_eq_self_of_mem_cornerSubmodule he u.property
    have huf : u.val * f = u.val := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf u.property
    have hue : u.val * e = 0 := by rw [← huf, mul_assoc, hfe, mul_zero]
    have hfu : f * u.val = 0 := by rw [← heu, ← mul_assoc, hfe, zero_mul]
    have hce_u : singleSpanCoord hd.1 hd.2.2.1 u.val = 0 := by
      refine smul_left_injective F hd.1 ?_
      change singleSpanCoord hd.1 hd.2.2.1 u.val • e = (0 : F) • e
      rw [zero_smul, hce_eq, heu, hue]
    have hcf_u : singleSpanCoord hd.2.1 hd.2.2.2 u.val = 0 := by
      refine smul_left_injective F hd.2.1 ?_
      change singleSpanCoord hd.2.1 hd.2.2.2 u.val • f = (0 : F) • f
      rw [zero_smul, hcf_eq, hfu, zero_mul]
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · change singleSpanCoord hd.1 hd.2.2.1 (α • e + β • f + u.val) = α
      rw [hce_add, hce_add, hce_smul, hce_smul, hce_self, hce_o f hef, hce_u]
      ring
    · change singleSpanCoord hd.2.1 hd.2.2.2 (α • e + β • f + u.val) = β
      rw [hcf_add, hcf_add, hcf_smul, hcf_smul, hcf_self, hcf_o e hfe, hcf_u]
      ring
    · change e * (α • e + β • f + u.val) * f = u.val
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        he.eq, hef, heu, huf, smul_zero, add_zero, zero_add]
  right_inv x := by
    let hd := type5_diagonal_spans he hf hdee hdff
    have hce_eq := (singleSpanCoord_spec he hd.1 hd.2.2.1).1
    have hcf_eq := (singleSpanCoord_spec hf hd.2.1 hd.2.2.2).1
    have hxfe : f * x * e = 0 := by
      have hm : f * x * e ∈ (⊥ : Submodule F E) :=
        hfe0 ▸ TauCeti.mul_mul_mem_cornerSubmodule F f e x
      exact (Submodule.mem_bot F).mp hm
    change singleSpanCoord hd.1 hd.2.2.1 x • e + singleSpanCoord hd.2.1 hd.2.2.2 x • f +
      e * x * f = x
    rw [hce_eq, hcf_eq]
    calc e * x * e + f * x * f + e * x * f
        = e * x * e + f * x * f + e * x * f + f * x * e := by rw [hxfe, add_zero]
      _ = (e + f) * x * (e + f) := by simp only [add_mul, mul_add]; abel
      _ = x := by rw [hsum, one_mul, mul_one]
  map_add' := fun ⟨⟨α₁, β₁⟩, u₁⟩ ⟨⟨α₂, β₂⟩, u₂⟩ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' := fun r ⟨⟨α, β⟩, u⟩ ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      Submodule.coe_smul_of_tower, smul_add, mul_smul]

private theorem type5PeirceLinearEquiv_apply {E : Type*} [Ring E] [Algebra F E]
    {e f : E} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) (hsum : e + f = 1)
    (hdee : Module.finrank F (TauCeti.cornerSubmodule F e e) = 1)
    (hdff : Module.finrank F (TauCeti.cornerSubmodule F f f) = 1)
    (hfe0 : TauCeti.cornerSubmodule F f e = ⊥)
    (t : (F × F) × TauCeti.cornerSubmodule F e f) :
    type5PeirceLinearEquiv he hf hef hfe hsum hdee hdff hfe0 t =
      t.1.1 • e + t.1.2 • f + t.2.val := rfl

private theorem type5_peirce_mul {E : Type*} [Ring E] [Algebra F E] {e f : E}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0)
    (α₁ β₁ α₂ β₂ : F) (u v : TauCeti.cornerSubmodule F e f) :
    (α₁ • e + β₁ • f + u.val) * (α₂ • e + β₂ • f + v.val) =
      (α₁ * α₂) • e + (β₁ * β₂) • f + (α₁ • v + β₂ • u).val := by
  have huf : u.val * f = u.val := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf u.property
  have hev : e * v.val = v.val := TauCeti.mul_eq_self_of_mem_cornerSubmodule he v.property
  have hue : u.val * e = 0 := by rw [← huf, mul_assoc, hfe, mul_zero]
  have hfv : f * v.val = 0 := by rw [← hev, ← mul_assoc, hfe, zero_mul]
  have huv : u.val * v.val = 0 := by rw [← huf, mul_assoc, hfv, mul_zero]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    he.eq, hf.eq, hef, hfe, huf, hev, hue, hfv, huv]
  module

/-- **Classification of Type 5 algebras by dimension**: two finite-dimensional Markova Type 5
algebras `B` and `C` over `F` with `Module.finrank F B = Module.finrank F C` are isomorphic as
unital `F`-algebras. -/
theorem nonempty_algEquiv_of_isLengthOneAssocType5 [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : IsLengthOneAssocType5 F B) (hC : IsLengthOneAssocType5 F C)
    (hdim : Module.finrank F B = Module.finrank F C) :
    Nonempty (B ≃ₐ[F] C) := by
  rcases hB with ⟨eB, fB, heB, hfB, hefB, hfeB, hsumB, hdeeB, hdffB, hfe0B, _⟩
  rcases hC with ⟨eC, fC, heC, hfC, hefC, hfeC, hsumC, hdeeC, hdffC, hfe0C, _⟩
  let LB := type5PeirceLinearEquiv heB hfB hefB hfeB hsumB hdeeB hdffB hfe0B
  let LC := type5PeirceLinearEquiv heC hfC hefC hfeC hsumC hdeeC hdffC hfe0C
  have hdim_ef : Module.finrank F (TauCeti.cornerSubmodule F eB fB) =
      Module.finrank F (TauCeti.cornerSubmodule F eC fC) := by
    have hb := LinearEquiv.finrank_eq LB
    have hc := LinearEquiv.finrank_eq LC
    simp only [Module.finrank_prod, Module.finrank_self] at hb hc
    omega
  let ψ : TauCeti.cornerSubmodule F eB fB ≃ₗ[F] TauCeti.cornerSubmodule F eC fC :=
    LinearEquiv.ofFinrankEq _ _ hdim_ef
  let Φ : B ≃ₗ[F] C :=
    LB.symm.trans ((LinearEquiv.refl F (F × F)).prodCongr ψ |>.trans LC)
  refine ⟨AlgEquiv.ofLinearEquiv Φ fun x y ↦ ?_⟩
  obtain ⟨⟨⟨α₁, β₁⟩, u⟩, rfl⟩ := LB.surjective x
  obtain ⟨⟨⟨α₂, β₂⟩, v⟩, rfl⟩ := LB.surjective y
  have hLB_mul : LB ((α₁, β₁), u) * LB ((α₂, β₂), v) =
      LB ((α₁ * α₂, β₁ * β₂), α₁ • v + β₂ • u) := by
    simp only [LB, type5PeirceLinearEquiv_apply]
    exact type5_peirce_mul heB hfB hefB hfeB α₁ β₁ α₂ β₂ u v
  have hLC_mul : LC ((α₁, β₁), ψ u) * LC ((α₂, β₂), ψ v) =
      LC ((α₁ * α₂, β₁ * β₂), α₁ • ψ v + β₂ • ψ u) := by
    simp only [LC, type5PeirceLinearEquiv_apply]
    exact type5_peirce_mul heC hfC hefC hfeC α₁ β₁ α₂ β₂ (ψ u) (ψ v)
  rw [hLB_mul]
  simp only [Φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_add, map_smul, hLC_mul]

/-- Two finite-dimensional Type 5 `F`-algebras are isomorphic if and only if they have the same
`F`-dimension. -/
theorem nonempty_algEquiv_iff_finrank_eq_of_isLengthOneAssocType5
    [FiniteDimensional F B] [FiniteDimensional F C]
    (hB : IsLengthOneAssocType5 F B) (hC : IsLengthOneAssocType5 F C) :
    Nonempty (B ≃ₐ[F] C) ↔ Module.finrank F B = Module.finrank F C :=
  ⟨fun ⟨e⟩ ↦ LinearEquiv.finrank_eq e.toLinearEquiv,
    nonempty_algEquiv_of_isLengthOneAssocType5 hB hC⟩

end IsomorphismClassification

/-! ### 5. Concrete non-vacuity witnesses for all five Markova types -/

section Witnesses

/-- Concrete Type 1 witness: `F × F` over any field `F` (e.g., `ℚ × ℚ` over `ℚ`). -/
theorem isLengthOneAssocType1_prod_self (F : Type*) [Field F] :
    IsLengthOneAssocType1 F (F × F) :=
  ⟨AlgEquiv.refl⟩

/-- Concrete Type 2 witness: `ℂ` as a 2-dimensional field extension of `ℝ`. -/
theorem isLengthOneAssocType2_real_complex :
    IsLengthOneAssocType2 ℝ ℂ :=
  ⟨Complex.finrank_real_complex, fun _ hx ↦ IsUnit.mk0 _ hx⟩

/-- Concrete Type 3 witness: `ZMod 2 × ZMod 2 × ZMod 2` over `ZMod 2`. -/
theorem isLengthOneAssocType3_zmod2 :
    IsLengthOneAssocType3 (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨by simp, ⟨AlgEquiv.refl⟩⟩

/-- Concrete Type 4 witness: the dual numbers `TrivSqZeroExt F F` over any field `F`. -/
theorem isLengthOneAssocType4_trivSqZeroExt (F : Type*) [Field F] :
    IsLengthOneAssocType4 F (TrivSqZeroExt F F) := by
  let fstAlg : TrivSqZeroExt F F →ₐ[F] F := TrivSqZeroExt.fstHom F F F
  have hfst_surj : Function.Surjective fstAlg := fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩
  have hmul_tsze : ∀ (r₁ m₁ r₂ m₂ : F),
      (TrivSqZeroExt.inl r₁ + TrivSqZeroExt.inr m₁ : TrivSqZeroExt F F) *
        (TrivSqZeroExt.inl r₂ + TrivSqZeroExt.inr m₂) =
      TrivSqZeroExt.inl (r₁ * r₂) + TrivSqZeroExt.inr (r₁ * m₂ + m₁ * r₂) := by
    intro r₁ m₁ r₂ m₂
    calc (TrivSqZeroExt.inl r₁ + TrivSqZeroExt.inr m₁ : TrivSqZeroExt F F) *
          (TrivSqZeroExt.inl r₂ + TrivSqZeroExt.inr m₂)
        = TrivSqZeroExt.inl r₁ * TrivSqZeroExt.inl r₂ +
          TrivSqZeroExt.inl r₁ * TrivSqZeroExt.inr m₂ +
          TrivSqZeroExt.inr m₁ * TrivSqZeroExt.inl r₂ +
          TrivSqZeroExt.inr m₁ * TrivSqZeroExt.inr m₂ := by noncomm_ring
      _ = TrivSqZeroExt.inl (r₁ * r₂) + TrivSqZeroExt.inr (r₁ * m₂ + m₁ * r₂) := by
          rw [TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
            TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, add_zero,
            smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
            add_assoc, ← TrivSqZeroExt.inr_add]
  have hker_eq_jac : Ring.jacobson (TrivSqZeroExt F F) = RingHom.ker fstAlg.toRingHom := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker]
      by_contra h0
      have hu : IsUnit x := by
        let r := x.fst; let m := x.snd; have hr0 : r ≠ 0 := h0
        let y : TrivSqZeroExt F F :=
          TrivSqZeroExt.inl r⁻¹ + TrivSqZeroExt.inr (-(r⁻¹ * (r⁻¹ * m)))
        have hx_decomp : x = TrivSqZeroExt.inl r + TrivSqZeroExt.inr m :=
          (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
        have hxy : x * y = 1 := by
          rw [hx_decomp, hmul_tsze, mul_inv_cancel₀ hr0, TrivSqZeroExt.inl_one]
          have h0_snd : r * -(r⁻¹ * (r⁻¹ * m)) + m * r⁻¹ = 0 := by
            calc r * -(r⁻¹ * (r⁻¹ * m)) + m * r⁻¹
                = -((r * r⁻¹) * (r⁻¹ * m)) + m * r⁻¹ := by ring
              _ = -(1 * (r⁻¹ * m)) + m * r⁻¹ := by rw [mul_inv_cancel₀ hr0]
              _ = 0 := by ring
          rw [h0_snd, TrivSqZeroExt.inr_zero, add_zero]
        have hyx : y * x = 1 := by
          rw [hx_decomp, hmul_tsze, inv_mul_cancel₀ hr0, TrivSqZeroExt.inl_one]
          have h0_snd : r⁻¹ * m + -(r⁻¹ * (r⁻¹ * m)) * r = 0 := by
            calc r⁻¹ * m + -(r⁻¹ * (r⁻¹ * m)) * r
                = r⁻¹ * m - (r * r⁻¹) * (r⁻¹ * m) := by ring
              _ = r⁻¹ * m - 1 * (r⁻¹ * m) := by rw [mul_inv_cancel₀ hr0]
              _ = 0 := by ring
          rw [h0_snd, TrivSqZeroExt.inr_zero, add_zero]
        exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
      exact (Ring.jacobson_lt_top (TrivSqZeroExt F F)).ne (Ideal.eq_top_of_isUnit_mem _ hx hu)
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hx_inr : x = TrivSqZeroExt.inr x.snd := by
        calc x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
              (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
          _ = TrivSqZeroExt.inr x.snd := by
              change TrivSqZeroExt.inl (fstAlg.toRingHom x) + _ = _
              rw [hx, TrivSqZeroExt.inl_zero, zero_add]
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      have hyx_sq : (y * x) * (y * x) = 0 := by
        have hy_eq := (TrivSqZeroExt.inl_fst_add_inr_snd_eq y).symm
        have hx_eq : x = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr x.snd := by
          rw [TrivSqZeroExt.inl_zero, zero_add]; exact hx_inr
        have hyx_eq : y * x = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (y.fst * x.snd) := by
          calc y * x
              = (TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd) *
                  (TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr x.snd) := by rw [← hy_eq, ← hx_eq]
            _ = TrivSqZeroExt.inl (y.fst * 0) +
                  TrivSqZeroExt.inr (y.fst * x.snd + y.snd * 0) := hmul_tsze _ _ _ _
            _ = TrivSqZeroExt.inl 0 + TrivSqZeroExt.inr (y.fst * x.snd) := by
                  rw [mul_zero, mul_zero, add_zero]
        calc (y * x) * (y * x)
            = TrivSqZeroExt.inl (0 * 0) +
                TrivSqZeroExt.inr (0 * (y.fst * x.snd) + (y.fst * x.snd) * 0) := by
                  rw [hyx_eq]; exact hmul_tsze _ _ _ _
          _ = 0 := by
                rw [mul_zero, zero_mul, mul_zero, add_zero,
                  TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
      refine ⟨1 - y * x, ?_⟩
      rw [Ideal.mem_bot]
      calc (1 - y * x) * y * x + (1 - y * x) - 1
          = -((y * x) * (y * x)) := by noncomm_ring
        _ = 0 := by rw [hyx_sq, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · let Jsub : Submodule F (TrivSqZeroExt F F) :=
      (Ring.jacobson (TrivSqZeroExt F F)).restrictScalars F
    have hker_lin : Jsub = LinearMap.ker fstAlg.toLinearMap := by
      ext x
      exact SetLike.ext_iff.mp hker_eq_jac x
    let eQ : (TrivSqZeroExt F F ⧸ Jsub) ≃ₗ[F] F :=
      (Submodule.quotEquivOfEq _ _ hker_lin).trans
        (fstAlg.toLinearMap.quotKerEquivOfSurjective hfst_surj)
    change Module.finrank F (TrivSqZeroExt F F ⧸ Jsub) = 1
    rw [LinearEquiv.finrank_eq eQ, Module.finrank_self]
  · intro hbot
    have hm : (TrivSqZeroExt.inr (1 : F) : TrivSqZeroExt F F) ∈
        Ring.jacobson (TrivSqZeroExt F F) := by
      rw [hker_eq_jac, RingHom.mem_ker]; rfl
    rw [hbot, Ideal.mem_bot] at hm
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hm)
  · rw [Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [hker_eq_jac, RingHom.mem_ker] at hx hy
    rw [Ideal.mem_bot]
    have hx_inr : x = TrivSqZeroExt.inr x.snd := by
      calc x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
            (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
        _ = TrivSqZeroExt.inr x.snd := by
            change TrivSqZeroExt.inl (fstAlg.toRingHom x) + _ = _
            rw [hx, TrivSqZeroExt.inl_zero, zero_add]
    have hy_inr : y = TrivSqZeroExt.inr y.snd := by
      calc y = TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr y.snd :=
            (TrivSqZeroExt.inl_fst_add_inr_snd_eq y).symm
        _ = TrivSqZeroExt.inr y.snd := by
            change TrivSqZeroExt.inl (fstAlg.toRingHom y) + _ = _
            rw [hy, TrivSqZeroExt.inl_zero, zero_add]
    rw [hx_inr, hy_inr, TrivSqZeroExt.inr_mul_inr]

/-- Concrete Type 5 witness: the upper-triangular $2 \times 2$ matrix algebra
`Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2)` over any field `F`
(e.g., `F = ℚ`). -/
theorem isLengthOneAssocType5_upperTriTwo (F : Type*) [Field F] :
    IsLengthOneAssocType5 F (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2)) := by
  let e : Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2) :=
    ⟨Matrix.single 0 0 1, Matrix.blockTriangular_single le_rfl _⟩
  let f : Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2) :=
    ⟨Matrix.single 1 1 1, Matrix.blockTriangular_single le_rfl _⟩
  let u12 : Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2) :=
    ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide : (0 : Fin 2) ≤ 1) _⟩
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]; apply Subtype.ext
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F) *
      Matrix.single (0 : Fin 2) (0 : Fin 2) 1 = Matrix.single (0 : Fin 2) (0 : Fin 2) 1
    simp
  have hf : IsIdempotentElem f := by
    rw [IsIdempotentElem]; apply Subtype.ext
    change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : F) *
      Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = Matrix.single (1 : Fin 2) (1 : Fin 2) 1
    simp
  have hef : e * f = 0 := by
    apply Subtype.ext
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F) *
      Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = 0
    simp
  have hfe : f * e = 0 := by
    apply Subtype.ext
    change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : F) *
      Matrix.single (0 : Fin 2) (0 : Fin 2) 1 = 0
    simp
  have hsum : e + f = 1 := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, f])
  have he0 : e ≠ 0 := fun h ↦ by
    have hval : e.val (0 : Fin 2) (0 : Fin 2) = 0 := by rw [h]; rfl
    have hval1 : e.val (0 : Fin 2) (0 : Fin 2) = (1 : F) := by simp [e]
    exact one_ne_zero (hval1.symm.trans hval)
  have hf0 : f ≠ 0 := fun h ↦ by
    have hval : f.val (1 : Fin 2) (1 : Fin 2) = 0 := by rw [h]; rfl
    have hval1 : f.val (1 : Fin 2) (1 : Fin 2) = (1 : F) := by simp [f]
    exact one_ne_zero (hval1.symm.trans hval)
  have hspan_e : TauCeti.cornerSubmodule F e e = Submodule.span F {e} := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ LinearMap.range (LinearMap.mulLeftRight F (e, e)) :=
        TauCeti.cornerSubmodule_def F e e ▸ hy
      rcases hy' with ⟨x, rfl⟩
      have hx_eq : e * x * e = (x.val 0 0) • e := Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply])
      change e * x * e ∈ Submodule.span F {e}
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (TauCeti.mem_cornerSubmodule_iff F he he).mpr (by rw [he.eq, he.eq])
  have hspan_f : TauCeti.cornerSubmodule F f f = Submodule.span F {f} := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ LinearMap.range (LinearMap.mulLeftRight F (f, f)) :=
        TauCeti.cornerSubmodule_def F f f ▸ hy
      rcases hy' with ⟨x, rfl⟩
      have hx_eq : f * x * f = (x.val 1 1) • f := Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply])
      change f * x * f ∈ Submodule.span F {f}
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (TauCeti.mem_cornerSubmodule_iff F hf hf).mpr (by rw [hf.eq, hf.eq])
  have hdee : Module.finrank F (TauCeti.cornerSubmodule F e e) = 1 := by
    rw [hspan_e, finrank_span_singleton he0]
  have hdff : Module.finrank F (TauCeti.cornerSubmodule F f f) = 1 := by
    rw [hspan_f, finrank_span_singleton hf0]
  have hfe0 : TauCeti.cornerSubmodule F f e = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hy' : y ∈ LinearMap.range (LinearMap.mulLeftRight F (f, e)) :=
      TauCeti.cornerSubmodule_def F f e ▸ hy
    rcases hy' with ⟨x, rfl⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hx10 : x.val 1 0 = 0 := x.property (by decide : (0 : Fin 2) < 1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, f, Matrix.mul_apply, hx10]
  have hef0 : TauCeti.cornerSubmodule F e f ≠ ⊥ := by
    intro hbot
    have hm : u12 ∈ TauCeti.cornerSubmodule F e f := by
      refine (TauCeti.mem_cornerSubmodule_iff F he hf).mpr (Subtype.ext ?_)
      change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) 1 *
        Matrix.single (1 : Fin 2) (1 : Fin 2) 1 = Matrix.single (0 : Fin 2) (1 : Fin 2) 1
      simp
    have hm0 : u12 ∈
        (⊥ : Submodule F (Matrix.blockTriangularSubalgebra F F (_root_.id : Fin 2 → Fin 2))) :=
      hbot ▸ hm
    have hu0 : u12 = 0 := (Submodule.mem_bot F).mp hm0
    have hval : u12.val (0 : Fin 2) (1 : Fin 2) = 0 := by rw [hu0]; rfl
    have hval1 : u12.val (0 : Fin 2) (1 : Fin 2) = (1 : F) := by simp [u12]
    exact one_ne_zero (hval1.symm.trans hval)
  exact ⟨e, f, he, hf, hef, hfe, hsum, hdee, hdff, hfe0, hef0⟩

end Witnesses

end Algebra
