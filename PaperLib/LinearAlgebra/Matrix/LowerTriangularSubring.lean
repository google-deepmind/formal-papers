/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import TauCeti.RingTheory.Jacobson.Basic

import Mathlib.Algebra.Group.Pi.Units
import PaperLib.RingTheory.Jacobson.Quotient

/-!
# Lower-Triangular Matrix Subrings, Strictly Lower-Triangular Ideals, and Jacobson Radicals

This module develops the ring-theoretic structure of the lower-triangular matrix subring
`Matrix.lowerTriangularSubring n R` over an arbitrary (not necessarily commutative) unital ring `R`
and a finite linearly ordered index type `n`. All results are proved under standard Lean axioms.

Unlike matrix transposition (which reverses multiplication and therefore requires commutativity of
`R` to form a ring isomorphism), simultaneous row and column reindexing along
`OrderDual.toDual : n ≃ nᵒᵈ` defines a covariant ring equivalence
`Matrix.lowerTriangularOrderDualEquiv n R : lowerTriangularSubring n R ≃+*
upperTriangularSubring nᵒᵈ R` over every unital ring `R`. Extracting the main diagonal yields a
surjective ring homomorphism `Matrix.lowerTriangularDiagRingHom n R :
lowerTriangularSubring n R →+* (n → R)` whose kernel is the two-sided strictly lower-triangular
ideal `Matrix.strictLowerIdeal n R`. Every element of `strictLowerIdeal n R` vanishes at the
`|n|`-th power and hence lies in `Ring.jacobson (lowerTriangularSubring n R)`. Descending to the
quotient `lowerTriangularSubring n R ⧸ strictLowerIdeal n R ≃+* (n → R)` characterizes two-sided
units and Jacobson radical elements purely via main-diagonal entries over arbitrary rings `R`,
proves `Ring.jacobson (lowerTriangularSubring n D) = strictLowerIdeal n D` over every division ring
`D`, establishes exact finite cardinalities on `Fin m`, and provides concrete non-vacuity and
sharpness witnesses over `ℤ`, `ℚ`, and `ZMod 4`.

## Main definitions

* `Matrix.lowerTriangularSubring`: the lower-triangular matrix subring `L_n(R)` extending
  `Matrix.blockTriangularSubsemiring R OrderDual.toDual`.
* `Matrix.lowerTriangularOrderDualEquiv`: covariant ring equivalence
  `lowerTriangularSubring n R ≃+* upperTriangularSubring nᵒᵈ R` over arbitrary rings `R`.
* `Matrix.lowerTriangularDiagRingHom`: surjective diagonal ring projection
  `lowerTriangularSubring n R →+* (n → R)`.
* `Matrix.strictLowerIdeal`, `Matrix.instIsTwoSidedStrictLowerIdeal`: the two-sided kernel ideal of
  strictly lower-triangular matrices.
* `Matrix.lowerTriangularQuotStrictLowerEquiv`: explicit computable quotient ring isomorphism
  `(lowerTriangularSubring n R ⧸ strictLowerIdeal n R) ≃+* (n → R)`.

## Main results

* `Matrix.diagonalSubring_le_lowerTriangularSubring`, `Matrix.single_mem_lowerTriangularSubring`,
  `Matrix.diagonal_mem_lowerTriangularSubring`: inclusion of the diagonal subring and matrix units.
* `Matrix.lowerTriangularDiagRingHom_surjective`, `Matrix.mem_strictLowerIdeal_iff`,
  `Matrix.mem_strictLowerIdeal_iff_forall_le`,
  `Matrix.mem_strictLowerIdeal_iff_strictBlockTriangular`, `Matrix.single_mem_strictLowerIdeal`:
  surjectivity of the diagonal projection and characterizations of `strictLowerIdeal n R`.
* `Matrix.pow_card_eq_zero_of_mem_strictLowerIdeal`, `Matrix.isNilpotent_of_mem_strictLowerIdeal`,
  `Matrix.strictLowerIdeal_le_jacobson`: uniform nilpotency bound `x ^ Fintype.card n = 0` on
  `strictLowerIdeal n R` and inclusion into `Ring.jacobson (lowerTriangularSubring n R)`.
* `Matrix.isUnit_lowerTriangularSubring_iff`, `Matrix.mem_jacobson_lowerTriangularSubring_iff`,
  `Matrix.jacobson_lowerTriangularSubring_eq_strictLowerIdeal`: diagonal characterizations of units
  and Jacobson radical membership over arbitrary rings `R`, and exact equality
  `Ring.jacobson (lowerTriangularSubring n D) = strictLowerIdeal n D` over any division ring `D`.
* `Matrix.card_lowerTriangularSubring`, `Matrix.card_strictLowerIdeal`,
  `Matrix.card_units_lowerTriangularSubring`: exact finite cardinalities of `L_m(R)`, `N_m(R)`,
  and `L_m(R)ˣ` over finite rings `R`.
* `Matrix.diagonalSubring_two_int_lt_lowerTriangularSubring`,
  `Matrix.lowerTriangularSubring_two_int_lt_top`,
  `Matrix.exists_mul_ne_comm_lowerTriangularSubring_two_int`,
  `Matrix.strictLowerIdeal_two_rat_ne_bot`, `Matrix.strictLowerIdeal_two_rat_ne_top`,
  `Matrix.jacobson_lowerTriangularSubring_two_rat_eq_strictLowerIdeal`,
  `Matrix.strictLowerIdeal_two_zmod_four_lt_jacobson`: concrete non-degeneracy, noncommutativity,
  and division-ring sharpness witnesses on `Fin 2` over `ℤ`, `ℚ`, and `ZMod 4`.

## References

* Nathan Jacobson, *Structure of rings*, American Mathematical Society Colloquium Publications,
  Vol. 37, AMS, Providence, RI, 1956 (Zbl 0073.02002).
* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Vol. 131,
  Springer, 2001, ISBN 978-0-387-95325-0, doi:10.1007/978-1-4419-8616-0.
* Edyta Bartnicka, Metod Saniga, *Affine and Projective Planes Linked with Projective Lines over
  Certain Rings of Lower Triangular Matrices*, arXiv:1903.04287 (2019) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

/-! ### 1. Lower-triangular matrix subring and covariant order-dual ring equivalence -/

section LowerTriangularSubring

/-- The subring `L_n(R)` of lower-triangular matrices over a ring `R` indexed by a finite linearly
ordered type `n`, extending `Matrix.blockTriangularSubsemiring R OrderDual.toDual`. -/
def lowerTriangularSubring (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    Subring (Matrix n n R) where
  __ := blockTriangularSubsemiring R (OrderDual.toDual : n → nᵒᵈ)
  neg_mem' h := h.neg

/-- Definitional carrier of `Matrix.lowerTriangularSubring`. -/
theorem lowerTriangularSubring_def (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    (lowerTriangularSubring n R : Set (Matrix n n R)) = {M | M.IsLowerTriangular} := by rfl

/-- Simultaneous row and column reindexing along `OrderDual.toDual : n ≃ nᵒᵈ` restricts to a
covariant ring isomorphism `lowerTriangularSubring n R ≃+* upperTriangularSubring nᵒᵈ R` over any
(not necessarily commutative) ring `R`. -/
def lowerTriangularOrderDualEquiv (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    lowerTriangularSubring n R ≃+* upperTriangularSubring nᵒᵈ R where
  toFun M := ⟨reindex OrderDual.toDual OrderDual.toDual M.val,
    mem_upperTriangularSubring.mpr (blockTriangular_reindex_iff.mpr M.property)⟩
  invFun N := ⟨reindex OrderDual.ofDual OrderDual.ofDual N.val,
    blockTriangular_reindex_iff.mpr (mem_upperTriangularSubring.mp N.property)⟩
  left_inv M := Subtype.ext (by ext i j; simp)
  right_inv N := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (map_mul (reindexRingEquiv R OrderDual.toDual) A.val B.val)
  map_add' A B := Subtype.ext (map_add (reindexRingEquiv R OrderDual.toDual) A.val B.val)

/-- Definitional matrix underlying `Matrix.lowerTriangularOrderDualEquiv`. -/
theorem lowerTriangularOrderDualEquiv_def (n R : Type*) [Fintype n] [LinearOrder n] [Ring R]
    (M : lowerTriangularSubring n R) :
    (lowerTriangularOrderDualEquiv n R M : Matrix nᵒᵈ nᵒᵈ R) =
      reindex OrderDual.toDual OrderDual.toDual M.val := by rfl

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

@[simp, grind =]
theorem mem_lowerTriangularSubring {M : Matrix n n R} :
    M ∈ lowerTriangularSubring n R ↔ M.IsLowerTriangular := by rfl

/-- The underlying subsemiring of `Matrix.lowerTriangularSubring n R` is
`Matrix.blockTriangularSubsemiring R OrderDual.toDual`. -/
theorem toSubsemiring_lowerTriangularSubring :
    (lowerTriangularSubring n R).toSubsemiring =
      blockTriangularSubsemiring R (OrderDual.toDual : n → nᵒᵈ) := by rfl

/-- A single-entry matrix `single i j r` with `j ≤ i` belongs to `lowerTriangularSubring n R`. -/
theorem single_mem_lowerTriangularSubring {i j : n} (hji : j ≤ i) (r : R) :
    single i j r ∈ lowerTriangularSubring n R :=
  blockTriangular_single' (b := id) hji r

/-- Every diagonal matrix `Matrix.diagonal d` belongs to `lowerTriangularSubring n R`. -/
theorem diagonal_mem_lowerTriangularSubring (d : n → R) :
    diagonal d ∈ lowerTriangularSubring n R :=
  blockTriangular_diagonal d

/-- Every diagonal matrix is lower-triangular:
`diagonalSubring n R ≤ lowerTriangularSubring n R`. -/
theorem diagonalSubring_le_lowerTriangularSubring :
    diagonalSubring n R ≤ lowerTriangularSubring n R :=
  fun _ hM _ _ hij ↦ mem_diagonalSubring.mp hM _ _ (ne_of_lt hij)

@[simp, grind =]
theorem lowerTriangularOrderDualEquiv_apply (M : lowerTriangularSubring n R) (i j : nᵒᵈ) :
    (lowerTriangularOrderDualEquiv n R M : Matrix nᵒᵈ nᵒᵈ R) i j =
      M.val (OrderDual.ofDual i) (OrderDual.ofDual j) := by rfl

@[simp, grind =]
theorem lowerTriangularOrderDualEquiv_symm_apply (N : upperTriangularSubring nᵒᵈ R) (i j : n) :
    ((lowerTriangularOrderDualEquiv n R).symm N : Matrix n n R) i j =
      N.val (OrderDual.toDual i) (OrderDual.toDual j) := by rfl

end LowerTriangularSubring

/-! ### 2. Diagonal ring projection and the strictly lower-triangular two-sided ideal -/

section StrictLowerIdealDefs

/-- The canonical diagonal ring homomorphism `lowerTriangularSubring n R →+* (n → R)` extracting
the main diagonal `fun i ↦ M i i`. -/
def lowerTriangularDiagRingHom (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    lowerTriangularSubring n R →+* (n → R) where
  toFun M i := M.val i i
  map_one' := funext fun i ↦ one_apply_eq i
  map_mul' A B := funext fun i ↦ mul_apply_diag_of_isLowerTriangular A.property B.property i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional function underlying `Matrix.lowerTriangularDiagRingHom`. -/
theorem lowerTriangularDiagRingHom_def (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    ⇑(lowerTriangularDiagRingHom n R) = fun M i ↦ M.val i i := by rfl

/-- The two-sided ideal of strictly lower-triangular matrices inside `lowerTriangularSubring n R`,
defined as the kernel of `Matrix.lowerTriangularDiagRingHom n R`. -/
def strictLowerIdeal (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    Ideal (lowerTriangularSubring n R) :=
  RingHom.ker (lowerTriangularDiagRingHom n R)

/-- Definitional characterization of `Matrix.strictLowerIdeal` as the kernel of
`Matrix.lowerTriangularDiagRingHom`. -/
theorem strictLowerIdeal_def (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    strictLowerIdeal n R = RingHom.ker (lowerTriangularDiagRingHom n R) := by rfl

/-- `Matrix.strictLowerIdeal n R` is a two-sided ideal of `lowerTriangularSubring n R`. -/
instance instIsTwoSidedStrictLowerIdeal (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    (strictLowerIdeal n R).IsTwoSided :=
  inferInstanceAs (RingHom.ker (lowerTriangularDiagRingHom n R)).IsTwoSided

end StrictLowerIdealDefs

section StrictLowerIdealLemmas

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

@[simp, grind =]
theorem lowerTriangularDiagRingHom_apply (M : lowerTriangularSubring n R) (i : n) :
    lowerTriangularDiagRingHom n R M i = M.val i i := by rfl

/-- Evaluating `Matrix.lowerTriangularDiagRingHom` on `Matrix.diagonal d` recovers `d`. -/
@[simp, grind =]
theorem lowerTriangularDiagRingHom_diagonal (d : n → R) :
    lowerTriangularDiagRingHom n R ⟨diagonal d, diagonal_mem_lowerTriangularSubring d⟩ = d :=
  funext fun i ↦ diagonal_apply_eq d i

variable (n R) in
/-- The diagonal ring homomorphism `Matrix.lowerTriangularDiagRingHom n R` is surjective. -/
theorem lowerTriangularDiagRingHom_surjective :
    Function.Surjective (lowerTriangularDiagRingHom n R) :=
  fun d ↦ ⟨⟨diagonal d, diagonal_mem_lowerTriangularSubring d⟩,
    lowerTriangularDiagRingHom_diagonal d⟩

@[simp, grind =]
theorem mem_strictLowerIdeal_iff {x : lowerTriangularSubring n R} :
    x ∈ strictLowerIdeal n R ↔ ∀ i : n, x.val i i = 0 := by
  rw [strictLowerIdeal_def, RingHom.mem_ker, funext_iff]
  rfl

/-- An element of `lowerTriangularSubring n R` belongs to `strictLowerIdeal n R` if and only if
all entries on and above the main diagonal vanish (`i ≤ j → x.1 i j = 0`). -/
theorem mem_strictLowerIdeal_iff_forall_le {x : lowerTriangularSubring n R} :
    x ∈ strictLowerIdeal n R ↔ ∀ i j : n, i ≤ j → x.val i j = 0 := by
  rw [mem_strictLowerIdeal_iff]
  refine ⟨fun hx i j hij ↦ ?_, fun h i ↦ h i i le_rfl⟩
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact x.property hlt
  · exact hx i

/-- An element `x : lowerTriangularSubring n R` belongs to `strictLowerIdeal n R` if and only if
`x.1` is strictly block-triangular with respect to `OrderDual.toDual`. -/
theorem mem_strictLowerIdeal_iff_strictBlockTriangular {x : lowerTriangularSubring n R} :
    x ∈ strictLowerIdeal n R ↔ x.val.StrictBlockTriangular OrderDual.toDual := by
  rw [mem_strictLowerIdeal_iff_forall_le]
  exact forall₂_congr fun _ _ ↦ imp_congr_left OrderDual.toDual_le_toDual.symm

/-- Every strictly lower-triangular matrix unit `single i j r` (`j < i`) lies in
`strictLowerIdeal n R`. -/
theorem single_mem_strictLowerIdeal {i j : n} (hji : j < i) (r : R) :
    (⟨single i j r, single_mem_lowerTriangularSubring hji.le r⟩ :
      lowerTriangularSubring n R) ∈ strictLowerIdeal n R := by
  rw [mem_strictLowerIdeal_iff]
  intro k
  exact single_apply_of_ne _ _ _ _ _ fun ⟨hik, hjk⟩ ↦ hji.ne (hjk.trans hik.symm)

end StrictLowerIdealLemmas

/-! ### 3. Nilpotency, quotient equivalence, unit reflection, and Jacobson radical -/

section QuotientEquiv

/-- Explicit computable ring isomorphism `(lowerTriangularSubring n R ⧸ strictLowerIdeal n R) ≃+*
(n → R)` descending `Matrix.lowerTriangularDiagRingHom n R` with section `d ↦ diagonal d`. -/
def lowerTriangularQuotStrictLowerEquiv (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    (lowerTriangularSubring n R ⧸ strictLowerIdeal n R) ≃+* (n → R) :=
  RingHom.quotientKerEquivOfRightInverse
    (g := fun d ↦ ⟨diagonal d, diagonal_mem_lowerTriangularSubring d⟩)
    lowerTriangularDiagRingHom_diagonal

end QuotientEquiv

section NilpotencyAndJacobson

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

/-- **Uniform nilpotency bound on `strictLowerIdeal n R`.** Over any unital ring `R`, every
`x ∈ strictLowerIdeal n R` satisfies `x ^ Fintype.card n = 0`. -/
theorem pow_card_eq_zero_of_mem_strictLowerIdeal {x : lowerTriangularSubring n R}
    (hx : x ∈ strictLowerIdeal n R) :
    x ^ Fintype.card n = 0 :=
  Subtype.ext
    (pow_card_eq_zero_of_apply_eq_zero_of_le (b := (OrderDual.toDual : n → nᵒᵈ))
      fun _ _ h ↦ mem_strictLowerIdeal_iff_strictBlockTriangular.mp hx h)

/-- Every element of `strictLowerIdeal n R` is nilpotent in `lowerTriangularSubring n R`. -/
theorem isNilpotent_of_mem_strictLowerIdeal {x : lowerTriangularSubring n R}
    (hx : x ∈ strictLowerIdeal n R) :
    IsNilpotent x :=
  ⟨Fintype.card n, pow_card_eq_zero_of_mem_strictLowerIdeal hx⟩

/-- Over any (not necessarily commutative) ring `R`, the strictly lower-triangular ideal
`strictLowerIdeal n R` is contained in `Ring.jacobson (lowerTriangularSubring n R)`. -/
theorem strictLowerIdeal_le_jacobson :
    strictLowerIdeal n R ≤ Ring.jacobson (lowerTriangularSubring n R) :=
  fun _ hx ↦ TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    isNilpotent_of_mem_strictLowerIdeal ((strictLowerIdeal n R).mul_mem_left y hx)

@[simp, grind =]
theorem lowerTriangularQuotStrictLowerEquiv_apply_mk (M : lowerTriangularSubring n R) :
    lowerTriangularQuotStrictLowerEquiv n R
      (Ideal.Quotient.mk (strictLowerIdeal n R) M) = fun i ↦ M.val i i := by rfl

@[simp, grind =]
theorem lowerTriangularQuotStrictLowerEquiv_symm_apply (d : n → R) :
    (lowerTriangularQuotStrictLowerEquiv n R).symm d =
      Ideal.Quotient.mk (strictLowerIdeal n R)
        ⟨diagonal d, diagonal_mem_lowerTriangularSubring d⟩ := by rfl

/-- **Diagonal unit characterization in `lowerTriangularSubring n R`.** Over any (not necessarily
commutative) ring `R`, `x : lowerTriangularSubring n R` is a two-sided unit in
`lowerTriangularSubring n R` if and only if every diagonal entry `x.1 i i` is a two-sided unit in
`R`. -/
theorem isUnit_lowerTriangularSubring_iff {x : lowerTriangularSubring n R} :
    IsUnit x ↔ ∀ i : n, IsUnit (x.val i i) := by
  rw [← Ring.isUnit_quotient_mk_iff_of_le_jacobson strictLowerIdeal_le_jacobson,
    ← isUnit_map_iff (lowerTriangularQuotStrictLowerEquiv n R),
    lowerTriangularQuotStrictLowerEquiv_apply_mk, Pi.isUnit_iff]

private lemma one_add_mul_diag_apply (y x : lowerTriangularSubring n R) (i : n) :
    (1 + y * x).val i i = 1 + y.val i i * x.val i i := by
  rw [← lowerTriangularDiagRingHom_apply, map_add, map_one, map_mul]
  rfl

/-- **Jacobson radical of `lowerTriangularSubring n R` over arbitrary rings.** An element
`x : lowerTriangularSubring n R` lies in `Ring.jacobson (lowerTriangularSubring n R)` if and only
if every diagonal entry `x.1 i i` lies in `Ring.jacobson R`. -/
theorem mem_jacobson_lowerTriangularSubring_iff {x : lowerTriangularSubring n R} :
    x ∈ Ring.jacobson (lowerTriangularSubring n R) ↔ ∀ i : n, x.val i i ∈ Ring.jacobson R := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    isUnit_lowerTriangularSubring_iff, one_add_mul_diag_apply]
  refine ⟨fun hx i r ↦ ?_, fun hx y i ↦ hx i (y.val i i)⟩
  simpa using hx ⟨single i i r, single_mem_lowerTriangularSubring le_rfl r⟩ i

end NilpotencyAndJacobson

section DivisionRingJacobson

/-- **Jacobson radical of `lowerTriangularSubring n D` over a division ring.** For any finite
linearly ordered index type `n` and any (not necessarily commutative) division ring `D`,
`Ring.jacobson (lowerTriangularSubring n D) = strictLowerIdeal n D`. -/
theorem jacobson_lowerTriangularSubring_eq_strictLowerIdeal (n D : Type*) [Fintype n]
    [LinearOrder n] [DivisionRing D] :
    Ring.jacobson (lowerTriangularSubring n D) = strictLowerIdeal n D := by
  refine le_antisymm (fun x hx ↦ mem_strictLowerIdeal_iff.mpr fun i ↦ ?_)
    strictLowerIdeal_le_jacobson
  by_contra hne
  let y : lowerTriangularSubring n D :=
    ⟨single i i (-(x.val i i)⁻¹), single_mem_lowerTriangularSubring le_rfl _⟩
  have hu : IsUnit ((1 + y * x).val i i) :=
    isUnit_lowerTriangularSubring_iff.mp
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx y) i
  have hzero : (1 + y * x).val i i = 0 := by
    rw [one_add_mul_diag_apply]
    simp [y, inv_mul_cancel₀ hne]
  rw [hzero] at hu
  exact not_isUnit_zero hu

end DivisionRingJacobson

/-! ### 4. Exact finite cardinalities on `Fin m` -/

section FiniteCardinalities

private def strictLowerEntriesEquiv (m : ℕ) (R : Type*) [Ring R] :
    strictLowerIdeal (Fin m) R ≃ ({p : Fin m × Fin m // p.2 < p.1} → R) where
  toFun x p := x.val.val p.val.1 p.val.2
  invFun f := ⟨⟨Matrix.of fun i j ↦ if h : j < i then f ⟨(i, j), h⟩ else 0,
    fun i j hij ↦ by
      have hnot : ¬ j < i := asymm (OrderDual.toDual_lt_toDual.mp hij)
      simp [hnot]⟩,
    mem_strictLowerIdeal_iff.mpr fun i ↦ by simp⟩
  left_inv x := by
    ext i j
    by_cases h : j < i
    · simp [h]
    · simp only [of_apply, dite_eq_right h]
      exact (mem_strictLowerIdeal_iff_forall_le.mp x.property i j (not_lt.mp h)).symm
  right_inv f := funext fun ⟨⟨i, j⟩, h⟩ ↦ by simp [h]

private lemma card_strictLowerIndex (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.2 < p.1} = m * (m - 1) / 2 := by
  let e : {p : Fin m × Fin m // p.2 < p.1} ≃ Σ i : Fin m, Fin i.val :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, ⟨j.val, h⟩⟩
      invFun := fun ⟨i, ⟨k, hk⟩⟩ ↦ ⟨(i, ⟨k, hk.trans i.isLt⟩), hk⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) m, Finset.sum_range_id]

private lemma diag_add_strictLower_apply {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]
    (d : n → R) (s : strictLowerIdeal n R) (i : n) :
    (diagonal d + s.val.val) i i = d i := by
  rw [Matrix.add_apply, diagonal_apply_eq, mem_strictLowerIdeal_iff.mp s.property i, add_zero]

private def lowerTriangularDiagStrictEquiv (n R : Type*) [Fintype n] [LinearOrder n] [Ring R] :
    lowerTriangularSubring n R ≃ (n → R) × strictLowerIdeal n R where
  toFun M :=
    (fun i ↦ M.val i i,
     ⟨M - ⟨diagonal fun i ↦ M.val i i, diagonal_mem_lowerTriangularSubring _⟩,
      mem_strictLowerIdeal_iff.mpr fun i ↦ by simp⟩)
  invFun p := ⟨diagonal p.1, diagonal_mem_lowerTriangularSubring p.1⟩ + p.2.val
  left_inv M := by simp
  right_inv := fun ⟨d, s⟩ ↦ by
    ext i
    · exact diag_add_strictLower_apply d s i
    · rename_i j
      change (diagonal d + s.val.val - diagonal fun k ↦ (diagonal d + s.val.val) k k) i j =
          s.val.val i j
      have hdiag : (fun k ↦ (diagonal d + s.val.val) k k) = d :=
        funext fun k ↦ diag_add_strictLower_apply d s k
      rw [hdiag, add_sub_cancel_left]

private noncomputable def unitsLowerTriangularEquiv (n R : Type*) [Fintype n] [LinearOrder n]
    [Ring R] : (lowerTriangularSubring n R)ˣ ≃ (n → Rˣ) × strictLowerIdeal n R where
  toFun u :=
    (fun i ↦ (isUnit_lowerTriangularSubring_iff.mp u.isUnit i).unit,
     (lowerTriangularDiagStrictEquiv n R u.val).2)
  invFun p :=
    (isUnit_lowerTriangularSubring_iff.mpr fun i ↦ by
      rw [show ((lowerTriangularDiagStrictEquiv n R).symm (fun k ↦ (p.1 k).val, p.2)).val i i =
          (p.1 i).val from diag_add_strictLower_apply (fun k ↦ (p.1 k).val) p.2 i]
      exact (p.1 i).isUnit).unit
  left_inv u := by
    apply Units.ext
    exact (lowerTriangularDiagStrictEquiv n R).symm_apply_apply u.val
  right_inv := fun ⟨u, s⟩ ↦ by
    dsimp only
    have hdiag (i : n) :
        ((lowerTriangularDiagStrictEquiv n R).symm (fun k ↦ (u k).val, s)).val i i = (u i).val :=
      diag_add_strictLower_apply (fun k ↦ (u k).val) s i
    refine Prod.mk.injEq _ _ _ _ |>.mpr ⟨funext fun i ↦ Units.ext (hdiag i), ?_⟩
    exact congrArg Prod.snd
      ((lowerTriangularDiagStrictEquiv n R).apply_symm_apply (fun k ↦ (u k).val, s))

private lemma add_strictLowerCount (m : ℕ) :
    m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
  cases m with
  | zero => rfl
  | succ k =>
    have hmul : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_right _ _ (by positivity), add_comm]

/-- **Exact cardinality of `strictLowerIdeal (Fin m) R` over a finite ring.** -/
theorem card_strictLowerIdeal (m : ℕ) (R : Type*) [Ring R] [Finite R] :
    Nat.card (strictLowerIdeal (Fin m) R) = Nat.card R ^ (m * (m - 1) / 2) := by
  let _ : Fintype R := Fintype.ofFinite R
  rw [Nat.card_congr (strictLowerEntriesEquiv m R), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {p : Fin m × Fin m // p.2 < p.1}), card_strictLowerIndex]

/-- **Exact cardinality of `lowerTriangularSubring (Fin m) R` over a finite ring.** -/
theorem card_lowerTriangularSubring (m : ℕ) (R : Type*) [Ring R] [Finite R] :
    Nat.card (lowerTriangularSubring (Fin m) R) = Nat.card R ^ (m * (m + 1) / 2) := by
  rw [Nat.card_congr (lowerTriangularDiagStrictEquiv (Fin m) R), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, card_strictLowerIdeal, ← pow_add,
    add_strictLowerCount]

/-- **Exact cardinality of `(lowerTriangularSubring (Fin m) R)ˣ` over a finite ring.** -/
theorem card_units_lowerTriangularSubring (m : ℕ) (R : Type*) [Ring R] [Finite R] :
    Nat.card (lowerTriangularSubring (Fin m) R)ˣ =
      Nat.card Rˣ ^ m * Nat.card R ^ (m * (m - 1) / 2) := by
  rw [Nat.card_congr (unitsLowerTriangularEquiv (Fin m) R), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, card_strictLowerIdeal]

end FiniteCardinalities

/-! ### 5. Concrete witnesses and division-ring sharpness over `ℤ`, `ℚ`, and `ZMod 4` -/

section Witnesses

/-- Strict inclusion witness `Diag_2(ℤ) < L_2(ℤ)`: `E_{1, 0}` is lower-triangular but not
diagonal. -/
theorem diagonalSubring_two_int_lt_lowerTriangularSubring :
    diagonalSubring (Fin 2) ℤ < lowerTriangularSubring (Fin 2) ℤ := by
  refine lt_of_le_of_ne diagonalSubring_le_lowerTriangularSubring fun heq ↦ ?_
  have hmem : single (1 : Fin 2) 0 (1 : ℤ) ∈ diagonalSubring (Fin 2) ℤ := by
    rw [heq]; exact single_mem_lowerTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1
  have h10 := mem_diagonalSubring.mp hmem 1 0 (by decide)
  simp at h10

/-- Non-impropriety witness `L_2(ℤ) < ⊤`: `E_{0, 1}` is not lower-triangular. -/
theorem lowerTriangularSubring_two_int_lt_top :
    lowerTriangularSubring (Fin 2) ℤ < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : single (0 : Fin 2) 1 (1 : ℤ) ∈ lowerTriangularSubring (Fin 2) ℤ := by
    rw [heq]; trivial
  have h01 := hmem (by decide : (0 : Fin 2) < 1)
  simp at h01

/-- Noncommutativity witness in `L_2(ℤ)`: `E_{1, 0}` and `E_{0, 0}` belong to
`lowerTriangularSubring (Fin 2) ℤ` and satisfy `E_{1, 0} * E_{0, 0} ≠ E_{0, 0} * E_{1, 0}`. -/
theorem exists_mul_ne_comm_lowerTriangularSubring_two_int :
    ∃ A B : lowerTriangularSubring (Fin 2) ℤ, A * B ≠ B * A := by
  let A : lowerTriangularSubring (Fin 2) ℤ :=
    ⟨single 1 0 1, single_mem_lowerTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  let B : lowerTriangularSubring (Fin 2) ℤ :=
    ⟨single 0 0 1, single_mem_lowerTriangularSubring le_rfl 1⟩
  refine ⟨A, B, fun hab ↦ ?_⟩
  have h10 : (A.val * B.val) 1 0 = (B.val * A.val) 1 0 :=
    congrFun (congrFun (congrArg Subtype.val hab) 1) 0
  simp [A, B] at h10

/-- Over `ℚ`, `strictLowerIdeal (Fin 2) ℚ` is nonzero (witnessed by `E_{1, 0}`). -/
theorem strictLowerIdeal_two_rat_ne_bot :
    strictLowerIdeal (Fin 2) ℚ ≠ ⊥ := fun hbot ↦ by
  let E10 : lowerTriangularSubring (Fin 2) ℚ :=
    ⟨single 1 0 1, single_mem_lowerTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hmem : E10 ∈ strictLowerIdeal (Fin 2) ℚ :=
    single_mem_strictLowerIdeal (by decide : (0 : Fin 2) < 1) 1
  rw [hbot, Submodule.mem_bot] at hmem
  have h10 : E10.val 1 0 = 0 := congrFun (congrFun (congrArg Subtype.val hmem) 1) 0
  simp [E10] at h10

/-- Over `ℚ`, `strictLowerIdeal (Fin 2) ℚ` is proper (`1 ∉ strictLowerIdeal (Fin 2) ℚ`). -/
theorem strictLowerIdeal_two_rat_ne_top :
    strictLowerIdeal (Fin 2) ℚ ≠ ⊤ := fun htop ↦ by
  have h00 : (1 : lowerTriangularSubring (Fin 2) ℚ).val 0 0 = 0 :=
    mem_strictLowerIdeal_iff.mp (htop ▸ Submodule.mem_top) 0
  simp at h00

/-- Concrete division-ring witness on `Fin 2` over `ℚ`: the Jacobson radical of `L_2(ℚ)` equals
`strictLowerIdeal (Fin 2) ℚ`. -/
theorem jacobson_lowerTriangularSubring_two_rat_eq_strictLowerIdeal :
    Ring.jacobson (lowerTriangularSubring (Fin 2) ℚ) = strictLowerIdeal (Fin 2) ℚ :=
  jacobson_lowerTriangularSubring_eq_strictLowerIdeal (Fin 2) ℚ

/-- **Sharpness of `[DivisionRing D]` in `jacobson_lowerTriangularSubring_eq_strictLowerIdeal`.**
Over the finite local ring `ZMod 4` (which is not a division ring), the inclusion
`strictLowerIdeal (Fin 2) (ZMod 4) < Ring.jacobson (lowerTriangularSubring (Fin 2) (ZMod 4))` is
strict, witnessed by the scalar matrix `2 I_2`. -/
theorem strictLowerIdeal_two_zmod_four_lt_jacobson :
    strictLowerIdeal (Fin 2) (ZMod 4) <
      Ring.jacobson (lowerTriangularSubring (Fin 2) (ZMod 4)) := by
  refine lt_of_le_of_ne strictLowerIdeal_le_jacobson fun heq ↦ ?_
  let M : lowerTriangularSubring (Fin 2) (ZMod 4) :=
    ⟨diagonal fun _ ↦ 2, diagonal_mem_lowerTriangularSubring _⟩
  have hjac : M ∈ Ring.jacobson (lowerTriangularSubring (Fin 2) (ZMod 4)) :=
    mem_jacobson_lowerTriangularSubring_iff.mpr fun i ↦ by
      simpa [M] using Ring.two_mem_jacobson_zmod_four
  rw [← heq, mem_strictLowerIdeal_iff] at hjac
  exact (by decide : (2 : ZMod 4) ≠ 0) (hjac 0)

end Witnesses

end Matrix
