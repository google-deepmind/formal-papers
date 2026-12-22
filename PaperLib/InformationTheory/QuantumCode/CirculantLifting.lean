module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import PaperLib.InformationTheory.Coding.CyclicIdempotent

/-!
# Cyclic Polynomial Quotient Rings, Conjugation, and Circulant Lifting

Algebraic infrastructure for cyclic binary polynomial quotient rings `R_L = F_2[D] / (D^L + 1)`,
polynomial conjugation, matrix conjugate transpose, circulant permutation matrices, and
conjugate-compatible block-circulant and flattened matrix lifting:

1. **Binary cyclic polynomial quotient ring**: `TauCeti.BinaryCyclicRing L`, canonical generator
   `TauCeti.binaryCyclicGen L`, characteristic-two identity `TauCeti.binaryCyclicRing_add_self`,
   generator order `TauCeti.binaryCyclicGen_pow_self`, invertibility for `L ≠ 0`
   (`TauCeti.binaryCyclicGen_mul_pow_sub_one`, `TauCeti.isUnit_binaryCyclicGen`), ideal
   identification `TauCeti.ideal_span_X_pow_add_one_eq`, and coordinate isomorphism
   `TauCeti.binaryCyclicRingEquivFin L : BinaryCyclicRing L ≃ₗ[ZMod 2] (Fin L → ZMod 2)`.
2. **Polynomial conjugation**: `TauCeti.polyConj L` sending `D ↦ D ^ (L - 1)`, generator and sum
   formulas (`TauCeti.polyConj_gen`, `TauCeti.polyConj_gen_pow`, `TauCeti.polyConj_sum_fin`),
   involutivity `TauCeti.polyConj_involutive`, and ring automorphism `TauCeti.polyConjRingEquiv L`.
3. **Matrix conjugate transpose**: `TauCeti.matConjTranspose B` (`B^*`) with algebraic laws for
   zero, identity, addition, multiplication, involution, column/row concatenation, and Kronecker
   products.
4. **Circulant permutation matrices**: `TauCeti.circPermMatrix L s` (`Circ_L(s)`), equivalence
   with `Matrix.circulant`, monoid identities (`circPermMatrix_zero`, `circPermMatrix_add`,
   `circPermMatrix_pow`, `circPermMatrix_self`), and transpose formula
   `TauCeti.circPermMatrix_transpose`.
5. **Circulant lifting and conjugate compatibility**: algebra homomorphism `TauCeti.circLift L`,
   injectivity `TauCeti.circLift_injective`, predicate `TauCeti.IsConjugateCompatible`, and
   `TauCeti.isConjugateCompatible_circLift`.
6. **Block-circulant and flattened matrix lifting**: `TauCeti.liftBlockMatrixWith`,
   `TauCeti.circLiftBlockMatrix`, `TauCeti.liftMatrixWith`, and `TauCeti.circLiftMatrix` with
   compatibility lemmas for zero, identity, addition, multiplication, conjugate transpose, and
   column/row block concatenation.
7. **Concrete witnesses**: positive conjugate-compatibility witness on `BinaryCyclicRing 4` at
   `1 + D` (`TauCeti.circLift_polyConj_one_add_gen_four`) and negative witness on
   `BinaryCyclicRing 3` (`TauCeti.exists_ringHom_not_isConjugateCompatible`).

## Main declarations

* `TauCeti.BinaryCyclicRing`, `TauCeti.binaryCyclicGen`, `TauCeti.binaryCyclicRing_add_self`,
  `TauCeti.binaryCyclicGen_pow_self`, `TauCeti.binaryCyclicGen_mul_pow_sub_one`,
  `TauCeti.isUnit_binaryCyclicGen`, `TauCeti.ideal_span_X_pow_add_one_eq`,
  `TauCeti.binaryCyclicRingEquivFin`.
* `TauCeti.polyConj`, `TauCeti.polyConj_gen`, `TauCeti.polyConj_involutive`,
  `TauCeti.polyConjRingEquiv`, `TauCeti.polyConj_gen_pow`, `TauCeti.polyConj_sum_fin`.
* `TauCeti.matConjTranspose`, `TauCeti.matConjTranspose_def`, `TauCeti.matConjTranspose_apply`,
  `TauCeti.matConjTranspose_zero`, `TauCeti.matConjTranspose_one`, `TauCeti.matConjTranspose_add`,
  `TauCeti.matConjTranspose_mul`, `TauCeti.matConjTranspose_involutive`,
  `TauCeti.matConjTranspose_fromCols`, `TauCeti.matConjTranspose_fromRows`,
  `TauCeti.matConjTranspose_kronecker`.
* `TauCeti.circPermMatrix`, `TauCeti.circPermMatrix_eq_circulant`, `TauCeti.circPermMatrix_zero`,
  `TauCeti.circPermMatrix_add`, `TauCeti.circPermMatrix_pow`, `TauCeti.circPermMatrix_self`,
  `TauCeti.circPermMatrix_transpose`.
* `TauCeti.circLift`, `TauCeti.circLift_gen`, `TauCeti.circLift_gen_pow`,
  `TauCeti.circLift_sum_fin`, `TauCeti.circLift_injective`, `TauCeti.IsConjugateCompatible`,
  `TauCeti.isConjugateCompatible_circLift`.
* `TauCeti.liftBlockMatrixWith`, `TauCeti.circLiftBlockMatrix`, `TauCeti.liftMatrixWith`,
  `TauCeti.circLiftMatrix` and their `_zero`, `_one`, `_add`, `_mul`, `_matConjTranspose`,
  `_fromCols`, and `_fromRows` compatibility theorems.
* `TauCeti.polyConj_one_add_gen_four`, `TauCeti.circLift_polyConj_one_add_gen_four`,
  `TauCeti.exists_ringHom_not_isConjugateCompatible`.

## References

* Vahid Nourozi, Mohsen Moradi, Roxana Smarandache, David G. M. Mitchell, *Lifted-Product QLDPC
  Codes in the Polynomial Domain*, arXiv:2609.01305 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Kronecker Matrix

namespace TauCeti

/-! ### Binary cyclic polynomial quotient rings -/

noncomputable section BinaryCyclicRing

/-- The binary cyclic polynomial quotient ring `F_2[D] / (D ^ L + 1)`. -/
abbrev BinaryCyclicRing (L : ℕ) :=
  (ZMod 2)[X] ⧸ Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X])

/-- The canonical generator `D mod (D ^ L + 1)` of `BinaryCyclicRing L`. -/
def binaryCyclicGen (L : ℕ) : BinaryCyclicRing L :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X])) Polynomial.X

/-- Every element of `BinaryCyclicRing L` satisfies `x + x = 0`. -/
@[simp]
theorem binaryCyclicRing_add_self {L : ℕ} (x : BinaryCyclicRing L) : x + x = 0 := by
  rw [← two_smul ℕ x, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

/-- The `L`-th power of `binaryCyclicGen L` equals `1`. -/
@[simp]
theorem binaryCyclicGen_pow_self (L : ℕ) : binaryCyclicGen L ^ L = 1 := by
  have hmem : Polynomial.X ^ L + 1 ∈
      Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X]) :=
    Ideal.subset_span rfl
  have h0 : binaryCyclicGen L ^ L + 1 = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  calc binaryCyclicGen L ^ L
      = binaryCyclicGen L ^ L + (1 + 1) := by rw [binaryCyclicRing_add_self, add_zero]
    _ = (binaryCyclicGen L ^ L + 1) + 1 := by rw [add_assoc]
    _ = 1 := by rw [h0, zero_add]

private lemma binaryCyclicGen_pow_mod (L k : ℕ) :
    binaryCyclicGen L ^ (k % L) = binaryCyclicGen L ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k L]
  rw [pow_add, pow_mul, binaryCyclicGen_pow_self, one_pow, one_mul]

/-- For `L ≠ 0`, `binaryCyclicGen L ^ (L - 1)` is the multiplicative inverse of
`binaryCyclicGen L`. -/
@[simp]
theorem binaryCyclicGen_mul_pow_sub_one (L : ℕ) [NeZero L] :
    binaryCyclicGen L * binaryCyclicGen L ^ (L - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos L), binaryCyclicGen_pow_self]

/-- For `L ≠ 0`, `binaryCyclicGen L` is a unit in `BinaryCyclicRing L`. -/
theorem isUnit_binaryCyclicGen (L : ℕ) [NeZero L] : IsUnit (binaryCyclicGen L) :=
  isUnit_iff_exists_inv.mpr ⟨binaryCyclicGen L ^ (L - 1), binaryCyclicGen_mul_pow_sub_one L⟩

/-- Over `ZMod 2`, the ideal `(X ^ L + 1)` coincides with `(X ^ L - 1)`. -/
theorem ideal_span_X_pow_add_one_eq (L : ℕ) :
    Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X]) =
      Ideal.span ({Polynomial.X ^ L - 1} : Set (ZMod 2)[X]) := by
  have h1 : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg, CharTwo.neg_one_eq_one]
  rw [sub_eq_add_neg, h1]

/-- For `L ≠ 0`, the canonical `ZMod 2`-linear isomorphism between `BinaryCyclicRing L` and
coefficient vectors `Fin L → ZMod 2` of degree-bounded remainder polynomials. -/
def binaryCyclicRingEquivFin (L : ℕ) [NeZero L] :
    BinaryCyclicRing L ≃ₗ[ZMod 2] (Fin L → ZMod 2) :=
  let f : (Fin L → ZMod 2) →ₗ[ZMod 2] BinaryCyclicRing L :=
    { toFun := fun a ↦ ∑ i : Fin L, a i • binaryCyclicGen L ^ (i : ℕ)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hbij : Function.Bijective f := by
    let eQuot : ((ZMod 2)[X] ⧸ Ideal.span ({Polynomial.X ^ L - 1} : Set (ZMod 2)[X])) ≃
        BinaryCyclicRing L :=
      (Ideal.quotEquivOfEq (ideal_span_X_pow_add_one_eq L)).symm.toEquiv
    have hcomp : (f : (Fin L → ZMod 2) → BinaryCyclicRing L) =
        eQuot ∘ cyclicQuotLinearEquiv (ZMod 2) L := by
      ext a
      change (∑ i : Fin L, a i • binaryCyclicGen L ^ (i : ℕ)) =
        (Ideal.quotEquivOfEq (ideal_span_X_pow_add_one_eq L)).symm
          (Ideal.Quotient.mk _ (codewordToPoly a))
      rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
      change (∑ i : Fin L, a i • binaryCyclicGen L ^ (i : ℕ)) =
        Ideal.Quotient.mk _ (∑ i : Fin L, Polynomial.monomial (i : ℕ) (a i))
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Ideal.Quotient.mkₐ (ZMod 2) _ (a i • Polynomial.X ^ (i : ℕ)) = _
      rw [← Polynomial.smul_X_eq_monomial, map_smul, map_pow]
      rfl
    rw [hcomp]
    exact eQuot.bijective.comp (cyclicQuotLinearEquiv (ZMod 2) L).bijective
  (LinearEquiv.ofBijective f hbij).symm

/-- Inverse evaluation of `binaryCyclicRingEquivFin L`, expanding a coordinate vector in the
power basis `1, D, ..., D ^ (L - 1)`. -/
@[simp]
theorem binaryCyclicRingEquivFin_symm_apply (L : ℕ) [NeZero L] (a : Fin L → ZMod 2) :
    (binaryCyclicRingEquivFin L).symm a = ∑ i : Fin L, a i • binaryCyclicGen L ^ (i : ℕ) := (rfl)

/-- Expansion of any element `p : BinaryCyclicRing L` (`L ≠ 0`) in the power basis via
`binaryCyclicRingEquivFin L`. -/
theorem eq_sum_binaryCyclicRingEquivFin {L : ℕ} [NeZero L] (p : BinaryCyclicRing L) :
    p = ∑ i : Fin L, binaryCyclicRingEquivFin L p i • binaryCyclicGen L ^ (i : ℕ) := by
  rw [← binaryCyclicRingEquivFin_symm_apply, LinearEquiv.symm_apply_apply]

/-- `binaryCyclicRingEquivFin L` maps `binaryCyclicGen L ^ (i : ℕ)` to `Pi.single i 1`. -/
@[simp]
theorem binaryCyclicRingEquivFin_gen_pow (L : ℕ) [NeZero L] (i : Fin L) :
    binaryCyclicRingEquivFin L (binaryCyclicGen L ^ (i : ℕ)) = Pi.single i 1 := by
  rw [← LinearEquiv.eq_symm_apply, binaryCyclicRingEquivFin_symm_apply]
  simp

end BinaryCyclicRing

/-! ### Polynomial conjugation -/

noncomputable section PolyConj

/-- Polynomial conjugation `p(D) ↦ p(D ^ (L - 1))` on `BinaryCyclicRing L`. -/
def polyConj (L : ℕ) : BinaryCyclicRing L →ₐ[ZMod 2] BinaryCyclicRing L :=
  { Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X]))
      (Polynomial.eval₂RingHom (algebraMap (ZMod 2) (BinaryCyclicRing L))
        (binaryCyclicGen L ^ (L - 1)))
      (fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        have hpow : (binaryCyclicGen L ^ (L - 1)) ^ L + 1 = 0 := by
          rw [← pow_mul, mul_comm, pow_mul, binaryCyclicGen_pow_self, one_pow,
            binaryCyclicRing_add_self]
        simp [hpow]) with
    commutes' := fun r ↦ by
      change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (Polynomial.C r)) = _
      rw [Ideal.Quotient.lift_mk]
      simp }

/-- Polynomial conjugation sends `binaryCyclicGen L` to `binaryCyclicGen L ^ (L - 1)`. -/
@[simp]
theorem polyConj_gen (L : ℕ) :
    polyConj L (binaryCyclicGen L) = binaryCyclicGen L ^ (L - 1) := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = _
  rw [Ideal.Quotient.lift_mk]
  simp

/-- For `L ≠ 0`, `polyConj L` maps `binaryCyclicGen L ^ s` to
`binaryCyclicGen L ^ ((L - s % L) % L)`. -/
theorem polyConj_gen_pow (L : ℕ) [NeZero L] (s : ℕ) :
    polyConj L (binaryCyclicGen L ^ s) = binaryCyclicGen L ^ ((L - s % L) % L) := by
  rw [map_pow, polyConj_gen, ← pow_mul, ← binaryCyclicGen_pow_mod L ((L - 1) * s),
    ← binaryCyclicGen_pow_mod L ((L - s % L) % L)]
  congr 1
  rw [← ZMod.natCast_eq_natCast_iff']
  have hL : 1 ≤ L := NeZero.pos L
  have hs : s % L ≤ L := (Nat.mod_lt s (NeZero.pos L)).le
  simp only [Nat.cast_mul, Nat.cast_sub hL, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
    Nat.cast_sub hs]
  ring

/-- Explicit action of `polyConj L` (`L ≠ 0`) on canonical `Fin L`-indexed polynomial sums. -/
theorem polyConj_sum_fin (L : ℕ) [NeZero L] (a : Fin L → ZMod 2) :
    polyConj L (∑ i : Fin L, a i • binaryCyclicGen L ^ (i : ℕ)) =
      ∑ i : Fin L, a i • binaryCyclicGen L ^ ((L - (i : ℕ)) % L) := by
  simp only [map_sum, map_smul, polyConj_gen_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.mod_eq_of_lt i.isLt]

/-- For `L ≠ 0`, polynomial conjugation `polyConj L` is an involution. -/
theorem polyConj_involutive (L : ℕ) [NeZero L] : Function.Involutive (polyConj L) := by
  have hcomp : (polyConj L).comp (polyConj L) = AlgHom.id (ZMod 2) (BinaryCyclicRing L) := by
    apply Ideal.Quotient.algHom_ext (ZMod 2)
    apply Polynomial.algHom_ext
    change polyConj L (polyConj L (binaryCyclicGen L)) = binaryCyclicGen L
    rw [polyConj_gen, polyConj_gen_pow]
    conv_rhs => rw [← pow_one (binaryCyclicGen L), ← binaryCyclicGen_pow_mod L 1]
    congr 1
    rw [← ZMod.natCast_eq_natCast_iff']
    have hL : 1 ≤ L := NeZero.pos L
    have hm : (L - 1) % L ≤ L := (Nat.mod_lt _ (NeZero.pos L)).le
    simp only [ZMod.natCast_mod, Nat.cast_sub hm, Nat.cast_sub hL, ZMod.natCast_self, zero_sub,
      neg_neg, Nat.cast_one]
  intro p
  exact AlgHom.congr_fun hcomp p

/-- Simplification of double polynomial conjugation `polyConj L (polyConj L p)` for `L ≠ 0`. -/
@[simp]
theorem polyConj_polyConj {L : ℕ} [NeZero L] (p : BinaryCyclicRing L) :
    polyConj L (polyConj L p) = p :=
  polyConj_involutive L p

/-- Polynomial conjugation as a ring automorphism of `BinaryCyclicRing L` for `L ≠ 0`. -/
def polyConjRingEquiv (L : ℕ) [NeZero L] : BinaryCyclicRing L ≃+* BinaryCyclicRing L where
  toFun := polyConj L
  invFun := polyConj L
  left_inv := polyConj_involutive L
  right_inv := polyConj_involutive L
  map_mul' := map_mul (polyConj L)
  map_add' := map_add (polyConj L)

@[simp, grind =]
theorem polyConjRingEquiv_apply (L : ℕ) [NeZero L] (p : BinaryCyclicRing L) :
    polyConjRingEquiv L p = polyConj L p := (rfl)

@[simp, grind =]
theorem polyConjRingEquiv_symm_apply (L : ℕ) [NeZero L] (p : BinaryCyclicRing L) :
    (polyConjRingEquiv L).symm p = polyConj L p := (rfl)

end PolyConj

/-! ### Matrix conjugate transpose over `BinaryCyclicRing L` -/

noncomputable section MatConjTranspose

/-- Entrywise conjugate transpose `B^*` of a matrix `B` over `BinaryCyclicRing L`. -/
def matConjTranspose {m n : Type*} {L : ℕ} (B : Matrix m n (BinaryCyclicRing L)) :
    Matrix n m (BinaryCyclicRing L) :=
  (Bᵀ).map (polyConj L)

/-- Defining equation for `matConjTranspose`. -/
theorem matConjTranspose_def {m n : Type*} {L : ℕ} (B : Matrix m n (BinaryCyclicRing L)) :
    matConjTranspose B = (Bᵀ).map (polyConj L) := (rfl)

/-- Entrywise evaluation of `matConjTranspose`. -/
@[simp, grind =]
theorem matConjTranspose_apply {m n : Type*} {L : ℕ} (B : Matrix m n (BinaryCyclicRing L))
    (i : n) (j : m) :
    matConjTranspose B i j = polyConj L (B j i) := (rfl)

@[simp]
theorem matConjTranspose_zero {m n : Type*} {L : ℕ} :
    matConjTranspose (0 : Matrix m n (BinaryCyclicRing L)) = 0 := by
  ext i j
  simp

@[simp]
theorem matConjTranspose_one {n : Type*} [DecidableEq n] {L : ℕ} :
    matConjTranspose (1 : Matrix n n (BinaryCyclicRing L)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp]
theorem matConjTranspose_add {m n : Type*} {L : ℕ}
    (A B : Matrix m n (BinaryCyclicRing L)) :
    matConjTranspose (A + B) = matConjTranspose A + matConjTranspose B := by
  ext i j
  simp

@[simp]
theorem matConjTranspose_smul {m n : Type*} {L : ℕ} (c : ZMod 2)
    (B : Matrix m n (BinaryCyclicRing L)) :
    matConjTranspose (c • B) = c • matConjTranspose B := by
  ext i j
  simp

@[simp]
theorem matConjTranspose_mul {l m n : Type*} [Fintype m] {L : ℕ}
    (A : Matrix l m (BinaryCyclicRing L)) (B : Matrix m n (BinaryCyclicRing L)) :
    matConjTranspose (A * B) = matConjTranspose B * matConjTranspose A := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- For `L ≠ 0`, `matConjTranspose` is an involution on matrices over `BinaryCyclicRing L`. -/
@[simp]
theorem matConjTranspose_involutive {m n : Type*} {L : ℕ} [NeZero L]
    (B : Matrix m n (BinaryCyclicRing L)) :
    matConjTranspose (matConjTranspose B) = B := by
  ext i j
  simp

@[simp]
theorem matConjTranspose_fromCols {m n₁ n₂ : Type*} {L : ℕ}
    (A₁ : Matrix m n₁ (BinaryCyclicRing L)) (A₂ : Matrix m n₂ (BinaryCyclicRing L)) :
    matConjTranspose (Matrix.fromCols A₁ A₂) =
      Matrix.fromRows (matConjTranspose A₁) (matConjTranspose A₂) := by
  ext (i | i) j <;> simp

@[simp]
theorem matConjTranspose_fromRows {m₁ m₂ n : Type*} {L : ℕ}
    (A₁ : Matrix m₁ n (BinaryCyclicRing L)) (A₂ : Matrix m₂ n (BinaryCyclicRing L)) :
    matConjTranspose (Matrix.fromRows A₁ A₂) =
      Matrix.fromCols (matConjTranspose A₁) (matConjTranspose A₂) := by
  ext i (j | j) <;> simp

@[simp]
theorem matConjTranspose_kronecker {l m n p : Type*} {L : ℕ}
    (A : Matrix l m (BinaryCyclicRing L)) (B : Matrix n p (BinaryCyclicRing L)) :
    matConjTranspose (A ⊗ₖ B) = matConjTranspose A ⊗ₖ matConjTranspose B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

end MatConjTranspose

/-! ### Circulant permutation matrices -/

section CircPermMatrix

/-- The `L × L` binary circulant permutation matrix `Circ_L(s)` with `(i, j)` entry `1` when
`(j : ℕ) % L = ((i : ℕ) + s) % L` and `0` otherwise. -/
def circPermMatrix (L s : ℕ) : Matrix (Fin L) (Fin L) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j : ℕ) % L = ((i : ℕ) + s) % L then 1 else 0

/-- Entrywise evaluation of `circPermMatrix L s`. -/
@[simp, grind =]
theorem circPermMatrix_apply (L s : ℕ) (i j : Fin L) :
    circPermMatrix L s i j = if (j : ℕ) % L = ((i : ℕ) + s) % L then 1 else 0 := (rfl)

/-- `circPermMatrix L s` expressed as `Matrix.circulant`. -/
theorem circPermMatrix_eq_circulant (L s : ℕ) :
    circPermMatrix L s =
      Matrix.circulant fun k : Fin L ↦ if (k : ℕ) = (L - s % L) % L then 1 else 0 := by
  cases L with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i j
    simp only [circPermMatrix_apply, Matrix.circulant_apply]
    have hiff : (j : ℕ) % (m + 1) = ((i : ℕ) + s) % (m + 1) ↔
        ((i - j : Fin (m + 1)) : ℕ) = (m + 1 - s % (m + 1)) % (m + 1) := by
      conv_rhs =>
        rw [← Nat.mod_eq_of_lt (i - j).isLt, ← Nat.mod_mod (m + 1 - s % (m + 1)) (m + 1)]
      rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', Fin.val_sub]
      have hj : (j : ℕ) ≤ m + 1 := j.isLt.le
      have hs : s % (m + 1) ≤ m + 1 := (Nat.mod_lt s (Nat.succ_pos m)).le
      have h1 : (((m + 1 - (j : ℕ) + (i : ℕ) : ℕ) : ZMod (m + 1))) =
          ((i : ℕ) : ZMod (m + 1)) - ((j : ℕ) : ZMod (m + 1)) := by
        rw [Nat.cast_add, Nat.cast_sub hj, ZMod.natCast_self]
        ring
      have h2 : (((m + 1 - s % (m + 1) : ℕ) : ZMod (m + 1))) = -(s : ZMod (m + 1)) := by
        rw [Nat.cast_sub hs, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, h1, h2, Nat.cast_add]
      constructor <;> intro h
      · rw [h]; ring
      · calc ((j : ℕ) : ZMod (m + 1))
            = ((i : ℕ) : ZMod (m + 1)) -
                (((i : ℕ) : ZMod (m + 1)) - ((j : ℕ) : ZMod (m + 1))) := by ring
          _ = ((i : ℕ) : ZMod (m + 1)) - -(s : ZMod (m + 1)) := by rw [h]
          _ = ((i : ℕ) : ZMod (m + 1)) + (s : ZMod (m + 1)) := by ring
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Shift `0` yields the `L × L` identity matrix. -/
@[simp]
theorem circPermMatrix_zero (L : ℕ) : circPermMatrix L 0 = 1 := by
  ext i j
  simp [Matrix.one_apply, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff, eq_comm]

/-- Shift addition corresponds to matrix multiplication of circulant permutation matrices. -/
theorem circPermMatrix_add (L s t : ℕ) :
    circPermMatrix L (s + t) = circPermMatrix L s * circPermMatrix L t := by
  cases L with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i j
    simp only [Matrix.mul_apply, circPermMatrix_apply]
    let k₀ : Fin (m + 1) := ⟨((i : ℕ) + s) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hsum : (∑ k : Fin (m + 1),
        (if (k : ℕ) % (m + 1) = ((i : ℕ) + s) % (m + 1) then (1 : ZMod 2) else 0) *
        (if (j : ℕ) % (m + 1) = ((k : ℕ) + t) % (m + 1) then 1 else 0)) =
        if (j : ℕ) % (m + 1) = ((k₀ : ℕ) + t) % (m + 1) then 1 else 0 := by
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k _ hk
        have hne : (k : ℕ) % (m + 1) ≠ ((i : ℕ) + s) % (m + 1) := by
          rw [Nat.mod_eq_of_lt k.isLt]
          exact fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    rw [hsum]
    simp [k₀, Nat.mod_add_mod, Nat.add_assoc]

/-- Powers of `circPermMatrix L s` multiply the shift parameter. -/
theorem circPermMatrix_pow (L s k : ℕ) :
    circPermMatrix L s ^ k = circPermMatrix L (s * k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← circPermMatrix_add, mul_add, mul_one]

private lemma circPermMatrix_mod (L s : ℕ) :
    circPermMatrix L (s % L) = circPermMatrix L s := by
  ext i j
  simp [Nat.add_mod_mod]

/-- Shift `L` equals the `L × L` identity matrix. -/
@[simp]
theorem circPermMatrix_self (L : ℕ) : circPermMatrix L L = 1 := by
  rw [← circPermMatrix_mod, Nat.mod_self, circPermMatrix_zero]

/-- For `L ≠ 0`, transposing `circPermMatrix L s` negates the shift modulo `L`. -/
theorem circPermMatrix_transpose (L : ℕ) [NeZero L] (s : ℕ) :
    (circPermMatrix L s)ᵀ = circPermMatrix L ((L - s % L) % L) := by
  ext i j
  simp only [Matrix.transpose_apply, circPermMatrix_apply]
  have hs : s % L ≤ L := (Nat.mod_lt s (NeZero.pos L)).le
  have hiff : (i : ℕ) % L = ((j : ℕ) + s) % L ↔
      (j : ℕ) % L = ((i : ℕ) + (L - s % L) % L) % L := by
    simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hs,
      ZMod.natCast_self, zero_sub]
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

end CircPermMatrix

/-! ### Circulant lifting and conjugate compatibility -/

noncomputable section CircLift

/-- The standard circulant lifting `ZMod 2`-algebra homomorphism
`BinaryCyclicRing L →ₐ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2)` sending `D ↦ circPermMatrix L 1`.
-/
def circLift (L : ℕ) : BinaryCyclicRing L →ₐ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2) :=
  { Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X]))
      (Polynomial.aeval (circPermMatrix L 1) :
        (ZMod 2)[X] →ₐ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2)).toRingHom
      (fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        have hpow : circPermMatrix L 1 ^ L + 1 = 0 := by
          rw [circPermMatrix_pow, one_mul, circPermMatrix_self]
          ext i j
          simp [CharTwo.add_self_eq_zero]
        simp [hpow]) with
    commutes' := fun r ↦ by
      change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (Polynomial.C r)) = _
      rw [Ideal.Quotient.lift_mk]
      simp }

/-- `circLift L` maps `binaryCyclicGen L` to `circPermMatrix L 1`. -/
@[simp]
theorem circLift_gen (L : ℕ) : circLift L (binaryCyclicGen L) = circPermMatrix L 1 := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = _
  rw [Ideal.Quotient.lift_mk]
  simp

/-- `circLift L` maps `binaryCyclicGen L ^ s` to `circPermMatrix L s`. -/
theorem circLift_gen_pow (L s : ℕ) :
    circLift L (binaryCyclicGen L ^ s) = circPermMatrix L s := by
  rw [map_pow, circLift_gen, circPermMatrix_pow, one_mul]

/-- Explicit expansion of `circLift L` on `Fin L`-indexed polynomial sums. -/
theorem circLift_sum_fin (L : ℕ) (a : Fin L → ZMod 2) :
    circLift L (∑ s : Fin L, a s • binaryCyclicGen L ^ (s : ℕ)) =
      ∑ s : Fin L, a s • circPermMatrix L s := by
  simp only [map_sum, map_smul, circLift_gen_pow]

/-- For `L ≠ 0`, `circLift L` is injective. -/
theorem circLift_injective (L : ℕ) [NeZero L] : Function.Injective (circLift L) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  set a : Fin L → ZMod 2 := binaryCyclicRingEquivFin L p
  have hp_eq : p = ∑ s : Fin L, a s • binaryCyclicGen L ^ (s : ℕ) :=
    eq_sum_binaryCyclicRingEquivFin p
  rw [hp_eq, circLift_sum_fin] at hp
  have ha : a = 0 := by
    ext j
    have h0 := congrFun (congrFun hp ⟨0, NeZero.pos L⟩) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, circPermMatrix_apply, zero_add,
      Nat.mod_eq_of_lt j.isLt, Matrix.zero_apply] at h0
    have hsingle : (∑ s : Fin L,
        a s * if (j : ℕ) = (s : ℕ) % L then (1 : ZMod 2) else 0) = a j := by
      rw [Finset.sum_eq_single j]
      · simp [Nat.mod_eq_of_lt j.isLt]
      · intro s _ hs
        have hne : (j : ℕ) ≠ (s : ℕ) % L := by
          rw [Nat.mod_eq_of_lt s.isLt]
          exact fun h ↦ hs (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    rwa [hsingle] at h0
  rw [hp_eq, ha]
  simp

/-- A lifting map `Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2)` is
*conjugate-compatible* if `Φ (polyConj L p) = (Φ p)ᵀ` for all `p : BinaryCyclicRing L`. -/
def IsConjugateCompatible {L : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2)) : Prop :=
  ∀ p : BinaryCyclicRing L, Φ (polyConj L p) = (Φ p)ᵀ

@[simp, grind =]
theorem isConjugateCompatible_iff {L : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2)) :
    IsConjugateCompatible Φ ↔ ∀ p : BinaryCyclicRing L, Φ (polyConj L p) = (Φ p)ᵀ :=
  Iff.rfl

/-- For `L ≠ 0`, standard circulant lifting `circLift L` is conjugate-compatible. -/
theorem isConjugateCompatible_circLift (L : ℕ) [NeZero L] :
    IsConjugateCompatible (circLift L) := by
  intro p
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective p
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, Matrix.transpose_add, hf, hg]
  | monomial n a =>
    have hmk : Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ L + 1} : Set (ZMod 2)[X]))
        (Polynomial.monomial n a) = a • binaryCyclicGen L ^ n := by
      change Ideal.Quotient.mkₐ (ZMod 2) _ (Polynomial.monomial n a) = _
      rw [← Polynomial.smul_X_eq_monomial, map_smul, map_pow]
      rfl
    rw [hmk]
    simp only [map_smul, polyConj_gen_pow, circLift_gen_pow, Matrix.transpose_smul,
      circPermMatrix_transpose]

end CircLift

/-! ### Block-circulant and flattened matrix lifting -/

noncomputable section MatrixLifting

/-- Lift a matrix `B` over `BinaryCyclicRing L` to a block matrix indexed by
`(m × Fin L) × (n × Fin L)` by applying `Φ` to each entry. -/
def liftBlockMatrixWith {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix m n (BinaryCyclicRing L)) :
    Matrix (m × Fin L) (n × Fin L) (ZMod 2) :=
  Matrix.of fun i j ↦ Φ (B i.1 j.1) i.2 j.2

/-- Defining equation for `liftBlockMatrixWith`. -/
theorem liftBlockMatrixWith_def {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix m n (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ B = Matrix.of fun i j ↦ Φ (B i.1 j.1) i.2 j.2 := (rfl)

/-- Entrywise evaluation of `liftBlockMatrixWith`. -/
@[simp, grind =]
theorem liftBlockMatrixWith_apply {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix m n (BinaryCyclicRing L)) (i : m × Fin L) (j : n × Fin L) :
    liftBlockMatrixWith Φ B i j = Φ (B i.1 j.1) i.2 j.2 := (rfl)

@[simp]
theorem liftBlockMatrixWith_zero {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2)) :
    liftBlockMatrixWith Φ (0 : Matrix m n (BinaryCyclicRing L)) = 0 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp

@[simp]
theorem liftBlockMatrixWith_one {L : ℕ} {n : Type*} [DecidableEq n]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2)) :
    liftBlockMatrixWith Φ (1 : Matrix n n (BinaryCyclicRing L)) = 1 := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
  · have hne : (i, u) ≠ (j, v) := fun h ↦ hij (congrArg Prod.fst h)
    simp [hij, hne]

@[simp]
theorem liftBlockMatrixWith_add {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (A B : Matrix m n (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ (A + B) = liftBlockMatrixWith Φ A + liftBlockMatrixWith Φ B := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp

@[simp]
theorem liftBlockMatrixWith_mul {L : ℕ} {l m n : Type*} [Fintype m]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (A : Matrix l m (BinaryCyclicRing L)) (B : Matrix m n (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ (A * B) = liftBlockMatrixWith Φ A * liftBlockMatrixWith Φ B := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [liftBlockMatrixWith_apply, Matrix.mul_apply, map_sum, map_mul,
    Matrix.sum_apply, Fintype.sum_prod_type]

/-- Under conjugate compatibility of `Φ`, `liftBlockMatrixWith Φ` intertwines `matConjTranspose`
with matrix transpose. -/
theorem liftBlockMatrixWith_matConjTranspose {L : ℕ} {m n : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ) (B : Matrix m n (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ (matConjTranspose B) = (liftBlockMatrixWith Φ B)ᵀ := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [liftBlockMatrixWith_apply, matConjTranspose_apply, Matrix.transpose_apply]
  rw [hΦ (B j i), Matrix.transpose_apply]

/-- `liftBlockMatrixWith Φ` commutes with horizontal block concatenation `Matrix.fromCols` up to
canonical product-sum reindexing. -/
theorem liftBlockMatrixWith_fromCols {L : ℕ} {m n₁ n₂ : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m n₁ (BinaryCyclicRing L)) (B₂ : Matrix m n₂ (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ (Matrix.fromCols B₁ B₂) =
      Matrix.reindex (Equiv.refl _) (Equiv.sumProdDistrib n₁ n₂ (Fin L)).symm
        (Matrix.fromCols (liftBlockMatrixWith Φ B₁) (liftBlockMatrixWith Φ B₂)) := by
  ext ⟨i, u⟩ ⟨j | j, v⟩ <;> rfl

/-- `liftBlockMatrixWith Φ` commutes with vertical block concatenation `Matrix.fromRows` up to
canonical product-sum reindexing. -/
theorem liftBlockMatrixWith_fromRows {L : ℕ} {m₁ m₂ n : Type*}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n (BinaryCyclicRing L)) (B₂ : Matrix m₂ n (BinaryCyclicRing L)) :
    liftBlockMatrixWith Φ (Matrix.fromRows B₁ B₂) =
      Matrix.reindex (Equiv.sumProdDistrib m₁ m₂ (Fin L)).symm (Equiv.refl _)
        (Matrix.fromRows (liftBlockMatrixWith Φ B₁) (liftBlockMatrixWith Φ B₂)) := by
  ext ⟨i | i, u⟩ ⟨j, v⟩ <;> rfl

/-- Standard block-circulant lift `ℒ_L(B)` of a matrix `B` over `BinaryCyclicRing L`. -/
def circLiftBlockMatrix {L : ℕ} {m n : Type*} (B : Matrix m n (BinaryCyclicRing L)) :
    Matrix (m × Fin L) (n × Fin L) (ZMod 2) :=
  liftBlockMatrixWith (circLift L) B

/-- Defining equation for `circLiftBlockMatrix`. -/
theorem circLiftBlockMatrix_def {L : ℕ} {m n : Type*} (B : Matrix m n (BinaryCyclicRing L)) :
    circLiftBlockMatrix B = liftBlockMatrixWith (circLift L) B := (rfl)

/-- Entrywise evaluation of `circLiftBlockMatrix`. -/
@[simp, grind =]
theorem circLiftBlockMatrix_apply {L : ℕ} {m n : Type*} (B : Matrix m n (BinaryCyclicRing L))
    (i : m × Fin L) (j : n × Fin L) :
    circLiftBlockMatrix B i j = circLift L (B i.1 j.1) i.2 j.2 := (rfl)

@[simp]
theorem circLiftBlockMatrix_zero {L : ℕ} {m n : Type*} :
    circLiftBlockMatrix (0 : Matrix m n (BinaryCyclicRing L)) = 0 :=
  liftBlockMatrixWith_zero (circLift L).toRingHom

@[simp]
theorem circLiftBlockMatrix_one {L : ℕ} {n : Type*} [DecidableEq n] :
    circLiftBlockMatrix (1 : Matrix n n (BinaryCyclicRing L)) = 1 :=
  liftBlockMatrixWith_one (circLift L).toRingHom

@[simp]
theorem circLiftBlockMatrix_add {L : ℕ} {m n : Type*}
    (A B : Matrix m n (BinaryCyclicRing L)) :
    circLiftBlockMatrix (A + B) = circLiftBlockMatrix A + circLiftBlockMatrix B :=
  liftBlockMatrixWith_add (circLift L).toRingHom A B

@[simp]
theorem circLiftBlockMatrix_mul {L : ℕ} {l m n : Type*} [Fintype m]
    (A : Matrix l m (BinaryCyclicRing L)) (B : Matrix m n (BinaryCyclicRing L)) :
    circLiftBlockMatrix (A * B) = circLiftBlockMatrix A * circLiftBlockMatrix B :=
  liftBlockMatrixWith_mul (circLift L).toRingHom A B

/-- For `L ≠ 0`, `circLiftBlockMatrix` intertwines `matConjTranspose` with matrix transpose. -/
theorem circLiftBlockMatrix_matConjTranspose {L : ℕ} [NeZero L] {m n : Type*}
    (B : Matrix m n (BinaryCyclicRing L)) :
    circLiftBlockMatrix (matConjTranspose B) = (circLiftBlockMatrix B)ᵀ :=
  liftBlockMatrixWith_matConjTranspose (circLift L) (isConjugateCompatible_circLift L) B

/-- `circLiftBlockMatrix` commutes with `Matrix.fromCols` up to canonical product-sum
reindexing. -/
theorem circLiftBlockMatrix_fromCols {L : ℕ} {m n₁ n₂ : Type*}
    (B₁ : Matrix m n₁ (BinaryCyclicRing L)) (B₂ : Matrix m n₂ (BinaryCyclicRing L)) :
    circLiftBlockMatrix (Matrix.fromCols B₁ B₂) =
      Matrix.reindex (Equiv.refl _) (Equiv.sumProdDistrib n₁ n₂ (Fin L)).symm
        (Matrix.fromCols (circLiftBlockMatrix B₁) (circLiftBlockMatrix B₂)) :=
  liftBlockMatrixWith_fromCols (circLift L) B₁ B₂

/-- `circLiftBlockMatrix` commutes with `Matrix.fromRows` up to canonical product-sum
reindexing. -/
theorem circLiftBlockMatrix_fromRows {L : ℕ} {m₁ m₂ n : Type*}
    (B₁ : Matrix m₁ n (BinaryCyclicRing L)) (B₂ : Matrix m₂ n (BinaryCyclicRing L)) :
    circLiftBlockMatrix (Matrix.fromRows B₁ B₂) =
      Matrix.reindex (Equiv.sumProdDistrib m₁ m₂ (Fin L)).symm (Equiv.refl _)
        (Matrix.fromRows (circLiftBlockMatrix B₁) (circLiftBlockMatrix B₂)) :=
  liftBlockMatrixWith_fromRows (circLift L) B₁ B₂

/-- Canonically flattened `(m * L) × (n * L)` matrix lift along `Φ` via `finProdFinEquiv`. -/
def liftMatrixWith {L m n : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    Matrix (Fin (m * L)) (Fin (n * L)) (ZMod 2) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (liftBlockMatrixWith Φ B)

/-- Defining equation for `liftMatrixWith`. -/
theorem liftMatrixWith_def {L m n : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    liftMatrixWith Φ B =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (liftBlockMatrixWith Φ B) := (rfl)

/-- Entrywise evaluation of `liftMatrixWith` on product indices. -/
@[simp, grind =]
theorem liftMatrixWith_apply {L m n : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L))
    (i : Fin m) (u : Fin L) (j : Fin n) (v : Fin L) :
    liftMatrixWith Φ B (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      Φ (B i j) u v := by
  simp [liftMatrixWith]

@[simp]
theorem liftMatrixWith_zero {L m n : ℕ}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2)) :
    liftMatrixWith Φ (0 : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) = 0 := by
  ext r c
  simp [liftMatrixWith]

@[simp]
theorem liftMatrixWith_one {L n : ℕ}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2)) :
    liftMatrixWith Φ (1 : Matrix (Fin n) (Fin n) (BinaryCyclicRing L)) = 1 := by
  ext r c
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

@[simp]
theorem liftMatrixWith_add {L m n : ℕ}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (A B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    liftMatrixWith Φ (A + B) = liftMatrixWith Φ A + liftMatrixWith Φ B := by
  ext r c
  simp [liftMatrixWith]

@[simp]
theorem liftMatrixWith_mul {L l m n : ℕ}
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (A : Matrix (Fin l) (Fin m) (BinaryCyclicRing L))
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    liftMatrixWith Φ (A * B) = liftMatrixWith Φ A * liftMatrixWith Φ B := by
  ext r c
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [liftMatrixWith_apply]
  change liftBlockMatrixWith Φ (A * B) (i, u) (j, v) = _
  rw [liftBlockMatrixWith_mul]
  simp only [Matrix.mul_apply, liftMatrixWith]
  rw [← finProdFinEquiv.sum_comp]
  simp

/-- Under conjugate compatibility of `Φ`, `liftMatrixWith Φ` intertwines `matConjTranspose` with
matrix transpose. -/
theorem liftMatrixWith_matConjTranspose {L m n : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ) (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    liftMatrixWith Φ (matConjTranspose B) = (liftMatrixWith Φ B)ᵀ := by
  rw [liftMatrixWith, liftMatrixWith, liftBlockMatrixWith_matConjTranspose Φ hΦ B,
    Matrix.transpose_reindex]

private lemma finProdFinEquiv_finSumFinEquiv_inl (n₁ n₂ L : ℕ) (j : Fin n₁) (v : Fin L) :
    finProdFinEquiv (finSumFinEquiv (.inl j), v) =
      Fin.cast (Nat.add_mul n₁ n₂ L).symm (finSumFinEquiv (.inl (finProdFinEquiv (j, v)))) := by
  ext
  simp [finProdFinEquiv, finSumFinEquiv]

private lemma finProdFinEquiv_finSumFinEquiv_inr (n₁ n₂ L : ℕ) (j : Fin n₂) (v : Fin L) :
    finProdFinEquiv (finSumFinEquiv (.inr j), v) =
      Fin.cast (Nat.add_mul n₁ n₂ L).symm (finSumFinEquiv (.inr (finProdFinEquiv (j, v)))) := by
  ext
  simp [finProdFinEquiv, finSumFinEquiv]
  ring

/-- `liftMatrixWith Φ` commutes with horizontal block concatenation `Matrix.fromCols` up to
canonical `Fin` sum-product reindexing. -/
theorem liftMatrixWith_fromCols {L m n₁ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m) (Fin n₂) (BinaryCyclicRing L)) :
    liftMatrixWith Φ (Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols B₁ B₂)) =
      Matrix.reindex (Equiv.refl _) (finSumFinEquiv.trans (finCongr (Nat.add_mul n₁ n₂ L).symm))
        (Matrix.fromCols (liftMatrixWith Φ B₁) (liftMatrixWith Φ B₂)) := by
  ext r c
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨k, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
  · rw [liftMatrixWith_apply, finProdFinEquiv_finSumFinEquiv_inl]
    simp [Matrix.reindex_apply]
  · rw [liftMatrixWith_apply, finProdFinEquiv_finSumFinEquiv_inr]
    simp [Matrix.reindex_apply]

/-- `liftMatrixWith Φ` commutes with vertical block concatenation `Matrix.fromRows` up to
canonical `Fin` sum-product reindexing. -/
theorem liftMatrixWith_fromRows {L m₁ m₂ n : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n) (BinaryCyclicRing L)) :
    liftMatrixWith Φ (Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B₁ B₂)) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ L).symm)) (Equiv.refl _)
        (Matrix.fromRows (liftMatrixWith Φ B₁) (liftMatrixWith Φ B₂)) := by
  ext r c
  obtain ⟨⟨k, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · rw [liftMatrixWith_apply, finProdFinEquiv_finSumFinEquiv_inl]
    simp [Matrix.reindex_apply]
  · rw [liftMatrixWith_apply, finProdFinEquiv_finSumFinEquiv_inr]
    simp [Matrix.reindex_apply]

/-- Canonically flattened `(m * L) × (n * L)` standard circulant lift of a matrix `B` over
`BinaryCyclicRing L`. -/
def circLiftMatrix {L m n : ℕ} (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    Matrix (Fin (m * L)) (Fin (n * L)) (ZMod 2) :=
  liftMatrixWith (circLift L) B

/-- Defining equation for `circLiftMatrix`. -/
theorem circLiftMatrix_def {L m n : ℕ} (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    circLiftMatrix B = liftMatrixWith (circLift L) B := (rfl)

/-- Entrywise evaluation of `circLiftMatrix` on product indices. -/
@[simp, grind =]
theorem circLiftMatrix_apply {L m n : ℕ} (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L))
    (i : Fin m) (u : Fin L) (j : Fin n) (v : Fin L) :
    circLiftMatrix B (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      circLift L (B i j) u v := by
  simp [circLiftMatrix]

@[simp]
theorem circLiftMatrix_zero {L m n : ℕ} :
    circLiftMatrix (0 : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) = 0 :=
  liftMatrixWith_zero (circLift L).toRingHom

@[simp]
theorem circLiftMatrix_one {L n : ℕ} :
    circLiftMatrix (1 : Matrix (Fin n) (Fin n) (BinaryCyclicRing L)) = 1 :=
  liftMatrixWith_one (circLift L).toRingHom

@[simp]
theorem circLiftMatrix_add {L m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    circLiftMatrix (A + B) = circLiftMatrix A + circLiftMatrix B :=
  liftMatrixWith_add (circLift L).toRingHom A B

@[simp]
theorem circLiftMatrix_mul {L l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) (BinaryCyclicRing L))
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    circLiftMatrix (A * B) = circLiftMatrix A * circLiftMatrix B :=
  liftMatrixWith_mul (circLift L).toRingHom A B

/-- For `L ≠ 0`, `circLiftMatrix` intertwines `matConjTranspose` with matrix transpose. -/
theorem circLiftMatrix_matConjTranspose {L m n : ℕ} [NeZero L]
    (B : Matrix (Fin m) (Fin n) (BinaryCyclicRing L)) :
    circLiftMatrix (matConjTranspose B) = (circLiftMatrix B)ᵀ :=
  liftMatrixWith_matConjTranspose (circLift L) (isConjugateCompatible_circLift L) B

/-- `circLiftMatrix` commutes with horizontal block concatenation `Matrix.fromCols` up to
canonical `Fin` sum-product reindexing. -/
theorem circLiftMatrix_fromCols {L m n₁ n₂ : ℕ}
    (B₁ : Matrix (Fin m) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m) (Fin n₂) (BinaryCyclicRing L)) :
    circLiftMatrix (Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols B₁ B₂)) =
      Matrix.reindex (Equiv.refl _) (finSumFinEquiv.trans (finCongr (Nat.add_mul n₁ n₂ L).symm))
        (Matrix.fromCols (circLiftMatrix B₁) (circLiftMatrix B₂)) :=
  liftMatrixWith_fromCols (circLift L) B₁ B₂

/-- `circLiftMatrix` commutes with vertical block concatenation `Matrix.fromRows` up to
canonical `Fin` sum-product reindexing. -/
theorem circLiftMatrix_fromRows {L m₁ m₂ n : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n) (BinaryCyclicRing L)) :
    circLiftMatrix (Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B₁ B₂)) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_mul m₁ m₂ L).symm)) (Equiv.refl _)
        (Matrix.fromRows (circLiftMatrix B₁) (circLiftMatrix B₂)) :=
  liftMatrixWith_fromRows (circLift L) B₁ B₂

end MatrixLifting

/-! ### Concrete positive and negative conjugate-compatibility witnesses -/

noncomputable section Witnesses

/-- In `BinaryCyclicRing 4`, the conjugate of `1 + D` is `1 + D ^ 3`. -/
theorem polyConj_one_add_gen_four :
    polyConj 4 (1 + binaryCyclicGen 4) = 1 + binaryCyclicGen 4 ^ 3 := by
  simp

/-- Positive conjugate-compatibility witness on `BinaryCyclicRing 4` at `1 + D`:
`circLift 4 (polyConj 4 (1 + binaryCyclicGen 4)) = (circLift 4 (1 + binaryCyclicGen 4))ᵀ`
and both equal `1 + circPermMatrix 4 3`. -/
theorem circLift_polyConj_one_add_gen_four :
    circLift 4 (polyConj 4 (1 + binaryCyclicGen 4)) =
      (circLift 4 (1 + binaryCyclicGen 4))ᵀ ∧
    circLift 4 (polyConj 4 (1 + binaryCyclicGen 4)) = 1 + circPermMatrix 4 3 := by
  refine ⟨isConjugateCompatible_circLift 4 (1 + binaryCyclicGen 4), ?_⟩
  simp [circLift_gen_pow]

/-- Negative witness on `BinaryCyclicRing 3`: conjugating `circPermMatrix 3 1` by an invertible
non-orthogonal matrix yields `A` with rows `[0, 1, 1]`, `[0, 0, 1]`, `[1, 1, 0]` satisfying
`A ^ 3 = 1`, whose induced ring homomorphism
`BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2)` fails conjugate compatibility. -/
theorem exists_ringHom_not_isConjugateCompatible :
    ∃ Φ : BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2),
      ¬ IsConjugateCompatible Φ := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else if i = 1 then (if j = 2 then 1 else 0)
    else (if j = 2 then 0 else 1)
  have hA3 : A ^ 3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let Φ : BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ 3 + 1} : Set (ZMod 2)[X]))
      (Polynomial.aeval A :
        (ZMod 2)[X] →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2)).toRingHom
      fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        have hpow : A ^ 3 + 1 = 0 := by
          rw [hA3]
          ext i j
          fin_cases i <;> fin_cases j <;> decide
        simp [hpow]
  refine ⟨Φ, fun hcompat ↦ ?_⟩
  have hgen := hcompat (binaryCyclicGen 3)
  have hgenA : Φ (binaryCyclicGen 3) = A := by
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = A
    rw [Ideal.Quotient.lift_mk]
    simp
  have hL : Φ (polyConj 3 (binaryCyclicGen 3)) = A ^ 2 := by
    rw [polyConj_gen, map_pow, hgenA]
  have hR : (Φ (binaryCyclicGen 3))ᵀ = Aᵀ := by
    rw [hgenA]
  rw [hL, hR] at hgen
  have h00 := congrFun (congrFun hgen 0) 0
  have hval00 : (A ^ 2) 0 0 = 1 := by decide
  have hvalT00 : Aᵀ 0 0 = 0 := by decide
  rw [hval00, hvalT00] at h00
  exact one_ne_zero h00

end Witnesses

end TauCeti
