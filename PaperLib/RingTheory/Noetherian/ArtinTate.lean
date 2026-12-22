module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Zariski's Lemma, Noncommutative Artin--Tate Reduction, and Central Multiples

This module develops finiteness, centrality, and polynomial-divisibility theorems for commutative
and noncommutative algebras over fields and Noetherian commutative rings, building on the center
algebra infrastructure of `TauCeti.Algebra.Subalgebra.Center`:

1. **Centers, matrix-algebraic algebras, and column companion matrices**:
   - The field structure `PaperLib.Subalgebra.instFieldCenter` on `Subalgebra.center R D` for a
     division `R`-algebra `D`, extending `CommRing (Subalgebra.center R D)` without diamonds,
     together with coercion lemmas `PaperLib.Subalgebra.coe_inv_center` and
     `PaperLib.Subalgebra.coe_div_center`.
   - Matrix-algebraic algebras `PaperLib.Algebra.IsMatrixAlgebraic R A`, requiring every matrix
     algebra `Matrix (Fin n) (Fin n) A` to be algebraic over `R`, with
     `PaperLib.Algebra.isMatrixAlgebraic_iff`, `PaperLib.Algebra.IsMatrixAlgebraic.instMatrix`,
     `PaperLib.Algebra.IsMatrixAlgebraic.instSelf`, `PaperLib.AlgEquiv.isMatrixAlgebraic_iff`,
     `PaperLib.Algebra.IsMatrixAlgebraic.of_finite`, and the positive and negative nontrivial
     witnesses `PaperLib.Algebra.isMatrixAlgebraic_rat` and
     `PaperLib.Polynomial.not_isMatrixAlgebraic_rat`.
   - Column companion matrices `PaperLib.Matrix.colCompanion n b` and entry evaluation lemmas
     `PaperLib.Matrix.colCompanion_def`, `PaperLib.Matrix.colCompanion_apply`,
     `PaperLib.Matrix.colCompanion_apply_of_add_one_eq`, and
     `PaperLib.Matrix.colCompanion_apply_of_add_one_ne`.
2. **Finite-type invariance, Zariski's Lemma, and rational function fields**:
   - Isomorphism invariance `PaperLib.AlgEquiv.finiteType_iff` and the separation witness
     `PaperLib.Algebra.exists_nontrivial_finiteType_and_not_moduleFinite` (`ℚ[X]`).
   - Zariski's Lemma (`PaperLib.Field.finiteType_iff_moduleFinite`,
     `PaperLib.Field.finiteType_iff_finiteType_and_isAlgebraic`, `PaperLib.Field.finiteType_tfae`)
     and the non-finiteness of `RatFunc k` (`PaperLib.RatFunc.not_moduleFinite`,
     `PaperLib.RatFunc.not_finiteType`).
3. **Noncommutative Artin--Tate lemma and division-algebra center reductions**:
   - Noncommutative Artin--Tate descent `PaperLib.Algebra.fg_of_fg_of_fg_noncomm` and center
     finite-type descent `PaperLib.Algebra.FiniteType.center_of_moduleFinite`.
   - Base-versus-center finiteness reductions for division algebras over a field
     (`PaperLib.DivisionRing.moduleFinite_center_of_finiteType`,
     `PaperLib.DivisionRing.moduleFinite_of_finiteType_of_moduleFinite_center`,
     `PaperLib.DivisionRing.moduleFinite_of_finiteType_of_center_imp`).
4. **Companion-matrix column power congruences and Goodearl--Warfield's central multiple theorem**:
   - Column power congruences modulo `f * R[X]`
     (`PaperLib.Polynomial.exists_sum_C_pow_mul_X_pow_eq`,
     `PaperLib.Polynomial.exists_sum_C_colCompanion_mul_X_pow_eq`,
     `PaperLib.Polynomial.exists_sum_C_colCompanion_pow_mul_X_pow_eq`).
   - Units in algebraic domains over a field (`PaperLib.Algebra.IsAlgebraic.isUnit_of_ne_zero`),
     centrality of base polynomials (`PaperLib.Polynomial.C_algebraMap_comm`,
     `PaperLib.Polynomial.map_algebraMap_comm`), and Goodearl--Warfield's central multiple theorem
     (`PaperLib.Polynomial.exists_central_mul_eq_of_isMatrixAlgebraic`,
     `PaperLib.Polynomial.exists_central_mul_eq_of_finite`).

## Main declarations

- `PaperLib.Subalgebra.instFieldCenter`, `PaperLib.Subalgebra.coe_inv_center`,
  `PaperLib.Subalgebra.coe_div_center`
- `PaperLib.Algebra.IsMatrixAlgebraic`, `PaperLib.Algebra.isMatrixAlgebraic_iff`,
  `PaperLib.Algebra.IsMatrixAlgebraic.instMatrix`, `PaperLib.Algebra.IsMatrixAlgebraic.instSelf`,
  `PaperLib.AlgEquiv.isMatrixAlgebraic_iff`, `PaperLib.Algebra.IsMatrixAlgebraic.of_finite`,
  `PaperLib.Algebra.isMatrixAlgebraic_rat`, `PaperLib.Polynomial.not_isMatrixAlgebraic_rat`
- `PaperLib.Matrix.colCompanion`, `PaperLib.Matrix.colCompanion_def`,
  `PaperLib.Matrix.colCompanion_apply`, `PaperLib.Matrix.colCompanion_apply_of_add_one_eq`,
  `PaperLib.Matrix.colCompanion_apply_of_add_one_ne`
- `PaperLib.AlgEquiv.finiteType_iff`,
  `PaperLib.Algebra.exists_nontrivial_finiteType_and_not_moduleFinite`,
  `PaperLib.Field.finiteType_iff_moduleFinite`,
  `PaperLib.Field.finiteType_iff_finiteType_and_isAlgebraic`,
  `PaperLib.Field.finiteType_tfae`, `PaperLib.RatFunc.not_moduleFinite`,
  `PaperLib.RatFunc.not_finiteType`
- `PaperLib.Algebra.fg_of_fg_of_fg_noncomm`,
  `PaperLib.Algebra.FiniteType.center_of_moduleFinite`,
  `PaperLib.DivisionRing.moduleFinite_center_of_finiteType`,
  `PaperLib.DivisionRing.moduleFinite_of_finiteType_of_moduleFinite_center`,
  `PaperLib.DivisionRing.moduleFinite_of_finiteType_of_center_imp`
- `PaperLib.Polynomial.exists_sum_C_pow_mul_X_pow_eq`,
  `PaperLib.Polynomial.exists_sum_C_colCompanion_mul_X_pow_eq`,
  `PaperLib.Polynomial.exists_sum_C_colCompanion_pow_mul_X_pow_eq`,
  `PaperLib.Algebra.IsAlgebraic.isUnit_of_ne_zero`, `PaperLib.Polynomial.C_algebraMap_comm`,
  `PaperLib.Polynomial.map_algebraMap_comm`,
  `PaperLib.Polynomial.exists_central_mul_eq_of_isMatrixAlgebraic`,
  `PaperLib.Polynomial.exists_central_mul_eq_of_finite`

## References

- E. Artin and J. T. Tate, *A Note on Finite Ring Extensions*, Journal of the Mathematical Society
  of Japan, 1951, `doi:10.2969/jmsj/00310074`.
- M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley, 1969.
- J. C. McConnell and J. Chris Robson, *Noncommutative Noetherian Rings*, American Mathematical
  Society, 2001, `doi:10.1090/gsm/030`.
-/

public section

open Polynomial

namespace PaperLib

/-! ### Centers, matrix-algebraic algebras, and column companion matrices -/

section CenterField

variable {R D : Type*} [CommSemiring R] [DivisionRing D] [Algebra R D]

namespace Subalgebra

/-- The center `Subalgebra.center R D` of a division `R`-algebra `D` is a field, sharing the same
underlying `CommRing` structure as `Subring.center D` without diamonds. -/
scoped instance instFieldCenter : Field (Subalgebra.center R D) :=
  inferInstanceAs (Field (Subring.center D))

/-- Inversion in the field `Subalgebra.center R D` coincides with inversion in `D`. -/
@[scoped simp, scoped norm_cast]
theorem coe_inv_center (z : Subalgebra.center R D) :
    ((z⁻¹ : Subalgebra.center R D) : D) = (z : D)⁻¹ :=
  rfl

/-- Division in the field `Subalgebra.center R D` coincides with division in `D`. -/
@[scoped simp, scoped norm_cast]
theorem coe_div_center (z w : Subalgebra.center R D) :
    ((z / w : Subalgebra.center R D) : D) = (z : D) / (w : D) :=
  rfl

end Subalgebra

end CenterField

section MatrixAlgebraic

/-- An associative unital `R`-algebra `A` over a commutative ring `R` is *matrix-algebraic* over
`R` if every `n × n` matrix algebra `Matrix (Fin n) (Fin n) A` is an algebraic `R`-algebra. -/
class Algebra.IsMatrixAlgebraic (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : Prop where
  /-- Every square matrix algebra `Matrix (Fin n) (Fin n) A` is algebraic over `R`. -/
  isAlgebraic_matrix (n : ℕ) : Algebra.IsAlgebraic R (Matrix (Fin n) (Fin n) A)

/-- An `R`-algebra `A` is matrix-algebraic over `R` if and only if `Matrix (Fin n) (Fin n) A` is
algebraic over `R` for every `n : ℕ`. -/
@[grind =]
theorem Algebra.isMatrixAlgebraic_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    Algebra.IsMatrixAlgebraic R A ↔
      ∀ n : ℕ, Algebra.IsAlgebraic R (Matrix (Fin n) (Fin n) A) :=
  ⟨fun h ↦ h.isAlgebraic_matrix, fun h ↦ ⟨h⟩⟩

namespace Algebra.IsMatrixAlgebraic

/-- Every square matrix algebra `Matrix (Fin n) (Fin n) A` over a matrix-algebraic `R`-algebra `A`
is algebraic over `R`. -/
scoped instance instMatrix {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsMatrixAlgebraic R A] (n : ℕ) :
    Algebra.IsAlgebraic R (Matrix (Fin n) (Fin n) A) :=
  Algebra.IsMatrixAlgebraic.isAlgebraic_matrix n

/-- Every matrix-algebraic `R`-algebra `A` is itself algebraic over `R`, via the canonical
`R`-algebra embedding `A →ₐ[R] Matrix (Fin 1) (Fin 1) A`. -/
scoped instance instSelf {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsMatrixAlgebraic R A] :
    Algebra.IsAlgebraic R A := by
  let ι : A →ₐ[R] Matrix (Fin 1) (Fin 1) A :=
    { toFun := fun a ↦ Matrix.of fun _ _ ↦ a
      map_one' := by
        ext i j
        rw [Subsingleton.elim i j]
        simp
      map_mul' := fun a b ↦ by
        ext i j
        simp [Matrix.mul_apply]
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by
        ext i j
        rw [Subsingleton.elim i j]
        simp [Matrix.algebraMap_eq_diagonal] }
  have hι : Function.Injective ι := fun a b hab ↦ by
    change ι a 0 0 = ι b 0 0
    rw [hab]
  exact Algebra.IsAlgebraic.of_injective ι hι

/-- Over a field `K`, every module-finite `K`-algebra `A` is matrix-algebraic over `K`. -/
instance of_finite (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] : Algebra.IsMatrixAlgebraic K A :=
  ⟨fun _ ↦ inferInstance⟩

end Algebra.IsMatrixAlgebraic

/-- Matrix-algebraicity over `R` is invariant under `R`-algebra equivalences. -/
theorem AlgEquiv.isMatrixAlgebraic_iff {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Algebra.IsMatrixAlgebraic R A ↔ Algebra.IsMatrixAlgebraic R B := by
  simp_rw [Algebra.isMatrixAlgebraic_iff]
  exact forall_congr' fun n ↦ (e.mapMatrix (m := Fin n)).isAlgebraic_iff

/-- Positive nontrivial witness: `ℚ` is matrix-algebraic over `ℚ`. -/
theorem Algebra.isMatrixAlgebraic_rat : Algebra.IsMatrixAlgebraic ℚ ℚ :=
  inferInstance

/-- Negative nontrivial witness: the univariate polynomial algebra `ℚ[X]` is not matrix-algebraic
over `ℚ`, because the indeterminate `X : ℚ[X]` is transcendental over `ℚ`. -/
theorem Polynomial.not_isMatrixAlgebraic_rat : ¬ Algebra.IsMatrixAlgebraic ℚ ℚ[X] := by
  intro h
  have := Algebra.IsMatrixAlgebraic.instSelf (R := ℚ) (A := ℚ[X])
  obtain ⟨p, hp_ne, hp_eval⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Polynomial.X : ℚ[X])
  exact hp_ne (by simpa using hp_eval)

end MatrixAlgebraic

section ColCompanion

variable {R : Type*} [Zero R] [One R]

/-- The `n × n` column companion matrix attached to a column vector `b : Fin n → R`, having `b i`
in the last column `(j : ℕ) + 1 = n`, `1` on the subdiagonal `(j : ℕ) + 1 = (i : ℕ)` for earlier
columns, and `0` elsewhere. -/
@[expose]
def Matrix.colCompanion (n : ℕ) (b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 = n then b i else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

/-- Explicit matrix-of-function formula for `Matrix.colCompanion`. -/
theorem Matrix.colCompanion_def (n : ℕ) (b : Fin n → R) :
    Matrix.colCompanion n b =
      Matrix.of fun (i j : Fin n) ↦
        if (j : ℕ) + 1 = n then b i else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 :=
  rfl

/-- Entry evaluation formula for `Matrix.colCompanion`. -/
@[grind =]
theorem Matrix.colCompanion_apply {n : ℕ} (b : Fin n → R) (i j : Fin n) :
    Matrix.colCompanion n b i j =
      if (j : ℕ) + 1 = n then b i else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 :=
  rfl

/-- In the final column `(j : ℕ) + 1 = n`, `Matrix.colCompanion n b i j` equals `b i`. -/
theorem Matrix.colCompanion_apply_of_add_one_eq {n : ℕ} (b : Fin n → R) (i : Fin n) {j : Fin n}
    (hj : (j : ℕ) + 1 = n) :
    Matrix.colCompanion n b i j = b i := by
  simp [Matrix.colCompanion_apply, hj]

/-- In any column with `(j : ℕ) + 1 ≠ n`, `Matrix.colCompanion n b i j` is `1` when
`(j : ℕ) + 1 = (i : ℕ)` and `0` otherwise. -/
theorem Matrix.colCompanion_apply_of_add_one_ne {n : ℕ} (b : Fin n → R) (i : Fin n) {j : Fin n}
    (hj : (j : ℕ) + 1 ≠ n) :
    Matrix.colCompanion n b i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  simp [Matrix.colCompanion_apply, hj]

end ColCompanion

/-! ### Finite-type invariance, Zariski's Lemma, and rational function fields -/

section FiniteTypeInvariance

/-- Finite algebra generation over a commutative semiring `k` is invariant under `k`-algebra
equivalences. -/
theorem AlgEquiv.finiteType_iff {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Algebra.FiniteType k A ↔ Algebra.FiniteType k B :=
  ⟨fun _ ↦ Algebra.FiniteType.of_surjective e.toAlgHom e.surjective,
    fun _ ↦ Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective⟩

/-- Separation and non-vacuity witness: there exists a nontrivial commutative `ℚ`-algebra (namely
`ℚ[X]`) that is finitely generated as a `ℚ`-algebra yet not finitely generated as a `ℚ`-module. -/
theorem Algebra.exists_nontrivial_finiteType_and_not_moduleFinite :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (_ : Nontrivial A),
      Algebra.FiniteType ℚ A ∧ ¬ Module.Finite ℚ A := by
  refine ⟨ℚ[X], inferInstance, inferInstance, inferInstance, inferInstance, fun hfin ↦ ?_⟩
  obtain ⟨p, hp_monic, hp_eval⟩ :=
    Algebra.IsIntegral.isIntegral (R := ℚ) (Polynomial.X : ℚ[X])
  exact hp_monic.ne_zero (by simpa using hp_eval)

end FiniteTypeInvariance

section ZariskiAndRatFunc

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- **Zariski's Lemma**: A commutative field extension `K` of a field `k` is finitely generated as
a `k`-algebra if and only if `K` is finite-dimensional as a `k`-vector space. -/
theorem Field.finiteType_iff_moduleFinite :
    Algebra.FiniteType k K ↔ Module.Finite k K :=
  ⟨fun _ ↦ finite_of_finite_type_of_isJacobsonRing k K, fun _ ↦ inferInstance⟩

/-- A commutative field extension `K` of a field `k` is finitely generated as a `k`-algebra if and
only if it is both finitely generated as a `k`-algebra and algebraic over `k`. -/
theorem Field.finiteType_iff_finiteType_and_isAlgebraic :
    Algebra.FiniteType k K ↔ Algebra.FiniteType k K ∧ Algebra.IsAlgebraic k K := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  have : Module.Finite k K := (Field.finiteType_iff_moduleFinite k K).mp h
  infer_instance

/-- **Zariski's Lemma (bundled `List.TFAE`)**: For a commutative field extension `K / k`, the
following are equivalent:
1. `K` is finitely generated as a `k`-algebra (`Algebra.FiniteType k K`);
2. `K` is finite-dimensional over `k` (`Module.Finite k K`);
3. `K` is finitely generated as a `k`-algebra and algebraic over `k`
   (`Algebra.FiniteType k K ∧ Algebra.IsAlgebraic k K`). -/
theorem Field.finiteType_tfae :
    List.TFAE [Algebra.FiniteType k K, Module.Finite k K,
      Algebra.FiniteType k K ∧ Algebra.IsAlgebraic k K] := by
  tfae_have 1 ↔ 2 := Field.finiteType_iff_moduleFinite k K
  tfae_have 1 ↔ 3 := Field.finiteType_iff_finiteType_and_isAlgebraic k K
  tfae_finish

/-- For every field `k`, the rational function field `RatFunc k` is not finite-dimensional over
`k`. -/
theorem RatFunc.not_moduleFinite : ¬ Module.Finite k (RatFunc k) := by
  intro h
  obtain ⟨p, hp_monic, hp_eval⟩ :=
    Algebra.IsIntegral.isIntegral (R := k) (RatFunc.X : RatFunc k)
  have hp_zero : p = 0 := by
    apply RatFunc.algebraMap_injective k
    rw [map_zero, ← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, hp_eval]
  exact hp_monic.ne_zero hp_zero

/-- For every field `k`, the rational function field `RatFunc k` is not finitely generated as a
`k`-algebra. -/
theorem RatFunc.not_finiteType : ¬ Algebra.FiniteType k (RatFunc k) := by
  rw [Field.finiteType_iff_moduleFinite]
  exact RatFunc.not_moduleFinite k

end ZariskiAndRatFunc

/-! ### Noncommutative Artin--Tate lemma and division-algebra center reductions -/

section ArtinTateNoncomm

open Submodule
open scoped PaperLib.Subalgebra

/-- **Noncommutative Artin--Tate Lemma**: In a scalar tower `A → B → C` where `A` and `B` are
commutative rings with `A` Noetherian, `C` is a (not necessarily commutative) associative unital
ring, and `algebraMap B C` is injective, if `C` is finitely generated as an `A`-algebra and
finitely generated as a `B`-module, then `B` is finitely generated as an `A`-algebra. -/
theorem Algebra.fg_of_fg_of_fg_noncomm (A B C : Type*) [CommRing A] [CommRing B] [Ring C]
    [IsNoetherianRing A] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hAC : (⊤ : Subalgebra A C).FG) (hBC : (⊤ : Submodule B C).FG)
    (hBCi : Function.Injective (algebraMap B C)) :
    (⊤ : Subalgebra A B).FG :=
  let ⟨B₀, hAB₀, hB₀C⟩ := exists_subalgebra_of_fg A B C hAC hBC
  Algebra.fg_trans' (B₀.fg_top.2 hAB₀) <|
    Subalgebra.fg_of_submodule_fg <|
      have : IsNoetherianRing B₀ := isNoetherianRing_of_fg hAB₀
      have : Module.Finite B₀ C := ⟨hB₀C⟩
      fg_of_injective (IsScalarTower.toAlgHom B₀ B C).toLinearMap hBCi

/-- **Artin--Tate Center Reduction**: If `R` is a Noetherian commutative ring and `A` is a (not
necessarily commutative) `R`-algebra that is finitely generated as an `R`-algebra and module-finite
over its center `Subalgebra.center R A`, then `Subalgebra.center R A` is finitely generated as an
`R`-algebra. -/
theorem Algebra.FiniteType.center_of_moduleFinite (R A : Type*) [CommRing R] [IsNoetherianRing R]
    [Ring A] [Algebra R A] [Algebra.FiniteType R A]
    [Module.Finite (Subalgebra.center R A) A] :
    Algebra.FiniteType R (Subalgebra.center R A) :=
  ⟨Algebra.fg_of_fg_of_fg_noncomm R (Subalgebra.center R A) A
    Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩

/-- If a division algebra `D` over a field `k` is finitely generated as a `k`-algebra and
finite-dimensional over its center `Subalgebra.center k D`, then `Subalgebra.center k D` is
finite-dimensional over `k`. -/
theorem DivisionRing.moduleFinite_center_of_finiteType (k D : Type*) [Field k] [DivisionRing D]
    [Algebra k D] [Algebra.FiniteType k D] [Module.Finite (Subalgebra.center k D) D] :
    Module.Finite k (Subalgebra.center k D) := by
  have : Algebra.FiniteType k (Subalgebra.center k D) :=
    Algebra.FiniteType.center_of_moduleFinite k D
  exact finite_of_finite_type_of_isJacobsonRing k (Subalgebra.center k D)

/-- **Base-vs-Center Finiteness for Division Algebras**: If a division algebra `D` over a field `k`
is finitely generated as a `k`-algebra and finite-dimensional over its center
`Subalgebra.center k D`, then `D` is finite-dimensional over `k`. -/
theorem DivisionRing.moduleFinite_of_finiteType_of_moduleFinite_center (k D : Type*) [Field k]
    [DivisionRing D] [Algebra k D] [Algebra.FiniteType k D]
    [Module.Finite (Subalgebra.center k D) D] :
    Module.Finite k D := by
  have : Module.Finite k (Subalgebra.center k D) :=
    DivisionRing.moduleFinite_center_of_finiteType k D
  exact Module.Finite.trans (Subalgebra.center k D) D

/-- **Base-vs-Center Finiteness Implication Reduction**: For a division algebra `D` over a field
`k`, if finite algebra generation of `D` over its center `Subalgebra.center k D` implies module
finiteness of `D` over its center, then finite algebra generation of `D` over `k` implies module
finiteness of `D` over `k`. -/
theorem DivisionRing.moduleFinite_of_finiteType_of_center_imp {k D : Type*} [Field k]
    [DivisionRing D] [Algebra k D] [Algebra.FiniteType k D]
    (h_center : Algebra.FiniteType (Subalgebra.center k D) D →
      Module.Finite (Subalgebra.center k D) D) :
    Module.Finite k D := by
  have hZ_aff : Algebra.FiniteType (Subalgebra.center k D) D :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Subalgebra.center k D) D
  have : Module.Finite (Subalgebra.center k D) D := h_center hZ_aff
  exact DivisionRing.moduleFinite_of_finiteType_of_moduleFinite_center k D

end ArtinTateNoncomm

/-! ### Companion matrix column power congruences and Goodearl--Warfield's theorem -/

section CompanionColumn

/-- Over any semiring `R`, if every column `j : Fin n` of a square matrix `M : Matrix (Fin n)
(Fin n) R` satisfies `∑ i, C (M i j) * X ^ (i : ℕ) = X ^ ((j : ℕ) + 1) + f * q_{1, j}` in `R[X]`,
then for every `k : ℕ` and `j : Fin n` there exists `q : R[X]` such that
`∑ i, C ((M ^ k) i j) * X ^ (i : ℕ) = X ^ ((j : ℕ) + k) + f * q`. -/
theorem Polynomial.exists_sum_C_pow_mul_X_pow_eq {R : Type*} [Semiring R] {n : ℕ} {f : R[X]}
    {M : Matrix (Fin n) (Fin n) R}
    (hstep : ∀ j : Fin n, ∃ q : R[X],
      ∑ i : Fin n, Polynomial.C (M i j) * (X : R[X]) ^ (i : ℕ) =
        (X : R[X]) ^ ((j : ℕ) + 1) + f * q)
    (k : ℕ) (j : Fin n) :
    ∃ q : R[X],
      ∑ i : Fin n, Polynomial.C ((M ^ k) i j) * (X : R[X]) ^ (i : ℕ) =
        (X : R[X]) ^ ((j : ℕ) + k) + f * q := by
  induction k generalizing j with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, mul_zero, add_zero, Nat.add_zero, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))
  | succ k ih =>
    choose q₁ hq₁ using hstep
    choose qk hqk using ih
    refine ⟨(∑ l : Fin n, q₁ l * Polynomial.C ((M ^ k) l j)) + qk j * X, ?_⟩
    have hsum : ∑ i : Fin n, Polynomial.C ((M ^ (k + 1)) i j) * (X : R[X]) ^ (i : ℕ) =
        ∑ l : Fin n, (∑ i : Fin n, Polynomial.C (M i l) * (X : R[X]) ^ (i : ℕ)) *
          Polynomial.C ((M ^ k) l j) := by
      rw [pow_succ' M k]
      simp_rw [Matrix.mul_apply, map_sum, Finset.sum_mul, Polynomial.C_mul, mul_assoc, X_pow_mul]
      exact Finset.sum_comm
    rw [hsum]
    simp_rw [hq₁, add_mul, Finset.sum_add_distrib]
    have hsum_X : ∑ l : Fin n, (X : R[X]) ^ ((l : ℕ) + 1) * Polynomial.C ((M ^ k) l j) =
        (∑ l : Fin n, Polynomial.C ((M ^ k) l j) * (X : R[X]) ^ (l : ℕ)) * X := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [X_pow_mul, pow_succ, mul_assoc]
    rw [hsum_X, hqk j, add_mul, ← pow_succ, ← Nat.add_assoc, mul_add, Finset.mul_sum]
    simp_rw [mul_assoc]
    ac_rfl

/-- For a nonzero polynomial `f : D[X]` over a division ring `D` of degree `n = f.natDegree` and
its column companion matrix `C = Matrix.colCompanion n (fun i ↦ -(f.coeff i * f.leadingCoeff⁻¹))`,
every column `j : Fin f.natDegree` satisfies
`∑ i, C (C i j) * X ^ (i : ℕ) = X ^ ((j : ℕ) + 1) + f * q` for some `q : D[X]`. -/
theorem Polynomial.exists_sum_C_colCompanion_mul_X_pow_eq {D : Type*} [DivisionRing D]
    {f : D[X]} (hf : f ≠ 0) (j : Fin f.natDegree) :
    ∃ q : D[X],
      ∑ i : Fin f.natDegree,
        Polynomial.C (Matrix.colCompanion f.natDegree
          (fun i ↦ -(f.coeff (i : ℕ) * f.leadingCoeff⁻¹)) i j) * (X : D[X]) ^ (i : ℕ) =
        (X : D[X]) ^ ((j : ℕ) + 1) + f * q := by
  revert j
  set n := f.natDegree with hn_def
  intro j
  let a_inv : D := f.leadingCoeff⁻¹
  let b : Fin n → D := fun i ↦ -(f.coeff (i : ℕ) * a_inv)
  let M := Matrix.colCompanion n b
  by_cases hj : (j : ℕ) + 1 = n
  · refine ⟨-Polynomial.C a_inv, ?_⟩
    have hsum : ∑ i : Fin n, Polynomial.C (M i j) * (X : D[X]) ^ (i : ℕ) =
        ∑ i : Fin n, Polynomial.C (b i) * (X : D[X]) ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [M, Matrix.colCompanion_apply_of_add_one_eq _ _ hj]
    rw [hsum, hj]
    have hf_sum : f = (∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * X ^ i) +
        Polynomial.C (f.coeff n) * X ^ n := by
      conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (n := n + 1) (by omega), Finset.sum_range_succ]
    have hlead : f.coeff n * a_inv = 1 := by
      have hlc : f.coeff n = f.leadingCoeff := by rw [leadingCoeff, hn_def]
      rw [hlc]
      exact mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf)
    have hf_mul : f * Polynomial.C a_inv =
        (∑ i : Fin n, Polynomial.C (f.coeff (i : ℕ) * a_inv) * (X : D[X]) ^ (i : ℕ)) +
          (X : D[X]) ^ n := by
      conv_lhs => rw [hf_sum, add_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, X_pow_mul, ← mul_assoc, ← C_mul]
      · rw [mul_assoc, X_pow_mul, ← mul_assoc, ← C_mul, hlead, C_1, one_mul]
    have hb_sum : (∑ i : Fin n, Polynomial.C (b i) * (X : D[X]) ^ (i : ℕ)) =
        -(∑ i : Fin n, Polynomial.C (f.coeff (i : ℕ) * a_inv) * (X : D[X]) ^ (i : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [b, neg_mul]
    rw [hb_sum, mul_neg, ← sub_eq_add_neg, hf_mul]
    abel
  · refine ⟨0, ?_⟩
    rw [mul_zero, add_zero]
    let j' : Fin n := ⟨(j : ℕ) + 1, by omega⟩
    rw [Finset.sum_eq_single j']
    · simp [Matrix.colCompanion_apply_of_add_one_ne _ _ hj, j']
    · intro i _ hi
      have hne_val : (j : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [Matrix.colCompanion_apply_of_add_one_ne _ _ hj, hne_val]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j'))

/-- For a nonzero polynomial `f : D[X]` over a division ring `D` of degree `n = f.natDegree` and
its column companion matrix `C = Matrix.colCompanion n (fun i ↦ -(f.coeff i * f.leadingCoeff⁻¹))`,
every power `C ^ k` (`k : ℕ`) and column `j : Fin f.natDegree` satisfies
`∑ i, C ((C ^ k) i j) * X ^ (i : ℕ) = X ^ ((j : ℕ) + k) + f * q` for some `q : D[X]`. -/
theorem Polynomial.exists_sum_C_colCompanion_pow_mul_X_pow_eq {D : Type*} [DivisionRing D]
    {f : D[X]} (hf : f ≠ 0) (k : ℕ) (j : Fin f.natDegree) :
    ∃ q : D[X],
      ∑ i : Fin f.natDegree,
        Polynomial.C ((Matrix.colCompanion f.natDegree
          (fun i ↦ -(f.coeff (i : ℕ) * f.leadingCoeff⁻¹)) ^ k) i j) * (X : D[X]) ^ (i : ℕ) =
        (X : D[X]) ^ ((j : ℕ) + k) + f * q :=
  Polynomial.exists_sum_C_pow_mul_X_pow_eq
    (Polynomial.exists_sum_C_colCompanion_mul_X_pow_eq hf) k j

end CompanionColumn

section CentralMultiple

open scoped Algebra.IsMatrixAlgebraic

/-- In any (not necessarily commutative) domain `E` that is algebraic over a field `K`, every
nonzero element is a two-sided unit (`IsUnit`). -/
theorem Algebra.IsAlgebraic.isUnit_of_ne_zero (K : Type*) {E : Type*} [Field K] [Ring E]
    [IsDomain E] [Algebra K E] [Algebra.IsAlgebraic K E] {x : E} (hx : x ≠ 0) :
    IsUnit x :=
  (Algebra.IsIntegral.isIntegral (R := K) x).isUnit hx

/-- For any algebra `D` over a commutative semiring `K`, constant polynomials coming from `K` via
`algebraMap K D` commute with every polynomial in `D[X]`. -/
theorem Polynomial.C_algebraMap_comm {K D : Type*} [CommSemiring K] [Semiring D] [Algebra K D]
    (c : K) (q : D[X]) :
    Polynomial.C (algebraMap K D c) * q = q * Polynomial.C (algebraMap K D c) := by
  ext m
  rw [coeff_C_mul, coeff_mul_C, Algebra.commutes]

/-- For any algebra `D` over a commutative semiring `K`, every polynomial mapped from `K[X]` along
`algebraMap K D` commutes with every polynomial in `D[X]`. -/
theorem Polynomial.map_algebraMap_comm {K D : Type*} [CommSemiring K] [Semiring D] [Algebra K D]
    (p : K[X]) (q : D[X]) :
    p.map (algebraMap K D) * q = q * p.map (algebraMap K D) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, add_mul, mul_add, ih₁, ih₂]
  | monomial m c =>
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul,
      ← mul_assoc, C_algebraMap_comm, mul_assoc, ← X_pow_mul, ← mul_assoc]

/-- **Goodearl--Warfield Central Multiple Theorem**: Over a field `K` and a division `K`-algebra
`D` that is matrix-algebraic over `K`, every nonzero polynomial `f : D[X]` admits a nonzero base
polynomial `p : K[X]` and a multiplier `g : D[X]` such that
`f * g = p.map (algebraMap K D)` and `g * f = p.map (algebraMap K D)`. -/
theorem Polynomial.exists_central_mul_eq_of_isMatrixAlgebraic {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsMatrixAlgebraic K D] {f : D[X]} (hf : f ≠ 0) :
    ∃ (p : K[X]) (g : D[X]), p ≠ 0 ∧
      f * g = p.map (algebraMap K D) ∧ g * f = p.map (algebraMap K D) := by
  have hright : ∃ (p : K[X]) (g : D[X]), p ≠ 0 ∧ f * g = p.map (algebraMap K D) := by
    by_cases hdeg : f.natDegree = 0
    · refine ⟨1, Polynomial.C (f.coeff 0)⁻¹, one_ne_zero, ?_⟩
      have hf_eq : f = Polynomial.C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
      have hc_ne : f.coeff 0 ≠ 0 := fun hc0 ↦ hf (hf_eq.trans (by simp [hc0]))
      nth_rw 1 [hf_eq]
      rw [← C_mul, mul_inv_cancel₀ hc_ne, C_1, Polynomial.map_one]
    · set M := Matrix.colCompanion f.natDegree
        (fun i ↦ -(f.coeff (i : ℕ) * f.leadingCoeff⁻¹)) with hM_def
      obtain ⟨p, hp_ne, hp_eval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) M
      let j0 : Fin f.natDegree := ⟨0, Nat.pos_of_ne_zero hdeg⟩
      choose q hq using fun k ↦
        Polynomial.exists_sum_C_colCompanion_pow_mul_X_pow_eq hf k j0
      simp_rw [← hM_def] at hq
      refine ⟨p, - ∑ k ∈ Finset.range (p.natDegree + 1),
        q k * Polynomial.C (algebraMap K D (p.coeff k)), hp_ne, ?_⟩
      have haeval : ∀ i : Fin f.natDegree,
          ∑ k ∈ Finset.range (p.natDegree + 1),
            algebraMap K D (p.coeff k) * (M ^ k) i j0 = 0 := fun i ↦ by
        have h0 : (aeval M p) i j0 = 0 := by rw [hp_eval, Matrix.zero_apply]
        rw [aeval_eq_sum_range, Matrix.sum_apply] at h0
        simpa [Algebra.smul_def] using h0
      have hsum0 : ∑ k ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (algebraMap K D (p.coeff k)) *
            (∑ i : Fin f.natDegree, Polynomial.C ((M ^ k) i j0) * (X : D[X]) ^ (i : ℕ)) = 0 := by
        trans ∑ i : Fin f.natDegree,
          Polynomial.C (∑ k ∈ Finset.range (p.natDegree + 1),
            algebraMap K D (p.coeff k) * (M ^ k) i j0) * (X : D[X]) ^ (i : ℕ)
        · simp_rw [map_sum, Finset.sum_mul, Polynomial.C_mul, mul_assoc, Finset.mul_sum]
          exact Finset.sum_comm
        · simp [haeval]
      simp_rw [hq, j0, Nat.zero_add, mul_add, Finset.sum_add_distrib,
        Polynomial.C_algebraMap_comm _ (f * _), mul_assoc] at hsum0
      have hmap : ∑ k ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (algebraMap K D (p.coeff k)) * (X : D[X]) ^ k =
          p.map (algebraMap K D) := by
        conv_rhs => rw [(p.map (algebraMap K D)).as_sum_range_C_mul_X_pow'
          (n := p.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_map]
      rw [hmap, ← Finset.mul_sum] at hsum0
      rw [mul_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact hsum0
  rcases hright with ⟨p, g, hp_ne, hfg⟩
  exact ⟨p, g, hp_ne, hfg, mul_left_cancel₀ hf <| by
    rw [← mul_assoc, hfg, Polynomial.map_algebraMap_comm]⟩

/-- Over a field `K` and a finite-dimensional division `K`-algebra `D`, every nonzero polynomial
`f : D[X]` admits a nonzero base polynomial `p : K[X]` and a multiplier `g : D[X]` such that
`f * g = p.map (algebraMap K D)` and `g * f = p.map (algebraMap K D)`. -/
theorem Polynomial.exists_central_mul_eq_of_finite {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Module.Finite K D] {f : D[X]} (hf : f ≠ 0) :
    ∃ (p : K[X]) (g : D[X]), p ≠ 0 ∧
      f * g = p.map (algebraMap K D) ∧ g * f = p.map (algebraMap K D) :=
  Polynomial.exists_central_mul_eq_of_isMatrixAlgebraic hf

end CentralMultiple

end PaperLib
