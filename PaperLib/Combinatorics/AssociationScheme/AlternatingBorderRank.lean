module

public import PaperLib.Combinatorics.AssociationScheme.TranslationFourier
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Congruence Classification, Trace Pairings, and Border Rank of Alternating Matrices

This module develops characteristic-free linear-algebraic and Fourier foundations on the submodule
`Matrix.altMatrixSubmodule (Fin m) F` of $m \times m$ alternating (zero-diagonal skew-symmetric)
matrices over commutative rings and arbitrary fields (including characteristic $2$), under standard
Lean axioms:

1. **Strict-upper coordinates, canonical forms, and congruence classification**:
   `Matrix.altStrictUpperLinearEquiv`, `Matrix.natCard_altMatrixSubmodule`,
   `Matrix.unitCongrAltEquiv`, `Matrix.det_fin_four_of_mem_altMatrixSubmodule`,
   `Matrix.altCanonicalMatrix`, `Matrix.even_rank_of_mem_altMatrixSubmodule`, and
   `Matrix.exists_isUnit_transpose_mul_mul_eq_altCanonicalMatrix` via descent to the quotient
   `(Fin m → F) ⧸ LinearMap.ker (Matrix.toBilin' A)` and symplectic basis existence.
2. **Characteristic-free upper trace pairing and rank character sums**:
   `Matrix.altUpperPairing`, `Matrix.altUpperPairing_mul_mul_transpose`,
   `AssociationScheme.altRankClass`, `AssociationScheme.altTraceBichar`,
   `AssociationScheme.altRankCharSum`, and `AssociationScheme.altRankCharSum_eq_of_rank_eq`.
3. **One-step and two-step alternating border matrices and border rank dichotomy**:
   `Matrix.altBorder1`, `Matrix.altBorder1Equiv`, `Matrix.altBorder1_rank`,
   `Matrix.altBorder2`, `Matrix.altBorder2Equiv`, `Matrix.altBorder2_altCanonicalMatrix`,
   `Matrix.altUpperPairing_altBorder1`, and `Matrix.altBorder1_zmod2_witness`.

## Main declarations

* `Matrix.altStrictUpperLinearEquiv`, `Matrix.instFintypeAltMatrixSubmodule`,
  `Matrix.natCard_altMatrixSubmodule`, `Matrix.fintypeCard_altMatrixSubmodule`,
  `Matrix.unitCongrAltEquiv`, `Matrix.rank_transpose_mul_mul_of_isUnit`,
  `Matrix.det_fin_four_of_mem_altMatrixSubmodule`.
* `Matrix.altCanonicalMatrix`, `Matrix.rank_altCanonicalMatrix_of_two_mul_le`,
  `Matrix.rank_altCanonicalMatrix`, `Matrix.even_rank_of_mem_altMatrixSubmodule`,
  `Matrix.exists_isUnit_transpose_mul_mul_eq_altCanonicalMatrix`.
* `Matrix.altUpperPairing`, `Matrix.eq_sum_strictUpper_smul_altBasisMatrix`,
  `Matrix.altUpperPairing_mul_mul_transpose`.
* `AssociationScheme.altRankClass`, `AssociationScheme.altTraceBichar`,
  `AssociationScheme.altTraceBichar_nondeg`, `AssociationScheme.altRankCharSum`,
  `AssociationScheme.altRankCharSum_transpose_mul_mul`,
  `AssociationScheme.altRankCharSum_eq_of_rank_eq`.
* `Matrix.altBorder1`, `Matrix.altBorder1Equiv`, `Matrix.altBorder1_rank`,
  `Matrix.altBorder2`, `Matrix.altBorder2Equiv`, `Matrix.altBorder2_altCanonicalMatrix`,
  `Matrix.altUpperPairing_altBorder1`, `Matrix.altBorder1_zmod2_witness`.

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix BigOperators

/-! ### 1. Strict-Upper Coordinates, Canonical Forms, and Congruence Classification -/

namespace Matrix

section CoordinatesAndCongruence

/-- Characteristic-free `R`-linear isomorphism identifying `altMatrixSubmodule n R` with its
strict-upper entries `{p : n × n // p.1 < p.2} → R`. -/
def altStrictUpperLinearEquiv (n R : Type*) [LinearOrder n] [CommRing R] :
    altMatrixSubmodule n R ≃ₗ[R] ({p : n × n // p.1 < p.2} → R) where
  toFun A p := A.val p.val.1 p.val.2
  invFun b := ⟨ofStrictUpper b, ⟨transpose_ofStrictUpper b, ofStrictUpper_apply_diag b⟩⟩
  left_inv A := Subtype.ext <| ext_of_lt_of_transpose_eq_neg
      (transpose_ofStrictUpper _) A.property.1
    (ofStrictUpper_apply_diag _) A.property.2 fun i j hij ↦ ofStrictUpper_apply_of_lt _ ⟨(i, j),
        hij⟩
  right_inv b := funext (ofStrictUpper_apply_of_lt b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem altStrictUpperLinearEquiv_def (n R : Type*) [LinearOrder n] [CommRing R]
    (A : altMatrixSubmodule n R) (p : {p : n × n // p.1 < p.2}) :
    altStrictUpperLinearEquiv n R A p = A.val p.val.1 p.val.2 := rfl

@[simp, grind =]
theorem altStrictUpperLinearEquiv_apply (n R : Type*) [LinearOrder n] [CommRing R]
    (A : altMatrixSubmodule n R) (p : {p : n × n // p.1 < p.2}) :
    altStrictUpperLinearEquiv n R A p = A.val p.val.1 p.val.2 := rfl

@[simp, grind =]
theorem coe_altStrictUpperLinearEquiv_symm (n R : Type*) [LinearOrder n] [CommRing R]
    (b : {p : n × n // p.1 < p.2} → R) :
    ((altStrictUpperLinearEquiv n R).symm b : Matrix n n R) = ofStrictUpper b := rfl

/-- Finite-type instance on `Matrix.altMatrixSubmodule n R` induced by
`Matrix.altStrictUpperLinearEquiv`. -/
instance instFintypeAltMatrixSubmodule (n R : Type*) [Fintype n] [LinearOrder n]
    [CommRing R] [Fintype R] : Fintype (altMatrixSubmodule n R) :=
  Fintype.ofEquiv ({p : n × n // p.1 < p.2} → R) (altStrictUpperLinearEquiv n R).symm.toEquiv

/-- Cardinality of `altMatrixSubmodule (Fin m) R` over any commutative ring `R`:
`|Alt_m(R)| = |R| ^ (m.choose 2)`. -/
theorem natCard_altMatrixSubmodule (m : ℕ) (R : Type*) [CommRing R] :
    Nat.card (altMatrixSubmodule (Fin m) R) = Nat.card R ^ (m.choose 2) := by
  have hpairs : Nat.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt,
      Fintype.card_fin]
  rw [← hpairs, ← Nat.card_fun]
  exact Nat.card_congr (altStrictUpperLinearEquiv (Fin m) R).toEquiv

/-- `Fintype.card` version of `Matrix.natCard_altMatrixSubmodule`. -/
theorem fintypeCard_altMatrixSubmodule (m : ℕ) (R : Type*) [CommRing R] [Fintype R] :
    Fintype.card (altMatrixSubmodule (Fin m) R) = Fintype.card R ^ (m.choose 2) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_altMatrixSubmodule]

/-- Additive automorphism of `altMatrixSubmodule ι R` induced by congruence `A ↦ Pᵀ * A * P`. -/
noncomputable def unitCongrAltEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : Matrix ι ι R} (hP : IsUnit P) :
    altMatrixSubmodule ι R ≃+ altMatrixSubmodule ι R where
  toFun A := ⟨Pᵀ * A.val * P, transpose_mul_mul_mem_altMatrixSubmodule A.property P⟩
  invFun A :=
    ⟨(↑hP.unit⁻¹ : Matrix ι ι R)ᵀ * A.val * (↑hP.unit⁻¹ : Matrix ι ι R),
      transpose_mul_mul_mem_altMatrixSubmodule A.property (↑hP.unit⁻¹ : Matrix ι ι R)⟩
  left_inv A := Subtype.ext <| by
    have hmul : P * (↑hP.unit⁻¹ : Matrix ι ι R) = 1 := by simpa using Units.mul_inv hP.unit
    calc (↑hP.unit⁻¹ : Matrix ι ι R)ᵀ * (Pᵀ * A.val * P) * (↑hP.unit⁻¹ : Matrix ι ι R)
        = (P * (↑hP.unit⁻¹ : Matrix ι ι R))ᵀ * A.val * (P * (↑hP.unit⁻¹ : Matrix ι ι R)) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = A.val := by rw [hmul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  right_inv A := Subtype.ext <| by
    have hmul : (↑hP.unit⁻¹ : Matrix ι ι R) * P = 1 := by simpa using Units.inv_mul hP.unit
    calc Pᵀ * ((↑hP.unit⁻¹ : Matrix ι ι R)ᵀ * A.val * (↑hP.unit⁻¹ : Matrix ι ι R)) * P
        = ((↑hP.unit⁻¹ : Matrix ι ι R) * P)ᵀ * A.val * ((↑hP.unit⁻¹ : Matrix ι ι R) * P) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = A.val := by rw [hmul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  map_add' _ _ := Subtype.ext <| by simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]

theorem unitCongrAltEquiv_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : Matrix ι ι R} (hP : IsUnit P) (A : altMatrixSubmodule ι R) :
    (unitCongrAltEquiv hP A).val = Pᵀ * A.val * P := rfl

@[simp, grind =]
theorem coe_unitCongrAltEquiv_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {P : Matrix ι ι R} (hP : IsUnit P) (A : altMatrixSubmodule ι R) :
    (unitCongrAltEquiv hP A : Matrix ι ι R) = Pᵀ * A.val * P := rfl

/-- Invertible congruence `A ↦ Pᵀ * A * P` preserves matrix rank over any field. -/
theorem rank_transpose_mul_mul_of_isUnit {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {P : Matrix ι ι F} (hP : IsUnit P) (A : Matrix ι ι F) : (Pᵀ * A * P).rank = A.rank := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hdetT : IsUnit Pᵀ.det := by simpa only [det_transpose] using hdet
  rw [rank_mul_eq_left_of_isUnit_det P _ hdet, rank_mul_eq_right_of_isUnit_det Pᵀ A hdetT]

/-- Determinant Pfaffian formula for `4 × 4` alternating matrices over any commutative ring `R`. -/
theorem det_fin_four_of_mem_altMatrixSubmodule {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} (hM : M ∈ altMatrixSubmodule (Fin 4) R) :
    M.det = (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) ^ 2 := by
  have hs := apply_symm_of_mem_altMatrixSubmodule hM
  have hd := hM.2
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  simp [Fin.succAbove, hd 0, hd 1, hd 2, hd 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  ring

end CoordinatesAndCongruence

section CanonicalAlternatingMatrix

/-- Canonical rank-`2r` block-diagonal alternating matrix in `Matrix (Fin m) (Fin m) F`: for each
`k < r` with `2 * k + 1 < m`, places `1` at `(2*k, 2*k+1)` and `-1` at `(2*k+1, 2*k)`, and `0`
elsewhere. -/
def altCanonicalMatrix (F : Type*) [Zero F] [One F] [Neg F] (m r : ℕ) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j ↦
    if (i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < r) then 1
    else if (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ j.val / 2 < r) then -1
    else 0

theorem altCanonicalMatrix_def (F : Type*) [Zero F] [One F] [Neg F] (m r : ℕ) :
    altCanonicalMatrix F m r = Matrix.of fun i j ↦
      if (i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < r) then 1
      else if (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ j.val / 2 < r) then -1
      else 0 := rfl

@[simp, grind =]
theorem altCanonicalMatrix_apply (F : Type*) [Zero F] [One F] [Neg F] (m r : ℕ) (i j : Fin m) :
    altCanonicalMatrix F m r i j =
      if (i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < r) then 1
      else if (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ j.val / 2 < r) then -1
      else 0 := rfl

@[simp]
theorem altCanonicalMatrix_zero (F : Type*) [Zero F] [One F] [Neg F] (m : ℕ) :
    altCanonicalMatrix F m 0 = 0 := by ext i j; simp

/-- Every canonical block-diagonal matrix `altCanonicalMatrix F m r` belongs to
`altMatrixSubmodule (Fin m) F`. -/
theorem altCanonicalMatrix_mem_altMatrixSubmodule (F : Type*) [CommRing F] (m r : ℕ) :
    altCanonicalMatrix F m r ∈ altMatrixSubmodule (Fin m) F := by
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [transpose_apply, Matrix.neg_apply, altCanonicalMatrix_apply, altCanonicalMatrix_apply]
    by_cases h1 : j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ j.val / 2 < r <;>
      by_cases h2 : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val / 2 < r
    · exfalso; omega
    · simp only [eq_true h1, eq_false h2, ↓reduceIte, neg_neg]
    · simp only [eq_false h1, eq_true h2, ↓reduceIte]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, neg_zero]
  · have h : ¬ (i.val % 2 = 0 ∧ i.val = i.val + 1 ∧ i.val / 2 < r) := by omega
    simp only [altCanonicalMatrix_apply, eq_false h, ↓reduceIte]

/-- When `2 * r ≤ m`, `(altCanonicalMatrix F m r).rank = 2 * r` over any field `F`. -/
theorem rank_altCanonicalMatrix_of_two_mul_le (F : Type*) [Field F] {m r : ℕ} (h2r : 2 * r ≤ m) :
    (altCanonicalMatrix F m r).rank = 2 * r := by
  let A := altCanonicalMatrix F m r
  let v : Fin (2 * r) → (Fin m → F) := fun k ↦ Pi.single ⟨k.val, k.isLt.trans_le h2r⟩ (1 : F)
  have hli : LinearIndependent F v := (Pi.linearIndependent_single_one (Fin m) F).comp _
    fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hrange : LinearMap.range A.mulVecLin = Submodule.span F (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨w, rfl⟩
      have hdecomp : A.mulVecLin w =
          ∑ k : Fin (2 * r), (A *ᵥ w) ⟨k.val, k.isLt.trans_le h2r⟩ • v k := by
        ext i; rw [mulVecLin_apply, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
        by_cases hi : i.val < 2 * r
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp
          · intro k _ hki
            have hne : i ≠ (⟨k.val, k.isLt.trans_le h2r⟩ : Fin m) := fun h ↦
              hki (Fin.ext (by simpa using congrArg Fin.val h.symm))
            simp [hne]
          · simp
        · have hsupp : (A *ᵥ w) i = 0 := by
            rw [mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h0 : A i j = 0 := by
              simp only [A, altCanonicalMatrix_apply]; split_ifs <;> [omega; omega; rfl]
            rw [h0, zero_mul]
          rw [hsupp]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
          have hne : i ≠ ⟨k.val, k.isLt.trans_le h2r⟩ := fun h ↦ hi (h ▸ k.isLt)
          simp [hne]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one k.val with hpar | hpar
      · refine ⟨Pi.single ⟨k.val + 1, by omega⟩ (1 : F), ?_⟩
        ext i; rw [mulVecLin_apply, mulVec_single_one, col_apply]
        by_cases hik : i = ⟨k.val, k.isLt.trans_le h2r⟩
        · subst hik; simp [v, A, altCanonicalMatrix_apply, hpar, show k.val / 2 < r by omega]
        · have hik_val : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          simp only [v, Pi.single_apply, hik, ↓reduceIte, A, altCanonicalMatrix_apply]
          split_ifs <;> [omega; omega; rfl]
      · refine ⟨-Pi.single ⟨k.val - 1, by omega⟩ (1 : F), ?_⟩
        ext i; rw [mulVecLin_apply, mulVec_neg, mulVec_single_one, Pi.neg_apply, col_apply]
        by_cases hik : i = ⟨k.val, k.isLt.trans_le h2r⟩
        · subst hik; simp only [v, Pi.single_eq_same, A, altCanonicalMatrix_apply]
          split_ifs <;> [omega; ring; omega]
        · have hik_val : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          simp only [v, Pi.single_apply, hik, ↓reduceIte, neg_eq_zero, A, altCanonicalMatrix_apply]
          split_ifs <;> [omega; omega; rfl]
  rw [← Matrix.finrank_range_mulVecLin A, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact rank of `altCanonicalMatrix F m r` for arbitrary `m, r : ℕ`. -/
theorem rank_altCanonicalMatrix (F : Type*) [Field F] (m r : ℕ) :
    (altCanonicalMatrix F m r).rank = 2 * min r (m / 2) := by
  have heq : altCanonicalMatrix F m r = altCanonicalMatrix F m (min r (m / 2)) := by
    ext i j; simp only [altCanonicalMatrix_apply]; split_ifs <;> try rfl
    all_goals omega
  rw [heq]
  exact rank_altCanonicalMatrix_of_two_mul_le F (by omega)

end CanonicalAlternatingMatrix

section QuotientClassification

private lemma ker_toBilin'_eq_ker_mulVecLin {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    LinearMap.ker (toBilin' A) = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    ext j
    have hxy : toBilin' A x (Pi.single j 1) = 0 := by rw [hx, LinearMap.zero_apply]
    rw [toBilin'_apply', ← dotProduct_transpose_mulVec, hA.1, neg_mulVec, dotProduct_neg,
      single_dotProduct, one_mul, neg_eq_zero] at hxy
    exact hxy
  · intro hx
    refine LinearMap.ext fun y ↦ ?_
    change toBilin' A x y = 0
    rw [toBilin'_apply', ← dotProduct_transpose_mulVec, hA.1, neg_mulVec, hx, neg_zero,
      dotProduct_zero]

private noncomputable def altQuotBilinForm {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    LinearMap.BilinForm F ((Fin m → F) ⧸ LinearMap.ker (toBilin' A)) :=
  let B := toBilin' A
  let K := LinearMap.ker B
  let L₂ : (Fin m → F) →ₗ[F] (((Fin m → F) ⧸ K) →ₗ[F] F) := (Submodule.liftQ K B le_rfl).flip
  have hK : K ≤ LinearMap.ker L₂ := fun y hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change B x y = 0
      exact (mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hA).isRefl y x
        (LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x)
  (Submodule.liftQ K L₂ hK).flip

private lemma altQuotBilinForm_apply_mk {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) (x y : Fin m → F) :
    altQuotBilinForm hA (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = toBilin' A x y := rfl

private lemma altQuotBilinForm_isAlt {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    (altQuotBilinForm hA).IsAlt := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [altQuotBilinForm_apply_mk]
    exact mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hA x

private lemma altQuotBilinForm_nondegenerate {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    (altQuotBilinForm hA).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine LinearMap.ext fun y ↦ ?_
    change toBilin' A x y = 0
    exact hq (Submodule.Quotient.mk y)

private lemma finrank_quot_ker_toBilin'_eq_rank {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    Module.finrank F ((Fin m → F) ⧸ LinearMap.ker (toBilin' A)) = A.rank := by
  rw [← Matrix.finrank_range_mulVecLin A, ← (A.mulVecLin.quotKerEquivRange).finrank_eq,
    ker_toBilin'_eq_ker_mulVecLin hA]

/-- Over any field `F` (including characteristic `2`), every alternating matrix
`A ∈ altMatrixSubmodule (Fin m) F` has even rank. -/
theorem even_rank_of_mem_altMatrixSubmodule {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) : Even A.rank := by
  rw [← finrank_quot_ker_toBilin'_eq_rank hA]
  exact (altQuotBilinForm_isAlt hA).even_finrank (altQuotBilinForm_nondegenerate hA)

/-- **Canonical congruence classification of alternating matrices over an arbitrary field**:
for every `A ∈ altMatrixSubmodule (Fin m) F`, there exists an invertible matrix
`P : Matrix (Fin m) (Fin m) F` such that `Pᵀ * A * P = altCanonicalMatrix F m (A.rank / 2)`. -/
theorem exists_isUnit_transpose_mul_mul_eq_altCanonicalMatrix {m : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin m) F} (hA : A ∈ altMatrixSubmodule (Fin m) F) :
    ∃ P : Matrix (Fin m) (Fin m) F,
      IsUnit P ∧ Pᵀ * A * P = altCanonicalMatrix F m (A.rank / 2) := by
  classical
  let K := LinearMap.ker (toBilin' A)
  let Q := (Fin m → F) ⧸ K
  let BQ := altQuotBilinForm hA
  obtain ⟨r, bQ, hbQ⟩ :=
    (altQuotBilinForm_isAlt hA).exists_basis_toMatrix_eq_J (altQuotBilinForm_nondegenerate hA)
  have hrQ : Module.finrank F Q = 2 * r := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hrank_eq : A.rank = 2 * r := (finrank_quot_ker_toBilin'_eq_rank hA).symm.trans hrQ
  have h2r_le : 2 * r ≤ m := hrank_eq ▸ (by simpa using A.rank_le_width)
  have hr_div : A.rank / 2 = r := by omega
  have hK_dim : Module.finrank F K = m - 2 * r := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    rw [Module.finrank_fin_fun] at h1
    change Module.finrank F Q + Module.finrank F K = m at h1
    omega
  let ePair : Fin (2 * r) ≃ Fin r ⊕ Fin r :=
    { toFun := fun i ↦ if i.val % 2 = 0 then Sum.inr ⟨i.val / 2, by omega⟩
        else Sum.inl ⟨i.val / 2, by omega⟩
      invFun := Sum.elim (fun k ↦ ⟨2 * k.val + 1, by omega⟩) (fun k ↦ ⟨2 * k.val, by omega⟩)
      left_inv := fun i ↦ by
        rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
          simp [hi, Fin.ext_iff] <;> omega
      right_inv := fun x ↦ by
        rcases x with k | k
        · simp [show (2 * k.val + 1) % 2 = 1 by omega, Fin.ext_iff]; omega
        · simp [show (2 * k.val) % 2 = 0 by omega] }
  let bQ' : Module.Basis (Fin (2 * r)) F Q := bQ.reindex ePair.symm
  let bK : Module.Basis (Fin (m - 2 * r)) F K := (Module.finBasis F K).reindex (finCongr hK_dim)
  let eSplit : Fin (2 * r) ⊕ Fin (m - 2 * r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega))
  let v : Fin m → (Fin m → F) := fun j ↦ match eSplit.symm j with
    | Sum.inl k => Quotient.out (bQ' k)
    | Sum.inr k => (bK k : Fin m → F)
  have hv_inr : ∀ k : Fin (m - 2 * r), v (eSplit (Sum.inr k)) = (bK k : Fin m → F) := fun k ↦ by
    simp [v, eSplit.symm_apply_apply]
  have hmk_v : ∀ j : Fin m, K.mkQ (v j) = match eSplit.symm j with
      | Sum.inl k => bQ' k
      | Sum.inr _ => 0 := fun j ↦ by
    dsimp only [v]
    cases eSplit.symm j with
    | inl k => exact Quotient.out_eq (bQ' k)
    | inr k => exact (Submodule.Quotient.mk_eq_zero K).mpr (bK k).property
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcQ := congrArg K.mkQ hc
    rw [map_sum, map_zero, ← eSplit.sum_comp, Fintype.sum_sum_type] at hcQ
    have hK0 : ∑ x : Fin (m - 2 * r), K.mkQ (c (eSplit (Sum.inr x)) • v (eSplit (Sum.inr x))) =
        0 := Finset.sum_eq_zero fun x _ ↦ by
      rw [map_smul, hmk_v, eSplit.symm_apply_apply, smul_zero]
    rw [hK0, add_zero] at hcQ
    have hQ0 : ∑ x : Fin (2 * r), c (eSplit (Sum.inl x)) • bQ' x = 0 := by
      simpa only [map_smul, hmk_v, eSplit.symm_apply_apply] using hcQ
    have hc_inl : ∀ k : Fin (2 * r), c (eSplit (Sum.inl k)) = 0 :=
      Fintype.linearIndependent_iff.mp bQ'.linearIndependent _ hQ0
    rw [← eSplit.sum_comp, Fintype.sum_sum_type] at hc
    have hL0 : ∑ x : Fin (2 * r), c (eSplit (Sum.inl x)) • v (eSplit (Sum.inl x)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hc_inl x, zero_smul]
    rw [hL0, zero_add] at hc
    have hcK : ∑ x : Fin (m - 2 * r), c (eSplit (Sum.inr x)) • bK x = 0 :=
      Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul, hv_inr,
        ZeroMemClass.coe_zero] using hc)
    have hc_inr : ∀ k : Fin (m - 2 * r), c (eSplit (Sum.inr k)) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent _ hcK
    intro j
    rw [← eSplit.apply_symm_apply j]
    cases eSplit.symm j with
    | inl k => exact hc_inl k
    | inr k => exact hc_inr k
  let P : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ v j i
  have hPcol : P.col = v := rfl
  have hP : IsUnit P := linearIndependent_col_iff_isUnit.mp (hPcol.symm ▸ hv_li)
  refine ⟨P, hP, ?_⟩
  rw [hr_div]
  ext i j
  have hentry : (Pᵀ * A * P) i j = BQ (K.mkQ (v i)) (K.mkQ (v j)) := by
    change _ = toBilin' A (v i) (v j)
    rw [toBilin'_apply', Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, P, of_apply, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hentry, hmk_v i, hmk_v j]
  have hi_eq : i = eSplit (eSplit.symm i) := (eSplit.apply_symm_apply i).symm
  have hj_eq : j = eSplit (eSplit.symm j) := (eSplit.apply_symm_apply j).symm
  cases hi' : eSplit.symm i with
  | inr ki =>
    have hge : 2 * r ≤ i.val := by
      have hval : i.val = 2 * r + ki.val := by
        simpa [eSplit] using congrArg Fin.val (hi_eq.trans (congrArg eSplit hi'))
      omega
    simp only [map_zero, LinearMap.zero_apply, altCanonicalMatrix_apply]
    split_ifs <;> [omega; omega; rfl]
  | inl ki =>
    cases hj' : eSplit.symm j with
    | inr kj =>
      have hge : 2 * r ≤ j.val := by
        have hval : j.val = 2 * r + kj.val := by
          simpa [eSplit] using congrArg Fin.val (hj_eq.trans (congrArg eSplit hj'))
        omega
      simp only [map_zero, altCanonicalMatrix_apply]
      split_ifs <;> [omega; omega; rfl]
    | inl kj =>
      have hki_lt : ki.val < 2 * r := ki.isLt
      have hkj_lt : kj.val < 2 * r := kj.isLt
      have hi_val : i.val = ki.val := by
        simpa [eSplit] using congrArg Fin.val (hi_eq.trans (congrArg eSplit hi'))
      have hj_val : j.val = kj.val := by
        simpa [eSplit] using congrArg Fin.val (hj_eq.trans (congrArg eSplit hj'))
      have hmat : BQ (bQ' ki) (bQ' kj) = Matrix.J (Fin r) F (ePair ki) (ePair kj) := by
        simpa only [bQ', Module.Basis.reindex_apply, Equiv.symm_symm,
          LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hbQ (ePair ki)) (ePair kj)
      rw [hmat, altCanonicalMatrix_apply, hi_val, hj_val]
      dsimp only [ePair, Equiv.coe_fn_mk]
      have hki_div : 2 * (ki.val / 2) + ki.val % 2 = ki.val := Nat.div_add_mod ki.val 2
      have hkj_div : 2 * (kj.val / 2) + kj.val % 2 = kj.val := Nat.div_add_mod kj.val 2
      rcases Nat.mod_two_eq_zero_or_one ki.val with hki2 | hki2 <;>
        rcases Nat.mod_two_eq_zero_or_one kj.val with hkj2 | hkj2
      · simp only [eq_true hki2, eq_true hkj2, true_and, ↓reduceIte, Matrix.J,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        split_ifs <;> [omega; omega; rfl]
      · have hkj2' : ¬ kj.val % 2 = 0 := by omega
        by_cases hdiv : ki.val / 2 = kj.val / 2
        · have hfeq : (⟨ki.val / 2, by omega⟩ : Fin r) = ⟨kj.val / 2, by omega⟩ := Fin.ext hdiv
          have hkj_eq : kj.val = ki.val + 1 := by omega
          have hlt : ki.val / 2 < r := by omega
          simp only [eq_true hki2, eq_false hkj2', eq_true hfeq, eq_true hkj_eq, eq_true hlt,
            and_self, ↓reduceIte, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
        · have hfne : ¬ ((⟨ki.val / 2, by omega⟩ : Fin r) = ⟨kj.val / 2, by omega⟩) :=
            fun h ↦ hdiv (congrArg Fin.val h)
          have hkj_ne : ¬ kj.val = ki.val + 1 := by omega
          simp only [eq_true hki2, eq_false hkj2', eq_false hfne, eq_false hkj_ne, true_and,
            false_and, ↓reduceIte, Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
      · have hki2' : ¬ ki.val % 2 = 0 := by omega
        by_cases hdiv : ki.val / 2 = kj.val / 2
        · have hfeq : (⟨ki.val / 2, by omega⟩ : Fin r) = ⟨kj.val / 2, by omega⟩ := Fin.ext hdiv
          have hki_eq : ki.val = kj.val + 1 := by omega
          have hlt : kj.val / 2 < r := by omega
          simp only [eq_false hki2', eq_true hkj2, eq_true hfeq, eq_true hki_eq, eq_true hlt,
            false_and, and_self, ↓reduceIte, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
            Matrix.one_apply]
        · have hfne : ¬ ((⟨ki.val / 2, by omega⟩ : Fin r) = ⟨kj.val / 2, by omega⟩) :=
            fun h ↦ hdiv (congrArg Fin.val h)
          have hki_ne : ¬ ki.val = kj.val + 1 := by omega
          simp only [eq_false hki2', eq_true hkj2, eq_false hfne, eq_false hki_ne, true_and,
            false_and, ↓reduceIte, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
            Matrix.one_apply, neg_zero]
      · have hki2' : ¬ ki.val % 2 = 0 := by omega
        have hkj2' : ¬ kj.val % 2 = 0 := by omega
        simp only [eq_false hki2', eq_false hkj2', false_and, ↓reduceIte, Matrix.J,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

end QuotientClassification

end Matrix

/-! ### 2. Characteristic-Free Upper Trace Pairing, Bicharacter, and Rank Character Sums -/

namespace Matrix

section UpperPairing

/-- Characteristic-free upper-triangular pairing on `m × m` matrices over a commutative semiring
`R`: $\langle A, B \rangle_+ = \sum_{i < j} A_{i, j} B_{i, j}$. -/
def altUpperPairing {m : ℕ} {R : Type*} [CommSemiring R] (A B : Matrix (Fin m) (Fin m) R) : R :=
  ∑ p : {p : Fin m × Fin m // p.1 < p.2}, A p.val.1 p.val.2 * B p.val.1 p.val.2

theorem altUpperPairing_def {m : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin m) (Fin m) R) :
    altUpperPairing A B =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, A p.val.1 p.val.2 * B p.val.1 p.val.2 := rfl

@[simp]
theorem altUpperPairing_zero_left {m : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin m) (Fin m) R) : altUpperPairing 0 B = 0 := by simp [altUpperPairing_def]

@[simp]
theorem altUpperPairing_zero_right {m : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin m) R) : altUpperPairing A 0 = 0 := by simp [altUpperPairing_def]

/-- Left additivity of `Matrix.altUpperPairing`. -/
theorem altUpperPairing_add_left {m : ℕ} {R : Type*} [CommSemiring R]
    (A₁ A₂ B : Matrix (Fin m) (Fin m) R) :
    altUpperPairing (A₁ + A₂) B = altUpperPairing A₁ B + altUpperPairing A₂ B := by
  simp only [altUpperPairing_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.altUpperPairing`. -/
theorem altUpperPairing_add_right {m : ℕ} {R : Type*} [CommSemiring R]
    (A B₁ B₂ : Matrix (Fin m) (Fin m) R) :
    altUpperPairing A (B₁ + B₂) = altUpperPairing A B₁ + altUpperPairing A B₂ := by
  simp only [altUpperPairing_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `Matrix.altUpperPairing`. -/
theorem altUpperPairing_smul_left {m : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A B : Matrix (Fin m) (Fin m) R) :
    altUpperPairing (c • A) B = c * altUpperPairing A B := by
  simp only [altUpperPairing_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `Matrix.altUpperPairing`. -/
theorem altUpperPairing_smul_right {m : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A B : Matrix (Fin m) (Fin m) R) :
    altUpperPairing A (c • B) = c * altUpperPairing A B := by
  simp only [altUpperPairing_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `Matrix.altUpperPairing`. -/
theorem altUpperPairing_comm {m : ℕ} {R : Type*} [CommSemiring R]
    (A B : Matrix (Fin m) (Fin m) R) : altUpperPairing A B = altUpperPairing B A :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Pairing `altBasisMatrix i j` (`i < j`) on the left extracts entry `(i, j)`. -/
theorem altUpperPairing_altBasisMatrix_left {m : ℕ} {R : Type*} [CommRing R]
    {i j : Fin m} (hij : i < j) (B : Matrix (Fin m) (Fin m) R) :
    altUpperPairing (altBasisMatrix i j) B = B i j := by
  rw [altUpperPairing_def, Finset.sum_eq_single ⟨(i, j), hij⟩]
  · have h := single_sub_single_apply_of_lt (S := R) ⟨(i, j), hij⟩ ⟨(i, j), hij⟩ 1
    simp only [↓reduceIte] at h
    rw [altBasisMatrix_def, h, one_mul]
  · intro p _ hp
    have h := single_sub_single_apply_of_lt (S := R) ⟨(i, j), hij⟩ p 1
    simp only [hp.symm, ↓reduceIte] at h
    rw [altBasisMatrix_def, h, zero_mul]
  · simp

/-- Pairing `altBasisMatrix i j` (`i < j`) on the right extracts entry `(i, j)`. -/
theorem altUpperPairing_altBasisMatrix_right {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) {i j : Fin m} (hij : i < j) :
    altUpperPairing A (altBasisMatrix i j) = A i j := by
  rw [altUpperPairing_comm, altUpperPairing_altBasisMatrix_left hij]

/-- Characteristic-free strict-upper basis expansion of every `A ∈ altMatrixSubmodule n R`. -/
theorem eq_sum_strictUpper_smul_altBasisMatrix {n R : Type*} [Fintype n] [LinearOrder n]
    [CommRing R] {A : Matrix n n R} (hA : A ∈ altMatrixSubmodule n R) :
    A = ∑ p : {p : n × n // p.1 < p.2}, A p.val.1 p.val.2 • altBasisMatrix p.val.1 p.val.2 := by
  have hS : (∑ p : {p : n × n // p.1 < p.2}, A p.val.1 p.val.2 • altBasisMatrix p.val.1 p.val.2) ∈
      altMatrixSubmodule n R :=
    Submodule.sum_mem _ fun p _ ↦
      (altMatrixSubmodule n R).smul_mem _ (altBasisMatrix_mem_altMatrixSubmodule p.val.1 p.val.2)
  refine ext_of_lt_of_transpose_eq_neg hA.1 hS.1 hA.2 hS.2 fun a b hab ↦ ?_
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(a, b), hab⟩]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    have h := single_sub_single_apply_of_lt (S := R) ⟨(a, b), hab⟩ ⟨(a, b), hab⟩ 1
    simp only [↓reduceIte] at h
    rw [altBasisMatrix_def, h, mul_one]
  · intro p _ hp
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h := single_sub_single_apply_of_lt (S := R) p ⟨(a, b), hab⟩ 1
    simp only [hp, ↓reduceIte] at h
    rw [altBasisMatrix_def, h, mul_zero]
  · simp

private lemma dotProduct_mulVec_eq_altUpperPairing_sub {m : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin m) (Fin m) R} (hB : B ∈ altMatrixSubmodule (Fin m) R) (u v : Fin m → R) :
    u ⬝ᵥ B *ᵥ v =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2},
        (u p.val.1 * v p.val.2 - v p.val.1 * u p.val.2) * B p.val.1 p.val.2 := by
  have hsplit : u ⬝ᵥ B *ᵥ v = ∑ p : Fin m × Fin m, u p.1 * v p.2 * B p.1 p.2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m ↦ p.1 < p.2)]
  have hdiag_gt :
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2), u p.1 * v p.2 * B p.1 p.2 =
      -∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        v p.1 * u p.2 * B p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2))
      (fun p : Fin m × Fin m ↦ p.2 < p.1)]
    have hdiag0 : ∑ p ∈ (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2)).filter
        (fun p : Fin m × Fin m ↦ ¬ p.2 < p.1), u p.1 * v p.2 * B p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp12 : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
      rw [hp12, hB.2, mul_zero]
    rw [hdiag0, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        at hp ⊢
      exact hp.2
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
      exact ⟨not_lt.mpr hp.le, hp⟩
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap, apply_symm_of_mem_altMatrixSubmodule hB p.2 p.1]
      ring
  rw [hdiag_gt, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    ← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2))]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun x ↦ ?_
  change u x.val.1 * v x.val.2 * B x.val.1 x.val.2 - v x.val.1 * u x.val.2 * B x.val.1 x.val.2 =
    (u x.val.1 * v x.val.2 - v x.val.1 * u x.val.2) * B x.val.1 x.val.2
  ring

/-- **Congruence adjointness of `altUpperPairing`** in arbitrary characteristic (including `2`):
`altUpperPairing (P * A * Pᵀ) B = altUpperPairing A (Pᵀ * B * P)`. -/
theorem altUpperPairing_mul_mul_transpose {m : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin m) (Fin m) R} (hA : A ∈ altMatrixSubmodule (Fin m) R)
    (hB : B ∈ altMatrixSubmodule (Fin m) R) (P : Matrix (Fin m) (Fin m) R) :
    altUpperPairing (P * A * Pᵀ) B = altUpperPairing A (Pᵀ * B * P) := by
  have hbasis : ∀ (i j : Fin m) (hij : i < j),
      altUpperPairing (P * (altBasisMatrix i j : Matrix (Fin m) (Fin m) R) * Pᵀ) B =
        altUpperPairing (altBasisMatrix i j) (Pᵀ * B * P) := fun i j hij ↦ by
    rw [altUpperPairing_altBasisMatrix_left hij]
    have hRHS : (Pᵀ * B * P) i j = P.col i ⬝ᵥ B *ᵥ P.col j := by
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, col_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hLHS_entry : ∀ a b : Fin m,
        (P * (altBasisMatrix i j : Matrix (Fin m) (Fin m) R) * Pᵀ) a b =
          P.col i a * P.col j b - P.col j a * P.col i b := fun a b ↦ by
      rw [altBasisMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      have hsingle : ∀ u v : Fin m,
          (P * (single u v (1 : R) : Matrix (Fin m) (Fin m) R) * Pᵀ) a b = P a u * P b v := by
        intro u v
        simp only [Matrix.mul_apply, transpose_apply, single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro y _ hy; simp [hy.symm]
          · simp
        · intro x _ hx; simp [hx.symm]
        · simp
      rw [hsingle i j, hsingle j i]; rfl
    rw [hRHS, dotProduct_mulVec_eq_altUpperPairing_sub hB, altUpperPairing_def]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [hLHS_entry p.val.1 p.val.2]
  conv_lhs => rw [eq_sum_strictUpper_smul_altBasisMatrix hA]
  conv_rhs => rw [eq_sum_strictUpper_smul_altBasisMatrix hA]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    altUpperPairing_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm := hbasis p.val.1 p.val.2 p.property
  simp only [altUpperPairing_def] at hterm
  calc ∑ q : {q : Fin m × Fin m // q.1 < q.2},
        A p.val.1 p.val.2 * (P * (altBasisMatrix p.val.1 p.val.2 : Matrix (Fin m) (Fin m) R) * Pᵀ)
          q.val.1 q.val.2 * B q.val.1 q.val.2
      = A p.val.1 p.val.2 * ∑ q : {q : Fin m × Fin m // q.1 < q.2},
          (P * (altBasisMatrix p.val.1 p.val.2 : Matrix (Fin m) (Fin m) R) * Pᵀ)
            q.val.1 q.val.2 * B q.val.1 q.val.2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = A p.val.1 p.val.2 * ∑ q : {q : Fin m × Fin m // q.1 < q.2},
          (altBasisMatrix p.val.1 p.val.2 : Matrix (Fin m) (Fin m) R) q.val.1 q.val.2 *
            (Pᵀ * B * P) q.val.1 q.val.2 := by rw [hterm]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end UpperPairing

end Matrix

namespace AssociationScheme

section RankClassAndBichar

/-- Half-rank class map on `Matrix.altMatrixSubmodule (Fin m) F` into `Fin (m / 2 + 1)`: sends
an alternating matrix $A$ of rank $2k$ to $k$. -/
noncomputable def altRankClass (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : Fin (m / 2 + 1) :=
  ⟨A.val.rank / 2,
    Nat.lt_succ_of_le (Nat.div_le_div_right (by simpa using Matrix.rank_le_width A.val))⟩

theorem altRankClass_def (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : (altRankClass F m A).val = A.val.rank / 2 := rfl

@[simp, grind =]
theorem altRankClass_val (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : (altRankClass F m A).val = A.val.rank / 2 := rfl

@[simp]
theorem altRankClass_zero (F : Type*) [Field F] (m : ℕ) : altRankClass F m 0 = 0 := by ext; simp

/-- Negation preserves the half-rank class `altRankClass`. -/
theorem altRankClass_neg (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : altRankClass F m (-A) = altRankClass F m A := by
  ext; simp

/-- `altRankClass F m A = 0` if and only if `A = 0`. -/
theorem altRankClass_eq_zero_iff (F : Type*) [Field F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : altRankClass F m A = 0 ↔ A = 0 := by
  obtain ⟨k, hk⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule A.property
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ altRankClass_zero F m⟩
  have hdiv : A.val.rank / 2 = 0 := congrArg Fin.val h
  have hr0 : A.val.rank = 0 := by omega
  rw [← Matrix.finrank_range_mulVecLin A.val, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at hr0
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using
    congrFun (LinearMap.congr_fun hr0 (Pi.single j 1)) i

/-- Every half-rank in `Fin (m / 2 + 1)` is realized by `altCanonicalMatrix`. -/
theorem altRankClass_surjective (F : Type*) [Field F] (m : ℕ) :
    Function.Surjective (altRankClass F m) := fun k ↦ by
  have h2k : 2 * k.val ≤ m := by have := k.isLt; omega
  refine ⟨⟨Matrix.altCanonicalMatrix F m k.val,
    Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m k.val⟩, ?_⟩
  ext; simp [Matrix.rank_altCanonicalMatrix_of_two_mul_le F h2k]

/-- Congruence automorphisms `unitCongrAltEquiv` preserve `altRankClass`. -/
theorem altRankClass_unitCongrAltEquiv {F : Type*} [Field F] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) (A : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankClass F m (Matrix.unitCongrAltEquiv hP A) = altRankClass F m A := by
  ext; simp [Matrix.rank_transpose_mul_mul_of_isUnit hP]

/-- Nondegenerate symmetric complex additive bicharacter on `Matrix.altMatrixSubmodule (Fin m) F`
defined via `AddChar.FiniteField.stdAddChar` and `Matrix.altUpperPairing`. -/
noncomputable def altTraceBichar {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.altMatrixSubmodule (Fin m) F) : ℂ :=
  AddChar.FiniteField.stdAddChar F (Matrix.altUpperPairing A.val B.val)

theorem altTraceBichar_def {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.altMatrixSubmodule (Fin m) F) :
    altTraceBichar A B =
        AddChar.FiniteField.stdAddChar F (Matrix.altUpperPairing A.val B.val) := rfl

@[simp]
theorem altTraceBichar_zero_left {F : Type*} [Field F] [Finite F] {m : ℕ}
    (B : Matrix.altMatrixSubmodule (Fin m) F) : altTraceBichar 0 B = 1 := by
  simp [altTraceBichar_def]

@[simp]
theorem altTraceBichar_zero_right {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A : Matrix.altMatrixSubmodule (Fin m) F) : altTraceBichar A 0 = 1 := by
  simp [altTraceBichar_def]

/-- Multiplicativity of `altTraceBichar` in the first argument. -/
theorem altTraceBichar_add_left {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A₁ A₂ B : Matrix.altMatrixSubmodule (Fin m) F) :
    altTraceBichar (A₁ + A₂) B = altTraceBichar A₁ B * altTraceBichar A₂ B := by
  simp only [altTraceBichar_def, Submodule.coe_add, Matrix.altUpperPairing_add_left,
    AddChar.map_add_eq_mul]

/-- Multiplicativity of `altTraceBichar` in the second argument. -/
theorem altTraceBichar_add_right {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B₁ B₂ : Matrix.altMatrixSubmodule (Fin m) F) :
    altTraceBichar A (B₁ + B₂) = altTraceBichar A B₁ * altTraceBichar A B₂ := by
  simp only [altTraceBichar_def, Submodule.coe_add, Matrix.altUpperPairing_add_right,
    AddChar.map_add_eq_mul]

/-- Symmetry of `altTraceBichar`. -/
theorem altTraceBichar_symm {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.altMatrixSubmodule (Fin m) F) : altTraceBichar A B = altTraceBichar B A := by
  simp only [altTraceBichar_def, Matrix.altUpperPairing_comm]

/-- Complex conjugation of `altTraceBichar` negates the first argument. -/
theorem altTraceBichar_conj {F : Type*} [Field F] [Finite F] {m : ℕ}
    (A B : Matrix.altMatrixSubmodule (Fin m) F) :
    star (altTraceBichar A B) = altTraceBichar (-A) B :=
  bichar_star_eq_neg altTraceBichar_zero_left altTraceBichar_add_left A B

/-- Nondegeneracy of `altTraceBichar` over any finite field (including characteristic `2`). -/
theorem altTraceBichar_nondeg {F : Type*} [Field F] [Finite F] {m : ℕ}
    {A : Matrix.altMatrixSubmodule (Fin m) F} (hA : ∀ B, altTraceBichar A B = 1) : A = 0 := by
  by_contra hAne
  have hne : Matrix.altStrictUpperLinearEquiv (Fin m) F A ≠ 0 := fun h0 ↦
    hAne ((Matrix.altStrictUpperLinearEquiv (Fin m) F).map_eq_zero_iff.mp h0)
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  let a : F := A.val p.val.1 p.val.2
  have ha : a ≠ 0 := hp
  obtain ⟨x, hx⟩ : ∃ x : F, AddChar.FiniteField.stdAddChar F x ≠ 1 := by
    by_contra! hall
    exact AddChar.FiniteField.stdAddChar_ne_one F (DFunLike.ext _ _ fun t ↦ hall t)
  let c : F := x * a⁻¹
  let B : Matrix.altMatrixSubmodule (Fin m) F := c • Matrix.altBasisMatrixSubmodule p.val.1 p.val.2
  have hB1 := hA B
  have hpair : Matrix.altUpperPairing A.val B.val = x := by
    change Matrix.altUpperPairing A.val (c • Matrix.altBasisMatrix p.val.1 p.val.2) = x
    rw [Matrix.altUpperPairing_smul_right, Matrix.altUpperPairing_altBasisMatrix_right A.val
        p.property]
    change (x * a⁻¹) * a = x
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [altTraceBichar_def, hpair] at hB1
  exact hx hB1

/-- Congruence adjointness of `altTraceBichar`. -/
theorem altTraceBichar_mul_mul_transpose {F : Type*} [Field F] [Finite F] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) F) (A B : Matrix.altMatrixSubmodule (Fin m) F) :
    altTraceBichar ⟨P * A.val * Pᵀ, Matrix.mul_mul_transpose_mem_altMatrixSubmodule A.property P⟩
        B =
      altTraceBichar A ⟨Pᵀ * B.val * P, Matrix.transpose_mul_mul_mem_altMatrixSubmodule B.property
          P⟩ := by
  simp only [altTraceBichar_def, Matrix.altUpperPairing_mul_mul_transpose A.property B.property P]

/-- Character sum over all alternating matrices of rank `2 * k` in
`Matrix.altMatrixSubmodule (Fin m) F`. -/
noncomputable def altRankCharSum (F : Type*) [Field F] [Finite F] (m k : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : ℂ :=
  let _ := Fintype.ofFinite (Matrix.altMatrixSubmodule (Fin m) F)
  let _ := Classical.decEq (Matrix.altMatrixSubmodule (Fin m) F)
  ∑ B ∈ Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * k),
    altTraceBichar A B

theorem altRankCharSum_def (F : Type*) [Field F] [Finite F] (m k : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankCharSum F m k A =
      let _ := Fintype.ofFinite (Matrix.altMatrixSubmodule (Fin m) F)
      let _ := Classical.decEq (Matrix.altMatrixSubmodule (Fin m) F)
      ∑ B ∈ Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * k),
        altTraceBichar A B := rfl

/-- Expression of `altRankCharSum` with caller-supplied `Fintype` and `DecidablePred` instances. -/
theorem altRankCharSum_eq_sum (F : Type*) [Field F] [Finite F] {m : ℕ}
    [Fintype (Matrix.altMatrixSubmodule (Fin m) F)] (k : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F)
    [DecidablePred fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * k] :
    altRankCharSum F m k A =
      ∑ B ∈ Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * k),
        altTraceBichar A B := by
  rw [altRankCharSum_def]
  convert rfl

/-- Expression of `altRankCharSum` as a sum over the fiber `altRankClass F m B = k`. -/
theorem altRankCharSum_eq_sum_altRankClass (F : Type*) [Field F] [Finite F] {m : ℕ}
    [Fintype (Matrix.altMatrixSubmodule (Fin m) F)] (k : Fin (m / 2 + 1))
    (A : Matrix.altMatrixSubmodule (Fin m) F)
    [DecidablePred fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ altRankClass F m B = k] :
    altRankCharSum F m k.val A =
      ∑ B ∈ Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
          altRankClass F m B = k),
        altTraceBichar A B := by
  classical
  rw [altRankCharSum_eq_sum]
  congr 1
  ext B
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, altRankClass_val]
  obtain ⟨r, hr⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule B.property
  omega

@[simp]
theorem altRankCharSum_zero_right (F : Type*) [Field F] [Finite F] (m : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) : altRankCharSum F m 0 A = 1 := by
  classical
  let _ := Fintype.ofFinite (Matrix.altMatrixSubmodule (Fin m) F)
  rw [altRankCharSum_eq_sum]
  have hfilt : Finset.univ.filter
      (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * 0) = {0} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mul_zero]
    have hiff : B.val.rank = 0 ↔ altRankClass F m B = 0 := by
      rw [Fin.ext_iff, altRankClass_val, Fin.val_zero]
      obtain ⟨r, hr⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule B.property
      omega
    exact hiff.trans (altRankClass_eq_zero_iff F m B)
  rw [hfilt, Finset.sum_singleton, altTraceBichar_zero_right]

/-- `altRankCharSum F m k A` vanishes whenever `k > m / 2`. -/
theorem altRankCharSum_eq_zero_of_lt (F : Type*) [Field F] [Finite F] {m k : ℕ}
    (hk : m / 2 < k) (A : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankCharSum F m k A = 0 := by
  classical
  let _ := Fintype.ofFinite (Matrix.altMatrixSubmodule (Fin m) F)
  rw [altRankCharSum_eq_sum]
  have hemp : Finset.univ.filter
      (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ B.val.rank = 2 * k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro B _ hB
    have hle : B.val.rank ≤ m := by simpa using Matrix.rank_le_width B.val
    omega
  rw [hemp, Finset.sum_empty]

/-- Invertible congruence invariance of `altRankCharSum`. -/
theorem altRankCharSum_transpose_mul_mul {F : Type*} [Field F] [Finite F] {m : ℕ}
    {P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) (k : ℕ)
    (A : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankCharSum F m k ⟨Pᵀ * A.val * P, Matrix.transpose_mul_mul_mem_altMatrixSubmodule
        A.property P⟩ =
      altRankCharSum F m k A := by
  classical
  let _ := Fintype.ofFinite (Matrix.altMatrixSubmodule (Fin m) F)
  rw [altRankCharSum_eq_sum, altRankCharSum_eq_sum]
  have hPT : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det Pᵀ).mpr
    (by simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det P).mp hP)
  let e := Matrix.unitCongrAltEquiv hPT
  refine Finset.sum_bij (fun B _ ↦ e B) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    change (Pᵀᵀ * B.val * Pᵀ).rank = 2 * k
    rwa [Matrix.rank_transpose_mul_mul_of_isUnit hPT B.val]
  · intro _ _ _ _ h; exact e.injective h
  · intro B hB
    refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    have h1 := Matrix.rank_transpose_mul_mul_of_isUnit hPT (e.symm B).val
    have h2 : Pᵀᵀ * (e.symm B).val * Pᵀ = B.val := congrArg Subtype.val (e.apply_symm_apply B)
    rw [← h1, h2, hB]
  · intro B _
    have heq : (⟨Pᵀ * A.val * P, Matrix.transpose_mul_mul_mem_altMatrixSubmodule A.property P⟩ :
        Matrix.altMatrixSubmodule (Fin m) F) =
        ⟨Pᵀ * A.val * Pᵀᵀ, Matrix.mul_mul_transpose_mem_altMatrixSubmodule A.property Pᵀ⟩ := by
      ext; simp
    rw [heq, altTraceBichar_mul_mul_transpose Pᵀ A B]
    rfl

/-- `altRankCharSum F m k A` depends on `A` only through `A.1.rank`. -/
theorem altRankCharSum_eq_of_rank_eq {F : Type*} [Field F] [Finite F] {m : ℕ} (k : ℕ)
    {A₁ A₂ : Matrix.altMatrixSubmodule (Fin m) F} (hr : A₁.val.rank = A₂.val.rank) :
    altRankCharSum F m k A₁ = altRankCharSum F m k A₂ := by
  obtain ⟨P₁, hP₁, hcong₁⟩ :=
      Matrix.exists_isUnit_transpose_mul_mul_eq_altCanonicalMatrix A₁.property
  obtain ⟨P₂, hP₂, hcong₂⟩ :=
      Matrix.exists_isUnit_transpose_mul_mul_eq_altCanonicalMatrix A₂.property
  have hc : (⟨P₁ᵀ * A₁.val * P₁, Matrix.transpose_mul_mul_mem_altMatrixSubmodule A₁.property P₁⟩ :
      Matrix.altMatrixSubmodule (Fin m) F) =
      ⟨P₂ᵀ * A₂.val * P₂, Matrix.transpose_mul_mul_mem_altMatrixSubmodule A₂.property P₂⟩ :=
    Subtype.ext (hcong₁.trans ((congrArg (Matrix.altCanonicalMatrix F m)
      (congrArg (· / 2) hr)).trans hcong₂.symm))
  rw [← altRankCharSum_transpose_mul_mul hP₁ k A₁, hc, altRankCharSum_transpose_mul_mul hP₂ k A₂]

end RankClassAndBichar

end AssociationScheme

/-! ### 3. One-Step and Two-Step Alternating Border Matrices and Border Rank -/

namespace Matrix

section BorderMatrices

/-- One-step alternating border matrix: adjoins column `u` and row `-u` with `0` corner to `B'`. -/
def altBorder1 {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 (fun j' ↦ -u j') j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ B' i' j') j) i

theorem altBorder1_def {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) :
    altBorder1 B' u = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 0 (fun j' ↦ -u j') j)
        (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ B' i' j') j) i := rfl

@[simp, grind =]
theorem altBorder1_castSucc_castSucc {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (i j : Fin m) :
    altBorder1 B' u i.castSucc j.castSucc = B' i j := by simp [altBorder1_def]

@[simp, grind =]
theorem altBorder1_castSucc_last {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (i : Fin m) :
    altBorder1 B' u i.castSucc (Fin.last m) = u i := by simp [altBorder1_def]

@[simp, grind =]
theorem altBorder1_last_castSucc {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (j : Fin m) :
    altBorder1 B' u (Fin.last m) j.castSucc = -u j := by simp [altBorder1_def]

@[simp, grind =]
theorem altBorder1_last_last {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u : Fin m → R) :
    altBorder1 B' u (Fin.last m) (Fin.last m) = 0 := by simp [altBorder1_def]

/-- `altBorder1 B' u` belongs to `altMatrixSubmodule (Fin (m + 1)) R` whenever `B'` belongs to
`altMatrixSubmodule (Fin m) R`. -/
theorem altBorder1_mem_altMatrixSubmodule {m : ℕ} {R : Type*} [CommRing R]
    {B' : Matrix (Fin m) (Fin m) R} (hB' : B' ∈ altMatrixSubmodule (Fin m) R) (u : Fin m → R) :
    altBorder1 B' u ∈ altMatrixSubmodule (Fin (m + 1)) R := by
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [transpose_apply, Matrix.neg_apply]
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases <;> simp
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j' =>
        simpa only [altBorder1_castSucc_castSucc] using
          apply_symm_of_mem_altMatrixSubmodule hB' i' j'
  · induction i using Fin.lastCases <;> [simp; simp [hB'.2 _]]

/-- Canonical bijection decomposing `altMatrixSubmodule (Fin (m + 1)) R` into
`altMatrixSubmodule (Fin m) R × (Fin m → R)`. -/
def altBorder1Equiv (m : ℕ) (R : Type*) [CommRing R] :
    altMatrixSubmodule (Fin m) R × (Fin m → R) ≃ altMatrixSubmodule (Fin (m + 1)) R where
  toFun p := ⟨altBorder1 p.1.val p.2, altBorder1_mem_altMatrixSubmodule p.1.property p.2⟩
  invFun B :=
    (⟨Matrix.of fun i j ↦ B.val i.castSucc j.castSucc,
        ⟨Matrix.ext fun i j ↦ by simp only [transpose_apply, of_apply]; exact
            apply_symm_of_mem_altMatrixSubmodule B.property i.castSucc j.castSucc,
          fun i ↦ B.property.2 i.castSucc⟩⟩,
      fun i ↦ B.val i.castSucc (Fin.last m))
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by ext; simp)) (by ext; simp)
  right_inv B := Subtype.ext <| by
    ext i j; induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using (B.property.2 (Fin.last m)).symm
      | cast j' =>
        simpa only [altBorder1_last_castSucc] using
          (apply_symm_of_mem_altMatrixSubmodule B.property j'.castSucc (Fin.last m)).symm
    | cast i' => induction j using Fin.lastCases <;> simp

@[simp, grind =]
theorem coe_altBorder1Equiv_apply (m : ℕ) (R : Type*) [CommRing R]
    (p : altMatrixSubmodule (Fin m) R × (Fin m → R)) :
    (altBorder1Equiv m R p : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = altBorder1 p.1.val p.2 := rfl

/-- Action of `altBorder1 B' u` on a bordered column vector `Fin.snoc y t`. -/
theorem altBorder1_mulVec_snoc {m : ℕ} {R : Type*} [CommRing R]
    (B' : Matrix (Fin m) (Fin m) R) (u y : Fin m → R) (t : R) :
    altBorder1 B' u *ᵥ Fin.snoc y t = Fin.snoc (B' *ᵥ y + t • u) (-(u ⬝ᵥ y)) := by
  ext i; induction i using Fin.lastCases with
  | last =>
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, altBorder1_last_castSucc,
      Fin.snoc_castSucc, altBorder1_last_last, Fin.snoc_last, zero_mul, add_zero, neg_mul,
      Finset.sum_neg_distrib]
  | cast i' =>
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, altBorder1_castSucc_castSucc,
      Fin.snoc_castSucc, altBorder1_castSucc_last, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm (u i') t]

private lemma finrank_map_snoc_zero {m : ℕ} {F : Type*} [Field F]
    (S : Submodule F (Fin m → F)) :
    let e : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
      { toFun := fun y ↦ Fin.snoc y 0
        map_add' := fun y₁ y₂ ↦ by ext i; induction i using Fin.lastCases <;> simp
        map_smul' := fun c y ↦ by ext i; induction i using Fin.lastCases <;> simp }
    Module.finrank F (S.map e) = Module.finrank F S := by
  intro e
  have he_inj : Function.Injective e := fun y₁ y₂ h ↦ by
    ext i; simpa [e] using congrFun h i.castSucc
  exact (Submodule.equivMapOfInjective e he_inj S).finrank_eq.symm

private lemma rank_altBorder1_zero {m : ℕ} {F : Type*} [Field F]
    (B' : Matrix (Fin m) (Fin m) F) : (altBorder1 B' 0).rank = B'.rank := by
  let e : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
    { toFun := fun y ↦ Fin.snoc y 0
      map_add' := fun y₁ y₂ ↦ by ext i; induction i using Fin.lastCases <;> simp
      map_smul' := fun c y ↦ by ext i; induction i using Fin.lastCases <;> simp }
  have hrange : LinearMap.range (altBorder1 B' 0).mulVecLin =
      (LinearMap.range B'.mulVecLin).map e := by
    ext v; simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_map]; constructor
    · rintro ⟨w, rfl⟩
      have hw : w = Fin.snoc (fun i ↦ w i.castSucc) (w (Fin.last m)) := by
        ext i; induction i using Fin.lastCases <;> simp
      rw [hw, altBorder1_mulVec_snoc, smul_zero, add_zero, zero_dotProduct, neg_zero]
      exact ⟨B' *ᵥ (fun i ↦ w i.castSucc), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; refine ⟨Fin.snoc y 0, ?_⟩
      rw [altBorder1_mulVec_snoc, smul_zero, add_zero, zero_dotProduct, neg_zero]; rfl
  rw [← Matrix.finrank_range_mulVecLin (altBorder1 B' 0), hrange,
    finrank_map_snoc_zero B'.mulVecLin.range, Matrix.finrank_range_mulVecLin]

private lemma rank_altBorder1_of_mem_range {m : ℕ} {F : Type*} [Field F]
    {B' : Matrix (Fin m) (Fin m) F} (hB' : B' ∈ altMatrixSubmodule (Fin m) F)
    {u : Fin m → F} (hu : u ∈ Set.range B'.mulVec) :
    (altBorder1 B' u).rank = B'.rank := by
  obtain ⟨w, hw⟩ := hu
  let E₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.last m then (Fin.snoc w 0 : Fin (m + 1) → F) i else 0
  let E₀inv : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.last m then (Fin.snoc (-w) 0 : Fin (m + 1) → F) i else 0
  have hE_mul : E₀ * E₀inv = 1 := by
    refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Matrix.one_apply]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc]; induction i using Fin.lastCases with
      | last =>
        have hsum0 : (∑ k : Fin m, E₀ (Fin.last m) k.castSucc * E₀inv k.castSucc (Fin.last m)) =
            0 := Finset.sum_eq_zero fun k _ ↦ by simp [E₀, (Fin.castSucc_lt_last k).ne']
        rw [hsum0]; simp [E₀, E₀inv]
      | cast i' =>
        simp only [(Fin.castSucc_lt_last i').ne, ↓reduceIte]; rw [Finset.sum_eq_single i']
        · simp [E₀, E₀inv, (Fin.castSucc_lt_last i').ne]
        · intro k _ hki; simp [E₀, E₀inv, Fin.castSucc_inj.ne.mpr hki.symm]
        · simp
    | cast j' =>
      rw [Finset.sum_eq_single j'.castSucc]
      · by_cases hij : i = j'.castSucc <;> simp [E₀, E₀inv, hij, (Fin.castSucc_lt_last j').ne]
      · intro k _ hkj; simp [E₀, E₀inv, hkj, (Fin.castSucc_lt_last j').ne]
      · simp
  have hEunit : IsUnit E₀ := isUnit_iff_exists_inv.mpr ⟨E₀inv, hE_mul⟩
  have hcong : E₀ᵀ * altBorder1 B' 0 * E₀ = altBorder1 B' u := by
    have hE_cast : ∀ j' : Fin m, E₀.col j'.castSucc = Pi.single j'.castSucc 1 := fun j' ↦ by
      ext i; by_cases hij : i = j'.castSucc <;> simp [E₀, hij, (Fin.castSucc_lt_last j').ne]
    have hE_last : E₀.col (Fin.last m) = Fin.snoc w 1 := by
      ext i; induction i using Fin.lastCases <;> simp [E₀, (Fin.castSucc_lt_last _).ne]
    have hww : w ⬝ᵥ B' *ᵥ w = 0 := by
      rw [← toBilin'_apply']
      exact mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hB' w
    refine Matrix.ext fun i j ↦ ?_
    have hentry : (E₀ᵀ * altBorder1 B' 0 * E₀) i j =
        E₀.col i ⬝ᵥ altBorder1 B' 0 *ᵥ E₀.col j := by
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, col_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hentry]
    induction j using Fin.lastCases with
    | last =>
      rw [hE_last, altBorder1_mulVec_snoc, smul_zero, add_zero, zero_dotProduct, neg_zero]
      induction i using Fin.lastCases with
      | last =>
        rw [hE_last, altBorder1_last_last]
        simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          mul_zero, add_zero]
        exact hww
      | cast i' =>
        rw [hE_cast, single_dotProduct, one_mul, Fin.snoc_castSucc, hw,
          altBorder1_castSucc_last]
    | cast j' =>
      have hsnoc_single : (Pi.single j'.castSucc (1 : F) : Fin (m + 1) → F) =
          Fin.snoc (Pi.single j' 1) 0 := by
        ext k; induction k using Fin.lastCases with
        | last => simp [(Fin.castSucc_lt_last j').ne']
        | cast k' => simp [Pi.single_apply]
      rw [hE_cast, hsnoc_single, altBorder1_mulVec_snoc, smul_zero, add_zero, zero_dotProduct,
        neg_zero]
      induction i using Fin.lastCases with
      | last =>
        rw [hE_last, altBorder1_last_castSucc]
        simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero,
          add_zero]
        have h1 : (∑ k : Fin m, w k * (B' *ᵥ Pi.single j' 1) k) = (B'ᵀ *ᵥ w) j' := by
          rw [show (∑ k : Fin m, w k * (B' *ᵥ Pi.single j' 1) k) = w ⬝ᵥ B' *ᵥ Pi.single j' 1
            from rfl, ← dotProduct_transpose_mulVec, single_dotProduct, one_mul]
        rw [h1, hB'.1, neg_mulVec, Pi.neg_apply, hw]
      | cast i' =>
        rw [hE_cast, single_dotProduct, one_mul, Fin.snoc_castSucc, mulVec_single_one, col_apply,
          altBorder1_castSucc_castSucc]
  rw [← hcong, rank_transpose_mul_mul_of_isUnit hEunit (altBorder1 B' 0), rank_altBorder1_zero]

private lemma finrank_sup_span_singleton_of_notMem {V K : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {S : Submodule K V} {v : V} (hv : v ∉ S) :
    Module.finrank K ↥(S ⊔ Submodule.span K {v}) = Module.finrank K S + 1 := by
  have hdisj : Disjoint S (Submodule.span K {v}) := Submodule.disjoint_span_singleton_of_notMem hv
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ S.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span K {v})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  exact h

private lemma range_mulVecLin_snoc_eq {m p : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin p) (Fin m) F) (z : Fin p → F) (N : Matrix (Fin p) (Fin (m + 1)) F)
    (hN : ∀ y t, N *ᵥ Fin.snoc y t = M *ᵥ y + t • z) :
    LinearMap.range N.mulVecLin =
      LinearMap.range M.mulVecLin ⊔ Submodule.span F ({z} : Set _) := by
  refine le_antisymm ?_ (sup_le ?_ (Submodule.span_le.mpr ?_))
  · rintro _ ⟨w, rfl⟩
    have hw : w = Fin.snoc (fun i ↦ w i.castSucc) (w (Fin.last m)) := by
      ext i; induction i using Fin.lastCases <;> simp
    rw [mulVecLin_apply, hw, hN]
    exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem (Submodule.span F ({z} : Set _)) _
        (Submodule.subset_span rfl)))
  · rintro _ ⟨y, rfl⟩
    exact ⟨Fin.snoc y 0, by rw [mulVecLin_apply, hN, zero_smul, add_zero]; rfl⟩
  · rintro _ rfl
    exact ⟨Fin.snoc 0 1, by rw [mulVecLin_apply, hN, mulVec_zero, zero_add, one_smul]⟩

private lemma rank_altBorder1_of_notMem_range {m : ℕ} {F : Type*} [Field F]
    {B' : Matrix (Fin m) (Fin m) F} (hB' : B' ∈ altMatrixSubmodule (Fin m) F)
    {u : Fin m → F} (hu : u ∉ Set.range B'.mulVec) :
    (altBorder1 B' u).rank = B'.rank + 2 := by
  let B := altBorder1 B' u
  let L : Matrix (Fin (m + 1)) (Fin m) F := Matrix.of fun i j ↦ B i j.castSucc
  have hLT : ∀ y t, Lᵀ *ᵥ Fin.snoc y t = (-B') *ᵥ y + t • (-u) := fun y t ↦ by
    ext j
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, transpose_apply, L, of_apply,
      B, altBorder1_castSucc_castSucc, altBorder1_last_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec, Pi.neg_apply,
      apply_symm_of_mem_altMatrixSubmodule hB' j]
    simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have hnu : -u ∉ LinearMap.range (-B').mulVecLin := by
    rintro ⟨y, hy⟩
    exact hu ⟨y, neg_inj.mp (by simpa [mulVecLin_apply, neg_mulVec] using hy)⟩
  have hL_rank : L.rank = B'.rank + 1 := by
    rw [← rank_transpose L, ← Matrix.finrank_range_mulVecLin Lᵀ,
      range_mulVecLin_snoc_eq (-B') (-u) Lᵀ hLT]
    exact (finrank_sup_span_singleton_of_notMem hnu).trans
      (by rw [Matrix.finrank_range_mulVecLin, rank_neg])
  have hB_snoc : ∀ y t, B *ᵥ Fin.snoc y t = L *ᵥ y + t • Fin.snoc u 0 := fun y t ↦ by
    ext i
    rw [altBorder1_mulVec_snoc]
    induction i using Fin.lastCases with
    | last => simp [mulVec, dotProduct, L, B, altBorder1_last_castSucc, Finset.sum_neg_distrib]
    | cast i' => simp [mulVec, dotProduct, L, B, altBorder1_castSucc_castSucc, mul_comm t]
  have huL : Fin.snoc u 0 ∉ LinearMap.range L.mulVecLin := by
    rintro ⟨y, hy⟩
    apply hu
    refine ⟨y, ?_⟩
    ext i
    have hi := congrFun hy i.castSucc
    simpa [mulVec, dotProduct, L, B, altBorder1_castSucc_castSucc] using hi
  rw [← Matrix.finrank_range_mulVecLin B, range_mulVecLin_snoc_eq L (Fin.snoc u 0) B hB_snoc,
    finrank_sup_span_singleton_of_notMem huL, Matrix.finrank_range_mulVecLin, hL_rank]

/-- **1-Border Rank Theorem**: bordering `B' ∈ altMatrixSubmodule (Fin m) F` by `u : Fin m → F`
preserves rank iff `u ∈ Set.range B'.mulVec`, and raises rank by `2` otherwise (arbitrary
characteristic, including `2`). -/
theorem altBorder1_rank {m : ℕ} {F : Type*} [Field F]
    {B' : Matrix (Fin m) (Fin m) F} (hB' : B' ∈ altMatrixSubmodule (Fin m) F) (u : Fin m → F) :
    (altBorder1 B' u).rank =
      @ite ℕ (u ∈ Set.range B'.mulVec) (Classical.propDecidable _) B'.rank (B'.rank + 2) := by
  by_cases hu : u ∈ Set.range B'.mulVec
  · simp [hu, rank_altBorder1_of_mem_range hB' hu]
  · simp [hu, rank_altBorder1_of_notMem_range hB' hu]

/-- Two-step alternating border matrix: adjoins two bordered rows/columns `(u, v)` and the
$2 \times 2$ alternating corner with upper entry `c` to `B'`. -/
def altBorder2 {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (c : R) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  altBorder1 (altBorder1 B' u) (Fin.snoc v c)

theorem altBorder2_def {m : ℕ} {R : Type*} [Zero R] [Neg R]
    (B' : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (c : R) :
    altBorder2 B' u v c = altBorder1 (altBorder1 B' u) (Fin.snoc v c) := rfl

/-- `altBorder2 B' u v c` belongs to `altMatrixSubmodule (Fin (m + 2)) R` whenever `B'` belongs to
`altMatrixSubmodule (Fin m) R`. -/
theorem altBorder2_mem_altMatrixSubmodule {m : ℕ} {R : Type*} [CommRing R]
    {B' : Matrix (Fin m) (Fin m) R} (hB' : B' ∈ altMatrixSubmodule (Fin m) R)
    (u v : Fin m → R) (c : R) :
    altBorder2 B' u v c ∈ altMatrixSubmodule (Fin (m + 2)) R :=
  altBorder1_mem_altMatrixSubmodule (altBorder1_mem_altMatrixSubmodule hB' u) (Fin.snoc v c)

/-- Canonical bijection decomposing `altMatrixSubmodule (Fin (m + 2)) R` into
`altMatrixSubmodule (Fin m) R × (Fin m → R) × (Fin m → R) × R`. -/
def altBorder2Equiv (m : ℕ) (R : Type*) [CommRing R] :
    altMatrixSubmodule (Fin m) R × (Fin m → R) × (Fin m → R) × R ≃
      altMatrixSubmodule (Fin (m + 2)) R where
  toFun p :=
    ⟨altBorder2 p.1.val p.2.1 p.2.2.1 p.2.2.2,
      altBorder2_mem_altMatrixSubmodule p.1.property p.2.1 p.2.2.1 p.2.2.2⟩
  invFun B :=
    let p1 := (altBorder1Equiv (m + 1) R).symm B
    let p0 := (altBorder1Equiv m R).symm p1.1
    (p0.1, p0.2, fun i ↦ p1.2 i.castSucc, p1.2 (Fin.last m))
  left_inv p := by
    rcases p with ⟨B', u, v, c⟩
    dsimp only
    let q1 : altMatrixSubmodule (Fin (m + 1)) R :=
      ⟨altBorder1 B'.val u, altBorder1_mem_altMatrixSubmodule B'.property u⟩
    have h1 : (altBorder1Equiv (m + 1) R).symm
        ⟨altBorder2 B'.val u v c, altBorder2_mem_altMatrixSubmodule B'.property u v c⟩ =
        (q1, Fin.snoc v c) :=
      (altBorder1Equiv (m + 1) R).symm_apply_apply (q1, Fin.snoc v c)
    rw [h1]
    have h0 : (altBorder1Equiv m R).symm q1 = (B', u) :=
      (altBorder1Equiv m R).symm_apply_apply (B', u)
    rw [h0]
    ext <;> simp
  right_inv B := by
    dsimp only
    set p1 := (altBorder1Equiv (m + 1) R).symm B
    set p0 := (altBorder1Equiv m R).symm p1.1
    have hsnoc : Fin.snoc (fun i : Fin m ↦ p1.2 i.castSucc) (p1.2 (Fin.last m)) = p1.2 := by
      ext i; induction i using Fin.lastCases <;> simp
    have hp0 : altBorder1 p0.1.val p0.2 = p1.1.val :=
      congrArg Subtype.val ((altBorder1Equiv m R).apply_symm_apply p1.1)
    apply Subtype.ext
    change altBorder1 (altBorder1 p0.1.val p0.2)
        (Fin.snoc (fun i : Fin m ↦ p1.2 i.castSucc) (p1.2 (Fin.last m))) = B.val
    rw [hp0, hsnoc]
    exact congrArg Subtype.val ((altBorder1Equiv (m + 1) R).apply_symm_apply B)

@[simp, grind =]
theorem coe_altBorder2Equiv_apply (m : ℕ) (R : Type*) [CommRing R]
    (p : altMatrixSubmodule (Fin m) R × (Fin m → R) × (Fin m → R) × R) :
    (altBorder2Equiv m R p : Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
      altBorder2 p.1.val p.2.1 p.2.2.1 p.2.2.2 := rfl

/-- Full-rank canonical matrix `altCanonicalMatrix F (2 * n + 2) (n + 1)` as a 2-border extension
of `altCanonicalMatrix F (2 * n) n`. -/
theorem altBorder2_altCanonicalMatrix (F : Type*) [CommRing F] (n : ℕ) :
    altCanonicalMatrix F (2 * n + 2) (n + 1) =
      altBorder2 (altCanonicalMatrix F (2 * n) n) 0 0 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [altBorder2_def, altCanonicalMatrix_apply]
  · rename_i j'
    induction j' using Fin.lastCases with
    | last => simp [altBorder2_def, altCanonicalMatrix_apply, show (2 * n) % 2 = 0 by omega,
        show (2 * n + 1) % 2 = 1 by omega]
    | cast j'' =>
      simp only [altBorder2_def, altBorder1_last_castSucc, Fin.snoc_castSucc, Pi.zero_apply,
        neg_zero, altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
  · rename_i i'
    induction i' using Fin.lastCases with
    | last => simp [altBorder2_def, altCanonicalMatrix_apply, show (2 * n) % 2 = 0 by omega]
    | cast i'' =>
      simp only [altBorder2_def, altBorder1_castSucc_last, Fin.snoc_castSucc, Pi.zero_apply,
        altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
  · rename_i i' j'
    induction i' using Fin.lastCases <;> induction j' using Fin.lastCases
    · simp [altBorder2_def, altCanonicalMatrix_apply]
    · simp only [altBorder2_def, altBorder1_castSucc_castSucc, altBorder1_last_castSucc,
        Pi.zero_apply, neg_zero, altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
    · simp only [altBorder2_def, altBorder1_castSucc_castSucc, altBorder1_castSucc_last,
        Pi.zero_apply, altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
    · simp only [altBorder2_def, altBorder1_castSucc_castSucc, altCanonicalMatrix_apply,
        Fin.val_castSucc]
      split_ifs <;> try rfl
      all_goals omega

/-- Upper-pairing decomposition of 1-bordered matrices. -/
theorem altUpperPairing_altBorder1 {m : ℕ} {R : Type*} [CommRing R]
    (A' B' : Matrix (Fin m) (Fin m) R) (w₁ w₂ : Fin m → R) :
    altUpperPairing (altBorder1 A' w₁) (altBorder1 B' w₂) =
      altUpperPairing A' B' + w₁ ⬝ᵥ w₂ := by
  classical
  simp only [altUpperPairing_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} ↦ q.val.2 < Fin.last m)]
  have h1 : ∑ q ∈ Finset.univ.filter
      (fun q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} ↦ q.val.2 < Fin.last m),
      altBorder1 A' w₁ q.val.1 q.val.2 * altBorder1 B' w₂ q.val.1 q.val.2 =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, A' p.val.1 p.val.2 * B' p.val.1 p.val.2 := by
    refine (Finset.sum_bij (fun p _ ↦
        (⟨(p.val.1.castSucc, p.val.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ :
          {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2}))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last p.val.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext
        (Fin.ext (congrArg (fun q ↦ q.val.1.val) h))
        (Fin.ext (congrArg (fun q ↦ q.val.2.val) h))))
      (fun q hq ↦ by
        have hql := (Finset.mem_filter.mp hq).2
        exact ⟨⟨(⟨q.val.1.val, q.property.trans hql⟩, ⟨q.val.2.val, hql⟩), q.property⟩,
            Finset.mem_univ _,
          by ext <;> rfl⟩)
      fun p _ ↦ by simp only [altBorder1_castSucc_castSucc]).symm
  have h2 : ∑ q ∈ Finset.univ.filter
      (fun q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2} ↦ ¬ q.val.2 < Fin.last m),
      altBorder1 A' w₁ q.val.1 q.val.2 * altBorder1 B' w₂ q.val.1 q.val.2 = w₁ ⬝ᵥ w₂ := by
    rw [dotProduct]
    refine (Finset.sum_bij (fun i _ ↦
        (⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ :
          {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2}))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun q ↦ q.val.1.val) h))
      (fun q hq ↦ by
        have hlast : q.val.2 = Fin.last m := le_antisymm (Fin.le_last _)
          (not_lt.mp (Finset.mem_filter.mp hq).2)
        have hlt : q.val.1 < Fin.last m := hlast ▸ q.property
        exact ⟨⟨q.val.1.val, hlt⟩, Finset.mem_univ _, by ext <;> simp [hlast]⟩)
      fun i _ ↦ by simp only [altBorder1_castSucc_last]).symm
  rw [h1, h2]

/-- Concrete characteristic-$2$ witness on $3 \times 3$ and $4 \times 4$ alternating matrices over
$\mathbb{F}_2$: witnesses $|\mathrm{Alt}_3(\mathbb{F}_2)| = 8$, both branches of the 1-border rank
dichotomy (`![1, 0, 0]` preserves rank $2$; `![0, 0, 1]` raises rank from $2$ to $4$), and the
$4 \times 4$ Pfaffian determinant formula. -/
theorem altBorder1_zmod2_witness :
    let B' : Matrix (Fin 3) (Fin 3) (ZMod 2) := altCanonicalMatrix (ZMod 2) 3 1
    Nat.card (altMatrixSubmodule (Fin 3) (ZMod 2)) = 8 ∧
    B'.rank = 2 ∧
    (altBorder1 B' ![1, 0, 0]).rank = 2 ∧
    (altBorder1 B' ![1, 0, 0]).det = 0 ∧
    (altBorder1 B' ![0, 0, 1]).rank = 4 ∧
    (altBorder1 B' ![0, 0, 1]).det = 1 := by
  dsimp only
  set B' : Matrix (Fin 3) (Fin 3) (ZMod 2) := altCanonicalMatrix (ZMod 2) 3 1
  have hB'_mem : B' ∈ altMatrixSubmodule (Fin 3) (ZMod 2) :=
    altCanonicalMatrix_mem_altMatrixSubmodule (ZMod 2) 3 1
  have hcard : Nat.card (altMatrixSubmodule (Fin 3) (ZMod 2)) = 8 := by
    rw [natCard_altMatrixSubmodule, Nat.card_eq_fintype_card, ZMod.card]
    decide
  have hB'_rank : B'.rank = 2 := rank_altCanonicalMatrix_of_two_mul_le (ZMod 2) (by decide)
  have hu1 : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ Set.range B'.mulVec :=
    ⟨![0, 1, 0], by ext i; fin_cases i <;> decide⟩
  have hu2 : (![0, 0, 1] : Fin 3 → ZMod 2) ∉ Set.range B'.mulVec := by
    rintro ⟨y, hy⟩
    have h2 : (B' *ᵥ y) 2 = 0 := by
      simp [B', mulVec, dotProduct, Fin.sum_univ_three, altCanonicalMatrix_apply]
    have h2' := congrFun hy 2
    simp [h2] at h2'
  have hr1 : (altBorder1 B' ![1, 0, 0]).rank = 2 := by
    rw [altBorder1_rank hB'_mem]
    simp [hu1, hB'_rank]
  have hr2 : (altBorder1 B' ![0, 0, 1]).rank = 4 := by
    rw [altBorder1_rank hB'_mem]
    simp [hu2, hB'_rank]
  have hd1 : (altBorder1 B' ![1, 0, 0]).det = 0 := by
    rw [det_fin_four_of_mem_altMatrixSubmodule (altBorder1_mem_altMatrixSubmodule hB'_mem _)]
    decide
  have hd2 : (altBorder1 B' ![0, 0, 1]).det = 1 := by
    rw [det_fin_four_of_mem_altMatrixSubmodule (altBorder1_mem_altMatrixSubmodule hB'_mem _)]
    decide
  exact ⟨hcard, hB'_rank, hr1, hd1, hr2, hd2⟩

end BorderMatrices

end Matrix
