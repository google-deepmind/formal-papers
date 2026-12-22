module

public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.LegendrePair.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Williamson Matrices, Periodic Correlation, and Hadamard Construction

This module develops the theory of **Williamson matrices**, **$\mathbb{N}$-shifted periodic
autocorrelation and cross-correlation functions** ($\mathrm{PAF}$ and $\mathrm{PCF}$) bridged to
`Combinatorics.periodicCrossCorr` / `Combinatorics.periodicAutocorr`, and **Williamson sequences**
on top of the canonical `Matrix.williamsonArray` / `Matrix.williamsonMatrix` /
`Matrix.IsWilliamsonType` plug-in framework (`PaperLib.Combinatorics.HadamardMatrix.PlugIn`),
`Matrix.IsRowCirculant` (`PaperLib.Combinatorics.HadamardMatrix.BackCirculant`), and
`Combinatorics.IsBinarySeq` / `Combinatorics.IsSymmetricSeq`
(`PaperLib.Combinatorics.LegendrePair.Defs`):

1. **Circulant and Williamson matrices (`PaperLib.Matrix.IsCirculant`,
   `PaperLib.Matrix.IsWilliamson`)**:
   four symmetric, circulant `±1`-matrices (`Matrix.IsPmOne`) $A, B, C, D \in M_\iota(R)$
   satisfying $A^2 + B^2 + C^2 + D^2 = 4\lvert \iota \rvert I_\iota$, equivalence with
   `Matrix.IsRowCirculant` on `Fin n`, ring-homomorphism transfer, and commutation laws.
2. **Bridges to Williamson-type plug-in arrays (`PlugIn`)**:
   integral Williamson quadruples embed into `Matrix.IsWilliamsonType` via
   `Matrix.AreAmicable.of_commute_of_isSymm`, inheriting `Matrix.williamsonArray` /
   `Matrix.williamsonMatrix` Hadamard existence over `ℤ` and `ℝ`, together with general
   commutative trivial-star ring Hadamard theorems directly on `Matrix.williamsonArray` and
   `Matrix.williamsonMatrix`.
3. **Periodic correlation (`PaperLib.Combinatorics.periodicCrossCorrNat`,
   `PaperLib.Combinatorics.periodicAutoCorrNat`) and Williamson sequences
   (`PaperLib.Combinatorics.IsWilliamsonSeq`)**:
   $\mathbb{N}$-shifted periodic cross-correlation and autocorrelation on `Fin n → R`, exact
   bridges to `Combinatorics.periodicCrossCorr` and `Combinatorics.periodicAutocorr`,
   complementarity symmetry, `(Matrix.circulant X) ^ 2` entry evaluation, the circulant
   matrix–sequence characterization `PaperLib.Matrix.isWilliamson_circulant_iff`, amicable-set
   membership `PaperLib.Combinatorics.IsWilliamsonSeq.isAmicableSet`, and concrete positive/negative
   examples.

## References

* J. Williamson, *Hadamard's determinant theorem and the sum of four squares*, Duke Math. J.
  **11** (1944), 65–81.
* C. Bright, *Computational Methods for Combinatorial and Number Theoretic Problems*, PhD thesis,
  University of Waterloo, 2017, §3.1.1.
* Curtis Bright, *A doubling construction for Williamson matrices*, arXiv:1803.01480 (2018)
  (source licensed under CC0 1.0).

## Main declarations

- `PaperLib.Matrix.IsCirculant`, `PaperLib.Matrix.isCirculant_def`,
  `PaperLib.Matrix.isCirculant_iff`, `PaperLib.Matrix.circulant_isCirculant`,
  `PaperLib.Matrix.IsCirculant.map`, `PaperLib.Matrix.isCirculant_iff_isRowCirculant`,
  `PaperLib.Matrix.rowCirculant_eq_circulant_of_isSymm`, `PaperLib.Matrix.IsCirculant.mul_comm`,
  `PaperLib.Matrix.Fin.isCirculant_mul_comm`: circulant matrices and row-circulant/commutation
  bridges.
- `PaperLib.Matrix.IsWilliamson`, `PaperLib.Matrix.isWilliamson_def`,
  `PaperLib.Matrix.isWilliamson_iff`, `PaperLib.Matrix.IsWilliamson.map`,
  `PaperLib.Matrix.IsWilliamson.isWilliamsonType`,
  `PaperLib.Matrix.IsWilliamson.fin_isWilliamsonType`,
  `PaperLib.Matrix.IsWilliamson.isHadamard_williamsonArray`,
  `PaperLib.Matrix.IsWilliamson.isHadamard_williamsonArray_fin`,
  `PaperLib.Matrix.IsWilliamson.isHadamard_williamsonMatrix`,
  `PaperLib.Matrix.IsWilliamson.exists_isHadamard_int`,
  `PaperLib.Matrix.IsWilliamson.exists_isHadamard_real`:
  Williamson matrices, bridges to `Matrix.IsWilliamsonType`, and Hadamard plug-in theorems.
- `PaperLib.Combinatorics.IsSymmetricSeq.neg`, `PaperLib.Combinatorics.isSymmetricSeq_iff_sub`,
  `PaperLib.Combinatorics.isSymmetricSeq_iff_circulant_isSymm`,
  `PaperLib.Combinatorics.isBinarySeq_iff_circulant`:
  sequence symmetry and binary-entry bridges for circulant matrices.
- `PaperLib.Combinatorics.periodicCrossCorrNat`, `PaperLib.Combinatorics.periodicAutoCorrNat`,
  `PaperLib.Combinatorics.periodicCrossCorrNat_eq_periodicCrossCorr`,
  `PaperLib.Combinatorics.periodicAutoCorrNat_eq_periodicAutocorr`,
  `PaperLib.Combinatorics.periodicCrossCorrNat_sub_eq`,
  `PaperLib.Combinatorics.periodicAutoCorrNat_sub_eq`, `PaperLib.Combinatorics.IsWilliamsonSeq`,
  `PaperLib.Combinatorics.isWilliamsonSeq_iff_periodicAutocorr`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.isAmicableSet`: $\mathbb{N}$-shifted correlations,
  bridges to `Combinatorics.periodicCrossCorr` / `periodicAutocorr`, and Williamson sequences.
- `PaperLib.Matrix.circulant_sq_apply_of_isSymmetricSeq`,
  `PaperLib.Matrix.isWilliamson_circulant_iff`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.isWilliamson_circulant`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.isWilliamsonType_circulant`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.isHadamard_williamsonMatrix`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.exists_isHadamard_int`,
  `PaperLib.Combinatorics.IsWilliamsonSeq.exists_isHadamard_real`: circulant matrix–sequence
  equivalence and Hadamard corollaries.
- `PaperLib.Matrix.isWilliamson_fin_three_circulant`,
  `PaperLib.Combinatorics.not_isWilliamsonSeq_all_ones_fin_three`: concrete positive and negative
  examples.
-/

public section

/-! ### 1. Circulant and Williamson Matrices and Plug-In Bridges (`PaperLib.Matrix`) -/

namespace PaperLib.Matrix

open _root_.Matrix

section CirculantWilliamson

variable {ι R : Type*}

/-- A square matrix `A : Matrix ι ι R` is **circulant** if `A = Matrix.circulant v` for some
generating vector `v : ι → R`. -/
@[expose] def IsCirculant [Sub ι] (A : Matrix ι ι R) : Prop :=
  ∃ v : ι → R, A = Matrix.circulant v

/-- Definitional equality for `PaperLib.Matrix.IsCirculant`. -/
lemma isCirculant_def [Sub ι] (A : Matrix ι ι R) :
    IsCirculant A = (∃ v : ι → R, A = Matrix.circulant v) :=
  rfl

/-- Unfolding characterization of `PaperLib.Matrix.IsCirculant`. -/
@[grind =]
theorem isCirculant_iff [Sub ι] {A : Matrix ι ι R} :
    IsCirculant A ↔ ∃ v : ι → R, A = Matrix.circulant v :=
  Iff.rfl

/-- Every matrix constructed via `Matrix.circulant` is circulant. -/
theorem circulant_isCirculant [Sub ι] (v : ι → R) : IsCirculant (Matrix.circulant v) :=
  ⟨v, rfl⟩

/-- Entrywise maps preserve the circulant property. -/
theorem IsCirculant.map {S : Type*} [Sub ι] {A : Matrix ι ι R} (hA : IsCirculant A)
    (f : R → S) : IsCirculant (A.map f) := by
  obtain ⟨v, rfl⟩ := hA
  exact ⟨fun i ↦ f (v i), map_circulant v f⟩

/-- Over `Fin n`, a matrix is column-circulant (`PaperLib.Matrix.IsCirculant`) if and only if it is
row-circulant (`Matrix.IsRowCirculant`). -/
theorem isCirculant_iff_isRowCirculant {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    IsCirculant A ↔ A.IsRowCirculant := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun k ↦ v (-k), ?_⟩
    rw [rowCirculant_eq_circulant_neg]
    congr 1
    ext k
    simp
  · rintro ⟨a, rfl⟩
    exact ⟨fun k ↦ a (-k), rowCirculant_eq_circulant_neg a⟩

/-- When `Matrix.circulant v` is symmetric, it agrees with `Matrix.rowCirculant v`. -/
theorem rowCirculant_eq_circulant_of_isSymm {n : ℕ} {v : Fin n → R}
    (hv : (Matrix.circulant v).IsSymm) :
    Matrix.rowCirculant v = Matrix.circulant v := by
  rw [Matrix.rowCirculant_def, hv.eq]

/-- Any two circulant matrices over a finite additive abelian group and a magma with commutative
addition and commutative multiplication commute under multiplication. -/
theorem IsCirculant.mul_comm [Fintype ι] [AddCommGroup ι] [CommMagma R] [AddCommMonoid R]
    {A B : Matrix ι ι R} (hA : IsCirculant A) (hB : IsCirculant B) : A * B = B * A := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  exact circulant_mul_comm u v

/-- Any two `Fin n × Fin n` circulant matrices over a magma with commutative addition and
commutative multiplication commute under multiplication (for every `n : ℕ`, including `n = 0`). -/
theorem Fin.isCirculant_mul_comm {n : ℕ} [CommMagma R] [AddCommMonoid R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsCirculant A) (hB : IsCirculant B) :
    A * B = B * A := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  exact _root_.Matrix.Fin.circulant_mul_comm u v

/-- Four square matrices `A, B, C, D : Matrix ι ι R` form a **Williamson quadruple** if each is
symmetric, circulant, and `±1`-valued (`Matrix.IsPmOne`), and
`A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * Fintype.card ι) • 1`. -/
@[expose] def IsWilliamson [Fintype ι] [DecidableEq ι] [Sub ι] [Ring R]
    (A B C D : Matrix ι ι R) : Prop :=
  A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
    IsCirculant A ∧ IsCirculant B ∧ IsCirculant C ∧ IsCirculant D ∧
    A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
    A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R)

/-- Definitional equality for `PaperLib.Matrix.IsWilliamson`. -/
lemma isWilliamson_def [Fintype ι] [DecidableEq ι] [Sub ι] [Ring R]
    (A B C D : Matrix ι ι R) :
    IsWilliamson A B C D =
      (A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        IsCirculant A ∧ IsCirculant B ∧ IsCirculant C ∧ IsCirculant D ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
          ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Matrix.IsWilliamson`. -/
@[grind =]
theorem isWilliamson_iff [Fintype ι] [DecidableEq ι] [Sub ι] [Ring R]
    {A B C D : Matrix ι ι R} :
    IsWilliamson A B C D ↔
      A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        IsCirculant A ∧ IsCirculant B ∧ IsCirculant C ∧ IsCirculant D ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
          ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R) :=
  Iff.rfl

private lemma isPmOne_map_ringHom {S : Type*} [Ring R] [Ring S] {A : Matrix ι ι R}
    (hA : A.IsPmOne) (f : R →+* S) : (A.map f).IsPmOne := by
  intro i j
  simpa [Matrix.map_apply] using (hA i j).imp (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])

/-- Ring homomorphisms preserve the Williamson quadruple property. -/
theorem IsWilliamson.map {S : Type*} [Fintype ι] [DecidableEq ι] [Sub ι] [Ring R] [Ring S]
    {A B C D : Matrix ι ι R} (h : IsWilliamson A B C D) (f : R →+* S) :
    IsWilliamson (A.map f) (B.map f) (C.map f) (D.map f) := by
  rcases h with ⟨hAs, hBs, hCs, hDs, hAc, hBc, hCc, hDc, hAe, hBe, hCe, hDe, hsq⟩
  refine ⟨hAs.map f, hBs.map f, hCs.map f, hDs.map f,
    hAc.map f, hBc.map f, hCc.map f, hDc.map f,
    isPmOne_map_ringHom hAe f, isPmOne_map_ringHom hBe f,
    isPmOne_map_ringHom hCe f, isPmOne_map_ringHom hDe f, ?_⟩
  have hmap := congrArg (fun M : Matrix ι ι R ↦ M.map f) hsq
  ext i j
  have hij := congr_fun (congr_fun hmap i) j
  simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, pow_two, Matrix.mul_apply, map_add, map_sum, map_mul, map_natCast,
    apply_ite, map_zero, mul_zero, mul_one] using hij

end CirculantWilliamson

section WilliamsonPlugInBridges

variable {ι R : Type*}

private lemma gram_sum_of_isSymm_of_sq_sum [Fintype ι] [DecidableEq ι] [Ring R]
    {A B C D : Matrix ι ι R}
    (hAs : A.IsSymm) (hBs : B.IsSymm) (hCs : C.IsSymm) (hDs : D.IsSymm)
    (hsq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
      ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R)) :
    A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R) := by
  simpa [pow_two, hAs.eq, hBs.eq, hCs.eq, hDs.eq] using hsq

/-- Over `ℤ` and an additive abelian group index `ι`, every Williamson quadruple is a
Williamson-type quadruple (`Matrix.IsWilliamsonType`). -/
theorem IsWilliamson.isWilliamsonType [Fintype ι] [DecidableEq ι] [AddCommGroup ι]
    {A B C D : Matrix ι ι ℤ} (h : IsWilliamson A B C D) :
    IsWilliamsonType A B C D := by
  rcases h with ⟨hAs, hBs, hCs, hDs, hAc, hBc, hCc, hDc, hAe, hBe, hCe, hDe, hsq⟩
  have hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * Fintype.card ι : ℤ) • 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      gram_sum_of_isSymm_of_sq_sum hAs hBs hCs hDs hsq
  exact ⟨hAe, hBe, hCe, hDe, hgram,
    .of_commute_of_isSymm (hAc.mul_comm hBc) hAs hBs,
    .of_commute_of_isSymm (hAc.mul_comm hCc) hAs hCs,
    .of_commute_of_isSymm (hAc.mul_comm hDc) hAs hDs,
    .of_commute_of_isSymm (hBc.mul_comm hCc) hBs hCs,
    .of_commute_of_isSymm (hBc.mul_comm hDc) hBs hDs,
    .of_commute_of_isSymm (hCc.mul_comm hDc) hCs hDs⟩

/-- Over `ℤ` and `Fin n` (for every `n : ℕ`, including `n = 0`), every Williamson quadruple is a
Williamson-type quadruple (`Matrix.IsWilliamsonType`). -/
theorem IsWilliamson.fin_isWilliamsonType {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsWilliamson A B C D) :
    IsWilliamsonType A B C D := by
  rcases h with ⟨hAs, hBs, hCs, hDs, hAc, hBc, hCc, hDc, hAe, hBe, hCe, hDe, hsq⟩
  have hgram : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      (4 * Fintype.card (Fin n) : ℤ) • 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      gram_sum_of_isSymm_of_sq_sum hAs hBs hCs hDs hsq
  exact ⟨hAe, hBe, hCe, hDe, hgram,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hAc hBc) hAs hBs,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hAc hCc) hAs hCs,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hAc hDc) hAs hDs,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hBc hCc) hBs hCs,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hBc hDc) hBs hDs,
    .of_commute_of_isSymm (Fin.isCirculant_mul_comm hCc hDc) hCs hDs⟩

private lemma williamsonArray_isHadamard_of_comm [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] [TrivialStar R] {A B C D : Matrix ι ι R}
    (hAs : A.IsSymm) (hBs : B.IsSymm) (hCs : C.IsSymm) (hDs : D.IsSymm)
    (hAe : A.IsPmOne) (hBe : B.IsPmOne) (hCe : C.IsPmOne) (hDe : D.IsPmOne)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hAD : A * D = D * A)
    (hBC : B * C = C * B) (hBD : B * D = D * B) (hCD : C * D = D * C)
    (hsq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
      ((4 * Fintype.card ι : ℕ) : R) • (1 : Matrix ι ι R)) :
    (williamsonArray A B C D).IsHadamard := by
  have hmem : ∀ p q : Fin 4 × ι, williamsonArray A B C D p q ∈ unitary R := by
    intro ⟨a, i⟩ ⟨b, j⟩
    have hpm : williamsonBlock A B C D a b i j = 1 ∨
        williamsonBlock A B C D a b i j = -1 := by
      fin_cases a <;> fin_cases b
      · exact hAe i j
      · exact hBe i j
      · exact hCe i j
      · exact hDe i j
      · exact hBe.neg i j
      · exact hAe i j
      · exact hDe i j
      · exact hCe.neg i j
      · exact hCe.neg i j
      · exact hDe.neg i j
      · exact hAe i j
      · exact hBe i j
      · exact hDe.neg i j
      · exact hCe i j
      · exact hBe.neg i j
      · exact hAe i j
    rw [williamsonArray_apply, Unitary.mem_iff]
    rcases hpm with h | h <;> simp [h]
  have hsymBlock : ∀ a b : Fin 4, (williamsonBlock A B C D a b)ᵀ =
      williamsonBlock A B C D a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hAs.eq, hBs.eq, hCs.eq, hDs.eq]
  have hsq' : A * A + B * B + C * C + D * D =
      (4 * (Fintype.card ι : R)) • (1 : Matrix ι ι R) := by
    simpa only [pow_two, Nat.cast_mul, Nat.cast_ofNat] using hsq
  have hdiag : ∀ a : Fin 4,
      ∑ c : Fin 4, williamsonBlock A B C D a c * williamsonBlock A B C D a c =
        (4 * (Fintype.card ι : R)) • (1 : Matrix ι ι R) := by
    intro a
    suffices h : ∑ c : Fin 4, williamsonBlock A B C D a c * williamsonBlock A B C D a c =
        A * A + B * B + C * C + D * D by
      rw [h, hsq']
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp <;> abel
  have hdiagCol : ∀ a : Fin 4,
      ∑ c : Fin 4, williamsonBlock A B C D c a * williamsonBlock A B C D c a =
        (4 * (Fintype.card ι : R)) • (1 : Matrix ι ι R) := by
    intro a
    suffices h : ∑ c : Fin 4, williamsonBlock A B C D c a * williamsonBlock A B C D c a =
        A * A + B * B + C * C + D * D by
      rw [h, hsq']
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp <;> abel
  have hmul : williamsonArray A B C D * (williamsonArray A B C D)ᴴ =
      (Fintype.card (Fin 4 × ι) : R) • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) R) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, williamsonArray_apply,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    have hblockMat : ∑ c : Fin 4, williamsonBlock A B C D a c *
        williamsonBlock A B C D b c =
        if a = b then (4 * (Fintype.card ι : R)) • (1 : Matrix ι ι R) else 0 := by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; exact hdiag a
      · simp only [hab, ↓reduceIte]
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 1 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 1 c =
              -(A * B) + B * A + C * D - D * C by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 2 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 2 c =
              -(A * C) - B * D + C * A + D * B by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 3 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 0 c * williamsonBlock A B C D 3 c =
              -(A * D) + B * C - C * B + D * A by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 0 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 0 c =
              -(B * A) + A * B + D * C - C * D by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 2 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 2 c =
              B * C - A * D + D * A - C * B by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 3 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 1 c * williamsonBlock A B C D 3 c =
              B * D + A * C - D * B - C * A by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 0 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 0 c =
              -(C * A) - D * B + A * C + B * D by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 1 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 1 c =
              C * B - D * A + A * D - B * C by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 3 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 2 c * williamsonBlock A B C D 3 c =
              C * D - D * C - A * B + B * A by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 0 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 0 c =
              -(D * A) + C * B - B * C + A * D by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 1 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 1 c =
              D * B + C * A - B * D - A * C by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 2 c = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D 3 c * williamsonBlock A B C D 2 c =
              D * C - C * D - B * A + A * B by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
    have hsum : (∑ c : Fin 4, ∑ k : ι, williamsonBlock A B C D a c i k *
        williamsonBlock A B C D b c j k) =
        (∑ c : Fin 4, williamsonBlock A B C D a c *
          williamsonBlock A B C D b c) i j := by
      simp only [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym := congr_fun (congr_fun (hsymBlock b c) k) j
      rw [Matrix.transpose_apply] at hsym
      rw [hsym]
    rw [hsum, hblockMat]
    by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]
  have htmul : (williamsonArray A B C D)ᴴ * williamsonArray A B C D =
      (Fintype.card (Fin 4 × ι) : R) • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) R) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, williamsonArray_apply,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    have hblockMat : ∑ c : Fin 4, williamsonBlock A B C D c a *
        williamsonBlock A B C D c b =
        if a = b then (4 * (Fintype.card ι : R)) • (1 : Matrix ι ι R) else 0 := by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; exact hdiagCol a
      · simp only [hab, ↓reduceIte]
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 1 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 1 =
              A * B - B * A + C * D - D * C by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 2 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 2 =
              A * C - B * D - C * A + D * B by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 3 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 0 * williamsonBlock A B C D c 3 =
              A * D + B * C - C * B - D * A by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 0 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 0 =
              B * A - A * B + D * C - C * D by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 2 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 2 =
              B * C + A * D - D * A - C * B by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 3 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 1 * williamsonBlock A B C D c 3 =
              B * D - A * C - D * B + C * A by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 0 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 0 =
              C * A - D * B - A * C + B * D by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 1 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 1 =
              C * B + D * A - A * D - B * C by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
        · change ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 3 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 2 * williamsonBlock A B C D c 3 =
              C * D - D * C + A * B - B * A by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 0 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 0 =
              D * A + C * B - B * C - A * D by rw [h, hAD, hBC]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 1 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 1 =
              D * B - C * A - B * D + A * C by rw [h, hAC, hBD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · change ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 2 = 0
          suffices h : ∑ c : Fin 4, williamsonBlock A B C D c 3 * williamsonBlock A B C D c 2 =
              D * C - C * D + B * A - A * B by rw [h, hAB, hCD]; abel
          rw [Fin.sum_univ_four]; simp; abel
        · exact absurd rfl hab
    have hsum : (∑ c : Fin 4, ∑ k : ι, williamsonBlock A B C D c a k i *
        williamsonBlock A B C D c b k j) =
        (∑ c : Fin 4, williamsonBlock A B C D c a *
          williamsonBlock A B C D c b) i j := by
      simp only [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym := congr_fun (congr_fun (hsymBlock c a) i) k
      rw [Matrix.transpose_apply] at hsym
      rw [hsym]
    rw [hsum, hblockMat]
    by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]
  exact ⟨hmem, hmul, htmul⟩

/-- **Williamson's theorem (1944)**: over an additive abelian group index `ι` and a commutative
ring `R` with trivial star involution, `Matrix.williamsonArray A B C D` is a Hadamard matrix
whenever `A, B, C, D` are Williamson matrices. -/
theorem IsWilliamson.isHadamard_williamsonArray [Fintype ι] [DecidableEq ι] [AddCommGroup ι]
    [CommRing R] [StarRing R] [TrivialStar R] {A B C D : Matrix ι ι R}
    (h : IsWilliamson A B C D) : (williamsonArray A B C D).IsHadamard := by
  rcases h with ⟨hAs, hBs, hCs, hDs, hAc, hBc, hCc, hDc, hAe, hBe, hCe, hDe, hsq⟩
  exact williamsonArray_isHadamard_of_comm hAs hBs hCs hDs hAe hBe hCe hDe
    (hAc.mul_comm hBc) (hAc.mul_comm hCc) (hAc.mul_comm hDc)
    (hBc.mul_comm hCc) (hBc.mul_comm hDc) (hCc.mul_comm hDc) hsq

/-- **Williamson's theorem (1944)** for `Fin n`-indexed matrices (`n : ℕ`, including `n = 0`):
`Matrix.williamsonArray A B C D` is a Hadamard matrix whenever `A, B, C, D` are Williamson
matrices. -/
theorem IsWilliamson.isHadamard_williamsonArray_fin {n : ℕ}
    [CommRing R] [StarRing R] [TrivialStar R] {A B C D : Matrix (Fin n) (Fin n) R}
    (h : IsWilliamson A B C D) : (williamsonArray A B C D).IsHadamard := by
  rcases h with ⟨hAs, hBs, hCs, hDs, hAc, hBc, hCc, hDc, hAe, hBe, hCe, hDe, hsq⟩
  exact williamsonArray_isHadamard_of_comm hAs hBs hCs hDs hAe hBe hCe hDe
    (Fin.isCirculant_mul_comm hAc hBc) (Fin.isCirculant_mul_comm hAc hCc)
    (Fin.isCirculant_mul_comm hAc hDc) (Fin.isCirculant_mul_comm hBc hCc)
    (Fin.isCirculant_mul_comm hBc hDc) (Fin.isCirculant_mul_comm hCc hDc) hsq

/-- Reindexed `Fin (4 * n) × Fin (4 * n)` Hadamard matrix `Matrix.williamsonMatrix A B C D` from a
Williamson quadruple of order `n`. -/
theorem IsWilliamson.isHadamard_williamsonMatrix {n : ℕ}
    [CommRing R] [StarRing R] [TrivialStar R] {A B C D : Matrix (Fin n) (Fin n) R}
    (h : IsWilliamson A B C D) : (williamsonMatrix A B C D).IsHadamard :=
  h.isHadamard_williamsonArray_fin.reindex finProdFinEquiv finProdFinEquiv

/-- Any integral Williamson quadruple of order `n` produces an integral Hadamard matrix of order
`4 * n` via `Matrix.IsWilliamsonType.isHadamard_williamsonMatrix`. -/
theorem IsWilliamson.exists_isHadamard_int {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (h : IsWilliamson A B C D) :
    ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard :=
  ⟨williamsonMatrix A B C D, h.fin_isWilliamsonType.isHadamard_williamsonMatrix⟩

/-- Any integral Williamson quadruple of order `n` produces a real Hadamard matrix of order
`4 * n`. -/
theorem IsWilliamson.exists_isHadamard_real {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (h : IsWilliamson A B C D) :
    ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, H.IsHadamard :=
  ⟨(williamsonMatrix A B C D).map (Int.cast : ℤ → ℝ),
    h.fin_isWilliamsonType.isHadamard_williamsonMatrix.map_intCast_real⟩

end WilliamsonPlugInBridges

end PaperLib.Matrix

/-! ### 2. Periodic Correlation, Sequence Bridges, and Williamson Sequences -/

namespace PaperLib.Combinatorics

open _root_.Combinatorics _root_.Matrix

section SequenceBridges

variable {n : ℕ} {R : Type*}

/-- Negation preserves sequence symmetry `Combinatorics.IsSymmetricSeq`. -/
theorem IsSymmetricSeq.neg [Neg R] {X : Fin n → R} (hX : IsSymmetricSeq X) :
    IsSymmetricSeq (-X) := fun k hk ↦ by
  simp [hX k hk]

/-- Index-level characterization of `Combinatorics.IsSymmetricSeq`: `X k = X (n - k)` for all
`1 ≤ k < n`. -/
theorem isSymmetricSeq_iff_sub {X : Fin n → R} :
    IsSymmetricSeq X ↔
      ∀ k : ℕ, ∀ (hk : 1 ≤ k) (hkn : k < n), X ⟨k, hkn⟩ = X ⟨n - k, by omega⟩ := by
  rw [isSymmetricSeq_iff_nat]
  constructor
  · intro h k hk hkn
    exact (h ⟨k, hkn⟩ (by dsimp only; omega)).symm
  · intro h k hk
    exact (h k.val hk k.isLt).symm

/-- A length-`n` sequence is symmetric if and only if its circulant matrix is symmetric. -/
theorem isSymmetricSeq_iff_circulant_isSymm {X : Fin n → R} :
    IsSymmetricSeq X ↔ (Matrix.circulant X).IsSymm :=
  isSymmetricSeq_iff_forall.trans _root_.Matrix.Fin.circulant_isSymm_iff.symm

/-- A sequence `X : Fin n → R` is binary (`±1`-valued) if and only if its circulant matrix is a
`±1`-matrix (`Matrix.IsPmOne`). -/
theorem isBinarySeq_iff_circulant [One R] [Neg R] {X : Fin n → R} :
    IsBinarySeq X ↔ (Matrix.circulant X).IsPmOne := by
  rw [isBinarySeq_iff, Matrix.isPmOne_iff]
  constructor
  · intro hX i j
    exact hX (i - j)
  · intro hM k
    have : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
    have hk := hM k 0
    simpa [Matrix.circulant_apply] using hk

end SequenceBridges

section PeriodicCorrelation

variable {n : ℕ} {R : Type*}

/-- **$\mathbb{N}$-shifted periodic cross-correlation function** of two length-`n` sequences
`X, Y : Fin n → R` at shift `s : ℕ`:
$$\mathrm{PCF}_{X,Y}(s) = \sum_{k=0}^{n-1} X_k \, Y_{(k + s) \bmod n}.$$
Requires no `Star` structure and handles `n = 0` directly; bridges to
`Combinatorics.periodicCrossCorr` under `[Star R] [TrivialStar R]`. -/
@[expose] def periodicCrossCorrNat [AddCommMonoid R] [Mul R] (X Y : Fin n → R) (s : ℕ) : R :=
  ∑ k : Fin n, X k * Y ⟨(k.val + s) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩

/-- Definitional equality for `PaperLib.Combinatorics.periodicCrossCorrNat`. -/
lemma periodicCrossCorrNat_def [AddCommMonoid R] [Mul R] (X Y : Fin n → R) (s : ℕ) :
    periodicCrossCorrNat X Y s =
      ∑ k : Fin n,
        X k * Y ⟨(k.val + s) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ :=
  rfl

/-- **$\mathbb{N}$-shifted periodic autocorrelation function** of a length-`n` sequence
`X : Fin n → R` at shift `s : ℕ`: $\mathrm{PAF}_X(s) = \mathrm{PCF}_{X,X}(s)$. -/
@[expose] def periodicAutoCorrNat [AddCommMonoid R] [Mul R] (X : Fin n → R) (s : ℕ) : R :=
  periodicCrossCorrNat X X s

/-- Definitional equality for `PaperLib.Combinatorics.periodicAutoCorrNat`. -/
lemma periodicAutoCorrNat_def [AddCommMonoid R] [Mul R] (X : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat X s = periodicCrossCorrNat X X s :=
  rfl

/-- Bridge from `Combinatorics.periodicCrossCorrNat` at `s.val` to
`Combinatorics.periodicCrossCorr` under `[Star R] [TrivialStar R]`. -/
theorem periodicCrossCorrNat_eq_periodicCrossCorr [Semiring R] [Star R] [TrivialStar R]
    (X Y : Fin n → R) (s : Fin n) :
    periodicCrossCorrNat X Y s.val = periodicCrossCorr X Y s := by
  simp only [periodicCrossCorrNat_def, periodicCrossCorr_def, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (⟨(k.val + s.val) % n,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ : Fin n) = k + s :=
    Fin.ext rfl
  rw [hk]

/-- Bridge from `Combinatorics.periodicAutoCorrNat` at `s.val` to
`Combinatorics.periodicAutocorr` under `[Star R] [TrivialStar R]`. -/
theorem periodicAutoCorrNat_eq_periodicAutocorr [Semiring R] [Star R] [TrivialStar R]
    (X : Fin n → R) (s : Fin n) :
    periodicAutoCorrNat X s.val = periodicAutocorr X s :=
  periodicCrossCorrNat_eq_periodicCrossCorr X X s

/-- Periodic cross-correlation depends on the shift `s` only modulo `n`. -/
@[simp]
theorem periodicCrossCorrNat_mod [AddCommMonoid R] [Mul R] (X Y : Fin n → R) (s : ℕ) :
    periodicCrossCorrNat X Y (s % n) = periodicCrossCorrNat X Y s := by
  simp only [periodicCrossCorrNat_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ext
  simp [Nat.add_mod]

/-- Periodic autocorrelation depends on the shift `s` only modulo `n`. -/
@[simp]
theorem periodicAutoCorrNat_mod [AddCommMonoid R] [Mul R] (X : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat X (s % n) = periodicAutoCorrNat X s :=
  periodicCrossCorrNat_mod X X s

/-- Under `[NeZero n]`, `Combinatorics.periodicCrossCorrNat X Y s` coincides with
`Combinatorics.periodicCrossCorr X Y (Fin.ofNat n s)` under `[Star R] [TrivialStar R]`. -/
theorem periodicCrossCorrNat_eq_periodicCrossCorr_ofNat [NeZero n]
    [Semiring R] [Star R] [TrivialStar R] (X Y : Fin n → R) (s : ℕ) :
    periodicCrossCorrNat X Y s = periodicCrossCorr X Y (Fin.ofNat n s) := by
  rw [← periodicCrossCorrNat_eq_periodicCrossCorr X Y (Fin.ofNat n s),
    Fin.val_ofNat, periodicCrossCorrNat_mod]

/-- Under `[NeZero n]`, `Combinatorics.periodicAutoCorrNat X s` coincides with
`Combinatorics.periodicAutocorr X (Fin.ofNat n s)` under `[Star R] [TrivialStar R]`. -/
theorem periodicAutoCorrNat_eq_periodicAutocorr_ofNat [NeZero n]
    [Semiring R] [Star R] [TrivialStar R] (X : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat X s = periodicAutocorr X (Fin.ofNat n s) :=
  periodicCrossCorrNat_eq_periodicCrossCorr_ofNat X X s

/-- Negating the first argument negates `Combinatorics.periodicCrossCorrNat`. -/
@[simp]
theorem periodicCrossCorrNat_neg_left [Ring R] (X Y : Fin n → R) (s : ℕ) :
    periodicCrossCorrNat (-X) Y s = -periodicCrossCorrNat X Y s := by
  simp [periodicCrossCorrNat_def, neg_mul, Finset.sum_neg_distrib]

/-- Negating the second argument negates `Combinatorics.periodicCrossCorrNat`. -/
@[simp]
theorem periodicCrossCorrNat_neg_right [Ring R] (X Y : Fin n → R) (s : ℕ) :
    periodicCrossCorrNat X (-Y) s = -periodicCrossCorrNat X Y s := by
  simp [periodicCrossCorrNat_def, mul_neg, Finset.sum_neg_distrib]

/-- Negating a sequence preserves its periodic autocorrelation. -/
@[simp]
theorem periodicAutoCorrNat_neg [Ring R] (X : Fin n → R) (s : ℕ) :
    periodicAutoCorrNat (-X) s = periodicAutoCorrNat X s := by
  simp [periodicAutoCorrNat_def]

/-- Complementary shift identity: for `s ≤ n`,
$\mathrm{PCF}_{X,Y}(n - s) = \mathrm{PCF}_{Y,X}(s)$. -/
theorem periodicCrossCorrNat_sub_eq [CommSemiring R] (X Y : Fin n → R) {s : ℕ} (hs : s ≤ n) :
    periodicCrossCorrNat X Y (n - s) = periodicCrossCorrNat Y X s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [periodicCrossCorrNat_def]
  · simp only [periodicCrossCorrNat_def]
    let e : Fin n ≃ Fin n :=
      { toFun := fun k ↦ ⟨(k.val + (n - s)) % n, Nat.mod_lt _ hn⟩
        invFun := fun j ↦ ⟨(j.val + s) % n, Nat.mod_lt _ hn⟩
        left_inv := fun k ↦ by
          ext
          dsimp only
          calc
            ((k.val + (n - s)) % n + s) % n
                = (k.val + (n - s) + s) % n := Nat.mod_add_mod _ _ _
            _ = (k.val + n) % n := by congr 1; omega
            _ = k.val % n := Nat.add_mod_right _ _
            _ = k.val := Nat.mod_eq_of_lt k.isLt
        right_inv := fun j ↦ by
          ext
          dsimp only
          calc
            ((j.val + s) % n + (n - s)) % n
                = (j.val + s + (n - s)) % n := Nat.mod_add_mod _ _ _
            _ = (j.val + n) % n := by congr 1; omega
            _ = j.val % n := Nat.add_mod_right _ _
            _ = j.val := Nat.mod_eq_of_lt j.isLt }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    have hk : e.symm (e k) = k := e.left_inv k
    have hidx : ⟨((e k).val + s) % n,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (e k).isLt)⟩ = k := by
      simpa [e] using hk
    rw [hidx, mul_comm]
    rfl

/-- Symmetry of periodic autocorrelation under complementation modulo `n`: for `s ≤ n`,
$\mathrm{PAF}_X(n - s) = \mathrm{PAF}_X(s)$. -/
theorem periodicAutoCorrNat_sub_eq [CommSemiring R] (X : Fin n → R) {s : ℕ} (hs : s ≤ n) :
    periodicAutoCorrNat X (n - s) = periodicAutoCorrNat X s :=
  periodicCrossCorrNat_sub_eq X X hs

/-- At shift `s = 0`, the periodic autocorrelation of any binary sequence of length `n` equals
`(n : R)`. -/
theorem IsBinarySeq.periodicAutoCorrNat_zero [Ring R] {X : Fin n → R} (hX : IsBinarySeq X) :
    periodicAutoCorrNat X 0 = (n : R) := by
  simp only [periodicAutoCorrNat_def, periodicCrossCorrNat_def, add_zero]
  have hmod : ∀ k : Fin n,
      (⟨k.val % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ : Fin n) = k :=
    fun k ↦ Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [hmod, hX.mul_self_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Four length-`n` sequences `A, B, C, D : Fin n → R` are **Williamson sequences** if each is
binary (`Combinatorics.IsBinarySeq`) and symmetric (`Combinatorics.IsSymmetricSeq`), and their
periodic autocorrelations sum to `0` at all shifts `1 ≤ s ≤ n / 2`. -/
@[expose] def IsWilliamsonSeq [AddCommMonoid R] [Mul R] [One R] [Neg R]
    (A B C D : Fin n → R) : Prop :=
  IsBinarySeq A ∧ IsBinarySeq B ∧ IsBinarySeq C ∧ IsBinarySeq D ∧
    IsSymmetricSeq A ∧ IsSymmetricSeq B ∧ IsSymmetricSeq C ∧ IsSymmetricSeq D ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ n / 2 →
      periodicAutoCorrNat A s + periodicAutoCorrNat B s +
        periodicAutoCorrNat C s + periodicAutoCorrNat D s = 0

/-- Definitional equality for `PaperLib.Combinatorics.IsWilliamsonSeq`. -/
lemma isWilliamsonSeq_def [AddCommMonoid R] [Mul R] [One R] [Neg R]
    (A B C D : Fin n → R) :
    IsWilliamsonSeq A B C D =
      (IsBinarySeq A ∧ IsBinarySeq B ∧ IsBinarySeq C ∧ IsBinarySeq D ∧
        IsSymmetricSeq A ∧ IsSymmetricSeq B ∧ IsSymmetricSeq C ∧ IsSymmetricSeq D ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ n / 2 →
          periodicAutoCorrNat A s + periodicAutoCorrNat B s +
            periodicAutoCorrNat C s + periodicAutoCorrNat D s = 0) :=
  rfl

/-- Unfolding characterization of `PaperLib.Combinatorics.IsWilliamsonSeq`. -/
@[grind =]
theorem isWilliamsonSeq_iff [AddCommMonoid R] [Mul R] [One R] [Neg R]
    {A B C D : Fin n → R} :
    IsWilliamsonSeq A B C D ↔
      IsBinarySeq A ∧ IsBinarySeq B ∧ IsBinarySeq C ∧ IsBinarySeq D ∧
        IsSymmetricSeq A ∧ IsSymmetricSeq B ∧ IsSymmetricSeq C ∧ IsSymmetricSeq D ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ n / 2 →
          periodicAutoCorrNat A s + periodicAutoCorrNat B s +
            periodicAutoCorrNat C s + periodicAutoCorrNat D s = 0 :=
  Iff.rfl

/-- For Williamson sequences of length `n`, the autocorrelation sum vanishes at every shift
`1 ≤ s < n`. -/
theorem IsWilliamsonSeq.periodicAutoCorrNat_sum_eq_zero_of_lt [CommSemiring R] [Neg R]
    {A B C D : Fin n → R} (h : IsWilliamsonSeq A B C D) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    periodicAutoCorrNat A s + periodicAutoCorrNat B s +
      periodicAutoCorrNat C s + periodicAutoCorrNat D s = 0 := by
  by_cases hhalf : s ≤ n / 2
  · exact h.2.2.2.2.2.2.2.2 s hs1 hhalf
  · have hsub1 : 1 ≤ n - s := by omega
    have hsub2 : n - s ≤ n / 2 := by omega
    rw [← periodicAutoCorrNat_sub_eq A hsn.le, ← periodicAutoCorrNat_sub_eq B hsn.le,
      ← periodicAutoCorrNat_sub_eq C hsn.le, ← periodicAutoCorrNat_sub_eq D hsn.le]
    exact h.2.2.2.2.2.2.2.2 (n - s) hsub1 hsub2

/-- Characterization of `PaperLib.Combinatorics.IsWilliamsonSeq` in terms of
`Combinatorics.periodicAutocorr` at all nonzero `Fin n` lags under
`[CommSemiring R] [Star R] [TrivialStar R] [Neg R]`. -/
theorem isWilliamsonSeq_iff_periodicAutocorr [CommSemiring R] [Star R] [TrivialStar R] [Neg R]
    {A B C D : Fin n → R} :
    IsWilliamsonSeq A B C D ↔
      IsBinarySeq A ∧ IsBinarySeq B ∧ IsBinarySeq C ∧ IsBinarySeq D ∧
        IsSymmetricSeq A ∧ IsSymmetricSeq B ∧ IsSymmetricSeq C ∧ IsSymmetricSeq D ∧
        ∀ s : Fin n, s.val ≠ 0 →
          periodicAutocorr A s + periodicAutocorr B s +
            periodicAutocorr C s + periodicAutocorr D s = 0 := by
  rw [isWilliamsonSeq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
    refine ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, fun s hs0 ↦ ?_⟩
    have hW : IsWilliamsonSeq A B C D :=
      ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
    rw [← periodicAutoCorrNat_eq_periodicAutocorr A s,
      ← periodicAutoCorrNat_eq_periodicAutocorr B s,
      ← periodicAutoCorrNat_eq_periodicAutocorr C s,
      ← periodicAutoCorrNat_eq_periodicAutocorr D s]
    exact hW.periodicAutoCorrNat_sum_eq_zero_of_lt (Nat.pos_of_ne_zero hs0) s.isLt
  · rintro ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
    refine ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, fun s hs1 hshalf ↦ ?_⟩
    have hsn : s < n := by omega
    let u : Fin n := ⟨s, hsn⟩
    have hu0 : u.val ≠ 0 := by dsimp [u]; omega
    have h0 := hpaf u hu0
    rw [← periodicAutoCorrNat_eq_periodicAutocorr A u,
      ← periodicAutoCorrNat_eq_periodicAutocorr B u,
      ← periodicAutoCorrNat_eq_periodicAutocorr C u,
      ← periodicAutoCorrNat_eq_periodicAutocorr D u] at h0
    exact h0

/-- Every Williamson sequence quadruple over a commutative `StarRing` forms an amicable set
(`Combinatorics.IsAmicableSet`). -/
theorem IsWilliamsonSeq.isAmicableSet [CommRing R] [StarRing R]
    {A B C D : Fin n → R} (h : IsWilliamsonSeq A B C D) :
    IsAmicableSet A B C D :=
  isAmicableSet_of_isSymmetricSeq h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1

/-- Ring homomorphisms transport Williamson sequences. -/
theorem IsWilliamsonSeq.map {S : Type*} [Ring R] [Ring S] {A B C D : Fin n → R}
    (h : IsWilliamsonSeq A B C D) (f : R →+* S) :
    IsWilliamsonSeq (f ∘ A) (f ∘ B) (f ∘ C) (f ∘ D) := by
  rcases h with ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
  refine ⟨fun k ↦ (hAe k).imp (fun hk ↦ by simp [hk]) (fun hk ↦ by simp [hk]),
    fun k ↦ (hBe k).imp (fun hk ↦ by simp [hk]) (fun hk ↦ by simp [hk]),
    fun k ↦ (hCe k).imp (fun hk ↦ by simp [hk]) (fun hk ↦ by simp [hk]),
    fun k ↦ (hDe k).imp (fun hk ↦ by simp [hk]) (fun hk ↦ by simp [hk]),
    fun k hk ↦ by simp [hAs k hk], fun k hk ↦ by simp [hBs k hk],
    fun k hk ↦ by simp [hCs k hk], fun k hk ↦ by simp [hDs k hk], ?_⟩
  intro s hs1 hsn
  have h0 := congrArg f (hpaf s hs1 hsn)
  simpa [periodicAutoCorrNat_def, periodicCrossCorrNat_def, map_sum, map_add, map_mul] using h0

end PeriodicCorrelation

end PaperLib.Combinatorics

/-! ### 3. Circulant Matrix–Sequence Equivalence and Concrete Witnesses -/

namespace PaperLib

section CirculantEquivalence

open _root_.Combinatorics _root_.Matrix PaperLib.Combinatorics

variable {n : ℕ} {R : Type*}

/-- For a symmetric sequence `X : Fin n → R`, the `(i, j)` entry of `(Matrix.circulant X) ^ 2`
equals `PaperLib.Combinatorics.periodicAutoCorrNat X (i - j).val`. -/
theorem Matrix.circulant_sq_apply_of_isSymmetricSeq [CommSemiring R] {X : Fin n → R}
    (hX : IsSymmetricSeq X) (i j : Fin n) :
    ((_root_.Matrix.circulant X) ^ 2) i j = periodicAutoCorrNat X (i - j).val := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have : NeZero n := ⟨hn.ne'⟩
  rw [pow_two, _root_.Matrix.mul_apply, periodicAutoCorrNat_def, periodicCrossCorrNat_def]
  let e : Fin n ≃ Fin n :=
    { toFun := fun k ↦ k - i
      invFun := fun u ↦ u + i
      left_inv := fun k ↦ sub_add_cancel k i
      right_inv := fun u ↦ add_sub_cancel_right u i }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have h1 : _root_.Matrix.circulant X i k = X (k - i) := by
    rw [_root_.Matrix.circulant_apply, ← hX.apply_neg (i - k), neg_sub]
  have h2 : _root_.Matrix.circulant X k j =
      X ⟨((k - i).val + (i - j).val) % n,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (k - i).isLt)⟩ := by
    rw [_root_.Matrix.circulant_apply]
    congr 1
    ext
    have hki : (k - i : Fin n) + (i - j : Fin n) = k - j := by abel
    rw [← hki, Fin.val_add]
  rw [h1, h2]
  rfl

/-- **Circulant matrix–sequence equivalence** (Bright 2017, §3.1.1): four sequences
`A, B, C, D : Fin n → R` over a commutative ring are Williamson sequences if and only if their
circulant matrices `Matrix.circulant A, ..., Matrix.circulant D` are Williamson matrices. -/
theorem Matrix.isWilliamson_circulant_iff [CommRing R] {A B C D : Fin n → R} :
    Matrix.IsWilliamson (_root_.Matrix.circulant A) (_root_.Matrix.circulant B)
      (_root_.Matrix.circulant C) (_root_.Matrix.circulant D) ↔ IsWilliamsonSeq A B C D := by
  rw [Matrix.isWilliamson_iff, isWilliamsonSeq_iff]
  constructor
  · rintro ⟨hAs, hBs, hCs, hDs, _, _, _, _, hAe, hBe, hCe, hDe, hsq⟩
    have hAs' : IsSymmetricSeq A := isSymmetricSeq_iff_circulant_isSymm.mpr hAs
    have hBs' : IsSymmetricSeq B := isSymmetricSeq_iff_circulant_isSymm.mpr hBs
    have hCs' : IsSymmetricSeq C := isSymmetricSeq_iff_circulant_isSymm.mpr hCs
    have hDs' : IsSymmetricSeq D := isSymmetricSeq_iff_circulant_isSymm.mpr hDs
    refine ⟨isBinarySeq_iff_circulant.mpr hAe, isBinarySeq_iff_circulant.mpr hBe,
      isBinarySeq_iff_circulant.mpr hCe, isBinarySeq_iff_circulant.mpr hDe,
      hAs', hBs', hCs', hDs', ?_⟩
    intro s hs1 hshalf
    have hsn : s < n := by omega
    have : NeZero n := ⟨by omega⟩
    let i : Fin n := ⟨s, hsn⟩
    have hij : i ≠ (0 : Fin n) := Fin.ne_of_val_ne (by simp [i]; omega)
    have hentry := congr_fun (congr_fun hsq i) 0
    simp only [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply, hij,
      ↓reduceIte, smul_zero] at hentry
    rw [Matrix.circulant_sq_apply_of_isSymmetricSeq hAs',
      Matrix.circulant_sq_apply_of_isSymmetricSeq hBs',
      Matrix.circulant_sq_apply_of_isSymmetricSeq hCs',
      Matrix.circulant_sq_apply_of_isSymmetricSeq hDs'] at hentry
    simpa [i] using hentry
  · rintro ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
    have hW : IsWilliamsonSeq A B C D :=
      ⟨hAe, hBe, hCe, hDe, hAs, hBs, hCs, hDs, hpaf⟩
    refine ⟨isSymmetricSeq_iff_circulant_isSymm.mp hAs,
      isSymmetricSeq_iff_circulant_isSymm.mp hBs,
      isSymmetricSeq_iff_circulant_isSymm.mp hCs,
      isSymmetricSeq_iff_circulant_isSymm.mp hDs,
      Matrix.circulant_isCirculant A, Matrix.circulant_isCirculant B,
      Matrix.circulant_isCirculant C, Matrix.circulant_isCirculant D,
      isBinarySeq_iff_circulant.mp hAe, isBinarySeq_iff_circulant.mp hBe,
      isBinarySeq_iff_circulant.mp hCe, isBinarySeq_iff_circulant.mp hDe, ?_⟩
    ext i j
    have : NeZero n := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'⟩
    simp only [_root_.Matrix.add_apply, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
      smul_eq_mul, Matrix.circulant_sq_apply_of_isSymmetricSeq hAs,
      Matrix.circulant_sq_apply_of_isSymmetricSeq hBs,
      Matrix.circulant_sq_apply_of_isSymmetricSeq hCs,
      Matrix.circulant_sq_apply_of_isSymmetricSeq hDs]
    by_cases hij : i = j
    · subst hij
      rw [sub_self, Fin.val_zero, IsBinarySeq.periodicAutoCorrNat_zero hAe,
        IsBinarySeq.periodicAutoCorrNat_zero hBe, IsBinarySeq.periodicAutoCorrNat_zero hCe,
        IsBinarySeq.periodicAutoCorrNat_zero hDe]
      simp only [↓reduceIte, mul_one, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have h1 : 1 ≤ (i - j).val := Nat.pos_of_ne_zero fun h ↦ by
        apply hij
        exact sub_eq_zero.mp (Fin.ext (by simpa using h))
      simp only [hij, ↓reduceIte, mul_zero]
      exact hW.periodicAutoCorrNat_sum_eq_zero_of_lt h1 (i - j).isLt

namespace Combinatorics

/-- Circulant matrices generated by Williamson sequences are Williamson matrices. -/
theorem IsWilliamsonSeq.isWilliamson_circulant [CommRing R] {A B C D : Fin n → R}
    (h : IsWilliamsonSeq A B C D) :
    Matrix.IsWilliamson (_root_.Matrix.circulant A) (_root_.Matrix.circulant B)
      (_root_.Matrix.circulant C) (_root_.Matrix.circulant D) :=
  Matrix.isWilliamson_circulant_iff.mpr h

/-- Circulant matrices generated by integral Williamson sequences form a Williamson-type
quadruple (`Matrix.IsWilliamsonType`). -/
theorem IsWilliamsonSeq.isWilliamsonType_circulant {A B C D : Fin n → ℤ}
    (h : IsWilliamsonSeq A B C D) :
    _root_.Matrix.IsWilliamsonType (_root_.Matrix.circulant A) (_root_.Matrix.circulant B)
      (_root_.Matrix.circulant C) (_root_.Matrix.circulant D) :=
  h.isWilliamson_circulant.fin_isWilliamsonType

/-- Circulant Williamson matrices yield a Hadamard matrix directly from Williamson sequences. -/
theorem IsWilliamsonSeq.isHadamard_williamsonMatrix
    [CommRing R] [StarRing R] [TrivialStar R] {A B C D : Fin n → R} (h : IsWilliamsonSeq A B C D) :
    (_root_.Matrix.williamsonMatrix (_root_.Matrix.circulant A) (_root_.Matrix.circulant B)
      (_root_.Matrix.circulant C) (_root_.Matrix.circulant D)).IsHadamard :=
  h.isWilliamson_circulant.isHadamard_williamsonMatrix

/-- Every integral Williamson sequence quadruple of length `n` yields an integral Hadamard matrix of
order `4 * n`. -/
theorem IsWilliamsonSeq.exists_isHadamard_int {A B C D : Fin n → ℤ} (h : IsWilliamsonSeq A B C D) :
    ∃ H : _root_.Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard :=
  h.isWilliamson_circulant.exists_isHadamard_int

/-- Every integral Williamson sequence quadruple of length `n` yields a real Hadamard matrix of
order `4 * n`. -/
theorem IsWilliamsonSeq.exists_isHadamard_real {A B C D : Fin n → ℤ} (h : IsWilliamsonSeq A B C D) :
    ∃ H : _root_.Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, H.IsHadamard :=
  h.isWilliamson_circulant.exists_isHadamard_real

end Combinatorics

end CirculantEquivalence

/-! ### 4. Concrete Witnesses and Non-Examples -/

section Witnesses

/-- Non-trivial order-`3` circulant Williamson quadruple over `ℤ`, bridging directly to
`Matrix.williamsonThreeDiagMatrix` and `Matrix.isWilliamsonType_fin_three`. -/
theorem Matrix.isWilliamson_fin_three_circulant :
    Matrix.IsWilliamson
      (_root_.Matrix.circulant (![1, 1, 1] : Fin 3 → ℤ))
      (_root_.Matrix.circulant (![1, -1, -1] : Fin 3 → ℤ))
      (_root_.Matrix.circulant (![1, -1, -1] : Fin 3 → ℤ))
      (_root_.Matrix.circulant (![1, -1, -1] : Fin 3 → ℤ)) := by
  have h1 : _root_.Matrix.circulant (![1, 1, 1] : Fin 3 → ℤ) = _root_.Matrix.of fun _ _ ↦ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : _root_.Matrix.circulant (![1, -1, -1] : Fin 3 → ℤ) =
      _root_.Matrix.williamsonThreeDiagMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT := _root_.Matrix.isWilliamsonType_fin_three
  refine ⟨?_, ?_, ?_, ?_,
    Matrix.circulant_isCirculant _, Matrix.circulant_isCirculant _,
    Matrix.circulant_isCirculant _, Matrix.circulant_isCirculant _,
    h1 ▸ hT.isPmOne_A, h2 ▸ hT.isPmOne_B, h2 ▸ hT.isPmOne_C, h2 ▸ hT.isPmOne_D, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [h1, h2]
    have hs1 : (_root_.Matrix.of fun _ _ : Fin 3 ↦ (1 : ℤ)).IsSymm := by ext i j; rfl
    have hs2 : _root_.Matrix.williamsonThreeDiagMatrix.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hgram := hT.gram_sum
    rw [hs1.eq, hs2.eq] at hgram
    simpa [pow_two] using hgram

namespace Combinatorics

open _root_.Combinatorics

private theorem isWilliamsonSeq_fin_one_witness :
    IsWilliamsonSeq (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (1 : ℤ))
      (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro s hs1 hsn
  omega

private theorem isWilliamsonSeq_fin_three_witness :
    IsWilliamsonSeq (![1, 1, 1] : Fin 3 → ℤ) ![1, -1, -1] ![1, -1, -1] ![1, -1, -1] :=
  Matrix.isWilliamson_circulant_iff.mp Matrix.isWilliamson_fin_three_circulant

private theorem not_isSymmetricSeq_fin_three_witness :
    ¬ IsSymmetricSeq (![1, -1, 1] : Fin 3 → ℤ) := by
  intro h
  have h1 := h.apply_neg 1
  simp at h1

/-- Negative correlation witness: four all-ones sequences of length `3` are not Williamson
sequences. -/
theorem not_isWilliamsonSeq_all_ones_fin_three :
    ¬ IsWilliamsonSeq (fun _ : Fin 3 ↦ (1 : ℤ)) (fun _ : Fin 3 ↦ (1 : ℤ))
      (fun _ : Fin 3 ↦ (1 : ℤ)) (fun _ : Fin 3 ↦ (1 : ℤ)) := by
  intro h
  have hs := h.2.2.2.2.2.2.2.2 1 (by omega) (by omega)
  simp [periodicAutoCorrNat_def, periodicCrossCorrNat_def] at hs

end Combinatorics

end Witnesses

end PaperLib
