module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Enumeration of Matrices of Fixed Rank over a Finite Field

This module defines the finset `Matrix.rankFinset m n F k` of `m × n` matrices of rank `k` over
a finite field `F` and establishes the exact rank enumeration formulas for arbitrary finite index
types `m`, `n` and arbitrary `k : ℕ` (including `k = 0` and `k > min |m| |n|`).

The main proof pairs each exact-rank factorization `A = L * R` (`L : Matrix m (Fin k) F`,
`R : Matrix (Fin k) n F`) with the change-of-basis group `GL (Fin k) F` acting via
`(A, g) ↦ (L_A * g, g⁻¹ * R_A)`, giving a bijection onto pairs `(B, C)` of matrices with linearly
independent columns and linearly independent rows, whose cardinalities are given by
`card_linearIndependent`.

## Main declarations

- `Matrix.rankFinset`, `Matrix.rankFinset_def`, `Matrix.mem_rankFinset`,
  `Matrix.coe_rankFinset`, `Matrix.rankFinset_eq_empty_of_card_height_lt`,
  `Matrix.rankFinset_eq_empty_of_card_width_lt`, `Matrix.rankFinset_eq_empty_of_lt`,
  `Matrix.rankFinset_zero`, `Matrix.card_rankFinset_zero`, `Matrix.card_rankFinset_transpose`,
  `Matrix.sum_card_rankFinset`: the finset of `m × n` matrices of rank `k` over a finite field,
  boundary characterizations, transpose invariance, and total-space partition identity.
- `Matrix.card_rankFinset_mul_card_GL`: exact natural-number product identity
  `(rankFinset m n F k).card * Nat.card (GL (Fin k) F) = (∏ j : Fin k, (q ^ |m| - q ^ j)) *
  (∏ j : Fin k, (q ^ |n| - q ^ j))`, valid for all `k : ℕ`.
- `Matrix.card_rankFinset_eq_div_card_GL`, `Matrix.card_rankFinset_eq_prod_rat`: exact
  Migler--Morrison--Ogle rank enumeration formula in `ℕ` and `ℚ`, together with square
  (`Matrix.card_rankFinset_sq_eq_prod_rat`), `Fin` (`Matrix.card_rankFinset_fin_eq_prod_rat`,
  `Matrix.card_rankFinset_fin_rect_eq_prod_rat`), and rank-one
  (`Matrix.card_rankFinset_one_mul`, `Matrix.card_rankFinset_one_eq_rat`) specializations and
  nonemptiness criterion (`Matrix.rankFinset_nonempty_iff`, `Matrix.rankFinset_eq_empty_iff`).
- `Matrix.card_rankFinset_fin_two_zmod_two_zero`,
  `Matrix.card_rankFinset_fin_two_zmod_two_one`,
  `Matrix.card_rankFinset_fin_two_zmod_two_two`,
  `Matrix.card_rankFinset_fin_two_zmod_two_three`: concrete enumeration witnesses for `2 × 2`
  matrices over `ZMod 2`.

## References

* Dung Nguyen, Tung T. Nguyen, *On gcd-graphs over matrix rings*, arXiv:2606.00836 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: The Finset of Matrices of Fixed Rank -/

section RankFinset

variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F]

variable (m n F) in
/-- The finset of `m × n` matrices over a finite field `F` having rank equal to `k`. -/
noncomputable def rankFinset (k : ℕ) : Finset (Matrix m n F) := by
  classical
  exact Finset.univ.filter (fun A : Matrix m n F ↦ A.rank = k)

variable (m n F) in
/-- Definitional characterization of `Matrix.rankFinset` as a filtered `Finset.univ`. -/
theorem rankFinset_def [DecidableEq m] [DecidableEq n] (k : ℕ) :
    rankFinset m n F k = Finset.univ.filter (fun A : Matrix m n F ↦ A.rank = k) := by
  ext A
  simp [rankFinset]

/-- Membership in `Matrix.rankFinset m n F k` holds if and only if `A.rank = k`. -/
@[simp, grind =]
theorem mem_rankFinset (k : ℕ) (A : Matrix m n F) :
    A ∈ rankFinset m n F k ↔ A.rank = k := by
  classical
  simp [rankFinset]

/-- Coercion of `Matrix.rankFinset m n F k` to `Set (Matrix m n F)`. -/
@[simp]
theorem coe_rankFinset (k : ℕ) :
    (rankFinset m n F k : Set (Matrix m n F)) = {A : Matrix m n F | A.rank = k} := by
  ext A
  simp

/-- No `m × n` matrix has rank exceeding the row count `Fintype.card m`. -/
theorem rankFinset_eq_empty_of_card_height_lt {k : ℕ} (hk : Fintype.card m < k) :
    rankFinset m n F k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_rankFinset] at hA
  exact absurd (hA ▸ A.rank_le_card_height) (not_le_of_gt hk)

/-- No `m × n` matrix has rank exceeding the column count `Fintype.card n`. -/
theorem rankFinset_eq_empty_of_card_width_lt {k : ℕ} (hk : Fintype.card n < k) :
    rankFinset m n F k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_rankFinset] at hA
  exact absurd (hA ▸ A.rank_le_card_width) (not_le_of_gt hk)

/-- No `m × n` matrix has rank exceeding `min (Fintype.card m) (Fintype.card n)`. -/
theorem rankFinset_eq_empty_of_lt {k : ℕ} (hk : min (Fintype.card m) (Fintype.card n) < k) :
    rankFinset m n F k = ∅ := by
  rcases lt_or_ge (Fintype.card m) k with hm | hm
  · exact rankFinset_eq_empty_of_card_height_lt hm
  · exact rankFinset_eq_empty_of_card_width_lt (by omega)

/-- The rank-zero finset consists solely of the zero matrix. -/
@[simp]
theorem rankFinset_zero : rankFinset m n F 0 = {0} := by
  classical
  ext A
  simp only [mem_rankFinset, Finset.mem_singleton, Matrix.rank_eq_zero_iff]

/-- There is a unique `m × n` matrix of rank `0`, namely the zero matrix. -/
theorem card_rankFinset_zero : (rankFinset m n F 0).card = 1 := by
  simp

/-- Transposition induces a cardinality-preserving bijection between rank-`k` finsets. -/
theorem card_rankFinset_transpose (k : ℕ) :
    (rankFinset n m F k).card = (rankFinset m n F k).card := by
  refine Finset.card_bij (fun A _ ↦ Aᵀ) (fun A hA ↦ ?_)
    (fun _ _ _ _ h ↦ Matrix.transpose_injective h) (fun B hB ↦ ?_)
  · simpa using hA
  · exact ⟨Bᵀ, by simpa using hB, Matrix.transpose_transpose B⟩

/-- Summing `(rankFinset m n F k).card` over `0 ≤ k ≤ min |m| |n|` counts all `m × n` matrices. -/
theorem sum_card_rankFinset :
    ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
      (rankFinset m n F k).card =
      Fintype.card F ^ (Fintype.card m * Fintype.card n) := by
  classical
  have hpart :
      (Finset.univ : Finset (Matrix m n F)).card =
        ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
          ((Finset.univ : Finset (Matrix m n F)).filter (fun A ↦ A.rank = k)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun A _ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact le_min A.rank_le_card_height A.rank_le_card_width
  have hcongr :
      ∑ k ∈ Finset.range (min (Fintype.card m) (Fintype.card n) + 1),
        (rankFinset m n F k).card =
        (Finset.univ : Finset (Matrix m n F)).card := by
    symm
    refine hpart.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [rankFinset_def]
  rw [hcongr, Finset.card_univ, ← Nat.card_eq_fintype_card, card_matrix,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]

end RankFinset

/-! ### Section 2: Full-Rank Factorization Bijection and Product Formula -/

section RankEnumeration

private lemma rank_eq_card_iff_linearIndependent_col {m F : Type*} [Field F]
    {k : ℕ} (B : Matrix m (Fin k) F) :
    B.rank = k ↔ LinearIndependent F B.col := by
  simpa only [Fintype.card_fin] using
    (rank_eq_card_iff_mulVec_injective B).trans mulVec_injective_iff

private lemma rank_eq_card_iff_linearIndependent_row {n F : Type*} [Finite n] [Field F]
    {k : ℕ} (C : Matrix (Fin k) n F) :
    C.rank = k ↔ LinearIndependent F C.row := by
  let := Fintype.ofFinite n
  simpa only [Fintype.card_fin] using
    (rank_eq_card_iff_vecMul_injective C).trans vecMul_injective_iff

private noncomputable def equivColIndep (m F : Type*) [Field F] (k : ℕ) :
    { B : Matrix m (Fin k) F // B.rank = k } ≃
      { s : Fin k → (m → F) // LinearIndependent F s } where
  toFun B := ⟨B.val.col, (rank_eq_card_iff_linearIndependent_col B.val).mp B.property⟩
  invFun s :=
    ⟨(Matrix.of s.val)ᵀ, (rank_eq_card_iff_linearIndependent_col (Matrix.of s.val)ᵀ).mpr (by
      simpa using s.property)⟩
  left_inv B := by
    ext i j
    simp [Matrix.col_apply]
  right_inv s := by
    ext j i
    simp [Matrix.col_apply]

private noncomputable def equivRowIndep (n F : Type*) [Fintype n] [Field F] (k : ℕ) :
    { C : Matrix (Fin k) n F // C.rank = k } ≃
      { s : Fin k → (n → F) // LinearIndependent F s } where
  toFun C := ⟨C.val.row, (rank_eq_card_iff_linearIndependent_row C.val).mp C.property⟩
  invFun s :=
    ⟨Matrix.of s.val, (rank_eq_card_iff_linearIndependent_row (Matrix.of s.val)).mpr (by
      simpa using s.property)⟩
  left_inv C := by
    ext i j
    simp [Matrix.row_apply]
  right_inv s := by
    ext j i
    simp [Matrix.row_apply]

private noncomputable def rankFactorEquiv (m n F : Type*) [Fintype m] [Fintype n] [Field F]
    (k : ℕ) :
    { A : Matrix m n F // A.rank = k } × GL (Fin k) F ≃
      { B : Matrix m (Fin k) F // B.rank = k } × { C : Matrix (Fin k) n F // C.rank = k } :=
  let L0 : { A : Matrix m n F // A.rank = k } → Matrix m (Fin k) F := fun A ↦
    (A.val.exists_eq_mul_fin_rank.choose).submatrix id (finCongr A.property).symm
  let R0 : { A : Matrix m n F // A.rank = k } → Matrix (Fin k) n F := fun A ↦
    (A.val.exists_eq_mul_fin_rank.choose_spec.choose).submatrix (finCongr A.property).symm id
  have hLR0 : ∀ A : { A : Matrix m n F // A.rank = k }, A.val = L0 A * R0 A := fun A ↦ by
    have hspec := A.val.exists_eq_mul_fin_rank.choose_spec.choose_spec
    simpa [L0, R0, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] using hspec
  have hL0_rank : ∀ A : { A : Matrix m n F // A.rank = k }, (L0 A).rank = k := fun A ↦ by
    have hAcard : A.val.rank = Fintype.card (Fin k) := A.property.trans (Fintype.card_fin k).symm
    simpa [Fintype.card_fin] using rank_left_factor_eq hAcard (hLR0 A)
  have hR0_rank : ∀ A : { A : Matrix m n F // A.rank = k }, (R0 A).rank = k := fun A ↦ by
    have hAcard : A.valᵀ.rank = Fintype.card (Fin k) := by
      rw [Matrix.rank_transpose, A.property, Fintype.card_fin]
    have hT : A.valᵀ = (R0 A)ᵀ * (L0 A)ᵀ := by
      rw [← Matrix.transpose_mul, ← hLR0 A]
    have hRT := rank_left_factor_eq hAcard hT
    simpa [Matrix.rank_transpose, Fintype.card_fin] using hRT
  let toFun :
      { A : Matrix m n F // A.rank = k } × GL (Fin k) F →
        { B : Matrix m (Fin k) F // B.rank = k } × { C : Matrix (Fin k) n F // C.rank = k } :=
    fun ⟨A, g⟩ ↦
      (⟨L0 A * (g : Matrix (Fin k) (Fin k) F), by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units g), hL0_rank A]⟩,
       ⟨((g⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * R0 A, by
        rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units g⁻¹), hR0_rank A]⟩)
  Equiv.ofBijective toFun
    ⟨by
      rintro ⟨A₁, g₁⟩ ⟨A₂, g₂⟩ h
      have hB : L0 A₁ * (g₁ : Matrix (Fin k) (Fin k) F) =
          L0 A₂ * (g₂ : Matrix (Fin k) (Fin k) F) :=
        congrArg (fun p ↦ p.1.val) h
      have hC : ((g₁⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * R0 A₁ =
          ((g₂⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * R0 A₂ :=
        congrArg (fun p ↦ p.2.val) h
      have hAeq : A₁ = A₂ := by
        apply Subtype.ext
        calc
          A₁.val = L0 A₁ * R0 A₁ := hLR0 A₁
          _ = L0 A₁ * (((g₁ : Matrix (Fin k) (Fin k) F) *
                ((g₁⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F)) * R0 A₁) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
          _ = (L0 A₁ * (g₁ : Matrix (Fin k) (Fin k) F)) *
                (((g₁⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * R0 A₁) := by
              simp only [Matrix.mul_assoc]
          _ = (L0 A₂ * (g₂ : Matrix (Fin k) (Fin k) F)) *
                (((g₂⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F) * R0 A₂) := by
              rw [hB, hC]
          _ = L0 A₂ * (((g₂ : Matrix (Fin k) (Fin k) F) *
                ((g₂⁻¹ : GL (Fin k) F) : Matrix (Fin k) (Fin k) F)) * R0 A₂) := by
              simp only [Matrix.mul_assoc]
          _ = L0 A₂ * R0 A₂ := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
          _ = A₂.val := (hLR0 A₂).symm
      subst hAeq
      have hLinj : Function.Injective (L0 A₁).mulVec :=
        (rank_eq_card_iff_mulVec_injective (L0 A₁)).mp (by
          rw [hL0_rank A₁, Fintype.card_fin])
      have hg : g₁ = g₂ := Units.ext (mul_left_cancel_of_mulVec_injective hLinj hB)
      exact Prod.ext rfl hg,
    by
      rintro ⟨⟨B, hB⟩, ⟨C, hC⟩⟩
      have hBC : (B * C).rank = k := by
        rw [rank_mul_eq_right_of_rank_eq_card B C (by rw [hB, Fintype.card_fin]), hC]
      let A : { A : Matrix m n F // A.rank = k } := ⟨B * C, hBC⟩
      have hAcard : A.val.rank = Fintype.card (Fin k) := hBC.trans (Fintype.card_fin k).symm
      obtain ⟨g, hgB, hgC⟩ :=
        exists_unit_eq_mul_of_rank_factorization hAcard (hLR0 A) rfl
      refine ⟨(A, g), Prod.ext (Subtype.ext hgB.symm) (Subtype.ext hgC.symm)⟩⟩

variable {m n F : Type*} [Fintype m] [Fintype n] [Field F] [Fintype F]

/-- **Exact rank enumeration product identity.** For any finite index sets `m`, `n`, finite field
`F` with `q = Fintype.card F`, and any `k : ℕ`, the product of the number of `m × n` matrices of
rank `k` with `Nat.card (GL (Fin k) F)` equals `(∏ j : Fin k, (q ^ |m| - q ^ j)) *
(∏ j : Fin k, (q ^ |n| - q ^ j))`. -/
theorem card_rankFinset_mul_card_GL (k : ℕ) :
    (rankFinset m n F k).card * Nat.card (GL (Fin k) F) =
      (∏ j : Fin k, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ j.val)) *
        (∏ j : Fin k, (Fintype.card F ^ Fintype.card n - Fintype.card F ^ j.val)) := by
  classical
  rcases lt_or_ge (Fintype.card m) k with hm | hm
  · rw [rankFinset_eq_empty_of_card_height_lt hm, Finset.card_empty, zero_mul]
    symm
    refine mul_eq_zero_of_left ?_ _
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨Fintype.card m, hm⟩) ?_
    simp
  rcases lt_or_ge (Fintype.card n) k with hn | hn
  · rw [rankFinset_eq_empty_of_card_width_lt hn, Finset.card_empty, zero_mul]
    symm
    refine mul_eq_zero_of_right _ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨Fintype.card n, hn⟩) ?_
    simp
  have hrankCard :
      (rankFinset m n F k).card = Nat.card { A : Matrix m n F // A.rank = k } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← rankFinset_def]
  have hcolCard :
      Nat.card { B : Matrix m (Fin k) F // B.rank = k } =
        ∏ j : Fin k, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ j.val) := by
    rw [Nat.card_congr (equivColIndep m F k),
      card_linearIndependent (by rw [Module.finrank_fintype_fun_eq_card]; exact hm),
      Module.finrank_fintype_fun_eq_card]
  have hrowCard :
      Nat.card { C : Matrix (Fin k) n F // C.rank = k } =
        ∏ j : Fin k, (Fintype.card F ^ Fintype.card n - Fintype.card F ^ j.val) := by
    rw [Nat.card_congr (equivRowIndep n F k),
      card_linearIndependent (by rw [Module.finrank_fintype_fun_eq_card]; exact hn),
      Module.finrank_fintype_fun_eq_card]
  rw [hrankCard, ← Nat.card_prod, Nat.card_congr (rankFactorEquiv m n F k), Nat.card_prod,
    hcolCard, hrowCard]

/-- Exact natural-number rank enumeration quotient formula over a finite field. -/
theorem card_rankFinset_eq_div_card_GL (k : ℕ) :
    (rankFinset m n F k).card =
      ((∏ j : Fin k, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ j.val)) *
        (∏ j : Fin k, (Fintype.card F ^ Fintype.card n - Fintype.card F ^ j.val))) /
        Nat.card (GL (Fin k) F) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (card_rankFinset_mul_card_GL k)

/-- **Migler--Morrison--Ogle rank enumeration formula in `ℚ`.** For all finite index sets `m`,
`n`, finite field `F`, and all `k : ℕ`, the number of `m × n` matrices over `F` of rank `k`
equals `∏ j ∈ Finset.range k, ((q ^ |m| - q ^ j) * (q ^ |n| - q ^ j)) / (q ^ k - q ^ j)`.
Since `2 ≤ q`, every denominator `q ^ k - q ^ j` with `j < k` is strictly positive. -/
theorem card_rankFinset_eq_prod_rat (k : ℕ) :
    ((rankFinset m n F k).card : ℚ) =
      ∏ j ∈ Finset.range k,
        (((Fintype.card F : ℚ) ^ Fintype.card m - (Fintype.card F : ℚ) ^ j) *
          ((Fintype.card F : ℚ) ^ Fintype.card n - (Fintype.card F : ℚ) ^ j)) /
        ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_rat : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast hq
  have hq_pos : 0 < Fintype.card F := by omega
  rcases lt_or_ge (Fintype.card m) k with hm | hm
  · rw [rankFinset_eq_empty_of_card_height_lt hm, Finset.card_empty, Nat.cast_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp)
  rcases lt_or_ge (Fintype.card n) k with hn | hn
  · rw [rankFinset_eq_empty_of_card_width_lt hn, Finset.card_empty, Nat.cast_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)
  have hGL_cast :
      (Nat.card (GL (Fin k) F) : ℚ) =
        ∏ j ∈ Finset.range k, ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
    rw [card_GL_field,
      Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card F ^ k - Fintype.card F ^ j),
      Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_range.mp hj).le
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hj_le), Nat.cast_pow, Nat.cast_pow]
  have hGL_ne : (Nat.card (GL (Fin k) F) : ℚ) ≠ 0 := by
    rw [hGL_cast, Finset.prod_ne_zero_iff]
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    exact sub_ne_zero.mpr (pow_lt_pow_right₀ hq_rat hj_lt).ne'
  have hprod_m :
      ((∏ j : Fin k, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ j.val) : ℕ) : ℚ) =
        ∏ j ∈ Finset.range k,
          ((Fintype.card F : ℚ) ^ Fintype.card m - (Fintype.card F : ℚ) ^ j) := by
    rw [Fin.prod_univ_eq_prod_range
        (fun j ↦ Fintype.card F ^ Fintype.card m - Fintype.card F ^ j),
      Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ Fintype.card m := (Finset.mem_range.mp hj).le.trans hm
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hj_le), Nat.cast_pow, Nat.cast_pow]
  have hprod_n :
      ((∏ j : Fin k, (Fintype.card F ^ Fintype.card n - Fintype.card F ^ j.val) : ℕ) : ℚ) =
        ∏ j ∈ Finset.range k,
          ((Fintype.card F : ℚ) ^ Fintype.card n - (Fintype.card F : ℚ) ^ j) := by
    rw [Fin.prod_univ_eq_prod_range
        (fun j ↦ Fintype.card F ^ Fintype.card n - Fintype.card F ^ j),
      Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ Fintype.card n := (Finset.mem_range.mp hj).le.trans hn
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hj_le), Nat.cast_pow, Nat.cast_pow]
  have hnat :=
    congrArg (Nat.cast (R := ℚ)) (card_rankFinset_mul_card_GL (m := m) (n := n) (F := F) k)
  rw [Nat.cast_mul, Nat.cast_mul, hprod_m, hprod_n] at hnat
  apply eq_div_of_mul_eq hGL_ne at hnat
  rw [hnat, hGL_cast, ← Finset.prod_mul_distrib, Finset.prod_div_distrib]

/-- Square specialization of `Matrix.card_rankFinset_eq_prod_rat`. -/
theorem card_rankFinset_sq_eq_prod_rat (k : ℕ) :
    ((rankFinset n n F k).card : ℚ) =
      ∏ j ∈ Finset.range k,
        ((Fintype.card F : ℚ) ^ Fintype.card n - (Fintype.card F : ℚ) ^ j) ^ 2 /
          ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
  rw [card_rankFinset_eq_prod_rat]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sq]

/-- `Fin n × Fin n` specialization of `Matrix.card_rankFinset_sq_eq_prod_rat`. -/
theorem card_rankFinset_fin_eq_prod_rat (n k : ℕ) :
    ((rankFinset (Fin n) (Fin n) F k).card : ℚ) =
      ∏ j ∈ Finset.range k,
        ((Fintype.card F : ℚ) ^ n - (Fintype.card F : ℚ) ^ j) ^ 2 /
          ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
  simpa only [Fintype.card_fin] using card_rankFinset_sq_eq_prod_rat (n := Fin n) (F := F) k

/-- Rectangular `Fin m × Fin n` specialization of `Matrix.card_rankFinset_eq_prod_rat`. -/
theorem card_rankFinset_fin_rect_eq_prod_rat (m n k : ℕ) :
    ((rankFinset (Fin m) (Fin n) F k).card : ℚ) =
      ∏ j ∈ Finset.range k,
        (((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ j) *
          ((Fintype.card F : ℚ) ^ n - (Fintype.card F : ℚ) ^ j)) /
        ((Fintype.card F : ℚ) ^ k - (Fintype.card F : ℚ) ^ j) := by
  simpa only [Fintype.card_fin] using
    card_rankFinset_eq_prod_rat (m := Fin m) (n := Fin n) (F := F) k

/-- Exact rank-one enumeration identity in `ℕ`:
`(rankFinset m n F 1).card * (|F| - 1) = (|F| ^ |m| - 1) * (|F| ^ |n| - 1)`. -/
theorem card_rankFinset_one_mul :
    (rankFinset m n F 1).card * (Fintype.card F - 1) =
      (Fintype.card F ^ Fintype.card m - 1) * (Fintype.card F ^ Fintype.card n - 1) := by
  have h := card_rankFinset_mul_card_GL (m := m) (n := n) (F := F) 1
  rw [card_GL_field] at h
  simpa using h

/-- Exact rank-one enumeration identity in `ℚ`. -/
theorem card_rankFinset_one_eq_rat :
    ((rankFinset m n F 1).card : ℚ) =
      ((Fintype.card F : ℚ) ^ Fintype.card m - 1) * ((Fintype.card F : ℚ) ^ Fintype.card n - 1) /
        ((Fintype.card F : ℚ) - 1) := by
  simpa using card_rankFinset_eq_prod_rat (m := m) (n := n) (F := F) 1

/-- The finset of `m × n` matrices of rank `k` over a finite field is nonempty if and only if
`k ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem rankFinset_nonempty_iff (k : ℕ) :
    (rankFinset m n F k).Nonempty ↔ k ≤ min (Fintype.card m) (Fintype.card n) := by
  constructor
  · intro hne
    by_contra hk
    rw [not_le] at hk
    rw [rankFinset_eq_empty_of_lt hk] at hne
    exact Finset.notMem_empty _ hne.choose_spec
  · intro hk
    rw [le_min_iff] at hk
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hpos :
        0 < (∏ j : Fin k, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ j.val)) *
          (∏ j : Fin k, (Fintype.card F ^ Fintype.card n - Fintype.card F ^ j.val)) := by
      refine mul_pos (Finset.prod_pos fun j _ ↦ ?_) (Finset.prod_pos fun j _ ↦ ?_)
      · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (j.isLt.trans_le hk.1))
      · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (j.isLt.trans_le hk.2))
    rw [← card_rankFinset_mul_card_GL (m := m) (n := n) (F := F) k] at hpos
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)

/-- The finset of `m × n` matrices of rank `k` over a finite field is empty if and only if
`min (Fintype.card m) (Fintype.card n) < k`. -/
theorem rankFinset_eq_empty_iff (k : ℕ) :
    rankFinset m n F k = ∅ ↔ min (Fintype.card m) (Fintype.card n) < k := by
  rw [← Finset.not_nonempty_iff_eq_empty, rankFinset_nonempty_iff, not_le]

end RankEnumeration

/-! ### Section 3: Concrete Witnesses on `Fin 2 × Fin 2` over `ZMod 2` -/

section Witnesses

/-- Over `ZMod 2`, there is exactly `1` matrix of rank `0` in `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem card_rankFinset_fin_two_zmod_two_zero :
    (rankFinset (Fin 2) (Fin 2) (ZMod 2) 0).card = 1 :=
  card_rankFinset_zero

/-- Over `ZMod 2`, there are exactly `9` matrices of rank `1` in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem card_rankFinset_fin_two_zmod_two_one :
    (rankFinset (Fin 2) (Fin 2) (ZMod 2) 1).card = 9 := by
  have h := card_rankFinset_one_mul (m := Fin 2) (n := Fin 2) (F := ZMod 2)
  rw [ZMod.card, Fintype.card_fin] at h
  omega

/-- Over `ZMod 2`, there are exactly `6` matrices of rank `2` in
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem card_rankFinset_fin_two_zmod_two_two :
    (rankFinset (Fin 2) (Fin 2) (ZMod 2) 2).card = 6 := by
  have h := card_rankFinset_fin_eq_prod_rat (F := ZMod 2) 2 2
  rw [ZMod.card] at h
  norm_num [Finset.prod_range_succ] at h
  exact_mod_cast h

/-- Over `ZMod 2`, there are `0` matrices of rank `3` in `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem card_rankFinset_fin_two_zmod_two_three :
    (rankFinset (Fin 2) (Fin 2) (ZMod 2) 3).card = 0 := by
  rw [rankFinset_eq_empty_of_lt (by simp), Finset.card_empty]

end Witnesses

end Matrix
