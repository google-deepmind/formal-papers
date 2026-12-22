module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.BlockHessianCompression
import PaperLib.Analysis.Matrix.BlockPolarReduction
import PaperLib.Analysis.Matrix.BlockResolventCompression
import PaperLib.Analysis.Matrix.BlockSchattenDoubling

/-!
# Audenaert's Norm-Compression Inequalities for Positive Semidefinite Block Matrices

For a positive semidefinite $2 \times 2$ block-partitioned matrix
`M = fromBlocks P Q Qᴴ R` over `𝕜` (`ℝ` or `ℂ`) with square diagonal blocks
`P : Matrix m m 𝕜` and `R : Matrix n n 𝕜` and off-diagonal block `Q : Matrix m n 𝕜`, this module
proves:

1. **Audenaert's Schatten norm-compression inequalities** (K. M. R. Audenaert, *Linear Algebra
   Appl.* 413(1):155–176, 2006, Theorem 1 and Corollary 1):
   - `Matrix.PosSemidef.schattenNorm_rpow_fromBlocks_le` (`1 ≤ p ≤ 2`):
     `schattenNorm p M ^ p ≤ schattenNorm p P ^ p + schattenNorm p R ^ p`
     `+ (2 ^ p - 2) * schattenNorm p Q ^ p`.
   - `Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks` (`2 ≤ p`):
     `schattenNorm p P ^ p + schattenNorm p R ^ p + (2 ^ p - 2) * schattenNorm p Q ^ p`
     `≤ schattenNorm p M ^ p`.
2. **Trace-power corollaries**:
   `Matrix.PosSemidef.re_trace_fromBlocks_rpow_le` (`1 ≤ p ≤ 2`) and
   `Matrix.PosSemidef.le_re_trace_fromBlocks_rpow` (`2 ≤ p`).
3. **Endpoint identities and sharpness counterexamples**:
   - `Matrix.PosSemidef.schattenNorm_one_fromBlocks_eq`: exact `p = 1` nuclear-norm identity
     `schattenNorm 1 M = schattenNorm 1 P + schattenNorm 1 R` (`2 ^ 1 - 2 = 0`).
   - `Matrix.schattenNorm_two_sq_fromBlocks_conjTranspose`: exact `p = 2` Frobenius identity
     `schattenNorm 2 M ^ 2 = schattenNorm 2 P ^ 2 + schattenNorm 2 R ^ 2 + 2 * schattenNorm 2 Q ^ 2`
     (`2 ^ 2 - 2 = 2`).
   - `Matrix.exists_not_schattenNorm_rpow_fromBlocks_le_of_not_posSemidef` (`1 ≤ p < 2`) and
     `Matrix.exists_not_le_schattenNorm_rpow_fromBlocks_of_not_posSemidef` (`2 < p`): Hermitian
     non-positive-semidefinite `2 × 2` witnesses refuting both directions when positive
     semidefiniteness is dropped.

## Main results

- `Matrix.PosSemidef.schattenNorm_rpow_fromBlocks_le`
- `Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks`
- `Matrix.PosSemidef.re_trace_fromBlocks_rpow_le`
- `Matrix.PosSemidef.le_re_trace_fromBlocks_rpow`
- `Matrix.PosSemidef.schattenNorm_one_fromBlocks_eq`
- `Matrix.schattenNorm_two_sq_fromBlocks_conjTranspose`
- `Matrix.exists_not_schattenNorm_rpow_fromBlocks_le_of_not_posSemidef`
- `Matrix.exists_not_le_schattenNorm_rpow_fromBlocks_of_not_posSemidef`

## References

* K. M. R. Audenaert, *A norm compression inequality for block partitioned positive semidefinite
  matrices*, Linear Algebra Appl. 413(1):155–176, 2006.
* R. Bhatia, *Matrix Analysis*, Springer, 1997.
* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Matrix

/-! ### Private Helpers -/

section Helpers

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma posSemidef_fst_of_fromBlocks
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {C : Matrix n m 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q C R).PosSemidef) : P.PosSemidef := by
  have heq : (fromBlocks P Q C R).submatrix (Sum.inl : m → m ⊕ n) Sum.inl = P := by
    ext i j; rfl
  exact heq ▸ hM.submatrix (Sum.inl : m → m ⊕ n)

private lemma posSemidef_snd_of_fromBlocks
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {C : Matrix n m 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q C R).PosSemidef) : R.PosSemidef := by
  have heq : (fromBlocks P Q C R).submatrix (Sum.inr : n → m ⊕ n) Sum.inr = R := by
    ext i j; rfl
  exact heq ▸ hM.submatrix (Sum.inr : n → m ⊕ n)

private lemma schattenNorm_rpow_of_posSemidef [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p A ^ p = RCLike.re (A ^ p).trace := by
  have hnonneg : 0 ≤ RCLike.re (A ^ p).trace := by
    simpa only [map_zero] using (RCLike.le_iff_re_im.mp (posSemidef_rpow A p).trace_nonneg).1
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA, ← Real.rpow_mul hnonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma schattenNorm_one_of_posSemidef [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    schattenNorm 1 A = RCLike.re A.trace := by
  simpa only [Real.rpow_one, CFC.rpow_one A hA.nonneg] using
    schattenNorm_rpow_of_posSemidef hA zero_lt_one

end Helpers

/-! ### Audenaert's Norm-Compression Inequalities -/

section CompressionTheorems

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Audenaert's norm-compression inequality for `1 ≤ p ≤ 2`** (K. M. R. Audenaert, *Linear
Algebra Appl.* 413(1):155–176, 2006, Theorem 1): for any positive semidefinite block matrix
`fromBlocks P Q Qᴴ R` with square diagonal blocks `P, R` and any `p ∈ [1, 2]`,
`‖fromBlocks P Q Qᴴ R‖_p^p ≤ ‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p`. -/
theorem PosSemidef.schattenNorm_rpow_fromBlocks_le
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    schattenNorm p (fromBlocks P Q Qᴴ R) ^ p ≤
      schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p :=
  PaperLib.Matrix.PosSemidef.schattenNorm_rpow_fromBlocks_le_of_mem_Icc_one_two hM hp

/-- **Audenaert's norm-compression inequality for `p ≥ 2`** (K. M. R. Audenaert, *Linear Algebra
Appl.* 413(1):155–176, 2006, Corollary 1): for any positive semidefinite block matrix
`fromBlocks P Q Qᴴ R` with square diagonal blocks `P, R` and any `p ≥ 2`,
`‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p ≤ ‖fromBlocks P Q Qᴴ R‖_p^p`. -/
theorem PosSemidef.le_schattenNorm_rpow_fromBlocks
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : 2 ≤ p) :
    schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Qᴴ R) ^ p :=
  PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_two_to_four
    (fun {_ _} _ _ _ _ {_ _ _ q} hq hM' ↦
      (le_total q 3).elim
        (fun hq3 ↦
          PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_two_three
            hM' ⟨hq.1, hq3⟩)
        (fun hq3 ↦
          PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_three_four
            hM' ⟨hq3, hq.2⟩))
    hM hp

/-- **Power-trace compression bound for `1 ≤ p ≤ 2`**: for any positive semidefinite block matrix
`fromBlocks P Q Qᴴ R` and `p ∈ [1, 2]`,
`re Tr((fromBlocks P Q Qᴴ R)^p) ≤ re Tr(P^p) + re Tr(R^p) + (2^p - 2) ‖Q‖_p^p`. -/
theorem PosSemidef.re_trace_fromBlocks_rpow_le
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    RCLike.re ((fromBlocks P Q Qᴴ R) ^ p).trace ≤
      RCLike.re (P ^ p).trace + RCLike.re (R ^ p).trace +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  have hP := posSemidef_fst_of_fromBlocks hM
  have hR := posSemidef_snd_of_fromBlocks hM
  rw [← schattenNorm_rpow_of_posSemidef hM hp0, ← schattenNorm_rpow_of_posSemidef hP hp0,
    ← schattenNorm_rpow_of_posSemidef hR hp0]
  exact hM.schattenNorm_rpow_fromBlocks_le hp

/-- **Power-trace compression bound for `p ≥ 2`**: for any positive semidefinite block matrix
`fromBlocks P Q Qᴴ R` and `p ≥ 2`,
`re Tr(P^p) + re Tr(R^p) + (2^p - 2) ‖Q‖_p^p ≤ re Tr((fromBlocks P Q Qᴴ R)^p)`. -/
theorem PosSemidef.le_re_trace_fromBlocks_rpow
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : 2 ≤ p) :
    RCLike.re (P ^ p).trace + RCLike.re (R ^ p).trace +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      RCLike.re ((fromBlocks P Q Qᴴ R) ^ p).trace := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hP := posSemidef_fst_of_fromBlocks hM
  have hR := posSemidef_snd_of_fromBlocks hM
  rw [← schattenNorm_rpow_of_posSemidef hM hp0, ← schattenNorm_rpow_of_posSemidef hP hp0,
    ← schattenNorm_rpow_of_posSemidef hR hp0]
  exact hM.le_schattenNorm_rpow_fromBlocks hp

end CompressionTheorems

/-! ### Endpoint Identities and Sharpness Counterexamples -/

section EndpointsAndSharpness

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Nuclear-norm (`p = 1`) endpoint identity**: for any positive semidefinite block matrix
`fromBlocks P Q Qᴴ R`, `‖fromBlocks P Q Qᴴ R‖_1 = ‖P‖_1 + ‖R‖_1` (matching `2^1 - 2 = 0`). -/
theorem PosSemidef.schattenNorm_one_fromBlocks_eq
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    schattenNorm 1 (fromBlocks P Q Qᴴ R) = schattenNorm 1 P + schattenNorm 1 R := by
  have hP := posSemidef_fst_of_fromBlocks hM
  have hR := posSemidef_snd_of_fromBlocks hM
  rw [schattenNorm_one_of_posSemidef hM, schattenNorm_one_of_posSemidef hP,
    schattenNorm_one_of_posSemidef hR]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- **Frobenius (`p = 2`) endpoint identity**: for any block matrix `fromBlocks P Q Qᴴ R`,
`‖fromBlocks P Q Qᴴ R‖_2^2 = ‖P‖_2^2 + ‖R‖_2^2 + 2 ‖Q‖_2^2` (matching `2^2 - 2 = 2`). -/
theorem schattenNorm_two_sq_fromBlocks_conjTranspose
    (P : Matrix m m 𝕜) (Q : Matrix m n 𝕜) (R : Matrix n n 𝕜) :
    schattenNorm 2 (fromBlocks P Q Qᴴ R) ^ 2 =
      schattenNorm 2 P ^ 2 + schattenNorm 2 R ^ 2 + 2 * schattenNorm 2 Q ^ 2 := by
  simp_rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, fromBlocks_multiply,
    PaperLib.Matrix.trace_fromBlocks, trace_add, trace_add, trace_mul_comm Q Qᴴ]
  simp only [map_add]; ring

private lemma not_posSemidef_pauliX_fin_one :
    ¬(fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) 1 (1 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ 0).PosSemidef :=
    fun hM ↦ by
  let v : Fin 1 ⊕ Fin 1 → 𝕜 := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hnn := hM.re_dotProduct_nonneg v
  simp [v, dotProduct, mulVec, Fintype.sum_sum_type] at hnn
  linarith

private lemma schattenNorm_one_fin_one {p : ℝ} (hp : 0 < p) :
    schattenNorm p (1 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
  have h := schattenNorm_rpow_of_posSemidef (PosSemidef.one (n := Fin 1) (R := 𝕜)) hp
  rw [CFC.one_rpow, trace_one, Fintype.card_fin, Nat.cast_one, RCLike.one_re] at h
  calc schattenNorm p (1 : Matrix (Fin 1) (Fin 1) 𝕜)
      = (schattenNorm p (1 : Matrix (Fin 1) (Fin 1) 𝕜) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = 1 := by rw [h, Real.one_rpow]

private lemma schattenNorm_pauliX_fin_one_rpow {p : ℝ} (hp : 0 < p) :
    schattenNorm p (fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) (1 : Matrix (Fin 1) (Fin 1) 𝕜)
      (1 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ 0) ^ p = 2 := by
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 :=
    fromBlocks 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜) (1 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ 0
  have hM_mul : M * Mᴴ = 1 := by
    simp only [M, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add,
      fromBlocks_one]
  let Mu : unitaryGroup (Fin 1 ⊕ Fin 1) 𝕜 := ⟨M, mem_unitaryGroup_iff.mpr hM_mul⟩
  change schattenNorm p M ^ p = 2
  rw [show M = (Mu : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜) * 1 from (Matrix.mul_one M).symm,
    schattenNorm_unitary_mul p Mu (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜),
    schattenNorm_rpow_of_posSemidef (PosSemidef.one (n := Fin 1 ⊕ Fin 1) (R := 𝕜)) hp,
    CFC.one_rpow, trace_one, Fintype.card_sum, Fintype.card_fin]
  norm_num

/-- **Necessity of positive semidefiniteness for `1 ≤ p < 2`**: for every `p ∈ [1, 2)`, there exist
`Fin 1 × Fin 1` matrices `P, Q, R` over `𝕜` such that `fromBlocks P Q Qᴴ R` is Hermitian (but not
positive semidefinite) and violates the upper bound of Theorem 1. -/
theorem exists_not_schattenNorm_rpow_fromBlocks_le_of_not_posSemidef {p : ℝ}
    (hp : p ∈ Ico (1 : ℝ) 2) :
    ∃ P Q R : Matrix (Fin 1) (Fin 1) 𝕜,
      (fromBlocks P Q Qᴴ R).IsHermitian ∧ ¬(fromBlocks P Q Qᴴ R).PosSemidef ∧
        schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p <
          schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  refine ⟨0, 1, 0, IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero,
    not_posSemidef_pauliX_fin_one, ?_⟩
  rw [schattenNorm_pauliX_fin_one_rpow hp0, schattenNorm_zero hp0, Real.zero_rpow hp0.ne',
    schattenNorm_one_fin_one hp0, Real.one_rpow]
  have hlt : (2 : ℝ) ^ p < 4 := by
    calc (2 : ℝ) ^ p < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp.2
      _ = 4 := by norm_num
  linarith

/-- **Necessity of positive semidefiniteness for `p > 2`**: for every `p > 2`, there exist
`Fin 1 × Fin 1` matrices `P, Q, R` over `𝕜` such that `fromBlocks P Q Qᴴ R` is Hermitian (but not
positive semidefinite) and violates the lower bound of Corollary 1. -/
theorem exists_not_le_schattenNorm_rpow_fromBlocks_of_not_posSemidef {p : ℝ} (hp : 2 < p) :
    ∃ P Q R : Matrix (Fin 1) (Fin 1) 𝕜,
      (fromBlocks P Q Qᴴ R).IsHermitian ∧ ¬(fromBlocks P Q Qᴴ R).PosSemidef ∧
        schattenNorm p (fromBlocks P Q Qᴴ R) ^ p <
          schattenNorm p P ^ p + schattenNorm p R ^ p +
            ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  refine ⟨0, 1, 0, IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero,
    not_posSemidef_pauliX_fin_one, ?_⟩
  rw [schattenNorm_pauliX_fin_one_rpow hp0, schattenNorm_zero hp0, Real.zero_rpow hp0.ne',
    schattenNorm_one_fin_one hp0, Real.one_rpow]
  have hgt : 4 < (2 : ℝ) ^ p := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

end EndpointsAndSharpness

end Matrix
