module

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Strict Block Schur Complements and the Matrix Finsler Lemma

For real and star-ordered-field block matrices, this module develops strict positive-definite
Schur complement criteria with nonsingular inverses `⁻¹`, a spectral kernel-inclusion domination
theorem for real symmetric matrices, and the van Waarde--Camlibel matrix Finsler lemma:

1. **Strict positive-definite block Schur complements with `⁻¹`**:
   direct equivalences `Matrix.posDef_fromBlocks_iff_of_posDef₁₁`,
   `Matrix.PosDef.fromBlocks_iff_of_posDef₁₁`, `Matrix.posDef_fromBlocks_iff_of_posDef₂₂`, and
   `Matrix.PosDef.fromBlocks_iff_of_posDef₂₂` over any star-ordered field, together with real /
   `[TrivialStar R]` transpose counterparts and `Matrix.PosSemidef` transpose bridges.
2. **Partitioned quadratic-block calculus for `Matrix.fromRows`**:
   exact congruence expansion of `(fromRows X Z)ᵀ * fromBlocks A B C D * fromRows X Z`, its
   identity-augmented specialization `(fromRows 1 Z)ᵀ * M * (fromRows 1 Z)`, and the Schur-exact
   rank factorization `(fromRows 1 Z)ᵀ * Ξ * (fromRows 1 Z) = (G + Z)ᵀ * Ξ₂₂ * (G + Z)`.
3. **Spectral kernel-inclusion domination**:
   if `Q : Matrix ι ι ℝ` is positive semidefinite, `R : Matrix ι ι ℝ` is symmetric, and
   `∀ v, Q *ᵥ v = 0 → R *ᵥ v = 0`, then `∃ ε > 0, (ε • Q - R).PosSemidef`
   (`Matrix.PosSemidef.exists_pos_smul_sub_posSemidef_of_ker_subset`).
4. **van Waarde--Camlibel matrix Finsler lemma**:
   both the unconstrained-multiplier form `Matrix.matrixFinsler_iff` and the strictly positive
   multiplier form `Matrix.matrixFinsler_pos_iff` (as well as block-partitioned `Matrix.toBlocks`
   and `MatrixOrder` Loewner-order variants), plus `Fin 2` non-vacuity and sharpness witnesses
   isolating the `[Nonempty κ]` hypothesis, the strict generalized Slater condition
   `(M₁₁ + Gᵀ * M₂₂ * G).PosDef`, and the kernel inclusion `ker Ξ₂₂ ⊆ ker M₂₂`.

## Main declarations

- `Matrix.posDef_fromBlocks_iff_of_posDef₁₁`, `Matrix.PosDef.fromBlocks_iff_of_posDef₁₁`,
  `Matrix.posDef_fromBlocks_iff_of_posDef₂₂`, `Matrix.PosDef.fromBlocks_iff_of_posDef₂₂`,
  `Matrix.posDef_fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.posDef_fromBlocks_transpose_iff_of_posDef₂₂`,
  `Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂`,
  `Matrix.PosSemidef.fromBlocks_transpose_iff_of_posDef₁₁`,
  `Matrix.PosSemidef.fromBlocks_transpose_iff_of_posDef₂₂`: strict and semidefinite block Schur
  complement equivalences with `⁻¹`.
- `Matrix.fromRows_transpose_mul_fromBlocks_mul_fromRows`,
  `Matrix.fromRows_one_transpose_mul_fromBlocks_mul_fromRows`,
  `Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows`: quadratic block-column
  reductions for `Matrix.fromRows`.
- `Matrix.PosSemidef.exists_pos_smul_sub_posSemidef_of_ker_subset`: spectral domination
  `∃ ε > 0, (ε • Q - R).PosSemidef` under `ker Q ⊆ ker R`.
- `Matrix.matrixFinsler_iff`, `Matrix.matrixFinsler_pos_iff`, `Matrix.matrixFinsler_blocks_iff`,
  `Matrix.matrixFinsler_blocks_pos_iff`, `Matrix.matrixFinsler_iff_of_le_zero`,
  `Matrix.matrixFinsler_pos_iff_of_le_zero`: van Waarde--Camlibel matrix Finsler equivalences.
- `Matrix.exists_matrixFinsler_witness_fin_two`,
  `Matrix.exists_not_matrixFinsler_without_nonempty_sharpness`,
  `Matrix.exists_not_matrixFinsler_slater_sharpness_fin_two`,
  `Matrix.exists_not_matrixFinsler_kernel_sharpness_fin_two`: non-vacuity and sharpness witnesses.

## References

* Hoang Hai Nguyen, Maurice Friedel, Rolf Findeisen, *LMI-based Data-Driven Robust Model
  Predictive Control*, arXiv:2303.04777 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Strict Positive-Definite Block Schur Complements with `⁻¹` -/

section StrictSchurInv

variable {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- **Strict positive-definite block Schur complement (`(1,1)` pivot)**: over any star-ordered
field `R`, `fromBlocks P Y Yᴴ S` is positive definite if and only if `P.PosDef` and
`(S - Yᴴ * P⁻¹ * Y).PosDef`. -/
theorem posDef_fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ P.PosDef ∧ (S - Yᴴ * P⁻¹ * Y).PosDef := by
  rw [PosDef.fromBlocks_iff_pinv₁₁]
  exact and_congr_right fun hP ↦ by rw [IsUnit.pinv_eq_inv hP.isUnit]

/-- **Strict positive-definite block Schur complement (`(1,1)` pivot, known `P.PosDef`)**: when
`P.PosDef`, `(fromBlocks P Y Yᴴ S).PosDef ↔ (S - Yᴴ * P⁻¹ * Y).PosDef`. -/
theorem PosDef.fromBlocks_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosDef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ (S - Yᴴ * P⁻¹ * Y).PosDef := by
  rw [posDef_fromBlocks_iff_of_posDef₁₁, and_iff_right hP]

/-- **Strict positive-definite block Schur complement (`(2,2)` pivot)**: over any star-ordered
field `R`, `fromBlocks P Y Yᴴ S` is positive definite if and only if `S.PosDef` and
`(P - Y * S⁻¹ * Yᴴ).PosDef`. -/
theorem posDef_fromBlocks_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ S.PosDef ∧ (P - Y * S⁻¹ * Yᴴ).PosDef := by
  rw [PosDef.fromBlocks_iff_pinv₂₂]
  exact and_congr_right fun hS ↦ by rw [IsUnit.pinv_eq_inv hS.isUnit]

/-- **Strict positive-definite block Schur complement (`(2,2)` pivot, known `S.PosDef`)**: when
`S.PosDef`, `(fromBlocks P Y Yᴴ S).PosDef ↔ (P - Y * S⁻¹ * Yᴴ).PosDef`. -/
theorem PosDef.fromBlocks_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosDef) :
    (fromBlocks P Y Yᴴ S).PosDef ↔ (P - Y * S⁻¹ * Yᴴ).PosDef := by
  rw [posDef_fromBlocks_iff_of_posDef₂₂, and_iff_right hS]

section TrivialStar

variable [TrivialStar R]

/-- Real/trivial-star transpose variant of `Matrix.posDef_fromBlocks_iff_of_posDef₁₁`. -/
theorem posDef_fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosDef ↔ P.PosDef ∧ (S - Yᵀ * P⁻¹ * Y).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_fromBlocks_iff_of_posDef₁₁ P Y S

/-- Real/trivial-star transpose variant of `Matrix.PosDef.fromBlocks_iff_of_posDef₁₁`. -/
theorem PosDef.fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosDef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosDef ↔ (S - Yᵀ * P⁻¹ * Y).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.fromBlocks_iff_of_posDef₁₁ Y S

/-- Real/trivial-star transpose variant of `Matrix.posDef_fromBlocks_iff_of_posDef₂₂`. -/
theorem posDef_fromBlocks_transpose_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosDef ↔ S.PosDef ∧ (P - Y * S⁻¹ * Yᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_fromBlocks_iff_of_posDef₂₂ P Y S

/-- Real/trivial-star transpose variant of `Matrix.PosDef.fromBlocks_iff_of_posDef₂₂`. -/
theorem PosDef.fromBlocks_transpose_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosDef) :
    (fromBlocks P Y Yᵀ S).PosDef ↔ (P - Y * S⁻¹ * Yᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.fromBlocks_iff_of_posDef₂₂ P Y

/-- Real/trivial-star transpose variant of `Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁`. -/
theorem PosSemidef.fromBlocks_transpose_iff_of_posDef₁₁ [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : P.PosDef) (Y : Matrix m n R) (S : Matrix n n R) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔ (S - Yᵀ * P⁻¹ * Y).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosSemidef.fromBlocks_iff_of_posDef₁₁ hP Y S

/-- Real/trivial-star transpose variant of `Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`. -/
theorem PosSemidef.fromBlocks_transpose_iff_of_posDef₂₂ [Fintype n] [DecidableEq n]
    (P : Matrix m m R) (Y : Matrix m n R) {S : Matrix n n R} (hS : S.PosDef) :
    (fromBlocks P Y Yᵀ S).PosSemidef ↔ (P - Y * S⁻¹ * Yᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosSemidef.fromBlocks_iff_of_posDef₂₂ P Y hS

end TrivialStar

end StrictSchurInv

/-! ### 2. Partitioned Block-Column Quadratic Identities and Spectral Domination -/

section FromRowsIdentities

/-- General block-column congruence identity:
`(fromRows X Z)ᵀ * fromBlocks A B C D * fromRows X Z =`
`Xᵀ * A * X + Xᵀ * B * Z + Zᵀ * C * X + Zᵀ * D * Z`. -/
theorem fromRows_transpose_mul_fromBlocks_mul_fromRows {m n p R : Type*} [CommRing R]
    [Fintype m] [Fintype n] (X : Matrix m p R) (Z : Matrix n p R)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (fromRows X Z)ᵀ * fromBlocks A B C D * fromRows X Z =
      Xᵀ * A * X + Xᵀ * B * Z + Zᵀ * C * X + Zᵀ * D * Z := by
  rw [transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Identity-augmented block-column congruence identity:
`(fromRows (1 : Matrix κ κ R) Z)ᵀ * fromBlocks A B C D * fromRows (1 : Matrix κ κ R) Z =`
`A + B * Z + Zᵀ * C + Zᵀ * D * Z`. -/
theorem fromRows_one_transpose_mul_fromBlocks_mul_fromRows {κ ι R : Type*} [CommRing R]
    [Fintype κ] [Fintype ι] [DecidableEq κ] (Z : Matrix ι κ R)
    (A : Matrix κ κ R) (B : Matrix κ ι R) (C : Matrix ι κ R) (D : Matrix ι ι R) :
    (fromRows (1 : Matrix κ κ R) Z)ᵀ * fromBlocks A B C D * fromRows (1 : Matrix κ κ R) Z =
      A + B * Z + Zᵀ * C + Zᵀ * D * Z := by
  rw [fromRows_transpose_mul_fromBlocks_mul_fromRows]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Block-diagonal specialization of `Matrix.fromRows_one_transpose_mul_fromBlocks_mul_fromRows`:
`(fromRows (1 : Matrix κ κ R) Z)ᵀ * fromBlocks A 0 0 D * fromRows (1 : Matrix κ κ R) Z =`
`A + Zᵀ * D * Z`. -/
theorem fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows {κ ι R : Type*} [CommRing R]
    [Fintype κ] [Fintype ι] [DecidableEq κ] (Z : Matrix ι κ R)
    (A : Matrix κ κ R) (D : Matrix ι ι R) :
    (fromRows (1 : Matrix κ κ R) Z)ᵀ * fromBlocks A 0 0 D * fromRows (1 : Matrix κ κ R) Z =
      A + Zᵀ * D * Z := by
  rw [fromRows_one_transpose_mul_fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]

end FromRowsIdentities

section SpectralDomination

open Matrix Unitary

private lemma isSymm_of_neg_posSemidef {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : (-M).PosSemidef) : M.IsSymm := by
  have hH : (-M).IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  simpa only [IsSymm, transpose_neg, neg_inj] using hH

private lemma mulVec_vecMulVec {m n p R : Type*} [CommRing R] [Fintype n]
    (A : Matrix m n R) (v : n → R) (u : p → R) :
    A * vecMulVec v u = vecMulVec (A *ᵥ v) u := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mulVec_real {m n : Type*} [Fintype n]
    (v : m → ℝ) (u x : n → ℝ) :
    (vecMulVec v u) *ᵥ x = (u ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

private lemma nonneg_quad_lead_coeff {p q k : ℝ}
    (h : ∀ t : ℝ, 0 ≤ p * t ^ 2 + q * t + k) : 0 ≤ p := by
  by_contra! hp
  let t : ℝ := (|q| + |k| + 1) / (-p) + 1
  have hnp : 0 < -p := neg_pos.mpr hp
  have ht1 : 1 ≤ t := by
    have hdiv : 0 ≤ (|q| + |k| + 1) / (-p) := div_nonneg (by positivity) hnp.le
    dsimp [t]
    linarith
  have hpt : p * t < -(|q| + |k| + 1) := by
    have hmul : (-p) * t = |q| + |k| + 1 + (-p) := by
      dsimp [t]
      rw [mul_add, mul_div_cancel₀ _ hnp.ne', mul_one]
    linarith
  have hval := h t
  have hq : q ≤ |q| := le_abs_self q
  have hk : k ≤ |k| := le_abs_self k
  have ht0 : 0 ≤ t := by linarith
  have h1 : p * t ^ 2 + q * t + k ≤ t * (p * t + |q|) + |k| := by
    have hqt : q * t ≤ |q| * t := mul_le_mul_of_nonneg_right hq ht0
    have hpow : p * t ^ 2 + q * t + k = t * (p * t + q) + k := by ring
    have hpow2 : t * (p * t + q) + k ≤ t * (p * t + |q|) + |k| := by linarith
    linarith
  have h2 : p * t + |q| < -(|k| + 1) := by linarith
  have h3 : t * (p * t + |q|) ≤ t * (-(|k| + 1)) := mul_le_mul_of_nonneg_left h2.le ht0
  have h4 : t * (-(|k| + 1)) ≤ -(|k| + 1) := by nlinarith [abs_nonneg k]
  linarith

private lemma quad_bound_of_abs_entry_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (y : ι → ℝ) :
    y ⬝ᵥ A *ᵥ y ≤ (∑ i : ι, ∑ j : ι, |A i j|) * ∑ k : ι, y k ^ 2 := by
  have hsum_nonneg : ∀ k : ι, y k ^ 2 ≤ ∑ m : ι, y m ^ 2 := fun k ↦
    Finset.single_le_sum (fun m _ ↦ sq_nonneg (y m)) (Finset.mem_univ k)
  have hterm : ∀ i j : ι, y i * (A i j * y j) ≤ |A i j| * ∑ k : ι, y k ^ 2 := by
    intro i j
    have hsq : |y i| * |y j| ≤ (y i ^ 2 + y j ^ 2) / 2 := by
      have h2 := two_mul_le_add_sq |y i| |y j|
      simp only [sq_abs] at h2
      linarith
    have havg : (y i ^ 2 + y j ^ 2) / 2 ≤ ∑ k : ι, y k ^ 2 := by
      linarith [hsum_nonneg i, hsum_nonneg j]
    have habs : y i * (A i j * y j) ≤ |A i j| * (|y i| * |y j|) := by
      calc y i * (A i j * y j) ≤ |y i * (A i j * y j)| := le_abs_self _
        _ = |A i j| * (|y i| * |y j|) := by
            rw [abs_mul, abs_mul]
            ring
    exact habs.trans (mul_le_mul_of_nonneg_left (hsq.trans havg) (abs_nonneg _))
  calc y ⬝ᵥ A *ᵥ y
      = ∑ i : ι, ∑ j : ι, y i * (A i j * y j) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i : ι, ∑ j : ι, |A i j| * ∑ k : ι, y k ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : ι, ∑ j : ι, |A i j|) * ∑ k : ι, y k ^ 2 := by
          simp only [← Finset.sum_mul]

/-- **Spectral kernel-inclusion domination for real symmetric matrices**: if `Q : Matrix ι ι ℝ` is
positive semidefinite, `R : Matrix ι ι ℝ` is symmetric, and `∀ v, Q *ᵥ v = 0 → R *ᵥ v = 0`, then
there exists `ε > 0` such that `(ε • Q - R).PosSemidef`. -/
theorem PosSemidef.exists_pos_smul_sub_posSemidef_of_ker_subset {ι : Type*} [Fintype ι]
    {Q R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.IsSymm)
    (hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 → R *ᵥ v = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (ε • Q - R).PosSemidef := by
  classical
  let U : Matrix.unitaryGroup ι ℝ := hQ.isHermitian.eigenvectorUnitary
  let W : Matrix ι ι ℝ := (U : Matrix ι ι ℝ)
  let lam : ι → ℝ := hQ.isHermitian.eigenvalues
  have hlam_nonneg : ∀ k : ι, 0 ≤ lam k := fun k ↦ hQ.eigenvalues_nonneg k
  have hdiagQ : star W * Q * W = diagonal lam := by
    simpa [U, W, lam, conjStarAlgAut_apply] using
      hQ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let R' : Matrix ι ι ℝ := star W * R * W
  have hR'_symm : R'.IsSymm := by
    have hH : R'.IsHermitian :=
      isHermitian_conjTranspose_mul_mul W (isHermitian_iff_isSymm.mpr hR)
    exact isHermitian_iff_isSymm.mp hH
  have hR'_zero_right : ∀ j : ι, lam j = 0 → ∀ i : ι, R' i j = 0 := by
    intro j hj i
    have hQv : Q *ᵥ (W *ᵥ Pi.single j 1) = 0 := by
      have heig := hQ.isHermitian.eigenvectorUnitary_mulVec j
      change W *ᵥ Pi.single j 1 = ⇑(hQ.isHermitian.eigenvectorBasis j) at heig
      rw [heig, hQ.isHermitian.mulVec_eigenvectorBasis]
      change lam j • ⇑(hQ.isHermitian.eigenvectorBasis j) = 0
      rw [hj, zero_smul]
    have hRv : R *ᵥ (W *ᵥ Pi.single j 1) = 0 := hker _ hQv
    have hcol : R' *ᵥ Pi.single j 1 = 0 := by
      dsimp [R']
      rw [← mulVec_mulVec, ← mulVec_mulVec, hRv, mulVec_zero]
    have hij := congrFun hcol i
    simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using hij
  have hR'_zero_left : ∀ i : ι, lam i = 0 → ∀ j : ι, R' i j = 0 := by
    intro i hi j
    rw [hR'_symm.apply j i]
    exact hR'_zero_right i hi j
  let C : ℝ := ∑ i : ι, ∑ j : ι, |R' i j|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := 1 + ∑ k : ι, if lam k = 0 then (0 : ℝ) else C / lam k
  have hsum_nonneg : 0 ≤ ∑ k : ι, (if lam k = 0 then (0 : ℝ) else C / lam k) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · exact le_rfl
    · exact div_nonneg hC_nonneg (hlam_nonneg k)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε_pos, ?_⟩
  have hU : IsUnit W := Unitary.isUnit_coe
  rw [← hU.posSemidef_star_left_conjugate_iff]
  have hcongr : star W * (ε • Q - R) * W = ε • diagonal lam - R' := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hdiagQ, R']
  rw [hcongr]
  have hsymm_diff : (ε • diagonal lam - R').IsHermitian :=
    isHermitian_iff_isSymm.mpr (((isSymm_diagonal lam).smul ε).sub hR'_symm)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm_diff fun x ↦ ?_
  let y : ι → ℝ := fun k ↦ if lam k = 0 then 0 else x k
  have hR'_eq : x ⬝ᵥ R' *ᵥ x = y ⬝ᵥ R' *ᵥ y := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : lam i = 0
    · simp [y, hi, hR'_zero_left i hi j]
    · by_cases hj : lam j = 0
      · simp [y, hj, hR'_zero_right j hj i]
      · simp [y, hi, hj]
  have hR'_le : y ⬝ᵥ R' *ᵥ y ≤ C * ∑ k : ι, y k ^ 2 := quad_bound_of_abs_entry_sum R' y
  have hdiag_le : C * ∑ k : ι, y k ^ 2 ≤ ε * (x ⬝ᵥ diagonal lam *ᵥ x) := by
    have hdiag_eq : ε * (x ⬝ᵥ diagonal lam *ᵥ x) = ∑ k : ι, ε * lam k * x k ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Finset.mul_sum, hdiag_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : lam k = 0
    · simp [y, hk]
    · have hk_pos : 0 < lam k := lt_of_le_of_ne (hlam_nonneg k) (Ne.symm hk)
      have hterm_le : C / lam k ≤ ∑ m : ι, (if lam m = 0 then (0 : ℝ) else C / lam m) := by
        have hk_mem : k ∈ Finset.univ := Finset.mem_univ k
        have hs := Finset.single_le_sum
          (f := fun m : ι ↦ if lam m = 0 then (0 : ℝ) else C / lam m)
          (fun m _ ↦ by
            split_ifs with hm
            · exact le_rfl
            · exact div_nonneg hC_nonneg (hlam_nonneg m)) hk_mem
        simpa only [hk, ↓reduceIte] using hs
      have hC_le : C / lam k ≤ ε := by dsimp [ε]; linarith
      have hC_mul : C ≤ ε * lam k := (div_le_iff₀ hk_pos).mp hC_le
      simpa only [y, hk, ↓reduceIte] using mul_le_mul_of_nonneg_right hC_mul (sq_nonneg (x k))
  have hquad : 0 ≤ x ⬝ᵥ (ε • diagonal lam - R') *ᵥ x := by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  simpa only [star_trivial] using hquad

end SpectralDomination

/-! ### 3. van Waarde--Camlibel Matrix Finsler's Lemma -/

section MatrixFinsler

private lemma matrixFinsler_backward {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    {M Ξ : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ} (hLMI : ∃ ε : ℝ, (M - ε • Ξ).PosSemidef)
    (Z : Matrix ι κ ℝ)
    (hZ : (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * Ξ * fromRows (1 : Matrix κ κ ℝ) Z = 0) :
    ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef := by
  obtain ⟨ε, hε⟩ := hLMI
  have hcongr := hε.conjTranspose_mul_mul_same (fromRows (1 : Matrix κ κ ℝ) Z)
  have hconj :
      (fromRows (1 : Matrix κ κ ℝ) Z)ᴴ = (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  have hid :
      (fromRows (1 : Matrix κ κ ℝ) Z)ᴴ * (M - ε • Ξ) * fromRows (1 : Matrix κ κ ℝ) Z =
        (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z := by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hZ, smul_zero,
      sub_zero]
  rwa [hid] at hcongr

private lemma matrixFinsler_forward_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [Nonempty κ] {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : (-M₂₂).PosSemidef) (hΞ₂₂ : (-Ξ₂₂).PosSemidef)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ)
    (hImp : ∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
  classical
  obtain ⟨G, hP, hΞG⟩ := hG
  have hM₂₂_symm : M₂₂.IsSymm := isSymm_of_neg_posSemidef hM₂₂
  have hΞ₂₂_symm : Ξ₂₂.IsSymm := isSymm_of_neg_posSemidef hΞ₂₂
  have hΞ₁₂ : Ξ₁₂ = Gᵀ * Ξ₂₂ := by
    have ht := congrArg Matrix.transpose hΞG
    simpa only [transpose_mul, transpose_transpose, hΞ₂₂_symm.eq] using ht.symm
  have hΞ₁₁_eq : Ξ₁₁ = Gᵀ * Ξ₂₂ * G := by
    calc Ξ₁₁ = Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ := sub_eq_zero.mp hΞ₁₁
      _ = (Gᵀ * Ξ₂₂) * Ξ₂₂.pinv * (Ξ₂₂ * G) := by rw [← hΞG, hΞ₁₂]
      _ = Gᵀ * (Ξ₂₂ * Ξ₂₂.pinv * Ξ₂₂) * G := by simp only [Matrix.mul_assoc]
      _ = Gᵀ * Ξ₂₂ * G := by rw [Ξ₂₂.mul_pinv_mul_self]
  have hΞ_factor :
      fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ =
        fromRows Gᵀ (1 : Matrix ι ι ℝ) * Ξ₂₂ * fromCols G (1 : Matrix ι ι ℝ) := by
    rw [fromRows_mul, fromRows_mul_fromCols, hΞ₁₁_eq, ← hΞG, hΞ₁₂]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hΞ_quad (Z : Matrix ι κ ℝ) :
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z =
        (G + Z)ᵀ * Ξ₂₂ * (G + Z) := by
    rw [hΞ_factor, transpose_fromRows, transpose_one]
    have hL : fromCols (1 : Matrix κ κ ℝ) Zᵀ * fromRows Gᵀ (1 : Matrix ι ι ℝ) = (G + Z)ᵀ := by
      rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, transpose_add]
    have hR : fromCols G (1 : Matrix ι ι ℝ) * fromRows (1 : Matrix κ κ ℝ) Z = G + Z := by
      rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.one_mul]
    calc fromCols (1 : Matrix κ κ ℝ) Zᵀ *
            (fromRows Gᵀ (1 : Matrix ι ι ℝ) * Ξ₂₂ * fromCols G (1 : Matrix ι ι ℝ)) *
            fromRows (1 : Matrix κ κ ℝ) Z
        = (fromCols (1 : Matrix κ κ ℝ) Zᵀ * fromRows Gᵀ (1 : Matrix ι ι ℝ)) * Ξ₂₂ *
            (fromCols G (1 : Matrix ι ι ℝ) * fromRows (1 : Matrix κ κ ℝ) Z) := by
              simp only [Matrix.mul_assoc]
      _ = (G + Z)ᵀ * Ξ₂₂ * (G + Z) := by rw [hL, hR]
  have hker : ∀ v : ι → ℝ, Ξ₂₂ *ᵥ v = 0 → M₂₂ *ᵥ v = 0 := by
    intro v hv
    let k₀ : κ := Classical.arbitrary κ
    let u : κ → ℝ := Pi.single k₀ 1
    have hu_dot : u ⬝ᵥ u = 1 := by simp [u]
    have hquad_nonneg : ∀ t : ℝ, 0 ≤
        (v ⬝ᵥ M₂₂ *ᵥ v) * t ^ 2 + (-2 * (v ⬝ᵥ M₂₂ *ᵥ (G *ᵥ u))) * t +
          (u ⬝ᵥ M₁₁ *ᵥ u + (G *ᵥ u) ⬝ᵥ M₂₂ *ᵥ (G *ᵥ u)) := by
      intro t
      let Z : Matrix ι κ ℝ := -G + t • vecMulVec v u
      have hGZ : G + Z = t • vecMulVec v u := by
        dsimp [Z]
        abel
      have hΞZ : (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 := by
        have hzero : vecMulVec (0 : ι → ℝ) u = 0 := by
          ext i j
          simp [vecMulVec]
        rw [hΞ_quad Z, hGZ, Matrix.mul_smul, Matrix.mul_assoc (t • vecMulVec v u)ᵀ,
          mulVec_vecMulVec, hv, hzero, Matrix.mul_zero, smul_zero]
      have hMZ : ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef :=
        hImp Z hΞZ
      rw [fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows] at hMZ
      have hpos := hMZ.dotProduct_mulVec_nonneg u
      have hZu : Z *ᵥ u = -(G *ᵥ u) + t • v := by
        dsimp [Z]
        rw [add_mulVec, neg_mulVec, smul_mulVec, vecMulVec_mulVec_real, hu_dot, one_smul]
      have hsymm_term : (G *ᵥ u) ⬝ᵥ M₂₂ *ᵥ v = v ⬝ᵥ M₂₂ *ᵥ (G *ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM₂₂_symm.eq, dotProduct_comm]
      have hZquad : u ⬝ᵥ (Zᵀ * M₂₂ * Z) *ᵥ u = (Z *ᵥ u) ⬝ᵥ M₂₂ *ᵥ (Z *ᵥ u) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose]
      have hcalc :
          u ⬝ᵥ (M₁₁ + Zᵀ * M₂₂ * Z) *ᵥ u =
            (v ⬝ᵥ M₂₂ *ᵥ v) * t ^ 2 + (-2 * (v ⬝ᵥ M₂₂ *ᵥ (G *ᵥ u))) * t +
              (u ⬝ᵥ M₁₁ *ᵥ u + (G *ᵥ u) ⬝ᵥ M₂₂ *ᵥ (G *ᵥ u)) := by
        rw [add_mulVec, dotProduct_add, hZquad, hZu, mulVec_add, mulVec_neg, mulVec_smul]
        simp only [dotProduct_add, add_dotProduct, dotProduct_neg, neg_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm_term]
        ring
      rw [← hcalc]
      simpa only [star_trivial] using hpos
    have hv_nonneg : 0 ≤ v ⬝ᵥ M₂₂ *ᵥ v := nonneg_quad_lead_coeff hquad_nonneg
    have hv_neg_nonneg : 0 ≤ star v ⬝ᵥ (-M₂₂) *ᵥ v := hM₂₂.dotProduct_mulVec_nonneg v
    have hv_zero : star v ⬝ᵥ (-M₂₂) *ᵥ v = 0 := by
      simp only [star_trivial, neg_mulVec, dotProduct_neg] at hv_neg_nonneg ⊢
      linarith
    have hneg_mul : (-M₂₂) *ᵥ v = 0 := hM₂₂.dotProduct_mulVec_zero_iff.mp hv_zero
    simpa only [neg_mulVec, neg_eq_zero] using hneg_mul
  let P : Matrix κ κ ℝ := M₁₁ + Gᵀ * M₂₂ * G
  let R₀ : Matrix ι ι ℝ := -M₂₂ + M₂₂ * G * P⁻¹ * Gᵀ * M₂₂
  have hP_symm : P.IsSymm :=
    hM₁₁.add (by rw [IsSymm]; simp only [transpose_mul, transpose_transpose, hM₂₂_symm.eq,
      Matrix.mul_assoc])
  have hR₀_symm : R₀.IsSymm := by
    have hPinv : P⁻¹.IsSymm := hP_symm.inv
    have hMG_symm : (M₂₂ * G * P⁻¹ * Gᵀ * M₂₂).IsSymm := by
      rw [IsSymm]
      simp only [transpose_mul, transpose_transpose, hM₂₂_symm.eq, hPinv.eq, Matrix.mul_assoc]
    exact hM₂₂_symm.neg.add hMG_symm
  have hker₀ : ∀ v : ι → ℝ, (-Ξ₂₂) *ᵥ v = 0 → R₀ *ᵥ v = 0 := by
    intro v hv
    have hv' : Ξ₂₂ *ᵥ v = 0 := by simpa only [neg_mulVec, neg_eq_zero] using hv
    have hMv : M₂₂ *ᵥ v = 0 := hker v hv'
    dsimp [R₀]
    rw [add_mulVec, neg_mulVec, hMv, neg_zero, zero_add, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMv]
    simp only [mulVec_zero]
  obtain ⟨ε, hε_pos, hε_psd⟩ :=
    hΞ₂₂.exists_pos_smul_sub_posSemidef_of_ker_subset hR₀_symm hker₀
  refine ⟨ε, hε_pos, ?_⟩
  let S : Matrix ι ι ℝ := M₂₂ - ε • Ξ₂₂
  let Y : Matrix κ ι ℝ := -Gᵀ * M₂₂
  have hYT : Yᵀ = -M₂₂ * G := by
    dsimp [Y]
    rw [transpose_mul, transpose_neg, transpose_transpose, hM₂₂_symm.eq, Matrix.mul_neg,
      Matrix.neg_mul]
  have hSchur_eq : S - Yᵀ * P⁻¹ * Y = ε • (-Ξ₂₂) - R₀ := by
    rw [hYT]
    dsimp [S, Y, R₀]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg, Matrix.mul_assoc]
    abel
  have hSchur_psd : (S - Yᵀ * P⁻¹ * Y).PosSemidef := by
    rw [hSchur_eq]
    exact hε_psd
  have hBlock_psd : (fromBlocks P Y Yᵀ S).PosSemidef :=
    (PosSemidef.fromBlocks_transpose_iff_of_posDef₁₁ hP Y S).mpr hSchur_psd
  let U : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := blockUpperShear (-Gᵀ)
  have hU : IsUnit U := (blockUpperShearUnit (-Gᵀ)).isUnit
  have hU_star : star U = blockLowerShear (-G) := by
    change Uᴴ = blockLowerShear (-G)
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp [U]
    rw [transpose_blockUpperShear, transpose_neg, transpose_transpose]
  have hcongr : U * (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂) * star U =
      fromBlocks P Y Yᵀ S := by
    rw [hU_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hM_congr : U * fromBlocks M₁₁ 0 0 M₂₂ * blockLowerShear (-G) =
        fromBlocks P Y Yᵀ M₂₂ := by
      dsimp [U, P, Y]
      rw [hYT, blockUpperShear_def, blockLowerShear_def]
      simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]
    have hΞ_congr : U * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ * blockLowerShear (-G) =
        fromBlocks 0 0 0 Ξ₂₂ := by
      dsimp [U]
      have hU_fromRows : U * fromRows Gᵀ (1 : Matrix ι ι ℝ) = fromRows 0 1 := by
        dsimp [U]
        rw [blockUpperShear_def]
        simp only [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
          add_neg_cancel, zero_add]
      have hfromCols_UT :
          fromCols G (1 : Matrix ι ι ℝ) * blockLowerShear (-G) = fromCols 0 1 := by
        rw [blockLowerShear_def]
        simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
          Matrix.mul_neg, add_neg_cancel, zero_add]
      rw [hΞ_factor]
      have hassoc :
          U * (fromRows Gᵀ (1 : Matrix ι ι ℝ) * Ξ₂₂ * fromCols G (1 : Matrix ι ι ℝ)) *
              blockLowerShear (-G) =
            (U * fromRows Gᵀ (1 : Matrix ι ι ℝ)) * Ξ₂₂ *
              (fromCols G (1 : Matrix ι ι ℝ) * blockLowerShear (-G)) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hU_fromRows, hfromCols_UT, fromRows_mul, fromRows_mul_fromCols]
      simp
    rw [hM_congr, hΞ_congr]
    ext (i | i) (j | j) <;> simp [S]
  rw [← Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, hcongr]
  exact hBlock_psd

/-- **van Waarde--Camlibel Matrix Finsler's Lemma (strictly positive multiplier)**:
for `M := fromBlocks M₁₁ 0 0 M₂₂` and `Ξ := fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂` with `[Nonempty κ]`,
`M₁₁.IsSymm`, `(-M₂₂).PosSemidef`, `(-Ξ₂₂).PosSemidef`, `Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0`, and
generalized Slater feasibility `∃ G, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ`, the quadratic
matrix implication `(fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * Ξ * fromRows (1 : Matrix κ κ ℝ) Z = 0 →`
`((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef` holds for all
`Z : Matrix ι κ ℝ` if and only if there exists `ε > 0` such that `(M - ε • Ξ).PosSemidef`. -/
theorem matrixFinsler_pos_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [Nonempty κ]
    {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : (-M₂₂).PosSemidef) (hΞ₂₂ : (-Ξ₂₂).PosSemidef)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) ↔
      ∃ ε : ℝ, 0 < ε ∧ (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef :=
  ⟨matrixFinsler_forward_pos hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG,
    fun ⟨ε, _, hε⟩ Z hZ ↦ matrixFinsler_backward ⟨ε, hε⟩ Z hZ⟩

/-- **van Waarde--Camlibel Matrix Finsler's Lemma**:
for `M := fromBlocks M₁₁ 0 0 M₂₂` and `Ξ := fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂` with `[Nonempty κ]`,
`M₁₁.IsSymm`, `(-M₂₂).PosSemidef`, `(-Ξ₂₂).PosSemidef`, `Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0`, and
generalized Slater feasibility `∃ G, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ`, the quadratic
matrix implication `(fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * Ξ * fromRows (1 : Matrix κ κ ℝ) Z = 0 →`
`((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef` holds for all
`Z : Matrix ι κ ℝ` if and only if there exists `ε : ℝ` such that `(M - ε • Ξ).PosSemidef`. -/
theorem matrixFinsler_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [Nonempty κ]
    {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : (-M₂₂).PosSemidef) (hΞ₂₂ : (-Ξ₂₂).PosSemidef)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) ↔
      ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef :=
  ⟨fun hImp ↦ let ⟨ε, _, hε⟩ := (matrixFinsler_pos_iff hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG).mp hImp; ⟨ε, hε⟩,
    fun hLMI Z hZ ↦ matrixFinsler_backward hLMI Z hZ⟩

private lemma fromBlocks_eq_of_isSymm_offDiag_zero {κ ι : Type*} {M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ}
    (hM : M.IsSymm) (hM₁₂ : M.toBlocks₁₂ = 0) :
    fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
  have hM₂₁ : M.toBlocks₂₁ = 0 := by
    ext i j
    calc M.toBlocks₂₁ i j = M (Sum.inr i) (Sum.inl j) := rfl
      _ = M (Sum.inl j) (Sum.inr i) := hM.apply _ _
      _ = M.toBlocks₁₂ j i := rfl
      _ = 0 := by rw [hM₁₂]; rfl
  simpa only [hM₁₂, hM₂₁] using fromBlocks_toBlocks M

private lemma fromBlocks_eq_of_isSymm {κ ι : Type*} {Ξ : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ}
    (hΞ : Ξ.IsSymm) :
    fromBlocks Ξ.toBlocks₁₁ Ξ.toBlocks₁₂ Ξ.toBlocks₁₂ᵀ Ξ.toBlocks₂₂ = Ξ := by
  have hΞ₂₁ : Ξ.toBlocks₁₂ᵀ = Ξ.toBlocks₂₁ := by
    ext i j
    calc Ξ.toBlocks₁₂ᵀ i j = Ξ (Sum.inl j) (Sum.inr i) := rfl
      _ = Ξ (Sum.inr i) (Sum.inl j) := hΞ.apply _ _
      _ = Ξ.toBlocks₂₁ i j := rfl
  simpa only [hΞ₂₁] using fromBlocks_toBlocks Ξ

/-- **van Waarde--Camlibel Matrix Finsler's Lemma (block-partitioned `Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ`
form, strictly positive multiplier)**: direct symmetric-block formulation in terms of `toBlocks`.
-/
theorem matrixFinsler_blocks_pos_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [Nonempty κ] {M Ξ : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ}
    (hM : M.IsSymm) (hM₁₂ : M.toBlocks₁₂ = 0) (hM₂₂ : (-M.toBlocks₂₂).PosSemidef)
    (hΞ : Ξ.IsSymm) (hΞ₂₂ : (-Ξ.toBlocks₂₂).PosSemidef)
    (hΞ₁₁ : Ξ.toBlocks₁₁ - Ξ.toBlocks₁₂ * Ξ.toBlocks₂₂.pinv * Ξ.toBlocks₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ,
      (M.toBlocks₁₁ + Gᵀ * M.toBlocks₂₂ * G).PosDef ∧ Ξ.toBlocks₂₂ * G = Ξ.toBlocks₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * Ξ * fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) ↔
      ∃ ε : ℝ, 0 < ε ∧ (M - ε • Ξ).PosSemidef := by
  have hM₁₁ : M.toBlocks₁₁.IsSymm := by
    ext i j
    exact hM.apply (Sum.inl i) (Sum.inl j)
  have hMeq := fromBlocks_eq_of_isSymm_offDiag_zero hM hM₁₂
  have hΞeq := fromBlocks_eq_of_isSymm hΞ
  have h := matrixFinsler_pos_iff hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG
  simpa only [hMeq, hΞeq] using h

/-- **van Waarde--Camlibel Matrix Finsler's Lemma (block-partitioned `Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ`
form)**: direct symmetric-block formulation in terms of `toBlocks`. -/
theorem matrixFinsler_blocks_iff {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [Nonempty κ] {M Ξ : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ}
    (hM : M.IsSymm) (hM₁₂ : M.toBlocks₁₂ = 0) (hM₂₂ : (-M.toBlocks₂₂).PosSemidef)
    (hΞ : Ξ.IsSymm) (hΞ₂₂ : (-Ξ.toBlocks₂₂).PosSemidef)
    (hΞ₁₁ : Ξ.toBlocks₁₁ - Ξ.toBlocks₁₂ * Ξ.toBlocks₂₂.pinv * Ξ.toBlocks₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ,
      (M.toBlocks₁₁ + Gᵀ * M.toBlocks₂₂ * G).PosDef ∧ Ξ.toBlocks₂₂ * G = Ξ.toBlocks₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * Ξ * fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        ((fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * M * fromRows (1 : Matrix κ κ ℝ) Z).PosSemidef) ↔
      ∃ ε : ℝ, (M - ε • Ξ).PosSemidef := by
  have hM₁₁ : M.toBlocks₁₁.IsSymm := by
    ext i j
    exact hM.apply (Sum.inl i) (Sum.inl j)
  have hMeq := fromBlocks_eq_of_isSymm_offDiag_zero hM hM₁₂
  have hΞeq := fromBlocks_eq_of_isSymm hΞ
  have h := matrixFinsler_iff hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁ hG
  simpa only [hMeq, hΞeq] using h

end MatrixFinsler

section MatrixOrderBridge

open scoped MatrixOrder

private lemma le_zero_iff_neg_posSemidef {n : Type*} {A : Matrix n n ℝ} :
    A ≤ 0 ↔ (-A).PosSemidef := by
  rw [Matrix.le_iff, zero_sub]

/-- **Loewner-order Matrix Finsler's Lemma (strictly positive multiplier)**: restatement of
`Matrix.matrixFinsler_pos_iff` using `MatrixOrder` inequalities `M₂₂ ≤ 0`, `Ξ₂₂ ≤ 0`, and
`ε • Ξ ≤ M`. -/
theorem matrixFinsler_pos_iff_of_le_zero {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [Nonempty κ] {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : M₂₂ ≤ 0) (hΞ₂₂ : Ξ₂₂ ≤ 0)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        0 ≤ (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z) ↔
      ∃ ε : ℝ, 0 < ε ∧ ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ ≤ fromBlocks M₁₁ 0 0 M₂₂ := by
  have hM₂₂' : (-M₂₂).PosSemidef := le_zero_iff_neg_posSemidef.mp hM₂₂
  have hΞ₂₂' : (-Ξ₂₂).PosSemidef := le_zero_iff_neg_posSemidef.mp hΞ₂₂
  simpa only [Matrix.nonneg_iff_posSemidef, Matrix.le_iff, sub_zero] using
    matrixFinsler_pos_iff hM₁₁ hM₂₂' hΞ₂₂' hΞ₁₁ hG

/-- **Loewner-order Matrix Finsler's Lemma**: restatement of `Matrix.matrixFinsler_iff` using
`MatrixOrder` inequalities `M₂₂ ≤ 0`, `Ξ₂₂ ≤ 0`, and `ε • Ξ ≤ M`. -/
theorem matrixFinsler_iff_of_le_zero {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [Nonempty κ] {M₁₁ : Matrix κ κ ℝ} {M₂₂ : Matrix ι ι ℝ}
    {Ξ₁₁ : Matrix κ κ ℝ} {Ξ₁₂ : Matrix κ ι ℝ} {Ξ₂₂ : Matrix ι ι ℝ}
    (hM₁₁ : M₁₁.IsSymm) (hM₂₂ : M₂₂ ≤ 0) (hΞ₂₂ : Ξ₂₂ ≤ 0)
    (hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0)
    (hG : ∃ G : Matrix ι κ ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) :
    (∀ Z : Matrix ι κ ℝ,
      (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z = 0 →
        0 ≤ (fromRows (1 : Matrix κ κ ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix κ κ ℝ) Z) ↔
      ∃ ε : ℝ, ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ ≤ fromBlocks M₁₁ 0 0 M₂₂ := by
  have hM₂₂' : (-M₂₂).PosSemidef := le_zero_iff_neg_posSemidef.mp hM₂₂
  have hΞ₂₂' : (-Ξ₂₂).PosSemidef := le_zero_iff_neg_posSemidef.mp hΞ₂₂
  simpa only [Matrix.nonneg_iff_posSemidef, Matrix.le_iff, sub_zero] using
    matrixFinsler_iff hM₁₁ hM₂₂' hΞ₂₂' hΞ₁₁ hG

end MatrixOrderBridge

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` and `Empty` -/

section Witnesses

private lemma neg_fin_two_proj_posSemidef :
    (-(diagonal (![-1, 0] : Fin 2 → ℝ))).PosSemidef := by
  have h : -(diagonal (![-1, 0] : Fin 2 → ℝ)) = diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact zero_le_one
  · exact le_rfl

private lemma pinv_diagonal_neg_one_zero :
    (diagonal (![-1, 0] : Fin 2 → ℝ)).pinv = diagonal (![-1, 0] : Fin 2 → ℝ) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hsq : diagonal (![-1, 0] : Fin 2 → ℝ) * diagonal (![-1, 0] : Fin 2 → ℝ) =
      diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : diagonal (![-1, 0] : Fin 2 → ℝ) * diagonal (![-1, 0] : Fin 2 → ℝ) *
      diagonal (![-1, 0] : Fin 2 → ℝ) = diagonal (![-1, 0] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hHerm : (diagonal (![1, 0] : Fin 2 → ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact isSymm_diagonal _
  refine ⟨hmul, hmul, ?_, ?_⟩
  · rw [hsq]; exact hHerm
  · rw [hsq]; exact hHerm

/-- **Nontrivial `Fin 2` witness for the Matrix Finsler Lemma**: with singular nonzero
`Ξ₂₂ = diagonal ![-1, 0]` and nonzero `M₂₂ = diagonal ![-1, 0]`, `M₁₁ = 2 • 1`,
`Ξ₁₁ = diagonal ![-1, 0]`, and `Ξ₁₂ = diagonal ![1, 0]`, all hypotheses of
`Matrix.matrixFinsler_pos_iff` hold (witnessed by `G = diagonal ![-1, 0]`), the quadratic
implication holds for every `Z`, and `(M - ε • Ξ).PosSemidef` holds at `ε = 2`. -/
theorem exists_matrixFinsler_witness_fin_two :
    ∃ (M₁₁ M₂₂ Ξ₁₁ Ξ₁₂ Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Ξ₂₂ ≠ 0 ∧ Ξ₂₂.det = 0 ∧ M₂₂ ≠ 0 ∧
      M₁₁.IsSymm ∧ (-M₂₂).PosSemidef ∧ (-Ξ₂₂).PosSemidef ∧
      Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 ∧
      (∃ G : Matrix (Fin 2) (Fin 2) ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
          ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef) ∧
      (∃ ε : ℝ, 0 < ε ∧
        (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef) := by
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  let Ξ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  let Ξ₁₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  have hΞ₂₂_ne : Ξ₂₂ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Ξ₂₂] at h00
  have hΞ₂₂_det : Ξ₂₂.det = 0 := by simp [Ξ₂₂, det_diagonal]
  have hM₂₂_ne : M₂₂ ≠ 0 := hΞ₂₂_ne
  have hM₁₁_symm : M₁₁.IsSymm := isSymm_diagonal _
  have hM₂₂_psd : (-M₂₂).PosSemidef := neg_fin_two_proj_posSemidef
  have hΞ₂₂_psd : (-Ξ₂₂).PosSemidef := neg_fin_two_proj_posSemidef
  have hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 := by
    dsimp [Ξ₁₁, Ξ₁₂, Ξ₂₂]
    rw [pinv_diagonal_neg_one_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hG : ∃ G : Matrix (Fin 2) (Fin 2) ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ := by
    refine ⟨diagonal ![-1, 0], ?_, ?_⟩
    · have hsum : M₁₁ + (diagonal (![-1, 0] : Fin 2 → ℝ))ᵀ * M₂₂ * diagonal ![-1, 0] =
          diagonal ![1, 2] := by
        ext i j
        (fin_cases i <;> fin_cases j <;> simp [M₁₁, M₂₂]); norm_num
      rw [hsum, posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Ξ₂₂, Ξ₁₂]
  have hε₂ : (fromBlocks M₁₁ 0 0 M₂₂ - (2 : ℝ) • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
    have hP : (M₁₁ - (2 : ℝ) • Ξ₁₁).PosDef := by
      have hPe : M₁₁ - (2 : ℝ) • Ξ₁₁ = diagonal ![4, 2] := by
        ext i j
        (fin_cases i <;> fin_cases j <;> simp [M₁₁, Ξ₁₁]); norm_num
      rw [hPe, posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have hsplit : fromBlocks M₁₁ 0 0 M₂₂ - (2 : ℝ) • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ =
        fromBlocks (M₁₁ - (2 : ℝ) • Ξ₁₁) (-(2 : ℝ) • Ξ₁₂) (-(2 : ℝ) • Ξ₁₂)ᵀ
          (M₂₂ - (2 : ℝ) • Ξ₂₂) := by
      ext (i | i) (j | j) <;> simp [transpose_apply]
    rw [hsplit, PosSemidef.fromBlocks_transpose_iff_of_posDef₁₁ hP]
    have hschur : (M₂₂ - (2 : ℝ) • Ξ₂₂) -
        (-(2 : ℝ) • Ξ₁₂)ᵀ * (M₁₁ - (2 : ℝ) • Ξ₁₁)⁻¹ * (-(2 : ℝ) • Ξ₁₂) = 0 := by
      have hPe : M₁₁ - (2 : ℝ) • Ξ₁₁ = diagonal ![4, 2] := by
        ext i j
        (fin_cases i <;> fin_cases j <;> simp [M₁₁, Ξ₁₁]); norm_num
      have hPinv : (diagonal (![4, 2] : Fin 2 → ℝ))⁻¹ = diagonal ![1 / 4, 1 / 2] := by
        refine inv_eq_right_inv ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hPe, hPinv]
      ext i j
      (fin_cases i <;> fin_cases j <;> simp [M₂₂, Ξ₂₂, Ξ₁₂]); norm_num
    rw [hschur]
    exact PosSemidef.zero
  have hImp : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
        ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef :=
    (matrixFinsler_pos_iff hM₁₁_symm hM₂₂_psd hΞ₂₂_psd hΞ₁₁ hG).mpr ⟨2, by norm_num, hε₂⟩
  exact ⟨M₁₁, M₂₂, Ξ₁₁, Ξ₁₂, Ξ₂₂, hΞ₂₂_ne, hΞ₂₂_det, hM₂₂_ne, hM₁₁_symm, hM₂₂_psd,
    hΞ₂₂_psd, hΞ₁₁, hG, hImp, ⟨2, by norm_num, hε₂⟩⟩

/-- **Sharpness of `[Nonempty κ]` in `Matrix.matrixFinsler_iff`**: when `κ = Empty` and
`ι = Fin 2`, taking `M₂₂ = -1` and `Ξ₂₂ = 0` satisfies every matrix hypothesis and the implication
over `Z : Matrix (Fin 2) Empty ℝ` holds vacuously, yet `(M - ε • Ξ).PosSemidef` fails for every
`ε : ℝ`. -/
theorem exists_not_matrixFinsler_without_nonempty_sharpness :
    ∃ (M₁₁ : Matrix Empty Empty ℝ) (M₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (Ξ₁₁ : Matrix Empty Empty ℝ) (Ξ₁₂ : Matrix Empty (Fin 2) ℝ)
      (Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁.IsSymm ∧ (-M₂₂).PosSemidef ∧ (-Ξ₂₂).PosSemidef ∧
      Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 ∧
      (∃ G : Matrix (Fin 2) Empty ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) ∧
      (∀ Z : Matrix (Fin 2) Empty ℝ,
        (fromRows (1 : Matrix Empty Empty ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
            fromRows (1 : Matrix Empty Empty ℝ) Z = 0 →
          ((fromRows (1 : Matrix Empty Empty ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
            fromRows (1 : Matrix Empty Empty ℝ) Z).PosSemidef) ∧
      ¬ ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
  refine ⟨0, -1, 0, 0, 0, isSymm_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_neg] using (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  · simpa only [neg_zero] using (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  · simp
  · refine ⟨0, PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (by ext i; exact i.elim))
        fun x hx ↦ absurd (funext fun e ↦ e.elim) hx,
      by simp⟩
  · intro Z _
    exact PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i; exact i.elim))
      fun x ↦ by
        have hx : x = 0 := funext fun e ↦ e.elim
        simp [hx]
  · rintro ⟨ε, hε⟩
    have hdiag := hε.diag_nonneg (i := Sum.inr (0 : Fin 2))
    simp at hdiag
    linarith

/-- **Sharpness of strict Slater feasibility `(M₁₁ + Gᵀ * M₂₂ * G).PosDef`**: on `Fin 2`, taking
`M₁₁ = 1`, `M₂₂ = -1`, `Ξ₁₁ = -1`, `Ξ₁₂ = -1`, and `Ξ₂₂ = -1`, the weak Slater condition
`(M₁₁ + Gᵀ * M₂₂ * G).PosSemidef` holds at `G = 1` (yielding `0`) and the quadratic implication
holds for all `Z : Matrix (Fin 2) (Fin 2) ℝ` (only `Z = -1` is feasible, where the objective is
`0`), yet `¬ (M - ε • Ξ).PosSemidef` for every `ε : ℝ`. -/
theorem exists_not_matrixFinsler_slater_sharpness_fin_two :
    ∃ (M₁₁ M₂₂ Ξ₁₁ Ξ₁₂ Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁.IsSymm ∧ (-M₂₂).PosSemidef ∧ (-Ξ₂₂).PosSemidef ∧
      Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 ∧
      (∃ G : Matrix (Fin 2) (Fin 2) ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosSemidef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
          ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef) ∧
      ¬ ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
  let Ξ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := -1
  let Ξ₁₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
  let Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hM₁₁_symm : M₁₁.IsSymm := isSymm_one
  have hM₂₂_psd : (-M₂₂).PosSemidef := by
    simpa only [M₂₂, neg_neg] using (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  have hΞ₂₂_pinv : Ξ₂₂.pinv = -1 := by
    have hU : IsUnit Ξ₂₂ := isUnit_one.neg
    refine (Matrix.IsUnit.pinv_eq_inv hU).trans ?_
    change (-1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = -1
    exact inv_eq_right_inv (by simp)
  have hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 := by
    dsimp [Ξ₁₁, Ξ₁₂]
    rw [hΞ₂₂_pinv]
    simp
  have hG_weak : ∃ G : Matrix (Fin 2) (Fin 2) ℝ,
      (M₁₁ + Gᵀ * M₂₂ * G).PosSemidef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ := by
    refine ⟨1, ?_, by simp [Ξ₂₂, Ξ₁₂]⟩
    simpa [M₁₁, M₂₂] using (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  have hImp : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
        ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef := by
    intro Z hZ
    rw [fromRows_one_transpose_mul_fromBlocks_mul_fromRows] at hZ
    have hZ_eq : Z = -1 := by
      have hsum : ∀ j : Fin 2, ∑ i : Fin 2, (1 + Z) i j ^ 2 = 0 := by
        intro j
        have hjj := congrFun (congrFun hZ j) j
        rw [Matrix.zero_apply] at hjj
        have hexp :
            (Ξ₁₁ + Ξ₁₂ * Z + Zᵀ * Ξ₁₂ᵀ + Zᵀ * Ξ₂₂ * Z) j j =
              -(∑ i : Fin 2, (1 + Z) i j ^ 2) := by
          simp only [Ξ₁₁, Ξ₁₂, Ξ₂₂, transpose_neg, transpose_one, Matrix.add_apply,
            Matrix.neg_apply, Matrix.one_apply, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
            Matrix.mul_one, Fin.sum_univ_two, Matrix.mul_apply, transpose_apply]
          fin_cases j <;> simp <;> ring
        linarith
      have h1Z : 1 + Z = 0 := by
        ext i j
        simp only [Matrix.zero_apply]
        have hs := hsum j
        rw [Fin.sum_univ_two] at hs
        fin_cases i <;> dsimp
        · have h0 : (1 + Z) 0 j = 0 := by nlinarith [sq_nonneg ((1 + Z) 1 j)]
          exact h0
        · have h1 : (1 + Z) 1 j = 0 := by nlinarith [sq_nonneg ((1 + Z) 0 j)]
          exact h1
      exact eq_neg_of_add_eq_zero_right h1Z
    subst hZ_eq
    rw [fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows]
    simpa [M₁₁, M₂₂] using (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  refine ⟨M₁₁, M₂₂, Ξ₁₁, Ξ₁₂, Ξ₂₂, hM₁₁_symm, hM₂₂_psd, hM₂₂_psd, hΞ₁₁, hG_weak, hImp, ?_⟩
  rintro ⟨ε, hε⟩
  by_cases hsign : 0 ≤ ε
  · let v : Fin 2 ⊕ Fin 2 → ℝ := ![ε, 0] ⊕ᵥ ![-(ε + 1), 0]
    have hv := hε.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hv
    have hval : v ⬝ᵥ (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂) *ᵥ v =
        -(1 + ε) := by
      simp [v, M₁₁, M₂₂, Ξ₁₁, Ξ₁₂, Ξ₂₂, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hval] at hv
    linarith
  · let v : Fin 2 ⊕ Fin 2 → ℝ := (0 : Fin 2 → ℝ) ⊕ᵥ ![1, 0]
    have hv := hε.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hv
    have hval : v ⬝ᵥ (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂) *ᵥ v =
        -1 + ε := by
      simp [v, M₁₁, M₂₂, Ξ₁₁, Ξ₁₂, Ξ₂₂, dotProduct, mulVec, Fin.sum_univ_two]
    rw [hval] at hv
    linarith

/-- **Kernel-inclusion sharpness counterexample on `Fin 2`**: when `M₁₁ = diagonal ![2, 2]`,
`M₂₂ = -1` (so `ker M₂₂ = {0}`), `Ξ₂₂ = diagonal ![-1, 0]` (so `ker Ξ₂₂ ⊈ ker M₂₂`),
`Ξ₁₁ = diagonal ![-1, 0]`, and `Ξ₁₂ = diagonal ![1, 0]`, every standing hypothesis of
`Matrix.matrixFinsler_iff` holds (with `G = diagonal ![-1, 0]`), yet both the quadratic
implication and the LMI `∃ ε, (M - ε • Ξ).PosSemidef` fail. -/
theorem exists_not_matrixFinsler_kernel_sharpness_fin_two :
    ∃ (M₁₁ M₂₂ Ξ₁₁ Ξ₁₂ Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁₁.IsSymm ∧ (-M₂₂).PosSemidef ∧ (-Ξ₂₂).PosSemidef ∧
      Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 ∧
      (∃ G : Matrix (Fin 2) (Fin 2) ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ) ∧
      ¬ (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
          ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
            fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef) ∧
      ¬ ∃ ε : ℝ, (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  let M₂₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
  let Ξ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  let Ξ₁₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let Ξ₂₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 0]
  have hM₁₁_symm : M₁₁.IsSymm := isSymm_diagonal _
  have hM₂₂_psd : (-M₂₂).PosSemidef := by
    simpa only [M₂₂, neg_neg] using (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  have hΞ₂₂_psd : (-Ξ₂₂).PosSemidef := neg_fin_two_proj_posSemidef
  have hΞ₁₁ : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 := by
    dsimp [Ξ₁₁, Ξ₁₂, Ξ₂₂]
    rw [pinv_diagonal_neg_one_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hG : ∃ G : Matrix (Fin 2) (Fin 2) ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ := by
    refine ⟨diagonal ![-1, 0], ?_, ?_⟩
    · have hsum : M₁₁ + (diagonal (![-1, 0] : Fin 2 → ℝ))ᵀ * M₂₂ * diagonal ![-1, 0] =
          diagonal ![1, 2] := by
        ext i j
        (fin_cases i <;> fin_cases j <;> simp [M₁₁, M₂₂]); norm_num
      rw [hsum, posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Ξ₂₂, Ξ₁₂]
  have hnot_LMI : ¬ ∃ ε : ℝ,
      (fromBlocks M₁₁ 0 0 M₂₂ - ε • fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
    rintro ⟨ε, hε⟩
    have hdiag := hε.diag_nonneg (i := Sum.inr (1 : Fin 2))
    simp [M₂₂, Ξ₂₂] at hdiag
    norm_num at hdiag
  have hnot_Imp : ¬ (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      (fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = 0 →
        ((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) Z).PosSemidef) := fun hImp ↦
    hnot_LMI ((matrixFinsler_iff hM₁₁_symm hM₂₂_psd hΞ₂₂_psd hΞ₁₁ hG).mp hImp)
  exact ⟨M₁₁, M₂₂, Ξ₁₁, Ξ₁₂, Ξ₂₂, hM₁₁_symm, hM₂₂_psd, hΞ₂₂_psd, hΞ₁₁, hG, hnot_Imp, hnot_LMI⟩

end Witnesses

end Matrix
