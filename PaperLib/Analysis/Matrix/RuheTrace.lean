/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDetDivergence.HermitianTrace
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Inverse Ruhe Trace Inequalities and Schur Compression Inverse Bounds

Extending `PaperLib.Analysis.Matrix.LogDetDivergence.HermitianTrace` and Mathlib's
`doublyStochastic` carrier for finite-dimensional Hermitian and positive definite matrices over an
`RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module develops:

1. **Doubly stochastic inverse Abel summation**: for `T ∈ doublyStochastic ℝ (Fin r)`, antitone
   `a : Fin r → ℝ`, and antitone strictly positive `b : Fin r → ℝ`,
   `∑ i, a i * (b i)⁻¹ ≤ ∑ i, ∑ j, T i j * (a j * (b i)⁻¹) ≤ ∑ i, a i * (b i.rev)⁻¹`.
2. **Ruhe's inverse-trace inequalities**: two-sided eigenvalue sandwiches
   `∑ i, λ↓ᵢ(P) * (λ↓ᵢ(S))⁻¹ ≤ RCLike.re (P * S⁻¹).trace ≤ ∑ i, λ↓ᵢ(P) * (λ↑ᵢ(S))⁻¹`
   for any Hermitian `P` and positive definite `S`, derived directly from the Hermitian product Ruhe
   bounds in `PaperLib.Analysis.Matrix.LogDetDivergence.HermitianTrace`.
3. **Schur compression inverse Loewner and trace bounds**: for `H.PosDef` and isometric
   `U : Matrix n k 𝕜` (`Uᴴ * U = 1`), `(Uᴴ * H * U).PosDef`,
   `U * (Uᴴ * H * U)⁻¹ * Uᴴ ≤ H⁻¹`, `(Uᴴ * H * U)⁻¹ ≤ Uᴴ * H⁻¹ * U`, and
   `RCLike.re ((Uᴴ * H * U)⁻¹).trace ≤ RCLike.re (H⁻¹).trace`.
4. **Concrete `Fin 2` witnesses**: strict non-commuting Ruhe inverse-trace witness, dual-endpoint
   equality witness, and strict Schur compression inverse witness.

## Main declarations

- `Matrix.sum_mul_inv_le_sum_doublyStochastic_of_antitone`,
  `Matrix.sum_doublyStochastic_mul_inv_le_of_antitone`.
- `Matrix.IsHermitian.sum_eigenvalues₀_mul_inv_le_re_trace_mul_inv`,
  `Matrix.IsHermitian.re_trace_mul_inv_le_sum_eigenvalues₀_mul_eigenvaluesInc_inv`.
- `Matrix.PosDef.conjTranspose_mul_mul_of_conjTranspose_mul_self_eq_one`,
  `Matrix.PosDef.mul_inv_conjTranspose_mul_le_inv`,
  `Matrix.PosDef.inv_conjTranspose_mul_le_conjTranspose_mul_inv`,
  `Matrix.PosDef.re_trace_inv_conjTranspose_mul_le`.
- `Matrix.exists_ruhe_trace_strict_fin_two`, `Matrix.exists_ruhe_trace_eq_fin_two`,
  `Matrix.exists_schur_compression_inv_strict_fin_two`.

## References

* Andreas Bock, Martin S. Andersen, *Preconditioner Design via the Bregman Divergence*,
  arXiv:2304.12162 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Doubly Stochastic Inverse Abel Summation -/

section DoublyStochasticInverseAbel

/-- **Doubly stochastic inverse-weight lower bound**: for `T ∈ doublyStochastic ℝ (Fin r)`,
antitone `a : Fin r → ℝ`, and antitone strictly positive `b : Fin r → ℝ`,
`∑ i, a i * (b i)⁻¹ ≤ ∑ i, ∑ j, T i j * (a j * (b i)⁻¹)`. -/
theorem sum_mul_inv_le_sum_doublyStochastic_of_antitone {r : ℕ}
    {T : Matrix (Fin r) (Fin r) ℝ} (hT : T ∈ doublyStochastic ℝ (Fin r))
    {a b : Fin r → ℝ} (ha : Antitone a) (hb : Antitone b) (hb_pos : ∀ i, 0 < b i) :
    ∑ i, a i * (b i)⁻¹ ≤ ∑ i, ∑ j, T i j * (a j * (b i)⁻¹) :=
  sum_mul_le_sum_doublyStochastic_of_antitone_monotone hT ha
    fun _ _ hij ↦ inv_anti₀ (hb_pos _) (hb hij)

/-- **Doubly stochastic inverse-weight upper bound**: for `T ∈ doublyStochastic ℝ (Fin r)`,
antitone `a : Fin r → ℝ`, and antitone strictly positive `b : Fin r → ℝ`,
`∑ i, ∑ j, T i j * (a j * (b i)⁻¹) ≤ ∑ i, a i * (b i.rev)⁻¹`. -/
theorem sum_doublyStochastic_mul_inv_le_of_antitone {r : ℕ}
    {T : Matrix (Fin r) (Fin r) ℝ} (hT : T ∈ doublyStochastic ℝ (Fin r))
    {a b : Fin r → ℝ} (ha : Antitone a) (hb : Antitone b) (hb_pos : ∀ i, 0 < b i) :
    ∑ i, ∑ j, T i j * (a j * (b i)⁻¹) ≤ ∑ i, a i * (b i.rev)⁻¹ := by
  have hc : Antitone (fun i : Fin r ↦ -(b i)⁻¹) := fun _ _ hij ↦
    neg_le_neg (inv_anti₀ (hb_pos _) (hb hij))
  have h := sum_mul_rev_le_sum_doublyStochastic_of_antitone hT ha hc
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

end DoublyStochasticInverseAbel

/-! ### 2. Ruhe's Inverse-Trace Inequalities -/

section RuheInverseTrace

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Ruhe's inverse-trace lower bound**: for Hermitian `P` and positive definite `S`,
`∑ i, λ↓ᵢ(P) * (λ↓ᵢ(S))⁻¹ ≤ RCLike.re (P * S⁻¹).trace`. -/
theorem IsHermitian.sum_eigenvalues₀_mul_inv_le_re_trace_mul_inv
    {P S : Matrix n n 𝕜} (hP : P.IsHermitian) (hS : S.PosDef) :
    ∑ i : Fin (Fintype.card n),
        hP.eigenvalues₀ i * (hS.isHermitian.eigenvalues₀ i)⁻¹ ≤
      RCLike.re (P * S⁻¹).trace := by
  simpa only [hS.eigenvaluesInc_inv] using
    PaperLib.Matrix.IsHermitian.sum_eigenvalues₀_mul_eigenvaluesInc_le_re_trace_mul
      hP hS.inv.isHermitian

/-- **Ruhe's inverse-trace upper bound**: for Hermitian `P` and positive definite `S`,
`RCLike.re (P * S⁻¹).trace ≤ ∑ i, λ↓ᵢ(P) * (λ↑ᵢ(S))⁻¹`. -/
theorem IsHermitian.re_trace_mul_inv_le_sum_eigenvalues₀_mul_eigenvaluesInc_inv
    {P S : Matrix n n 𝕜} (hP : P.IsHermitian) (hS : S.PosDef) :
    RCLike.re (P * S⁻¹).trace ≤
      ∑ i : Fin (Fintype.card n),
        hP.eigenvalues₀ i * (hS.isHermitian.eigenvaluesInc i)⁻¹ := by
  simpa only [hS.eigenvalues₀_inv] using
    PaperLib.Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀_mul hP hS.inv.isHermitian

end RuheInverseTrace

/-! ### 3. Schur Compression Inverse Loewner and Trace Bounds -/

section SchurCompressionInverse

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Finite k] [DecidableEq k]

/-- Compressing a positive definite matrix `H` by an isometric matrix `U` (`Uᴴ * U = 1`) yields
a positive definite matrix `Uᴴ * H * U`. -/
theorem PosDef.conjTranspose_mul_mul_of_conjTranspose_mul_self_eq_one
    {H : Matrix n n 𝕜} (hH : H.PosDef) {U : Matrix n k 𝕜} (hU : Uᴴ * U = 1) :
    (Uᴴ * H * U).PosDef := by
  cases nonempty_fintype k
  refine hH.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg (Uᴴ *ᵥ ·) hxy
  rwa [mulVec_mulVec, mulVec_mulVec, hU, one_mulVec, one_mulVec] at h

end SchurCompressionInverse

section SchurCompressionInverseBounds

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k] [DecidableEq n]

private lemma star_mulVec_hermitian {m p : Type*} [Fintype p]
    {M : Matrix m p 𝕜} (x : p → 𝕜) : star (M *ᵥ x) = star x ᵥ* Mᴴ := by
  ext i
  simp only [Pi.star_apply, mulVec, dotProduct, vecMul, conjTranspose_apply, star_sum, star_mul]

private lemma quad_form_inv_sub_proj_eq {H : Matrix n n 𝕜} (hH : H.PosDef)
    {U : Matrix n k 𝕜} (hU : Uᴴ * U = 1) (x : n → 𝕜) :
    let A := Uᴴ * H * U
    let w := H⁻¹ *ᵥ x - U *ᵥ (A⁻¹ *ᵥ (Uᴴ *ᵥ x))
    star x ⬝ᵥ (H⁻¹ - U * A⁻¹ * Uᴴ) *ᵥ x = star w ⬝ᵥ H *ᵥ w := by
  intro A w
  have hA : A.PosDef := hH.conjTranspose_mul_mul_of_conjTranspose_mul_self_eq_one hU
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let y : k → 𝕜 := A⁻¹ *ᵥ (Uᴴ *ᵥ x)
  have hHw : H *ᵥ w = x - (H * U) *ᵥ y := by
    simp only [w, y, mulVec_sub, mulVec_mulVec, mul_nonsing_inv H hHdet, one_mulVec,
      Matrix.mul_assoc]
  have hUHy : Uᴴ *ᵥ (H *ᵥ w) = 0 := by
    rw [hHw, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc]
    change Uᴴ *ᵥ x - A *ᵥ (A⁻¹ *ᵥ (Uᴴ *ᵥ x)) = 0
    rw [mulVec_mulVec, mul_nonsing_inv A hAdet, one_mulVec, sub_self]
  have hstar_Hinv : star (H⁻¹ *ᵥ x) = star x ᵥ* H⁻¹ := by
    rw [star_mulVec_hermitian, hH.inv.isHermitian.eq]
  have hperp : star (U *ᵥ y) ⬝ᵥ (H *ᵥ w) = 0 := by
    rw [star_mulVec_hermitian, ← dotProduct_mulVec, hUHy, dotProduct_zero]
  have hHinvHU : H⁻¹ *ᵥ ((H * U) *ᵥ y) = U *ᵥ y := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul H hHdet, Matrix.one_mul]
  rw [show w = H⁻¹ *ᵥ x - U *ᵥ y from rfl, star_sub, sub_dotProduct, hperp, sub_zero,
    hstar_Hinv, hHw, dotProduct_sub, ← dotProduct_mulVec, ← dotProduct_mulVec, hHinvHU,
    show U *ᵥ y = (U * A⁻¹ * Uᴴ) *ᵥ x by simp only [y, mulVec_mulVec, Matrix.mul_assoc],
    sub_mulVec, dotProduct_sub]

/-- **Schur compression ambient inverse Loewner bound**: for positive definite `H` and isometric
`U` (`Uᴴ * U = 1`), `U * (Uᴴ * H * U)⁻¹ * Uᴴ ≤ H⁻¹`. -/
theorem PosDef.mul_inv_conjTranspose_mul_le_inv
    {H : Matrix n n 𝕜} (hH : H.PosDef) {U : Matrix n k 𝕜} (hU : Uᴴ * U = 1) :
    U * (Uᴴ * H * U)⁻¹ * Uᴴ ≤ H⁻¹ := by
  have hA : (Uᴴ * H * U).PosDef :=
    hH.conjTranspose_mul_mul_of_conjTranspose_mul_self_eq_one hU
  have hHerm : (H⁻¹ - U * (Uᴴ * H * U)⁻¹ * Uᴴ).IsHermitian := by
    refine hH.inv.isHermitian.sub ?_
    simpa only [Matrix.mul_assoc] using isHermitian_mul_mul_conjTranspose U hA.inv.isHermitian
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  rw [quad_form_inv_sub_proj_eq hH hU x]
  exact hH.posSemidef.dotProduct_mulVec_nonneg _

/-- **Schur compression inverse Loewner bound** (Marshall–Olkin / Kadison inequality): for
positive definite `H` and isometric `U` (`Uᴴ * U = 1`), `(Uᴴ * H * U)⁻¹ ≤ Uᴴ * H⁻¹ * U`. -/
theorem PosDef.inv_conjTranspose_mul_le_conjTranspose_mul_inv
    {H : Matrix n n 𝕜} (hH : H.PosDef) {U : Matrix n k 𝕜} (hU : Uᴴ * U = 1) :
    (Uᴴ * H * U)⁻¹ ≤ Uᴴ * H⁻¹ * U := by
  have hdiff :=
    (Matrix.le_iff.mp (hH.mul_inv_conjTranspose_mul_le_inv hU)).conjTranspose_mul_mul_same U
  rw [Matrix.le_iff]
  have heq : Uᴴ * (H⁻¹ - U * (Uᴴ * H * U)⁻¹ * Uᴴ) * U = Uᴴ * H⁻¹ * U - (Uᴴ * H * U)⁻¹ := by
    calc Uᴴ * (H⁻¹ - U * (Uᴴ * H * U)⁻¹ * Uᴴ) * U
        = Uᴴ * H⁻¹ * U - ((Uᴴ * U) * (Uᴴ * H * U)⁻¹ * (Uᴴ * U)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Uᴴ * H⁻¹ * U - (Uᴴ * H * U)⁻¹ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hdiff

/-- **Schur compression inverse-trace bound**: for positive definite `H` and isometric `U`
(`Uᴴ * U = 1`), `RCLike.re ((Uᴴ * H * U)⁻¹).trace ≤ RCLike.re (H⁻¹).trace`. -/
theorem PosDef.re_trace_inv_conjTranspose_mul_le
    {H : Matrix n n 𝕜} (hH : H.PosDef) {U : Matrix n k 𝕜} (hU : Uᴴ * U = 1) :
    RCLike.re ((Uᴴ * H * U)⁻¹).trace ≤ RCLike.re (H⁻¹).trace := by
  have hpsd : (H⁻¹ - U * (Uᴴ * H * U)⁻¹ * Uᴴ).PosSemidef :=
    Matrix.le_iff.mp (hH.mul_inv_conjTranspose_mul_le_inv hU)
  have hnn : 0 ≤ RCLike.re (H⁻¹ - U * (Uᴴ * H * U)⁻¹ * Uᴴ).trace :=
    (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  have htr : (U * (Uᴴ * H * U)⁻¹ * Uᴴ).trace = ((Uᴴ * H * U)⁻¹).trace := by
    calc (U * (Uᴴ * H * U)⁻¹ * Uᴴ).trace
        = (Uᴴ * (U * (Uᴴ * H * U)⁻¹)).trace := trace_mul_comm _ _
      _ = ((Uᴴ * U) * (Uᴴ * H * U)⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * H * U)⁻¹).trace := by rw [hU, Matrix.one_mul]
  rw [trace_sub, map_sub, htr] at hnn
  linarith

end SchurCompressionInverseBounds

/-! ### 4. Concrete `Fin 2` Non-Vacuity, Attainment, and Sharpness Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma finTwo_eigenvalues_of_isHermitian {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : M.IsHermitian) (a b : ℝ) (hab : b ≤ a) (htr : M.trace = a + b)
    (hdet : M.det = a * b) :
    (∀ i : Fin 2, hH.eigenvalues₀ i = if i = 0 then a else b) ∧
      (∀ i : Fin 2, hH.eigenvaluesInc i = if i = 0 then b else a) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c0 : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
  let c1 : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have hsum : hH.eigenvalues₀ c0 + hH.eigenvalues₀ c1 = a + b := by
    have htr' := hH.trace_eq_sum_eigenvalues
    rw [← Equiv.sum_comp e] at htr'
    have heq : ∀ i : Fin (Fintype.card (Fin 2)),
        (hH.eigenvalues (e i) : ℝ) = hH.eigenvalues₀ i := fun i ↦
      hH.eigenvalues_apply_equivOfCardEq i
    simp_rw [RCLike.ofReal_real_eq_id, id_eq, heq] at htr'
    have hfin : ∑ i : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ i =
        hH.eigenvalues₀ c0 + hH.eigenvalues₀ c1 := Fin.sum_univ_two _
    linarith
  have hprod : hH.eigenvalues₀ c0 * hH.eigenvalues₀ c1 = a * b := by
    have hdet' := hH.det_eq_prod_eigenvalues
    rw [← Equiv.prod_comp e] at hdet'
    have heq : ∀ i : Fin (Fintype.card (Fin 2)),
        (hH.eigenvalues (e i) : ℝ) = hH.eigenvalues₀ i := fun i ↦
      hH.eigenvalues_apply_equivOfCardEq i
    simp_rw [RCLike.ofReal_real_eq_id, id_eq, heq] at hdet'
    have hfin : ∏ i : Fin (Fintype.card (Fin 2)), hH.eigenvalues₀ i =
        hH.eigenvalues₀ c0 * hH.eigenvalues₀ c1 := Fin.prod_univ_two _
    linarith
  have hanti : hH.eigenvalues₀ c1 ≤ hH.eigenvalues₀ c0 :=
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by decide))
  have hsq : (hH.eigenvalues₀ c0 - hH.eigenvalues₀ c1) ^ 2 = (a - b) ^ 2 := by
    calc (hH.eigenvalues₀ c0 - hH.eigenvalues₀ c1) ^ 2
        = (hH.eigenvalues₀ c0 + hH.eigenvalues₀ c1) ^ 2 -
            4 * (hH.eigenvalues₀ c0 * hH.eigenvalues₀ c1) := by ring
      _ = (a + b) ^ 2 - 4 * (a * b) := by rw [hsum, hprod]
      _ = (a - b) ^ 2 := by ring
  have hdiff : hH.eigenvalues₀ c0 - hH.eigenvalues₀ c1 = a - b :=
    (sq_eq_sq₀ (sub_nonneg.mpr hanti) (sub_nonneg.mpr hab)).mp hsq
  have h0 : hH.eigenvalues₀ c0 = a := by linarith
  have h1 : hH.eigenvalues₀ c1 = b := by linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact (congrArg hH.eigenvalues₀ (Fin.ext (by decide))).trans h0
    · exact (congrArg hH.eigenvalues₀ (Fin.ext (by decide))).trans h1
  · fin_cases i
    · change hH.eigenvaluesInc c0 = b
      rw [IsHermitian.eigenvaluesInc_def]
      exact (congrArg hH.eigenvalues₀ (Fin.ext (by decide))).trans h1
    · change hH.eigenvaluesInc c1 = a
      rw [IsHermitian.eigenvaluesInc_def]
      exact (congrArg hH.eigenvalues₀ (Fin.ext (by decide))).trans h0

/-- **Strict non-commuting Ruhe inverse-trace witness on `Fin 2`**: for singular PSD
`P = diag(2, 0)` and non-commuting PD `S = (1 / 25) * mat2 52 36 36 73` (with eigenvalues
`4, 1`), `P * S ≠ S * P` and both Ruhe inverse-trace bounds are strict. -/
theorem exists_ruhe_trace_strict_fin_two :
    ∃ (P S : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.IsHermitian) (hS : S.PosDef),
      P ≠ 0 ∧ ¬ P.PosDef ∧ P * S ≠ S * P ∧
        (∑ i : Fin 2, hP.eigenvalues₀ i * (hS.isHermitian.eigenvalues₀ i)⁻¹) <
          (P * S⁻¹).trace ∧
        (P * S⁻¹).trace <
          (∑ i : Fin 2, hP.eigenvalues₀ i * (hS.isHermitian.eigenvaluesInc i)⁻¹) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := mat2 (52 / 25) (36 / 25) (36 / 25) (73 / 25)
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := mat2 (73 / 100) (-(36 / 100)) (-(36 / 100)) (52 / 100)
  have hP : P.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSsymm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hPtr : P.trace = 2 := by simp [P]
  have hPdet : P.det = 0 := by simp [P]
  have hStr : S.trace = 5 := by simp [S, mat2, trace_fin_two]; norm_num
  have hSdet : S.det = 4 := by simp [S, mat2, det_fin_two]; norm_num
  have hS : S.PosDef := PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSsymm)
    fun x hx ↦ by
      have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hle
        have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, S, mat2, of_apply]
      nlinarith [sq_nonneg (6 * x 0 + 6 * x 1)]
  obtain ⟨hP0, -⟩ := finTwo_eigenvalues_of_isHermitian hP.isHermitian 2 0
    (by norm_num) (by rw [hPtr]; norm_num) (by rw [hPdet]; norm_num)
  obtain ⟨hS0, hSi⟩ := finTwo_eigenvalues_of_isHermitian hS.isHermitian 4 1
    (by norm_num) (by rw [hStr]; norm_num) (by rw [hSdet]; norm_num)
  have hSinv : S⁻¹ = Sinv := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPne : P ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [P] at h00
  have hPnotPD : ¬ P.PosDef := fun hpd ↦ by
    have := hpd.det_pos
    rw [hPdet] at this
    exact lt_irrefl 0 this
  have hnc : P * S ≠ S * P := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [P, S, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have htr_inv : (P * S⁻¹).trace = 73 / 50 := by
    rw [hSinv, trace_fin_two]
    simp [P, Sinv, mat2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨P, S, hP.isHermitian, hS, hPne, hPnotPD, hnc, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hP0, hP0, hS0, hS0, htr_inv]; norm_num
  · rw [Fin.sum_univ_two, hP0, hP0, hSi, hSi, htr_inv]; norm_num

/-- **Dual-endpoint Ruhe inverse-trace equality witness on `Fin 2`**: for positive definite
`P = diag(3, 1)`, `S₁ = diag(4, 1)` attains equality in the lower inverse-trace bound (with strict
upper bound), and `S₂ = diag(1, 4)` attains equality in the upper inverse-trace bound (with strict
lower bound). -/
theorem exists_ruhe_trace_eq_fin_two :
    ∃ (P S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (hP : P.IsHermitian) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef),
      S₁ ≠ 1 ∧ S₂ ≠ 1 ∧
        (∑ i : Fin 2, hP.eigenvalues₀ i * (hS₁.isHermitian.eigenvalues₀ i)⁻¹) =
          (P * S₁⁻¹).trace ∧
        (P * S₁⁻¹).trace <
          (∑ i : Fin 2, hP.eigenvalues₀ i * (hS₁.isHermitian.eigenvaluesInc i)⁻¹) ∧
        (P * S₂⁻¹).trace =
          (∑ i : Fin 2, hP.eigenvalues₀ i * (hS₂.isHermitian.eigenvaluesInc i)⁻¹) ∧
        (∑ i : Fin 2, hP.eigenvalues₀ i * (hS₂.isHermitian.eigenvalues₀ i)⁻¹) <
          (P * S₂⁻¹).trace := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₁ : S₁.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂ : S₂.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨hP0, -⟩ := finTwo_eigenvalues_of_isHermitian hP.isHermitian 3 1
    (by norm_num) (by simp [P]) (by simp [P])
  obtain ⟨hS₁0, hS₁i⟩ := finTwo_eigenvalues_of_isHermitian hS₁.isHermitian 4 1
    (by norm_num) (by simp [S₁]) (by simp [S₁])
  obtain ⟨hS₂0, hS₂i⟩ := finTwo_eigenvalues_of_isHermitian hS₂.isHermitian 4 1
    (by norm_num) (by simp [S₂]; norm_num) (by simp [S₂])
  have hS₁inv : S₁⁻¹ = diagonal ![1 / 4, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁]
  have hS₂inv : S₂⁻¹ = diagonal ![1, 1 / 4] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
  have htr1 : (P * S₁⁻¹).trace = 7 / 4 := by
    rw [hS₁inv, trace_fin_two]
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr2 : (P * S₂⁻¹).trace = 13 / 4 := by
    rw [hS₂inv, trace_fin_two]
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨P, S₁, S₂, hP.isHermitian, hS₁, hS₂,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [S₁] at h0,
    fun h ↦ by have h1 := congrFun (congrFun h 1) 1; norm_num [S₂] at h1,
    ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hP0, hP0, hS₁0, hS₁0, htr1]; norm_num
  · rw [Fin.sum_univ_two, hP0, hP0, hS₁i, hS₁i, htr1]; norm_num
  · rw [Fin.sum_univ_two, hP0, hP0, hS₂i, hS₂i, htr2]; norm_num
  · rw [Fin.sum_univ_two, hP0, hP0, hS₂0, hS₂0, htr2]; norm_num

/-- **Strict Schur compression inverse witness on `Fin 2`**: for non-diagonal positive definite
`H = mat2 2 1 1 2` and `U = (1, 0)ᵀ` (`Uᴴ * U = 1`), both Loewner compression bounds and the
inverse-trace bound hold strictly. -/
theorem exists_schur_compression_inv_strict_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      H.PosDef ∧
      Uᴴ * U = 1 ∧
        U * (Uᴴ * H * U)⁻¹ * Uᴴ ≤ H⁻¹ ∧
        ¬ H⁻¹ ≤ U * (Uᴴ * H * U)⁻¹ * Uᴴ ∧
        (Uᴴ * H * U)⁻¹ ≤ Uᴴ * H⁻¹ * U ∧
        ¬ Uᴴ * H⁻¹ * U ≤ (Uᴴ * H * U)⁻¹ ∧
        ((Uᴴ * H * U)⁻¹).trace < (H⁻¹).trace := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 1 1 2
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := mat2 (2 / 3) (-(1 / 3)) (-(1 / 3)) (2 / 3)
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hHsymm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH : H.PosDef := PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hHsymm)
    fun x hx ↦ by
      have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hle
        have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, H, mat2, of_apply]
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hHinv : H⁻¹ = Hinv := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Hinv, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hUHU : Uᴴ * H * U = Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [U, H, mat2, Matrix.mul_apply]
  have hUHU_inv : (Uᴴ * H * U)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) := by
    rw [hUHU]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  refine ⟨H, U, hH, hU, hH.mul_inv_conjTranspose_mul_le_inv hU, fun hrev ↦ ?_,
    hH.inv_conjTranspose_mul_le_conjTranspose_mul_inv hU, fun hrev ↦ ?_, ?_⟩
  · have hpos := (Matrix.le_iff.mp hrev).re_dotProduct_nonneg ![1, 0]
    simp only [RCLike.re_to_real, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply,
      hUHU_inv, hHinv, U, Hinv, mat2, of_apply] at hpos
    norm_num at hpos
  · have hpos := (Matrix.le_iff.mp hrev).re_dotProduct_nonneg ![1]
    simp only [RCLike.re_to_real, star_trivial, dotProduct, mulVec, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply,
      hUHU_inv, hHinv, U, Hinv, mat2, of_apply] at hpos
    norm_num at hpos
  · rw [hUHU_inv, hHinv, trace_fin_two]
    simp [Matrix.trace, Hinv, mat2]; norm_num

end Witnesses

end Matrix
