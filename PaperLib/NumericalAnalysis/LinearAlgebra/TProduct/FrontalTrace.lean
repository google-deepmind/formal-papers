/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Fourier
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# T-Product Slices, Block-Diagonalization, and Frontal Trace

Extensions to the canonical third-order tensor carrier `Fin p → Matrix m n R` under the
Kilmer–Martin t-product (`Matrix.tMul`):

1. **Slices and fibers**: horizontal slices `Matrix.tHorizontalSlice`, lateral slices
   `Matrix.tLateralSlice`, column/row/tube fibers (`Matrix.tColFiber`, `Matrix.tRowFiber`,
   `Matrix.tTubeFiber`), and Parseval–Frobenius slice distance identities.
2. **Kronecker block-diagonalization**: block-diagonal operator `Matrix.tBdiag`, DFT conjugation
   `Matrix.dft_tCirc_dft_conjTranspose`, and inverse
   `Matrix.tCirc_eq_dft_conjTranspose_tBdiag_tFft`.
3. **Frontal trace**: `Matrix.tFTrace`, first-slice equality `Matrix.tFTrace_eq_firstSlice_trace`,
   cyclicity `Matrix.tFTrace_tMul_comm`, and Frobenius trace identities.

## References

* Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel, Hessah Alqahtani, *A Unified
  Trace-Optimization Framework for Multidimensionality Reduction*, arXiv:2601.00729 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped Kronecker Matrix

namespace Matrix

/-! ### 1. Third-Order Slices, Fibers, and Lateral-Slice Frobenius Identities -/

section SlicesAndFibers

variable {m n q : Type*} {p : ℕ} {R : Type*}

/-- The `i`-th horizontal slice `X(i, :, :) : Fin p → Matrix (Fin 1) n R` of a third-order tensor
`X : Fin p → Matrix m n R`. -/
def tHorizontalSlice (X : Fin p → Matrix m n R) (i : m) : Fin p → Matrix (Fin 1) n R :=
  fun k ↦ Matrix.of fun _ j ↦ X k i j

/-- Definitional expansion of `Matrix.tHorizontalSlice`. -/
theorem tHorizontalSlice_def (X : Fin p → Matrix m n R) (i : m) :
    tHorizontalSlice X i = fun k ↦ Matrix.of fun _ j ↦ X k i j := by rfl

/-- Entrywise evaluation of `Matrix.tHorizontalSlice`. -/
@[simp, grind =]
theorem tHorizontalSlice_apply (X : Fin p → Matrix m n R) (i : m) (k : Fin p)
    (r : Fin 1) (j : n) :
    tHorizontalSlice X i k r j = X k i j := by rfl

/-- The `j`-th lateral slice `X(:, j, :) : Fin p → Matrix m (Fin 1) R` of a third-order tensor
`X : Fin p → Matrix m n R`. -/
def tLateralSlice (X : Fin p → Matrix m n R) (j : n) : Fin p → Matrix m (Fin 1) R :=
  fun k ↦ Matrix.of fun i _ ↦ X k i j

/-- Definitional expansion of `Matrix.tLateralSlice`. -/
theorem tLateralSlice_def (X : Fin p → Matrix m n R) (j : n) :
    tLateralSlice X j = fun k ↦ Matrix.of fun i _ ↦ X k i j := by rfl

/-- Entrywise evaluation of `Matrix.tLateralSlice`. -/
@[simp, grind =]
theorem tLateralSlice_apply (X : Fin p → Matrix m n R) (j : n) (k : Fin p)
    (i : m) (c : Fin 1) :
    tLateralSlice X j k i c = X k i j := by rfl

/-- `Matrix.tLateralSlice` commutes with subtraction. -/
theorem tLateralSlice_sub [Sub R] (X Y : Fin p → Matrix m n R) (j : n) :
    tLateralSlice (X - Y) j = tLateralSlice X j - tLateralSlice Y j := by
  ext k i c; simp

/-- `Matrix.tLateralSlice` commutes with right t-multiplication:
`tMul A (tLateralSlice X j) = tLateralSlice (tMul A X) j`. -/
theorem tMul_tLateralSlice [Fintype n] [Semiring R]
    (A : Fin p → Matrix q n R) (X : Fin p → Matrix n m R) (j : m) :
    tMul A (tLateralSlice X j) = tLateralSlice (tMul A X) j := by
  ext k i c; simp [tMul_entry]

/-- The `(j, k)`-th column (1-mode) fiber `X(:, j, k) : m → R`. -/
def tColFiber (X : Fin p → Matrix m n R) (j : n) (k : Fin p) : m → R :=
  fun i ↦ X k i j

/-- Definitional expansion of `Matrix.tColFiber`. -/
theorem tColFiber_def (X : Fin p → Matrix m n R) (j : n) (k : Fin p) :
    tColFiber X j k = fun i ↦ X k i j := by rfl

/-- Entrywise evaluation of `Matrix.tColFiber`. -/
@[simp, grind =]
theorem tColFiber_apply (X : Fin p → Matrix m n R) (j : n) (k : Fin p) (i : m) :
    tColFiber X j k i = X k i j := by rfl

/-- The `(i, k)`-th row (2-mode) fiber `X(i, :, k) : n → R`. -/
def tRowFiber (X : Fin p → Matrix m n R) (i : m) (k : Fin p) : n → R :=
  fun j ↦ X k i j

/-- Definitional expansion of `Matrix.tRowFiber`. -/
theorem tRowFiber_def (X : Fin p → Matrix m n R) (i : m) (k : Fin p) :
    tRowFiber X i k = fun j ↦ X k i j := by rfl

/-- Entrywise evaluation of `Matrix.tRowFiber`. -/
@[simp, grind =]
theorem tRowFiber_apply (X : Fin p → Matrix m n R) (i : m) (k : Fin p) (j : n) :
    tRowFiber X i k j = X k i j := by rfl

/-- The `(i, j)`-th tube (3-mode) fiber `X(i, j, :) : Fin p → R`. -/
def tTubeFiber (X : Fin p → Matrix m n R) (i : m) (j : n) : Fin p → R :=
  fun k ↦ X k i j

/-- Definitional expansion of `Matrix.tTubeFiber`. -/
theorem tTubeFiber_def (X : Fin p → Matrix m n R) (i : m) (j : n) :
    tTubeFiber X i j = fun k ↦ X k i j := by rfl

/-- Entrywise evaluation of `Matrix.tTubeFiber`. -/
@[simp, grind =]
theorem tTubeFiber_apply (X : Fin p → Matrix m n R) (i : m) (j : n) (k : Fin p) :
    tTubeFiber X i j k = X k i j := by rfl

/-- Decomposition of `Matrix.tFrobNormSq X` into the sum of squared Frobenius norms of its
lateral slices. -/
theorem tFrobNormSq_eq_sum_tFrobNormSq_tLateralSlice [Fintype m] [Fintype n]
    (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = ∑ j : n, tFrobNormSq (tLateralSlice X j) := by
  simp only [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_one, tLateralSlice_apply]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
  rw [Finset.sum_comm]

/-- Fourier slice formula for a real lateral slice `Matrix.tLateralSlice X j`. -/
theorem tFftReal_tLateralSlice [NeZero p] (X : Fin p → Matrix m n ℝ) (j : n) (ξ : Fin p) :
    tFftReal (tLateralSlice X j) ξ = Matrix.of fun i (_ : Fin 1) ↦ tFftReal X ξ i j := by
  ext i c
  fin_cases c
  simp [tFftReal_def, tFft_entry]

/-- Parseval identity for the squared Frobenius distance between two lateral slices of `X`. -/
theorem tFrobNormSq_tLateralSlice_sub_eq_inv_mul_sum_tFftReal [NeZero p] [Fintype m]
    (X : Fin p → Matrix m n ℝ) (l q' : n) :
    tFrobNormSq (tLateralSlice X l - tLateralSlice X q') =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ∑ i : m, ‖tFftReal X ξ i l - tFftReal X ξ i q'‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [tFrobNormSq_eq_sum_frobenius_norm_sq_tFftReal]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hdiff : tFftReal (tLateralSlice X l - tLateralSlice X q') ξ =
      Matrix.of fun i (_ : Fin 1) ↦ tFftReal X ξ i l - tFftReal X ξ i q' := by
    rw [tFftReal_sub, Pi.sub_apply, tFftReal_tLateralSlice, tFftReal_tLateralSlice]
    ext i c; fin_cases c; simp
  rw [hdiff, frobenius_norm_sq_eq_sum_normSq]
  simp [Complex.normSq_eq_norm_sq]

/-- Pairwise Euclidean column distances in `Matrix.tFftReal X` are invariant under `ξ ↦ -ξ`. -/
theorem norm_sub_tFftReal_neg [NeZero p] [Fintype m]
    (X : Fin p → Matrix m n ℝ) (ξ : Fin p) (l q' : n) :
    (∑ i : m, ‖tFftReal X (-ξ) i l - tFftReal X (-ξ) i q'‖ ^ 2) =
      ∑ i : m, ‖tFftReal X ξ i l - tFftReal X ξ i q'‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcs := isConjSymmFreq_tFftReal X ξ
  have hl : tFftReal X (-ξ) i l = star (tFftReal X ξ i l) :=
    congrFun (congrFun hcs i) l
  have hq : tFftReal X (-ξ) i q' = star (tFftReal X ξ i q') :=
    congrFun (congrFun hcs i) q'
  rw [hl, hq, ← star_sub, norm_star]

end SlicesAndFibers

/-! ### 2. Block-Diagonal Matrix and Kronecker DFT Diagonalization -/

section BlockDiagonalization

variable {m n : Type*} {p : ℕ} {R : Type*}

/-- Block-diagonal matrix `tBdiag X : Matrix (Fin p × m) (Fin p × n) R` placing the frontal
slices `X k` along the `Fin p × Fin p` block diagonal. -/
def tBdiag [Zero R] (X : Fin p → Matrix m n R) : Matrix (Fin p × m) (Fin p × n) R :=
  Matrix.of fun (k, i) (l, j) ↦ if k = l then X k i j else 0

/-- Definitional expansion of `Matrix.tBdiag`. -/
theorem tBdiag_def [Zero R] (X : Fin p → Matrix m n R) :
    tBdiag X = Matrix.of fun (k, i) (l, j) ↦ if k = l then X k i j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.tBdiag`. -/
@[simp, grind =]
theorem tBdiag_apply [Zero R] (X : Fin p → Matrix m n R) (x : Fin p × m) (y : Fin p × n) :
    tBdiag X x y = if x.1 = y.1 then X x.1 x.2 y.2 else 0 := by
  cases x; cases y; rfl

@[simp]
theorem tBdiag_zero [Zero R] : tBdiag (0 : Fin p → Matrix m n R) = 0 := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp

theorem tBdiag_add [AddZeroClass R] (X Y : Fin p → Matrix m n R) :
    tBdiag (X + Y) = tBdiag X + tBdiag Y := by
  ext ⟨k, i⟩ ⟨l, j⟩; by_cases h : k = l <;> simp [h]

theorem tBdiag_const_one [DecidableEq m] [Zero R] [One R] :
    tBdiag (fun _ : Fin p ↦ (1 : Matrix m m R)) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  by_cases hkl : k = l <;> by_cases hij : i = j <;>
    simp [hkl, hij, Matrix.one_apply]

theorem tBdiag_tFftReal_tIdentity [NeZero p] [DecidableEq m] :
    tBdiag (tFftReal (tIdentity m p ℝ)) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [tBdiag_apply, tFftReal_tIdentity]
  by_cases hkl : k = l <;> by_cases hij : i = j <;>
    simp [hkl, hij, Matrix.one_apply]

private lemma dftMatrix_eq_stdAddChar [NeZero p] (ξ k : Fin p) :
    dftMatrix p ξ k =
      ((Real.sqrt p : ℂ)⁻¹) * ZMod.stdAddChar (-(ZMod.finEquiv p k * ZMod.finEquiv p ξ)) := by
  rw [dftMatrix_apply]
  congr 1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have hz : -(ZMod.finEquiv (q + 1) k * ZMod.finEquiv (q + 1) ξ) =
      (((-((k.val : ℤ) * (ξ.val : ℤ)) : ℤ) : ZMod (q + 1))) := by
    let k' : ZMod (q + 1) := ZMod.finEquiv (q + 1) k
    let ξ' : ZMod (q + 1) := ZMod.finEquiv (q + 1) ξ
    change -(k' * ξ') = (((-((k'.val : ℤ) * (ξ'.val : ℤ)) : ℤ) : ZMod (q + 1)))
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hz, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma dftMatrix_add_mul [NeZero p] (ξ u l : Fin p) :
    ZMod.stdAddChar (-(ZMod.finEquiv p (u + l) * ZMod.finEquiv p ξ)) =
      ZMod.stdAddChar (-(ZMod.finEquiv p u * ZMod.finEquiv p ξ)) *
        ZMod.stdAddChar (-(ZMod.finEquiv p l * ZMod.finEquiv p ξ)) := by
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [RingEquiv.map_add]
  ring

/-- Intertwining identity `(dftMatrix p ⊗ₖ 1) * tCirc X = tBdiag (tFft X) * (dftMatrix p ⊗ₖ 1)`
for any complex tensor `X : Fin p → Matrix m n ℂ`. -/
theorem dftMatrix_kronecker_one_mul_tCirc [NeZero p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Fin p → Matrix m n ℂ) :
    (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) * tCirc X =
      tBdiag (tFft X) * (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) := by
  ext ⟨ξ, i⟩ ⟨l, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      ∑ x : Fin p × m, (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) (ξ, i) x * tCirc X x (l, j) =
        ∑ k : Fin p, dftMatrix p ξ k * X (k - l) i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kronecker_apply, Matrix.one_apply, tCirc_apply, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  have hR :
      ∑ x : Fin p × n, tBdiag (tFft X) (ξ, i) x * (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) x (l, j) =
        tFft X ξ i j * dftMatrix p ξ l := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ξ (fun η _ hη ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [hη.symm]) (fun h ↦ absurd (Finset.mem_univ ξ) h)]
    simp only [tBdiag_apply, ↓reduceIte, kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR, tFft_entry, Finset.sum_mul]
  refine (Fintype.sum_equiv (Equiv.addRight l) _ _ fun u ↦ ?_).symm
  have hu : Equiv.addRight l u = u + l := rfl
  rw [hu, add_sub_cancel_right, dftMatrix_eq_stdAddChar ξ (u + l),
    dftMatrix_eq_stdAddChar ξ l, dftMatrix_add_mul]
  ring

private lemma dftMatrix_kronecker_one_mul_conjTranspose [NeZero p] [Fintype n] [DecidableEq n] :
    (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) * (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ))ᴴ = 1 := by
  have hU : dftMatrix p * (dftMatrix p)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self ⟨dftMatrix p, dftMatrix_mem_unitaryGroup p⟩
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU, Matrix.one_mul,
    one_kronecker_one]

private lemma dftMatrix_kronecker_one_conjTranspose_mul [NeZero p] [Fintype m] [DecidableEq m] :
    (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ * (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    dftMatrix_conjTranspose_mul_self, Matrix.one_mul, one_kronecker_one]

/-- **DFT block-diagonalization of block-circulant matrices**:
`(F_p ⊗ I_m) * tCirc X * (F_p ⊗ I_n)ᴴ = tBdiag (tFft X)`. -/
theorem dft_tCirc_dft_conjTranspose [NeZero p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Fin p → Matrix m n ℂ) :
    (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) * tCirc X * (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ))ᴴ =
      tBdiag (tFft X) := by
  rw [dftMatrix_kronecker_one_mul_tCirc, Matrix.mul_assoc,
    dftMatrix_kronecker_one_mul_conjTranspose, Matrix.mul_one]

/-- **Inverse DFT block-diagonalization of block-circulant matrices**:
`tCirc X = (F_p ⊗ I_m)ᴴ * tBdiag (tFft X) * (F_p ⊗ I_n)`. -/
theorem tCirc_eq_dft_conjTranspose_tBdiag_tFft [NeZero p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Fin p → Matrix m n ℂ) :
    tCirc X =
      (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ * tBdiag (tFft X) *
        (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) := by
  calc
    tCirc X = 1 * tCirc X := (Matrix.one_mul _).symm
    _ = ((dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ * (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))) *
          tCirc X := by rw [dftMatrix_kronecker_one_conjTranspose_mul]
    _ = (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ *
          ((dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) * tCirc X) := Matrix.mul_assoc _ _ _
    _ = (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ * tBdiag (tFft X) *
          (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) := by
          rw [dftMatrix_kronecker_one_mul_tCirc, Matrix.mul_assoc]

/-- Real-tensor specialization of `Matrix.dft_tCirc_dft_conjTranspose` using `tFftReal`. -/
theorem dft_tCirc_real_dft_conjTranspose [NeZero p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Fin p → Matrix m n ℝ) :
    (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ)) * tCirc (tComplexOfReal X) *
        (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ))ᴴ =
      tBdiag (tFftReal X) :=
  dft_tCirc_dft_conjTranspose (tComplexOfReal X)

/-- Real-tensor specialization of `Matrix.tCirc_eq_dft_conjTranspose_tBdiag_tFft`. -/
theorem tCirc_real_eq_dft_conjTranspose_tBdiag_tFftReal [NeZero p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X : Fin p → Matrix m n ℝ) :
    tCirc (tComplexOfReal X) =
      (dftMatrix p ⊗ₖ (1 : Matrix m m ℂ))ᴴ * tBdiag (tFftReal X) *
        (dftMatrix p ⊗ₖ (1 : Matrix n n ℂ)) :=
  tCirc_eq_dft_conjTranspose_tBdiag_tFft (tComplexOfReal X)

end BlockDiagonalization

/-! ### 3. Frontal Tensor Trace (`tFTrace`) and Frobenius Identities -/

section FrontalTrace

variable {m n : Type*} {p : ℕ} [NeZero p]

/-- The frontal tensor trace `Trace_f(A) = (p : ℝ)⁻¹ * ∑ ξ, Re (tFftReal A ξ).trace` of a square
real third-order tensor `A : Fin p → Matrix m m ℝ`. -/
noncomputable def tFTrace [Fintype m] (A : Fin p → Matrix m m ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re (tFftReal A ξ).trace

/-- Definitional expansion of `Matrix.tFTrace`. -/
theorem tFTrace_def [Fintype m] (A : Fin p → Matrix m m ℝ) :
    tFTrace A = (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re (tFftReal A ξ).trace := by rfl

/-- `Matrix.tFTrace A` equals the trace of the zeroth frontal slice `(A 0).trace`. -/
theorem tFTrace_eq_firstSlice_trace [Fintype m] (A : Fin p → Matrix m m ℝ) :
    tFTrace A = (A 0).trace := by
  have hsum_eq : tIfftReal (tFftReal A) 0 = A 0 := by rw [tIfftReal_tFftReal]
  have htr : (A 0).trace = (tIfftReal (tFftReal A) 0).trace := congrArg Matrix.trace hsum_eq.symm
  rw [htr, tIfftReal_def, tRe_def]
  dsimp only
  rw [tIfft_apply_zero]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  have him0 : (p : ℝ)⁻¹ * ∑ ξ : Fin p, RCLike.re (tFftReal A ξ).trace =
      ∑ i : m, (((p : ℂ)⁻¹ * ∑ ξ : Fin p, tFftReal A ξ i i).re) := by
    have hpinv : ((p : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hpre : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    simp only [Complex.mul_re, hpinv, zero_mul, sub_zero, hpre, Complex.re_sum,
      ← Finset.mul_sum, RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
  rw [tFTrace_def, him0]

@[simp]
theorem tFTrace_zero [Fintype m] : tFTrace (0 : Fin p → Matrix m m ℝ) = 0 := by
  simp [tFTrace_eq_firstSlice_trace]

theorem tFTrace_add [Fintype m] (A B : Fin p → Matrix m m ℝ) :
    tFTrace (A + B) = tFTrace A + tFTrace B := by
  simp [tFTrace_eq_firstSlice_trace, Matrix.trace_add]

theorem tFTrace_sub [Fintype m] (A B : Fin p → Matrix m m ℝ) :
    tFTrace (A - B) = tFTrace A - tFTrace B := by
  simp [tFTrace_eq_firstSlice_trace, Matrix.trace_sub]

theorem tFTrace_smul [Fintype m] (c : ℝ) (A : Fin p → Matrix m m ℝ) :
    tFTrace (c • A) = c * tFTrace A := by
  simp [tFTrace_eq_firstSlice_trace, Matrix.trace_smul, smul_eq_mul]

@[simp]
theorem tFTrace_tTranspose [Fintype m] (A : Fin p → Matrix m m ℝ) :
    tFTrace (tTranspose A) = tFTrace A := by
  simp [tFTrace_eq_firstSlice_trace, tTranspose_apply]

/-- Cyclicity of `Matrix.tFTrace` under `Matrix.tMul`:
`tFTrace (tMul A B) = tFTrace (tMul B A)`. -/
theorem tFTrace_tMul_comm [Fintype m] [Fintype n]
    (A : Fin p → Matrix m n ℝ) (B : Fin p → Matrix n m ℝ) :
    tFTrace (tMul A B) = tFTrace (tMul B A) := by
  rw [tFTrace_eq_firstSlice_trace, tFTrace_eq_firstSlice_trace, trace_firstSlice_tMul_comm]

/-- Frobenius inner product identity `tFTrace (tMul (tTranspose A) B) = tFrobInner A B`. -/
theorem tFTrace_tTranspose_tMul_eq_tFrobInner [Fintype m] [Fintype n]
    (A B : Fin p → Matrix m n ℝ) :
    tFTrace (tMul (tTranspose A) B) = tFrobInner A B := by
  rw [tFTrace_eq_firstSlice_trace, tFrobInner_eq_trace_firstSlice_tTranspose_tMul]

/-- Squared Frobenius norm identity `tFTrace (tMul (tTranspose A) A) = tFrobNormSq A`. -/
theorem tFTrace_tTranspose_tMul_self_eq_tFrobNormSq [Fintype m] [Fintype n]
    (A : Fin p → Matrix m n ℝ) :
    tFTrace (tMul (tTranspose A) A) = tFrobNormSq A := by
  rw [tFTrace_tTranspose_tMul_eq_tFrobInner, tFrobNormSq_def]

/-- Squared Frobenius norm identity `tFTrace (tMul (tTranspose A) A) = tFrobNorm A ^ 2`. -/
theorem tFTrace_tTranspose_tMul_self_eq_tFrobNorm_sq [Fintype m] [Fintype n]
    (A : Fin p → Matrix m n ℝ) :
    tFTrace (tMul (tTranspose A) A) = tFrobNorm A ^ 2 := by
  rw [tFTrace_tTranspose_tMul_self_eq_tFrobNormSq, sq_tFrobNorm]

/-- Fourier slice quadratic-form expansion of `tFTrace (tMul (tMul (tTranspose V) A) V)`. -/
theorem tFTrace_tTranspose_tMul_tMul_eq_inv_mul_sum_re_trace [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (V : Fin p → Matrix m n ℝ) :
    tFTrace (tMul (tMul (tTranspose V) A) V) =
      (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        RCLike.re (((tFftReal V ξ)ᴴ * tFftReal A ξ * tFftReal V ξ).trace) := by
  simp only [tFTrace_def, tFftReal_tMul, tFftReal_tTranspose]

end FrontalTrace

end Matrix
