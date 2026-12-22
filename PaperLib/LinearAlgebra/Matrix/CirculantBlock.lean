/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Matrices with Circulant Blocks (MCB)

This module develops the algebraic and spectral theory of matrices with circulant blocks
(`MCB_{r, t}`), i.e., `t × t` block matrices whose entries are `r × r` circulant matrices.
It builds on `Matrix.circulant` (column-circulant convention, `circulant c i j = c (i - j)`),
`Matrix.circulantPoly` from `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`, and the
unitary DFT matrix `Matrix.dftMatrix` from `PaperLib.LinearAlgebra.Matrix.CirculantDFT`.

## Main declarations

1. **Cyclic shift permutation matrix**:
   - `Matrix.cyclicShift`: the `r × r` cyclic shift matrix `P` satisfying
     `Matrix.circulant c = ∑ k : Fin r, c k • P ^ (k : ℕ) = aeval P (circulantPoly c)`.
2. **Complex primitive root of unity and circulant DFT diagonalization**:
   - `Matrix.primRootComplex`: `ω_r = exp (2 π i / r)` and its primitivity/divisibility API.
   - `Matrix.circulant_mulVec_pow` and `Matrix.dftMatrix_mul_circulant_mul_inv`: circulant
     eigenvector and DFT diagonalization theorems for `Matrix.circulant` using the canonical
     unitary DFT matrix `Matrix.dftMatrix`.
3. **Matrices with circulant blocks (`MCB_{r, t}`) and quotient polynomial matrices**:
   - `Matrix.circulantBlock` and `Matrix.IsCirculantBlock`: `t × t` block matrices of `r × r`
     circulant blocks, closure under ring operations, shift-invariance characterization, and
     subalgebra `Matrix.circulantBlockSubalgebra`.
   - `Matrix.circulantBlockPoly`: the polynomial matrix `E(P) ∈ M_t(R[X]/(X^r - 1))` and the
     algebra equivalence `Matrix.circulantBlockAlgEquiv`.
   - `Matrix.circulantBlockEval`: the evaluated scalar matrix `E(z) ∈ M_t(S)`.
4. **Block-diagonalization and determinant product formulas**:
   - `Matrix.blockDftMatrix`: the block-diagonal DFT matrix `I_t ⊗ dftMatrix r`.
   - `Matrix.dft_conj_circulantBlock`, `Matrix.dft_conj_circulantBlock_prodComm`, and
     `Matrix.exists_isUnit_conj_circulantBlock_reindex_eq_blockDiagonal`: similarity of any
     complex `MCB_{r, t}` matrix to the block-diagonal matrix of evaluations `E(ω_r ^ (-i))`.
   - `Matrix.det_circulantBlock_eq_prod_det_eval_complex`,
     `Matrix.det_circulantBlock_eq_prod_det_eval_neg_zpow`, and
     `Matrix.algebraMap_det_circulantBlock_eq_prod_det_eval`.
5. **Determinant evaluation and the MCB group**:
   - `Matrix.lift_det_circulantBlockPoly_eq_det_eval` and
     `Matrix.aeval_det_circulantBlockPoly_eq_det_eval`.
   - `Matrix.isUnit_circulantBlock_iff_isUnit_poly`,
     `Matrix.isUnit_circulantBlock_iff_isUnit_det_poly`, `Matrix.isCirculantBlock_inv`, and
     `Matrix.circulantBlockSubgroup`.
6. **Rational MCB cyclotomic singularity reduction and sharpness**:
   - `Matrix.det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero` and
     `Matrix.det_eq_zero_iff_exists_divisor_of_isCirculantBlock`: a rational `MCB_{r, t}` matrix
     is singular if and only if `E(ω_k)` is singular for some divisor `k ∣ r`.
   - `Matrix.circulantBlock_complex_sharpness_fin1_fin3`: complex sharpness witness.

## References

- Robert M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in
  Communications and Information Theory (2006), DOI `10.1561/0100000006`.
- T. De Mazancourt and D. Gerlic, *The inverse of a block-circulant matrix*, IEEE Transactions on
  Antennas and Propagation (1983), DOI `10.1109/tap.1983.1143132`.
- Julio Cesar Ruiz Claeyssen and Liara Aparecida dos Santos Leal, *Diagonalization and spectral
  decomposition of factor block circulant matrices*, Linear Algebra and its Applications (1988),
  DOI `10.1016/0024-3795(88)90124-3`.
* Amir Dahari, Nati Linial, *Hyperpaths*, arXiv:2011.09936 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Polynomial Matrix

namespace Matrix

/-! ### 1. Cyclic shift permutation matrix -/

section CyclicShift

/-- The `r × r` cyclic shift permutation matrix `P` over `R`, defined as the column-circulant
matrix whose first column has `1` in position `1 % r` and `0` elsewhere. -/
@[expose]
def cyclicShift (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.circulant (fun i : Fin r ↦ if (i : ℕ) = 1 % r then 1 else 0)

theorem cyclicShift_def (R : Type*) [Zero R] [One R] (r : ℕ) :
    cyclicShift R r = Matrix.circulant (fun i : Fin r ↦ if (i : ℕ) = 1 % r then 1 else 0) := rfl

@[simp, grind =]
theorem cyclicShift_apply (R : Type*) [Zero R] [One R] (r : ℕ) (i j : Fin r) :
    cyclicShift R r i j = if ((i - j : Fin r) : ℕ) = 1 % r then 1 else 0 := rfl

/-- Powers of the cyclic shift matrix: `(cyclicShift R r) ^ k` is the column-circulant matrix with
a single `1` in position `k % r` of its first column. -/
theorem cyclicShift_pow (R : Type*) [Semiring R] {r : ℕ} [NeZero r] (k : ℕ) :
    (cyclicShift R r) ^ k =
      Matrix.circulant (fun i : Fin r ↦ if (i : ℕ) = k % r then 1 else 0) := by
  induction k with
  | zero =>
    simpa [Nat.zero_mod] using (Matrix.Fin.circulant_ite R r).symm
  | succ k ih =>
    rw [pow_succ, ih, cyclicShift_def, Matrix.Fin.circulant_mul]
    congr 1
    ext i
    simp only [mulVec, dotProduct, Matrix.circulant_apply]
    let e1 : Fin r := ⟨1 % r, Nat.mod_lt _ (NeZero.pos r)⟩
    have hsum :
        ∑ x : Fin r,
          (if ((i - x : Fin r) : ℕ) = k % r then (1 : R) else 0) *
            (if (x : ℕ) = 1 % r then (1 : R) else 0) =
          if ((i - e1 : Fin r) : ℕ) = k % r then (1 : R) else 0 := by
      rw [Finset.sum_eq_single e1]
      · simp [e1]
      · intro x _ hxe
        have hx : (x : ℕ) ≠ 1 % r := fun h ↦ hxe (Fin.ext h)
        simp [hx]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    have hiff : ((i - e1 : Fin r) : ℕ) = k % r ↔ (i : ℕ) = (k + 1) % r := by
      have h1 : (e1 : Fin r) = Fin.ofNat r 1 := Fin.ext rfl
      have hadd : Fin.ofNat r k + Fin.ofNat r 1 = Fin.ofNat r (k + 1) := by
        apply Fin.ext
        change (k % r + 1 % r) % r = (k + 1) % r
        rw [← Nat.add_mod]
      constructor
      · intro h
        have hfin : i - e1 = Fin.ofNat r k := Fin.ext h
        have hi : i = Fin.ofNat r (k + 1) := by
          rw [← hadd, ← h1, ← hfin, sub_add_cancel]
        exact congrArg Fin.val hi
      · intro h
        have hi : i = Fin.ofNat r (k + 1) := Fin.ext h
        have hfin : i - e1 = Fin.ofNat r k := by
          rw [hi, h1, ← hadd, add_sub_cancel_right]
        exact congrArg Fin.val hfin
    by_cases h : ((i - e1 : Fin r) : ℕ) = k % r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- The `r`-th power of the `r × r` cyclic shift matrix is the identity matrix. -/
theorem cyclicShift_pow_self (R : Type*) [Semiring R] {r : ℕ} [NeZero r] :
    (cyclicShift R r) ^ r = 1 := by
  rw [cyclicShift_pow, Nat.mod_self]
  exact Matrix.Fin.circulant_ite R r

/-- Every `r × r` circulant matrix is a linear combination of powers of `cyclicShift R r`. -/
theorem circulant_eq_sum_cyclicShift_pow {R : Type*} [Semiring R] {r : ℕ} [NeZero r]
    (c : Fin r → R) :
    Matrix.circulant c = ∑ k : Fin r, c k • (cyclicShift R r) ^ (k : ℕ) := by
  ext i j
  simp only [Matrix.circulant_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    cyclicShift_pow]
  rw [Finset.sum_eq_single (i - j)]
  · simp [Nat.mod_eq_of_lt (i - j).isLt]
  · intro k _ hk
    have hne : ((i - j : Fin r) : ℕ) ≠ (k : ℕ) % r := by
      rw [Nat.mod_eq_of_lt k.isLt]
      exact fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Evaluating `Matrix.circulantPoly c` at `cyclicShift R r` recovers `Matrix.circulant c`. -/
theorem aeval_circulantPoly_cyclicShift {R : Type*} [CommRing R] {r : ℕ} [NeZero r]
    (c : Fin r → R) :
    Polynomial.aeval (cyclicShift R r) (Matrix.circulantPoly c) = Matrix.circulant c := by
  rw [Matrix.circulantPoly_def, map_sum, circulant_eq_sum_cyclicShift_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

end CyclicShift

/-! ### 2. Complex primitive root of unity and order-`r` DFT matrix -/

section ComplexDFT

/-- The standard primitive complex `r`-th root of unity `ω_r = exp (2 π i / r)`. -/
@[expose]
noncomputable def primRootComplex (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / r)

theorem primRootComplex_def (r : ℕ) :
    primRootComplex r = Complex.exp (2 * Real.pi * Complex.I / r) := rfl

/-- For `0 < r`, `primRootComplex r` is a primitive `r`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_primRootComplex {r : ℕ} (hr : 0 < r) :
    IsPrimitiveRoot (primRootComplex r) r :=
  Complex.isPrimitiveRoot_exp r hr.ne'

/-- `(primRootComplex r) ^ r = 1` for every `r : ℕ`. -/
theorem primRootComplex_pow_self (r : ℕ) :
    (primRootComplex r) ^ r = 1 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  · exact (isPrimitiveRoot_primRootComplex hr).pow_eq_one

/-- For positive `k ∣ r` with `0 < r`, `primRootComplex k = (primRootComplex r) ^ (r / k)`. -/
theorem primRootComplex_div_eq_pow {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hkr : k ∣ r) :
    primRootComplex k = (primRootComplex r) ^ (r / k) := by
  rw [primRootComplex_def, primRootComplex_def, ← Complex.exp_natCast_mul]
  congr 1
  rcases hkr with ⟨m, rfl⟩
  have hm : m ≠ 0 := by
    intro h0
    simp [h0] at hr
  have hdiv : k * m / k = m := Nat.mul_div_cancel_left m hk
  rw [hdiv]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast
  field_simp [hk0, hm0]

/-- `primRootComplex r` is nonzero for every `r : ℕ`. -/
theorem primRootComplex_ne_zero (r : ℕ) : primRootComplex r ≠ 0 :=
  Complex.exp_ne_zero _

/-- **Circulant eigenvector theorem** (column-circulant convention): for `0 < r`,
`c : Fin r → ℂ`, and `j : Fin r`, the vector `k ↦ ω_r ^ (k * j)` is an eigenvector of
`Matrix.circulant c` with eigenvalue `(Matrix.circulantPoly c).eval (ω_r ^ (-(j : ℤ)))`. -/
theorem circulant_mulVec_pow {r : ℕ} (hr : 0 < r) (c : Fin r → ℂ) (j : Fin r) :
    Matrix.circulant c *ᵥ (fun k : Fin r ↦ (primRootComplex r) ^ ((k : ℕ) * (j : ℕ))) =
      (Matrix.circulantPoly c).eval ((primRootComplex r) ^ (-(j : ℤ))) •
        (fun k : Fin r ↦ (primRootComplex r) ^ ((k : ℕ) * (j : ℕ))) := by
  have : NeZero r := ⟨hr.ne'⟩
  have hne0 : primRootComplex r ≠ 0 := primRootComplex_ne_zero r
  ext i
  simp only [mulVec, dotProduct, Matrix.circulant_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.eval_circulantPoly, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun l ↦ ?_
  simp only [Equiv.subLeft_apply]
  have hpow :
      ((primRootComplex r) ^ (-(j : ℤ))) ^ ((i - l : Fin r) : ℕ) *
        (primRootComplex r) ^ ((i : ℕ) * (j : ℕ)) =
        (primRootComplex r) ^ ((l : ℕ) * (j : ℕ)) := by
    have hmod :
        (((i - l : Fin r) : ℕ) : ℤ) + (l : ℤ) ≡ (i : ℤ) [ZMOD (r : ℤ)] := by
      have hfin : (i - l) + l = i := sub_add_cancel i l
      have hval : (((i - l : Fin r) : ℕ) + (l : ℕ)) % r = (i : ℕ) := by
        rw [← Fin.val_add, hfin]
      have hmod_nat : ((i - l : Fin r) : ℕ) + (l : ℕ) ≡ (i : ℕ) [MOD r] := by
        rw [Nat.ModEq, hval, Nat.mod_eq_of_lt i.isLt]
      exact_mod_cast hmod_nat
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    rw [← zpow_natCast ((primRootComplex r) ^ (-(j : ℤ))), ← _root_.zpow_mul,
      ← zpow_natCast (primRootComplex r), ← zpow_natCast (primRootComplex r), ← zpow_add₀ hne0]
    have hexp :
        -(j : ℤ) * (((i - l : Fin r) : ℕ) : ℤ) + ((i : ℕ) * (j : ℕ) : ℕ) =
          ((l : ℕ) * (j : ℕ) : ℕ) + (r : ℤ) * (q * (j : ℤ)) := by
      push_cast
      have hq' : (i : ℤ) - ((((i - l : Fin r) : ℕ) : ℤ) + (l : ℤ)) = (r : ℤ) * q := hq
      nlinarith
    have hpow_r : (primRootComplex r) ^ (r : ℤ) = 1 := by
      rw [zpow_natCast, primRootComplex_pow_self]
    rw [hexp, zpow_add₀ hne0, _root_.zpow_mul, hpow_r, _root_.one_zpow, mul_one]
  rw [mul_assoc, hpow]

/-- **DFT diagonalization of circulant matrices**: for `0 < r` and `c : Fin r → ℂ`,
`dftMatrix r * Matrix.circulant c * (dftMatrix r)⁻¹` is the diagonal matrix with `(j, j)` entry
`(Matrix.circulantPoly c).eval ((primRootComplex r) ^ (-(j : ℤ)))`. -/
theorem dftMatrix_mul_circulant_mul_inv {r : ℕ} (hr : 0 < r) (c : Fin r → ℂ) :
    dftMatrix r * Matrix.circulant c * (dftMatrix r)⁻¹ =
      Matrix.diagonal (fun j : Fin r ↦
        (Matrix.circulantPoly c).eval ((primRootComplex r) ^ (-(j : ℤ)))) := by
  have : NeZero r := ⟨hr.ne'⟩
  have htr : dftMatrix r * Matrix.circulant c =
      Matrix.diagonal (dftCirculantEigenvalue c) * dftMatrix r := by
    have h := congrArg Matrix.transpose (rowCirculant_mul_dftMatrix c)
    simpa only [Matrix.transpose_mul, transpose_dftMatrix, transpose_rowCirculant,
      Matrix.diagonal_transpose] using h
  have hinv : dftMatrix r * (dftMatrix r)⁻¹ = 1 := by
    rw [inv_dftMatrix, dftMatrix_mul_conjTranspose_self]
  rw [htr, Matrix.mul_assoc, hinv, Matrix.mul_one]
  congr 1
  ext j
  rw [dftCirculantEigenvalue_eq_eval_circulantPoly, primRootComplex_def, ← Complex.exp_intCast_mul]
  congr 2
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr0]

end ComplexDFT

/-! ### 3. Matrices with Circulant Blocks (`MCB_{r, t}`) and quotient polynomial rings -/

section CirculantBlockBasic

/-- A `t × t` block matrix whose `(α, β)`-th block is the `r × r` circulant matrix
`Matrix.circulant (c α β)`. -/
@[expose]
def circulantBlock {R : Type*} {r t : ℕ} (c : Fin t → Fin t → Fin r → R) :
    Matrix (Fin t × Fin r) (Fin t × Fin r) R :=
  Matrix.of fun p q ↦ Matrix.circulant (c p.1 q.1) p.2 q.2

theorem circulantBlock_def {R : Type*} {r t : ℕ} (c : Fin t → Fin t → Fin r → R) :
    circulantBlock c = Matrix.of fun p q ↦ Matrix.circulant (c p.1 q.1) p.2 q.2 := rfl

@[simp, grind =]
theorem circulantBlock_apply {R : Type*} {r t : ℕ} (c : Fin t → Fin t → Fin r → R)
    (α β : Fin t) (i j : Fin r) :
    circulantBlock c (α, i) (β, j) = c α β (i - j) := rfl

/-- The map `c ↦ circulantBlock c` is injective whenever `[NeZero r]`. -/
theorem circulantBlock_injective {R : Type*} {r t : ℕ} [NeZero r] :
    Function.Injective
      (circulantBlock :
        (Fin t → Fin t → Fin r → R) → Matrix (Fin t × Fin r) (Fin t × Fin r) R) := by
  intro c₁ c₂ h
  ext α β i
  have hij := congrFun (congrFun h (α, i)) (β, 0)
  simpa [circulantBlock_apply] using hij

@[simp]
theorem circulantBlock_inj {R : Type*} {r t : ℕ} [NeZero r]
    {c₁ c₂ : Fin t → Fin t → Fin r → R} :
    circulantBlock c₁ = circulantBlock c₂ ↔ c₁ = c₂ :=
  circulantBlock_injective.eq_iff

@[simp, grind =]
theorem circulantBlock_zero {R : Type*} [Zero R] {r t : ℕ} :
    circulantBlock (0 : Fin t → Fin t → Fin r → R) = 0 :=
  Matrix.ext fun _ _ ↦ rfl

@[simp, grind =]
theorem circulantBlock_one {R : Type*} [Zero R] [One R] {r t : ℕ} [NeZero r] :
    circulantBlock
        (fun α β : Fin t ↦ if α = β then (Pi.single 0 1 : Fin r → R) else 0) =
      (1 : Matrix (Fin t × Fin r) (Fin t × Fin r) R) := by
  ext ⟨α, i⟩ ⟨β, j⟩
  simp only [circulantBlock_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hαβ : α = β
  · simp [hαβ, Pi.single_apply, sub_eq_zero]
  · simp [hαβ]

theorem circulantBlock_add {R : Type*} [Add R] {r t : ℕ}
    (c₁ c₂ : Fin t → Fin t → Fin r → R) :
    circulantBlock (c₁ + c₂) = circulantBlock c₁ + circulantBlock c₂ :=
  Matrix.ext fun _ _ ↦ rfl

theorem circulantBlock_neg {R : Type*} [Neg R] {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) :
    circulantBlock (-c) = -circulantBlock c :=
  Matrix.ext fun _ _ ↦ rfl

theorem circulantBlock_sub {R : Type*} [Sub R] {r t : ℕ}
    (c₁ c₂ : Fin t → Fin t → Fin r → R) :
    circulantBlock (c₁ - c₂) = circulantBlock c₁ - circulantBlock c₂ :=
  Matrix.ext fun _ _ ↦ rfl

theorem circulantBlock_smul {S R : Type*} [SMul S R] {r t : ℕ} (a : S)
    (c : Fin t → Fin t → Fin r → R) :
    circulantBlock (a • c) = a • circulantBlock c :=
  Matrix.ext fun _ _ ↦ rfl

theorem map_circulantBlock {R S : Type*} {r t : ℕ} (c : Fin t → Fin t → Fin r → R)
    (f : R → S) :
    (circulantBlock c).map f = circulantBlock (fun α β i ↦ f (c α β i)) :=
  Matrix.ext fun _ _ ↦ rfl

/-- The product of two `MCB_{r, t}` matrices is again an `MCB_{r, t}` matrix, whose `(α, β)`-th
circulant block is `∑ γ : Fin t, Matrix.circulant (c₁ α γ) *ᵥ c₂ γ β`. -/
theorem circulantBlock_mul {R : Type*} [NonUnitalNonAssocSemiring R] {r t : ℕ}
    (c₁ c₂ : Fin t → Fin t → Fin r → R) :
    circulantBlock c₁ * circulantBlock c₂ =
      circulantBlock (fun α β ↦ ∑ γ : Fin t, Matrix.circulant (c₁ α γ) *ᵥ c₂ γ β) := by
  ext ⟨α, i⟩ ⟨β, j⟩
  simp only [Matrix.mul_apply, circulantBlock_apply, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmul := congrFun (congrFun (Matrix.Fin.circulant_mul (c₁ α γ) (c₂ γ β)) i) j
  simpa only [Matrix.mul_apply, Matrix.circulant_apply] using hmul

/-- Predicate characterizing matrices with circulant blocks (`MCB_{r, t}`). -/
@[expose]
def IsCirculantBlock {R : Type*} {r t : ℕ}
    (E : Matrix (Fin t × Fin r) (Fin t × Fin r) R) : Prop :=
  ∃ c : Fin t → Fin t → Fin r → R, E = circulantBlock c

theorem isCirculantBlock_def {R : Type*} {r t : ℕ}
    (E : Matrix (Fin t × Fin r) (Fin t × Fin r) R) :
    IsCirculantBlock E ↔ ∃ c : Fin t → Fin t → Fin r → R, E = circulantBlock c := Iff.rfl

@[simp]
theorem isCirculantBlock_circulantBlock {R : Type*} {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) :
    IsCirculantBlock (circulantBlock c) :=
  ⟨c, rfl⟩

/-- Shift-invariance characterization of `IsCirculantBlock` for `[NeZero r]`. -/
theorem isCirculantBlock_iff_shift_invariant {R : Type*} {r t : ℕ} [NeZero r]
    (E : Matrix (Fin t × Fin r) (Fin t × Fin r) R) :
    IsCirculantBlock E ↔
      ∀ (α β : Fin t) (i j k : Fin r), E (α, i + k) (β, j + k) = E (α, i) (β, j) := by
  constructor
  · rintro ⟨c, rfl⟩ α β i j k
    simp [circulantBlock_apply]
  · intro h
    refine ⟨fun α β i ↦ E (α, i) (β, 0), ?_⟩
    ext ⟨α, i⟩ ⟨β, j⟩
    simp only [circulantBlock_apply]
    have h' := h α β (i - j) 0 j
    simpa [sub_add_cancel, zero_add] using h'

/-- Canonical extraction of the first columns of every circulant block when `IsCirculantBlock E`. -/
theorem circulantBlock_extract {R : Type*} {r t : ℕ} [NeZero r]
    {E : Matrix (Fin t × Fin r) (Fin t × Fin r) R} (hE : IsCirculantBlock E) :
    E = circulantBlock (fun α β i ↦ E (α, i) (β, 0)) := by
  rcases hE with ⟨c, rfl⟩
  congr 1
  ext α β i
  simp [circulantBlock_apply]

theorem isCirculantBlock_zero {R : Type*} [Zero R] {r t : ℕ} :
    IsCirculantBlock (0 : Matrix (Fin t × Fin r) (Fin t × Fin r) R) :=
  ⟨0, circulantBlock_zero.symm⟩

theorem isCirculantBlock_one {R : Type*} [Zero R] [One R] {r t : ℕ} [NeZero r] :
    IsCirculantBlock (1 : Matrix (Fin t × Fin r) (Fin t × Fin r) R) :=
  ⟨fun α β ↦ if α = β then Pi.single 0 1 else 0, circulantBlock_one.symm⟩

theorem isCirculantBlock_add {R : Type*} [Add R] {r t : ℕ}
    {E₁ E₂ : Matrix (Fin t × Fin r) (Fin t × Fin r) R}
    (h₁ : IsCirculantBlock E₁) (h₂ : IsCirculantBlock E₂) :
    IsCirculantBlock (E₁ + E₂) := by
  rcases h₁ with ⟨c₁, rfl⟩
  rcases h₂ with ⟨c₂, rfl⟩
  exact ⟨c₁ + c₂, (circulantBlock_add c₁ c₂).symm⟩

theorem isCirculantBlock_mul {R : Type*} [NonUnitalNonAssocSemiring R] {r t : ℕ}
    {E₁ E₂ : Matrix (Fin t × Fin r) (Fin t × Fin r) R}
    (h₁ : IsCirculantBlock E₁) (h₂ : IsCirculantBlock E₂) :
    IsCirculantBlock (E₁ * E₂) := by
  rcases h₁ with ⟨c₁, rfl⟩
  rcases h₂ with ⟨c₂, rfl⟩
  exact ⟨fun α β ↦ ∑ γ : Fin t, Matrix.circulant (c₁ α γ) *ᵥ c₂ γ β, circulantBlock_mul c₁ c₂⟩

/-- The `R`-subalgebra of `Matrix (Fin t × Fin r) (Fin t × Fin r) R` consisting of matrices with
circulant blocks (`MCB_{r, t}(R)`). -/
@[expose]
def circulantBlockSubalgebra (R : Type*) [CommSemiring R] (r t : ℕ) [NeZero r] :
    Subalgebra R (Matrix (Fin t × Fin r) (Fin t × Fin r) R) where
  carrier := {E | IsCirculantBlock E}
  mul_mem' := isCirculantBlock_mul
  one_mem' := isCirculantBlock_one
  add_mem' := isCirculantBlock_add
  zero_mem' := isCirculantBlock_zero
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨a • (fun α β : Fin t ↦ if α = β then (Pi.single 0 1 : Fin r → R) else 0), ?_⟩
    rw [circulantBlock_smul, circulantBlock_one]

@[simp, grind =]
theorem mem_circulantBlockSubalgebra {R : Type*} [CommSemiring R] {r t : ℕ} [NeZero r]
    {E : Matrix (Fin t × Fin r) (Fin t × Fin r) R} :
    E ∈ circulantBlockSubalgebra R r t ↔ IsCirculantBlock E := Iff.rfl

/-- The quotient polynomial matrix `E(P) ∈ M_t(R[X]/(X^r - 1))` associated to the block generators
`c : Fin t → Fin t → Fin r → R`. -/
@[expose]
noncomputable def circulantBlockPoly {R : Type*} [CommRing R] {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) :
    Matrix (Fin t) (Fin t) (AdjoinRoot (Polynomial.X ^ r - 1 : R[X])) :=
  Matrix.of fun α β ↦ AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) (Matrix.circulantPoly (c α β))

theorem circulantBlockPoly_def {R : Type*} [CommRing R] {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) :
    circulantBlockPoly c =
      Matrix.of fun α β ↦
        AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) (Matrix.circulantPoly (c α β)) := rfl

@[simp, grind =]
theorem circulantBlockPoly_apply {R : Type*} [CommRing R] {r t : ℕ}
    (c : Fin t → Fin t → Fin r → R) (α β : Fin t) :
    circulantBlockPoly c α β =
      AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) (Matrix.circulantPoly (c α β)) := rfl

/-- The scalar `t × t` evaluation matrix `E(z) ∈ M_t(S)` obtained by evaluating each entry
representer polynomial `Matrix.circulantPoly (c α β)` at `z : S`. -/
@[expose]
noncomputable def circulantBlockEval {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r t : ℕ} (c : Fin t → Fin t → Fin r → R) (z : S) : Matrix (Fin t) (Fin t) S :=
  Matrix.of fun α β ↦ Polynomial.aeval z (Matrix.circulantPoly (c α β))

theorem circulantBlockEval_def {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r t : ℕ} (c : Fin t → Fin t → Fin r → R) (z : S) :
    circulantBlockEval c z =
      Matrix.of fun α β ↦ Polynomial.aeval z (Matrix.circulantPoly (c α β)) := rfl

@[simp, grind =]
theorem circulantBlockEval_apply {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {r t : ℕ} (c : Fin t → Fin t → Fin r → R) (z : S) (α β : Fin t) :
    circulantBlockEval c z α β = Polynomial.aeval z (Matrix.circulantPoly (c α β)) := rfl

private lemma adjoinRoot_aeval_cyclicShift_zero {R : Type*} [CommRing R] {r : ℕ} [NeZero r] :
    Polynomial.aeval (cyclicShift R r) (Polynomial.X ^ r - 1 : R[X]) = 0 := by
  simp [cyclicShift_pow_self]

private noncomputable def adjoinRootToCirculantAlgHom (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    AdjoinRoot (Polynomial.X ^ r - 1 : R[X]) →ₐ[R] Matrix (Fin r) (Fin r) R :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X ^ r - 1 : R[X])})
    (Polynomial.aeval (cyclicShift R r)) fun p hp ↦ by
      rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
      rw [map_mul, adjoinRoot_aeval_cyclicShift_zero, zero_mul]

private lemma adjoinRootToCirculantAlgHom_mk {R : Type*} [CommRing R] {r : ℕ} [NeZero r]
    (p : R[X]) :
    adjoinRootToCirculantAlgHom R r (AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) p) =
      Polynomial.aeval (cyclicShift R r) p := rfl

private lemma adjoinRootToCirculantAlgHom_mk_circulantPoly {R : Type*} [CommRing R] {r : ℕ}
    [NeZero r] (c : Fin r → R) :
    adjoinRootToCirculantAlgHom R r
        (AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) (Matrix.circulantPoly c)) =
      Matrix.circulant c := by
  rw [adjoinRootToCirculantAlgHom_mk, aeval_circulantPoly_cyclicShift]

private lemma adjoinRoot_exists_circulantPoly {R : Type*} [CommRing R] {r : ℕ} [NeZero r]
    (x : AdjoinRoot (Polynomial.X ^ r - 1 : R[X])) :
    ∃ c : Fin r → R,
      x = AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) (Matrix.circulantPoly c) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  set P : R[X] := Polynomial.X ^ r - 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C (1 : R) (NeZero.ne r)
  set q : R[X] := p %ₘ P
  have hmk : AdjoinRoot.mk P p = AdjoinRoot.mk P q := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨p /ₘ P, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div p P
    exact (eq_sub_of_add_eq' hdiv).symm
  refine ⟨fun k : Fin r ↦ q.coeff (k : ℕ), ?_⟩
  rw [hmk]
  congr 1
  ext k
  rw [Matrix.coeff_circulantPoly]
  by_cases hk : k < r
  · simp [hk]
  · rw [dite_eq_right hk]
    nontriviality R
    by_cases hq0 : q = 0
    · simp [hq0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg_P : P.natDegree = r := by
        simpa [P, map_one] using (Polynomial.natDegree_X_pow_sub_C (n := r) (a := (1 : R)))
      have hlt : q.degree < P.degree := Polynomial.degree_modByMonic_lt p hP_monic
      rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
        hdeg_P] at hlt
      have hlt' : q.natDegree < r := WithBot.coe_lt_coe.mp hlt
      omega

private lemma adjoinRootToCirculantAlgHom_injective {R : Type*} [CommRing R] {r : ℕ} [NeZero r] :
    Function.Injective (adjoinRootToCirculantAlgHom R r) := by
  intro x y hxy
  obtain ⟨c₁, rfl⟩ := adjoinRoot_exists_circulantPoly x
  obtain ⟨c₂, rfl⟩ := adjoinRoot_exists_circulantPoly y
  rw [adjoinRootToCirculantAlgHom_mk_circulantPoly,
    adjoinRootToCirculantAlgHom_mk_circulantPoly] at hxy
  rw [Matrix.Fin.circulant_injective r hxy]

/-- **Algebra isomorphism `M_t(R[X]/(X^r - 1)) ≃ₐ[R] MCB_{r, t}(R)`**: sending a matrix of
polynomials modulo `X^r - 1` to the block matrix obtained by evaluating each entry at the cyclic
shift matrix `cyclicShift R r`. -/
noncomputable def circulantBlockAlgEquiv (R : Type*) [CommRing R] (r t : ℕ) [NeZero r] :
    Matrix (Fin t) (Fin t) (AdjoinRoot (Polynomial.X ^ r - 1 : R[X])) ≃ₐ[R]
      circulantBlockSubalgebra R r t :=
  let φ : Matrix (Fin t) (Fin t) (AdjoinRoot (Polynomial.X ^ r - 1 : R[X])) →ₐ[R]
      circulantBlockSubalgebra R r t :=
    { toFun := fun M ↦
        ⟨Matrix.of fun p q ↦ adjoinRootToCirculantAlgHom R r (M p.1 q.1) p.2 q.2, by
          refine ⟨fun α β i ↦ adjoinRootToCirculantAlgHom R r (M α β) i 0, ?_⟩
          ext ⟨α, i⟩ ⟨β, j⟩
          obtain ⟨c, hc⟩ := adjoinRoot_exists_circulantPoly (M α β)
          have hval : adjoinRootToCirculantAlgHom R r (M α β) = Matrix.circulant c := by
            rw [hc]
            exact adjoinRootToCirculantAlgHom_mk_circulantPoly c
          simp only [Matrix.of_apply, circulantBlock_apply, hval, Matrix.circulant_apply,
            sub_zero]⟩
      map_one' := by
        apply Subtype.ext
        ext ⟨α, i⟩ ⟨β, j⟩
        simp only [Matrix.of_apply, Subalgebra.coe_one, Matrix.one_apply, Prod.mk.injEq]
        by_cases hαβ : α = β
        · subst hαβ
          simp [map_one, Matrix.one_apply]
        · simp [hαβ, map_zero]
      map_mul' := fun M N ↦ by
        apply Subtype.ext
        ext ⟨α, i⟩ ⟨β, j⟩
        simp only [Matrix.of_apply, Subalgebra.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type,
          map_sum, map_mul, Matrix.sum_apply]
      map_zero' := by
        apply Subtype.ext
        ext ⟨α, i⟩ ⟨β, j⟩
        simp [map_zero]
      map_add' := fun M N ↦ by
        apply Subtype.ext
        ext ⟨α, i⟩ ⟨β, j⟩
        simp [map_add]
      commutes' := fun a ↦ by
        apply Subtype.ext
        ext ⟨α, i⟩ ⟨β, j⟩
        simp only [Matrix.of_apply, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul,
          Subalgebra.coe_one, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
        by_cases hαβ : α = β
        · subst hαβ
          simp [map_smul, map_one, Matrix.one_apply]
        · simp [hαβ, map_zero] }
  AlgEquiv.ofBijective φ <| by
    constructor
    · intro M N hMN
      ext α β
      apply adjoinRootToCirculantAlgHom_injective
      ext i j
      have h := congrFun (congrFun (congrArg Subtype.val hMN) (α, i)) (β, j)
      simpa [φ] using h
    · rintro ⟨E, hE⟩
      rcases hE with ⟨c, rfl⟩
      refine ⟨circulantBlockPoly c, ?_⟩
      apply Subtype.ext
      ext ⟨α, i⟩ ⟨β, j⟩
      have hval : adjoinRootToCirculantAlgHom R r (circulantBlockPoly c α β) =
          Matrix.circulant (c α β) :=
        adjoinRootToCirculantAlgHom_mk_circulantPoly (c α β)
      change adjoinRootToCirculantAlgHom R r (circulantBlockPoly c α β) i j = c α β (i - j)
      rw [hval, Matrix.circulant_apply]

@[simp, grind =]
theorem coe_circulantBlockAlgEquiv_circulantBlockPoly {R : Type*} [CommRing R] {r t : ℕ}
    [NeZero r] (c : Fin t → Fin t → Fin r → R) :
    ((circulantBlockAlgEquiv R r t (circulantBlockPoly c)) :
        Matrix (Fin t × Fin r) (Fin t × Fin r) R) =
      circulantBlock c := by
  ext ⟨α, i⟩ ⟨β, j⟩
  have hval :
      adjoinRootToCirculantAlgHom R r (circulantBlockPoly c α β) = Matrix.circulant (c α β) :=
    adjoinRootToCirculantAlgHom_mk_circulantPoly (c α β)
  change adjoinRootToCirculantAlgHom R r (circulantBlockPoly c α β) i j = c α β (i - j)
  rw [hval, Matrix.circulant_apply]

@[simp, grind =]
theorem circulantBlockAlgEquiv_symm_circulantBlock {R : Type*} [CommRing R] {r t : ℕ}
    [NeZero r] (c : Fin t → Fin t → Fin r → R) :
    (circulantBlockAlgEquiv R r t).symm
        ⟨circulantBlock c, isCirculantBlock_circulantBlock c⟩ =
      circulantBlockPoly c := by
  apply (circulantBlockAlgEquiv R r t).injective
  apply Subtype.ext
  simp

end CirculantBlockBasic

/-! ### 4. Block-diagonalization and determinant product formulas -/

section BlockDiagonalization

/-- The block-diagonal DFT matrix `I_t ⊗ F_r` on `Fin t × Fin r`. -/
@[expose]
noncomputable def blockDftMatrix (r t : ℕ) : Matrix (Fin t × Fin r) (Fin t × Fin r) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then dftMatrix r p.2 q.2 else 0

theorem blockDftMatrix_def (r t : ℕ) :
    blockDftMatrix r t =
      Matrix.of fun p q ↦ if p.1 = q.1 then dftMatrix r p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem blockDftMatrix_apply (r t : ℕ) (α β : Fin t) (i j : Fin r) :
    blockDftMatrix r t (α, i) (β, j) = if α = β then dftMatrix r i j else 0 := rfl

private lemma blockDftMatrix_mul_invBlock {r : ℕ} (hr : 0 < r) (t : ℕ) :
    blockDftMatrix r t *
        (Matrix.of fun p q : Fin t × Fin r ↦ if p.1 = q.1 then (dftMatrix r)⁻¹ p.2 q.2 else 0) =
      1 := by
  have : NeZero r := ⟨hr.ne'⟩
  have hunit : IsUnit (dftMatrix r) := isUnit_dftMatrix r
  have hmul_inv : dftMatrix r * (dftMatrix r)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  ext ⟨α, i⟩ ⟨β, j⟩
  simp only [Matrix.mul_apply, blockDftMatrix_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hαβ : α = β
  · subst hαβ
    rw [Finset.sum_eq_single α]
    · simpa only [ite_true, true_and, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hmul_inv i) j
    · intro γ _ hγα; simp [hγα.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right (by simp [hαβ])]
    refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [hαβ]
    · simp [hαγ]

private lemma invBlock_mul_blockDftMatrix {r : ℕ} (hr : 0 < r) (t : ℕ) :
    (Matrix.of fun p q : Fin t × Fin r ↦ if p.1 = q.1 then (dftMatrix r)⁻¹ p.2 q.2 else 0) *
        blockDftMatrix r t =
      1 := by
  have : NeZero r := ⟨hr.ne'⟩
  have hunit : IsUnit (dftMatrix r) := isUnit_dftMatrix r
  have hinv_mul : (dftMatrix r)⁻¹ * dftMatrix r = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  ext ⟨α, i⟩ ⟨β, j⟩
  simp only [Matrix.mul_apply, blockDftMatrix_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hαβ : α = β
  · subst hαβ
    rw [Finset.sum_eq_single α]
    · simpa only [ite_true, true_and, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hinv_mul i) j
    · intro γ _ hγα; simp [hγα.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right (by simp [hαβ])]
    refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ; simp [hαβ]
    · simp [hαγ]

/-- The block-diagonal DFT matrix is invertible for `0 < r`. -/
theorem isUnit_blockDftMatrix {r : ℕ} (hr : 0 < r) (t : ℕ) :
    IsUnit (blockDftMatrix r t) :=
  ⟨⟨blockDftMatrix r t,
    Matrix.of fun p q : Fin t × Fin r ↦ if p.1 = q.1 then (dftMatrix r)⁻¹ p.2 q.2 else 0,
    blockDftMatrix_mul_invBlock hr t, invBlock_mul_blockDftMatrix hr t⟩, rfl⟩

/-- Entrywise formula for `(blockDftMatrix r t)⁻¹` when `0 < r`. -/
theorem blockDftMatrix_inv_apply {r : ℕ} (hr : 0 < r) (t : ℕ) (α β : Fin t) (i j : Fin r) :
    (blockDftMatrix r t)⁻¹ (α, i) (β, j) = if α = β then (dftMatrix r)⁻¹ i j else 0 := by
  rw [Matrix.inv_eq_left_inv (invBlock_mul_blockDftMatrix hr t)]
  rfl

/-- **MCB block-diagonalization theorem**: conjugating `circulantBlock c` by `blockDftMatrix r t`
produces the exact `Matrix.blockDiagonal` matrix (on `Fin t × Fin r`, where Mathlib's
`Matrix.blockDiagonal` places the block index in the second coordinate `Fin r`) whose `i`-th
`t × t` diagonal block is `circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ)))`. -/
theorem dft_conj_circulantBlock {r t : ℕ} (hr : 0 < r) (c : Fin t → Fin t → Fin r → ℂ) :
    blockDftMatrix r t * circulantBlock c * (blockDftMatrix r t)⁻¹ =
      Matrix.blockDiagonal
        (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ)))) := by
  ext ⟨α, i⟩ ⟨β, j⟩
  rw [Matrix.blockDiagonal_apply]
  have hmul_left : ∀ (γ : Fin t) (k : Fin r),
      (blockDftMatrix r t * circulantBlock c) (α, i) (γ, k) =
        (dftMatrix r * Matrix.circulant (c α γ)) i k := by
    intro γ k
    simp only [Matrix.mul_apply, blockDftMatrix_apply, circulantBlock_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · simp [Matrix.circulant_apply]
    · intro δ _ hδα; simp [hδα.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hconj :
      (blockDftMatrix r t * circulantBlock c * (blockDftMatrix r t)⁻¹) (α, i) (β, j) =
        (dftMatrix r * Matrix.circulant (c α β) * (dftMatrix r)⁻¹) i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [blockDftMatrix_inv_apply hr t]
    rw [Finset.sum_eq_single β]
    · simp only [ite_true]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmul_left β k]
    · intro γ _ hγβ; simp [hγβ]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hconj, dftMatrix_mul_circulant_mul_inv hr, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [circulantBlockEval_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  · simp [hij]

/-- Reindexed commutation form of `dft_conj_circulantBlock`: applying `Equiv.prodComm` places the
block index `Fin r` first and the inner `t × t` index `Fin t` second. -/
theorem dft_conj_circulantBlock_prodComm {r t : ℕ} (hr : 0 < r) (c : Fin t → Fin t → Fin r → ℂ) :
    (blockDftMatrix r t * circulantBlock c * (blockDftMatrix r t)⁻¹).reindex
        (Equiv.prodComm (Fin t) (Fin r)) (Equiv.prodComm (Fin t) (Fin r)) =
      (Matrix.blockDiagonal
        (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))))).reindex
          (Equiv.prodComm (Fin t) (Fin r)) (Equiv.prodComm (Fin t) (Fin r)) := by
  rw [dft_conj_circulantBlock hr c]

/-- **Flat `Fin (t * r)` similarity theorem**: for `0 < r` and `c : Fin t → Fin t → Fin r → ℂ`,
there exists an invertible matrix `X : Matrix (Fin (t * r)) (Fin (t * r)) ℂ` (obtained by
conjugating by the block-DFT and the stride-commutation permutation `α * r + β ↦ β * t + α`) such
that `X * E_flat * X⁻¹` equals the `r`-block diagonal matrix of `t × t` blocks
`circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ)))` under `finProdFinEquiv`. -/
theorem exists_isUnit_conj_circulantBlock_reindex_eq_blockDiagonal {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℂ) :
    ∃ X : Matrix (Fin (t * r)) (Fin (t * r)) ℂ,
      IsUnit X ∧
      X * (circulantBlock c).reindex finProdFinEquiv finProdFinEquiv * X⁻¹ =
        (Matrix.blockDiagonal
          (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))))).reindex
            ((Equiv.prodComm (Fin t) (Fin r)).trans
              (finProdFinEquiv.trans (finCongr (Nat.mul_comm r t))))
            ((Equiv.prodComm (Fin t) (Fin r)).trans
              (finProdFinEquiv.trans (finCongr (Nat.mul_comm r t)))) := by
  let e₁ : Fin t × Fin r ≃ Fin (t * r) := finProdFinEquiv
  let e₂ : Fin t × Fin r ≃ Fin (t * r) :=
    (Equiv.prodComm (Fin t) (Fin r)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm r t)))
  let σ : Equiv.Perm (Fin (t * r)) := e₁.symm.trans e₂
  let Q : Matrix (Fin (t * r)) (Fin (t * r)) ℂ :=
    Matrix.of fun a b ↦ if a = σ b then 1 else 0
  let Qinv : Matrix (Fin (t * r)) (Fin (t * r)) ℂ :=
    Matrix.of fun a b ↦ if σ a = b then 1 else 0
  have hQ_mul : Q * Qinv = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp
    · intro x _ hx
      have hne : a ≠ σ x := fun h ↦ hx (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hQinv_mul : Qinv * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qinv, hQ_mul, hQinv_mul⟩, rfl⟩
  let L : Matrix (Fin (t * r)) (Fin (t * r)) ℂ :=
    (blockDftMatrix r t).reindex e₁ e₁
  have hL_unit : IsUnit L := by
    have h := isUnit_blockDftMatrix hr t
    exact h.map (Matrix.reindexRingEquiv ℂ e₁).toRingHom
  let X : Matrix (Fin (t * r)) (Fin (t * r)) ℂ := Q * L
  have hX_unit : IsUnit X := hQ_unit.mul hL_unit
  have hL_inv : L⁻¹ = ((blockDftMatrix r t)⁻¹).reindex e₁ e₁ := by
    have hleft : ((blockDftMatrix r t)⁻¹).reindex e₁ e₁ * L = 1 := by
      have hinv : (blockDftMatrix r t)⁻¹ * blockDftMatrix r t = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockDftMatrix hr t))
      simpa [L, Matrix.reindexRingEquiv] using
        congrArg (Matrix.reindexRingEquiv ℂ e₁) hinv
    exact Matrix.inv_eq_left_inv hleft
  have hX_inv : X⁻¹ = L⁻¹ * Qinv := by
    have hleft : (L⁻¹ * Qinv) * X = 1 := by
      have hLleft : L⁻¹ * L = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit)
      calc (L⁻¹ * Qinv) * (Q * L) = L⁻¹ * (Qinv * Q) * L := by simp [Matrix.mul_assoc]
        _ = L⁻¹ * 1 * L := by rw [hQinv_mul]
        _ = 1 := by rw [Matrix.mul_one, hLleft]
    exact Matrix.inv_eq_left_inv hleft
  have hLEL :
      L * (circulantBlock c).reindex e₁ e₁ * L⁻¹ =
        (Matrix.blockDiagonal
          (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))))).reindex
            e₁ e₁ := by
    rw [hL_inv]
    have h := congrArg (Matrix.reindexRingEquiv ℂ e₁) (dft_conj_circulantBlock hr c)
    simpa [L, Matrix.reindexRingEquiv] using h
  refine ⟨X, hX_unit, ?_⟩
  have hconjQ :
      X * (circulantBlock c).reindex e₁ e₁ * X⁻¹ =
        Q * (L * (circulantBlock c).reindex e₁ e₁ * L⁻¹) * Qinv := by
    simp only [X, hX_inv, Matrix.mul_assoc]
  rw [hconjQ, hLEL]
  ext a b
  set D := Matrix.blockDiagonal
    (fun i : Fin r ↦ circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ))))
  have hQD : ∀ x y, (Q * D.reindex e₁ e₁) x y = D (e₁.symm (σ.symm x)) (e₁.symm y) := by
    intro x y
    rw [Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (σ.symm x)]
    · simp
    · intro z _ hz
      have hne : x ≠ σ z := fun h ↦ hz (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ.symm b)]
  · rw [hQD]
    have hQinv_one : Qinv (σ.symm b) b = 1 := by simp [Qinv]
    rw [hQinv_one, mul_one]
    have hsym : ∀ u : Fin (t * r), e₁.symm (σ.symm u) = e₂.symm u := by
      intro u
      simp [σ]
    rw [hsym a, hsym b, Matrix.reindex_apply, Matrix.submatrix_apply]
  · intro y _ hy
    have hne : σ y ≠ b := fun h ↦ hy (by rw [← h, Equiv.symm_apply_apply])
    simp [Qinv, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Determinant product formula (negative-power indexing)** for complex `MCB_{r, t}` matrices. -/
theorem det_circulantBlock_eq_prod_det_eval_neg_zpow {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℂ) :
    (circulantBlock c).det =
      ∏ i : Fin r, (circulantBlockEval c ((primRootComplex r) ^ (-(i : ℤ)))).det := by
  have hunit : IsUnit (blockDftMatrix r t) := isUnit_blockDftMatrix hr t
  have hmul_inv : blockDftMatrix r t * (blockDftMatrix r t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hdet_inv : (blockDftMatrix r t).det * (blockDftMatrix r t)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hmul_inv, Matrix.det_one]
  have h := congrArg Matrix.det (dft_conj_circulantBlock hr c)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_blockDiagonal] at h
  have hcancel :
      (blockDftMatrix r t).det * (circulantBlock c).det * (blockDftMatrix r t)⁻¹.det =
        (circulantBlock c).det := by
    calc (blockDftMatrix r t).det * (circulantBlock c).det * (blockDftMatrix r t)⁻¹.det
        = ((blockDftMatrix r t).det * (blockDftMatrix r t)⁻¹.det) * (circulantBlock c).det := by
          ring
      _ = (circulantBlock c).det := by rw [hdet_inv, one_mul]
  rwa [hcancel] at h

/-- **Determinant product formula** for complex `MCB_{r, t}` matrices:
`(circulantBlock c).det = ∏ j : Fin r, (circulantBlockEval c ((primRootComplex r) ^ (j : ℕ))).det`.
-/
theorem det_circulantBlock_eq_prod_det_eval_complex {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℂ) :
    (circulantBlock c).det =
      ∏ j : Fin r, (circulantBlockEval c ((primRootComplex r) ^ (j : ℕ))).det := by
  have : NeZero r := ⟨hr.ne'⟩
  have hne0 : primRootComplex r ≠ 0 := primRootComplex_ne_zero r
  rw [det_circulantBlock_eq_prod_det_eval_neg_zpow hr c]
  refine Fintype.prod_equiv (Equiv.neg (Fin r)) _ _ fun i ↦ ?_
  congr 2
  have hmod : ((-(i : ℤ)) : ℤ) ≡ (((-i : Fin r) : ℕ) : ℤ) [ZMOD (r : ℤ)] := by
    have hadd : ((-i : Fin r) + i : Fin r) = 0 := neg_add_cancel i
    have hval : (((-i : Fin r) : ℕ) + (i : ℕ)) % r = 0 := by
      rw [← Fin.val_add, hadd]; rfl
    have hdvd_nat : r ∣ ((-i : Fin r) : ℕ) + (i : ℕ) := Nat.dvd_of_mod_eq_zero hval
    obtain ⟨q, hq⟩ := hdvd_nat
    rw [Int.modEq_iff_dvd]
    refine ⟨q, ?_⟩
    have hq' : (((-i : Fin r) : ℕ) : ℤ) + (i : ℤ) = (r : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
  rw [← zpow_natCast (primRootComplex r)]
  have hexp : -(i : ℤ) = (((-i : Fin r) : ℕ) : ℤ) + (r : ℤ) * q := by linarith
  have hpow_r : (primRootComplex r) ^ (r : ℤ) = 1 := by
    rw [zpow_natCast, primRootComplex_pow_self]
  rw [hexp, zpow_add₀ hne0, _root_.zpow_mul, hpow_r, _root_.one_zpow, mul_one]
  rfl

/-- **Algebra-extension determinant product formula** from any commutative ring `R` with an
`Algebra R ℂ` instance (in particular `ℚ`) to `ℂ`:
`algebraMap R ℂ (circulantBlock c).det = ∏ j : Fin r, (circulantBlockEval c (ω_r ^ j)).det`. -/
theorem algebraMap_det_circulantBlock_eq_prod_det_eval {R : Type*} [CommRing R] [Algebra R ℂ]
    {r t : ℕ} (hr : 0 < r) (c : Fin t → Fin t → Fin r → R) :
    algebraMap R ℂ (circulantBlock c).det =
      ∏ j : Fin r, (circulantBlockEval c ((primRootComplex r) ^ (j : ℕ))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_circulantBlock,
    det_circulantBlock_eq_prod_det_eval_complex hr]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  ext α β
  simp only [circulantBlockEval_apply, Matrix.aeval_circulantPoly]
  rfl

end BlockDiagonalization

/-! ### 5. Determinant evaluation and the MCB group -/

section DetEvalAndGroup

/-- **Determinant evaluation lemma**: for any `R`-algebra `S` and `r`-th root of unity `z : S`
(`z ^ r = 1`), lifting the quotient ring homomorphism `R[X]/(X^r - 1) →+* S` sending `X ↦ z`
satisfies `ev (circulantBlockPoly c).det = (circulantBlockEval c z).det`. -/
theorem lift_det_circulantBlockPoly_eq_det_eval {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {r t : ℕ} (c : Fin t → Fin t → Fin r → R) {z : S} (hz : z ^ r = 1) :
    AdjoinRoot.lift (algebraMap R S) z
        (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz])
        (circulantBlockPoly c).det =
      (circulantBlockEval c z).det := by
  let ev : AdjoinRoot (Polynomial.X ^ r - 1 : R[X]) →+* S :=
    AdjoinRoot.lift (algebraMap R S) z
      (by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hz])
  change ev (circulantBlockPoly c).det = (circulantBlockEval c z).det
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun α β ↦ ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, circulantBlockPoly_apply,
    circulantBlockEval_apply, ev, AdjoinRoot.lift_mk, Polynomial.aeval_def]

/-- Polynomial-representative form of `lift_det_circulantBlockPoly_eq_det_eval`: if `p : R[X]`
represents `(circulantBlockPoly c).det` in `R[X]/(X^r - 1)` and `z ^ r = 1`, then
`Polynomial.aeval z p = (circulantBlockEval c z).det`. -/
theorem aeval_det_circulantBlockPoly_eq_det_eval {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {r t : ℕ} (c : Fin t → Fin t → Fin r → R) {p : R[X]}
    (hp : AdjoinRoot.mk (Polynomial.X ^ r - 1 : R[X]) p = (circulantBlockPoly c).det)
    {z : S} (hz : z ^ r = 1) :
    Polynomial.aeval z p = (circulantBlockEval c z).det := by
  rw [← lift_det_circulantBlockPoly_eq_det_eval c hz, ← hp, AdjoinRoot.lift_mk,
    Polynomial.aeval_def]

private lemma isUnit_in_subalgebra_of_isUnit_matrix {K : Type*} [Field K] {n : Type*}
    [Fintype n] [DecidableEq n] (S : Subalgebra K (Matrix n n K)) {A : Matrix n n K}
    (hA_mem : A ∈ S) (hA_unit : IsUnit A) :
    IsUnit (⟨A, hA_mem⟩ : S) := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have hdet_eq := Matrix.det_eq_sign_charpoly_coeff A
  have hcp0 : A.charpoly.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hdet_ne hdet_eq
  let q : K[X] := A.charpoly.divX
  have hdivX : Polynomial.X * q + Polynomial.C (A.charpoly.coeff 0) = A.charpoly :=
    Polynomial.X_mul_divX_add A.charpoly
  let c0 : K := A.charpoly.coeff 0
  let B : S := -(c0⁻¹ • Polynomial.aeval (⟨A, hA_mem⟩ : S) q)
  have hAB : (⟨A, hA_mem⟩ : S) * B = 1 := by
    have haeval_zero : Polynomial.aeval (⟨A, hA_mem⟩ : S) A.charpoly = 0 := by
      apply Subtype.ext
      rw [Polynomial.aeval_subalgebra_coe, Matrix.aeval_self_charpoly, Subalgebra.coe_zero]
    have hlin : (⟨A, hA_mem⟩ : S) * Polynomial.aeval (⟨A, hA_mem⟩ : S) q +
        algebraMap K S c0 = 0 := by
      have h := congrArg (Polynomial.aeval (⟨A, hA_mem⟩ : S)) hdivX
      simpa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, c0, haeval_zero] using h
    have hmul : (⟨A, hA_mem⟩ : S) * Polynomial.aeval (⟨A, hA_mem⟩ : S) q =
        -(algebraMap K S c0) := eq_neg_of_add_eq_zero_left hlin
    dsimp only [B]
    rw [mul_neg, mul_smul_comm, hmul, smul_neg, neg_neg, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hcp0, one_smul]
  have hBA : B * (⟨A, hA_mem⟩ : S) = 1 := by
    have hcomm : Commute (⟨A, hA_mem⟩ : S) (Polynomial.aeval (⟨A, hA_mem⟩ : S) q) := by
      have hX : Commute Polynomial.X q := Commute.all Polynomial.X q
      simpa [Polynomial.aeval_X] using hX.map (Polynomial.aeval (⟨A, hA_mem⟩ : S))
    have hcommB : Commute (⟨A, hA_mem⟩ : S) B := by
      dsimp only [B]
      exact (hcomm.smul_right c0⁻¹).neg_right
    rw [← hcommB.eq, hAB]
  exact ⟨⟨⟨A, hA_mem⟩, B, hAB, hBA⟩, rfl⟩

/-- Over any field `K` and `[NeZero r]`, `circulantBlock c` is invertible as an `rt × rt` matrix if
and only if `circulantBlockPoly c` is invertible in `M_t(K[X]/(X^r - 1))`. -/
theorem isUnit_circulantBlock_iff_isUnit_poly {K : Type*} [Field K] {r t : ℕ} [NeZero r]
    (c : Fin t → Fin t → Fin r → K) :
    IsUnit (circulantBlock c) ↔ IsUnit (circulantBlockPoly c) := by
  constructor
  · intro hunit
    have hsub : IsUnit (⟨circulantBlock c, isCirculantBlock_circulantBlock c⟩ :
        circulantBlockSubalgebra K r t) :=
      isUnit_in_subalgebra_of_isUnit_matrix (circulantBlockSubalgebra K r t)
        (isCirculantBlock_circulantBlock c) hunit
    have hmapped := hsub.map (circulantBlockAlgEquiv K r t).symm.toRingHom
    simpa [circulantBlockAlgEquiv_symm_circulantBlock] using hmapped
  · intro hunit
    have hsub := hunit.map (circulantBlockAlgEquiv K r t).toRingHom
    have hmat := hsub.map (circulantBlockSubalgebra K r t).val.toRingHom
    simpa [coe_circulantBlockAlgEquiv_circulantBlockPoly] using hmat

/-- Over any field `K` and `[NeZero r]`, `circulantBlock c` is invertible if and only if
`(circulantBlockPoly c).det` is a unit in `K[X]/(X^r - 1)`. -/
theorem isUnit_circulantBlock_iff_isUnit_det_poly {K : Type*} [Field K] {r t : ℕ} [NeZero r]
    (c : Fin t → Fin t → Fin r → K) :
    IsUnit (circulantBlock c) ↔ IsUnit (circulantBlockPoly c).det := by
  rw [isUnit_circulantBlock_iff_isUnit_poly, Matrix.isUnit_iff_isUnit_det]

/-- **Closure of `MCB_{r, t}(K)` under matrix inversion**: over any field `K` and `[NeZero r]`,
if `E ∈ MCB_{r, t}(K)` is invertible, then `E⁻¹ ∈ MCB_{r, t}(K)`. -/
theorem isCirculantBlock_inv {K : Type*} [Field K] {r t : ℕ} [NeZero r]
    {E : Matrix (Fin t × Fin r) (Fin t × Fin r) K}
    (hE : IsCirculantBlock E) (hunit : IsUnit E) :
    IsCirculantBlock E⁻¹ := by
  have hsub : IsUnit (⟨E, hE⟩ : circulantBlockSubalgebra K r t) :=
    isUnit_in_subalgebra_of_isUnit_matrix (circulantBlockSubalgebra K r t) hE hunit
  obtain ⟨u, hu⟩ := hsub
  have hleft : ((↑u⁻¹ : circulantBlockSubalgebra K r t) :
      Matrix (Fin t × Fin r) (Fin t × Fin r) K) * E = 1 := by
    have h := congrArg Subtype.val u.inv_mul
    simpa [hu] using h
  rw [Matrix.inv_eq_left_inv hleft]
  exact (↑u⁻¹ : circulantBlockSubalgebra K r t).property

/-- The subgroup of `GL (Fin t × Fin r) K` consisting of all nonsingular matrices with circulant
blocks (`MCB_{r, t}(K) ∩ GL_{rt}(K)`). -/
@[expose]
def circulantBlockSubgroup (K : Type*) [Field K] (r t : ℕ) [NeZero r] :
    Subgroup (Matrix.GeneralLinearGroup (Fin t × Fin r) K) where
  carrier := {g | IsCirculantBlock (g : Matrix (Fin t × Fin r) (Fin t × Fin r) K)}
  mul_mem' h₁ h₂ := isCirculantBlock_mul h₁ h₂
  one_mem' := isCirculantBlock_one
  inv_mem' {g} hg := by
    change IsCirculantBlock ((↑g⁻¹ : Matrix (Fin t × Fin r) (Fin t × Fin r) K))
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact isCirculantBlock_inv hg g.isUnit

@[simp, grind =]
theorem mem_circulantBlockSubgroup {K : Type*} [Field K] {r t : ℕ} [NeZero r]
    {g : Matrix.GeneralLinearGroup (Fin t × Fin r) K} :
    g ∈ circulantBlockSubgroup K r t ↔
      IsCirculantBlock (g : Matrix (Fin t × Fin r) (Fin t × Fin r) K) := Iff.rfl

end DetEvalAndGroup

/-! ### 6. Rational MCB cyclotomic singularity reduction -/

section RationalSingularity

private lemma isUnit_adjoinRoot_mk_iff_isCoprime {K : Type*} [Field K] {P f : K[X]} :
    IsUnit (AdjoinRoot.mk P f) ↔ IsCoprime f P := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot P)
    have h1 : AdjoinRoot.mk P (f * g - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu, hg, Units.mul_inv, sub_self]
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp h1
    refine ⟨g, -q, ?_⟩
    linear_combination hq
  · rintro ⟨a, b, hab⟩
    refine ⟨⟨AdjoinRoot.mk P f, AdjoinRoot.mk P a, ?_, ?_⟩, rfl⟩
    · rw [← map_mul]
      have h : AdjoinRoot.mk P (f * a - 1) = 0 := by
        rw [AdjoinRoot.mk_eq_zero]
        refine ⟨-b, ?_⟩
        linear_combination hab
      rw [map_sub, map_one, sub_eq_zero] at h
      exact h
    · rw [← map_mul]
      have h : AdjoinRoot.mk P (a * f - 1) = 0 := by
        rw [AdjoinRoot.mk_eq_zero]
        refine ⟨-b, ?_⟩
        linear_combination hab
      rw [map_sub, map_one, sub_eq_zero] at h
      exact h

/-- **Rational MCB cyclotomic singularity reduction**: for `0 < r` and
`c : Fin t → Fin t → Fin r → ℚ`, `circulantBlock c` is singular if and only if the `t × t` complex
matrix `circulantBlockEval c (primRootComplex k)` is singular for some divisor `k ∈ r.divisors`. -/
theorem det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero {r t : ℕ} (hr : 0 < r)
    (c : Fin t → Fin t → Fin r → ℚ) :
    (circulantBlock c).det = 0 ↔
      ∃ k ∈ r.divisors, (circulantBlockEval c (primRootComplex k)).det = 0 := by
  have : NeZero r := ⟨hr.ne'⟩
  constructor
  · intro hdet
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (circulantBlockPoly c).det
    have hnot_unit_mat : ¬ IsUnit (circulantBlock c) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      exact hdet
    have hnot_unit_det : ¬ IsUnit (circulantBlockPoly c).det :=
      mt (isUnit_circulantBlock_iff_isUnit_det_poly c).mpr hnot_unit_mat
    rw [← hp, isUnit_adjoinRoot_mk_iff_isCoprime] at hnot_unit_det
    have hprod : ∏ k ∈ r.divisors, Polynomial.cyclotomic k ℚ = Polynomial.X ^ r - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hr ℚ
    have hnot_all_cop : ¬ ∀ k ∈ r.divisors, IsCoprime p (Polynomial.cyclotomic k ℚ) := by
      intro hall
      exact hnot_unit_det (hprod ▸ IsCoprime.prod_right hall)
    push Not at hnot_all_cop
    obtain ⟨k, hk_mem, hnot_cop⟩ := hnot_all_cop
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_mem
    have hk_dvd : k ∣ r := Nat.dvd_of_mem_divisors hk_mem
    have hirr : Irreducible (Polynomial.cyclotomic k ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hk_pos
    have hdvd_p : Polynomial.cyclotomic k ℚ ∣ p := by
      by_contra hndvd
      exact hnot_cop (hirr.coprime_iff_not_dvd.mpr hndvd).symm
    have hω_root : Polynomial.aeval (primRootComplex k) (Polynomial.cyclotomic k ℚ) = 0 := by
      have hprim : IsPrimitiveRoot (primRootComplex k) k := isPrimitiveRoot_primRootComplex hk_pos
      have hmin := Polynomial.cyclotomic_eq_minpoly_rat hprim hk_pos
      rw [hmin]
      exact minpoly.aeval ℚ (primRootComplex k)
    have hp_zero : Polynomial.aeval (primRootComplex k) p = 0 := by
      rcases hdvd_p with ⟨q, rfl⟩
      rw [map_mul, hω_root, zero_mul]
    have hpow_r : (primRootComplex k) ^ r = 1 := by
      rcases hk_dvd with ⟨m, rfl⟩
      rw [pow_mul, primRootComplex_pow_self, one_pow]
    refine ⟨k, hk_mem, ?_⟩
    rw [← aeval_det_circulantBlockPoly_eq_det_eval c hp hpow_r]
    exact hp_zero
  · rintro ⟨k, hk_mem, hdet_k⟩
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk_mem
    have hk_dvd : k ∣ r := Nat.dvd_of_mem_divisors hk_mem
    have hzero_alg : algebraMap ℚ ℂ (circulantBlock c).det = 0 := by
      rw [algebraMap_det_circulantBlock_eq_prod_det_eval hr c, Finset.prod_eq_zero_iff]
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
        have h1 : primRootComplex 1 = (primRootComplex r) ^ (0 : ℕ) := by
          rw [primRootComplex_def, pow_zero]
          simp [Complex.exp_two_pi_mul_I]
        simpa [h1] using hdet_k
      · have hlt : r / k < r := Nat.div_lt_self hr (by omega)
        refine ⟨⟨r / k, hlt⟩, Finset.mem_univ _, ?_⟩
        have hpow : primRootComplex k = (primRootComplex r) ^ (r / k) :=
          primRootComplex_div_eq_pow hk_pos hr hk_dvd
        simpa [hpow] using hdet_k
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp hzero_alg

/-- Matrix-predicate version of `det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero`:
for any rational matrix `E ∈ MCB_{r, t}(ℚ)` with `[NeZero r]`, `E.det = 0` if and only if
`circulantBlockEval (fun α β i ↦ E (α, i) (β, 0)) (primRootComplex k)` is singular for some
divisor `k ∈ r.divisors`. -/
theorem det_eq_zero_iff_exists_divisor_of_isCirculantBlock {r t : ℕ} [NeZero r]
    {E : Matrix (Fin t × Fin r) (Fin t × Fin r) ℚ} (hE : IsCirculantBlock E) :
    E.det = 0 ↔
      ∃ k ∈ r.divisors,
        (circulantBlockEval (fun α β i ↦ E (α, i) (β, 0)) (primRootComplex k)).det = 0 := by
  have hextract := circulantBlock_extract hE
  conv_lhs => rw [hextract]
  exact det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero (NeZero.pos r) _

end RationalSingularity

/-! ### 7. Concrete witnesses and sharpness -/

section Witnesses

/-- Concrete rational `MCB_{3, 2}` witnesses:
1. The identity generator is nonsingular (`det ≠ 0`, `IsUnit`).
2. The `2 × 2` block matrix with `3 × 3` circulant blocks `![1, 1, 1]` on the diagonal and `0` off
   the diagonal is singular (`det = 0`), with `E(ω_1)` nonsingular (`det = 9 ≠ 0`) and `E(ω_3)`
   singular (`det = 0`). -/
private theorem circulantBlock_rat_witness_fin2_fin3 :
    let cId : Fin 2 → Fin 2 → Fin 3 → ℚ :=
      fun α β ↦ if α = β then Pi.single 0 1 else 0
    let cSing : Fin 2 → Fin 2 → Fin 3 → ℚ :=
      fun α β ↦ if α = β then (fun _ ↦ 1) else 0
    IsUnit (circulantBlock cId) ∧ (circulantBlock cId).det = 1 ∧
      (circulantBlock cSing).det = 0 ∧
      (circulantBlockEval cSing (primRootComplex 1)).det ≠ 0 ∧
      (circulantBlockEval cSing (primRootComplex 3)).det = 0 := by
  intro cId cSing
  have hcId_eq : circulantBlock cId = 1 := circulantBlock_one
  have hcId_unit : IsUnit (circulantBlock cId) := by
    rw [hcId_eq]; exact isUnit_one
  have hcId_det : (circulantBlock cId).det = 1 := by
    rw [hcId_eq, Matrix.det_one]
  have hω1 : primRootComplex 1 = 1 := by
    rw [primRootComplex_def]
    simp [Complex.exp_two_pi_mul_I]
  have hω3_geom : 1 + primRootComplex 3 + (primRootComplex 3) ^ 2 = 0 := by
    have hprim : IsPrimitiveRoot (primRootComplex 3) 3 :=
      isPrimitiveRoot_primRootComplex (by decide)
    have hpow : (primRootComplex 3) ^ 3 = 1 := hprim.pow_eq_one
    have hne : primRootComplex 3 ≠ 1 := hprim.ne_one (by decide)
    have hfac :
        (primRootComplex 3 - 1) * (1 + primRootComplex 3 + (primRootComplex 3) ^ 2) = 0 := by
      linear_combination hpow
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have heval_diag : ∀ z : ℂ,
      (circulantBlockEval cSing z).det = (1 + z + z ^ 2) * (1 + z + z ^ 2) := by
    intro z
    rw [Matrix.det_fin_two]
    simp only [circulantBlockEval_apply, Matrix.aeval_circulantPoly, cSing, Fin.sum_univ_three]
    norm_num
  have hdet1 : (circulantBlockEval cSing (primRootComplex 1)).det ≠ 0 := by
    rw [heval_diag, hω1]
    norm_num
  have hdet3 : (circulantBlockEval cSing (primRootComplex 3)).det = 0 := by
    rw [heval_diag, hω3_geom, zero_mul]
  have hsing : (circulantBlock cSing).det = 0 := by
    rw [det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero (by decide)]
    exact ⟨3, by decide, hdet3⟩
  exact ⟨hcId_unit, hcId_det, hsing, hdet1, hdet3⟩

/-- **Sharpness witness over `ℂ`**: for `r = 3, t = 1`, the complex circulant matrix generated by
`c 0 0 = ![-(primRootComplex 3 ^ 2), 1, 0]` (with representer polynomial `z - ω_3^2`) is singular
(`det = 0`), yet `circulantBlockEval c (primRootComplex k)` is nonsingular for every divisor
`k ∈ {1, 3}` of `3`. Thus the rational-entry hypothesis in
`det_circulantBlock_eq_zero_iff_exists_divisor_det_eval_eq_zero` is sharp. -/
theorem circulantBlock_complex_sharpness_fin1_fin3 :
    let c : Fin 1 → Fin 1 → Fin 3 → ℂ :=
      fun _ _ ↦ ![-(primRootComplex 3 ^ 2), 1, 0]
    (circulantBlock c).det = 0 ∧
      ∀ k ∈ (3 : ℕ).divisors, (circulantBlockEval c (primRootComplex k)).det ≠ 0 := by
  intro c
  have hprim : IsPrimitiveRoot (primRootComplex 3) 3 :=
    isPrimitiveRoot_primRootComplex (by decide)
  have heval : ∀ z : ℂ, (circulantBlockEval c z).det = z - (primRootComplex 3) ^ 2 := by
    intro z
    rw [Matrix.det_fin_one]
    simp only [circulantBlockEval_apply, Matrix.aeval_circulantPoly, c, Fin.sum_univ_three]
    change (-(primRootComplex 3 ^ 2)) * z ^ 0 + 1 * z ^ 1 + 0 * z ^ 2 =
      z - (primRootComplex 3) ^ 2
    ring
  have hdet0 : (circulantBlock c).det = 0 := by
    rw [det_circulantBlock_eq_prod_det_eval_complex (by decide), Finset.prod_eq_zero_iff]
    refine ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩
    rw [heval]
    simp
  have hdiv_ne : ∀ k ∈ (3 : ℕ).divisors,
      (circulantBlockEval c (primRootComplex k)).det ≠ 0 := by
    intro k hk
    have hk_cases : k = 1 ∨ k = 3 := by
      have hmem : k ∈ ({1, 3} : Finset ℕ) := by
        have h3 : (3 : ℕ).divisors = {1, 3} := by decide
        rwa [← h3]
      simpa using hmem
    rw [heval, sub_ne_zero]
    rcases hk_cases with rfl | rfl
    · have hω1 : primRootComplex 1 = 1 := by
        rw [primRootComplex_def]; simp [Complex.exp_two_pi_mul_I]
      rw [hω1]
      intro hEq
      have h02 : (primRootComplex 3) ^ 0 = (primRootComplex 3) ^ 2 := by simpa using hEq
      have := hprim.pow_inj (by decide : 0 < 3) (by decide : 2 < 3) h02
      omega
    · intro hEq
      have h12 : (primRootComplex 3) ^ 1 = (primRootComplex 3) ^ 2 := by simpa using hEq
      have := hprim.pow_inj (by decide : 1 < 3) (by decide : 2 < 3) h12
      omega
  exact ⟨hdet0, hdiv_ne⟩

end Witnesses

end Matrix

