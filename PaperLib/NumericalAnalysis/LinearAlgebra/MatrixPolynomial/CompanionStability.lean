module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Linearization
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Companion Matrix Stability, Schur Polynomials, and Four-Block Companion Power Bounds

Spectral-decay, Schur-polynomial, and power-boundedness theory for scalar and upper-triangular
block companion matrices over `ℂ` (and commutative rings / fields):

1. **Scalar companion polynomial and matrix**: `MatrixPolynomial.scalarCompanionPoly`,
   `MatrixPolynomial.scalarCompanion`, `MatrixPolynomial.scalarCompanion_mulVec_eq_smul_iff`,
   `MatrixPolynomial.charpoly_scalarCompanion`, and
   `MatrixPolynomial.mem_spectrum_scalarCompanion_iff`.
2. **Geometric power decay**: `MatrixPolynomial.exists_norm_pow_le_geometric_of_forall_mem_spectrum`
   and scalar companion decay (`MatrixPolynomial.exists_norm_pow_le_geometric_scalarCompanion`,
   `MatrixPolynomial.summable_norm_pow_scalarCompanion`,
   `MatrixPolynomial.summable_norm_pow_scalarCompanion_mulVec`).
3. **Nonnegative-coefficient Schur polynomials**:
   `MatrixPolynomial.forall_norm_lt_one_iff_eval_one_pos_of_nonneg` and boundary/companion forms.
4. **Four-block companion matrix (`blockCompanion4`)**: `MatrixPolynomial.generalBlockCompanion`,
   `MatrixPolynomial.blockCompanion4Block`, `MatrixPolynomial.blockCompanion4`,
   `MatrixPolynomial.charpoly_blockCompanion4`, power formulas,
   `MatrixPolynomial.powerBounded_blockCompanion4`, and
   `MatrixPolynomial.unbounded_blockCompanion4_of_sum_eq_one`.
5. **Low-order stability and instability examples**: order-2 and order-5 instances.

## Main declarations

- `MatrixPolynomial.scalarCompanionPoly`, `MatrixPolynomial.scalarCompanion`,
  `MatrixPolynomial.scalarCompanion_mulVec_eq_smul_iff`,
  `MatrixPolynomial.charpoly_scalarCompanion`, `MatrixPolynomial.mem_spectrum_scalarCompanion_iff`.
- `MatrixPolynomial.exists_norm_pow_le_geometric_of_forall_mem_spectrum`,
  `MatrixPolynomial.exists_norm_pow_le_geometric_scalarCompanion`,
  `MatrixPolynomial.summable_norm_pow_scalarCompanion`,
  `MatrixPolynomial.summable_norm_pow_scalarCompanion_mulVec`.
- `MatrixPolynomial.forall_norm_lt_one_iff_eval_one_pos_of_nonneg`,
  `MatrixPolynomial.eval_one_eq_zero_and_norm_le_one_of_sum_eq_one`,
  `MatrixPolynomial.forall_norm_lt_one_iff_eval_one_pos_scalarCompanionPoly_of_nonneg`,
  `MatrixPolynomial.eval_one_eq_zero_and_norm_le_one_scalarCompanionPoly_of_sum_eq_one`.
- `MatrixPolynomial.generalBlockCompanion`, `MatrixPolynomial.blockCompanion4Block`,
  `MatrixPolynomial.blockCompanion4`, `MatrixPolynomial.blockTriangular_blockCompanion4`,
  `MatrixPolynomial.charpoly_blockCompanion4`, `MatrixPolynomial.blockCompanion4_pow_mulVec_three`,
  `MatrixPolynomial.blockCompanion4_pow_mulVec_zero_add_m`,
  `MatrixPolynomial.blockCompanion4_pow_mulVec_zero_mul_m`,
  `MatrixPolynomial.powerBounded_blockCompanion4`,
  `MatrixPolynomial.unbounded_blockCompanion4_of_sum_eq_one`.
- `MatrixPolynomial.exists_powerBounded_blockCompanion4_two`,
  `MatrixPolynomial.exists_powerBounded_blockCompanion4_five`,
  `MatrixPolynomial.exists_unbounded_blockCompanion4_two`,
  `MatrixPolynomial.exists_unbounded_blockCompanion4_five`,
  `MatrixPolynomial.exists_unbounded_blockCompanion4_of_one_lt_norm`.

## References

* Jiuhua Hu, Daniel Appelo, Yingda Cheng, *Gregory Nested Picard Iteration Schemes for Open
  Quantum Systems Governed by the Lindblad Equation*, arXiv:2606.29002 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Matrix

namespace MatrixPolynomial

/-! ### Scalar companion polynomial, matrix, and spectrum characterization -/

section ScalarCompanionPoly
variable {R : Type*} [CommRing R] {m : ℕ}

/-- Monic companion polynomial $X^m - \sum_{k=0}^{m-1} d_k X^{m-1-k}$ associated with the scalar
recurrence $y_{n+m} = \sum_{k=0}^{m-1} d_k y_{n+m-1-k}$. -/
noncomputable def scalarCompanionPoly (d : Fin m → R) : R[X] :=
  Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (d k) * Polynomial.X ^ (m - 1 - k.val)

/-- Definitional expansion of `MatrixPolynomial.scalarCompanionPoly`. -/
theorem scalarCompanionPoly_def (d : Fin m → R) :
    scalarCompanionPoly d =
      Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (d k) * Polynomial.X ^ (m - 1 - k.val) := rfl

@[simp, grind =] theorem scalarCompanionPoly_eval (d : Fin m → R) (z : R) :
    (scalarCompanionPoly d).eval z = z ^ m - ∑ k : Fin m, d k * z ^ (m - 1 - k.val) := by
  change Polynomial.evalRingHom z (scalarCompanionPoly d) = _
  simp [scalarCompanionPoly_def, map_sub, map_sum]

/-- `scalarCompanionPoly d` is monic of degree `m`. -/
theorem scalarCompanionPoly_monic (d : Fin m → R) : (scalarCompanionPoly d).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Polynomial.monic_of_subsingleton _
  · rw [scalarCompanionPoly_def]
    refine (Polynomial.monic_X_pow m).sub_of_left ((Polynomial.degree_sum_le _ _).trans_lt ?_)
    rw [Finset.sup_lt_iff (by simp [Polynomial.degree_X_pow])]
    intro k _
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (by omega : m - 1 - k.val < m)

/-- Ascending-power expression for `scalarCompanionPoly d` obtained by reversing indices. -/
theorem scalarCompanionPoly_eq_sub_sum_rev (d : Fin m → R) :
    scalarCompanionPoly d =
      Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (d k.rev) * Polynomial.X ^ k.val := by
  rw [scalarCompanionPoly_def]
  congr 1
  refine (Equiv.sum_comp Fin.revPerm fun k : Fin m ↦
    Polynomial.C (d k) * Polynomial.X ^ (m - 1 - k.val)).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hlt : k.val < m := k.isLt
  simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega

end ScalarCompanionPoly

section ScalarCompanionMatrix

/-- The $m \times m$ companion matrix with `0`-th row `d` and subdiagonal `1`s, advancing
$[y_{n+m-1}, \dots, y_n]^{\top}$ to $[y_{n+m}, \dots, y_{n+1}]^{\top}$. -/
def scalarCompanion {R : Type*} [Zero R] [One R] {m : ℕ} (d : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ if i.val = 0 then d j else if i.val = j.val + 1 then 1 else 0

/-- Definitional expansion of `MatrixPolynomial.scalarCompanion`. -/
theorem scalarCompanion_def {R : Type*} [Zero R] [One R] {m : ℕ} (d : Fin m → R) :
    scalarCompanion d =
      Matrix.of fun i j : Fin m ↦ if i.val = 0 then d j else if i.val =
          j.val + 1 then 1 else 0 := rfl

@[simp, grind =] theorem scalarCompanion_apply {R : Type*} [Zero R] [One R] {m : ℕ}
    (d : Fin m → R) (i j : Fin m) :
    scalarCompanion d i j = if i.val = 0 then d j else if i.val = j.val + 1 then 1 else 0 := rfl

section ScalarCompanionRing
variable {R : Type*} [CommRing R] {m : ℕ}

/-- First row action of `scalarCompanion d` on a vector `v`. -/
theorem scalarCompanion_mulVec_zero (hm : 1 ≤ m) (d : Fin m → R) (v : Fin m → R) :
    (scalarCompanion d *ᵥ v) ⟨0, hm⟩ = ∑ j : Fin m, d j * v j := by
  simp [Matrix.mulVec, dotProduct]

/-- Shift rows `1 ≤ i < m` of `scalarCompanion d *ᵥ v`. -/
theorem scalarCompanion_mulVec_of_pos (d : Fin m → R) (v : Fin m → R) {i : Fin m} (hi : i.val ≠ 0) :
    (scalarCompanion d *ᵥ v) i = v ⟨i.val - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, scalarCompanion_apply, hi, ↓reduceIte]
  let i' : Fin m := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single i']
  · have hstep : i.val = i'.val + 1 := by simp [i']; omega
    simp [hstep]
  · intro j _ hji
    have hnot : i.val ≠ j.val + 1 := fun h ↦ hji (Fin.ext (by simp [i']; omega))
    simp [hnot]
  · intro hi'; exact False.elim (hi' (Finset.mem_univ i'))

private def scalarCompanionMatPoly (hm : 1 ≤ m) (d : Fin m → R) :
    Fin (m + 1) → Matrix (Fin 1) (Fin 1) R :=
  fun k ↦ if _ : k.val = m then 1 else Matrix.of fun _ _ ↦ -d ⟨m - 1 - k.val, by omega⟩

private def prodFinOneEquiv (m : ℕ) : Fin m × Fin 1 ≃ Fin m where
  toFun := Prod.fst
  invFun i := (i, 0)
  left_inv p := by ext <;> simp [Fin.eq_zero p.2]
  right_inv _ := rfl

private lemma toPolyMatrix_scalarCompanionMatPoly (hm : 1 ≤ m) (d : Fin m → R) :
    toPolyMatrix (scalarCompanionMatPoly hm d) 0 0 = scalarCompanionPoly d := by
  rw [toPolyMatrix_def, scalarCompanionPoly_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_castSucc]
  rw [add_comm]
  have htop : (Polynomial.X : R[X]) ^ (Fin.last m : Fin (m + 1)).val *
      Polynomial.C ((scalarCompanionMatPoly hm d (Fin.last m)) 0 0) = Polynomial.X ^ m := by
    simp [scalarCompanionMatPoly]
  have hsum : ∑ x : Fin m, (Polynomial.X : R[X]) ^ x.castSucc.val *
      Polynomial.C ((scalarCompanionMatPoly hm d x.castSucc) 0 0) =
      -∑ k : Fin m, Polynomial.C (d k) * (Polynomial.X : R[X]) ^ (m - 1 - k.val) := by
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp Fin.revPerm fun x : Fin m ↦
      (Polynomial.X : R[X]) ^ x.castSucc.val *
        Polynomial.C ((scalarCompanionMatPoly hm d x.castSucc) 0 0)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hk_ne : k.rev.castSucc.val ≠ m := by simp [Fin.val_castSucc]; omega
    have hrev_sub : k.rev.castSucc.val = m - 1 - k.val := by
      simp [Fin.val_castSucc, Fin.val_rev]; omega
    have hfin : (⟨m - 1 - k.rev.castSucc.val, by simp [Fin.val_castSucc]; omega⟩ : Fin m) = k := by
      ext; simp [Fin.val_castSucc, Fin.val_rev]; omega
    rw [Fin.revPerm_apply, scalarCompanionMatPoly, dite_eq_right_of_eq_false (eq_false hk_ne),
      Matrix.of_apply, hfin, map_neg, hrev_sub]
    ring
  rw [htop, hsum, sub_eq_add_neg]

private lemma frobeniusCompanion_scalarCompanion_reindex (hm : 1 ≤ m) (d : Fin m → R) :
    (frobeniusCompanionX (scalarCompanionMatPoly hm d)).reindex
        (prodFinOneEquiv m) (prodFinOneEquiv m) = 1 ∧
      (frobeniusCompanionY (scalarCompanionMatPoly hm d)).reindex
        (prodFinOneEquiv m) (prodFinOneEquiv m) = -scalarCompanion d := by
  have hsymm (a : Fin m) : (prodFinOneEquiv m).symm a = (a, 0) := rfl
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsymm, frobeniusCompanionX_def,
      Matrix.comp_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val = 0 <;> simp [hi, scalarCompanionMatPoly, Fin.last]
    · simp [hij]
  · ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsymm, frobeniusCompanionY_def,
      Matrix.comp_apply, Matrix.of_apply, Matrix.neg_apply, scalarCompanion_apply]
    by_cases hi0 : i.val = 0
    · have hne : (m - 1 - j.val) ≠ m := by omega
      have hfin : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := by ext; simp; omega
      simp [hi0, scalarCompanionMatPoly, hne, hfin]
    · by_cases hstep : i.val = j.val + 1 <;> simp [hi0, hstep]

/-- **Eigenvector characterization of `scalarCompanion`**: for `1 ≤ m`, `scalarCompanion d *ᵥ v =
z • v` holds iff `v a = z ^ (m - 1 - a.1) * v ⟨m - 1, _⟩` for all `a` and
`(scalarCompanionPoly d).eval z * v ⟨m - 1, _⟩ = 0`. -/
theorem scalarCompanion_mulVec_eq_smul_iff (hm : 1 ≤ m) (d : Fin m → R) (z : R)
    (v : Fin m → R) :
    scalarCompanion d *ᵥ v = z • v ↔
      (∀ a : Fin m, v a = z ^ (m - 1 - a.val) * v ⟨m - 1, by omega⟩) ∧
        (scalarCompanionPoly d).eval z * v ⟨m - 1, by omega⟩ = 0 := by
  have hsum_eq (hchain : ∀ a : Fin m, v a = z ^ (m - 1 - a.val) * v ⟨m - 1, by omega⟩) :
      ∑ j : Fin m, d j * v j =
        (∑ j : Fin m, d j * z ^ (m - 1 - j.val)) * v ⟨m - 1, by omega⟩ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hchain j, mul_assoc]
  constructor
  · intro hv
    have hchain_aux : ∀ (k : ℕ), k < m → v ⟨m - 1 - k, by omega⟩ = z ^ k * v ⟨m - 1, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : m - 1 - k < m := by omega
        have hne0 : (⟨m - 1 - k, hlt⟩ : Fin m).val ≠ 0 := by simp; omega
        have hs := congr_fun hv ⟨m - 1 - k, hlt⟩
        rw [scalarCompanion_mulVec_of_pos d v hne0, Pi.smul_apply, smul_eq_mul] at hs
        have hsub : (⟨(⟨m - 1 - k, hlt⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
            ⟨m - 1 - (k + 1), by omega⟩ := by ext; simp; omega
        rw [hsub] at hs
        rw [hs, ih (by omega), pow_succ', mul_assoc]
    have hchain (a : Fin m) : v a = z ^ (m - 1 - a.val) * v ⟨m - 1, by omega⟩ := by
      have h := hchain_aux (m - 1 - a.val) (by omega)
      have ha_eq : (⟨m - 1 - (m - 1 - a.val), by omega⟩ : Fin m) = a := by ext; simp; omega
      rwa [ha_eq] at h
    refine ⟨hchain, ?_⟩
    have h0 := congr_fun hv ⟨0, hm⟩
    rw [scalarCompanion_mulVec_zero hm d v, Pi.smul_apply, smul_eq_mul, hchain ⟨0, hm⟩,
      hsum_eq hchain, Nat.sub_zero, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm] at h0
    rw [scalarCompanionPoly_eval, sub_mul, h0, sub_self]
  · rintro ⟨hchain, heval⟩
    ext i
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hm⟩ from Fin.ext hi0, scalarCompanion_mulVec_zero hm d v, Pi.smul_apply,
        smul_eq_mul, hchain ⟨0, hm⟩, Nat.sub_zero, hsum_eq hchain]
      rw [scalarCompanionPoly_eval, sub_mul, sub_eq_zero] at heval
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, heval]
    · rw [scalarCompanion_mulVec_of_pos d v hi0, Pi.smul_apply, smul_eq_mul,
        hchain ⟨i.val - 1, by omega⟩, hchain i]
      have hexp : m - 1 - (i.val - 1) = (m - 1 - i.val) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]

end ScalarCompanionRing

section ScalarCompanionField
variable {K : Type*} [Field K] {m : ℕ}

/-- **Characteristic polynomial of `scalarCompanion`**: for `1 ≤ m` over any field `K`,
`(scalarCompanion d).charpoly = scalarCompanionPoly d`. -/
theorem charpoly_scalarCompanion (hm : 1 ≤ m) (d : Fin m → K) :
    (scalarCompanion d).charpoly = scalarCompanionPoly d := by
  let P := scalarCompanionMatPoly hm d
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    (isStrongLinearization_def hm P _ _).mp (isStrongLinearization_frobeniusCompanion hm P) |>.1
  obtain ⟨cU, hcU⟩ := (isUnimodular_iff_exists_unit_C U).mp hU
  obtain ⟨cV, hcV⟩ := (isUnimodular_iff_exists_unit_C V).mp hV
  obtain ⟨hX_re, hY_re⟩ := frobeniusCompanion_scalarCompanion_reindex hm d
  have hpen_eq : (pencilToPolyMatrix (frobeniusCompanionX P) (frobeniusCompanionY P)).reindex
      (prodFinOneEquiv m) (prodFinOneEquiv m) = (scalarCompanion d).charmatrix := by
    apply Matrix.ext; intro i j
    have hX := congr_fun (congr_fun hX_re i) j
    have hY := congr_fun (congr_fun hY_re i) j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hX hY
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pencilToPolyMatrix_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.charmatrix_apply,
      Matrix.diagonal_apply]
    change Polynomial.X * Polynomial.C (frobeniusCompanionX P ((prodFinOneEquiv m).symm i)
        ((prodFinOneEquiv m).symm j)) +
      Polynomial.C (frobeniusCompanionY P ((prodFinOneEquiv m).symm i)
        ((prodFinOneEquiv m).symm j)) = _
    rw [hX, hY]
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, Matrix.one_apply]
  have hdet_diag : (diagPad hm P).det = scalarCompanionPoly d := by
    have hdiag_eq : diagPad hm P = Matrix.diagonal fun p : Fin m × Fin 1 ↦
        if p.1 = ⟨0, hm⟩ then scalarCompanionPoly d else 1 := by
      apply Matrix.ext; intro ⟨a, i⟩ ⟨b, j⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      rw [diagPad_def]; simp only [Matrix.comp_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; by_cases ha : a = ⟨0, hm⟩
        · simp only [ha, ↓reduceIte]; exact toPolyMatrix_scalarCompanionMatPoly hm d
        · simp [ha]
      · simp [hab]
    rw [hdiag_eq, Matrix.det_diagonal]
    have hprod : ∏ p : Fin m × Fin 1, (if p.1 = ⟨0, hm⟩ then scalarCompanionPoly d else 1) =
        ∏ a : Fin m, (if a = ⟨0, hm⟩ then scalarCompanionPoly d else 1) :=
      Fintype.prod_equiv (prodFinOneEquiv m) _ _ fun _ ↦ rfl
    rw [hprod, Finset.prod_eq_single ⟨0, hm⟩] <;> simp_all
  have hdet_mul := congr_arg Matrix.det hUV
  rw [Matrix.det_mul, Matrix.det_mul, hcU, hcV,
    show (pencilToPolyMatrix (frobeniusCompanionX P) (frobeniusCompanionY P)).det =
        (scalarCompanion d).charpoly by
      rw [← Matrix.det_reindex_self (prodFinOneEquiv m), hpen_eq]; rfl, hdet_diag] at hdet_mul
  have hunit_eq : Polynomial.C (cU * cV : K) * (scalarCompanion d).charpoly =
      scalarCompanionPoly d := by rw [map_mul]; linear_combination hdet_mul
  have hcoeff := congr_arg Polynomial.leadingCoeff hunit_eq
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (scalarCompanion d).charpoly_monic.leadingCoeff,
    (scalarCompanionPoly_monic d).leadingCoeff, mul_one] at hcoeff
  rw [hcoeff, map_one, one_mul] at hunit_eq
  exact hunit_eq

/-- **Spectrum characterization of `scalarCompanion`**: over any field `K`,
`z ∈ spectrum K (scalarCompanion d)` if and only if `(scalarCompanionPoly d).eval z = 0`. -/
theorem mem_spectrum_scalarCompanion_iff (d : Fin m → K) (z : K) :
    z ∈ spectrum K (scalarCompanion d) ↔ (scalarCompanionPoly d).eval z = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [scalarCompanionPoly_def, Subsingleton.elim _ (0 : Matrix (Fin 0) _ K)]
  · have hspec : z ∈ spectrum K (scalarCompanion d) ↔
        ∃ v : Fin m → K, v ≠ 0 ∧ scalarCompanion d *ᵥ v = z • v := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        ← Matrix.exists_mulVec_eq_zero_iff]
      refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
      change (Matrix.scalar (Fin m) z - scalarCompanion d) *ᵥ v = 0 ↔ _
      have hsc : Matrix.scalar (Fin m) z *ᵥ v = z • v := by ext i; simp [Matrix.scalar_apply]
      rw [Matrix.sub_mulVec, hsc, sub_eq_zero]; exact eq_comm
    rw [hspec]
    constructor
    · rintro ⟨v, hv_ne, hv_eig⟩
      obtain ⟨hchain, heval⟩ := (scalarCompanion_mulVec_eq_smul_iff hm d z v).mp hv_eig
      exact (mul_eq_zero.mp heval).resolve_right fun hv0 ↦
        hv_ne (funext fun a ↦ by rw [hchain a, hv0, mul_zero]; rfl)
    · intro heval
      refine ⟨fun a ↦ z ^ (m - 1 - a.val), fun hv0 ↦ by
        simpa using congr_fun hv0 ⟨m - 1, by omega⟩, ?_⟩
      rw [scalarCompanion_mulVec_eq_smul_iff hm d z]
      exact ⟨fun _ ↦ by simp, by simp [heval]⟩

end ScalarCompanionField
end ScalarCompanionMatrix

/-! ### Geometric power decay from open-unit-disk spectra -/

section GeometricPowerDecay
open scoped Matrix.Norms.L2Operator

/-- **Geometric power decay from open-unit-disk spectrum**: for any finite complex matrix `T`
whose complex spectrum lies strictly inside `‖z‖ < 1`, there exist `C ≥ 0` and `r ∈ [0, 1)`
with `‖T ^ n‖ ≤ C * r ^ n` for all `n : ℕ` (under `Matrix.Norms.L2Operator`). -/
theorem exists_norm_pow_le_geometric_of_forall_mem_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (hspec : ∀ z ∈ spectrum ℂ T, ‖z‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * r ^ n := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact ⟨0, le_rfl, 0, le_rfl, zero_lt_one, fun n ↦ by
      rw [Subsingleton.elim (T ^ n) 0, norm_zero, zero_mul]⟩
  · have hdeg : T.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    obtain ⟨z₀, hz₀⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
    let s : Finset ℂ := T.charpoly.roots.toFinset
    have hz₀_mem : z₀ ∈ s :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr hz₀)
    have hs_ne : s.Nonempty := ⟨z₀, hz₀_mem⟩
    let r₀ : ℝ := s.sup' hs_ne (fun z ↦ ‖z‖)
    have hr₀_nn : 0 ≤ r₀ := (norm_nonneg z₀).trans (Finset.le_sup' (fun z ↦ ‖z‖) hz₀_mem)
    have hr₀_lt : r₀ < 1 := by
      rw [Finset.sup'_lt_iff]
      intro z hz
      exact hspec z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)))
    have hle_r₀ : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ r₀ := fun z hz ↦
      Finset.le_sup' (fun w ↦ ‖w‖) (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz)))
    let ε : ℝ := (1 - r₀) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨S, hS_unit, hS_le⟩ :=
      Matrix.exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum T hr₀_nn hle_r₀ hε
    let r : ℝ := r₀ + ε
    have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    let B : Matrix I I ℂ := S * T * S⁻¹
    have hB_pow : ∀ n : ℕ, B ^ n = S * T ^ n * S⁻¹ := fun n ↦ by
      induction n with
      | zero => simp [Matrix.mul_nonsing_inv S hdetS]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, show (S * T ^ n * S⁻¹) * (S * T * S⁻¹) =
            S * T ^ n * (S⁻¹ * S) * T * S⁻¹ by simp only [Matrix.mul_assoc],
          Matrix.nonsing_inv_mul S hdetS, Matrix.mul_one, Matrix.mul_assoc S (T ^ n) T]
    refine ⟨‖S⁻¹‖ * ‖S‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), r, by dsimp [r, ε]; linarith,
      by dsimp [r, ε]; linarith, fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one,
        show (1 : Matrix I I ℂ) = S⁻¹ * S from (Matrix.nonsing_inv_mul S hdetS).symm]
      exact norm_mul_le S⁻¹ S
    | succ n =>
      have hT_pow : T ^ (n + 1) = S⁻¹ * B ^ (n + 1) * S := by
        rw [hB_pow (n + 1)]
        exact (show T ^ (n + 1) = (S⁻¹ * S) * T ^ (n + 1) * (S⁻¹ * S) by
          rw [Matrix.nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]).trans
          (by simp only [Matrix.mul_assoc])
      rw [hT_pow]
      have hB_pow_le : ‖B ^ (n + 1)‖ ≤ r ^ (n + 1) :=
        (norm_pow_le' B (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg B) hS_le (n + 1))
      calc
        ‖S⁻¹ * B ^ (n + 1) * S‖ ≤ ‖S⁻¹‖ * ‖B ^ (n + 1)‖ * ‖S‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖S⁻¹‖ * r ^ (n + 1) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_pow_le (norm_nonneg _))
            (norm_nonneg _)
        _ = (‖S⁻¹‖ * ‖S‖) * r ^ (n + 1) := by ring

/-- **Geometric power decay for `scalarCompanion`**: if every complex root of
`scalarCompanionPoly d` satisfies `‖z‖ < 1`, then `‖(scalarCompanion d) ^ n‖ ≤ C * r ^ n` for
some `C ≥ 0` and `r ∈ [0, 1)`. -/
theorem exists_norm_pow_le_geometric_scalarCompanion {m : ℕ} (d : Fin m → ℂ)
    (hroots : ∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ, ‖(scalarCompanion d) ^ n‖ ≤ C * r ^ n :=
  exists_norm_pow_le_geometric_of_forall_mem_spectrum (scalarCompanion d) fun z hz ↦
    hroots z ((mem_spectrum_scalarCompanion_iff d z).mp hz)

/-- **Summability of operator norms of `scalarCompanion` powers** when all roots of
`scalarCompanionPoly d` lie in the open unit disk. -/
theorem summable_norm_pow_scalarCompanion {m : ℕ} (d : Fin m → ℂ)
    (hroots : ∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(scalarCompanion d) ^ n‖ := by
  obtain ⟨C, -, r, hr_nn, hr_lt, hbound⟩ := exists_norm_pow_le_geometric_scalarCompanion d hroots
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left C)

private lemma norm_mulVec_le_sqrt_card_mul_l2_opNorm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (v : I → ℂ) :
    ‖A *ᵥ v‖ ≤ Real.sqrt (Fintype.card I) * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (norm_nonneg _))).mpr fun i ↦ ?_
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 v
  have hx_norm : ‖x‖ ≤ Real.sqrt (Fintype.card I) * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm v j) 2).trans_eq (by simp)
  refine (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ x)) i).trans
    ((A.l2_opNorm_mulVec x).trans ?_)
  calc
    ‖A‖ * ‖x‖ ≤ ‖A‖ * (Real.sqrt (Fintype.card I) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    _ = Real.sqrt (Fintype.card I) * ‖A‖ * ‖v‖ := by ring

/-- **Summability of vector iterates of `scalarCompanion`**: when all roots of
`scalarCompanionPoly d` satisfy `‖z‖ < 1`, `∑' n, ‖((scalarCompanion d) ^ n) *ᵥ v‖` converges
for every `v : Fin m → ℂ`. -/
theorem summable_norm_pow_scalarCompanion_mulVec {m : ℕ} (d : Fin m → ℂ)
    (hroots : ∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) (v : Fin m → ℂ) :
    Summable fun n : ℕ ↦ ‖((scalarCompanion d) ^ n) *ᵥ v‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_mulVec_le_sqrt_card_mul_l2_opNorm _ _).trans_eq
      (by simp only [Fintype.card_fin]; ring))
    ((summable_norm_pow_scalarCompanion d hroots).mul_left (Real.sqrt m * ‖v‖))

end GeometricPowerDecay

/-! ### Nonnegative-coefficient polynomial Schur-stability criterion -/

section NonnegSchurPolynomial

private lemma norm_pow_le_sum_nonneg_of_eval_zero {m : ℕ} (c : Fin m → ℝ)
    (hc : ∀ k : Fin m, 0 ≤ c k) {z : ℂ}
    (hz : (Polynomial.X ^ m -
        ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val).eval z = 0) :
    ‖z‖ ^ m ≤ ∑ k : Fin m, c k * ‖z‖ ^ k.val := by
  have hz' : z ^ m = ∑ k : Fin m, (c k : ℂ) * z ^ k.val := by
    have h0 : Polynomial.evalRingHom z
        (Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val) = 0 := hz
    simp only [map_sub, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at h0
    exact h0
  calc
    ‖z‖ ^ m = ‖z ^ m‖ := (norm_pow z m).symm
    _ = ‖∑ k : Fin m, (c k : ℂ) * z ^ k.val‖ := by rw [hz']
    _ ≤ ∑ k : Fin m, ‖(c k : ℂ) * z ^ k.val‖ := norm_sum_le _ _
    _ = ∑ k : Fin m, c k * ‖z‖ ^ k.val := Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc k), norm_pow]

/-- **Open-unit-disk criterion for nonnegative-coefficient monic polynomials**: for `1 ≤ m` and
`c : Fin m → ℝ` with `∀ k, 0 ≤ c k`, every complex root of
$P(\lambda) = \lambda^m - \sum_{k=0}^{m-1} c_k \lambda^k$ satisfies `‖z‖ < 1` if and only if
`0 < 1 - ∑ k, c k`. -/
theorem forall_norm_lt_one_iff_eval_one_pos_of_nonneg {m : ℕ} (hm : 1 ≤ m)
    (c : Fin m → ℝ) (hc : ∀ k : Fin m, 0 ≤ c k) :
    (∀ z : ℂ,
      (Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val).eval z = 0 →
        ‖z‖ < 1) ↔
      0 < (1 : ℝ) - ∑ k : Fin m, c k := by
  let P : ℂ[X] := Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val
  change (∀ z : ℂ, P.eval z = 0 → ‖z‖ < 1) ↔ 0 < (1 : ℝ) - ∑ k : Fin m, c k
  constructor
  · intro hroots
    let S : ℝ := ∑ k : Fin m, c k
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hc k
    by_contra! hle
    have hS_ge : 1 ≤ S := by linarith
    let f : ℝ → ℝ := fun t ↦ t ^ m - ∑ k : Fin m, c k * t ^ k.val
    have hf1 : f 1 ≤ 0 := by dsimp [f]; simp [S] at hS_ge ⊢; linarith
    let R : ℝ := 1 + S
    have h1_le_R : (1 : ℝ) ≤ R := by dsimp [R]; linarith
    have hfR : 0 ≤ f R := by
      dsimp [f]
      have hsum_le : ∑ k : Fin m, c k * R ^ k.val ≤ ∑ k : Fin m, c k * R ^ (m - 1) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1_le_R (by omega : k.val ≤ m - 1)) (hc k)
      have hSR_le : ∑ k : Fin m, c k * R ^ (m - 1) < R ^ m := by
        have hSLt : S < R := by dsimp [R]; linarith
        rw [← Finset.sum_mul]
        exact (mul_lt_mul_of_pos_right hSLt (pow_pos (by linarith) (m - 1))).trans_eq
          (by rw [← pow_succ', Nat.sub_add_cancel hm])
      linarith
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      intermediate_value_Icc h1_le_R (by fun_prop : Continuous f).continuousOn ⟨hf1, hfR⟩
    have hP_eval : P.eval (t₀ : ℂ) = 0 := by
      change Polynomial.evalRingHom (t₀ : ℂ) P = 0
      simp only [P, map_sub, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C]
      exact_mod_cast ht₀_eq
    have hlt := hroots (t₀ : ℂ) hP_eval
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one ht₀_mem.1)] at hlt
    linarith [ht₀_mem.1]
  · intro hpos z hz
    have hsum_lt : ∑ k : Fin m, c k < 1 := by linarith
    by_contra! hge
    have hpow_pos : 0 < ‖z‖ ^ m := pow_pos (lt_of_lt_of_le zero_lt_one hge) m
    have htri := norm_pow_le_sum_nonneg_of_eval_zero c hc hz
    have hpow_le : ∑ k : Fin m, c k * ‖z‖ ^ k.val ≤ (∑ k : Fin m, c k) * ‖z‖ ^ m := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge k.isLt.le) (hc k)
    have hlt : (∑ k : Fin m, c k) * ‖z‖ ^ m < 1 * ‖z‖ ^ m :=
      mul_lt_mul_of_pos_right hsum_lt hpow_pos
    linarith

/-- **Boundary spectrum of nonnegative-coefficient monic polynomials**: when `1 ≤ m`,
`∀ k, 0 ≤ c k`, and `∑ k, c k = 1`, the polynomial $X^m - \sum_{k=0}^{m-1} c_k X^k$ vanishes at
`1` and all its complex roots lie in the closed unit disk `‖z‖ ≤ 1`. -/
theorem eval_one_eq_zero_and_norm_le_one_of_sum_eq_one {m : ℕ} (_hm : 1 ≤ m)
    (c : Fin m → ℝ) (hc : ∀ k : Fin m, 0 ≤ c k) (hsum : ∑ k : Fin m, c k = 1) :
    let P : ℂ[X] := Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val
    P.eval 1 = 0 ∧ ∀ z : ℂ, P.eval z = 0 → ‖z‖ ≤ 1 := by
  dsimp only
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change Polynomial.evalRingHom (1 : ℂ)
        (Polynomial.X ^ m - ∑ k : Fin m, Polynomial.C (c k : ℂ) * Polynomial.X ^ k.val) = 0
    simp only [map_sub, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, one_pow, mul_one]
    have hsumC : ∑ k : Fin m, (c k : ℂ) = 1 := by exact_mod_cast hsum
    rw [hsumC, sub_self]
  · by_contra! hgt
    have hk₀_ex : ∃ k₀ : Fin m, 0 < c k₀ := by
      by_contra! hle; linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hle k]
    obtain ⟨k₀, hk₀_pos⟩ := hk₀_ex
    have htri := norm_pow_le_sum_nonneg_of_eval_zero c hc hz
    have hstrict : ∑ k : Fin m, c k * ‖z‖ ^ k.val < (∑ k : Fin m, c k) * ‖z‖ ^ m := by
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hgt.le k.isLt.le) (hc k))
        ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hgt k₀.isLt) hk₀_pos⟩
    rw [hsum, one_mul] at hstrict
    linarith

/-- Specialization of `forall_norm_lt_one_iff_eval_one_pos_of_nonneg` to
`scalarCompanionPoly (fun k ↦ (d k : ℂ))`. -/
theorem forall_norm_lt_one_iff_eval_one_pos_scalarCompanionPoly_of_nonneg {m : ℕ} (hm : 1 ≤ m)
    (d : Fin m → ℝ) (hd : ∀ k : Fin m, 0 ≤ d k) :
    (∀ z : ℂ, (scalarCompanionPoly fun k ↦ (d k : ℂ)).eval z = 0 → ‖z‖ < 1) ↔
      0 < (1 : ℝ) - ∑ k : Fin m, d k := by
  rw [show scalarCompanionPoly (fun k ↦ (d k : ℂ)) = Polynomial.X ^ m -
      ∑ k : Fin m, Polynomial.C ((d k.rev : ℝ) : ℂ) * Polynomial.X ^ k.val by
    simpa using scalarCompanionPoly_eq_sub_sum_rev (fun k ↦ (d k : ℂ)),
    ← Equiv.sum_comp Fin.revPerm d]
  exact forall_norm_lt_one_iff_eval_one_pos_of_nonneg hm (fun k ↦ d k.rev) fun k ↦ hd k.rev

/-- Boundary specialization of `eval_one_eq_zero_and_norm_le_one_of_sum_eq_one` to
`scalarCompanionPoly (fun k ↦ (d k : ℂ))`. -/
theorem eval_one_eq_zero_and_norm_le_one_scalarCompanionPoly_of_sum_eq_one {m : ℕ} (hm : 1 ≤ m)
    (d : Fin m → ℝ) (hd : ∀ k : Fin m, 0 ≤ d k) (hsum : ∑ k : Fin m, d k = 1) :
    (scalarCompanionPoly fun k ↦ (d k : ℂ)).eval 1 = 0 ∧
      ∀ z : ℂ, (scalarCompanionPoly fun k ↦ (d k : ℂ)).eval z = 0 → ‖z‖ ≤ 1 := by
  rw [show scalarCompanionPoly (fun k ↦ (d k : ℂ)) = Polynomial.X ^ m -
      ∑ k : Fin m, Polynomial.C ((d k.rev : ℝ) : ℂ) * Polynomial.X ^ k.val by
    simpa using scalarCompanionPoly_eq_sub_sum_rev (fun k ↦ (d k : ℂ))]
  exact eval_one_eq_zero_and_norm_le_one_of_sum_eq_one hm (fun k ↦ d k.rev) (fun k ↦ hd k.rev)
    ((Equiv.sum_comp Fin.revPerm d).trans hsum)

end NonnegSchurPolynomial

/-! ### Four-block upper-triangular block companion matrix (`blockCompanion4`) -/

section BlockCompanion4

/-- General `(m * r) × (m * r)` block companion matrix with top block row `[A 0, ..., A (m-1)]`
and subdiagonal identity blocks `I_r`. -/
def generalBlockCompanion {R : Type*} [Zero R] [One R] {m r : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) R) : Matrix (Fin m × Fin r) (Fin m × Fin r) R :=
  Matrix.comp (Fin m) (Fin m) (Fin r) (Fin r) R
    (Matrix.of fun i j : Fin m ↦ if i.val = 0 then A j else if i.val = j.val + 1 then 1 else 0)

/-- Definitional expansion of `MatrixPolynomial.generalBlockCompanion`. -/
theorem generalBlockCompanion_def {R : Type*} [Zero R] [One R] {m r : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) R) :
    generalBlockCompanion A =
      Matrix.comp (Fin m) (Fin m) (Fin r) (Fin r) R
        (Matrix.of fun i j : Fin m ↦
          if i.val = 0 then A j else if i.val = j.val + 1 then 1 else 0) := rfl

@[simp, grind =] theorem generalBlockCompanion_apply {R : Type*} [Zero R] [One R] {m r : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) R) (i j : Fin m) (α β : Fin r) :
    generalBlockCompanion A (i, α) (j, β) =
      if i.val = 0 then A j α β else if i.val = j.val + 1 then (if α = β then 1 else 0) else 0 := by
  simp only [generalBlockCompanion_def, Matrix.comp_apply, Matrix.of_apply]
  split_ifs <;> simp [Matrix.one_apply, *]

/-- The `4 × 4` upper-triangular block matrix family with top row `(δ_{k,m-1}, 0, 0, b_k)`,
middle rows `δ_{k,m-1} star ς` and `δ_{k,m-1} ς`, and bottom-right entry `d_k`. -/
def blockCompanion4Block {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (k : Fin m) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β : Fin 4 ↦
    match α.val, β.val with
    | 0, 0 => if k.val + 1 = m then 1 else 0
    | 0, 3 => b k
    | 1, 1 => if k.val + 1 = m then star ς else 0
    | 2, 2 => if k.val + 1 = m then ς else 0
    | 3, 3 => d k
    | _, _ => 0

/-- Definitional expansion of `MatrixPolynomial.blockCompanion4Block`. -/
theorem blockCompanion4Block_def {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (k : Fin m) :
    blockCompanion4Block b ς d k =
      Matrix.of fun α β : Fin 4 ↦
        match α.val, β.val with
        | 0, 0 => if k.val + 1 = m then 1 else 0
        | 0, 3 => b k
        | 1, 1 => if k.val + 1 = m then star ς else 0
        | 2, 2 => if k.val + 1 = m then ς else 0
        | 3, 3 => d k
        | _, _ => 0 := rfl

@[simp, grind =] theorem blockCompanion4Block_apply {m : ℕ} (b : Fin m → ℂ) (ς : ℂ)
    (d : Fin m → ℂ) (k : Fin m) (α β : Fin 4) :
    blockCompanion4Block b ς d k α β =
      match α.val, β.val with
      | 0, 0 => if k.val + 1 = m then 1 else 0
      | 0, 3 => b k
      | 1, 1 => if k.val + 1 = m then star ς else 0
      | 2, 2 => if k.val + 1 = m then ς else 0
      | 3, 3 => d k
      | _, _ => 0 := rfl

/-- `blockCompanion4Block b ς d k` is upper triangular in `Fin 4`. -/
theorem blockCompanion4Block_eq_zero_of_lt {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (k : Fin m) {α β : Fin 4} (h : β < α) :
    blockCompanion4Block b ς d k α β = 0 := by
  fin_cases α <;> fin_cases β <;> simp_all

/-- Full `(Fin m × Fin 4) × (Fin m × Fin 4)` four-block upper-triangular block companion matrix
with top block row `blockCompanion4Block b ς d` and subdiagonal `I_4`. -/
def blockCompanion4 {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ) :
    Matrix (Fin m × Fin 4) (Fin m × Fin 4) ℂ :=
  generalBlockCompanion (blockCompanion4Block b ς d)

/-- Definitional expansion of `MatrixPolynomial.blockCompanion4`. -/
theorem blockCompanion4_def {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ) :
    blockCompanion4 b ς d = generalBlockCompanion (blockCompanion4Block b ς d) := rfl

@[simp, grind =] theorem blockCompanion4_apply {m : ℕ} (b : Fin m → ℂ) (ς : ℂ)
    (d : Fin m → ℂ) (i j : Fin m) (α β : Fin 4) :
    blockCompanion4 b ς d (i, α) (j, β) =
      if i.val = 0 then blockCompanion4Block b ς d j α β
      else if i.val = j.val + 1 then (if α = β then 1 else 0)
      else 0 := by
  rw [blockCompanion4_def, generalBlockCompanion_apply]

/-- `blockCompanion4 b ς d` is block upper triangular with respect to `Prod.snd`. -/
theorem blockTriangular_blockCompanion4 {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ) :
    (blockCompanion4 b ς d).BlockTriangular Prod.snd := by
  rintro ⟨i, α⟩ ⟨j, β⟩ hlt
  change β < α at hlt
  rw [blockCompanion4_apply]
  split_ifs with hi0 hij hαβ
  · exact blockCompanion4Block_eq_zero_of_lt b ς d j hlt
  · exact absurd hαβ hlt.ne'
  · rfl
  · rfl

private lemma scalarCompanionPoly_single_last {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (c : K) :
    scalarCompanionPoly (fun j : Fin m ↦ if j.val + 1 = m then c else 0) =
      Polynomial.X ^ m - Polynomial.C c := by
  rw [scalarCompanionPoly_def]
  congr 1
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp [show (⟨m - 1, by omega⟩ : Fin m).val + 1 = m by dsimp; omega]
  · intro j _ hj; simp [show j.val + 1 ≠ m from fun h ↦ hj (Fin.ext (by dsimp; omega))]
  · intro hm1; exact False.elim (hm1 (Finset.mem_univ _))

/-- **Characteristic polynomial of `blockCompanion4`**: for `1 ≤ m`,
`(blockCompanion4 b ς d).charpoly = (X^m - 1) * (X^m - C (star ς)) * (X^m - C ς) *
scalarCompanionPoly d`. -/
theorem charpoly_blockCompanion4 {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ) (ς : ℂ)
    (d : Fin m → ℂ) :
    (blockCompanion4 b ς d).charpoly =
      (Polynomial.X ^ m - 1) * (Polynomial.X ^ m - Polynomial.C (star ς)) *
        (Polynomial.X ^ m - Polynomial.C ς) * scalarCompanionPoly d := by
  rw [(blockTriangular_blockCompanion4 b ς d).charpoly_eq]
  have himg : Finset.image Prod.snd (Finset.univ : Finset (Fin m × Fin 4)) = Finset.univ := by
    ext α; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_image.mpr ⟨(⟨0, hm⟩, α),
      Finset.mem_univ _, rfl⟩⟩
  rw [himg, Fin.prod_univ_four]
  let coeffOf : Fin 4 → Fin m → ℂ := fun α j ↦ match α.val with
    | 0 => if j.val + 1 = m then 1 else 0
    | 1 => if j.val + 1 = m then star ς else 0
    | 2 => if j.val + 1 = m then ς else 0
    | _ => d j
  have hblk (α : Fin 4) :
      ((blockCompanion4 b ς d).toSquareBlock Prod.snd α).charpoly =
        scalarCompanionPoly (coeffOf α) := by
    let e : {p : Fin m × Fin 4 // p.2 = α} ≃ Fin m :=
      { toFun := fun p ↦ p.val.1, invFun := fun i ↦ ⟨(i, α), rfl⟩,
        left_inv := fun ⟨⟨_, _⟩, hβ⟩ ↦ by subst hβ; rfl, right_inv := fun _ ↦ rfl }
    rw [← Matrix.charpoly_reindex e, ← charpoly_scalarCompanion hm (coeffOf α)]
    congr 1; ext i j
    change (blockCompanion4 b ς d) (i, α) (j, α) = scalarCompanion (coeffOf α) i j
    rw [blockCompanion4_apply, scalarCompanion_apply]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]; fin_cases α <;> rfl
    · simp only [hi0, ↓reduceIte]
  rw [hblk 0, hblk 1, hblk 2, hblk 3]
  rw [show scalarCompanionPoly (coeffOf 0) = Polynomial.X ^ m - 1 by
      simpa [coeffOf, map_one] using scalarCompanionPoly_single_last hm (1 : ℂ),
    show scalarCompanionPoly (coeffOf 1) = Polynomial.X ^ m - Polynomial.C (star ς) by
      simpa [coeffOf] using scalarCompanionPoly_single_last hm (star ς),
    show scalarCompanionPoly (coeffOf 2) = Polynomial.X ^ m - Polynomial.C ς by
      simpa [coeffOf] using scalarCompanionPoly_single_last hm ς]
  rfl

section PowerDynamics

private lemma sum_ite_last_mul {m : ℕ} (hm : 1 ≤ m) (c : ℂ) (g : Fin m → ℂ) :
    ∑ k : Fin m, (if k.val + 1 = m then c else 0) * g k = c * g ⟨m - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · simp [show (⟨m - 1, by omega⟩ : Fin m).val + 1 = m by dsimp; omega]
  · intro k _ hk; simp [show k.val + 1 ≠ m from fun h ↦ hk (Fin.ext (by dsimp; omega))]
  · intro hk; exact False.elim (hk (Finset.mem_univ _))

private lemma blockCompanion4_mulVec_zero_apply {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ)
    (ς : ℂ) (d : Fin m → ℂ) (u : Fin m × Fin 4 → ℂ) (α : Fin 4) :
    (blockCompanion4 b ς d *ᵥ u) (⟨0, hm⟩, α) =
      match α.val with
      | 0 => u (⟨m - 1, by omega⟩, 0) + ∑ k : Fin m, b k * u (k, 3)
      | 1 => star ς * u (⟨m - 1, by omega⟩, 1)
      | 2 => ς * u (⟨m - 1, by omega⟩, 2)
      | 3 => ∑ k : Fin m, d k * u (k, 3)
      | _ => 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCompanion4_apply, ↓reduceIte]
  fin_cases α <;> simp_rw [Fin.sum_univ_four]
  · simp only [blockCompanion4Block_apply, Fin.val_zero, zero_mul, add_zero,
      Finset.sum_add_distrib]
    rw [sum_ite_last_mul hm 1 (fun k ↦ u (k, 0)), one_mul]; rfl
  · simp only [blockCompanion4Block_apply, Fin.val_one, zero_mul, zero_add, add_zero]
    exact sum_ite_last_mul hm (star ς) (fun k ↦ u (k, 1))
  · simp only [blockCompanion4Block_apply, Fin.val_two, zero_mul, zero_add, add_zero]
    exact sum_ite_last_mul hm ς (fun k ↦ u (k, 2))
  · simp [blockCompanion4Block_apply]

private lemma blockCompanion4_mulVec_of_pos {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (u : Fin m × Fin 4 → ℂ) {i : Fin m} (hi : i.val ≠ 0) (α : Fin 4) :
    (blockCompanion4 b ς d *ᵥ u) (i, α) = u (⟨i.val - 1, by omega⟩, α) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCompanion4_apply, hi,
    ↓reduceIte]
  let i' : Fin m := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single i']
  · have hstep : i.val = i'.val + 1 := by simp [i']; omega
    simp only [hstep, ↓reduceIte]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα.symm]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  · intro j _ hji; simp [show i.val ≠ j.val + 1 from fun h ↦ hji (Fin.ext (by simp [i']; omega))]
  · intro hi'; exact False.elim (hi' (Finset.mem_univ i'))

/-- **Decoupling of component `3` in `blockCompanion4`**: powers of `blockCompanion4 b ς d` act on
the fourth block component exclusively via powers of `scalarCompanion d`. -/
theorem blockCompanion4_pow_mulVec_three {m : ℕ} (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (v : Fin m × Fin 4 → ℂ) (n : ℕ) (k : Fin m) :
    (((blockCompanion4 b ς d) ^ n) *ᵥ v) (k, 3) =
      (((scalarCompanion d) ^ n) *ᵥ (fun j ↦ v (j, 3))) k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · have hm : 1 ≤ m := by omega
      rw [show k = ⟨0, hm⟩ from Fin.ext hk0, blockCompanion4_mulVec_zero_apply hm b ς d _ 3,
        scalarCompanion_mulVec_zero hm d _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j]
    · rw [blockCompanion4_mulVec_of_pos b ς d _ hk_pos.ne' 3,
        scalarCompanion_mulVec_of_pos d _ hk_pos.ne']
      exact ih ⟨k.val - 1, by omega⟩

private lemma blockCompanion4_pow_mulVec_zero_add_aux {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ)
    (ς : ℂ) (d : Fin m → ℂ) (v : Fin m × Fin 4 → ℂ) (n : ℕ) :
    ∀ r : ℕ, r ≤ m → ∀ i : Fin m,
      (((blockCompanion4 b ς d) ^ (n + r)) *ᵥ v) (i, 0) =
        if h : i.val < r then
          (((blockCompanion4 b ς d) ^ n) *ᵥ v) (⟨m - r + i.val, by omega⟩, 0) +
            ∑ k : Fin m, b k * (((blockCompanion4 b ς d) ^ (n + (r - 1 - i.val))) *ᵥ v) (k, 3)
        else (((blockCompanion4 b ς d) ^ n) *ᵥ v) (⟨i.val - r, by omega⟩, 0) := by
  intro r
  induction r with
  | zero => intro _ i; simp [show ¬ i.val < 0 by omega]
  | succ r ih =>
    intro hr_le i
    have ih_r := ih (by omega)
    rw [← add_assoc, pow_succ', ← Matrix.mulVec_mulVec]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hm⟩ from Fin.ext hi0, blockCompanion4_mulVec_zero_apply hm b ς d _ 0]
      have hlast := ih_r ⟨m - 1, by omega⟩
      simp only [show ¬ m - 1 < r by omega, ↓reduceDIte] at hlast
      have hm1_sub : (⟨m - 1 - r, by omega⟩ : Fin m) = ⟨m - (r + 1) + 0, by omega⟩ := by
        ext; dsimp; omega
      simp only [show (⟨0, hm⟩ : Fin m).val < r + 1 by simp, ↓reduceDIte, Nat.add_zero,
        Nat.add_sub_cancel, Nat.sub_zero, hlast, hm1_sub]
      rfl
    · rw [blockCompanion4_mulVec_of_pos b ς d _ hi0 0]
      have hprev := ih_r ⟨i.val - 1, by omega⟩
      by_cases hlt : i.val < r + 1
      · simp only [hlt, ↓reduceDIte, show (⟨i.val - 1, by omega⟩ : Fin m).val < r by dsimp; omega]
          at hprev ⊢
        rw [hprev, show (⟨m - r + (i.val - 1), by omega⟩ : Fin m) =
            ⟨m - (r + 1) + i.val, by omega⟩ by
          ext; dsimp; omega, show r - 1 - (i.val - 1) = r + 1 - 1 - i.val by omega]
      · simp only [hlt, ↓reduceDIte, show ¬ (⟨i.val - 1, by omega⟩ : Fin m).val < r by dsimp; omega]
          at hprev ⊢
        rw [hprev, show (⟨i.val - 1 - r, by omega⟩ : Fin m) = ⟨i.val - (r + 1), by omega⟩ by
          ext; dsimp; omega]

/-- **Residue-class telescoping identity on component `0` across period `m`**: for `1 ≤ m`,
`((M ^ (n + m)) *ᵥ v) (i, 0)` equals `((M ^ n) *ᵥ v) (i, 0)` plus the coupled forcing sum
`∑ k, b k * ((M ^ (n + (m - 1 - i.1))) *ᵥ v) (k, 3)`. -/
theorem blockCompanion4_pow_mulVec_zero_add_m {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ) (ς : ℂ)
    (d : Fin m → ℂ) (v : Fin m × Fin 4 → ℂ) (n : ℕ) (i : Fin m) :
    (((blockCompanion4 b ς d) ^ (n + m)) *ᵥ v) (i, 0) =
      (((blockCompanion4 b ς d) ^ n) *ᵥ v) (i, 0) +
        ∑ k : Fin m, b k * (((blockCompanion4 b ς d) ^ (n + (m - 1 - i.val))) *ᵥ v) (k, 3) := by
  have h := blockCompanion4_pow_mulVec_zero_add_aux hm b ς d v n m le_rfl i
  simp only [i.isLt, ↓reduceDIte, Nat.sub_self, zero_add] at h
  exact h

/-- **Period-`m` summation formula for component `(0, 0)`**: for `1 ≤ m` and `q : ℕ`,
`((M ^ (q * m)) *ᵥ v) (⟨0, hm⟩, 0)` equals `v (⟨0, hm⟩, 0)` plus the sum over `j < q` of the
coupled forcing from component `3` at step `j * m + (m - 1)`. -/
theorem blockCompanion4_pow_mulVec_zero_mul_m {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ) (ς : ℂ)
    (d : Fin m → ℂ) (v : Fin m × Fin 4 → ℂ) (q : ℕ) :
    (((blockCompanion4 b ς d) ^ (q * m)) *ᵥ v) (⟨0, hm⟩, 0) =
      v (⟨0, hm⟩, 0) +
        ∑ j ∈ Finset.range q,
          ∑ k : Fin m, b k * (((blockCompanion4 b ς d) ^ (j * m + (m - 1))) *ᵥ v) (k, 3) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, blockCompanion4_pow_mulVec_zero_add_m hm b ς d v (q * m) ⟨0, hm⟩, ih,
      Finset.sum_range_succ, Nat.sub_zero, add_assoc]

end PowerDynamics

section MainPowerBoundednessAndSharpness
open scoped Matrix.Norms.L2Operator

private def cycShiftPerm (m : ℕ) (hm : 1 ≤ m) : Equiv.Perm (Fin m) where
  toFun i := if _ : i.val = 0 then ⟨m - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  invFun j := if _ : j.val + 1 = m then ⟨0, hm⟩ else ⟨j.val + 1, by omega⟩
  left_inv i := by
    by_cases hi0 : i.val = 0
    · simp only [hi0, show (⟨m - 1, by omega⟩ : Fin m).val + 1 = m by dsimp; omega, ↓reduceDIte]
      ext; exact hi0.symm
    · simp only [hi0, show (⟨i.val - 1, by omega⟩ : Fin m).val + 1 ≠ m by dsimp; omega, ↓reduceDIte]
      ext; dsimp; omega
  right_inv j := by
    by_cases hj : j.val + 1 = m
    · simp only [hj, ↓reduceDIte]; ext; dsimp; omega
    · simp [hj]

private lemma norm_shiftFeedback_le {m : ℕ} (hm : 1 ≤ m) {μ : ℂ} (hμ : ‖μ‖ ≤ 1)
    (x : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦
        if i.val = 0 then μ * x.ofLp ⟨m - 1, by omega⟩ else x.ofLp ⟨i.val - 1, by omega⟩)‖ ≤
      ‖x‖ := by
  let y : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i : Fin m ↦
    if i.val = 0 then μ * x.ofLp ⟨m - 1, by omega⟩ else x.ofLp ⟨i.val - 1, by omega⟩
  refine (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hle : ∀ i : Fin m, ‖y.ofLp i‖ ^ 2 ≤ ‖x.ofLp (cycShiftPerm m hm i)‖ ^ 2 := fun i ↦ by
    by_cases hi0 : i.val = 0
    · simp only [y, cycShiftPerm, hi0, ↓reduceDIte, ↓reduceIte, Equiv.coe_fn_mk, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hμ)
    · simp only [y, cycShiftPerm, hi0, ↓reduceDIte, ↓reduceIte, Equiv.coe_fn_mk, le_refl]
  exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq
    (Equiv.sum_comp (cycShiftPerm m hm) fun j : Fin m ↦ ‖x.ofLp j‖ ^ 2)

private lemma norm_cycShift_eq {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ x.ofLp (cycShiftPerm m hm i))‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (cycShiftPerm m hm) fun j : Fin m ↦ ‖x.ofLp j‖ ^ 2

private lemma norm_blockCompanion4_shift_slice_le {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ)
    {ς : ℂ} (hς : ‖ς‖ ≤ 1) (d : Fin m → ℂ) (z : EuclideanSpace ℂ (Fin m × Fin 4))
    (α : Fin 4) (hα : α = 1 ∨ α = 2) (k : ℕ) :
    ‖(WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ k) *ᵥ z.ofLp) (i, α))‖ ≤
      ‖(WithLp.toLp 2 fun i : Fin m ↦ z.ofLp (i, α))‖ := by
  let comp : ℕ → EuclideanSpace ℂ (Fin m) := fun n ↦
    WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp) (i, α)
  rw [← show comp 0 = WithLp.toLp 2 fun i : Fin m ↦ z.ofLp (i, α) by simp [comp]]
  change ‖comp k‖ ≤ ‖comp 0‖
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let μ : ℂ := if α = 1 then star ς else ς
    have hμ : ‖μ‖ ≤ 1 := by rcases hα with rfl | rfl <;> simpa [μ] using hς
    have heq : comp (k + 1) = WithLp.toLp 2 fun i : Fin m ↦
        if i.val = 0 then μ * (comp k).ofLp ⟨m - 1, by omega⟩
        else (comp k).ofLp ⟨i.val - 1, by omega⟩ := by
      apply WithLp.ofLp_injective 2; ext i
      rw [WithLp.ofLp_toLp, pow_succ', ← Matrix.mulVec_mulVec]
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, hm⟩ from Fin.ext hi0, blockCompanion4_mulVec_zero_apply hm b ς d _ α]
        rcases hα with rfl | rfl <;> simp [comp, μ]
      · rw [blockCompanion4_mulVec_of_pos b ς d _ hi0 α]; simp [comp, hi0]
    rw [heq]; exact (norm_shiftFeedback_le hm hμ (comp k)).trans ih

private lemma norm_blockCompanion4_zero_slice_step_le {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℂ)
    (ς : ℂ) (d : Fin m → ℂ) (z : EuclideanSpace ℂ (Fin m × Fin 4)) (k : ℕ) :
    let comp0 : ℕ → EuclideanSpace ℂ (Fin m) := fun n ↦
      WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp) (i, 0)
    let comp3 : ℕ → EuclideanSpace ℂ (Fin m) := fun n ↦
      WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp) (i, 3)
    ‖comp0 (k + 1)‖ ≤ ‖comp0 k‖ + ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin m))‖ * ‖comp3 k‖ := by
  dsimp only
  let comp0 : ℕ → EuclideanSpace ℂ (Fin m) := fun n ↦
    WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp) (i, 0)
  let comp3 : ℕ → EuclideanSpace ℂ (Fin m) := fun n ↦
    WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp) (i, 3)
  let e₀ : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if i.val = 0 then (1 : ℂ) else 0
  have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [e₀]
    · intro i _ hi; simp [e₀, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  let f_k : ℂ := ∑ j : Fin m, b j * (comp3 k).ofLp j
  let s_k : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ (comp0 k).ofLp (cycShiftPerm m hm i)
  have heq0 : comp0 (k + 1) = s_k + f_k • e₀ := by
    apply WithLp.ofLp_injective 2; ext i
    change (((blockCompanion4 b ς d) ^ (k + 1)) *ᵥ z.ofLp) (i, 0) = _
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, hm⟩ from Fin.ext hi0, blockCompanion4_mulVec_zero_apply hm b ς d _ 0]
      simp [s_k, e₀, f_k, cycShiftPerm, comp0, comp3]
    · rw [blockCompanion4_mulVec_of_pos b ς d _ hi0 0]
      simp [s_k, e₀, cycShiftPerm, comp0, hi0]
  have hf_bound : ‖f_k‖ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin m))‖ * ‖comp3 k‖ := by
    have hcs : (∑ j : Fin m, ‖b j‖ * ‖(comp3 k).ofLp j‖) ^ 2 ≤
        ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin m))‖ ^ 2 * ‖comp3 k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    refine (norm_sum_le _ _).trans ?_
    rw [show ∑ j : Fin m, ‖b j * (comp3 k).ofLp j‖ = ∑ j : Fin m, ‖b j‖ * ‖(comp3 k).ofLp j‖ by
      simp_rw [norm_mul]]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (by rwa [mul_pow])
  calc
    ‖comp0 (k + 1)‖ = ‖s_k + f_k • e₀‖ := by rw [heq0]
    _ ≤ ‖s_k‖ + ‖f_k • e₀‖ := norm_add_le _ _
    _ = ‖comp0 k‖ + ‖f_k‖ := by rw [norm_cycShift_eq hm (comp0 k), norm_smul, he₀_norm, mul_one]
    _ ≤ ‖comp0 k‖ + ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin m))‖ * ‖comp3 k‖ :=
      add_le_add le_rfl hf_bound

/-- **Main power-boundedness theorem for `blockCompanion4`**: if `1 ≤ m`, `‖ς‖ ≤ 1`, and every
complex root of `scalarCompanionPoly d` satisfies `‖z‖ < 1`, then there exists `C ≥ 0` bounding
both `‖(blockCompanion4 b ς d) ^ n‖ ≤ C` (under `Matrix.Norms.L2Operator`) and
`‖((blockCompanion4 b ς d) ^ n) *ᵥ v‖ ≤ C * ‖v‖` for all `n : ℕ` and `v : Fin m × Fin 4 → ℂ`. -/
theorem powerBounded_blockCompanion4 {m : ℕ} (hm : 1 ≤ m)
    (b : Fin m → ℂ) {ς : ℂ} (hς : ‖ς‖ ≤ 1) (d : Fin m → ℂ)
    (hroots : ∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖(blockCompanion4 b ς d) ^ n‖ ≤ C) ∧
      (∀ (n : ℕ) (v : Fin m × Fin 4 → ℂ), ‖((blockCompanion4 b ς d) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  obtain ⟨C₀, hC₀_nn, r, hr_nn, hr_lt, hpow_le⟩ :=
    exists_norm_pow_le_geometric_scalarCompanion d hroots
  let S_d : ℝ := C₀ / (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hsum_pow : ∀ n : ℕ, ∑ j ∈ Finset.range n, ‖(scalarCompanion d) ^ j‖ ≤ S_d := fun n ↦ by
    calc
      ∑ j ∈ Finset.range n, ‖(scalarCompanion d) ^ j‖ ≤ C₀ * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpow_le j
      _ ≤ C₀ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (by
          rw [geom_sum_eq hr_lt.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
              rw [← neg_div_neg_eq, neg_sub, neg_sub], div_le_iff₀ h1r_pos,
            inv_mul_cancel₀ h1r_pos.ne']
          linarith [pow_nonneg hr_nn n]) hC₀_nn
      _ = S_d := by rw [← div_eq_mul_inv]
  let B_norm : ℝ := ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin m))‖
  have hB_nn : 0 ≤ B_norm := norm_nonneg _
  let C₁ : ℝ := 3 + B_norm * S_d + C₀
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; linarith [mul_nonneg hB_nn (div_nonneg hC₀_nn h1r_pos.le)]
  have hop_le : ∀ n : ℕ, ‖(blockCompanion4 b ς d) ^ n‖ ≤ C₁ := fun n ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hC₁_nn fun z ↦ ?_
    change ‖(EuclideanSpace.equiv (Fin m × Fin 4) ℂ).symm
        (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp)‖ ≤ C₁ * ‖z‖
    let compVec : ℕ → Fin 4 → EuclideanSpace ℂ (Fin m) := fun k α ↦
      WithLp.toLp 2 fun i : Fin m ↦ (((blockCompanion4 b ς d) ^ k) *ᵥ z.ofLp) (i, α)
    have hcomp_init (α : Fin 4) : ‖compVec 0 α‖ ≤ ‖z‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [compVec, pow_zero, Matrix.one_mulVec]
      exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun β : Fin 4 ↦ ‖z.ofLp (i, β)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    have hcomp3_op : ∀ k : ℕ, ‖compVec k 3‖ ≤ ‖(scalarCompanion d) ^ k‖ * ‖z‖ := fun k ↦ by
      have heq3 : compVec k 3 = (EuclideanSpace.equiv (Fin m) ℂ).symm
          (((scalarCompanion d) ^ k) *ᵥ (compVec 0 3).ofLp) := by
        apply WithLp.ofLp_injective 2; ext i
        simpa [compVec] using blockCompanion4_pow_mulVec_three b ς d z.ofLp k i
      rw [heq3]
      exact ((scalarCompanion d ^ k).l2_opNorm_mulVec (compVec 0 3)).trans
        (mul_le_mul_of_nonneg_left (hcomp_init 3) (norm_nonneg _))
    have hcomp3_le : ‖compVec n 3‖ ≤ C₀ * ‖z‖ := (hcomp3_op n).trans
      (mul_le_mul_of_nonneg_right ((hpow_le n).trans
        (mul_le_of_le_one_right hC₀_nn (pow_le_one₀ hr_nn hr_lt.le))) (norm_nonneg _))
    have hcomp1 : ‖compVec n 1‖ ≤ ‖z‖ :=
      (norm_blockCompanion4_shift_slice_le hm b hς d z 1 (Or.inl rfl) n).trans
        (by simpa [compVec] using hcomp_init 1)
    have hcomp2 : ‖compVec n 2‖ ≤ ‖z‖ :=
      (norm_blockCompanion4_shift_slice_le hm b hς d z 2 (Or.inr rfl) n).trans
        (by simpa [compVec] using hcomp_init 2)
    have hcomp0_sum : ∀ k : ℕ, ‖compVec k 0‖ ≤
        ‖z‖ + B_norm * (∑ j ∈ Finset.range k, ‖(scalarCompanion d) ^ j‖) * ‖z‖ := by
      intro k
      induction k with
      | zero => simp [hcomp_init 0]
      | succ k ih =>
        have hstep := (norm_blockCompanion4_zero_slice_step_le hm b ς d z k).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcomp3_op k) hB_nn))
        calc
          ‖compVec (k + 1) 0‖ ≤ ‖compVec k 0‖ + B_norm * ‖(scalarCompanion d) ^ k‖ * ‖z‖ :=
            hstep.trans_eq (by ring)
          _ ≤ (‖z‖ + B_norm * (∑ j ∈ Finset.range k, ‖(scalarCompanion d) ^ j‖) * ‖z‖) +
                B_norm * ‖(scalarCompanion d) ^ k‖ * ‖z‖ := add_le_add ih le_rfl
          _ = ‖z‖ + B_norm * (∑ j ∈ Finset.range (k + 1), ‖(scalarCompanion d) ^ j‖) * ‖z‖ := by
            rw [Finset.sum_range_succ]; ring
    have hcomp0 : ‖compVec n 0‖ ≤ (1 + B_norm * S_d) * ‖z‖ := (hcomp0_sum n).trans (by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum_pow n) hB_nn) (norm_nonneg z)
      linarith)
    have hsum_le_sq : ‖(EuclideanSpace.equiv (Fin m × Fin 4) ℂ).symm
        (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp)‖ ≤ ∑ α : Fin 4, ‖compVec n α‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
      rw [show ‖(EuclideanSpace.equiv (Fin m × Fin 4) ℂ).symm
          (((blockCompanion4 b ς d) ^ n) *ᵥ z.ofLp)‖ ^ 2 = ∑ α : Fin 4, ‖compVec n α‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have h0 := norm_nonneg (compVec n 0)
      have h1 := norm_nonneg (compVec n 1)
      have h2 := norm_nonneg (compVec n 2)
      have h3 := norm_nonneg (compVec n 3)
      nlinarith
    refine hsum_le_sq.trans ?_; rw [Fin.sum_univ_four]
    linarith [hcomp0, hcomp1, hcomp2, hcomp3_le]
  let C : ℝ := Real.sqrt (4 * m) * C₁
  have hsqrt_ge : 1 ≤ Real.sqrt (4 * m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 4 * m))
  refine ⟨C, mul_nonneg (Real.sqrt_nonneg _) hC₁_nn,
    fun n ↦ (hop_le n).trans (le_mul_of_one_le_left hC₁_nn hsqrt_ge), fun n v ↦ ?_⟩
  refine (norm_mulVec_le_sqrt_card_mul_l2_opNorm _ v).trans ?_
  rw [show (Fintype.card (Fin m × Fin 4) : ℝ) = 4 * m by simp [Fintype.card_prod]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hop_le n) (Real.sqrt_nonneg _)) (norm_nonneg v)

/-- **Sharpness / instability at the `λ = 1` boundary**: if `1 ≤ m`, `∑ k, d k = 1`, and
`∑ k, b k ≠ 0`, then starting at `v₀ (k, 3) = 1` (`0` elsewhere),
`((blockCompanion4 b ς d) ^ (n * m) *ᵥ v₀) (⟨0, hm⟩, 0) = (n : ℂ) * ∑ k, b k` for all `n : ℕ`,
so `(blockCompanion4 b ς d) ^ n` is unbounded in `L2Operator` norm. -/
theorem unbounded_blockCompanion4_of_sum_eq_one {m : ℕ} (hm : 1 ≤ m)
    (b : Fin m → ℂ) (ς : ℂ) (d : Fin m → ℂ)
    (hd_sum : ∑ k : Fin m, d k = 1) (hb_sum : ∑ k : Fin m, b k ≠ 0) :
    let v₀ : Fin m × Fin 4 → ℂ := fun p ↦ if p.2 = 3 then 1 else 0
    (∀ n : ℕ, (((blockCompanion4 b ς d) ^ (n * m)) *ᵥ v₀) (⟨0, hm⟩, 0) =
      (n : ℂ) * ∑ k : Fin m, b k) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(blockCompanion4 b ς d) ^ n‖ := by
  dsimp only
  let v₀ : Fin m × Fin 4 → ℂ := fun p ↦ if p.2 = 3 then 1 else 0
  have hpow3 : ∀ (t : ℕ) (k : Fin m), (((blockCompanion4 b ς d) ^ t) *ᵥ v₀) (k, 3) = 1 := by
    intro t
    induction t with
    | zero => intro k; simp [v₀]
    | succ t ih =>
      intro k
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      by_cases hk0 : k.val = 0
      · rw [show k = ⟨0, hm⟩ from Fin.ext hk0, blockCompanion4_mulVec_zero_apply hm b ς d _ 3]
        dsimp; simp_rw [ih, mul_one, hd_sum]
      · rw [blockCompanion4_mulVec_of_pos b ς d _ hk0 3]; exact ih ⟨k.val - 1, by omega⟩
  have hval : ∀ n : ℕ, (((blockCompanion4 b ς d) ^ (n * m)) *ᵥ v₀) (⟨0, hm⟩, 0) =
      (n : ℂ) * ∑ k : Fin m, b k := fun n ↦ by
    rw [blockCompanion4_pow_mulVec_zero_mul_m hm b ς d v₀ n, show v₀ (⟨0, hm⟩, 0) = 0 by simp [v₀],
      zero_add]
    have hterm : ∀ j : ℕ,
        ∑ k : Fin m, b k * (((blockCompanion4 b ς d) ^ (j * m + (m - 1))) *ᵥ v₀) (k, 3) =
          ∑ k : Fin m, b k := fun j ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hpow3, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨hval, fun M ↦ ?_⟩
  let S_b : ℂ := ∑ k : Fin m, b k
  have hSb_pos : 0 < ‖S_b‖ := norm_pos_iff.mpr hb_sum
  have hv₀_le : ‖v₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ by
    dsimp [v₀]; split_ifs <;> simp
  obtain ⟨q, hq⟩ := exists_nat_gt (M * Real.sqrt (4 * m) / ‖S_b‖)
  refine ⟨q * m, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (4 * m) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * m))
  have hnorm_ge : ‖(((blockCompanion4 b ς d) ^ (q * m)) *ᵥ v₀) (⟨0, hm⟩, 0)‖ ≤
      Real.sqrt (4 * m) * ‖(blockCompanion4 b ς d) ^ (q * m)‖ := by
    refine (norm_le_pi_norm _ (⟨0, hm⟩, 0)).trans
      ((norm_mulVec_le_sqrt_card_mul_l2_opNorm _ v₀).trans ?_)
    rw [show (Fintype.card (Fin m × Fin 4) : ℝ) = 4 * m by simp [Fintype.card_prod]; ring]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hv₀_le
  have hdiv : M * Real.sqrt (4 * m) < (q : ℝ) * ‖S_b‖ := (div_lt_iff₀ hSb_pos).mp hq
  rw [hval q, norm_mul, Complex.norm_natCast] at hnorm_ge
  exact lt_of_mul_lt_mul_left (by linarith) hsqrt_pos.le

end MainPowerBoundednessAndSharpness

/-! ### Non-vacuity and sharpness witnesses (`m = 2`, `m = 5`) -/

section Witnesses
open scoped Matrix.Norms.L2Operator

private lemma scalarCompanionPoly_const_roots_lt_one {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 0 ≤ c) (hsum : (m : ℝ) * c < 1) :
    ∀ z : ℂ, (scalarCompanionPoly (fun _ : Fin m ↦ (c : ℂ))).eval z = 0 → ‖z‖ < 1 := by
  have heq : (fun _ : Fin m ↦ (c : ℂ)) = fun k ↦ ((fun _ : Fin m ↦ c) k : ℂ) := rfl
  rw [heq, forall_norm_lt_one_iff_eval_one_pos_scalarCompanionPoly_of_nonneg hm (fun _ ↦ c)
    (fun _ ↦ hc)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

private lemma scalarCompanionPoly_const_sum_eq_one {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 0 ≤ c) (hsum : (m : ℝ) * c = 1) :
    (scalarCompanionPoly (fun _ : Fin m ↦ (c : ℂ))).eval 1 = 0 ∧
      ∀ z : ℂ, (scalarCompanionPoly (fun _ : Fin m ↦ (c : ℂ))).eval z = 0 → ‖z‖ ≤ 1 := by
  have heq : (fun _ : Fin m ↦ (c : ℂ)) = fun k ↦ ((fun _ : Fin m ↦ c) k : ℂ) := rfl
  rw [heq]
  exact eval_one_eq_zero_and_norm_le_one_scalarCompanionPoly_of_sum_eq_one hm (fun _ ↦ c)
    (fun _ ↦ hc) (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact hsum)

/-- **Positive witness (`m = 2`)**: for `b k = k + 1`, `ς = Complex.I`, and `d k = 1 / 4`, all
roots of `scalarCompanionPoly d` lie in the open unit disk and `blockCompanion4 b ς d` is
power-bounded. -/
theorem exists_powerBounded_blockCompanion4_two :
    let b : Fin 2 → ℂ := fun k ↦ ((k.val + 1 : ℝ) : ℂ)
    let ς : ℂ := Complex.I
    let d : Fin 2 → ℂ := fun _ ↦ (1 / 4 : ℂ)
    (∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ n : ℕ, ‖(blockCompanion4 b ς d) ^ n‖ ≤ C) ∧
        (∀ (n : ℕ) (v : Fin 2 × Fin 4 → ℂ), ‖((blockCompanion4 b ς d) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  dsimp only
  have hroots : ∀ z : ℂ, (scalarCompanionPoly fun _ : Fin 2 ↦ (1 / 4 : ℂ)).eval z = 0 →
      ‖z‖ < 1 := by
    simpa using scalarCompanionPoly_const_roots_lt_one (m := 2) (by omega) (c := 1 / 4)
      (by norm_num) (by norm_num)
  exact ⟨hroots, powerBounded_blockCompanion4 (m := 2) (by omega) _ (by simp) _ hroots⟩

/-- **Positive witness (`m = 5`)**: for `b k = k + 1`, `ς = 3 / 5 + (4 / 5) * Complex.I`, and
`d k = 1 / 10`, all roots of `scalarCompanionPoly d` lie in the open unit disk and
`blockCompanion4 b ς d` is power-bounded. -/
theorem exists_powerBounded_blockCompanion4_five :
    let b : Fin 5 → ℂ := fun k ↦ ((k.val + 1 : ℝ) : ℂ)
    let ς : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
    let d : Fin 5 → ℂ := fun _ ↦ (1 / 10 : ℂ)
    (∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ n : ℕ, ‖(blockCompanion4 b ς d) ^ n‖ ≤ C) ∧
        (∀ (n : ℕ) (v : Fin 5 × Fin 4 → ℂ), ‖((blockCompanion4 b ς d) ^ n) *ᵥ v‖ ≤ C * ‖v‖) := by
  dsimp only
  have hroots : ∀ z : ℂ, (scalarCompanionPoly fun _ : Fin 5 ↦ (1 / 10 : ℂ)).eval z = 0 →
      ‖z‖ < 1 := by
    simpa using scalarCompanionPoly_const_roots_lt_one (m := 5) (by omega) (c := 1 / 10)
      (by norm_num) (by norm_num)
  have hς : ‖(3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I‖ ≤ 1 := by
    have hsq : ‖(3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I)]
  exact ⟨hroots, powerBounded_blockCompanion4 (m := 5) (by omega) _ hς _ hroots⟩

/-- **Boundary instability witness (`m = 2`)**: for `d k = 1 / 2` and `b k = 1`,
`(scalarCompanionPoly d).eval 1 = 0`, all roots satisfy `‖z‖ ≤ 1`, and
`(blockCompanion4 b 1 d) ^ n` is unbounded. -/
theorem exists_unbounded_blockCompanion4_two :
    let b : Fin 2 → ℂ := fun _ ↦ 1
    let d : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    (scalarCompanionPoly d).eval 1 = 0 ∧
      (∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ ≤ 1) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(blockCompanion4 b 1 d) ^ n‖ := by
  dsimp only
  have hbd := scalarCompanionPoly_const_sum_eq_one (m := 2) (by omega) (c := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨by simp, by simpa using hbd.2, ?_⟩
  exact (unbounded_blockCompanion4_of_sum_eq_one (m := 2) (by omega) (fun _ ↦ 1) 1 _
    (by norm_num) (by norm_num)).2

/-- **Boundary instability witness (`m = 5`)**: for `d k = 1 / 5` and `b k = 1`,
`(scalarCompanionPoly d).eval 1 = 0`, all roots satisfy `‖z‖ ≤ 1`, and
`(blockCompanion4 b Complex.I d) ^ n` is unbounded. -/
theorem exists_unbounded_blockCompanion4_five :
    let b : Fin 5 → ℂ := fun _ ↦ 1
    let d : Fin 5 → ℂ := fun _ ↦ (1 / 5 : ℂ)
    (scalarCompanionPoly d).eval 1 = 0 ∧
      (∀ z : ℂ, (scalarCompanionPoly d).eval z = 0 → ‖z‖ ≤ 1) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(blockCompanion4 b Complex.I d) ^ n‖ := by
  dsimp only
  have hbd := scalarCompanionPoly_const_sum_eq_one (m := 5) (by omega) (c := 1 / 5)
    (by norm_num) (by norm_num)
  refine ⟨by simp, by simpa using hbd.2, ?_⟩
  exact (unbounded_blockCompanion4_of_sum_eq_one (m := 5) (by omega) (fun _ ↦ 1) Complex.I _
    (by norm_num) (by norm_num)).2

/-- **Norm-`‖ς‖ ≤ 1` sharpness witness (`m = 2`)**: when `ς = 2`, `b = 0`, and `d = 0`, every root
of `scalarCompanionPoly d` equals `0`, yet `(blockCompanion4 b ς d) ^ n` is unbounded. -/
theorem exists_unbounded_blockCompanion4_of_one_lt_norm :
    (∀ z : ℂ, (scalarCompanionPoly (0 : Fin 2 → ℂ)).eval z = 0 → ‖z‖ < 1) ∧
      ∀ M : ℝ, ∃ n : ℕ, M < ‖(blockCompanion4 (0 : Fin 2 → ℂ) 2 0) ^ n‖ := by
  have hroots : ∀ z : ℂ, (scalarCompanionPoly (0 : Fin 2 → ℂ)).eval z = 0 → ‖z‖ < 1 := by
    intro z hz
    simp only [scalarCompanionPoly_eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hz
    simp [hz]
  refine ⟨hroots, fun M ↦ ?_⟩
  let v₀ : Fin 2 × Fin 4 → ℂ := fun p ↦ if p = (0, 2) then 1 else 0
  have hpow : ∀ q : ℕ,
      (((blockCompanion4 (0 : Fin 2 → ℂ) 2 0) ^ (2 * q)) *ᵥ v₀) (0, 2) = (2 : ℂ) ^ q := by
    intro q
    induction q with
    | zero => simp [v₀]
    | succ q ih =>
      have h1 : (((blockCompanion4 (0 : Fin 2 → ℂ) 2 0) ^ (2 * q + 1)) *ᵥ v₀) (1, 2) =
          (2 : ℂ) ^ q := by
        rw [pow_succ', ← Matrix.mulVec_mulVec,
          blockCompanion4_mulVec_of_pos _ _ _ _ (by decide : (1 : Fin 2).val ≠ 0) 2]
        exact ih
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec,
        show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
        blockCompanion4_mulVec_zero_apply (by omega) _ _ _ _ 2]
      simp only [Fin.val_two]
      rw [show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, h1, pow_succ']
  obtain ⟨q, hq⟩ := exists_nat_gt (M * Real.sqrt 8)
  refine ⟨2 * q, ?_⟩
  have hv₀_le : ‖v₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ by
    dsimp [v₀]; split_ifs <;> simp
  have hle : (2 : ℝ) ^ q ≤ Real.sqrt 8 * ‖(blockCompanion4 (0 : Fin 2 → ℂ) 2 0) ^ (2 * q)‖ := by
    have h1 := norm_le_pi_norm (((blockCompanion4 (0 : Fin 2 → ℂ) 2 0) ^ (2 * q)) *ᵥ v₀) (0, 2)
    rw [hpow q, norm_pow, Complex.norm_ofNat] at h1
    refine h1.trans ((norm_mulVec_le_sqrt_card_mul_l2_opNorm _ v₀).trans ?_)
    rw [show (Fintype.card (Fin 2 × Fin 4) : ℝ) = 8 by simp [Fintype.card_prod]]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hv₀_le
  have hq_pow : (q : ℝ) < (2 : ℝ) ^ q := by
    exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2) (n := q)
  exact lt_of_mul_lt_mul_left (by linarith) (Real.sqrt_pos.mpr (by norm_num)).le

end Witnesses
end BlockCompanion4
end MatrixPolynomial
