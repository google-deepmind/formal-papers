module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.BasisSpan

import PaperLib.Analysis.Matrix.Fischer
import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.MeanInequalities

/-!
# Determinant Monotonicity, Fan's Bound, and the Amir-Moéz–Hoffman Multiplicative Minimax Theorem

For positive-semidefinite matrices over `𝕜` (`[RCLike 𝕜]`), this module establishes Loewner
determinant monotonicity, the Minkowski determinant inequality
$$
  (\mathrm{Re}\det A)^{1/n} + (\mathrm{Re}\det B)^{1/n} \le (\mathrm{Re}\det(A + B))^{1/n},
$$
Ky Fan's partial-isometry determinant lower bound
$$
  \prod_{t=0}^{k-1} \lambda_{n - 1 - t}(B) \le \mathrm{Re}\det(U^* B U)
  \qquad (U^* U = I_k),
$$
and the Amir-Moéz–Hoffman multiplicative minimax theorem characterizing products of selected
eigenvalues $\prod_{t=0}^{k-1} \lambda_{I(t)}(A)$ for any strictly increasing index map
$I: \mathrm{Fin}\,k \hookrightarrow_o \mathrm{Fin}\,n$ via nested subspace flags
$S_0 \subseteq \dots \subseteq S_{k-1}$ with $\dim S_t = I(t) + 1$:
$$
  \prod_{t=0}^{k-1} \lambda_{I(t)}(A)
  = \sup_{\substack{S_0 \subseteq \dots \subseteq S_{k-1} \\ \dim S_t = I(t) + 1}}
    \inf_{\substack{x_0, \dots, x_{k-1}\text{ o.n.} \\ x_t \in S_t}}
    \mathrm{Re}\det(X^* A X).
$$
Explicit $2 \times 2$ and $3 \times 3$ witnesses verify strict separation and equality attainment.

## Main declarations

- `Matrix.PosSemidef.det_le_det_of_le`, `Matrix.PosSemidef.det_le_det_of_le_real`,
  `Matrix.PosSemidef.re_det_rpow_add_ge`, `Matrix.PosSemidef.rpow_det_add_ge`.
- `Matrix.PosSemidef.prod_rev_eigenvalues₀_le_det_conjTranspose_mul_mul`.
- `Matrix.orthonormalFrameMatrix`, `Matrix.orthonormalFrameMatrix_def`,
  `Matrix.orthonormalFrameMatrix_apply`,
  `Matrix.orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self`.
- `Matrix.PosSemidef.exists_orthonormal_det_le_prod_eigenvalues₀`,
  `Matrix.PosSemidef.prod_eigenvalues₀_le_det_of_mem_spectralFlag`,
  `Matrix.PosSemidef.exists_spectralFlag_eq_prod_eigenvalues₀`,
  `Matrix.PosSemidef.prod_eigenvalues₀_eq_sSup_sInf_det`.
- `Matrix.multiplicativeMinimaxWitnessMatrix`, `Matrix.multiplicativeMinimaxWitnessMatrix_def`,
  `Matrix.multiplicativeMinimaxWitnessMatrix_apply`,
  `Matrix.posDef_multiplicativeMinimaxWitnessMatrix`,
  `Matrix.multiplicativeMinimax_fin_three_witness`, `Matrix.minkowskiDet_fin_two_witness`.

## Source correspondence

- `Matrix.PosSemidef.det_le_det_of_le`,
  `Matrix.PosSemidef.det_le_det_of_le_real`, `Matrix.PosSemidef.re_det_rpow_add_ge`,
  `Matrix.PosSemidef.rpow_det_add_ge`.
-
  `Matrix.PosSemidef.prod_rev_eigenvalues₀_le_det_conjTranspose_mul_mul`.
- `Matrix.orthonormalFrameMatrix`,
  `Matrix.orthonormalFrameMatrix_def`, `Matrix.orthonormalFrameMatrix_apply`,
  `Matrix.orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self`.
-
  `Matrix.PosSemidef.exists_orthonormal_det_le_prod_eigenvalues₀`,
  `Matrix.PosSemidef.prod_eigenvalues₀_le_det_of_mem_spectralFlag`,
  `Matrix.PosSemidef.exists_spectralFlag_eq_prod_eigenvalues₀`,
  `Matrix.PosSemidef.prod_eigenvalues₀_eq_sSup_sInf_det`.
-
  `Matrix.multiplicativeMinimaxWitnessMatrix`, `Matrix.multiplicativeMinimaxWitnessMatrix_def`,
  `Matrix.multiplicativeMinimaxWitnessMatrix_apply`,
  `Matrix.posDef_multiplicativeMinimaxWitnessMatrix`,
  `Matrix.multiplicativeMinimax_fin_three_witness`, `Matrix.minkowskiDet_fin_two_witness`.

## References

* Bo-Yan Xi, Fuzhen Zhang, *Some matrix inequalities of log-majorization type*, arXiv:2103.06174
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Determinant Monotonicity and Minkowski Determinant Inequality -/

section MonotonicityAndMinkowski

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Real-part determinant monotonicity in the Loewner order on positive-semidefinite matrices
over `𝕜`: if `0 ≤ A` and `A ≤ B`, then `RCLike.re A.det ≤ RCLike.re B.det`. -/
theorem PosSemidef.det_le_det_of_le {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) :
    RCLike.re A.det ≤ RCLike.re B.det :=
  RCLike.re_le_re (hA.det_le_det hab)

/-- Determinant monotonicity in the Loewner order on real positive-semidefinite matrices:
if `0 ≤ A` and `A ≤ B`, then `A.det ≤ B.det`. -/
theorem PosSemidef.det_le_det_of_le_real {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hab : A ≤ B) :
    A.det ≤ B.det :=
  hA.det_le_det hab

private lemma one_add_re_det_rpow_le [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) :
    1 + RCLike.re M.det ^ (Fintype.card ι : ℝ)⁻¹ ≤
      RCLike.re (1 + M).det ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hμ := hM.eigenvalues_nonneg
  have hw : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp [Finset.card_univ, Fintype.card_ne_zero]
  have hdet : RCLike.re M.det = ∏ i : ι, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hdet_one_add : RCLike.re (1 + M).det = ∏ i : ι, (1 + hM.isHermitian.eigenvalues i) := by
    have h1 : (1 + M).det = ∏ i : ι, (1 + (hM.isHermitian.eigenvalues i : 𝕜)) := by
      simpa [sub_eq_add_neg] using hM.isHermitian.det_one_sub_smul (-1 : 𝕜)
    have hcast : (∏ i : ι, (1 + (hM.isHermitian.eigenvalues i : 𝕜))) =
        ((∏ i : ι, (1 + hM.isHermitian.eigenvalues i) : ℝ) : 𝕜) := by
      push_cast; rfl
    rw [h1, hcast, RCLike.ofReal_re]
  rw [hdet, hdet_one_add, ← Real.finsetProd_rpow _ _ fun i _ ↦ hμ i,
    ← Real.finsetProd_rpow _ _ fun i _ ↦ add_nonneg zero_le_one (hμ i)]
  simpa using Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
    (w := fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (a := fun _ ↦ 1)
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) hw (fun _ _ ↦ zero_le_one) fun i _ ↦ hμ i

/-- **Minkowski's determinant inequality** over an arbitrary nonempty finite index type `ι` and
`RCLike` scalar field `𝕜`: for positive-semidefinite matrices `A, B : Matrix ι ι 𝕜`,
`RCLike.re A.det ^ (|ι| : ℝ)⁻¹ + RCLike.re B.det ^ (|ι| : ℝ)⁻¹ ≤`
`RCLike.re (A + B).det ^ (|ι| : ℝ)⁻¹`. -/
theorem PosSemidef.re_det_rpow_add_ge [Nonempty ι] {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re A.det ^ (Fintype.card ι : ℝ)⁻¹ + RCLike.re B.det ^ (Fintype.card ι : ℝ)⁻¹ ≤
      RCLike.re (A + B).det ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hr : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  wlog hA' : A.PosDef generalizing A B
  · by_cases hB' : B.PosDef
    · simpa only [add_comm] using this hB hA hB'
    have hdetA0 : A.det = 0 := not_not.1 (mt hA.posDef_iff_det_ne_zero.2 hA')
    have hdetB0 : B.det = 0 := not_not.1 (mt hB.posDef_iff_det_ne_zero.2 hB')
    rw [hdetA0, hdetB0, map_zero, Real.zero_rpow hr, add_zero]
    exact Real.rpow_nonneg (hA.add hB).re_det_nonneg _
  let U : Matrix ι ι 𝕜 := hA'.isHermitian.eigenvectorUnitary
  have hU_mul : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA'.isHermitian.eigenvectorUnitary.property
  have hU_mul' : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA'.isHermitian.eigenvectorUnitary.property
  let d : ι → ℝ := fun i ↦ Real.sqrt (hA'.isHermitian.eigenvalues i)
  have hd_pos : ∀ i : ι, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hA'.eigenvalues_pos i)
  let C : Matrix ι ι 𝕜 := U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * star U
  let D : Matrix ι ι 𝕜 := U * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) * star U
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [D, star_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : ι ↦ ((d i)⁻¹ : 𝕜)) =
        Matrix.diagonal fun i : ι ↦ ((d i)⁻¹ : 𝕜) := by
      congr 1; ext i; simp
    rw [hdiag]
  have hCC : C * C = A := by
    have h1 : C * C = U * (Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
        Matrix.diagonal (fun i ↦ (d i : 𝕜))) * star U := by
      simp only [C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (d i : 𝕜) * (d i : 𝕜)) =
        Matrix.diagonal (fun i ↦ (hA'.isHermitian.eigenvalues i : 𝕜)) := by
      congr 1; ext i
      have hsq : d i * d i = hA'.isHermitian.eigenvalues i :=
        Real.mul_self_sqrt (hA'.eigenvalues_pos i).le
      exact_mod_cast hsq
    rw [hdiag]
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA'.isHermitian.spectral_theorem.symm
  have hCD : C * D = 1 := by
    have h1 : C * D = U * (Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
        Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜))) * star U := by
      simp only [C, D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (d i : 𝕜) * ((d i)⁻¹ : 𝕜)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : (d i : 𝕜) ≠ 0 :=
          (map_ne_zero (algebraMap ℝ 𝕜)).mpr (hd_pos i).ne'
        simp [mul_inv_cancel₀ hne]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul']
  have hDC : D * C = 1 := by
    have h1 : D * C = U * (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) *
        Matrix.diagonal (fun i ↦ (d i : 𝕜))) * star U := by
      simp only [C, D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ ((d i)⁻¹ : 𝕜) * (d i : 𝕜)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : (d i : 𝕜) ≠ 0 :=
          (map_ne_zero (algebraMap ℝ 𝕜)).mpr (hd_pos i).ne'
        simp [inv_mul_cancel₀ hne]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul']
  let M : Matrix ι ι 𝕜 := D * B * D
  have hM : M.PosSemidef := by
    simpa only [M, hD_herm.eq] using hB.mul_mul_conjTranspose_same D
  have hBM : B = C * M * C := by
    calc
      B = 1 * B * 1 := by simp
      _ = (C * D) * B * (D * C) := by rw [hCD, hDC]
      _ = C * M * C := by simp only [M, Matrix.mul_assoc]
  have hAB : A + B = C * (1 + M) * C := by
    rw [hBM, ← hCC, mul_add, add_mul, Matrix.mul_one]
  have hA_im : RCLike.im A.det = 0 := by
    rw [← hA'.isHermitian.ofReal_re_det, RCLike.ofReal_im]
  have hdetB_re : RCLike.re B.det = RCLike.re A.det * RCLike.re M.det := by
    have hdetB : B.det = A.det * M.det := by
      rw [hBM, ← hCC]; simp only [Matrix.det_mul]; ring
    rw [hdetB, RCLike.mul_re, hA_im, zero_mul, sub_zero]
  have hdetAB_re : RCLike.re (A + B).det = RCLike.re A.det * RCLike.re (1 + M).det := by
    have hdetAB : (A + B).det = A.det * (1 + M).det := by
      rw [hAB, ← hCC]; simp only [Matrix.det_mul]; ring
    rw [hdetAB, RCLike.mul_re, hA_im, zero_mul, sub_zero]
  have hdetA_pos : 0 < RCLike.re A.det := by
    rw [hA'.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hA'.eigenvalues_pos i
  rw [hdetB_re, hdetAB_re,
    Real.mul_rpow hdetA_pos.le hM.re_det_nonneg,
    Real.mul_rpow hdetA_pos.le (Matrix.PosSemidef.one.add hM).re_det_nonneg,
    ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (one_add_re_det_rpow_le hM)
    (Real.rpow_nonneg hdetA_pos.le _)

/-- **Minkowski's determinant inequality** on `Fin n` over `𝕜` (`[RCLike 𝕜]`): for `0 < n` and
positive-semidefinite matrices `A, B : Matrix (Fin n) (Fin n) 𝕜`,
`(RCLike.re A.det) ^ ((1 : ℝ) / n) + (RCLike.re B.det) ^ ((1 : ℝ) / n) ≤`
`(RCLike.re (A + B).det) ^ ((1 : ℝ) / n)`. -/
theorem PosSemidef.rpow_det_add_ge {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (RCLike.re A.det) ^ ((1 : ℝ) / n) + (RCLike.re B.det) ^ ((1 : ℝ) / n) ≤
      (RCLike.re (A + B).det) ^ ((1 : ℝ) / n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [one_div, Fintype.card_fin] using hA.re_det_rpow_add_ge hB

end MonotonicityAndMinkowski

/-! ### Fan's Determinant Lower Bound for Partial Isometries -/

section FanLowerBound

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma isHermitian_re_det_eq_prod_eigenvalues₀ {m : ℕ} {C : Matrix (Fin m) (Fin m) 𝕜}
    (hC : C.IsHermitian) :
    RCLike.re C.det = ∏ i : Fin (Fintype.card (Fin m)), hC.eigenvalues₀ i := by
  rw [hC.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl

/-- **Ky Fan's determinant lower bound** for partial isometries: for a positive-semidefinite
matrix `B : Matrix (Fin n) (Fin n) 𝕜`, `k ≤ n`, and any matrix `U : Matrix (Fin n) (Fin k) 𝕜`
with orthonormal columns (`Uᴴ * U = 1`), the determinant of the compression `Uᴴ * B * U` is at
least the product of the `k` smallest eigenvalues of `B`. -/
theorem PosSemidef.prod_rev_eigenvalues₀_le_det_conjTranspose_mul_mul
    {n k : ℕ} {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosSemidef) (hk : k ≤ n)
    {U : Matrix (Fin n) (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    ∏ t : Fin k, hB.isHermitian.eigenvalues₀
      (Fin.rev (Fin.castLE (by simpa using hk : k ≤ Fintype.card (Fin n)) t)) ≤
      RCLike.re (Uᴴ * B * U).det := by
  have hinter : Interlaces (isHermitian_conjTranspose_mul_mul U hB.isHermitian) hB.isHermitian :=
    Interlaces.conjTranspose_mul_mul hB.isHermitian hU
  let hC := isHermitian_conjTranspose_mul_mul U hB.isHermitian
  have hterm : ∀ t : Fin k,
      hB.isHermitian.eigenvalues₀
        (Fin.rev (Fin.castLE (by simpa using hk : k ≤ Fintype.card (Fin n)) t)) ≤
        hC.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm t) := by
    intro t
    have h1 := hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm t)
    rw [IsHermitian.eigenvaluesInc_def] at h1
    refine (le_of_eq (congrArg hB.isHermitian.eigenvalues₀ (Fin.ext ?_))).trans h1
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_cast]
  have hprod :
      ∏ t : Fin k, hB.isHermitian.eigenvalues₀
        (Fin.rev (Fin.castLE (by simpa using hk : k ≤ Fintype.card (Fin n)) t)) ≤
        ∏ t : Fin k, hC.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm t) :=
    finset_prod_le_prod_nonneg Finset.univ
      (fun t _ ↦ hB.eigenvalues₀_nonneg _) (fun t _ ↦ hterm t)
  refine hprod.trans_eq ?_
  rw [isHermitian_re_det_eq_prod_eigenvalues₀ hC]
  let e : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    (finCongr (Fintype.card_fin k)).symm.trans Fin.revPerm
  refine Fintype.prod_equiv e _ _ fun t ↦ ?_
  simp [e, IsHermitian.eigenvaluesInc_def]

end FanLowerBound

/-! ### Orthonormal Frame Matrices and the Amir-Moéz–Hoffman Multiplicative Minimax Theorem -/

section OrthonormalFrame

/-- The `n × k` matrix whose `t`-th column is the coordinate vector of `x t` in
`EuclideanSpace 𝕜 (Fin n)`. -/
def orthonormalFrameMatrix {𝕜 : Type*} {n k : ℕ} (x : Fin k → EuclideanSpace 𝕜 (Fin n)) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  Matrix.of fun i t ↦ x t i

/-- Definitional expansion of `Matrix.orthonormalFrameMatrix`. -/
theorem orthonormalFrameMatrix_def {𝕜 : Type*} {n k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin n)) :
    orthonormalFrameMatrix x = Matrix.of fun i t ↦ x t i := by rfl

/-- Entrywise evaluation of `Matrix.orthonormalFrameMatrix`. -/
@[simp, grind =]
theorem orthonormalFrameMatrix_apply {𝕜 : Type*} {n k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin n)) (i : Fin n) (t : Fin k) :
    orthonormalFrameMatrix x i t = x t i := by rfl

end OrthonormalFrame

section MultiplicativeMinimax

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma conjTranspose_orthonormalFrameMatrix_mul_self_apply {n k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin n)) (s t : Fin k) :
    ((orthonormalFrameMatrix x)ᴴ * orthonormalFrameMatrix x) s t = ⟪x s, x t⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orthonormalFrameMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- A family `x : Fin k → EuclideanSpace 𝕜 (Fin n)` is orthonormal if and only if its frame matrix
`U = orthonormalFrameMatrix x` satisfies `Uᴴ * U = 1`. -/
theorem orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self {n k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin n)) :
    Orthonormal 𝕜 x ↔ (orthonormalFrameMatrix x)ᴴ * orthonormalFrameMatrix x = 1 := by
  rw [orthonormal_iff_ite]
  refine ⟨fun h ↦ Matrix.ext fun s t ↦ ?_, fun h s t ↦ ?_⟩
  · rw [conjTranspose_orthonormalFrameMatrix_mul_self_apply, Matrix.one_apply, h s t]
  · have hst := congrFun (congrFun h s) t
    rwa [conjTranspose_orthonormalFrameMatrix_mul_self_apply, Matrix.one_apply] at hst

private lemma conjTranspose_orthonormalFrameMatrix_mul_mul_apply {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (x : Fin k → EuclideanSpace 𝕜 (Fin n)) (s t : Fin k) :
    ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x) s t =
      ⟪x s, A.toEuclideanLin (x t)⟫_𝕜 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orthonormalFrameMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    toEuclideanLin, toLpLin_apply, mulVec, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma toEuclideanLin_orthonormalFrameMatrix_apply {n k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin n)) (w : EuclideanSpace 𝕜 (Fin k)) :
    (orthonormalFrameMatrix x).toEuclideanLin w = ∑ t : Fin k, w t • x t := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, orthonormalFrameMatrix_apply,
    PiLp.toLp_apply]
  change ∑ t ∈ (Finset.univ : Finset (Fin k)), (x t).ofLp i * w.ofLp t =
    (∑ t ∈ (Finset.univ : Finset (Fin k)), w.ofLp t • x t).ofLp i
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_comm, ih]

private noncomputable def frameLinearIsometry {n k : ℕ}
    {x : Fin k → EuclideanSpace 𝕜 (Fin n)} (hx : Orthonormal 𝕜 x) :
    EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  LinearMap.isometryOfInner (orthonormalFrameMatrix x).toEuclideanLin fun u v ↦ by
    have hU : (orthonormalFrameMatrix x)ᴴ * orthonormalFrameMatrix x = 1 :=
      (orthonormal_iff_conjTranspose_orthonormalFrameMatrix_mul_self x).mp hx
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪u, ((orthonormalFrameMatrix x)ᴴ.toEuclideanLin ∘ₗ
      (orthonormalFrameMatrix x).toEuclideanLin) v⟫_𝕜 = ⟪u, v⟫_𝕜
    simp only [toEuclideanLin, ← toLpLin_mul_same, hU, toLpLin_one, LinearMap.id_apply]

private lemma strictMono_id_le {k n : ℕ} (I : Fin k ↪o Fin n) (t : Fin k) : t.val ≤ (I t).val := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ := Fin.lt_def.mpr (Nat.lt_succ_self m)
    have hI : (I ⟨m, by omega⟩).val < (I ⟨m + 1, hm⟩).val := I.strictMono hlt
    have hm_le := ih (by omega)
    dsimp only at hI hm_le ⊢
    omega

private lemma finrank_comap_ge_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H W₀ : Submodule 𝕜 E} {n j : ℕ} (hn : Module.finrank 𝕜 E = n)
    (hH : Module.finrank 𝕜 H = n - 1) (hj : j < n - 1) (hW : n - j ≤ Module.finrank 𝕜 W₀) :
    (n - 1) - j ≤ Module.finrank 𝕜 (W₀.comap H.subtype) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ H
  have hsup : Module.finrank 𝕜 ((W₀ ⊔ H : Submodule 𝕜 E)) ≤ n :=
    hn ▸ Submodule.finrank_le (W₀ ⊔ H : Submodule 𝕜 E)
  have hinf : Module.finrank 𝕜 ((W₀ ⊓ H : Submodule 𝕜 E)) =
      Module.finrank 𝕜 (W₀.comap H.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq H (W₀.comap H.subtype),
      Submodule.map_comap_eq, H.range_subtype, inf_comm]
  omega

private lemma finrank_comap_le_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H W₁ W₂ : Submodule 𝕜 E} (hWle : W₂ ≤ W₁)
    (hW : Module.finrank 𝕜 W₁ ≤ Module.finrank 𝕜 W₂ + 1) :
    Module.finrank 𝕜 (W₁.comap H.subtype) ≤ Module.finrank 𝕜 (W₂.comap H.subtype) + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₂ (W₁ ⊓ H)
  have hsup : Module.finrank 𝕜 ↥(W₂ ⊔ (W₁ ⊓ H)) ≤ Module.finrank 𝕜 W₁ :=
    Submodule.finrank_mono (sup_le hWle inf_le_left)
  have hinf2 : (W₂ ⊓ (W₁ ⊓ H) : Submodule 𝕜 E) = W₂ ⊓ H := by
    rw [← inf_assoc, inf_of_le_left hWle]
  rw [hinf2] at hmod
  have hc1 : Module.finrank 𝕜 ↥(W₁ ⊓ H) = Module.finrank 𝕜 (W₁.comap H.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq H (W₁.comap H.subtype),
      Submodule.map_comap_eq, H.range_subtype, inf_comm]
  have hc2 : Module.finrank 𝕜 ↥(W₂ ⊓ H) = Module.finrank 𝕜 (W₂.comap H.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq H (W₂.comap H.subtype),
      Submodule.map_comap_eq, H.range_subtype, inf_comm]
  omega

private lemma exists_orthonormal_mem_subspace_finrank_inf_ge :
    ∀ {k n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [FiniteDimensional 𝕜 E], Module.finrank 𝕜 E = n →
      ∀ (I : Fin k ↪o Fin n) (S : Fin k → Submodule 𝕜 E), Monotone S →
      (∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).val + 1) →
      ∀ (W : Fin n → Submodule 𝕜 E), Antitone W →
      (∀ j : Fin n, n - j.val ≤ Module.finrank 𝕜 (W j)) →
      (∀ j : Fin n, (hj : j.val + 1 < n) →
        Module.finrank 𝕜 (W j) ≤ Module.finrank 𝕜 (W ⟨j.val + 1, hj⟩) + 1) →
    ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ t : Fin k, x t ∈ S t) ∧
      ∀ t : Fin k,
        k - t.val ≤ Module.finrank 𝕜 ((Submodule.span 𝕜 (Set.range x) ⊓ W (I t) : Submodule 𝕜 E))
  | 0, n, E, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
  | k + 1, n, E, _, _, _, hn, I, S, hSmono, hSdim, W, hWmono, hWdim, hWstep => by
    classical
    let klast : Fin (k + 1) := Fin.last k
    have hIlast_lt : (I klast).val < n := (I klast).isLt
    have hn_pos : 1 ≤ n := by omega
    have hSW_inf : S klast ⊓ W (I klast) ≠ ⊥ := by
      refine Submodule.inf_ne_bot_of_finrank_lt ?_
      have hWlast := hWdim (I klast)
      rw [hn, hSdim klast]
      omega
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSW_inf
    obtain ⟨hz₀S, hz₀W⟩ := Submodule.mem_inf.mp hz₀
    have hnz₀ : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀_ne
    let z : E := ((‖z₀‖⁻¹ : ℝ) : 𝕜) • z₀
    have hnz : ‖z‖ = 1 := by
      simp only [z, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hnz₀]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnz]; exact one_ne_zero)
    have hzS_last : z ∈ S klast := (S klast).smul_mem _ hz₀S
    have hzW_all : ∀ t : Fin (k + 1), z ∈ W (I t) := fun t ↦
      hWmono (I.monotone (Fin.le_last t)) ((W (I klast)).smul_mem _ hz₀W)
    let Fz : Finset (Fin (k + 1)) := Finset.univ.filter fun t ↦ z ∈ S t
    have hFz_ne : Fz.Nonempty := ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS_last⟩⟩
    let r : Fin (k + 1) := Fz.min' hFz_ne
    have hzSr : z ∈ S r := (Finset.mem_filter.mp (Finset.min'_mem Fz hFz_ne)).2
    have hzS_lt : ∀ t : Fin (k + 1), t < r → z ∉ S t := by
      intro t htr hzt
      have hle : r ≤ t := Finset.min'_le Fz t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt⟩)
      exact not_lt_of_ge hle htr
    have hzS_ge : ∀ t : Fin (k + 1), r ≤ t → z ∈ S t := fun t hrt ↦ hSmono hrt hzSr
    let H : Submodule 𝕜 E := (Submodule.span 𝕜 ({z} : Set E))ᗮ
    have hHdim : Module.finrank 𝕜 H = n - 1 := by
      have hspanz : Module.finrank 𝕜 (Submodule.span 𝕜 ({z} : Set E)) = 1 :=
        finrank_span_singleton hz_ne
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span 𝕜 ({z} : Set E))
      rw [hspanz, hn] at hsum
      change 1 + Module.finrank 𝕜 H = n at hsum
      omega
    let φ : Fin k ↪o Fin (k + 1) := Fin.succAboveOrderEmb r
    have hφ_lt : ∀ s : Fin k, s.val < r.val → φ s = s.castSucc := by
      intro s hsr
      apply Fin.ext
      simp only [φ, Fin.succAboveOrderEmb_apply, Fin.succAbove]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.lt_def.mpr hsr) h), Fin.val_castSucc]
    have hφ_ge : ∀ s : Fin k, r.val ≤ s.val → φ s = s.succ := by
      intro s hsr
      apply Fin.ext
      simp only [φ, Fin.succAboveOrderEmb_apply, Fin.succAbove]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (Fin.le_def.mpr hsr))), Fin.val_succ]
    have hI_val_bounds : ∀ s : Fin k,
        (s.val < r.val → (I (φ s)).val < n - 1) ∧
          (r.val ≤ s.val → 1 ≤ (I (φ s)).val ∧ (I (φ s)).val - 1 < n - 1) := by
      intro s
      refine ⟨fun hsr ↦ ?_, fun hsr ↦ ?_⟩
      · have hlt : φ s < r := by rw [hφ_lt s hsr, Fin.lt_def]; exact hsr
        have h1 : (I (φ s)).val < (I r).val := I.strictMono hlt
        have h2 : (I r).val ≤ (I klast).val := I.monotone (Fin.le_last r)
        omega
      · have h1 : (φ s).val ≤ (I (φ s)).val := strictMono_id_le I (φ s)
        have h2 : (I (φ s)).val ≤ (I klast).val := I.monotone (Fin.le_last (φ s))
        rw [hφ_ge s hsr] at h1 h2 ⊢
        have h1' : s.val + 1 ≤ (I s.succ).val := by simpa [Fin.val_succ] using h1
        have hs_lt : s.val < k := s.isLt
        have hr_le : r.val ≤ k := Nat.le_of_lt_succ (Fin.is_lt r)
        omega
    let I' : Fin k ↪o Fin (n - 1) :=
      OrderEmbedding.ofStrictMono
        (fun s ↦ if hsr : s.val < r.val
          then ⟨(I (φ s)).val, (hI_val_bounds s).1 hsr⟩
          else ⟨(I (φ s)).val - 1, ((hI_val_bounds s).2 (le_of_not_gt hsr)).2⟩)
        (by
          intro s₁ s₂ hs
          have hs_val : s₁.val < s₂.val := Fin.lt_def.mp hs
          by_cases h1 : s₁.val < r.val <;> by_cases h2 : s₂.val < r.val
          · simp only [Fin.lt_def, h1, h2, ↓reduceDIte]
            exact I.strictMono (φ.strictMono hs)
          · have h2' : r.val ≤ s₂.val := le_of_not_gt h2
            simp only [Fin.lt_def, h1, h2, ↓reduceDIte]
            have hlt1 : φ s₁ < r := by rw [hφ_lt s₁ h1, Fin.lt_def]; exact h1
            have hlt2 : r < φ s₂ := by
              rw [hφ_ge s₂ h2', Fin.lt_def]; simp; omega
            have hi1 : (I (φ s₁)).val < (I r).val := I.strictMono hlt1
            have hi2 : (I r).val < (I (φ s₂)).val := I.strictMono hlt2
            omega
          · omega
          · have h1' : r.val ≤ s₁.val := le_of_not_gt h1
            have h2' : r.val ≤ s₂.val := le_of_not_gt h2
            simp only [Fin.lt_def, h1, h2, ↓reduceDIte]
            have hlt : (I (φ s₁)).val < (I (φ s₂)).val := I.strictMono (φ.strictMono hs)
            have hpos := ((hI_val_bounds s₁).2 h1').1
            omega)
    have hI'_eq_lt : ∀ s : Fin k, s.val < r.val → (I' s).val = (I (φ s)).val := fun s hsr ↦ by
      have h : I' s = ⟨(I (φ s)).val, (hI_val_bounds s).1 hsr⟩ :=
        dite_eq_left_of_eq_true (eq_true hsr)
      exact congrArg Fin.val h
    have hI'_eq_ge : ∀ s : Fin k, r.val ≤ s.val → (I' s).val = (I (φ s)).val - 1 := fun s hsr ↦ by
      have h : I' s = ⟨(I (φ s)).val - 1, ((hI_val_bounds s).2 hsr).2⟩ :=
        dite_eq_right_of_eq_false (eq_false (not_lt_of_ge hsr))
      exact congrArg Fin.val h
    let projH : E →ₗ[𝕜] H :=
      { toFun := fun v ↦ ⟨v - ⟪z, v⟫_𝕜 • z, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          have hzz : ⟪z, z⟫_𝕜 = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hnz]; simp
          rw [inner_sub_left, inner_smul_left, inner_conj_symm, hzz]
          simp⟩
        map_add' := fun u v ↦ by
          apply Subtype.ext
          simp only [Submodule.coe_add, inner_add_right, add_smul]
          abel
        map_smul' := fun c v ↦ by
          apply Subtype.ext
          simp only [Submodule.coe_smul, RingHom.id_apply, inner_smul_right, mul_smul, smul_sub] }
    have hprojH_z : projH z = 0 := by
      apply Subtype.ext
      have hzz : ⟪z, z⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hnz]; simp
      change z - ⟪z, z⟫_𝕜 • z = 0
      rw [hzz]
      simp
    have hprojH_eq_zero_iff : ∀ v : E, projH v = 0 ↔ v ∈ Submodule.span 𝕜 ({z} : Set E) := by
      intro v
      rw [Submodule.mem_span_singleton]
      refine ⟨fun h ↦ ⟨⟪z, v⟫_𝕜, ?_⟩, ?_⟩
      · have h0 : v - ⟪z, v⟫_𝕜 • z = 0 := congrArg Subtype.val h
        exact (sub_eq_zero.mp h0).symm
      · rintro ⟨c, rfl⟩
        rw [map_smul, hprojH_z, smul_zero]
    let S' : Fin k → Submodule 𝕜 H := fun s ↦ (S (φ s)).map projH
    have hS'mono : Monotone S' := fun s₁ s₂ hs ↦ Submodule.map_mono (hSmono (φ.monotone hs))
    have hS'dim : ∀ s : Fin k, Module.finrank 𝕜 (S' s) = (I' s).val + 1 := by
      intro s
      let fs : S (φ s) →ₗ[𝕜] H := projH.comp (S (φ s)).subtype
      have hrange : LinearMap.range fs = S' s := by
        ext u; simp [fs, S', Submodule.mem_map]
      have hrk := LinearMap.finrank_range_add_finrank_ker fs
      rw [hrange] at hrk
      by_cases hsr : s.val < r.val
      · have hker : LinearMap.ker fs = ⊥ := by
          rw [eq_bot_iff]
          intro u hu
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
            hprojH_eq_zero_iff, Submodule.mem_span_singleton] at hu
          obtain ⟨c, hc⟩ := hu
          by_cases hc0 : c = 0
          · apply Subtype.ext; simp [← hc, hc0]
          · exfalso
            have hz_mem : z ∈ S (φ s) := by
              have h1 := (S (φ s)).smul_mem c⁻¹ u.property
              rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
              exact h1
            exact hzS_lt (φ s) (by rw [hφ_lt s hsr, Fin.lt_def]; exact hsr) hz_mem
        rw [hker, finrank_bot, add_zero, hSdim (φ s), ← hI'_eq_lt s hsr] at hrk
        exact hrk
      · have hsr' : r.val ≤ s.val := le_of_not_gt hsr
        have hz_mem : z ∈ S (φ s) :=
          hzS_ge (φ s) (by rw [hφ_ge s hsr', Fin.le_def]; simp; omega)
        have hker : LinearMap.ker fs = Submodule.span 𝕜 ({(⟨z, hz_mem⟩ : S (φ s))} : Set _) := by
          ext u
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
            hprojH_eq_zero_iff, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
          refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩⟩
        have hker_dim : Module.finrank 𝕜 (LinearMap.ker fs) = 1 := by
          rw [hker]
          exact finrank_span_singleton (fun h ↦ hz_ne (congrArg Subtype.val h))
        rw [hker_dim, hSdim (φ s)] at hrk
        have hI' := hI'_eq_ge s hsr'
        have hpos := ((hI_val_bounds s).2 hsr').1
        omega
    let W' : Fin (n - 1) → Submodule 𝕜 H := fun j ↦ (W ⟨j.val, by omega⟩).comap H.subtype
    have hW'mono : Antitone W' := fun j₁ j₂ hj ↦
      Submodule.comap_mono (hWmono (Fin.le_def.mpr hj))
    have hW'dim : ∀ j : Fin (n - 1), (n - 1) - j.val ≤ Module.finrank 𝕜 (W' j) := fun j ↦ by
      have hWj := hWdim ⟨j.val, by omega⟩
      dsimp only at hWj
      exact finrank_comap_ge_sub_one hn hHdim j.isLt hWj
    have hW'step : ∀ j : Fin (n - 1), (hj : j.val + 1 < n - 1) →
        Module.finrank 𝕜 (W' j) ≤ Module.finrank 𝕜 (W' ⟨j.val + 1, hj⟩) + 1 := by
      intro j hj
      have h3 := hWstep ⟨j.val, by omega⟩ (by dsimp only; omega)
      have hle : W ⟨(⟨j.val, by omega⟩ : Fin n).val + 1, by dsimp only; omega⟩ ≤
          W ⟨j.val, by omega⟩ :=
        hWmono (Fin.le_def.mpr (by dsimp only; omega))
      exact finrank_comap_le_sub_one hle h3
    obtain ⟨y, hy_orth, hyS', hyW'⟩ :=
      exists_orthonormal_mem_subspace_finrank_inf_ge
        hHdim I' S' hS'mono hS'dim W' hW'mono hW'dim hW'step
    have hw_ex : ∀ s : Fin k, ∃ w : E, w ∈ S (φ s) ∧ projH w = y s := by
      intro s
      obtain ⟨w, hwS, hwy⟩ := Submodule.mem_map.mp (hyS' s)
      exact ⟨w, hwS, hwy⟩
    choose w hwS hwy using hw_ex
    let x' : Fin (k + 1) → E := Fin.insertNth r z w
    have hx'S : ∀ t : Fin (k + 1), x' t ∈ S t := by
      intro t
      by_cases htr : t = r
      · subst htr; simp [x', hzSr]
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htr
        have hxs : x' (φ s) = w s := by simp [x', φ]
        change x' (φ s) ∈ S (φ s)
        rw [hxs]
        exact hwS s
    have hx'_li : LinearIndependent 𝕜 x' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hproj := congrArg projH hc
      rw [map_sum, map_zero] at hproj
      simp only [map_smul] at hproj
      have hsum_y : ∑ s : Fin k, c (φ s) • y s = 0 := by
        have hsplit := Fin.sum_univ_succAbove (fun t ↦ c t • projH (x' t)) r
        rw [hproj] at hsplit
        have hr_term : projH (x' r) = 0 := by simp [x', hprojH_z]
        rw [hr_term, smul_zero, zero_add] at hsplit
        change 0 = ∑ s : Fin k, c (φ s) • projH (x' (φ s)) at hsplit
        refine Eq.trans ?_ hsplit.symm
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hxs : x' (φ s) = w s := by simp [x', φ]
        rw [hxs, hwy s]
      have hc_phi : ∀ s : Fin k, c (φ s) = 0 :=
        (Fintype.linearIndependent_iff.mp hy_orth.linearIndependent) _ hsum_y
      have hsplit0 := Fin.sum_univ_succAbove (fun t ↦ c t • x' t) r
      rw [hc] at hsplit0
      change 0 = c r • x' r + ∑ s : Fin k, c (φ s) • x' (φ s) at hsplit0
      have hrest0 : ∑ s : Fin k, c (φ s) • x' (φ s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by simp [hc_phi s]
      rw [hrest0, add_zero] at hsplit0
      have hxr : x' r = z := by simp [x']
      rw [hxr] at hsplit0
      have hcr : c r = 0 := (smul_eq_zero.mp hsplit0.symm).resolve_right hz_ne
      intro t
      by_cases htr : t = r
      · subst htr; exact hcr
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htr
        exact hc_phi s
    let x : Fin (k + 1) → E := InnerProductSpace.gramSchmidtNormed 𝕜 x'
    have hx_orth : Orthonormal 𝕜 x := InnerProductSpace.gramSchmidtNormed_orthonormal hx'_li
    have hxS : ∀ t : Fin (k + 1), x t ∈ S t := by
      intro t
      have hmem := InnerProductSpace.gramSchmidt_mem_span (𝕜 := 𝕜) x' (le_refl t)
      have hspan_le : Submodule.span 𝕜 (x' '' Set.Iic t) ≤ S t := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact hSmono hj (hx'S j)
      have hnormed : x t =
          (‖InnerProductSpace.gramSchmidt 𝕜 x' t‖ : 𝕜)⁻¹ •
            InnerProductSpace.gramSchmidt 𝕜 x' t := rfl
      rw [hnormed]
      exact (S t).smul_mem _ (hspan_le hmem)
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range x)
    have hV_eq_x' : V = Submodule.span 𝕜 (Set.range x') := by
      have hgs_eq : Submodule.span 𝕜 (Set.range (InnerProductSpace.gramSchmidt 𝕜 x')) =
          Submodule.span 𝕜 (Set.range x') := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨t, rfl⟩
          exact Submodule.span_mono (Set.image_subset_range _ _)
            (InnerProductSpace.gramSchmidt_mem_span (𝕜 := 𝕜) x' (le_refl t))
        · rw [Submodule.span_le]
          rintro _ ⟨t, rfl⟩
          rw [InnerProductSpace.gramSchmidt_def' (𝕜 := 𝕜) x' t]
          refine Submodule.add_mem _ (Submodule.subset_span ⟨t, rfl⟩) ?_
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          have hproj_mem := Submodule.starProjection_apply_mem
            (𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 x' j) (x' t)
          have hspan_le : (𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 x' j) ≤
              Submodule.span 𝕜 (Set.range (InnerProductSpace.gramSchmidt 𝕜 x')) :=
            (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨j, rfl⟩)
          exact hspan_le hproj_mem
      rw [← hgs_eq]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        have hne := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := 𝕜) t hx'_li
        have hn_ne : (‖InnerProductSpace.gramSchmidt 𝕜 x' t‖ : 𝕜) ≠ 0 :=
          (map_ne_zero (algebraMap ℝ 𝕜)).mpr (norm_ne_zero_iff.mpr hne)
        have hnormed : x t =
            (‖InnerProductSpace.gramSchmidt 𝕜 x' t‖ : 𝕜)⁻¹ •
              InnerProductSpace.gramSchmidt 𝕜 x' t := rfl
        have heq : InnerProductSpace.gramSchmidt 𝕜 x' t =
            (‖InnerProductSpace.gramSchmidt 𝕜 x' t‖ : 𝕜) • x t := by
          rw [hnormed, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    let Vy : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (fun s : Fin k ↦ (y s : E)))
    have hV_eq_sup : V = Vy ⊔ Submodule.span 𝕜 ({z} : Set E) := by
      rw [hV_eq_x']
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        by_cases htr : t = r
        · subst htr
          have hxr : x' r = z := by simp [x']
          rw [hxr]
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htr
          have hxs : x' (φ s) = w s := by simp [x', φ]
          change x' (φ s) ∈ Vy ⊔ Submodule.span 𝕜 ({z} : Set E)
          rw [hxs]
          have hw_decomp : w s = (y s : E) + ⟪z, w s⟫_𝕜 • z := by
            have h0 : (projH (w s) : E) = (y s : E) := congrArg Subtype.val (hwy s)
            simp only [projH, LinearMap.coe_mk, AddHom.coe_mk] at h0
            rw [← h0, sub_add_cancel]
          rw [hw_decomp]
          exact Submodule.add_mem_sup (Submodule.subset_span ⟨s, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
      · refine sup_le ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨s, rfl⟩
          dsimp only
          have hys_decomp : (y s : E) = x' (φ s) - ⟪z, w s⟫_𝕜 • x' r := by
            have hxs : x' (φ s) = w s := by simp [x', φ]
            have hxr : x' r = z := by simp [x']
            have h0 : (projH (w s) : E) = (y s : E) := congrArg Subtype.val (hwy s)
            simp only [projH, LinearMap.coe_mk, AddHom.coe_mk] at h0
            rw [hxs, hxr, ← h0]
          rw [hys_decomp]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨φ s, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
        · rw [Submodule.span_singleton_le_iff_mem]
          have hxr : x' r = z := by simp [x']
          rw [← hxr]
          exact Submodule.subset_span ⟨r, rfl⟩
    have hVy_le_H : Vy ≤ H := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      exact (y s).property
    have hlift_dim : ∀ j : Fin (n - 1),
        Module.finrank 𝕜
          (((Submodule.span 𝕜 (Set.range y) : Submodule 𝕜 H) ⊓ W' j : Submodule 𝕜 H)) ≤
          Module.finrank 𝕜 ((Vy ⊓ W ⟨j.val, by omega⟩ : Submodule 𝕜 E)) := by
      intro j
      have hmap_eq : (Submodule.span 𝕜 (Set.range y) : Submodule 𝕜 H).map H.subtype = Vy := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      have hle :
          (((Submodule.span 𝕜 (Set.range y) : Submodule 𝕜 H) ⊓ W' j).map H.subtype) ≤
            Vy ⊓ W ⟨j.val, by omega⟩ := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
        refine Submodule.mem_inf.mpr ⟨?_, hu2⟩
        rw [← hmap_eq]
        exact Submodule.mem_map_of_mem hu1
      rw [← Submodule.finrank_map_subtype_eq H
        ((Submodule.span 𝕜 (Set.range y) : Submodule 𝕜 H) ⊓ W' j)]
      exact Submodule.finrank_mono hle
    have hadd_z_dim : ∀ (U : Submodule 𝕜 E),
        z ∈ U →
        Module.finrank 𝕜 ((Vy ⊓ U : Submodule 𝕜 E)) + 1 ≤
          Module.finrank 𝕜 ((V ⊓ U : Submodule 𝕜 E)) := by
      intro U hzU
      have hle : (Vy ⊓ U : Submodule 𝕜 E) ⊔ Submodule.span 𝕜 ({z} : Set E) ≤
          (V ⊓ U : Submodule 𝕜 E) := by
        refine sup_le ?_ ?_
        · exact inf_le_inf_right U (hV_eq_sup ▸ le_sup_left)
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.mem_inf.mpr ⟨hV_eq_sup ▸ Submodule.mem_sup_right
            (Submodule.mem_span_singleton_self z), hzU⟩
      have hdisj : Disjoint (Vy ⊓ U : Submodule 𝕜 E) (Submodule.span 𝕜 ({z} : Set E)) := by
        rw [Submodule.disjoint_def]
        intro u hu1 hu2
        have hu1' : u ∈ Vy ∧ u ∈ U := Submodule.mem_inf.mp hu1
        have huH : u ∈ (Submodule.span 𝕜 ({z} : Set E))ᗮ := hVy_le_H hu1'.1
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
        have hcz : ⟪c • z, z⟫_𝕜 = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp huH
        have hzz : ⟪z, z⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hnz]; simp
        rw [inner_smul_left, hzz, mul_one, starRingEnd_apply, star_eq_zero] at hcz
        simp [hcz]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (Vy ⊓ U : Submodule 𝕜 E) (Submodule.span 𝕜 ({z} : Set E))
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hz_ne] at hsum
      calc
        Module.finrank 𝕜 ((Vy ⊓ U : Submodule 𝕜 E)) + 1
            = Module.finrank 𝕜
                (((Vy ⊓ U : Submodule 𝕜 E) ⊔ Submodule.span 𝕜 ({z} : Set E) : Submodule 𝕜 E)) :=
              hsum.symm
        _ ≤ Module.finrank 𝕜 ((V ⊓ U : Submodule 𝕜 E)) := Submodule.finrank_mono hle
    refine ⟨x, hx_orth, hxS, fun t ↦ ?_⟩
    change k + 1 - t.val ≤ Module.finrank 𝕜 ((V ⊓ W (I t) : Submodule 𝕜 E))
    by_cases htr : t = r
    · subst htr
      by_cases hrk : r.val < k
      · let r' : Fin k := ⟨r.val, hrk⟩
        have hIr_le : (I r).val ≤ (I' r').val := by
          rw [hI'_eq_ge r' (le_refl r.val)]
          have hφr' : φ r' = r'.succ := hφ_ge r' (le_refl r.val)
          have hlt : r < φ r' := by
            rw [hφr', Fin.lt_def]; simp [r']
          have hi := I.strictMono hlt
          omega
        have hW_le : W ⟨(I' r').val, by omega⟩ ≤ W (I r) :=
          hWmono (Fin.le_def.mpr hIr_le)
        have h1 : k - r.val ≤
            Module.finrank 𝕜 ((Submodule.span 𝕜 (Set.range y) ⊓ W' (I' r') : Submodule 𝕜 H)) :=
          hyW' r'
        have h2 := hlift_dim (I' r')
        have h3 : Module.finrank 𝕜 ((Vy ⊓ W ⟨(I' r').val, by omega⟩ : Submodule 𝕜 E)) ≤
            Module.finrank 𝕜 ((Vy ⊓ W (I r) : Submodule 𝕜 E)) :=
          Submodule.finrank_mono (inf_le_inf_left Vy hW_le)
        have h4 := hadd_z_dim (W (I r)) (hzW_all r)
        omega
      · have hrk' : r.val = k := by have := r.isLt; omega
        have h4 := hadd_z_dim (W (I r)) (hzW_all r)
        omega
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq htr
      change k + 1 - (φ s).val ≤
        Module.finrank 𝕜 ((V ⊓ W (I (φ s)) : Submodule 𝕜 E))
      by_cases hsr : s.val < r.val
      · have hφs : φ s = s.castSucc := hφ_lt s hsr
        have hIs : (⟨(I' s).val, by omega⟩ : Fin n) = I (φ s) := by
          apply Fin.ext; exact hI'_eq_lt s hsr
        have h1 : k - s.val ≤
            Module.finrank 𝕜 ((Submodule.span 𝕜 (Set.range y) ⊓ W' (I' s) : Submodule 𝕜 H)) :=
          hyW' s
        have h2 := hlift_dim (I' s)
        rw [hIs] at h2
        have h4 := hadd_z_dim (W (I (φ s))) (hzW_all (φ s))
        have hval : (φ s).val = s.val := by rw [hφs, Fin.val_castSucc]
        rw [hval]
        omega
      · have hsr' : r.val ≤ s.val := le_of_not_gt hsr
        have hφs : φ s = s.succ := hφ_ge s hsr'
        have hI's : (I' s).val = (I (φ s)).val - 1 := hI'_eq_ge s hsr'
        have hpos : 1 ≤ (I (φ s)).val := ((hI_val_bounds s).2 hsr').1
        have hW_le : W (I (φ s)) ≤ W ⟨(I' s).val, by omega⟩ :=
          hWmono (Fin.le_def.mpr (by simp only [hI's]; omega))
        have hI_succ : (⟨(I' s).val + 1, by omega⟩ : Fin n) = I (φ s) := by
          apply Fin.ext; simp only [hI's]; omega
        have hstep_W := hWstep ⟨(I' s).val, by omega⟩ (by dsimp only; omega)
        rw [hI_succ] at hstep_W
        have hdrop :
            Module.finrank 𝕜 ((Vy ⊓ W ⟨(I' s).val, by omega⟩ : Submodule 𝕜 E)) ≤
              Module.finrank 𝕜 ((Vy ⊓ W (I (φ s)) : Submodule 𝕜 E)) + 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq
            (Vy ⊓ W ⟨(I' s).val, by omega⟩ : Submodule 𝕜 E) (W (I (φ s)))
          have hinf_eq :
              ((Vy ⊓ W ⟨(I' s).val, by omega⟩ : Submodule 𝕜 E) ⊓ W (I (φ s))) =
                (Vy ⊓ W (I (φ s)) : Submodule 𝕜 E) := by
            rw [inf_assoc, inf_of_le_right hW_le]
          rw [hinf_eq] at h1
          have hsup_le :
              ((Vy ⊓ W ⟨(I' s).val, by omega⟩ : Submodule 𝕜 E) ⊔ W (I (φ s))) ≤
                W ⟨(I' s).val, by omega⟩ :=
            sup_le inf_le_right hW_le
          have hsup_dim := Submodule.finrank_mono hsup_le
          omega
        have h1 : k - s.val ≤
            Module.finrank 𝕜 ((Submodule.span 𝕜 (Set.range y) ⊓ W' (I' s) : Submodule 𝕜 H)) :=
          hyW' s
        have h2 := hlift_dim (I' s)
        have h4 := hadd_z_dim (W (I (φ s))) (hzW_all (φ s))
        have hval : (φ s).val = s.val + 1 := by rw [hφs, Fin.val_succ]
        rw [hval]
        omega

/-- **Amir-Moéz–Hoffman multiplicative minimax theorem (upper bound)**: for a positive-semidefinite
matrix `A : Matrix (Fin n) (Fin n) 𝕜`, a strictly increasing index map `I : Fin k ↪o Fin n`, and
nested subspaces `S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))` with `Monotone S` and
`Module.finrank 𝕜 (S t) = (I t).1 + 1`, there exists an orthonormal frame `x` adapted to `S`
(`x t ∈ S t`) whose compression determinant satisfies
`RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det ≤ ∏ t, λ_{I t}(A)`. -/
theorem PosSemidef.exists_orthonormal_det_le_prod_eigenvalues₀
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    (I : Fin k ↪o Fin n) (S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hmono : Monotone S)
    (hdim : ∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).val + 1) :
    ∃ x : Fin k → EuclideanSpace 𝕜 (Fin n),
      Orthonormal 𝕜 x ∧ (∀ t : Fin k, x t ∈ S t) ∧
        RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det ≤
          ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let icast : Fin k ↪o Fin (Fintype.card (Fin n)) :=
    I.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toOrderEmbedding
  let W : Fin n → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    fun j ↦ b.spanIndices ↑(Finset.Ici (Fin.cast (Fintype.card_fin n).symm j))
  have hWmono : Antitone W := fun j₁ j₂ hj ↦
    b.spanIndices_mono (Finset.coe_subset.mpr (Finset.Ici_subset_Ici.mpr (Fin.le_def.mpr hj)))
  have hWdim : ∀ j : Fin n, n - j.val ≤ Module.finrank 𝕜 (W j) := fun j ↦ by
    simp only [W, OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
      Fintype.card_fin]
    omega
  have hWstep : ∀ j : Fin n, (hj : j.val + 1 < n) →
      Module.finrank 𝕜 (W j) ≤ Module.finrank 𝕜 (W ⟨j.val + 1, hj⟩) + 1 := fun j hj ↦ by
    simp only [W, OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
      Fintype.card_fin]
    omega
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨x, hx, hxS, hxW⟩ :=
    exists_orthonormal_mem_subspace_finrank_inf_ge
      hfin I S hmono hdim W hWmono hWdim hWstep
  refine ⟨x, hx, hxS, ?_⟩
  let U := orthonormalFrameMatrix x
  let B := Uᴴ * A * U
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same U
  let hTB := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  let bB := hTB.eigenvectorBasis finrank_euclideanSpace
  let ιx := frameLinearIsometry hx
  have hιx_apply : ∀ w : EuclideanSpace 𝕜 (Fin k),
      (ιx w : EuclideanSpace 𝕜 (Fin n)) = ∑ s : Fin k, w s • x s := fun w ↦
    toEuclideanLin_orthonormalFrameMatrix_apply x w
  have hιx_range : LinearMap.range ιx.toLinearMap =
      (Submodule.span 𝕜 (Set.range x) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [LinearIsometry.coe_toLinearMap, hιx_apply]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine ⟨EuclideanSpace.single s 1, ?_⟩
      rw [LinearIsometry.coe_toLinearMap, hιx_apply]
      simp
  have heig_le : ∀ t : Fin k,
      hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) ≤
        hA.isHermitian.eigenvalues₀ (icast t) := by
    intro t
    let t' : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm t
    let Mt : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
      ((Submodule.span 𝕜 (Set.range x) : Submodule 𝕜 _) ⊓ W (I t)).comap ιx.toLinearMap
    let Etop : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) := bB.spanIndices ↑(Finset.Iic t')
    have hMt_map : Mt.map ιx.toLinearMap =
        (Submodule.span 𝕜 (Set.range x) : Submodule 𝕜 _) ⊓ W (I t) := by
      rw [Submodule.map_comap_eq, hιx_range, inf_of_le_right inf_le_left]
    have hMt_dim : k - t.val ≤ Module.finrank 𝕜 Mt := by
      let fM : Mt →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := ιx.toLinearMap.comp Mt.subtype
      have hrange : LinearMap.range fM = Mt.map ιx.toLinearMap := by
        ext u; simp [fM, Submodule.mem_map]
      have hker : LinearMap.ker fM = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hu
        exact Subtype.ext (ιx.injective (hu.trans (map_zero ιx).symm))
      have hrk := LinearMap.finrank_range_add_finrank_ker fM
      rw [hrange, hMt_map, hker, finrank_bot, add_zero] at hrk
      rw [← hrk]
      exact hxW t
    have hEtop_dim : Module.finrank 𝕜 Etop = t.val + 1 := by
      simp only [Etop, t', OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.val_cast]
    have hME_inf : Mt ⊓ Etop ≠ ⊥ := by
      refine Submodule.inf_ne_bot_of_finrank_lt ?_
      rw [finrank_euclideanSpace, Fintype.card_fin]
      omega
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hME_inf
    obtain ⟨hw₀M, hw₀E⟩ := Submodule.mem_inf.mp hw₀
    have hnw₀ : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀_ne
    let w : EuclideanSpace 𝕜 (Fin k) := ((‖w₀‖⁻¹ : ℝ) : 𝕜) • w₀
    have hnw : ‖w‖ = 1 := by
      simp only [w, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hnw₀]
    have hwM : w ∈ Mt := Mt.smul_mem _ hw₀M
    have hwE : w ∈ Etop := Etop.smul_mem _ hw₀E
    have hlow : hB.isHermitian.eigenvalues₀ t' ≤ RCLike.re ⟪B.toEuclideanLin w, w⟫_𝕜 := by
      have h := hTB.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (fun i hi ↦ hTB.eigenvalues_antitone finrank_euclideanSpace
          (Finset.mem_Iic.mp (Finset.mem_coe.mp hi))) hwE
      change hTB.eigenvalues finrank_euclideanSpace t' ≤ RCLike.re ⟪B.toEuclideanLin w, w⟫_𝕜
      exact (by rw [hnw]; ring : hTB.eigenvalues finrank_euclideanSpace t' =
        hTB.eigenvalues finrank_euclideanSpace t' * ‖w‖ ^ 2).trans_le h
    have huW : ιx w ∈ W (I t) := (Submodule.mem_inf.mp hwM).2
    have hnu : ‖ιx w‖ = 1 := by rw [ιx.norm_map, hnw]
    have hup : RCLike.re ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜 ≤
        hA.isHermitian.eigenvalues₀ (icast t) := by
      have h := hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
        (fun i hi ↦ hT.eigenvalues_antitone finrank_euclideanSpace
          (Finset.mem_Ici.mp (Finset.mem_coe.mp hi))) huW
      change RCLike.re ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜 ≤
        hT.eigenvalues finrank_euclideanSpace (Fin.cast (Fintype.card_fin n).symm (I t))
      exact h.trans_eq (by rw [hnu]; ring)
    have hquad : ⟪B.toEuclideanLin w, w⟫_𝕜 = ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜 := by
      change ⟪(Uᴴ * A * U).toEuclideanLin w, w⟫_𝕜 =
        ⟪A.toEuclideanLin (U.toEuclideanLin w), U.toEuclideanLin w⟫_𝕜
      rw [← inner_conj_symm, ← inner_toEuclideanLin_toEuclideanLin, inner_conj_symm]
    rw [hquad] at hlow
    exact hlow.trans hup
  rw [isHermitian_re_det_eq_prod_eigenvalues₀ hB.isHermitian]
  let e : Fin k ≃ Fin (Fintype.card (Fin k)) := (finCongr (Fintype.card_fin k)).symm
  rw [← Fintype.prod_equiv e _ _ fun _ ↦ rfl]
  exact finset_prod_le_prod_nonneg Finset.univ
    (fun t _ ↦ hB.eigenvalues₀_nonneg _) (fun t _ ↦ heig_le t)

/-- **Amir-Moéz–Hoffman multiplicative minimax theorem (lower bound on the canonical spectral
flag)**: on the canonical spectral flag `S₀ t = (hT.eigenvectorBasis _).spanIndices (Iic (I t))`,
every orthonormal frame `x` with `x t ∈ S₀ t` satisfies
`∏ t, λ_{I t}(A) ≤ RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det`. -/
theorem PosSemidef.prod_eigenvalues₀_le_det_of_mem_spectralFlag
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    (I : Fin k ↪o Fin n) {x : Fin k → EuclideanSpace 𝕜 (Fin n)} (hx : Orthonormal 𝕜 x)
    (hxS : ∀ t : Fin k,
      x t ∈ ((isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvectorBasis
        finrank_euclideanSpace).spanIndices
          ↑(Finset.Iic (Fin.cast (Fintype.card_fin n).symm (I t)))) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) ≤
      RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let icast : Fin k ↪o Fin (Fintype.card (Fin n)) :=
    I.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toOrderEmbedding
  let U := orthonormalFrameMatrix x
  let B := Uᴴ * A * U
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same U
  let hTB := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  let bB := hTB.eigenvectorBasis finrank_euclideanSpace
  let ιx := frameLinearIsometry hx
  have hιx_apply : ∀ w : EuclideanSpace 𝕜 (Fin k),
      (ιx w : EuclideanSpace 𝕜 (Fin n)) = ∑ s : Fin k, w s • x s := fun w ↦
    toEuclideanLin_orthonormalFrameMatrix_apply x w
  have heig_ge : ∀ t : Fin k,
      hA.isHermitian.eigenvalues₀ (icast t) ≤
        hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm t) := by
    intro t
    let t' : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm t
    let Ut : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
      (EuclideanSpace.basisFun (Fin k) 𝕜).spanIndices ↑(Finset.Iic t)
    let Ebot : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin k)) := bB.spanIndices ↑(Finset.Ici t')
    have hUt_dim : Module.finrank 𝕜 Ut = t.val + 1 := by
      simp only [Ut, OrthonormalBasis.finrank_spanIndices, Fin.card_Iic]
    have hEbot_dim : Module.finrank 𝕜 Ebot = k - t.val := by
      simp only [Ebot, t', OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
        Fintype.card_fin]
    have hUE_inf : Ut ⊓ Ebot ≠ ⊥ := by
      refine Submodule.inf_ne_bot_of_finrank_lt ?_
      rw [finrank_euclideanSpace, Fintype.card_fin]
      omega
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUE_inf
    obtain ⟨hw₀U, hw₀E⟩ := Submodule.mem_inf.mp hw₀
    have hnw₀ : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀_ne
    let w : EuclideanSpace 𝕜 (Fin k) := ((‖w₀‖⁻¹ : ℝ) : 𝕜) • w₀
    have hnw : ‖w‖ = 1 := by
      simp only [w, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hnw₀]
    have hwU : w ∈ Ut := Ut.smul_mem _ hw₀U
    have hwE : w ∈ Ebot := Ebot.smul_mem _ hw₀E
    have hup : RCLike.re ⟪B.toEuclideanLin w, w⟫_𝕜 ≤ hB.isHermitian.eigenvalues₀ t' := by
      have h := hTB.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
        (fun i hi ↦ hTB.eigenvalues_antitone finrank_euclideanSpace
          (Finset.mem_Ici.mp (Finset.mem_coe.mp hi))) hwE
      change RCLike.re ⟪B.toEuclideanLin w, w⟫_𝕜 ≤ hTB.eigenvalues finrank_euclideanSpace t'
      exact h.trans_eq (by rw [hnw]; ring)
    have huS : ιx w ∈ b.spanIndices ↑(Finset.Iic (icast t)) := by
      rw [hιx_apply]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      by_cases hst : s ≤ t
      · exact Submodule.smul_mem _ _
          (b.spanIndices_mono
            (Finset.coe_subset.mpr (Finset.Iic_subset_Iic.mpr (icast.monotone hst))) (hxS s))
      · have hs0 : w s = 0 := by
          have hrep := (EuclideanSpace.basisFun (Fin k) 𝕜).repr_eq_zero_of_mem_spanIndices hwU
            (by simpa using hst)
          simpa using hrep
        simp [hs0]
    have hnu : ‖ιx w‖ = 1 := by rw [ιx.norm_map, hnw]
    have hlow : hA.isHermitian.eigenvalues₀ (icast t) ≤
        RCLike.re ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜 := by
      have h := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (fun i hi ↦ hT.eigenvalues_antitone finrank_euclideanSpace
          (Finset.mem_Iic.mp (Finset.mem_coe.mp hi))) huS
      change hT.eigenvalues finrank_euclideanSpace (icast t) ≤
        RCLike.re ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜
      exact (by rw [hnu]; ring : hT.eigenvalues finrank_euclideanSpace (icast t) =
        hT.eigenvalues finrank_euclideanSpace (icast t) * ‖ιx w‖ ^ 2).trans_le h
    have hquad : ⟪B.toEuclideanLin w, w⟫_𝕜 = ⟪A.toEuclideanLin (ιx w), ιx w⟫_𝕜 := by
      change ⟪(Uᴴ * A * U).toEuclideanLin w, w⟫_𝕜 =
        ⟪A.toEuclideanLin (U.toEuclideanLin w), U.toEuclideanLin w⟫_𝕜
      rw [← inner_conj_symm, ← inner_toEuclideanLin_toEuclideanLin, inner_conj_symm]
    rw [hquad] at hup
    exact hlow.trans hup
  rw [isHermitian_re_det_eq_prod_eigenvalues₀ hB.isHermitian]
  let e : Fin k ≃ Fin (Fintype.card (Fin k)) := (finCongr (Fintype.card_fin k)).symm
  rw [← Fintype.prod_equiv e _ _ fun _ ↦ rfl]
  exact finset_prod_le_prod_nonneg Finset.univ
    (fun t _ ↦ hA.eigenvalues₀_nonneg _) (fun t _ ↦ heig_ge t)

/-- **Amir-Moéz–Hoffman equality attainment on the canonical spectral flag**: selecting the
orthonormal eigenvectors `x t = eigenvectorBasis (I t)` lies in the canonical spectral flag and
attains exact equality
`RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det = ∏ t, λ_{I t}(A)`. -/
theorem PosSemidef.exists_spectralFlag_eq_prod_eigenvalues₀
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (I : Fin k ↪o Fin n) :
    ∃ (S₀ : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
      (x : Fin k → EuclideanSpace 𝕜 (Fin n)),
      Monotone S₀ ∧
      (∀ t : Fin k, Module.finrank 𝕜 (S₀ t) = (I t).val + 1) ∧
      Orthonormal 𝕜 x ∧
      (∀ t : Fin k, x t ∈ S₀ t) ∧
      RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det =
        ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let icast : Fin k ↪o Fin (Fintype.card (Fin n)) :=
    I.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toOrderEmbedding
  let S₀ : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    fun t ↦ b.spanIndices ↑(Finset.Iic (icast t))
  let x : Fin k → EuclideanSpace 𝕜 (Fin n) := fun t ↦ b (icast t)
  refine ⟨S₀, x, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    exact b.spanIndices_mono
      (Finset.coe_subset.mpr (Finset.Iic_subset_Iic.mpr (icast.monotone hst)))
  · intro t
    simpa [S₀, icast, Fin.card_Iic] using b.finrank_spanIndices (Finset.Iic (icast t))
  · exact b.orthonormal.comp icast icast.injective
  · intro t
    exact b.mem_spanIndices_of_mem (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (le_refl _)))
  · have hdiag : (orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x =
        Matrix.diagonal fun t : Fin k ↦ (hA.isHermitian.eigenvalues₀ (icast t) : 𝕜) := by
      ext s t
      rw [conjTranspose_orthonormalFrameMatrix_mul_mul_apply, Matrix.diagonal_apply]
      have heig : A.toEuclideanLin (x t) =
          (hA.isHermitian.eigenvalues₀ (icast t) : 𝕜) • x t :=
        hT.apply_eigenvectorBasis finrank_euclideanSpace (icast t)
      rw [heig, inner_smul_right]
      by_cases hst : s = t
      · subst hst
        have hn1 : ‖x s‖ = 1 := b.orthonormal.1 (icast s)
        simp [hn1]
      · have h0 : ⟪x s, x t⟫_𝕜 = 0 := (b.orthonormal.comp icast icast.injective).2 hst
        simp [hst, h0]
    rw [hdiag, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    rfl

/-- **Amir-Moéz–Hoffman multiplicative minimax characterization**: for a positive-semidefinite
matrix `A : Matrix (Fin n) (Fin n) 𝕜` and any strictly increasing index map `I : Fin k ↪o Fin n`,
the eigenvalue product `∏ t : Fin k, hA.isHermitian.eigenvalues₀ (I t)` equals the supremum over
nested subspace flags `S₀ ≤ ... ≤ S_{k-1}` (`dim S_t = I(t) + 1`) of the infimum over adapted
orthonormal frames `x_t ∈ S_t` of
`RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det`. -/
theorem PosSemidef.prod_eigenvalues₀_eq_sSup_sInf_det
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (I : Fin k ↪o Fin n) :
    ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) =
      sSup {v : ℝ | ∃ S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Monotone S ∧ (∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).val + 1) ∧
        sInf {r : ℝ | ∃ x : Fin k → EuclideanSpace 𝕜 (Fin n),
          Orthonormal 𝕜 x ∧ (∀ t : Fin k, x t ∈ S t) ∧
          RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det = r} = v} := by
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let icast : Fin k ↪o Fin (Fintype.card (Fin n)) :=
    I.trans (Fin.castOrderIso (Fintype.card_fin n).symm).toOrderEmbedding
  let S₀ : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    fun t ↦ b.spanIndices ↑(Finset.Iic (icast t))
  have hS₀_mono : Monotone S₀ := fun s t hst ↦
    b.spanIndices_mono (Finset.coe_subset.mpr (Finset.Iic_subset_Iic.mpr (icast.monotone hst)))
  have hS₀_dim : ∀ t : Fin k, Module.finrank 𝕜 (S₀ t) = (I t).val + 1 := fun t ↦ by
    simpa [S₀, icast, Fin.card_Iic] using b.finrank_spanIndices (Finset.Iic (icast t))
  let innerSet (S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Set ℝ :=
    {r : ℝ | ∃ x : Fin k → EuclideanSpace 𝕜 (Fin n),
      Orthonormal 𝕜 x ∧ (∀ t : Fin k, x t ∈ S t) ∧
      RCLike.re ((orthonormalFrameMatrix x)ᴴ * A * orthonormalFrameMatrix x).det = r}
  have hinner_bddBelow : ∀ S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      BddBelow (innerSet S) := by
    intro S
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, _, rfl⟩
    exact (hA.conjTranspose_mul_mul_same (orthonormalFrameMatrix x)).re_det_nonneg
  have hinner_le : ∀ S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      Monotone S → (∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).val + 1) →
      sInf (innerSet S) ≤
        ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
    intro S hSmono hSdim
    obtain ⟨x, hx, hxS, hxdet⟩ :=
      hA.exists_orthonormal_det_le_prod_eigenvalues₀ I S hSmono hSdim
    exact (csInf_le (hinner_bddBelow S) ⟨x, hx, hxS, rfl⟩).trans hxdet
  have hinner_S₀_ne : (innerSet S₀).Nonempty := by
    obtain ⟨x, hx, hxS, _⟩ :=
      hA.exists_orthonormal_det_le_prod_eigenvalues₀ I S₀ hS₀_mono hS₀_dim
    exact ⟨_, x, hx, hxS, rfl⟩
  have hinner_S₀_eq :
      sInf (innerSet S₀) =
        ∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)) := by
    refine le_antisymm (hinner_le S₀ hS₀_mono hS₀_dim) (le_csInf hinner_S₀_ne ?_)
    rintro _ ⟨x, hx, hxS, rfl⟩
    exact PosSemidef.prod_eigenvalues₀_le_det_of_mem_spectralFlag hA I hx hxS
  let outerSet : Set ℝ :=
    {v : ℝ | ∃ S : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
      Monotone S ∧ (∀ t : Fin k, Module.finrank 𝕜 (S t) = (I t).val + 1) ∧ sInf (innerSet S) = v}
  have houter_ne : outerSet.Nonempty :=
    ⟨∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)),
      S₀, hS₀_mono, hS₀_dim, hinner_S₀_eq⟩
  have houter_bddAbove : BddAbove outerSet := by
    refine ⟨∏ t : Fin k, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (I t)), ?_⟩
    rintro _ ⟨S, hSmono, hSdim, rfl⟩
    exact hinner_le S hSmono hSdim
  symm
  refine le_antisymm (csSup_le houter_ne ?_)
    (le_csSup houter_bddAbove ⟨S₀, hS₀_mono, hS₀_dim, hinner_S₀_eq⟩)
  rintro _ ⟨S, hSmono, hSdim, rfl⟩
  exact hinner_le S hSmono hSdim

end MultiplicativeMinimax

/-! ### Explicit $2 \times 2$ and $3 \times 3$ Separation and Equality Witnesses -/

section Witnesses

/-- The positive-definite diagonal $3 \times 3$ matrix $\mathrm{diag}(3, 2, 1)$ over `𝕜`,
used to exhibit strict separation and equality attainment in Fan's determinant lower bound and
the Amir-Moéz–Hoffman multiplicative minimax theorem. -/
def multiplicativeMinimaxWitnessMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.diagonal ![(3 : 𝕜), 2, 1]

/-- Definitional expansion of `Matrix.multiplicativeMinimaxWitnessMatrix`. -/
theorem multiplicativeMinimaxWitnessMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    multiplicativeMinimaxWitnessMatrix 𝕜 = Matrix.diagonal ![(3 : 𝕜), 2, 1] := by rfl

/-- Entrywise evaluation of `Matrix.multiplicativeMinimaxWitnessMatrix`. -/
@[simp, grind =]
theorem multiplicativeMinimaxWitnessMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 3) :
    multiplicativeMinimaxWitnessMatrix 𝕜 i j = Matrix.diagonal ![(3 : 𝕜), 2, 1] i j := by rfl

/-- `Matrix.multiplicativeMinimaxWitnessMatrix 𝕜` is strictly positive definite. -/
theorem posDef_multiplicativeMinimaxWitnessMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (multiplicativeMinimaxWitnessMatrix 𝕜).PosDef := by
  rw [multiplicativeMinimaxWitnessMatrix_def, posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- Explicit $3 \times 3$ separation and equality witness for Fan's determinant lower bound and
the Amir-Moéz–Hoffman multiplicative minimax theorem: for $A = \mathrm{diag}(3, 2, 1)$ and
$I = (0, 2)$, the partial isometries $U_{\min} = [e_2, e_1]$ and $U_{\mathrm{opt}} = [e_0, e_2]$
give $2 = \lambda_2 \lambda_1 = \det(U_{\min}^* A U_{\min}) < 3 = \lambda_0 \lambda_2 =$
$\det(U_{\mathrm{opt}}^* A U_{\mathrm{opt}})$, while $U_{\mathrm{top}} = [e_0, e_1]$ has
$\det(U_{\mathrm{top}}^* A U_{\mathrm{top}}) = 6 > 3$. -/
theorem multiplicativeMinimax_fin_three_witness (𝕜 : Type*) [RCLike 𝕜] :
    let A := multiplicativeMinimaxWitnessMatrix 𝕜
    let uMin : Matrix (Fin 3) (Fin 2) 𝕜 :=
      orthonormalFrameMatrix ![EuclideanSpace.single 2 1, EuclideanSpace.single 1 1]
    let uOpt : Matrix (Fin 3) (Fin 2) 𝕜 :=
      orthonormalFrameMatrix ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1]
    let uTop : Matrix (Fin 3) (Fin 2) 𝕜 :=
      orthonormalFrameMatrix ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    A.PosDef ∧
      uMinᴴ * uMin = 1 ∧ uOptᴴ * uOpt = 1 ∧ uTopᴴ * uTop = 1 ∧
      RCLike.re (uMinᴴ * A * uMin).det = 2 ∧
      RCLike.re (uOptᴴ * A * uOpt).det = 3 ∧
      RCLike.re (uTopᴴ * A * uTop).det = 6 ∧
      RCLike.re (uMinᴴ * A * uMin).det < RCLike.re (uOptᴴ * A * uOpt).det ∧
      RCLike.re (uOptᴴ * A * uOpt).det < RCLike.re (uTopᴴ * A * uTop).det := by
  dsimp only
  let A := multiplicativeMinimaxWitnessMatrix 𝕜
  let uMin : Matrix (Fin 3) (Fin 2) 𝕜 :=
    orthonormalFrameMatrix ![EuclideanSpace.single 2 1, EuclideanSpace.single 1 1]
  let uOpt : Matrix (Fin 3) (Fin 2) 𝕜 :=
    orthonormalFrameMatrix ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1]
  let uTop : Matrix (Fin 3) (Fin 2) 𝕜 :=
    orthonormalFrameMatrix ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have huMin : uMinᴴ * uMin = 1 := by
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [uMin, Matrix.mul_apply, orthonormalFrameMatrix_apply, PiLp.single_apply]
  have huOpt : uOptᴴ * uOpt = 1 := by
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [uOpt, Matrix.mul_apply, orthonormalFrameMatrix_apply, PiLp.single_apply]
  have huTop : uTopᴴ * uTop = 1 := by
    ext s t
    fin_cases s <;> fin_cases t <;>
      simp [uTop, Matrix.mul_apply, orthonormalFrameMatrix_apply, PiLp.single_apply]
  have hdetMin : RCLike.re (uMinᴴ * A * uMin).det = 2 := by
    have hmat : uMinᴴ * A * uMin = Matrix.diagonal ![(1 : 𝕜), 2] := by
      ext s t
      fin_cases s <;> fin_cases t <;>
        simp [uMin, A, multiplicativeMinimaxWitnessMatrix_apply, Matrix.mul_apply,
          orthonormalFrameMatrix_apply, PiLp.single_apply]
    rw [hmat, det_diagonal, Fin.prod_univ_two]
    simp
  have hdetOpt : RCLike.re (uOptᴴ * A * uOpt).det = 3 := by
    have hmat : uOptᴴ * A * uOpt = Matrix.diagonal ![(3 : 𝕜), 1] := by
      ext s t
      fin_cases s <;> fin_cases t <;>
        simp [uOpt, A, multiplicativeMinimaxWitnessMatrix_apply, Matrix.mul_apply,
          orthonormalFrameMatrix_apply, PiLp.single_apply]
    rw [hmat, det_diagonal, Fin.prod_univ_two]
    simp
  have hdetTop : RCLike.re (uTopᴴ * A * uTop).det = 6 := by
    have hmat : uTopᴴ * A * uTop = Matrix.diagonal ![(3 : 𝕜), 2] := by
      ext s t
      fin_cases s <;> fin_cases t <;>
        simp [uTop, A, multiplicativeMinimaxWitnessMatrix_apply, Matrix.mul_apply,
          orthonormalFrameMatrix_apply, PiLp.single_apply]
    rw [hmat, det_diagonal, Fin.prod_univ_two]
    simp; norm_num
  refine ⟨posDef_multiplicativeMinimaxWitnessMatrix 𝕜, huMin, huOpt, huTop,
    hdetMin, hdetOpt, hdetTop, ?_, ?_⟩
  · rw [hdetMin, hdetOpt]; norm_num
  · rw [hdetOpt, hdetTop]; norm_num

/-- Explicit $2 \times 2$ separation witness for Loewner determinant monotonicity and Minkowski's
determinant inequality: for $A = \mathrm{diag}(1, 4)$ and $B = \mathrm{diag}(4, 1)$,
$\mathrm{Re}\det A = 4 < 25 = \mathrm{Re}\det(A + B)$ and
$(\mathrm{Re}\det A)^{1/2} + (\mathrm{Re}\det B)^{1/2} = 4 < 5 = (\mathrm{Re}\det(A + B))^{1/2}$. -/
theorem minkowskiDet_fin_two_witness (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 : 𝕜), 4]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(4 : 𝕜), 1]
    A.PosDef ∧ B.PosDef ∧ A ≤ A + B ∧
      RCLike.re A.det = 4 ∧ RCLike.re B.det = 4 ∧ RCLike.re (A + B).det = 25 ∧
      RCLike.re A.det < RCLike.re (A + B).det ∧
      (RCLike.re A.det) ^ ((1 : ℝ) / 2) + (RCLike.re B.det) ^ ((1 : ℝ) / 2) <
        (RCLike.re (A + B).det) ^ ((1 : ℝ) / 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 : 𝕜), 4]
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(4 : 𝕜), 1]
  have hA : A.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hB : B.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hAB_le : A ≤ A + B := le_add_of_nonneg_right hB.posSemidef.nonneg
  have hdetA : RCLike.re A.det = 4 := by
    simp [A, det_diagonal, Fin.prod_univ_two]
  have hdetB : RCLike.re B.det = 4 := by
    simp [B, det_diagonal, Fin.prod_univ_two]
  have hdetAB : RCLike.re (A + B).det = 25 := by
    have hsum : A + B = Matrix.diagonal ![(5 : 𝕜), 5] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hsum, det_diagonal, Fin.prod_univ_two]
    simp; norm_num
  refine ⟨hA, hB, hAB_le, hdetA, hdetB, hdetAB, ?_, ?_⟩
  · rw [hdetA, hdetAB]; norm_num
  · rw [hdetA, hdetB, hdetAB]
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h25 : (25 : ℝ) ^ ((1 : ℝ) / 2) = 5 := by
      rw [show (25 : ℝ) = 5 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4, h25]
    norm_num

end Witnesses

end Matrix
