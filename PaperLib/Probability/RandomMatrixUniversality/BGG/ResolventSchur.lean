module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WignerReduction

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Deterministic Schur Resolvent Algebra and Self-Normalized Conditional Concentration

Under standard Lean axioms, toolkit bridging `SelfConsistentResolvent` and `WignerReduction` to
the local semicircle
law bootstrap and fluctuation averaging:

1. **Deterministic Hermitian resolvent bounds and Schur identities**:
   entrywise norm and parameter/matrix Lipschitz bounds, row/column and Frobenius Ward identities,
   exact off-diagonal row/column Schur formulas, rank-1 minor difference identity
   `G_{jk} - G^{(i)}_{jk} = G_{ji} G_{ik} / G_{ii}`, deterministic weighted leave-one-out shift
   bound `‖∑_{j ≠ i} w_j (G_{jj} - G^{(i)}_{jj})‖ ≤ M / z.im`, and the generalized Wigner
   self-consistent identity `G_{ii} (z + ∑_j S_{ij} G_{jj} - r_i) = -1`.
2. **Upper-triangular indexing, continuity, and Frobenius norm tail**:
   `upperIdx`, continuity of `symMatrixOfUpper` resolvents and minors, and the entrywise union
   bound giving coarse operator-norm control on `Measure.pi ν`.
3. **Product-space Fubini conditioning and self-normalized Schur tails**:
   slicing `Measure.pi ν` along the off-diagonal entries of row `i` via
   `measurePreserving_piEquivPiSubtypeProd` yields self-normalized conditional linear and
   Hanson--Wright quadratic concentration inequalities with universal failure probabilities
   `4 exp(-t^2 / 4)` and `4 exp(-u / 64)` requiring no a-priori deterministic cutoff on `G^{(i)}`.

## Main declarations

* `ProbabilityTheory.norm_resolvent_apply_le`,
  `ProbabilityTheory.bgg_norm_res_apply_sub_le`,
  `ProbabilityTheory.sum_norm_resolvent_col_sq`, `ProbabilityTheory.sum_norm_resolvent_row_sq`,
  `ProbabilityTheory.sum_norm_resolvent_sq_eq`, `ProbabilityTheory.resolvent_offDiag_row_eq`,
  `ProbabilityTheory.resolvent_offDiag_col_eq`, `ProbabilityTheory.resolvent_sub_minor_eq_div`,
  `ProbabilityTheory.norm_sum_mul_resolvent_diag_sub_minor_le`.
* `ProbabilityTheory.wignerQuadFluct`, `ProbabilityTheory.wignerMinorShift`,
  `ProbabilityTheory.wignerSchurError`,
  `ProbabilityTheory.resolvent_diag_mul_selfConsistent_eq_neg_one`,
  `ProbabilityTheory.norm_wignerMinorShift_le_of_offDiag_le`.
* `ProbabilityTheory.upperIdx`, `ProbabilityTheory.measureReal_pi_le_of_slice`,
  `ProbabilityTheory.minorImDiag`, `ProbabilityTheory.minorImTrace`,
  `ProbabilityTheory.measureReal_wignerOffDiagSum_selfNorm_ge_le`,
  `ProbabilityTheory.measureReal_wignerQuadForm_selfNorm_ge_le`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Hermitian resolvent bounds and Schur identities -/

section DeterministicSchur

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sum_compl_singleton_add {M : Type*} [AddCommMonoid M] (i : n) (f : n → M) :
    f i + ∑ j : {a : n // a ≠ i}, f j.val = ∑ x : n, f x := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  exact congrArg (f i + ·) (Finset.sum_bij (fun (j : {a : n // a ≠ i}) _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl))

/-- Complex Euclidean `L^2` operator norm is bounded by the Frobenius norm. -/
theorem l2_opNorm_complex_le_sqrt_sum_sq (A : Matrix n n ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (Matrix.l2_opNorm_sq_le_sum_sum_norm_sq A)

/-- Entrywise norm bound `‖(A - z • 1)⁻¹ i j‖ ≤ (z.im)⁻¹` for Hermitian `A` and `0 < z.im`. -/
theorem norm_resolvent_apply_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i j : n) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ (z.im)⁻¹ := by
  refine (Matrix.norm_apply_le_l2_opNorm (A - z • 1)⁻¹ i j).trans ?_
  have h := hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  simpa [abs_of_pos hz] using h

/-- Spectral-parameter Lipschitz bound `‖G(z)_{ij} - G(w)_{ij}‖ ≤ ‖z - w‖ / (z.im * w.im)`. -/
theorem bgg_norm_res_apply_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (i j : n) :
    ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  have h := hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
    (z := z) (w := w) (by simpa using hz.ne') (by simpa using hw.ne')
  have hEntry : ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤
      ‖(A - z • 1)⁻¹ - (A - w • 1)⁻¹‖ := by
    simpa [Matrix.sub_apply] using
      Matrix.norm_apply_le_l2_opNorm ((A - z • 1)⁻¹ - (A - w • 1)⁻¹) i j
  refine hEntry.trans (h.trans_eq ?_)
  change |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ = ‖z - w‖ / (z.im * w.im)
  rw [abs_of_pos hz, abs_of_pos hw]
  field_simp [hz.ne', hw.ne']

/-- Matrix-perturbation Lipschitz bound `‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ ‖A - B‖ / (z.im)^2`. -/
theorem norm_resolvent_sub_matrix_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ ‖A - B‖ / z.im ^ 2 := by
  have h := hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix hB
    (z := z) (by simpa using hz.ne')
  refine h.trans_eq ?_
  change |z.im|⁻¹ * ‖B - A‖ * |z.im|⁻¹ = ‖A - B‖ / z.im ^ 2
  rw [abs_of_pos hz, norm_sub_rev B A]
  field_simp [hz.ne']

/-- Column Ward identity `∑_a ‖G_{aj}‖² = Im(G_{jj}) / Im(z)` for Hermitian `A` and `0 < z.im`. -/
theorem sum_norm_resolvent_col_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (j : n) :
    ∑ a : n, ‖(A - z • 1)⁻¹ a j‖ ^ 2 = ((A - z • 1)⁻¹ j j).im / z.im := by
  have h := hA.im_star_dotProduct_inv_sub_smul_one_mulVec hz.ne' (Pi.single j (1 : ℂ))
  have hcol (a : n) : ((A - z • 1)⁻¹ *ᵥ Pi.single j (1 : ℂ)) a = (A - z • 1)⁻¹ a j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdiag : star (Pi.single j (1 : ℂ)) ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ Pi.single j (1 : ℂ)) =
      (A - z • 1)⁻¹ j j := by
    simp [dotProduct, Pi.single_apply, hcol]
  rw [hdiag] at h
  simp_rw [hcol] at h
  exact (eq_div_iff hz.ne').mpr (by linarith)

/-- Row Ward identity `∑_a ‖G_{ja}‖² = Im(G_{jj}) / Im(z)` for Hermitian `A` and `0 < z.im`. -/
theorem sum_norm_resolvent_row_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (j : n) :
    ∑ a : n, ‖(A - z • 1)⁻¹ j a‖ ^ 2 = ((A - z • 1)⁻¹ j j).im / z.im :=
  hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz.ne') j

/-- Frobenius Ward identity `∑_i ∑_j ‖G_{ij}‖² = Im(tr G) / Im(z)` for Hermitian `A`. -/
theorem sum_norm_resolvent_sq_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ∑ i : n, ∑ j : n, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = ((A - z • 1)⁻¹.trace).im / z.im := by
  calc ∑ i : n, ∑ j : n, ‖(A - z • 1)⁻¹ i j‖ ^ 2
      = ∑ i : n, ((A - z • 1)⁻¹ i i).im / z.im :=
        Finset.sum_congr rfl fun i _ ↦ sum_norm_resolvent_row_sq hA hz i
    _ = (∑ i : n, ((A - z • 1)⁻¹ i i).im) / z.im := (Finset.sum_div _ _ _).symm
    _ = ((A - z • 1)⁻¹.trace).im / z.im := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]

/-- Real symmetric Hermitian matrices have transpose-symmetric resolvents. -/
theorem resolvent_transpose_of_realSym {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hR : ∀ i j, (A i j).im = 0) (z : ℂ) :
    ((A - z • 1)⁻¹)ᵀ = (A - z • 1)⁻¹ := by
  have hAt : Aᵀ = A := by
    ext i j
    have h1 := congrFun (congrFun hA.eq j) i
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h1 ⊢
    have hstar : star (A i j) = A i j := Complex.conj_eq_iff_im.mpr (hR i j)
    rw [hstar] at h1
    exact h1.symm
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hAt]

/-- Exact off-diagonal row Schur identity
`G_{ik} = -G_{ii} ∑_{a ≠ i} A_{ia} G^{(i)}_{ak}` for Hermitian `A` and `k ≠ i`. -/
theorem resolvent_offDiag_row_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : n) (k : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ i k.val = -((A - z • 1)⁻¹ i i) *
      ∑ a : {a : n // a ≠ i}, A i a.val *
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) a k := by
  let pM : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (A - z • 1).submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ :=
    ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
  have hsub : pM = (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1 := by
    ext a b; simp [pM, Matrix.one_apply, Subtype.ext_iff]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : {a // a ≠ i} → n)).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hinv_right : pM * R' = 1 := by rw [hsub]; exact Matrix.mul_nonsing_inv _ hu'
  have hmul_left : (A - z • 1)⁻¹ * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hsys : (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ i l.val) ᵥ* pM =
      -((A - z • 1)⁻¹ i i • fun m : {a // a ≠ i} ↦ A i m.val) := by
    ext m
    have hm := congrFun (congrFun hmul_left i) m.val
    rw [Matrix.mul_apply, ← sum_compl_singleton_add i,
      show (1 : Matrix n n ℂ) i m.val = 0 by simp [m.property.symm],
      show (A - z • 1) i m.val = A i m.val by simp [m.property.symm]] at hm
    change ∑ l : {a // a ≠ i}, (A - z • 1)⁻¹ i l.val * (A - z • 1) l.val m.val =
      -((A - z • 1)⁻¹ i i * A i m.val)
    linear_combination hm
  have hvec : (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ i l.val) =
      -((A - z • 1)⁻¹ i i • ((fun m : {a // a ≠ i} ↦ A i m.val) ᵥ* R')) := by
    calc (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ i l.val)
        = (fun l ↦ (A - z • 1)⁻¹ i l.val) ᵥ* (pM * R') := by rw [hinv_right, Matrix.vecMul_one]
      _ = ((fun l ↦ (A - z • 1)⁻¹ i l.val) ᵥ* pM) ᵥ* R' := (Matrix.vecMul_vecMul _ _ _).symm
      _ = -((A - z • 1)⁻¹ i i • ((fun m : {a // a ≠ i} ↦ A i m.val) ᵥ* R')) := by
          rw [hsys, Matrix.neg_vecMul, Matrix.smul_vecMul]
  have hk := congrFun hvec k
  simpa [Matrix.vecMul, dotProduct, neg_mul] using hk

/-- Exact off-diagonal column Schur identity
`G_{ji} = -G_{ii} ∑_{a ≠ i} G^{(i)}_{ja} A_{ai}` for Hermitian `A` and `j ≠ i`. -/
theorem resolvent_offDiag_col_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : n) (j : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ j.val i = -((A - z • 1)⁻¹ i i) *
      ∑ a : {a : n // a ≠ i},
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            z • 1)⁻¹) j a * A a.val i := by
  let pM : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (A - z • 1).submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ :=
    ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
  have hsub : pM = (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1 := by
    ext a b; simp [pM, Matrix.one_apply, Subtype.ext_iff]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : {a // a ≠ i} → n)).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hinv_left : R' * pM = 1 := by rw [hsub]; exact Matrix.nonsing_inv_mul _ hu'
  have hmul_right : (A - z • 1) * (A - z • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hsys : pM *ᵥ (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ l.val i) =
      -((A - z • 1)⁻¹ i i • fun m : {a // a ≠ i} ↦ A m.val i) := by
    ext m
    have hm := congrFun (congrFun hmul_right m.val) i
    rw [Matrix.mul_apply, ← sum_compl_singleton_add i,
      show (1 : Matrix n n ℂ) m.val i = 0 by simp [m.property],
      show (A - z • 1) m.val i = A m.val i by simp [m.property]] at hm
    change ∑ l : {a // a ≠ i}, (A - z • 1) m.val l.val * (A - z • 1)⁻¹ l.val i =
      -((A - z • 1)⁻¹ i i * A m.val i)
    linear_combination hm
  have hvec : (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ l.val i) =
      -((A - z • 1)⁻¹ i i • (R' *ᵥ fun m : {a // a ≠ i} ↦ A m.val i)) := by
    calc (fun l : {a // a ≠ i} ↦ (A - z • 1)⁻¹ l.val i)
        = R' *ᵥ (pM *ᵥ fun l ↦ (A - z • 1)⁻¹ l.val i) := by
          rw [Matrix.mulVec_mulVec, hinv_left, Matrix.one_mulVec]
      _ = -((A - z • 1)⁻¹ i i • (R' *ᵥ fun m : {a // a ≠ i} ↦ A m.val i)) := by
          rw [hsys, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hj := congrFun hvec j
  simpa [Matrix.mulVec, dotProduct, neg_mul] using hj

/-- Exact rank-1 Schur quotient identity
`G_{jk} - G^{(i)}_{jk} = G_{ji} G_{ik} / G_{ii}` for Hermitian `A` and `j, k ≠ i`. -/
theorem resolvent_sub_minor_eq_div {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : n) (j k : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ j.val k.val -
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j k =
      (A - z • 1)⁻¹ j.val i * (A - z • 1)⁻¹ i k.val / (A - z • 1)⁻¹ i i := by
  have him := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
  have hGii_ne : (A - z • 1)⁻¹ i i ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hmin := hA.inv_sub_smul_one_apply_minor hz.ne' i j k
  have hcol := resolvent_offDiag_col_eq hA hz.ne' i j
  have hrow := resolvent_offDiag_row_eq hA hz.ne' i k
  have hstar_row (a : {a // a ≠ i}) : star (A a.val i) = A i a.val := hA.apply i a.val
  have hrow_eq : (star (fun a : {a // a ≠ i} ↦ A a.val i) ᵥ*
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹)) k =
      ∑ a : {a // a ≠ i}, A i a.val *
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) a k := by
    simp [Matrix.vecMul, dotProduct, hstar_row]
  have hcol_eq : ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) *ᵥ
      fun a : {a // a ≠ i} ↦ A a.val i) j =
      ∑ a : {a // a ≠ i},
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            z • 1)⁻¹) j a * A a.val i := by
    rfl
  rw [hrow_eq, hcol_eq] at hmin
  rw [hcol, hrow]
  field_simp [hGii_ne]
  linear_combination hmin

/-- Deterministic weighted leave-one-out shift bound:
if `0 ≤ w j ≤ M`, then `‖∑_{j ≠ i} w_j (G_{jj} - G^{(i)}_{jj})‖ ≤ M / z.im`. -/
theorem norm_sum_mul_resolvent_diag_sub_minor_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (i : n) (w : n → ℝ) {M : ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_le : ∀ j, w j ≤ M) :
    ‖∑ j : {a : n // a ≠ i}, (w j.val : ℂ) * ((A - z • 1)⁻¹ j.val j.val -
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j)‖ ≤
      M / z.im := by
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ :=
    ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
  let aᵢ : {a // a ≠ i} → ℂ := fun a ↦ A a.val i
  have hM_nn : 0 ≤ M := (hw_nn i).trans (hw_le i)
  have hB : (A.submatrix ((↑) : {a // a ≠ i} → n) (↑)).IsHermitian := hA.submatrix _
  have hdiff (j : {a // a ≠ i}) :
      (A - z • 1)⁻¹ j.val j.val - R' j j =
        (A - z • 1)⁻¹ i i * ((R' *ᵥ aᵢ) j * (star aᵢ ᵥ* R') j) := by
    have h := hA.inv_sub_smul_one_apply_minor hz.ne' i j j
    linear_combination h
  have hstar_norm (j : {a // a ≠ i}) : ‖(star aᵢ ᵥ* R') j‖ = ‖(R'ᴴ *ᵥ aᵢ) j‖ := by
    have hconj : star ((R'ᴴ *ᵥ aᵢ) j) = (star aᵢ ᵥ* R') j := by
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [← hconj, norm_star]
  set S : ℝ := 1 + ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ ^ 2
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : z.im * S ≤ ‖((A - z • 1)⁻¹ i i)⁻¹‖ :=
    (hA.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' i).symm.trans_le
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (norm_neg _)))
  have hGii_le : ‖(A - z • 1)⁻¹ i i‖ ≤ (z.im * S)⁻¹ := by
    rw [norm_inv] at hlow
    have him_pos := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
    exact (le_inv_comm₀ (mul_pos hz hS_pos)
      (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at him_pos)).mp hlow
  have hcs : ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖ ≤
      ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖(R' *ᵥ aᵢ) j‖) (fun j ↦ ‖(R'ᴴ *ᵥ aᵢ) j‖)
    have h2 := hB.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz.ne' aᵢ
    rw [h2] at h1
    have hsum_nn : 0 ≤ ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq_nn : 0 ≤ ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg ((∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖) -
      ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ ^ 2)]
  calc ‖∑ j : {a // a ≠ i}, (w j.val : ℂ) * ((A - z • 1)⁻¹ j.val j.val - R' j j)‖
      ≤ ∑ j : {a // a ≠ i}, ‖(w j.val : ℂ) * ((A - z • 1)⁻¹ j.val j.val - R' j j)‖ :=
          norm_sum_le _ _
    _ = ∑ j : {a // a ≠ i},
          w j.val * ‖(A - z • 1)⁻¹ i i‖ * (‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hdiff j, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hw_nn j.val), hstar_norm j]; ring
    _ ≤ ∑ j : {a // a ≠ i},
          M * ‖(A - z • 1)⁻¹ i i‖ * (‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hw_le j.val) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = M * ‖(A - z • 1)⁻¹ i i‖ * ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖ := by
        rw [← Finset.mul_sum]
    _ ≤ M * (z.im * S)⁻¹ * S := by
        have hS_ge : ∑ j : {a // a ≠ i}, ‖(R' *ᵥ aᵢ) j‖ * ‖(R'ᴴ *ᵥ aᵢ) j‖ ≤ S := by
          dsimp only [S]; linarith
        refine mul_le_mul (mul_le_mul_of_nonneg_left hGii_le hM_nn) hS_ge
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (by positivity)
    _ = M / z.im := by field_simp [hz.ne', hS_pos.ne']

/-- Generalized Wigner Schur quadratic fluctuation
`A_{ii} - (a_iᴴ G^{(i)} a_i - ∑_{j≠i} S_{ij} G^{(i)}_{jj})`. -/
def wignerQuadFluct (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) : ℂ :=
  A i i -
    (star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
          fun a : {a // a ≠ i} ↦ A a.val i) -
      ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j)

/-- Definitional expansion of `ProbabilityTheory.wignerQuadFluct`. -/
theorem wignerQuadFluct_def (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) :
    wignerQuadFluct A S z i = A i i -
      (star (fun a : {a // a ≠ i} ↦ A a.val i) ⬝ᵥ
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
            fun a : {a // a ≠ i} ↦ A a.val i) -
        ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j) := (rfl)

/-- Weighted leave-one-out minor shift `∑_{j ≠ i} S_{ij} (G_{jj} - G^{(i)}_{jj})`. -/
def wignerMinorShift (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) : ℂ :=
  ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
    ((A - z • 1)⁻¹ j.val j.val -
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j)

/-- Definitional expansion of `ProbabilityTheory.wignerMinorShift`. -/
theorem wignerMinorShift_def (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) :
    wignerMinorShift A S z i = ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
      ((A - z • 1)⁻¹ j.val j.val -
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j) := (rfl)

/-- Total generalized Wigner self-consistent error
`r_i = wignerQuadFluct + wignerMinorShift + S_{ii} G_{ii}`. -/
def wignerSchurError (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) : ℂ :=
  wignerQuadFluct A S z i + wignerMinorShift A S z i + (S i i : ℂ) * (A - z • 1)⁻¹ i i

/-- Definitional expansion of `ProbabilityTheory.wignerSchurError`. -/
theorem wignerSchurError_def (A : Matrix n n ℂ) (S : n → n → ℝ) (z : ℂ) (i : n) :
    wignerSchurError A S z i =
      wignerQuadFluct A S z i + wignerMinorShift A S z i +
        (S i i : ℂ) * (A - z • 1)⁻¹ i i := (rfl)

/-- Exact generalized Wigner self-consistent equation
`G_{ii} (z + ∑_j S_{ij} G_{jj} - wignerSchurError A S z i) = -1`. -/
theorem resolvent_diag_mul_selfConsistent_eq_neg_one {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (S : n → n → ℝ) {z : ℂ} (hz : 0 < z.im) (i : n) :
    (A - z • 1)⁻¹ i i *
      (z + (∑ j : n, (S i j : ℂ) * (A - z • 1)⁻¹ j j) - wignerSchurError A S z i) = -1 := by
  have him := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
  have hGii_ne : (A - z • 1)⁻¹ i i ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hinv := hA.inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') i
  have hsum_split : ∑ j : n, (S i j : ℂ) * (A - z • 1)⁻¹ j j =
      (S i i : ℂ) * (A - z • 1)⁻¹ i i +
        ∑ j : {a // a ≠ i}, (S i j.val : ℂ) * (A - z • 1)⁻¹ j.val j.val :=
    (sum_compl_singleton_add i fun j ↦ (S i j : ℂ) * (A - z • 1)⁻¹ j j).symm
  have hshift_sum : ∑ j : {a // a ≠ i}, (S i j.val : ℂ) * (A - z • 1)⁻¹ j.val j.val -
      wignerMinorShift A S z i =
      ∑ j : {a // a ≠ i}, (S i j.val : ℂ) *
        (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j := by
    rw [wignerMinorShift_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinside : z + (∑ j : n, (S i j : ℂ) * (A - z • 1)⁻¹ j j) - wignerSchurError A S z i =
      -((A - z • 1)⁻¹ i i)⁻¹ := by
    rw [wignerSchurError_def, wignerQuadFluct_def, hsum_split, hinv, Matrix.minorResolvent_def]
    linear_combination hshift_sum
  rw [hinside, mul_neg, mul_inv_cancel₀ hGii_ne]

/-- Sharp quadratic minor-shift bound for real symmetric Hermitian matrices from row-sum bounds:
if `∀ j ≠ i, ‖(G^{(i)} *ᵥ a_i) j‖ ≤ B √(Im G^{(i)}_{jj} / z.im)` and `0 ≤ S i j ≤ M`, then
`‖wignerMinorShift A S z i‖ ≤ ‖G_{ii}‖ * M * B^2 * (Im tr G^{(i)} / z.im)`. -/
theorem norm_wignerMinorShift_le_of_offDiag_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hR : ∀ a b, (A a b).im = 0) (S : n → n → ℝ) {z : ℂ} (hz : 0 < z.im) (i : n)
    {M B : ℝ} (hS_nn : ∀ j, 0 ≤ S i j) (hS_le : ∀ j, S i j ≤ M)
    (hoff : ∀ j : {a : n // a ≠ i},
      ‖∑ a : {a : n // a ≠ i},
          (((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j a *
            A a.val i‖ ≤
        B * Real.sqrt
          (((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹) j j).im /
            z.im)) :
    ‖wignerMinorShift A S z i‖ ≤
      ‖(A - z • 1)⁻¹ i i‖ * M * B ^ 2 *
        ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹).trace.im /
          z.im) := by
  let Bmat : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (Bmat - z • 1)⁻¹
  let aᵢ : {a // a ≠ i} → ℂ := fun a ↦ A a.val i
  have hB_herm : Bmat.IsHermitian := hA.submatrix _
  have hB_real : ∀ a b, (Bmat a b).im = 0 := fun a b ↦ hR a.val b.val
  have hR'_t : R'ᵀ = R' := resolvent_transpose_of_realSym hB_herm hB_real z
  have hM_nn : 0 ≤ M := (hS_nn i).trans (hS_le i)
  have hsym_vec (j : {a // a ≠ i}) : (star aᵢ ᵥ* R') j = (R' *ᵥ aᵢ) j := by
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hstar : star (aᵢ a) = aᵢ a := Complex.conj_eq_iff_im.mpr (hR a.val i)
    have hRa : R' a j = R' j a := by
      have := congrFun (congrFun hR'_t j) a
      simpa [Matrix.transpose_apply] using this
    rw [Pi.star_apply, hstar, hRa, mul_comm]
  have hdiff_norm (j : {a // a ≠ i}) :
      ‖(A - z • 1)⁻¹ j.val j.val - R' j j‖ ≤
        ‖(A - z • 1)⁻¹ i i‖ * B ^ 2 * ((R' j j).im / z.im) := by
    have h1 : (A - z • 1)⁻¹ j.val j.val - R' j j = (A - z • 1)⁻¹ i i * ((R' *ᵥ aᵢ) j) ^ 2 := by
      have h := hA.inv_sub_smul_one_apply_minor hz.ne' i j j
      change (A - z • 1)⁻¹ j.val j.val =
          R' j j + (A - z • 1)⁻¹ i i * ((R' *ᵥ aᵢ) j * (star aᵢ ᵥ* R') j)
        at h
      rw [hsym_vec j] at h
      linear_combination h
    have him_nn : 0 ≤ (R' j j).im / z.im :=
      div_nonneg (hB_herm.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j).le hz.le
    have hsq : ‖(R' *ᵥ aᵢ) j‖ ^ 2 ≤ B ^ 2 * ((R' j j).im / z.im) := by
      calc ‖(R' *ᵥ aᵢ) j‖ ^ 2
          ≤ (B * Real.sqrt ((R' j j).im / z.im)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hoff j) 2
        _ = B ^ 2 * ((R' j j).im / z.im) := by rw [mul_pow, Real.sq_sqrt him_nn]
    rw [h1, norm_mul, norm_pow]
    calc ‖(A - z • 1)⁻¹ i i‖ * ‖(R' *ᵥ aᵢ) j‖ ^ 2
        ≤ ‖(A - z • 1)⁻¹ i i‖ * (B ^ 2 * ((R' j j).im / z.im)) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = ‖(A - z • 1)⁻¹ i i‖ * B ^ 2 * ((R' j j).im / z.im) := by ring
  rw [wignerMinorShift_def]
  calc ‖∑ j : {a // a ≠ i}, (S i j.val : ℂ) * ((A - z • 1)⁻¹ j.val j.val - R' j j)‖
      ≤ ∑ j : {a // a ≠ i}, ‖(S i j.val : ℂ) * ((A - z • 1)⁻¹ j.val j.val - R' j j)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : {a // a ≠ i}, M * (‖(A - z • 1)⁻¹ i i‖ * B ^ 2 * ((R' j j).im / z.im)) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn j.val)]
          exact mul_le_mul (hS_le j.val) (hdiff_norm j) (norm_nonneg _) hM_nn
    _ = ‖(A - z • 1)⁻¹ i i‖ * M * B ^ 2 * (∑ j : {a // a ≠ i}, (R' j j).im / z.im) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ‖(A - z • 1)⁻¹ i i‖ * M * B ^ 2 * (R'.trace.im / z.im) := by
        rw [← Finset.sum_div]
        simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]

end DeterministicSchur

/-! ### 2. Upper-triangular indexing, continuity, and coarse entrywise tail -/

section UpperIdxAndTail

/-- Canonical upper-triangular index associated with an unordered pair `(i, j)`. -/
def upperIdx {N : ℕ} (i j : Fin N) : {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Definitional expansion of `ProbabilityTheory.upperIdx`. -/
theorem upperIdx_def {N : ℕ} (i j : Fin N) :
    upperIdx i j = if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := (rfl)

/-- Symmetry of `upperIdx`. -/
theorem upperIdx_comm {N : ℕ} (i j : Fin N) : upperIdx i j = upperIdx j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [upperIdx_def, hij.le, not_le.mpr hij]
  · rfl
  · simp [upperIdx_def, hji.le, not_le.mpr hji]

/-- Entry evaluation of `symMatrixOfUpper` via `upperIdx`. -/
@[simp]
theorem symMatrixOfUpper_apply_eq_upperIdx {N : ℕ}
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (i j : Fin N) :
    symMatrixOfUpper x i j = (x (upperIdx i j) : ℂ) := by
  rw [symMatrixOfUpper_def, upperIdx_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Continuity of the resolvent `x ↦ (symMatrixOfUpper x - z • 1)⁻¹` for `0 < z.im`. -/
@[fun_prop]
theorem continuous_resolvent_symMatrixOfUpper {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (symMatrixOfUpper x - z • 1)⁻¹ :=
  (continuous_pi fun p ↦ continuous_pi fun q ↦
    continuous_symMatrixOfUpper_apply p q).matrix_inv_sub_smul_one
    isHermitian_symMatrixOfUpper (by simpa using hz.ne')

/-- Continuity of the `i`-th principal minor resolvent of `symMatrixOfUpper x` for `0 < z.im`. -/
@[fun_prop]
theorem continuous_minorResolvent_symMatrixOfUpper {N : ℕ} {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (((symMatrixOfUpper x).submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ :=
  (continuous_pi fun p : {a : Fin N // a ≠ i} ↦ continuous_pi fun q : {a : Fin N // a ≠ i} ↦
    continuous_symMatrixOfUpper_apply p.val q.val).matrix_inv_sub_smul_one
    (fun x ↦ (isHermitian_symMatrixOfUpper x).submatrix _) (by simpa using hz.ne')

/-- Coordinate projections on a finite product space inherit `HasSubgaussianMGF`. -/
theorem hasSubgaussianMGF_eval_pi {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (e : ι) (hν : HasSubgaussianMGF id K (ν e)) :
    HasSubgaussianMGF (fun x : ι → ℝ ↦ x e) K (Measure.pi ν) := by
  refine HasSubgaussianMGF.of_map (μ := Measure.pi ν) (X := id)
    (measurable_pi_apply e).aemeasurable ?_
  rwa [(measurePreserving_eval ν e).map_eq]

/-- Two-sided sub-Gaussian tail for a single coordinate under `Measure.pi ν`. -/
theorem measureReal_abs_eval_pi_ge_le {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (e : ι) (hν : HasSubgaussianMGF id K (ν e)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real {x : ι → ℝ | t ≤ |x e|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by
  have hsg := hasSubgaussianMGF_eval_pi ν e hν
  have hsub : {x : ι → ℝ | t ≤ |x e|} ⊆ {x | t ≤ x e} ∪ {x | t ≤ -(x e)} := fun x hx ↦ by
    simpa only [mem_ofPred_eq, mem_union, le_abs] using hx
  have hpos : (Measure.pi ν).real {x | t ≤ x e} ≤ Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by
    simpa only [neg_div] using hsg.measure_ge_le ht
  have hneg : (Measure.pi ν).real {x | t ≤ -(x e)} ≤ Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by
    simpa only [neg_div, Pi.neg_apply] using hsg.neg.measure_ge_le ht
  calc (Measure.pi ν).real {x : ι → ℝ | t ≤ |x e|}
      ≤ (Measure.pi ν).real {x | t ≤ x e} + (Measure.pi ν).real {x | t ≤ -(x e)} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) + Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by ring

/-- Entrywise union bound for `symMatrixOfUpper` under a sub-Gaussian product measure. -/
theorem measureReal_exists_norm_symMatrixOfUpper_ge_le {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | ∃ i j : Fin N, t ≤ ‖symMatrixOfUpper x i j‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by
  have hsub : {x | ∃ i j : Fin N, t ≤ ‖symMatrixOfUpper x i j‖} ⊆
      ⋃ e ∈ (Finset.univ : Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2}),
        {x | t ≤ |x e|} := by
    intro x ⟨i, j, hij⟩
    simp only [mem_iUnion, Finset.mem_univ, mem_ofPred_eq]
    refine ⟨upperIdx i j, ?_⟩
    simpa [symMatrixOfUpper_apply_eq_upperIdx, Complex.norm_real, Real.norm_eq_abs] using hij
  have hcard : (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast card_upperIdx_le_sq N
  calc (Measure.pi ν).real {x | ∃ i j : Fin N, t ≤ ‖symMatrixOfUpper x i j‖}
      ≤ (Measure.pi ν).real (⋃ e ∈ (Finset.univ : Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2}),
          {x | t ≤ |x e|}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (Measure.pi ν).real {x | t ≤ |x e|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) :=
        Finset.sum_le_sum fun e _ ↦ measureReal_abs_eval_pi_ge_le ν e (hν e) ht
    _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) *
          (2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ))))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ))))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (N : ℝ) ^ 2 * Real.exp (-(t ^ 2 / (2 * (K : ℝ)))) := by ring

/-- Deterministic Frobenius-based operator norm bound from an entrywise bound. -/
theorem l2_opNorm_symMatrixOfUpper_le_of_entry_le {N : ℕ}
    {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j : Fin N, ‖symMatrixOfUpper x i j‖ ≤ t) :
    ‖symMatrixOfUpper x‖ ≤ (N : ℝ) * t := by
  refine (l2_opNorm_complex_le_sqrt_sum_sq _).trans ?_
  have hsq : ∑ i : Fin N, ∑ j : Fin N, ‖symMatrixOfUpper x i j‖ ^ 2 ≤ ((N : ℝ) * t) ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, ‖symMatrixOfUpper x i j‖ ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, t ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = ((N : ℝ) * t) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

end UpperIdxAndTail

/-! ### 3. Product-space Fubini slice and self-normalized Schur concentration -/

section ConditionalSchur

/-- Master Fubini slice bound on `Measure.pi ν`: if every complement slice along `p` has
probability `≤ C`, then the total probability of a measurable set `s` is `≤ C`. -/
theorem measureReal_pi_le_of_slice {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ι → Prop) [DecidablePred p]
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ y : {i // ¬p i} → ℝ,
      (Measure.pi fun i : Subtype p ↦ ν i).real
        {u : Subtype p → ℝ |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p).symm (u, y) ∈ s} ≤ C) :
    (Measure.pi ν).real s ≤ C := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let μ₁ : Measure (Subtype p → ℝ) := Measure.pi fun i : Subtype p ↦ ν i
  let μ₂ : Measure ({i // ¬p i} → ℝ) := Measure.pi fun i : {i // ¬p i} ↦ ν i
  have hmp : MeasurePreserving e (Measure.pi ν) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd ν p
  have hs' : MeasurableSet (e.symm ⁻¹' s) := e.symm.measurable hs
  have hmeas_eq : (Measure.pi ν) s = (μ₁.prod μ₂) (e.symm ⁻¹' s) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable hs']
    congr 1; ext x; simp
  have hprod : (μ₁.prod μ₂) (e.symm ⁻¹' s) =
      ∫⁻ y, μ₁ {u | e.symm (u, y) ∈ s} ∂μ₂ := by
    rw [Measure.prod_apply_symm hs']
    rfl
  have hle_enn : (Measure.pi ν) s ≤ ENNReal.ofReal C := by
    rw [hmeas_eq, hprod]
    calc ∫⁻ y, μ₁ {u | e.symm (u, y) ∈ s} ∂μ₂
        ≤ ∫⁻ _y, ENNReal.ofReal C ∂μ₂ := lintegral_mono fun y ↦ by
          have hy := hslice y
          rw [measureReal_def] at hy
          exact (ENNReal.ofReal_toReal (measure_ne_top μ₁ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hy)
      _ = ENNReal.ofReal C * μ₂ univ := lintegral_const _
      _ = ENNReal.ofReal C := by rw [measure_univ, mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq (ENNReal.toReal_ofReal hC)

/-- Normalized imaginary diagonal of the `i`-th minor resolvent, `Im(G^{(i)}_{jj}) / Im(z)`. -/
def minorImDiag {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) (i : Fin N)
    (j : {a : Fin N // a ≠ i}) : ℝ :=
  ((((symMatrixOfUpper x).submatrix (↑) (↑) :
      Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j).im / z.im

/-- Definitional expansion of `ProbabilityTheory.minorImDiag`. -/
theorem minorImDiag_def {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) (i : Fin N)
    (j : {a : Fin N // a ≠ i}) :
    minorImDiag x z i j =
      ((((symMatrixOfUpper x).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j).im / z.im := (rfl)

/-- Strict positivity of `minorImDiag` for `0 < z.im`. -/
theorem minorImDiag_pos {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) {z : ℂ}
    (hz : 0 < z.im) (i : Fin N) (j : {a : Fin N // a ≠ i}) :
    0 < minorImDiag x z i j := by
  rw [minorImDiag_def]
  have hB := (isHermitian_symMatrixOfUpper x).submatrix ((↑) : {a // a ≠ i} → Fin N)
  exact div_pos (hB.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j) hz

/-- Continuity of `minorImDiag` in `x` for `0 < z.im`. -/
@[fun_prop]
theorem continuous_minorImDiag {N : ℕ} {z : ℂ} (hz : 0 < z.im) (i : Fin N)
    (j : {a : Fin N // a ≠ i}) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ minorImDiag x z i j := by
  unfold minorImDiag
  have h1 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (((symMatrixOfUpper x).submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j :=
    (continuous_apply j).comp ((continuous_apply j).comp
      (continuous_minorResolvent_symMatrixOfUpper hz i))
  exact (Complex.continuous_im.comp h1).div_const z.im

/-- Normalized imaginary trace of the `i`-th minor resolvent, `Im(tr G^{(i)}) / Im(z)`. -/
def minorImTrace {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) (i : Fin N) : ℝ :=
  ((((symMatrixOfUpper x).submatrix (↑) (↑) :
      Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace).im / z.im

/-- Definitional expansion of `ProbabilityTheory.minorImTrace`. -/
theorem minorImTrace_def {N : ℕ} (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (z : ℂ) (i : Fin N) :
    minorImTrace x z i =
      ((((symMatrixOfUpper x).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace).im / z.im := (rfl)

/-- Strict positivity of `minorImTrace` for `2 ≤ N` and `0 < z.im`. -/
theorem minorImTrace_pos {N : ℕ} (hN : 2 ≤ N) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    0 < minorImTrace x z i := by
  rw [minorImTrace_def]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  have hne : (Finset.univ : Finset {a : Fin N // a ≠ i}).Nonempty := by
    by_cases hi : i.val = 0
    · refine ⟨⟨⟨1, by omega⟩, fun h ↦ ?_⟩, Finset.mem_univ _⟩
      have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨⟨⟨0, by omega⟩, fun h ↦ ?_⟩, Finset.mem_univ _⟩
      have := congrArg Fin.val h; dsimp at this; omega
  have hB := (isHermitian_symMatrixOfUpper x).submatrix ((↑) : {a // a ≠ i} → Fin N)
  exact div_pos (Finset.sum_pos (fun j _ ↦
    hB.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) j) hne) hz

/-- Continuity of `minorImTrace` in `x` for `0 < z.im`. -/
@[fun_prop]
theorem continuous_minorImTrace {N : ℕ} {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ minorImTrace x z i := by
  unfold minorImTrace
  have h1 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      ∑ j : {a // a ≠ i},
        ((((symMatrixOfUpper x).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j).im := by
    fun_prop
  have heq : (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      ((((symMatrixOfUpper x).submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹.trace).im / z.im) =
      fun x ↦ (∑ j : {a // a ≠ i},
        ((((symMatrixOfUpper x).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j).im) / z.im := by
    ext x; simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  rw [heq]
  exact h1.div_const z.im

private def rowOffDiagPred {N : ℕ} (i : Fin N)
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : Prop :=
  (e.val.1 = i ∨ e.val.2 = i) ∧ e.val.1 ≠ e.val.2

private instance instBggU1 {N : ℕ} (i : Fin N) : DecidablePred (rowOffDiagPred i) :=
  fun _ ↦ inferInstanceAs (Decidable ((_ = _ ∨ _ = _) ∧ _ ≠ _))

private lemma rowOffDiagPred_upperIdx {N : ℕ} (i : Fin N) (a : {a : Fin N // a ≠ i}) :
    rowOffDiagPred i (upperIdx i a.val) := by
  rw [upperIdx_def, rowOffDiagPred]
  split_ifs with h
  · exact ⟨Or.inl rfl, a.property.symm⟩
  · exact ⟨Or.inr rfl, a.property⟩

private lemma not_rowOffDiagPred_upperIdx_minor {N : ℕ} (i : Fin N)
    (a b : {a : Fin N // a ≠ i}) :
    ¬rowOffDiagPred i (upperIdx a.val b.val) := by
  rw [upperIdx_def, rowOffDiagPred]
  split_ifs with h
  · rintro ⟨h1 | h2, _⟩
    · exact a.property h1
    · exact b.property h2
  · rintro ⟨h1 | h2, _⟩
    · exact b.property h1
    · exact a.property h2

private lemma upperIdx_row_injective {N : ℕ} (i : Fin N) :
    Function.Injective (fun a : {a : Fin N // a ≠ i} ↦
      (⟨upperIdx i a.val, rowOffDiagPred_upperIdx i a⟩ : Subtype (rowOffDiagPred i))) := by
  intro a b hab
  have hval : upperIdx i a.val = upperIdx i b.val := congrArg Subtype.val hab
  have hpair : (upperIdx i a.val).val = (upperIdx i b.val).val := congrArg Subtype.val hval
  rw [upperIdx_def, upperIdx_def] at hpair
  split_ifs at hpair with ha hb hb
  · exact Subtype.ext (congrArg Prod.snd hpair)
  · exfalso; exact b.property (congrArg Prod.fst hpair).symm
  · exfalso; exact a.property (congrArg Prod.fst hpair)
  · exact Subtype.ext (congrArg Prod.fst hpair)

private lemma minor_eq_of_slice {N : ℕ} (i : Fin N)
    (u : Subtype (rowOffDiagPred i) → ℝ) (y : {e // ¬rowOffDiagPred i e} → ℝ) :
    ((symMatrixOfUpper
      ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ ℝ) (rowOffDiagPred i)).symm
          (u, y))).submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) =
    ((symMatrixOfUpper
      ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ ℝ) (rowOffDiagPred i)).symm
          (0, y))).submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) := by
  ext a b
  simp only [Matrix.submatrix_apply, symMatrixOfUpper_apply_eq_upperIdx]
  have hnot := not_rowOffDiagPred_upperIdx_minor i a b
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]

private lemma row_entry_of_slice {N : ℕ} (i : Fin N)
    (u : Subtype (rowOffDiagPred i) → ℝ) (y : {e // ¬rowOffDiagPred i e} → ℝ)
    (a : {a : Fin N // a ≠ i}) :
    symMatrixOfUpper
      ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ ℝ) (rowOffDiagPred i)).symm
          (u, y)) a.val i =
    (u ⟨upperIdx i a.val, rowOffDiagPred_upperIdx i a⟩ : ℂ) := by
  rw [symMatrixOfUpper_apply_eq_upperIdx, upperIdx_comm]
  have hp := rowOffDiagPred_upperIdx i a
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hp]

/-- **Self-normalized conditional off-diagonal linear Schur tail**:
with zero a-priori cutoff on `G^{(i)}`, for every `0 < K`, `0 < z.im`, `i`, `j ≠ i`, and `t ≥ 0`,
`P(‖∑_{a ≠ i} G^{(i)}_{ja} H_{ai}‖ ≥ t √(K Im(G^{(i)}_{jj}) / Im(z))) ≤ 4 exp(-t² / 4)`. -/
theorem measureReal_wignerOffDiagSum_selfNorm_ge_le {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) (j : {a : Fin N // a ≠ i}) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi ν).real
      {x | t * Real.sqrt ((K : ℝ) * minorImDiag x z i j) ≤
          ‖∑ a : {a // a ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j a *
                symMatrixOfUpper x a.val i‖} ≤
      4 * Real.exp (-(t ^ 2 / 4)) := by
  have hmeas : MeasurableSet
      {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        t * Real.sqrt ((K : ℝ) * minorImDiag x z i j) ≤
          ‖∑ a : {a // a ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j a *
                symMatrixOfUpper x a.val i‖} := by
    refine (isClosed_le ?_ ?_).measurableSet
    · exact continuous_const.mul
        ((continuous_const.mul (continuous_minorImDiag hz i j)).sqrt)
    · have hsum : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
          ∑ a : {a // a ≠ i},
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j a *
              symMatrixOfUpper x a.val i := by fun_prop
      exact hsum.norm
  refine measureReal_pi_le_of_slice ν (rowOffDiagPred i) hmeas (by positivity) fun y ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ ℝ) (rowOffDiagPred i)
  let μ₁ : Measure (Subtype (rowOffDiagPred i) → ℝ) :=
    Measure.pi fun r : Subtype (rowOffDiagPred i) ↦ ν r.val
  let x₀ := e.symm (0, y)
  let Bmat : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (symMatrixOfUpper x₀).submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (Bmat - z • 1)⁻¹
  have hB_herm : Bmat.IsHermitian := (isHermitian_symMatrixOfUpper x₀).submatrix _
  let emb : {a : Fin N // a ≠ i} → Subtype (rowOffDiagPred i) :=
    fun a ↦ ⟨upperIdx i a.val, rowOffDiagPred_upperIdx i a⟩
  let X : {a : Fin N // a ≠ i} → (Subtype (rowOffDiagPred i) → ℝ) → ℝ :=
    fun a u ↦ u (emb a)
  have hindep : iIndepFun X μ₁ :=
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).precomp
      (upperIdx_row_injective i)
  have hX : ∀ a : {a // a ≠ i}, HasSubgaussianMGF (X a) K μ₁ := fun a ↦
    hasSubgaussianMGF_eval_pi (fun r : Subtype (rowOffDiagPred i) ↦ ν r.val) (emb a) (hν
        (emb a).val)
  have hward : ∑ a : {a // a ≠ i}, ‖R' j a‖ ^ 2 = minorImDiag x₀ z i j :=
    sum_norm_resolvent_row_sq hB_herm hz j
  have hdiag_pos : 0 < minorImDiag x₀ z i j := minorImDiag_pos x₀ hz i j
  set c : ℝ := (K : ℝ) * minorImDiag x₀ z i j
  have hc_pos : 0 < c := mul_pos hK hdiag_pos
  have hset_eq : {u : Subtype (rowOffDiagPred i) → ℝ |
      e.symm (u, y) ∈ {x | t * Real.sqrt ((K : ℝ) * minorImDiag x z i j) ≤
        ‖∑ a : {a // a ≠ i},
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j a *
              symMatrixOfUpper x a.val i‖}} =
      {u | t * Real.sqrt c ≤ ‖∑ a : {a // a ≠ i}, R' j a * (X a u : ℂ)‖} := by
    ext u
    simp only [mem_ofPred_eq]
    have hm := minor_eq_of_slice i u y
    have hdiag_eq : minorImDiag (e.symm (u, y)) z i j = minorImDiag x₀ z i j := by
      simp only [minorImDiag_def]; exact congrArg (fun M ↦ ((M - z • 1)⁻¹ j j).im / z.im) hm
    have hsum_eq : ∑ a : {a // a ≠ i},
        (((symMatrixOfUpper (e.symm (u, y))).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j a *
          symMatrixOfUpper (e.symm (u, y)) a.val i =
        ∑ a : {a // a ≠ i}, R' j a * (X a u : ℂ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [row_entry_of_slice i u y a]
      have hM : (((symMatrixOfUpper (e.symm (u, y))).submatrix (↑) (↑) :
          Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ = R' := by
        exact congrArg (fun M ↦ (M - z • 1)⁻¹) hm
      rw [hM]
    rw [hdiag_eq, hsum_eq]
  rw [hset_eq]
  have htail := measureReal_norm_sum_mul_ofReal_ge_le hindep hX (fun a ↦ R' j a)
    (c := c) (t := t * Real.sqrt c) (by rw [hward]) (by positivity)
  refine htail.trans_eq ?_
  congr 2
  rw [mul_pow, Real.sq_sqrt hc_pos.le]
  field_simp [hc_pos.ne']

/-- **Self-normalized conditional Hanson--Wright quadratic Schur tail**:
for `2 ≤ N`, `0 < K`, `0 < z.im`, `i : Fin N`, and `64 ≤ u`, with zero cutoff on `G^{(i)}`,
`P(‖a_iᴴ G^{(i)} a_i - ∑ S_{ij} G^{(i)}_{jj}‖ ≥ u K √(Im(tr G^{(i)})/Im z)) ≤ 4 exp(-u/64)`. -/
theorem measureReal_wignerQuadForm_selfNorm_ge_le {N : ℕ} (hN : 2 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) {u : ℝ} (hu : 64 ≤ u) :
    (Measure.pi ν).real
      {x | u * (K : ℝ) * Real.sqrt (minorImTrace x z i) ≤
          ‖star (fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) ⬝ᵥ
              ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
                fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) -
            ∑ j : {a // a ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j‖} ≤
      4 * Real.exp (-(u / 64)) := by
  have hmeas : MeasurableSet
      {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ |
        u * (K : ℝ) * Real.sqrt (minorImTrace x z i) ≤
          ‖star (fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) ⬝ᵥ
              ((((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
                fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) -
            ∑ j : {a // a ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j‖} := by
    refine (isClosed_le ?_ ?_).measurableSet
    · exact continuous_const.mul (continuous_minorImTrace hz i).sqrt
    · have h1 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
          ∑ a : {a // a ≠ i}, star (symMatrixOfUpper x a.val i) *
            ∑ b : {a // a ≠ i},
              (((symMatrixOfUpper x).submatrix (↑) (↑) :
                Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ a b *
                symMatrixOfUpper x b.val i := by fun_prop
      have h2 : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
          ∑ j : {a // a ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j := by fun_prop
      exact (h1.sub h2).norm
  refine measureReal_pi_le_of_slice ν (rowOffDiagPred i) hmeas (by positivity) fun y ↦ ?_
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ ℝ) (rowOffDiagPred i)
  let μ₁ : Measure (Subtype (rowOffDiagPred i) → ℝ) :=
    Measure.pi fun r : Subtype (rowOffDiagPred i) ↦ ν r.val
  let x₀ := e.symm (0, y)
  let Bmat : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (symMatrixOfUpper x₀).submatrix (↑) (↑)
  let R' : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := (Bmat - z • 1)⁻¹
  have hB_herm : Bmat.IsHermitian := (isHermitian_symMatrixOfUpper x₀).submatrix _
  let emb : {a : Fin N // a ≠ i} → Subtype (rowOffDiagPred i) :=
    fun a ↦ ⟨upperIdx i a.val, rowOffDiagPred_upperIdx i a⟩
  let X : {a : Fin N // a ≠ i} → (Subtype (rowOffDiagPred i) → ℝ) → ℝ :=
    fun a v ↦ v (emb a)
  have hindep : iIndepFun X μ₁ :=
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).precomp
      (upperIdx_row_injective i)
  have hX : ∀ a : {a // a ≠ i}, HasSubgaussianMGF (X a) K μ₁ := fun a ↦
    hasSubgaussianMGF_eval_pi (fun r : Subtype (rowOffDiagPred i) ↦ ν r.val) (emb a) (hν
        (emb a).val)
  have hward : ∑ a : {a // a ≠ i}, ∑ b : {a // a ≠ i}, ‖R' a b‖ ^ 2 = minorImTrace x₀ z i :=
    sum_norm_resolvent_sq_eq hB_herm hz
  have hS_pos : 0 < minorImTrace x₀ z i := minorImTrace_pos hN x₀ hz i
  have hvar (j : {a // a ≠ i}) :
      ∫ v', X j v' ^ 2 ∂μ₁ = ∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) := by
    have hmp := measurePreserving_eval (fun r : Subtype (rowOffDiagPred i) ↦ ν r.val) (emb j)
    have hmap := integral_map (μ := μ₁) (φ := Function.eval (emb j)) (f := fun r : ℝ ↦ r ^ 2)
      (measurable_pi_apply (emb j)).aemeasurable
      (continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hset_eq : {v : Subtype (rowOffDiagPred i) → ℝ |
      e.symm (v, y) ∈ {x | u * (K : ℝ) * Real.sqrt (minorImTrace x z i) ≤
        ‖star (fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) ⬝ᵥ
            ((((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
              fun a : {a // a ≠ i} ↦ symMatrixOfUpper x a.val i) -
          ∑ j : {a // a ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) *
            (((symMatrixOfUpper x).submatrix (↑) (↑) :
              Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j j‖}} =
      {v | u * (K : ℝ) * Real.sqrt (minorImTrace x₀ z i) ≤
        ‖(∑ a : {a // a ≠ i}, ∑ b : {a // a ≠ i}, (X a v : ℂ) * R' a b * (X b v : ℂ)) -
          ∑ j : {a // a ≠ i}, ((∫ v', X j v' ^ 2 ∂μ₁ : ℝ) : ℂ) * R' j j‖} := by
    ext v
    simp only [mem_ofPred_eq]
    have hm := minor_eq_of_slice i v y
    have htr_eq : minorImTrace (e.symm (v, y)) z i = minorImTrace x₀ z i := by
      simp only [minorImTrace_def]
      exact congrArg (fun M ↦ ((M - z • 1)⁻¹.trace).im / z.im) hm
    have hM : (((symMatrixOfUpper (e.symm (v, y))).submatrix (↑) (↑) :
        Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ = R' :=
      congrArg (fun M ↦ (M - z • 1)⁻¹) hm
    have hquad_eq :
        star (fun a : {a // a ≠ i} ↦ symMatrixOfUpper (e.symm (v, y)) a.val i) ⬝ᵥ
          (R' *ᵥ fun a : {a // a ≠ i} ↦ symMatrixOfUpper (e.symm (v, y)) a.val i) =
        ∑ a : {a // a ≠ i}, ∑ b : {a // a ≠ i}, (X a v : ℂ) * R' a b * (X b v : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [row_entry_of_slice i v y a, row_entry_of_slice i v y b]
      simp [X, emb, mul_assoc]
    have hdiag_eq :
        ∑ j : {a // a ≠ i}, ((∫ r, r ^ 2 ∂(ν (upperIdx i j.val)) : ℝ) : ℂ) * R' j j =
        ∑ j : {a // a ≠ i}, ((∫ v', X j v' ^ 2 ∂μ₁ : ℝ) : ℂ) * R' j j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hvar j]
    rw [htr_eq, hM, hquad_eq, hdiag_eq]
  rw [hset_eq]
  exact measureReal_norm_complexQuadForm_sub_ge_le_of_ge hindep hX hK R' hS_pos hward.le hu

end ConditionalSchur

end ProbabilityTheory
