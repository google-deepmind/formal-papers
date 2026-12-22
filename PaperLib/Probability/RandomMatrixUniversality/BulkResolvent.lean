module

public import PaperLib.Probability.RandomMatrixUniversality.QuadraticTail
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Bulk Resolvent Schur Identities, Stability, and Fluctuation Events

Provides the deterministic Schur-complement and Ward-identity resolvent formulas, the uniform
`ℓ^∞` stability estimate for the bulk self-consistent operator `1 - m_sc(z)² • S`, and the
single-point high-probability fluctuation event `IsGoodFluctAt` with polynomial Markov tails
for complex asymptotic generalized Wigner matrices.

## Main declarations

* `Matrix.IsHermitian.inv_sub_smul_one_apply_offDiag_row`,
  `Matrix.IsHermitian.inv_sub_smul_one_apply_offDiag_col`,
  `Matrix.IsHermitian.inv_sub_smul_one_apply_sub_minor_eq`,
  `Matrix.IsHermitian.inv_sub_smul_one_apply_offDiag_two`,
  `Matrix.IsHermitian.sum_norm_inv_sub_smul_one_apply_mul_le`,
  `Matrix.IsHermitian.sum_sum_norm_inv_sub_smul_one_sq_eq`,
  `Matrix.IsHermitian.diag_schur_inv_diff_eq`: deterministic Schur and Ward resolvent identities.
* `ProbabilityTheory.bulkDomain`: bulk local-law spectral rectangle around `E ∈ (-2, 2)`.
* `ProbabilityTheory.bulk_norm_resolventTransform_ge`,
  `ProbabilityTheory.bulk_norm_one_sub_sq_resolventTransform_ge`,
  `ProbabilityTheory.bulk_selfConsistent_stability_bound`: uniform bulk stability estimates.
* `ProbabilityTheory.IsGoodFluctAt`, `ProbabilityTheory.measureReal_not_isGoodFluctAt_le`:
  single-point quadratic-form fluctuation event and `N^2 / t^{2p}` tail bound.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

/-! ### Section 1: Deterministic Schur-complement and Ward-identity resolvent formulas -/

namespace Matrix.IsHermitian
section DeterministicSchur

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

private abbrev MIdx (n : Type*) (i : n) : Type _ := {a : n // a ≠ i}

private abbrev MIdx2 (n : Type*) (i j : n) : Type _ := {a : n // a ≠ i ∧ a ≠ j}

private abbrev pMin (A : Matrix n n ℂ) (i : n) : Matrix (MIdx n i) (MIdx n i) ℂ :=
  A.submatrix (↑) (↑)

private abbrev pMin2 (A : Matrix n n ℂ) (i j : n) : Matrix (MIdx2 n i j) (MIdx2 n i j) ℂ :=
  A.submatrix (↑) (↑)

/-- Splitting a finite sum over `n` into the `i`-th term and the complement `{a : n // a ≠ i}`. -/
theorem sum_compl_add {M : Type*} [AddCommMonoid M] (i : n) (f : n → M) :
    f i + ∑ j : {a : n // a ≠ i}, f j.val = ∑ x, f x :=
  (Fintype.sum_eq_add_sum_subtype_ne f i).symm

/-- Entrywise `1 / Im z` bound for the resolvent of a Hermitian matrix. -/
theorem norm_inv_sub_smul_one_apply_le_inv_im (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i j : n) :
    ‖(A - z • 1)⁻¹ i j‖ ≤ (z.im)⁻¹ := by
  have hop := hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
  exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans hop

/-- **One-index off-diagonal Schur identity (row form):**
`R i j = -R i i * ∑_{k ≠ i} A i k * R⁽ⁱ⁾ k j`. -/
theorem inv_sub_smul_one_apply_offDiag_row (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ i j.val =
      -(A - z • 1)⁻¹ i i * ∑ k : {a : n // a ≠ i},
        A i k.val * ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ k j := by
  have hsub : pMin (A - z • 1) i = pMin A i - z • 1 := by
    ext a b; simp [pMin, Matrix.one_apply, Subtype.ext_iff]
  have hu := (isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (isUnit_iff_isUnit_det _).mp
    ((hA.submatrix ((↑) : MIdx n i → n)).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hinv_right : pMin (A - z • 1) i * (pMin A i - z • 1)⁻¹ = 1 := by
    rw [hsub]; exact Matrix.mul_nonsing_inv _ hu'
  have hmul_left : (A - z • 1)⁻¹ * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  let R := (A - z • 1)⁻¹
  let R' := (pMin A i - z • 1)⁻¹
  have hsys : (fun l : MIdx n i ↦ R i l.val) ᵥ* pMin (A - z • 1) i =
      -(R i i • fun m : MIdx n i ↦ A i m.val) := by
    ext m
    have hm := congrFun (congrFun hmul_left i) m.val
    rw [Matrix.mul_apply, ← sum_compl_add i,
      show (A - z • 1) i m.val = A i m.val by simp [m.property.symm],
      show (1 : Matrix n n ℂ) i m.val = 0 by simp [m.property.symm]] at hm
    change ∑ l : MIdx n i, R i l.val * (A - z • 1) l.val m.val = -(R i i * A i m.val)
    linear_combination hm
  have hrow : (fun l : MIdx n i ↦ R i l.val) =
      -(R i i • ((fun m : MIdx n i ↦ A i m.val) ᵥ* R')) := by
    calc (fun l : MIdx n i ↦ R i l.val)
        = (fun l ↦ R i l.val) ᵥ* (pMin (A - z • 1) i * R') := by rw [hinv_right, vecMul_one]
      _ = ((fun l ↦ R i l.val) ᵥ* pMin (A - z • 1) i) ᵥ* R' := (vecMul_vecMul _ _ _).symm
      _ = -(R i i • ((fun m : MIdx n i ↦ A i m.val) ᵥ* R')) := by rw [hsys, neg_vecMul, smul_vecMul]
  have hj := congrFun hrow j
  simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, neg_mul] using hj

/-- **One-index off-diagonal Schur identity (column form):**
`R j i = -R i i * ∑_{k ≠ i} R⁽ⁱ⁾ j k * A k i`. -/
theorem inv_sub_smul_one_apply_offDiag_col (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ j.val i =
      -(A - z • 1)⁻¹ i i * ∑ k : {a : n // a ≠ i},
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j k * A k.val i := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hrow := hA.inv_sub_smul_one_apply_offDiag_row hzc i j
  have h1 : (A - z • 1)⁻¹ j.val i = conj ((A - conj z • 1)⁻¹ i j.val) := by
    have hc := congrFun (congrFun (hA.conjTranspose_inv_sub_smul_one (conj z)) j.val) i
    simpa only [conjTranspose_apply, conj_conj, Complex.star_def] using hc.symm
  have h2 : (A - z • 1)⁻¹ i i = conj ((A - conj z • 1)⁻¹ i i) := by
    have hc := congrFun (congrFun (hA.conjTranspose_inv_sub_smul_one (conj z)) i) i
    simpa only [conjTranspose_apply, conj_conj, Complex.star_def] using hc.symm
  have h3 (k : MIdx n i) :
      (pMin A i - z • 1)⁻¹ j k = conj ((pMin A i - conj z • 1)⁻¹ k j) := by
    have hc := congrFun (congrFun
      ((hA.submatrix ((↑) : MIdx n i → n)).conjTranspose_inv_sub_smul_one (conj z)) j) k
    simpa only [conjTranspose_apply, conj_conj, Complex.star_def] using hc.symm
  rw [h1, hrow, map_mul, map_neg, ← h2, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, mul_comm, ← h3 k]
  congr 1
  simpa [Complex.star_def] using hA.apply k.val i

/-- **Rank-one minor resolvent difference:**
`R j k - R⁽ⁱ⁾ j k = R j i * R i k / R i i`. -/
theorem inv_sub_smul_one_apply_sub_minor_eq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j k : {a : n // a ≠ i}) :
    (A - z • 1)⁻¹ j.val k.val -
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ j k =
      (A - z • 1)⁻¹ j.val i * (A - z • 1)⁻¹ i k.val / (A - z • 1)⁻¹ i i := by
  have hRii_ne : (A - z • 1)⁻¹ i i ≠ 0 := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have him := hA.im_inv_sub_smul_one_apply_self_pos (z := conj z)
        (by simpa using neg_pos.mpr hneg) i
      rw [← hA.conjTranspose_inv_sub_smul_one z, conjTranspose_apply] at him
      exact fun h0 ↦ by simp [h0] at him
    · have him := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hpos) i
      exact fun h0 ↦ by simp [h0] at him
  have hmin := hA.inv_sub_smul_one_apply_minor hz i j k
  have hcol := hA.inv_sub_smul_one_apply_offDiag_col hz i j
  have hrow := hA.inv_sub_smul_one_apply_offDiag_row hz i k
  have hrow_star : (star (fun a : MIdx n i ↦ A a.val i) ᵥ* (pMin A i - z • 1)⁻¹) k =
      ∑ l : MIdx n i, A i l.val * (pMin A i - z • 1)⁻¹ l k := by
    simp only [vecMul, dotProduct, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← hA.apply i l.val]; rfl
  rw [hrow_star] at hmin
  change (A - z • 1)⁻¹ j.val k.val - (pMin A i - z • 1)⁻¹ j k = _
  rw [hmin, add_sub_cancel_left, hcol, hrow]
  change (A - z • 1)⁻¹ i i *
      ((∑ l : MIdx n i, (pMin A i - z • 1)⁻¹ j l * A l.val i) *
        (∑ l : MIdx n i, A i l.val * (pMin A i - z • 1)⁻¹ l k)) = _
  field_simp [hRii_ne]

/-- **Two-index off-diagonal Schur identity** for `i ≠ j`:
`R i j = -R i i * R⁽ⁱ⁾ j j * (A i j - ∑_{k, l ∉ {i, j}} A i k * R⁽ⁱʲ⁾ k l * A l j)`. -/
theorem inv_sub_smul_one_apply_offDiag_two (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {i j : n} (hij : i ≠ j) :
    (A - z • 1)⁻¹ i j =
      -(A - z • 1)⁻¹ i i *
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹
          ⟨j, hij.symm⟩ ⟨j, hij.symm⟩ *
        (A i j - ∑ k : {a : n // a ≠ i ∧ a ≠ j}, ∑ l : {a : n // a ≠ i ∧ a ≠ j},
          A i k.val *
            ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i ∧ a ≠ j} {a // a ≠ i ∧ a ≠ j} ℂ) -
              z • 1)⁻¹ k l *
            A l.val j) := by
  let j' : MIdx n i := ⟨j, hij.symm⟩
  let A' := pMin A i
  have hA' : A'.IsHermitian := hA.submatrix ((↑) : MIdx n i → n)
  let R' := (A' - z • 1)⁻¹
  let e : MIdx (MIdx n i) j' ≃ MIdx2 n i j :=
    { toFun := fun k ↦ ⟨k.val.val, k.val.property, fun h ↦ k.property (Subtype.ext h)⟩
      invFun := fun k ↦ ⟨⟨k.val, k.property.1⟩, fun h ↦ k.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub_eq : pMin A' j' = (pMin2 A i j).submatrix e e := by ext a b; rfl
  have hinv_e (k l : MIdx (MIdx n i) j') :
      (pMin A' j' - z • 1)⁻¹ k l = (pMin2 A i j - z • 1)⁻¹ (e k) (e l) := by
    have hmat : pMin A' j' - z • 1 = (pMin2 A i j - z • 1).submatrix e e := by
      rw [hsub_eq]; ext a b; simp [Matrix.one_apply, e.injective.eq_iff]
    rw [hmat, Matrix.inv_submatrix_equiv]
    rfl
  have h1 := hA.inv_sub_smul_one_apply_offDiag_row hz i j'
  rw [← sum_compl_add j' (fun k : MIdx n i ↦ A i k.val * R' k j')] at h1
  have hcol (k : MIdx (MIdx n i) j') :
      R' k.val j' = -R' j' j' * ∑ l : MIdx (MIdx n i) j',
        (pMin A' j' - z • 1)⁻¹ k l * A l.val.val j :=
    hA'.inv_sub_smul_one_apply_offDiag_col hz j' k
  have hsum_eq :
      ∑ k : MIdx (MIdx n i) j', A i k.val.val * R' k.val j' =
        -R' j' j' * ∑ k : MIdx2 n i j, ∑ l : MIdx2 n i j,
          A i k.val * (pMin2 A i j - z • 1)⁻¹ k l * A l.val j := by
    calc ∑ k : MIdx (MIdx n i) j', A i k.val.val * R' k.val j'
        = ∑ k : MIdx (MIdx n i) j', A i k.val.val * (-R' j' j' *
            ∑ l : MIdx (MIdx n i) j', (pMin A' j' - z • 1)⁻¹ k l * A l.val.val j) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]
      _ = -R' j' j' * ∑ k : MIdx (MIdx n i) j', ∑ l : MIdx (MIdx n i) j',
            A i k.val.val * (pMin A' j' - z • 1)⁻¹ k l * A l.val.val j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, mul_comm (A i k.val.val), mul_assoc, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = -R' j' j' * ∑ k : MIdx2 n i j, ∑ l : MIdx2 n i j,
            A i k.val * (pMin2 A i j - z • 1)⁻¹ k l * A l.val j := by
          congr 1
          refine Fintype.sum_equiv e _ _ fun k ↦ ?_
          refine Fintype.sum_equiv e _ _ fun l ↦ ?_
          rw [hinv_e k l]; rfl
  change (A - z • 1)⁻¹ i j = -(A - z • 1)⁻¹ i i * R' j' j' *
    (A i j - ∑ k : MIdx2 n i j, ∑ l : MIdx2 n i j,
      A i k.val * (pMin2 A i j - z • 1)⁻¹ k l * A l.val j)
  rw [show (A - z • 1)⁻¹ i j = (A - z • 1)⁻¹ i j'.val from rfl, h1, hsum_eq]
  ring

/-- **Row-column Ward bound:** `∑_{k ≠ i} ‖R k i * R i k‖ ≤ Im (R i i) / Im z`. -/
theorem sum_norm_inv_sub_smul_one_apply_mul_le (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : n) :
    ∑ k : {a : n // a ≠ i}, ‖(A - z • 1)⁻¹ k.val i * (A - z • 1)⁻¹ i k.val‖ ≤
      ((A - z • 1)⁻¹ i i).im / z.im := by
  have hrow : ∑ k : n, ‖(A - z • 1)⁻¹ i k‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
    simpa using hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz.ne') i
  have hcol : ∑ k : n, ‖(A - z • 1)⁻¹ k i‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
    have hsym := hA.sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq hz.ne' (Pi.single i 1)
    have h1 : ∀ k : n, ((A - z • 1)⁻¹ *ᵥ Pi.single i 1) k = (A - z • 1)⁻¹ k i := fun k ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : ∀ k : n, ((A - z • 1)⁻¹ᴴ *ᵥ Pi.single i 1) k = conj ((A - z • 1)⁻¹ i k) := fun k ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
    simp_rw [h1, h2, Complex.norm_conj] at hsym
    rw [← hsym, hrow]
  have hle : ∑ k : MIdx n i, ‖(A - z • 1)⁻¹ k.val i * (A - z • 1)⁻¹ i k.val‖ ≤
      ∑ k : n, ‖(A - z • 1)⁻¹ k i‖ * ‖(A - z • 1)⁻¹ i k‖ := by
    simp_rw [norm_mul]
    rw [← sum_compl_add i (fun k ↦ ‖(A - z • 1)⁻¹ k i‖ * ‖(A - z • 1)⁻¹ i k‖)]
    linarith [mul_nonneg (norm_nonneg ((A - z • 1)⁻¹ i i)) (norm_nonneg ((A - z • 1)⁻¹ i i))]
  refine hle.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : n ↦ ‖(A - z • 1)⁻¹ k i‖) (fun k : n ↦ ‖(A - z • 1)⁻¹ i k‖)
  rw [hcol, hrow, ← sq] at hcs
  have hnn : 0 ≤ ((A - z • 1)⁻¹ i i).im / z.im :=
    div_nonneg (by simpa using (hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i).le)
      hz.le
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    mul_nonneg (norm_nonneg ((A - z • 1)⁻¹ k i)) (norm_nonneg ((A - z • 1)⁻¹ i k))]

/-- **Frobenius Ward identity:** `∑_{k, l} ‖R k l‖² = Im (Tr R) / Im z`. -/
theorem sum_sum_norm_inv_sub_smul_one_sq_eq (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ∑ k : n, ∑ l : n, ‖(A - z • 1)⁻¹ k l‖ ^ 2 = ((A - z • 1)⁻¹.trace).im / z.im := by
  have hrow (k : n) : ∑ l : n, ‖(A - z • 1)⁻¹ k l‖ ^ 2 = ((A - z • 1)⁻¹ k k).im / z.im := by
    simpa using hA.sum_norm_inv_sub_smul_one_apply_sq (by simpa using hz) k
  simp_rw [hrow, ← Finset.sum_div, ← Complex.im_sum]
  rfl

/-- Splitting the minor Schur quadratic form into its variance-weighted diagonal sum,
centered diagonal fluctuation, and off-diagonal quadratic form. -/
theorem schur_quadForm_split (A : Matrix n n ℂ) (i : n)
    (R' : Matrix {a : n // a ≠ i} {a : n // a ≠ i} ℂ) (S : n → n → ℝ) :
    star (fun a : {a : n // a ≠ i} ↦ A a.val i) ⬝ᵥ (R' *ᵥ fun a : {a : n // a ≠ i} ↦ A a.val i) =
      (∑ k : {a : n // a ≠ i}, (S k.val i : ℂ) * R' k k) +
      (∑ k : {a : n // a ≠ i}, R' k k * ((‖A k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)) +
      (∑ k : {a : n // a ≠ i}, ∑ l ∈ Finset.univ.erase k, star
          (A k.val i) * R' k l * A l.val i) := by
  have h1 : star (fun a : {a : n // a ≠ i} ↦ A a.val i) ⬝ᵥ
        (R' *ᵥ fun a : {a : n // a ≠ i} ↦ A a.val i) =
      ∑ k : {a : n // a ≠ i}, ∑ l : {a : n // a ≠ i}, star (A k.val i) * R' k l * A l.val i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1]
  have h2 := randomQuadForm_eq_sum_diag_add_offDiagQuadForm R'
    (fun (k : {a : n // a ≠ i}) (_ : Unit) ↦ A k.val i) ()
  rw [randomQuadForm_def, offDiagQuadForm_def] at h2
  rw [h2]; congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnorm_sq : star (A k.val i) * A k.val i = ((‖A k.val i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hmul : star (A k.val i) * R' k k * A k.val i = R' k k * ((‖A k.val i‖ ^ 2 : ℝ) : ℂ) := by
    linear_combination R' k k * hnorm_sq
  rw [hmul, Complex.ofReal_sub]; ring

/-- Exact Schur-complement expansion of `m_sc(z)⁻¹ - (G i i)⁻¹` for a Hermitian matrix `A`
and symmetric variance matrix `S`. -/
theorem diag_schur_inv_diff_eq (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (S : n → n → ℝ) (hS_symm : ∀ a b, S a b = S b a) (i : n) :
    let G := (A - z • 1)⁻¹
    let R' := ((A.submatrix (↑) (↑) : Matrix {a : n // a ≠ i} {a : n // a ≠ i} ℂ) - z • 1)⁻¹
    let m := resolventTransform (semicircleReal 0 1) z
    m⁻¹ - (G i i)⁻¹ =
      (∑ k : n, (S i k : ℂ) * (G k k - m)) +
      m * ((∑ k : n, S i k - 1 : ℝ) : ℂ) -
      (S i i : ℂ) * G i i - A i i -
      (∑ k : {a : n // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)) +
      (∑ k : {a : n // a ≠ i}, R' k k * ((‖A k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)) +
      (∑ k : {a : n // a ≠ i}, ∑ l ∈ Finset.univ.erase k, star
          (A k.val i) * R' k l * A l.val i) := by
  intro G R' m
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_inv : m⁻¹ = -z - m := by
    have h0 := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h0
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h0
    exact mul_right_cancel₀ hm_ne (by rw [inv_mul_cancel₀ hm_ne]; linear_combination h0)
  have hinv := hA.inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') i
  have hminor_sub (k : {a : n // a ≠ i}) : R' k k =
      G k.val k.val - G k.val i * G i k.val / G i i := by
    have := hA.inv_sub_smul_one_apply_sub_minor_eq hz.ne' i k k
    change G k.val k.val - R' k k = G k.val i * G i k.val / G i i at this
    linear_combination -this
  have hS_minor :
      ∑ k : {a : n // a ≠ i}, (S k.val i : ℂ) * R' k k =
        (∑ k : {a : n // a ≠ i}, (S i k.val : ℂ) * G k.val k.val) -
        (∑ k : {a : n // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hminor_sub k, hS_symm k.val i]; ring
  have hS_full : ∑ k : {a : n // a ≠ i}, (S i k.val : ℂ) * G k.val k.val =
      (∑ k : n, (S i k : ℂ) * (G k k - m)) + m * (1 + ((∑ k : n, S i k - 1 : ℝ) : ℂ)) -
        (S i i : ℂ) * G i i := by
    have hsum := sum_compl_add i (fun k : n ↦ (S i k : ℂ) * G k k)
    have h2 : ∑ k : n, (S i k : ℂ) * G k k =
        (∑ k : n, (S i k : ℂ) * (G k k - m)) + m * ∑ k : n, (S i k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∑ k : n, (S i k : ℂ) = 1 + ((∑ k : n, S i k - 1 : ℝ) : ℂ) := by
      push_cast; ring
    linear_combination hsum + h2 + m * h3
  change m⁻¹ - ((A - z • 1)⁻¹ i i)⁻¹ = _
  rw [hm_inv, hinv, Matrix.minorResolvent_def, schur_quadForm_split A i R' S, hS_minor, hS_full]
  ring

end DeterministicSchur
end Matrix.IsHermitian

/-! ### Section 2: Bulk stability of `m_sc(z)` and the `ℓ^∞` stability operator `1 - m² • S` -/

namespace ProbabilityTheory

/-- Bulk local-law spectral domain `[E - κ, E + κ] × [N^{-1+δ₀}, 2]` with `κ = (2 - |E|) / 2`. -/
def bulkDomain (E : ℝ) (N : ℕ) (δ₀ : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - E| ≤ (2 - |E|) / 2 ∧ (N : ℝ) ^ (-(1 : ℝ) + δ₀) ≤ z.im ∧ z.im ≤ 2}

/-- Definitional expansion of `ProbabilityTheory.bulkDomain`. -/
theorem bulkDomain_def (E : ℝ) (N : ℕ) (δ₀ : ℝ) :
    bulkDomain E N δ₀ =
      {z : ℂ | |z.re - E| ≤ (2 - |E|) / 2 ∧ (N : ℝ) ^ (-(1 : ℝ) + δ₀) ≤ z.im ∧ z.im ≤ 2} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.bulkDomain`. -/
@[simp] theorem mem_bulkDomain {E : ℝ} {N : ℕ} {δ₀ : ℝ} {z : ℂ} :
    z ∈ bulkDomain E N δ₀ ↔
      |z.re - E| ≤ (2 - |E|) / 2 ∧ (N : ℝ) ^ (-(1 : ℝ) + δ₀) ≤ z.im ∧ z.im ≤ 2 := by
  rfl

/-- Uniform lower bound `1 / 5 ≤ ‖m_sc(z)‖` for `|Re z| ≤ 2` and `0 < Im z ≤ 2`. -/
theorem bulk_norm_resolventTransform_ge {z : ℂ} (hre : |z.re| ≤ 2)
    (him_pos : 0 < z.im) (him_le : z.im ≤ 2) :
    (1 / 5 : ℝ) ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hquad : m * (m + z) = -1 := by
    have h0 := semicircleResidual_at_resolventTransform (a := 0) (v := 1) him_pos
    rw [semicircleResidual_def] at h0
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h0
    linear_combination h0
  have hm_lt : ‖m‖ < 1 := norm_resolventTransform_semicircleReal_zero_one_lt_one him_pos
  have hz_le : ‖z‖ ≤ 4 := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 + 2 := add_le_add hre (by rw [abs_of_pos him_pos]; exact him_le)
      _ = 4 := by norm_num
  have hmz_le : ‖m + z‖ ≤ 5 := (norm_add_le m z).trans (by linarith)
  have hprod : 1 = ‖m‖ * ‖m + z‖ := by
    have := congrArg norm hquad
    simpa [norm_mul] using this.symm
  nlinarith [norm_nonneg m]

/-- Uniform bulk lower bound `(1 / 5) * √(3 κ) ≤ ‖1 - m_sc(z)²‖` for `|Re z| ≤ 2 - κ`
(`0 < κ ≤ 1`) and `0 < Im z ≤ 2`. -/
theorem bulk_norm_one_sub_sq_resolventTransform_ge {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {z : ℂ} (hre : |z.re| ≤ 2 - κ) (him_pos : 0 < z.im) (him_le : z.im ≤ 2) :
    (1 / 5 : ℝ) * Real.sqrt (3 * κ) ≤
      ‖(1 : ℂ) - resolventTransform (semicircleReal 0 1) z ^ 2‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hquad : m * m + z * m + 1 = 0 := by
    have h0 := semicircleResidual_at_resolventTransform (a := 0) (v := 1) him_pos
    rw [semicircleResidual_def] at h0
    simpa only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] using h0
  have hfac : (1 : ℂ) - m ^ 2 = -m * semicircleStabilityDenom 0 1 z := by
    rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero]
    linear_combination hquad
  have hdenom : ‖semicircleStabilityDenom 0 1 z‖ = Real.sqrt ‖z ^ 2 - 4‖ := by
    simpa [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one] using
      norm_semicircleStabilityDenom (a := 0) (v := 1) him_pos
  have hz2_re : (z ^ 2 - 4).re ≤ -(3 * κ) := by
    have hre_sq : z.re ^ 2 ≤ (2 - κ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    simp only [sq, sub_re, mul_re, re_ofNat]
    nlinarith [sq_nonneg z.im, hκ_pos, hκ_le]
  have h3κ_le : 3 * κ ≤ ‖z ^ 2 - 4‖ := by
    have h1 : 3 * κ ≤ |(z ^ 2 - 4).re| := by rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (Complex.abs_re_le_norm _)
  have hm_ge : (1 / 5 : ℝ) ≤ ‖m‖ :=
    bulk_norm_resolventTransform_ge (hre.trans (by linarith)) him_pos him_le
  rw [hfac, norm_mul, norm_neg, hdenom]
  exact mul_le_mul hm_ge (Real.sqrt_le_sqrt h3κ_le) (Real.sqrt_nonneg _) (norm_nonneg _)

/-- **Bulk `ℓ^∞` self-consistent stability bound** for `1 - m_sc(z)² • S`:
for any asymptotic Wigner variance matrix `S` and `N` sufficiently large, every vector `u` obeys
`‖u i‖ ≤ K_S * max_j ‖((1 - m² • S) *ᵥ u) j‖`, with no matrix inversion or spectral decomposition
of `S` required. -/
theorem bulk_selfConsistent_stability_bound {N : ℕ} [NeZero N] {c₁ c₃ κ : ℝ}
    (hc₁ : 0 < c₁) (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {S : Fin N → Fin N → ℝ} (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_lo : ∀ i j, i ≠ j → c₁ / N ≤ S i j)
    (hS_row : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {z : ℂ} (hre : |z.re| ≤ 2 - κ) (him_pos : 0 < z.im) (him_le : z.im ≤ 2)
    (hN1 : 2 * (c₃ + 2 * min c₁ (1 / 2)) / min c₁ (1 / 2) ≤ N)
    (hN2 : 2 * ((2 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * κ))) * c₃ ≤ N)
    (u : Fin N → ℂ) :
    let c₀ := min c₁ (1 / 2)
    let K_S := (4 / c₀) * (1 + 10 / Real.sqrt (3 * κ))
    let m := resolventTransform (semicircleReal 0 1) z
    ∀ i : Fin N, ‖u i‖ ≤
      K_S * Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin N ↦ ‖u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k‖) := by
  intro c₀ K_S m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hc₀_le_c₁ : c₀ ≤ c₁ := min_le_left _ _
  have hc₀_le_half : c₀ ≤ 1 / 2 := min_le_right _ _
  have hm_lt : ‖m‖ < 1 := norm_resolventTransform_semicircleReal_zero_one_lt_one him_pos
  have hm2_le : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
  have h1m2_ge : (1 / 5 : ℝ) * Real.sqrt (3 * κ) ≤ ‖(1 : ℂ) - m ^ 2‖ :=
    bulk_norm_one_sub_sq_resolventTransform_ge hκ_pos hκ_le hre him_pos him_le
  set U : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ ‖u j‖
  set W : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin N ↦ ‖u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k‖
  have hU_ge (j : Fin N) : ‖u j‖ ≤ U :=
    Finset.le_sup' (f := fun j : Fin N ↦ ‖u j‖) (Finset.mem_univ j)
  have hW_ge (j : Fin N) : ‖u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k‖ ≤ W :=
    Finset.le_sup' (f := fun j : Fin N ↦ ‖u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k‖)
      (Finset.mem_univ j)
  have hU_nn : 0 ≤ U := (norm_nonneg (u 0)).trans (hU_ge 0)
  let R : Fin N → Fin N → ℝ := fun i j ↦ S i j - c₀ / N
  have hR_l1 (i : Fin N) : ∑ j : Fin N, |R i j| ≤ 1 - c₀ / 2 := by
    have hsplit : ∑ j : Fin N, |R i j| =
        |S i i - c₀ / N| + ∑ j ∈ Finset.univ.erase i, (S i j - c₀ / N) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |R i j|) (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact abs_of_nonneg (sub_nonneg.mpr ((div_le_div_of_nonneg_right hc₀_le_c₁ hN_pos.le).trans
        (hS_lo i j hij)))
    have hdiag : |S i i - c₀ / N| ≤ S i i + c₀ / N := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hS_nn i i), abs_of_nonneg (div_nonneg hc₀_pos.le hN_pos.le)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (S i j - c₀ / N) =
        (∑ j : Fin N, S i j) - S i i - c₀ + c₀ / N := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, S i j = (∑ j : Fin N, S i j) - S i i := by
        linarith [Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i)]
      rw [hsum_er, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)), Nat.cast_one]
      field_simp [hN_pos.ne']; ring
    have hrow_hi : ∑ j : Fin N, S i j ≤ 1 + c₃ / N := by linarith [(abs_le.mp (hS_row i)).2]
    have hsmall : (c₃ + 2 * c₀) / N ≤ c₀ / 2 := by
      rw [div_le_iff₀ hN_pos]
      have hmul := (div_le_iff₀ hc₀_pos).mp hN1
      linarith
    have hsum_bound : ∑ j : Fin N, |R i j| ≤ 1 - c₀ + (c₃ + 2 * c₀) / N := by
      rw [hsplit, hoff]
      linarith [add_div c₃ (2 * c₀) (N : ℝ), mul_div_assoc (2 : ℝ) c₀ (N : ℝ)]
    linarith
  let α : ℂ := 1 - m ^ 2 * ((1 - c₀ : ℝ) : ℂ)
  have hα_lo : c₀ ≤ ‖α‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (m ^ 2 * ((1 - c₀ : ℝ) : ℂ))
    rw [norm_one] at h1
    have h2 : ‖m ^ 2 * ((1 - c₀ : ℝ) : ℂ)‖ ≤ 1 - c₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (by linarith) hm2_le
    linarith
  have hα_hi : ‖α‖ ≤ 2 := by
    calc ‖α‖ ≤ ‖(1 : ℂ)‖ + ‖m ^ 2 * ((1 - c₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * (1 - c₀) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          gcongr
          linarith
      _ ≤ 2 := by linarith
  have hα_ne : α ≠ 0 := norm_pos_iff.mp (hc₀_pos.trans_le hα_lo)
  let ubar : ℂ := ((N : ℂ)⁻¹) * ∑ k : Fin N, u k
  have hubar_le : ‖ubar‖ ≤ U := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, u k‖ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖u k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, U :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hU_ge k) (by positivity)
      _ = U := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  let y : Fin N → ℂ := fun j ↦ u j - (m ^ 2 * (c₀ : ℂ) / α) * ubar
  set Y : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ ‖y j‖
  have hY_ge (j : Fin N) : ‖y j‖ ≤ Y :=
    Finset.le_sup' (f := fun j : Fin N ↦ ‖y j‖) (Finset.mem_univ j)
  have hY_nn : 0 ≤ Y := (norm_nonneg (y 0)).trans (hY_ge 0)
  have hy_eq (j : Fin N) :
      y j - m ^ 2 * ∑ k : Fin N, (R j k : ℂ) * y k =
        (u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k) +
          (m ^ 2 * (c₀ : ℂ) / α) * ubar * m ^ 2 * ((∑ k : Fin N, S j k - 1 : ℝ) : ℂ) := by
    have hR_sum_u : ∑ k : Fin N, (R j k : ℂ) * u k =
        (∑ k : Fin N, (S j k : ℂ) * u k) - (c₀ : ℂ) * ubar := by
      have h1 : ∀ k : Fin N, (R j k : ℂ) * u k =
          (S j k : ℂ) * u k - (c₀ : ℂ) * ((N : ℂ)⁻¹ * u k) := fun k ↦ by
        simp only [R, ofReal_sub, ofReal_div, ofReal_natCast]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    have hR_sum_1 : ∑ k : Fin N, (R j k : ℂ) =
        ((1 - c₀ : ℝ) : ℂ) + ((∑ k : Fin N, S j k - 1 : ℝ) : ℂ) := by
      have h1 : ∑ k : Fin N, (R j k : ℂ) = (∑ k : Fin N, (S j k : ℂ)) - (c₀ : ℂ) := by
        simp only [R, ofReal_sub, ofReal_div, ofReal_natCast, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
      rw [h1]; push_cast; ring
    have hRy : ∑ k : Fin N, (R j k : ℂ) * y k =
        (∑ k : Fin N, (R j k : ℂ) * u k) -
          (m ^ 2 * (c₀ : ℂ) / α) * ubar * ∑ k : Fin N, (R j k : ℂ) := by
      simp_rw [y, mul_sub, Finset.sum_sub_distrib, mul_comm _ ((m ^ 2 * (c₀ : ℂ) / α) * ubar),
        ← Finset.mul_sum]
    rw [hRy, hR_sum_u, hR_sum_1]
    dsimp only [y]
    field_simp [hα_ne]
    dsimp only [α]
    ring
  have hY_le : (c₀ / 2) * Y ≤ W + (c₃ / N) * U := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin N ↦ ‖y j‖)
    have hY_eq : Y = ‖y j₀‖ := hj₀
    have hsub := norm_sub_norm_le (y j₀) (m ^ 2 * ∑ k : Fin N, (R j₀ k : ℂ) * y k)
    have hRy_le : ‖m ^ 2 * ∑ k : Fin N, (R j₀ k : ℂ) * y k‖ ≤ (1 - c₀ / 2) * Y := by
      calc ‖m ^ 2 * ∑ k : Fin N, (R j₀ k : ℂ) * y k‖
          = ‖m ^ 2‖ * ‖∑ k : Fin N, (R j₀ k : ℂ) * y k‖ := norm_mul _ _
        _ ≤ 1 * ∑ k : Fin N, ‖(R j₀ k : ℂ) * y k‖ :=
            mul_le_mul hm2_le (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ k : Fin N, |R j₀ k| * Y := by
            rw [one_mul]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hY_ge k) (abs_nonneg _)
        _ = (∑ k : Fin N, |R j₀ k|) * Y := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - c₀ / 2) * Y := mul_le_mul_of_nonneg_right (hR_l1 j₀) hY_nn
    have h2 : ‖y j₀ - m ^ 2 * ∑ k : Fin N, (R j₀ k : ℂ) * y k‖ ≤ W + (c₃ / N) * U := by
      rw [hy_eq j₀]
      refine (norm_add_le _ _).trans (add_le_add (hW_ge j₀) ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc₀_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have hfrac : ‖m ^ 2‖ * c₀ / ‖α‖ ≤ 1 := by
        rw [div_le_one (hc₀_pos.trans_le hα_lo)]
        exact (mul_le_of_le_one_left hc₀_pos.le hm2_le).trans hα_lo
      calc ‖m ^ 2‖ * c₀ / ‖α‖ * ‖ubar‖ * ‖m ^ 2‖ * |∑ k : Fin N, S j₀ k - 1|
          ≤ 1 * U * 1 * (c₃ / N) := by gcongr; exact hS_row j₀
        _ = (c₃ / N) * U := by ring
    linarith
  have hybar_eq : ((N : ℂ)⁻¹) * ∑ k : Fin N, y k = ((1 - m ^ 2) / α) * ubar := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    change ubar - (N : ℂ)⁻¹ * ((N : ℂ) * (m ^ 2 * (c₀ : ℂ) / α * ubar)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    field_simp [hα_ne]
    dsimp only [α]; push_cast; ring
  have hybar_le : ‖((N : ℂ)⁻¹) * ∑ k : Fin N, y k‖ ≤ Y := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, y k‖ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖y k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, Y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hY_ge k) (by positivity)
      _ = Y := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  have hubar_Y : ‖ubar‖ ≤ (10 / Real.sqrt (3 * κ)) * Y := by
    have hsqrt_pos : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    have hnorm := hybar_le
    rw [hybar_eq, norm_mul, norm_div] at hnorm
    have hmul : ‖(1 : ℂ) - m ^ 2‖ * ‖ubar‖ ≤ ‖α‖ * Y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (hc₀_pos.trans_le hα_lo)] at hnorm
      linarith
    have hstep1 : ((1 / 5 : ℝ) * Real.sqrt (3 * κ)) * ‖ubar‖ ≤ 2 * Y :=
      (mul_le_mul_of_nonneg_right h1m2_ge (norm_nonneg _)).trans
        (hmul.trans (mul_le_mul_of_nonneg_right hα_hi hY_nn))
    rw [show (10 / Real.sqrt (3 * κ)) * Y = (2 * Y) / ((1 / 5 : ℝ) * Real.sqrt (3 * κ)) by
      field_simp [hsqrt_pos.ne']; ring]
    exact (le_div_iff₀' (by positivity)).mpr hstep1
  have hU_Y : U ≤ (1 + 10 / Real.sqrt (3 * κ)) * Y := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have huj : u j = y j + (m ^ 2 * (c₀ : ℂ) / α) * ubar := by simp [y]
    rw [huj]
    have hfrac : ‖m ^ 2 * (c₀ : ℂ) / α‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le,
        div_le_one (hc₀_pos.trans_le hα_lo)]
      exact (mul_le_of_le_one_left hc₀_pos.le hm2_le).trans hα_lo
    calc ‖y j + (m ^ 2 * (c₀ : ℂ) / α) * ubar‖
        ≤ ‖y j‖ + ‖(m ^ 2 * (c₀ : ℂ) / α) * ubar‖ := norm_add_le _ _
      _ = ‖y j‖ + ‖m ^ 2 * (c₀ : ℂ) / α‖ * ‖ubar‖ := by rw [norm_mul]
      _ ≤ Y + 1 * ((10 / Real.sqrt (3 * κ)) * Y) :=
          add_le_add (hY_ge j) (mul_le_mul hfrac hubar_Y (norm_nonneg _) zero_le_one)
      _ = (1 + 10 / Real.sqrt (3 * κ)) * Y := by ring
  set K₀ : ℝ := (2 / c₀) * (1 + 10 / Real.sqrt (3 * κ))
  have hK₀_pos : 0 < K₀ := by
    have : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hY_bound : Y ≤ (2 / c₀) * (W + (c₃ / N) * U) := by
    rw [show (2 / c₀) * (W + (c₃ / N) * U) = (W + (c₃ / N) * U) / (c₀ / 2) by
      field_simp [hc₀_pos.ne']]
    exact (le_div_iff₀' (by positivity)).mpr hY_le
  have hU_step : U ≤ K₀ * (W + (c₃ / N) * U) :=
    hU_Y.trans ((mul_le_mul_of_nonneg_left hY_bound (by positivity)).trans_eq (by dsimp [K₀]; ring))
  have hK₀_c₃ : K₀ * (c₃ / N) ≤ 1 / 2 := by
    rw [show K₀ * (c₃ / N) = (K₀ * c₃) / N by ring, div_le_iff₀ hN_pos]
    linarith [hN2]
  have hU_final : U ≤ K_S * W := by
    have hKS_eq : K_S = 2 * K₀ := by dsimp [K_S, K₀]; ring
    rw [hKS_eq]
    nlinarith [mul_le_mul_of_nonneg_right hK₀_c₃ hU_nn]
  exact fun i ↦ (hU_ge i).trans hU_final

/-! ### Section 3: Measurability, row/minor independence, and fluctuation event -/

private lemma measurable_resolvent_submatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Fin N) (z : ℂ) :
    Measurable (fun ω ↦ ((H ω).submatrix f f - z • 1)⁻¹) := by
  have hsub : Measurable (fun ω ↦ (H ω).submatrix f f - z • 1) :=
    Matrix.measurable_iff.mpr fun a b ↦
      (hmeas (f a) (f b)).sub measurable_const
  exact TauCeti.measurable_matrix_inv.comp hsub

private abbrev UpperTri (N : ℕ) := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

private def upperPair {N : ℕ} (a b : Fin N) : UpperTri N :=
  if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), (le_of_not_ge h)⟩

private lemma hermitian_apply_eq_upper {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (a b : Fin N) :
    A a b = if a ≤ b then A (upperPair a b).val.1 (upperPair a b).val.2
      else star (A (upperPair a b).val.1 (upperPair a b).val.2) := by
  by_cases h : a ≤ b
  · simp [upperPair, h]
  · simp only [upperPair, h, ↓reduceDIte, ↓reduceIte]
    simpa [Complex.star_def] using (hA.apply a b).symm

private lemma row_iIndepFun_of_wigner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian)
    (hIndep : iIndepFun (fun p : UpperTri N ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (i : Fin N) :
    iIndepFun (fun (k : {a : Fin N // a ≠ i}) ω ↦ H ω k.val i) P := by
  let emb : {a : Fin N // a ≠ i} → UpperTri N := fun k ↦ upperPair k.val i
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ h
    have hval := congrArg Subtype.val h
    by_cases h1 : k₁.val ≤ i <;> by_cases h2 : k₂.val ≤ i
    · simp only [emb, upperPair, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hval
      exact Subtype.ext hval.1
    · simp only [emb, upperPair, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hval
      exact absurd hval.1 k₁.property
    · simp only [emb, upperPair, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hval
      exact absurd hval.1.symm k₂.property
    · simp only [emb, upperPair, h1, h2, ↓reduceDIte, Prod.mk.injEq] at hval
      exact Subtype.ext hval.2
  have hpre : iIndepFun (fun (k : {a : Fin N // a ≠ i}) ω ↦ H ω (emb k).val.1 (emb k).val.2) P :=
    hIndep.precomp hemb_inj
  have hcomp := hpre.comp (fun (k : {a : Fin N // a ≠ i}) (z : ℂ) ↦ if k.val ≤ i then z else star z)
    (fun k ↦ by
      split_ifs
      · exact measurable_id
      · exact Complex.continuous_conj.measurable)
  have heq : (fun (k : {a : Fin N // a ≠ i}) ω ↦
      (if k.val ≤ i then H ω (emb k).val.1 (emb k).val.2 else star (H ω (emb k).val.1
          (emb k).val.2))) =
      (fun (k : {a : Fin N // a ≠ i}) ω ↦ H ω k.val i) := by
    ext k ω
    exact (hermitian_apply_eq_upper (hH ω) k.val i).symm
  rwa [← heq]

private lemma row_indepFun_minor_of_wigner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ a b : Fin N, Measurable fun ω ↦ H ω a b)
    (hIndep : iIndepFun (fun p : UpperTri N ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (i : Fin N) :
    IndepFun (fun ω (k : {a : Fin N // a ≠ i}) ↦ H ω k.val i)
      (fun ω ↦ ((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ)) P := by
  let S : Finset (UpperTri N) :=
    Finset.univ.filter fun p : UpperTri N ↦ (p.val.1 = i ∧ p.val.2 ≠ i) ∨ (p.val.2 = i ∧
        p.val.1 ≠ i)
  let T : Finset (UpperTri N) :=
    Finset.univ.filter fun p : UpperTri N ↦ p.val.1 ≠ i ∧ p.val.2 ≠ i
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
    rw [Finset.mem_filter] at hpS hpT
    rcases hpS.2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hpT.2.1 h1
    · exact hpT.2.2 h2
  have hST := hIndep.indepFun_finset S T hdisj (fun p ↦ hmeas p.val.1 p.val.2)
  have hmemS (k : {a : Fin N // a ≠ i}) : upperPair k.val i ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : k.val ≤ i
    · right; simp [upperPair, h, k.property]
    · left; simp [upperPair, h, k.property]
  have hmemT (a b : {x : Fin N // x ≠ i}) : upperPair a.val b.val ∈ T := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : a.val ≤ b.val
    · simp [upperPair, h, a.property, b.property]
    · simp [upperPair, h, a.property, b.property]
  let φ : (S → ℂ) → ({a : Fin N // a ≠ i} → ℂ) := fun f k ↦
    if k.val ≤ i then f ⟨upperPair k.val i, hmemS k⟩ else star (f ⟨upperPair k.val i, hmemS k⟩)
  let ψ : (T → ℂ) → Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ := fun g a b ↦
    if a.val ≤ b.val then g ⟨upperPair a.val b.val, hmemT a b⟩
    else star (g ⟨upperPair a.val b.val, hmemT a b⟩)
  have hφ : Measurable φ := Measurable.of_eval fun k ↦ by
    dsimp only [φ]; split_ifs
    · exact measurable_pi_apply _
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
  have hψ : Measurable ψ := Matrix.measurable_iff.mpr fun a b ↦ by
    dsimp only [ψ]; split_ifs
    · exact measurable_pi_apply _
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
  have hcomp := hST.comp hφ hψ
  have hf_eq : (φ ∘ fun ω (p : S) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω (k : {a : Fin N // a ≠ i}) ↦ H ω k.val i := by
    ext ω k; exact (hermitian_apply_eq_upper (hH ω) k.val i).symm
  have hg_eq : (ψ ∘ fun ω (p : T) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω ↦ ((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) := by
    ext ω a b; exact (hermitian_apply_eq_upper (hH ω) a.val b.val).symm
  rwa [hf_eq, hg_eq] at hcomp

private lemma two_rows_indepFun_of_wigner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ a b : Fin N, Measurable fun ω ↦ H ω a b)
    (hIndep : iIndepFun (fun p : UpperTri N ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    {i j : Fin N} (hij : i ≠ j) :
    IndepFun (fun ω (k : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω k.val i)
      (fun ω (l : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω l.val j) P ∧
    IndepFun (fun ω ↦ (fun (k : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω k.val i,
        fun (l : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω l.val j))
      (fun ω ↦ ((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ))
      P := by
  let Si : Finset (UpperTri N) := Finset.univ.filter fun p : UpperTri N ↦
    (p.val.1 = i ∧ p.val.2 ≠ i ∧ p.val.2 ≠ j) ∨ (p.val.2 = i ∧ p.val.1 ≠ i ∧ p.val.1 ≠ j)
  let Sj : Finset (UpperTri N) := Finset.univ.filter fun p : UpperTri N ↦
    (p.val.1 = j ∧ p.val.2 ≠ i ∧ p.val.2 ≠ j) ∨ (p.val.2 = j ∧ p.val.1 ≠ i ∧ p.val.1 ≠ j)
  let Tij : Finset (UpperTri N) := Finset.univ.filter fun p : UpperTri N ↦
    p.val.1 ≠ i ∧ p.val.1 ≠ j ∧ p.val.2 ≠ i ∧ p.val.2 ≠ j
  have hdisj_ij : Disjoint Si Sj := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_filter] at hp1 hp2
    rcases hp1.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hp2.2 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · exact hij (h1.symm.trans g1)
    · exact h3 g1
    · exact g2 h1
    · exact hij (h1.symm.trans g1)
  have hdisj_T : Disjoint (Si ∪ Sj) Tij := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp1
    rw [Finset.mem_filter] at hp2
    rcases hp1 with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact hp2.2.1 h.1
    · exact hp2.2.2.2.1 h.1
    · exact hp2.2.2.1 h.1
    · exact hp2.2.2.2.2 h.1
  have hmemSi (k : {a : Fin N // a ≠ i ∧ a ≠ j}) : upperPair k.val i ∈ Si := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : k.val ≤ i
    · right; simp [upperPair, h, k.property.1, k.property.2]
    · left; simp [upperPair, h, k.property.1, k.property.2]
  have hmemSj (l : {a : Fin N // a ≠ i ∧ a ≠ j}) : upperPair l.val j ∈ Sj := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : l.val ≤ j
    · right; simp [upperPair, h, l.property.1, l.property.2]
    · left; simp [upperPair, h, l.property.1, l.property.2]
  have hmemT (a b : {x : Fin N // x ≠ i ∧ x ≠ j}) : upperPair a.val b.val ∈ Tij := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : a.val ≤ b.val
    · simp [upperPair, h, a.property.1, a.property.2, b.property.1, b.property.2]
    · simp [upperPair, h, a.property.1, a.property.2, b.property.1, b.property.2]
  constructor
  · have hS := hIndep.indepFun_finset Si Sj hdisj_ij (fun p ↦ hmeas p.val.1 p.val.2)
    let φi : (Si → ℂ) → ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) := fun f k ↦
      if k.val ≤ i then f ⟨upperPair k.val i, hmemSi k⟩ else star (f ⟨upperPair k.val i, hmemSi k⟩)
    let φj : (Sj → ℂ) → ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) := fun f l ↦
      if l.val ≤ j then f ⟨upperPair l.val j, hmemSj l⟩ else star (f ⟨upperPair l.val j, hmemSj l⟩)
    have hφi : Measurable φi := Measurable.of_eval fun k ↦ by
      dsimp only [φi]; split_ifs
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    have hφj : Measurable φj := Measurable.of_eval fun l ↦ by
      dsimp only [φj]; split_ifs
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    have hcomp := hS.comp hφi hφj
    have hfi : (φi ∘ fun ω (p : Si) ↦ H ω p.val.val.1 p.val.val.2) =
        fun ω (k : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω k.val i := by
      ext ω k; exact (hermitian_apply_eq_upper (hH ω) k.val i).symm
    have hfj : (φj ∘ fun ω (p : Sj) ↦ H ω p.val.val.1 p.val.val.2) =
        fun ω (l : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω l.val j := by
      ext ω l; exact (hermitian_apply_eq_upper (hH ω) l.val j).symm
    rwa [hfi, hfj] at hcomp
  · have hST := hIndep.indepFun_finset (Si ∪ Sj) Tij hdisj_T (fun p ↦ hmeas p.val.1 p.val.2)
    let φ : ((Si ∪ Sj : Finset (UpperTri N)) → ℂ) →
        ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) × ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) := fun f ↦
      (fun k ↦ if k.val ≤ i then f ⟨upperPair k.val i, Finset.mem_union_left _ (hmemSi k)⟩
          else star (f ⟨upperPair k.val i, Finset.mem_union_left _ (hmemSi k)⟩),
       fun l ↦ if l.val ≤ j then f ⟨upperPair l.val j, Finset.mem_union_right _ (hmemSj l)⟩
          else star (f ⟨upperPair l.val j, Finset.mem_union_right _ (hmemSj l)⟩))
    let ψ : (Tij → ℂ) → Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ :=
      fun g a b ↦ if a.val ≤ b.val then g ⟨upperPair a.val b.val, hmemT a b⟩
        else star (g ⟨upperPair a.val b.val, hmemT a b⟩)
    have hφ : Measurable φ :=
      (Measurable.of_eval fun k ↦ by
        split_ifs
        · exact measurable_pi_apply _
        · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)).prodMk
      (Measurable.of_eval fun l ↦ by
        split_ifs
        · exact measurable_pi_apply _
        · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _))
    have hψ : Measurable ψ := Matrix.measurable_iff.mpr fun a b ↦ by
      dsimp only [ψ]; split_ifs
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    have hcomp := hST.comp hφ hψ
    have hf_eq : (φ ∘ fun ω (p : (Si ∪ Sj : Finset (UpperTri N))) ↦ H ω p.val.val.1 p.val.val.2) =
        fun ω ↦ (fun (k : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω k.val i,
          fun (l : {a : Fin N // a ≠ i ∧ a ≠ j}) ↦ H ω l.val j) := by
      ext ω k
      · exact (hermitian_apply_eq_upper (hH ω) k.val i).symm
      · exact (hermitian_apply_eq_upper (hH ω) k.val j).symm
    have hg_eq : (ψ ∘ fun ω (p : Tij) ↦ H ω p.val.val.1 p.val.val.2) =
        fun ω ↦ ((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) := by
      ext ω a b; exact (hermitian_apply_eq_upper (hH ω) a.val b.val).symm
    rwa [hf_eq, hg_eq] at hcomp

/-- Good fluctuation event at spectral parameter `z` and threshold `t`: combines entrywise bounds,
centered diagonal quadratic forms, off-diagonal quadratic forms, and decoupled bilinear forms. -/
def IsGoodFluctAt {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (z : ℂ) (t : ℝ) (ω : Ω) : Prop :=
  (∀ i j : Fin N, ‖H ω i j‖ ≤ t / Real.sqrt N) ∧
  (∀ i : Fin N,
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
        ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)) ∧
  (∀ i : Fin N,
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (H ω k.val i) * R' k l * H ω l.val i‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
        ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2)) ∧
  (∀ i j : Fin N, i ≠ j →
    let R'' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
    ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
        star (H ω k.val i) * R'' k l * H ω l.val j‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
        ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2))

/-- Definitional expansion of `ProbabilityTheory.IsGoodFluctAt`. -/
theorem isGoodFluctAt_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (t : ℝ) (ω : Ω) :
    IsGoodFluctAt H P z t ω ↔
      (∀ i j : Fin N, ‖H ω i j‖ ≤ t / Real.sqrt N) ∧
      (∀ i : Fin N,
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
            ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤
          (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)) ∧
      (∀ i : Fin N,
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
            star (H ω k.val i) * R' k l * H ω l.val i‖ ≤
          (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
            ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2)) ∧
      (∀ i j : Fin N, i ≠ j →
        let R'' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
            star (H ω k.val i) * R'' k l * H ω l.val j‖ ≤
          (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
            ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2)) := by
  rfl

/-- Explicit moment constant governing the failure probability of `IsGoodFluctAt`. -/
def goodFluctConst (p : ℕ) (ϑ B : ℝ) : ℝ :=
  let K2 := B * Real.Gamma ((2 * p : ℝ) / ϑ + 1)
  let K4 := B * Real.Gamma ((4 * p : ℝ) / ϑ + 1)
  K2 + ((2 * p : ℝ) ^ (2 * p)) * (1 + (2 : ℝ) ^ (2 * p + 1) * (1 + K4)) ^ p +
    (4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2 +
    (((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2

/-- Nonnegativity of `goodFluctConst`. -/
theorem goodFluctConst_nonneg (p : ℕ) {ϑ B : ℝ} (hϑ : 0 < ϑ) (hB : 0 < B) :
    0 ≤ goodFluctConst p ϑ B := by
  dsimp only [goodFluctConst]
  have h1 : 0 ≤ B * Real.Gamma ((2 * p : ℝ) / ϑ + 1) :=
    mul_nonneg hB.le (Real.Gamma_pos_of_pos (by positivity)).le
  have h2 : 0 ≤ B * Real.Gamma ((4 * p : ℝ) / ϑ + 1) :=
    mul_nonneg hB.le (Real.Gamma_pos_of_pos (by positivity)).le
  positivity

/-- Measurability of the single-point fluctuation event `IsGoodFluctAt`. -/
theorem measurableSet_isGoodFluctAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (z : ℂ) (t : ℝ) :
    MeasurableSet {ω | IsGoodFluctAt H P z t ω} := by
  have h1 : MeasurableSet {ω | ∀ i j : Fin N, ‖H ω i j‖ ≤ t / Real.sqrt N} := by
    rw [show {ω | ∀ i j : Fin N, ‖H ω i j‖ ≤ t / Real.sqrt N} =
      ⋂ i : Fin N, ⋂ j : Fin N, {ω | ‖H ω i j‖ ≤ t / Real.sqrt N} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (hmeas i j).norm measurable_const
  have h2i (i : Fin N) : MeasurableSet {ω |
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
        ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)} := by
    have hR : ∀ k l : {a : Fin N // a ≠ i}, Measurable fun ω ↦
        (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k l := fun k l ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_resolvent_submatrix hmeas Subtype.val z))
    refine measurableSet_le ?_ ?_
    · exact (Finset.measurable_sum _ fun k _ ↦ (hR k k).mul
        (Complex.continuous_ofReal.measurable.comp
          (((hmeas k.val i).norm.pow_const 2).sub measurable_const))).norm
    · exact measurable_const.mul ((Finset.measurable_sum _ fun k _ ↦
        (hR k k).norm.pow_const 2).sqrt)
  have h2 : MeasurableSet {ω | ∀ i : Fin N,
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
        ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)} := by
    convert MeasurableSet.iInter h2i using 1
    ext ω; simp
  have h3i (i : Fin N) : MeasurableSet {ω |
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (H ω k.val i) * R' k l * H ω l.val i‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
        ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2)} := by
    have hR : ∀ k l : {a : Fin N // a ≠ i}, Measurable fun ω ↦
        (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k l := fun k l ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_resolvent_submatrix hmeas Subtype.val z))
    refine measurableSet_le ?_ ?_
    · exact (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        ((Complex.continuous_conj.measurable.comp (hmeas k.val i)).mul (hR k l)).mul
          (hmeas l.val i)).norm
    · exact measurable_const.mul ((Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun l _ ↦ (hR k l).norm.pow_const 2).sqrt)
  have h3 : MeasurableSet {ω | ∀ i : Fin N,
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (H ω k.val i) * R' k l * H ω l.val i‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
        ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2)} := by
    convert MeasurableSet.iInter h3i using 1
    ext ω; simp
  have h4ij (i j : Fin N) : MeasurableSet {ω |
      let R'' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
        star (H ω k.val i) * R'' k l * H ω l.val j‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
        ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2)} := by
    have hR : ∀ k l : {a : Fin N // a ≠ i ∧ a ≠ j}, Measurable fun ω ↦
        (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹ k l :=
      fun k l ↦ (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        (measurable_resolvent_submatrix hmeas Subtype.val z))
    refine measurableSet_le ?_ ?_
    · exact (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        ((Complex.continuous_conj.measurable.comp (hmeas k.val i)).mul (hR k l)).mul
          (hmeas l.val j)).norm
    · exact measurable_const.mul ((Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun l _ ↦ (hR k l).norm.pow_const 2).sqrt)
  have h4 : MeasurableSet {ω | ∀ i j : Fin N, i ≠ j →
      let R'' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
        star (H ω k.val i) * R'' k l * H ω l.val j‖ ≤
      (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
        ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2)} := by
    convert MeasurableSet.iInter fun i : Fin N ↦ MeasurableSet.iInter fun j : Fin N ↦
      MeasurableSet.iInter fun _ : i ≠ j ↦ h4ij i j using 1
    ext ω; simp
  have heq : {ω | IsGoodFluctAt H P z t ω} =
      ({ω | ∀ i j : Fin N, ‖H ω i j‖ ≤ t / Real.sqrt N} ∩
      ({ω | ∀ i : Fin N,
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
          ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ ≤
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)} ∩
      ({ω | ∀ i : Fin N,
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
          star (H ω k.val i) * R' k l * H ω l.val i‖ ≤
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
          ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2)} ∩
      {ω | ∀ i j : Fin N, i ≠ j →
        let R'' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
        ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
          star (H ω k.val i) * R'' k l * H ω l.val j‖ ≤
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
          ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2)}))) := by
    ext ω; exact isGoodFluctAt_def H P z t ω
  rw [heq]
  exact h1.inter (h2.inter (h3.inter h4))

/-- Single-point failure probability bound `P(¬ IsGoodFluctAt H P z t) ≤ C(p, ϑ, B) N² / t^{2p}`. -/
theorem measureReal_not_isGoodFluctAt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {c₁ c₂ c₃ ϑ B : ℝ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (z : ℂ) {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ¬ IsGoodFluctAt H P z t ω} ≤
      goodFluctConst p ϑ B * (N : ℝ) ^ 2 / t ^ (2 * p) := by
  obtain ⟨_, _, _, hH, hmeas, hIndep, _, hmean, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  obtain ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ _ _ _).mp (hT ⟨0, hN⟩ ⟨0, hN⟩)
  set K2 : ℝ := B * Real.Gamma ((2 * p : ℝ) / ϑ + 1)
  set K4 : ℝ := B * Real.Gamma ((4 * p : ℝ) / ϑ + 1)
  have hK2_nn : 0 ≤ K2 := mul_nonneg hB.le (Real.Gamma_pos_of_pos (by positivity)).le
  have hK4_nn : 0 ≤ K4 := mul_nonneg hB.le (Real.Gamma_pos_of_pos (by positivity)).le
  let X : Fin N → Fin N → Ω → ℂ := fun a b ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b
  have hX_meas (a b : Fin N) : Measurable (X a b) := measurable_const.mul (hmeas a b)
  have hX_mem (a b : Fin N) (q : ℕ) : MemLp (X a b) (q : ℝ≥0∞) P :=
    (hT a b).memLp_of_nat (hX_meas a b).aemeasurable q
  have hX_mean (a b : Fin N) : ∫ ω, X a b ω ∂P = 0 := by
    simp only [X, integral_const_mul, hmean a b, mul_zero]
  have hX_mom2 (a b : Fin N) : ∫ ω, ‖X a b ω‖ ^ (2 * p) ∂P ≤ K2 := by
    have h := (hT a b).integral_norm_pow_le (hX_meas a b).aemeasurable (2 * p)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hX_mom4 (a b : Fin N) : ∫ ω, ‖X a b ω‖ ^ (4 * p) ∂P ≤ K4 := by
    have h := (hT a b).integral_norm_pow_le (hX_meas a b).aemeasurable (4 * p)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  -- Event 1: single entrywise bound via 2p-th moment Markov
  have hE1 (i j : Fin N) : P.real {ω | t / Real.sqrt N < ‖H ω i j‖} ≤ K2 / t ^ (2 * p) := by
    have hset : {ω | t / Real.sqrt N < ‖H ω i j‖} ⊆ {ω | t ^ (2 * p) ≤ ‖X i j ω‖ ^ (2 * p)} := by
      intro ω hω
      change t / Real.sqrt N < ‖H ω i j‖ at hω
      have h1 : t < ‖X i j ω‖ := by
        rw [show ‖X i j ω‖ = Real.sqrt N * ‖H ω i j‖ by
          simp [X, Complex.norm_real, Real.norm_of_nonneg hsqN_pos.le]]
        exact (div_lt_iff₀ hsqN_pos).mp hω |>.trans_eq (mul_comm _ _)
      exact pow_le_pow_left₀ ht.le h1.le (2 * p)
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all P fun ω ↦ pow_nonneg (norm_nonneg (X i j ω)) (2 * p))
      (hX_mem i j (2 * p)).integrable_norm_pow' (t ^ (2 * p))
    have hle : t ^ (2 * p) * P.real {ω | t / Real.sqrt N < ‖H ω i j‖} ≤ K2 := by
      calc t ^ (2 * p) * P.real {ω | t / Real.sqrt N < ‖H ω i j‖}
          ≤ t ^ (2 * p) * P.real {ω | t ^ (2 * p) ≤ ‖X i j ω‖ ^ (2 * p)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hset) (by positivity)
        _ ≤ ∫ ω, ‖X i j ω‖ ^ (2 * p) ∂P := hmark
        _ ≤ K2 := hX_mom2 i j
    exact (le_div_iff₀' (pow_pos ht (2 * p))).mpr hle
  -- Event 2: diagonal quadratic form
  have hE2 (i : Fin N) :
      P.real {ω |
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2) <
        ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
          ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖} ≤
      (((2 * p : ℝ) ^ (2 * p)) * (1 + (2 : ℝ) ^ (2 * p + 1) * (1 + K4)) ^ p) / t ^ (2 * p) := by
    let Xi : {a : Fin N // a ≠ i} → Ω → ℂ := fun k ω ↦ X k.val i ω
    let di : Ω → {a : Fin N // a ≠ i} → ℂ := fun ω k ↦
      (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k k
    have hXi_indep : iIndepFun Xi P :=
      (row_iIndepFun_of_wigner hH hIndep i).comp (fun _ z ↦ ((Real.sqrt N : ℝ) : ℂ) * z)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hXi_di : IndepFun (fun ω k ↦ Xi k ω) di P :=
      (row_indepFun_minor_of_wigner hH hmeas hIndep i).comp
        (φ := fun v k ↦ ((Real.sqrt N : ℝ) : ℂ) * v k)
        (ψ := fun M k ↦ (M - z • 1)⁻¹ k k)
        (Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k))
        (Measurable.of_eval fun k ↦
          ((measurable_pi_apply k).comp ((measurable_pi_apply k).comp
            (TauCeti.measurable_matrix_inv.comp (measurable_id.sub measurable_const)))))
    have hdi_meas : Measurable di := Measurable.of_eval fun k ↦
      (measurable_pi_apply k).comp ((measurable_pi_apply k).comp
        (measurable_resolvent_submatrix hmeas Subtype.val z))
    have htail := measureReal_diag_quad_gt_le hp hXi_indep (fun k ↦ hX_meas k.val i)
      (fun k ↦ hX_mem k.val i (4 * p)) hK4_nn (fun k ↦ hX_mom4 k.val i) hdi_meas hXi_di ht
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    change (t / N) * Real.sqrt (∑ k, ‖di ω k‖ ^ 2) <
      ‖∑ k, di ω k * ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ at hω
    change t * Real.sqrt (∑ k, ‖di ω k‖ ^ 2) <
      ‖∑ k, di ω k * ((‖Xi k ω‖ ^ 2 - ∫ ω', ‖Xi k ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖
    have hscale (k : {a : Fin N // a ≠ i}) :
        ‖Xi k ω‖ ^ 2 - ∫ ω', ‖Xi k ω'‖ ^ 2 ∂P =
          (N : ℝ) * (‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P) := by
      have hpt (ω' : Ω) : ‖Xi k ω'‖ ^ 2 = (N : ℝ) * ‖H ω' k.val i‖ ^ 2 := by
        simp only [Xi, X, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hsqN_pos.le,
          Real.sq_sqrt hN_pos.le]
      simp_rw [hpt, integral_const_mul]; ring
    have hnorm_eq :
        ‖∑ k, di ω k * ((‖Xi k ω‖ ^ 2 - ∫ ω', ‖Xi k ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖ =
          (N : ℝ) * ‖∑ k, di ω k * ((‖H ω k.val i‖ ^ 2 -
              ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖ := by
      simp_rw [hscale, Complex.ofReal_mul, show ∀ k, di ω k * (((N : ℝ) : ℂ) *
          ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)) =
          ((N : ℝ) : ℂ) * (di ω k * ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ))
        from fun _ ↦ by ring, ← Finset.mul_sum, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hN_pos.le]
    rw [hnorm_eq]
    have hmul := mul_lt_mul_of_pos_left hω hN_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne'] at hmul
  -- Event 3: off-diagonal quadratic form
  have hE3 (i : Fin N) :
      P.real {ω |
        let R' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i},
          ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2) <
        ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
          star (H ω k.val i) * R' k l * H ω l.val i‖} ≤
      ((4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2) / t ^ (2 * p) := by
    let Xi : {a : Fin N // a ≠ i} → Ω → ℂ := fun k ω ↦ X k.val i ω
    let Bi : Ω → {a : Fin N // a ≠ i} → {a : Fin N // a ≠ i} → ℂ := fun ω k l ↦
      (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k l
    have hXi_indep : iIndepFun Xi P :=
      (row_iIndepFun_of_wigner hH hIndep i).comp (fun _ z ↦ ((Real.sqrt N : ℝ) : ℂ) * z)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hXi_Bi : IndepFun (fun ω k ↦ Xi k ω) Bi P :=
      (row_indepFun_minor_of_wigner hH hmeas hIndep i).comp
        (φ := fun v k ↦ ((Real.sqrt N : ℝ) : ℂ) * v k)
        (ψ := fun M k l ↦ (M - z • 1)⁻¹ k l)
        (Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k))
        (TauCeti.measurable_matrix_inv.comp (measurable_id.sub measurable_const))
    have hBi_meas : Measurable Bi := measurable_resolvent_submatrix hmeas Subtype.val z
    have htail := measureReal_offDiag_quad_gt_le hp hXi_indep (fun k ↦ hX_meas k.val i)
      (fun k ↦ hX_mem k.val i (2 * p)) (fun k ↦ hX_mean k.val i) hK2_nn
      (fun k ↦ hX_mom2 k.val i) hBi_meas hXi_Bi ht
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    change (t / N) * Real.sqrt (∑ k, ∑ l ∈ Finset.univ.erase k, ‖Bi ω k l‖ ^ 2) <
      ‖∑ k, ∑ l ∈ Finset.univ.erase k, star (H ω k.val i) * Bi ω k l * H ω l.val i‖ at hω
    change t * Real.sqrt (∑ k, ∑ l ∈ Finset.univ.erase k, ‖Bi ω k l‖ ^ 2) <
      ‖∑ k, ∑ l ∈ Finset.univ.erase k, star (Xi k ω) * Bi ω k l * Xi l ω‖
    have hnorm_eq :
        ‖∑ k, ∑ l ∈ Finset.univ.erase k, star (Xi k ω) * Bi ω k l * Xi l ω‖ =
          (N : ℝ) * ‖∑ k, ∑ l ∈ Finset.univ.erase k, star
              (H ω k.val i) * Bi ω k l * H ω l.val i‖ := by
      have hterm (k l : {a : Fin N // a ≠ i}) :
          star (Xi k ω) * Bi ω k l * Xi l ω =
            ((N : ℝ) : ℂ) * (star (H ω k.val i) * Bi ω k l * H ω l.val i) := by
        have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le]
        have hstar : star ((Real.sqrt N : ℝ) : ℂ) = ((Real.sqrt N : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [Xi, X, star_mul', hstar]
        linear_combination (star (H ω k.val i) * Bi ω k l * H ω l.val i) * hsq
      simp_rw [hterm, ← Finset.mul_sum, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hN_pos.le]
    rw [hnorm_eq]
    have hmul := mul_lt_mul_of_pos_left hω hN_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne'] at hmul
  -- Event 4: decoupled bilinear form
  have hE4 (i j : Fin N) (hij : i ≠ j) :
      P.real {ω |
        let R'' := (((H ω).submatrix Subtype.val Subtype.val :
          Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
        (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
          ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2) <
        ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
          star (H ω k.val i) * R'' k l * H ω l.val j‖} ≤
      ((((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2) / t ^ (2 * p) := by
    let Xi : {a : Fin N // a ≠ i ∧ a ≠ j} → Ω → ℂ := fun k ω ↦ X k.val i ω
    let Yj : {a : Fin N // a ≠ i ∧ a ≠ j} → Ω → ℂ := fun l ω ↦ X l.val j ω
    let Bij : Ω → {a : Fin N // a ≠ i ∧ a ≠ j} → {a : Fin N // a ≠ i ∧ a ≠ j} → ℂ := fun ω k l ↦
      (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹ k l
    have ⟨h12, h12M⟩ := two_rows_indepFun_of_wigner hH hmeas hIndep hij
    have hXY : IndepFun (fun ω k ↦ Xi k ω) (fun ω l ↦ Yj l ω) P :=
      h12.comp (φ := fun v k ↦ ((Real.sqrt N : ℝ) : ℂ) * v k)
        (ψ := fun v l ↦ ((Real.sqrt N : ℝ) : ℂ) * v l)
        (Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k))
        (Measurable.of_eval fun l ↦ measurable_const.mul (measurable_pi_apply l))
    have hXi_indep : iIndepFun Xi P :=
      ((row_iIndepFun_of_wigner hH hIndep i).precomp
        (g := fun k : {a : Fin N // a ≠ i ∧ a ≠ j} ↦ (⟨k.val, k.property.1⟩ : {a : Fin N // a ≠ i}))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {a : Fin N // a ≠ i} → Fin N) h))).comp
        (fun _ z ↦ ((Real.sqrt N : ℝ) : ℂ) * z) (fun _ ↦ measurable_const.mul measurable_id)
    have hYj_indep : iIndepFun Yj P :=
      ((row_iIndepFun_of_wigner hH hIndep j).precomp
        (g := fun l : {a : Fin N // a ≠ i ∧ a ≠ j} ↦ (⟨l.val, l.property.2⟩ : {a : Fin N // a ≠ j}))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {a : Fin N // a ≠ j} → Fin N) h))).comp
        (fun _ z ↦ ((Real.sqrt N : ℝ) : ℂ) * z) (fun _ ↦ measurable_const.mul measurable_id)
    have hφ_meas : Measurable
        (fun q : ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) × ({a : Fin N // a ≠ i ∧ a ≠ j} → ℂ) ↦
          (fun k ↦ ((Real.sqrt N : ℝ) : ℂ) * q.1 k,
           fun l ↦ ((Real.sqrt N : ℝ) : ℂ) * q.2 l)) :=
      (Measurable.of_eval fun k ↦
        ((measurable_pi_apply k).comp measurable_fst).const_mul ((Real.sqrt N : ℝ) : ℂ)).prodMk
      (Measurable.of_eval fun l ↦
        ((measurable_pi_apply l).comp measurable_snd).const_mul ((Real.sqrt N : ℝ) : ℂ))
    have hXYB : IndepFun (fun ω ↦ (fun k ↦ Xi k ω, fun l ↦ Yj l ω)) Bij P :=
      h12M.comp hφ_meas (TauCeti.measurable_matrix_inv.comp (measurable_id.sub measurable_const))
    have hBij_meas : Measurable Bij := measurable_resolvent_submatrix hmeas Subtype.val z
    have htail := measureReal_bilinear_gt_le hp hXY
      hXi_indep (fun k ↦ hX_meas k.val i) (fun k ↦ hX_mem k.val i (2 * p)) (fun k ↦ hX_mean k.val i)
      hYj_indep (fun l ↦ hX_meas l.val j) (fun l ↦ hX_mem l.val j (2 * p)) (fun l ↦ hX_mean l.val j)
      hK2_nn (fun k ↦ hX_mom2 k.val i) (fun l ↦ hX_mom2 l.val j) hBij_meas hXYB ht
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    change (t / N) * Real.sqrt (∑ k, ∑ l, ‖Bij ω k l‖ ^ 2) <
      ‖∑ k, ∑ l, star (H ω k.val i) * Bij ω k l * H ω l.val j‖ at hω
    change t * Real.sqrt (∑ k, ∑ l, ‖Bij ω k l‖ ^ 2) <
      ‖∑ k, ∑ l, star (Xi k ω) * Bij ω k l * Yj l ω‖
    have hnorm_eq :
        ‖∑ k, ∑ l, star (Xi k ω) * Bij ω k l * Yj l ω‖ =
          (N : ℝ) * ‖∑ k, ∑ l, star (H ω k.val i) * Bij ω k l * H ω l.val j‖ := by
      have hterm (k l : {a : Fin N // a ≠ i ∧ a ≠ j}) :
          star (Xi k ω) * Bij ω k l * Yj l ω =
            ((N : ℝ) : ℂ) * (star (H ω k.val i) * Bij ω k l * H ω l.val j) := by
        have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le]
        have hstar : star ((Real.sqrt N : ℝ) : ℂ) = ((Real.sqrt N : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [Xi, Yj, X, star_mul', hstar]
        linear_combination (star (H ω k.val i) * Bij ω k l * H ω l.val j) * hsq
      simp_rw [hterm, ← Finset.mul_sum, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hN_pos.le]
    rw [hnorm_eq]
    have hmul := mul_lt_mul_of_pos_left hω hN_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne'] at hmul
  -- Union bound across all four families
  let A1 : Set Ω := ⋃ i : Fin N, ⋃ j : Fin N, {ω | t / Real.sqrt N < ‖H ω i j‖}
  let A2 : Set Ω := ⋃ i : Fin N, {ω |
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2) <
    ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
      ((‖H ω k.val i‖ ^ 2 - ∫ ω', ‖H ω' k.val i‖ ^ 2 ∂P : ℝ) : ℂ)‖}
  let A3 : Set Ω := ⋃ i : Fin N, {ω |
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2) <
    ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
      star (H ω k.val i) * R' k l * H ω l.val i‖}
  let A4 : Set Ω := ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {ω |
    let R'' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
    (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
      ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2) <
    ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
      star (H ω k.val i) * R'' k l * H ω l.val j‖}
  have hsub : {ω | ¬ IsGoodFluctAt H P z t ω} ⊆ A1 ∪ A2 ∪ A3 ∪ A4 := by
    intro ω hω
    change ¬ IsGoodFluctAt H P z t ω at hω
    by_contra hnot
    apply hω
    rw [isGoodFluctAt_def]
    simp only [A1, A2, A3, A4, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    exact ⟨fun i j ↦ le_of_not_gt (hnot.1.1.1 i j),
      fun i ↦ le_of_not_gt (hnot.1.1.2 i),
      fun i ↦ le_of_not_gt (hnot.1.2 i),
      fun i j hij ↦ le_of_not_gt (hnot.2 i j hij)⟩
  have hA1 : P.real A1 ≤ (N : ℝ) ^ 2 * (K2 / t ^ (2 * p)) := by
    calc P.real A1 ≤ ∑ i : Fin N, P.real (⋃ j : Fin N, {ω | t / Real.sqrt N < ‖H ω i j‖}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, P.real {ω | t / Real.sqrt N < ‖H ω i j‖} :=
          Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (K2 / t ^ (2 * p)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hE1 i j
      _ = (N : ℝ) ^ 2 * (K2 / t ^ (2 * p)) := by simp [sq, mul_assoc]
  have hA2 : P.real A2 ≤ (N : ℝ) ^ 2 *
      ((((2 * p : ℝ) ^ (2 * p)) * (1 + (2 : ℝ) ^ (2 * p + 1) * (1 + K4)) ^ p) / t ^ (2 * p)) := by
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    calc P.real A2 ≤ ∑ i : Fin N, _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, _ := Finset.sum_le_sum fun i _ ↦ hE2 i
      _ = (N : ℝ) * _ := by simp
      _ ≤ (N : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_right hN_le (by positivity)
  have hA3 : P.real A3 ≤ (N : ℝ) ^ 2 *
      (((4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2) / t ^ (2 * p)) := by
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    calc P.real A3 ≤ ∑ i : Fin N, _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, _ := Finset.sum_le_sum fun i _ ↦ hE3 i
      _ = (N : ℝ) * _ := by simp
      _ ≤ (N : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_right hN_le (by positivity)
  have hA4 : P.real A4 ≤ (N : ℝ) ^ 2 *
      (((((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2) / t ^ (2 * p)) := by
    calc P.real A4 ≤ ∑ i : Fin N, P.real (⋃ j : Fin N, ⋃ (_ : i ≠ j), _) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, P.real (⋃ (_ : i ≠ j), _) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N,
            (((((2 * p : ℝ) ^ (2 * p)) * (1 + K2) ^ p) ^ 2) / t ^ (2 * p)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            by_cases hij : i = j
            · subst hij; simp only [ne_eq, not_true_eq_false, iUnion_of_empty, measureReal_empty]
              positivity
            · simpa [hij] using hE4 i j hij
      _ = (N : ℝ) ^ 2 * _ := by simp [sq, mul_assoc]
  have hcomb := add_le_add (add_le_add (add_le_add hA1 hA2) hA3) hA4
  calc P.real {ω | ¬ IsGoodFluctAt H P z t ω}
      ≤ P.real (A1 ∪ A2 ∪ A3 ∪ A4) := measureReal_mono hsub
    _ ≤ P.real A1 + P.real A2 + P.real A3 + P.real A4 := by
        linarith [measureReal_union_le (μ := P) (A1 ∪ A2 ∪ A3) A4,
          measureReal_union_le (μ := P) (A1 ∪ A2) A3,
          measureReal_union_le (μ := P) A1 A2]
    _ ≤ goodFluctConst p ϑ B * (N : ℝ) ^ 2 / t ^ (2 * p) := by
        refine hcomb.trans_eq ?_
        dsimp only [goodFluctConst, K2, K4]
        ring

end ProbabilityTheory
