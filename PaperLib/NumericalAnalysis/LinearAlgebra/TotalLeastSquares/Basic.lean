module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Ordinary, Data, and Total Least Squares for Euclidean Linear Systems

Variational backward-error characterizations of ordinary least squares (OLS), data least squares
(DLS, DeGroat–Dowling 1993), and total least squares (TLS, Golub–Van Loan 1980) for rectangular
real linear systems $A x \approx b$ over `Matrix m n ℝ`, `EuclideanSpace ℝ m`, and
`EuclideanSpace ℝ n` under the Frobenius matrix norm (`Matrix.Norms.Frobenius`), proved under
standard Lean axioms:

1. **Constructive rank-at-most-one perturbations**: `PaperLib.Matrix.olsPerturbation`,
   `PaperLib.Matrix.dlsPerturbation`, `PaperLib.Matrix.tlsPerturbationMatrix`,
   `PaperLib.Matrix.tlsPerturbationVec`, and the augmented perturbation matrix
   `PaperLib.Matrix.tlsAugmentedPerturbation` (`[E | -r]`) with
   `‖[E | -r]‖_F^2 = ‖E‖_F^2 + ‖r‖_2^2`.
2. **Fixed-`x` variational reductions**: Cauchy–Schwarz lower bounds and exact `IsLeast`
   attainment for OLS (unconditional), DLS (`x ≠ 0`), and TLS (unconditional for all `x`).
3. **Global infimum equivalences & one-column specialization**: global `sInf`/`iInf` identities for
   OLS (attained via `A.pinv.toEuclideanLin b`), DLS (`b ≠ 0` and `x ≠ 0` forms), and TLS
   (unconditional), together with the one-column specialization `Matrix.replicateCol (Fin 1) y.ofLp`
   for systems $y \alpha \approx b$.
4. **Separation and sharpness witnesses**: an explicit `2 × 1` overdetermined system separating
   $\mathrm{TLS} < \mathrm{DLS} < \mathrm{OLS}$, and a `b = 0` DLS counterexample showing sharpness
   of the `b ≠ 0` (or `x ≠ 0`) condition.

## Main definitions

- `PaperLib.Matrix.tlsAugmentedPerturbation`, `PaperLib.Matrix.olsPerturbation`,
  `PaperLib.Matrix.dlsPerturbation`, `PaperLib.Matrix.tlsPerturbationMatrix`,
  `PaperLib.Matrix.tlsPerturbationVec`, `PaperLib.Matrix.euclideanFinOneEquiv`.

## Main results

- `PaperLib.Matrix.olsPerturbation_unique`, `PaperLib.Matrix.toEuclideanLin_add_dlsPerturbation`,
  `PaperLib.Matrix.toEuclideanLin_add_tlsPerturbation`,
  `PaperLib.Matrix.frobenius_norm_sq_tlsAugmentedPerturbation`,
  `PaperLib.Matrix.frobenius_norm_sq_dlsPerturbation`,
  `PaperLib.Matrix.frobenius_norm_sq_add_tlsPerturbation`.
- `PaperLib.Matrix.isLeast_ols_fixed`,
  `PaperLib.Matrix.sq_norm_sub_le_frobenius_sq_mul_sq_of_add_eq`,
  `PaperLib.Matrix.isLeast_dls_fixed`, `PaperLib.Matrix.sq_norm_sub_le_frobenius_sq_add_norm_sq`,
  `PaperLib.Matrix.isLeast_tls_fixed`.
- `PaperLib.Matrix.sInf_ols_eq_sInf_range`, `PaperLib.Matrix.isLeast_ols_pinv`,
  `PaperLib.Matrix.sInf_dls_ne_zero_eq_sInf_ne_zero`,
  `PaperLib.Matrix.sInf_dls_eq_sInf_ne_zero_of_ne_zero`,
  `PaperLib.Matrix.sInf_tls_eq_sInf_range`, `PaperLib.Matrix.sInf_tls_eq_iInf`.
- `PaperLib.Matrix.toEuclideanLin_replicateCol_finOne`,
  `PaperLib.Matrix.ols_replicateCol_finOne_eq`, `PaperLib.Matrix.dls_replicateCol_finOne_eq`,
  `PaperLib.Matrix.tls_replicateCol_finOne_eq`, `PaperLib.Matrix.sInf_ols_replicateCol_finOne`,
  `PaperLib.Matrix.sInf_dls_replicateCol_finOne`, `PaperLib.Matrix.sInf_tls_replicateCol_finOne`.
- `PaperLib.Matrix.exists_ols_dls_tls_fin_two_by_one`,
  `PaperLib.Matrix.exists_dls_zero_rhs_gap_fin_two_by_one`.

## Source correspondence

- Companion exposition:

  and
.

## References

- G. H. Golub and C. F. Van Loan, "An Analysis of the Total Least Squares Problem", *SIAM J. Numer.
  Anal.* 17(6) (1980), 883–893 (`doi:10.1137/0717073`).
- R. D. DeGroat and E. M. Dowling, "The Data Least Squares Problem and Channel Equalization",
  *IEEE Trans. Signal Process.* 41(1) (1993), 407–411 (`doi:10.1109/tsp.1993.193165`).
- S. Van Huffel and J. Vandewalle, *The Total Least Squares Problem: Computational Aspects and
  Analysis*, Frontiers in Applied Mathematics 9, SIAM, 1991 (`doi:10.1137/1.9781611971002`).
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013 (`doi:10.56021/9781421407944`).
* Shiru Li, Yong Xia, *A new Barzilai-Borwein steplength from the viewpoint of total least
  squares*, arXiv:2107.06687 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace _root_.Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section AugmentedDef

variable {m n : Type*}

/-- The augmented TLS perturbation block matrix `[E | -r] : Matrix m (n ⊕ Unit) ℝ`. -/
@[expose]
def tlsAugmentedPerturbation (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    Matrix m (n ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (E i) (fun _ ↦ -r.ofLp i) j

/-- Definitional expansion of `PaperLib.Matrix.tlsAugmentedPerturbation`. -/
theorem tlsAugmentedPerturbation_def (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    tlsAugmentedPerturbation E r =
      Matrix.of fun i j ↦ Sum.elim (E i) (fun _ ↦ -r.ofLp i) j := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.tlsAugmentedPerturbation` on left block indices. -/
@[simp, grind =]
theorem tlsAugmentedPerturbation_inl (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (i : m) (j : n) :
    tlsAugmentedPerturbation E r i (Sum.inl j) = E i j := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.tlsAugmentedPerturbation` on the right column index. -/
@[simp, grind =]
theorem tlsAugmentedPerturbation_inr (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (i : m) (u : Unit) :
    tlsAugmentedPerturbation E r i (Sum.inr u) = -r.ofLp i := rfl

/-- The augmented perturbation of `(0, 0)` is the zero matrix. -/
@[simp, grind =]
theorem tlsAugmentedPerturbation_zero :
    tlsAugmentedPerturbation (0 : Matrix m n ℝ) (0 : EuclideanSpace ℝ m) = 0 := by
  ext i j
  cases j <;> simp

end AugmentedDef

section Perturbations

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Ordinary least-squares residual perturbation `r = A x - b` satisfying `A x = b + r`. -/
@[expose]
noncomputable def olsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  A.toEuclideanLin x - b

/-- Definitional expansion of `PaperLib.Matrix.olsPerturbation`. -/
theorem olsPerturbation_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    olsPerturbation A b x = A.toEuclideanLin x - b := rfl

/-- The OLS perturbation `r = A x - b` satisfies `b + r = A x`. -/
@[simp, grind =]
theorem add_olsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    b + olsPerturbation A b x = A.toEuclideanLin x := by
  simp [olsPerturbation_def]

/-- Uniqueness of the OLS residual perturbation: any `r` solving `A x = b + r` equals
`olsPerturbation A b x`. -/
theorem olsPerturbation_unique {A : Matrix m n ℝ} {b r : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hr : A.toEuclideanLin x = b + r) :
    r = olsPerturbation A b x := by
  rw [olsPerturbation_def]
  exact eq_sub_of_add_eq' hr.symm

/-- For an exact solution `b = A x`, `PaperLib.Matrix.olsPerturbation` vanishes. -/
@[simp, grind =]
theorem olsPerturbation_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    olsPerturbation A (A.toEuclideanLin x) x = 0 := by
  simp [olsPerturbation_def]

/-- At `x = 0`, `PaperLib.Matrix.olsPerturbation` reduces to `-b`. -/
@[simp, grind =]
theorem olsPerturbation_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    olsPerturbation A b 0 = -b := by
  simp [olsPerturbation_def]

/-- Data least-squares rank-at-most-one perturbation matrix
`E = ‖x‖⁻² (b - A x) xᵀ` solving `(A + E) x = b` whenever `x ≠ 0`. -/
@[expose]
noncomputable def dlsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : Matrix m n ℝ :=
  (‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec (b - A.toEuclideanLin x).ofLp x.ofLp

/-- Definitional expansion of `PaperLib.Matrix.dlsPerturbation`. -/
theorem dlsPerturbation_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    dlsPerturbation A b x =
      (‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec (b - A.toEuclideanLin x).ofLp x.ofLp := rfl

/-- At `x = 0`, `PaperLib.Matrix.dlsPerturbation` vanishes. -/
@[simp, grind =]
theorem dlsPerturbation_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    dlsPerturbation A b 0 = 0 := by
  ext i j
  simp [dlsPerturbation_def]

/-- For an exact solution `b = A x`, `PaperLib.Matrix.dlsPerturbation` vanishes. -/
@[simp, grind =]
theorem dlsPerturbation_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    dlsPerturbation A (A.toEuclideanLin x) x = 0 := by
  ext i j
  simp [dlsPerturbation_def]

/-- Total least-squares rank-at-most-one perturbation matrix
`E = (‖x‖² + 1)⁻¹ (b - A x) xᵀ`. -/
@[expose]
noncomputable def tlsPerturbationMatrix (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : Matrix m n ℝ :=
  (‖x‖ ^ 2 + 1)⁻¹ • Matrix.vecMulVec (b - A.toEuclideanLin x).ofLp x.ofLp

/-- Definitional expansion of `PaperLib.Matrix.tlsPerturbationMatrix`. -/
theorem tlsPerturbationMatrix_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    tlsPerturbationMatrix A b x =
      (‖x‖ ^ 2 + 1)⁻¹ • Matrix.vecMulVec (b - A.toEuclideanLin x).ofLp x.ofLp := rfl

/-- At `x = 0`, `PaperLib.Matrix.tlsPerturbationMatrix` vanishes. -/
@[simp, grind =]
theorem tlsPerturbationMatrix_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    tlsPerturbationMatrix A b 0 = 0 := by
  ext i j
  simp [tlsPerturbationMatrix_def]

/-- For an exact solution `b = A x`, `PaperLib.Matrix.tlsPerturbationMatrix` vanishes. -/
@[simp, grind =]
theorem tlsPerturbationMatrix_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    tlsPerturbationMatrix A (A.toEuclideanLin x) x = 0 := by
  ext i j
  simp [tlsPerturbationMatrix_def]

/-- Total least-squares right-hand-side perturbation vector
`r = -(‖x‖² + 1)⁻¹ (b - A x)`. -/
@[expose]
noncomputable def tlsPerturbationVec (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  -(‖x‖ ^ 2 + 1)⁻¹ • (b - A.toEuclideanLin x)

/-- Definitional expansion of `PaperLib.Matrix.tlsPerturbationVec`. -/
theorem tlsPerturbationVec_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    tlsPerturbationVec A b x = -(‖x‖ ^ 2 + 1)⁻¹ • (b - A.toEuclideanLin x) := rfl

/-- At `x = 0`, `PaperLib.Matrix.tlsPerturbationVec` equals `-b`. -/
@[simp, grind =]
theorem tlsPerturbationVec_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    tlsPerturbationVec A b 0 = -b := by
  simp [tlsPerturbationVec_def]

/-- For an exact solution `b = A x`, `PaperLib.Matrix.tlsPerturbationVec` vanishes. -/
@[simp, grind =]
theorem tlsPerturbationVec_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    tlsPerturbationVec A (A.toEuclideanLin x) x = 0 := by
  simp [tlsPerturbationVec_def]

private lemma toEuclideanLin_smul_vecMulVec_ofLp (c : ℝ) (u : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    (c • Matrix.vecMulVec u.ofLp x.ofLp).toEuclideanLin x = (c * ‖x‖ ^ 2) • u := by
  have hsum_x : ∑ j : n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  apply WithLp.ofLp_injective 2
  ext i
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, PiLp.smul_apply]
  calc ∑ j : n, c * (u.ofLp i * x.ofLp j) * x.ofLp j
      = c * u.ofLp i * ∑ j : n, x.ofLp j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * ‖x‖ ^ 2 * u.ofLp i := by
        rw [hsum_x]; ring

/-- For `x ≠ 0`, `A + dlsPerturbation A b x` maps `x` exactly to `b`. -/
theorem toEuclideanLin_add_dlsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    (A + dlsPerturbation A b x).toEuclideanLin x = b := by
  have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  rw [map_add, LinearMap.add_apply, dlsPerturbation_def, toEuclideanLin_smul_vecMulVec_ofLp,
    inv_mul_cancel₀ hx_sq_ne, one_smul, add_sub_cancel]

/-- Unconditionally for all `A`, `b`, and `x`,
`(A + tlsPerturbationMatrix A b x) x = b + tlsPerturbationVec A b x`. -/
theorem toEuclideanLin_add_tlsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    (A + tlsPerturbationMatrix A b x).toEuclideanLin x = b + tlsPerturbationVec A b x := by
  have hden_ne : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [map_add, LinearMap.add_apply, tlsPerturbationMatrix_def, toEuclideanLin_smul_vecMulVec_ofLp,
    tlsPerturbationVec_def]
  apply WithLp.ofLp_injective 2
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hden_ne]
  ring

end Perturbations

section FixedPointReductions

open scoped _root_.Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_norm_sq_eq_sum_sq (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma frobenius_norm_sq_smul_vecMulVec (c : ℝ) (u : m → ℝ) (v : n → ℝ) :
    ‖c • Matrix.vecMulVec u v‖ ^ 2 =
      c ^ 2 * (∑ i : m, u i ^ 2) * (∑ j : n, v j ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  calc ∑ i : m, ∑ j : n, (c * (u i * v j)) ^ 2
      = ∑ i : m, (c ^ 2 * u i ^ 2) * ∑ j : n, v j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c ^ 2 * (∑ i : m, u i ^ 2) * ∑ j : n, v j ^ 2 := by
        rw [← Finset.sum_mul]
        have hpull : ∑ i : m, c ^ 2 * u i ^ 2 = c ^ 2 * ∑ i : m, u i ^ 2 := by
          rw [Finset.mul_sum]
        rw [hpull]

/-- Squared Frobenius norm of `[E | -r]` equals `‖E‖_F^2 + ‖r‖_2^2`. -/
theorem frobenius_norm_sq_tlsAugmentedPerturbation (E : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) :
    ‖tlsAugmentedPerturbation E r‖ ^ 2 = ‖E‖ ^ 2 + ‖r‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, tlsAugmentedPerturbation_inl,
    tlsAugmentedPerturbation_inr, neg_sq, Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs]

variable [DecidableEq n]

/-- Exact squared Frobenius norm of `PaperLib.Matrix.dlsPerturbation`:
`‖dlsPerturbation A b x‖_F^2 = ‖A x - b‖_2^2 / ‖x‖_2^2`. -/
theorem frobenius_norm_sq_dlsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    ‖dlsPerturbation A b x‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp [dlsPerturbation_zero_right]
  · have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
    have hsum_x : ∑ j : n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
    have hsum_r :
        ∑ i : m, (b - A.toEuclideanLin x).ofLp i ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 := by
      rw [← norm_neg, neg_sub]
      simpa [Real.norm_eq_abs, sq_abs] using
        (EuclideanSpace.norm_sq_eq (b - A.toEuclideanLin x)).symm
    rw [dlsPerturbation_def, frobenius_norm_sq_smul_vecMulVec, hsum_r, hsum_x]
    field_simp [hx_sq_ne]

/-- Exact squared perturbation norm of
`(tlsPerturbationMatrix A b x, tlsPerturbationVec A b x)`:
`‖E_TLS‖_F^2 + ‖r_TLS‖_2^2 = ‖A x - b‖_2^2 / (‖x‖_2^2 + 1)`. -/
theorem frobenius_norm_sq_add_tlsPerturbation (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    ‖tlsPerturbationMatrix A b x‖ ^ 2 + ‖tlsPerturbationVec A b x‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  have hden_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsum_x : ∑ j : n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  have hsum_r :
      ∑ i : m, (b - A.toEuclideanLin x).ofLp i ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [← norm_neg, neg_sub]
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (b - A.toEuclideanLin x)).symm
  have hE : ‖tlsPerturbationMatrix A b x‖ ^ 2 =
      ((‖x‖ ^ 2 + 1)⁻¹) ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [tlsPerturbationMatrix_def, frobenius_norm_sq_smul_vecMulVec, hsum_r, hsum_x]
  have hr : ‖tlsPerturbationVec A b x‖ ^ 2 =
      ((‖x‖ ^ 2 + 1)⁻¹) ^ 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [tlsPerturbationVec_def, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow,
      show ‖b - A.toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 by rw [← norm_neg, neg_sub]]
  rw [hE, hr]
  field_simp [hden_pos.ne']

/-- **Fixed-`x` OLS variational equivalence**:
`‖A x - b‖_2^2` is the exact minimum of `{‖r‖_2^2 | A x = b + r}`, attained uniquely at
`r = olsPerturbation A b x` (see `PaperLib.Matrix.olsPerturbation_unique`). -/
theorem isLeast_ols_fixed (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsLeast {v : ℝ | ∃ r : EuclideanSpace ℝ m, A.toEuclideanLin x = b + r ∧ v = ‖r‖ ^ 2}
      (‖A.toEuclideanLin x - b‖ ^ 2) := by
  refine ⟨⟨olsPerturbation A b x, (add_olsPerturbation A b x).symm, rfl⟩, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  rw [olsPerturbation_unique hr, olsPerturbation_def]

/-- **DLS Cauchy–Schwarz residual bound**: if `(A + E) x = b`, then
`‖A x - b‖_2^2 ≤ ‖E‖_F^2 * ‖x‖_2^2`. -/
theorem sq_norm_sub_le_frobenius_sq_mul_sq_of_add_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {E : Matrix m n ℝ} {x : EuclideanSpace ℝ n} (hsol : (A + E).toEuclideanLin x = b) :
    ‖A.toEuclideanLin x - b‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖x‖ ^ 2 := by
  have hEx : E.toEuclideanLin x = b - A.toEuclideanLin x := by
    rw [map_add, LinearMap.add_apply] at hsol
    exact eq_sub_of_add_eq' hsol
  have hnorm_eq : ‖A.toEuclideanLin x - b‖ ^ 2 = ‖E.toEuclideanLin x‖ ^ 2 := by
    rw [hEx, ← norm_neg, neg_sub]
  rw [hnorm_eq, EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (E.toEuclideanLin x).ofLp i ^ 2 = (∑ j : n, E i j * x.ofLp j) ^ 2 := by
    simp [toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hrow]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) (fun j ↦ x.ofLp j)

/-- **Fixed-`x` DLS variational equivalence (`x ≠ 0`)**:
`‖A x - b‖_2^2 / ‖x‖_2^2` is the exact minimum of `{‖E‖_F^2 | (A + E) x = b}`. -/
theorem isLeast_dls_fixed (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n}
    (hx : x ≠ 0) :
    IsLeast {v : ℝ | ∃ E : Matrix m n ℝ, (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2}
      (‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2) := by
  refine ⟨⟨dlsPerturbation A b x, toEuclideanLin_add_dlsPerturbation A b hx,
    (frobenius_norm_sq_dlsPerturbation A b x).symm⟩, ?_⟩
  rintro v ⟨E, hE, rfl⟩
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (div_le_iff₀ hx_pos).mpr (sq_norm_sub_le_frobenius_sq_mul_sq_of_add_eq A b hE)

/-- **TLS Cauchy–Schwarz residual bound**: if `(A + E) x = b + r`, then
`‖A x - b‖_2^2 ≤ (‖E‖_F^2 + ‖r‖_2^2) * (‖x‖_2^2 + 1)`. -/
theorem sq_norm_sub_le_frobenius_sq_add_norm_sq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {E : Matrix m n ℝ} {r : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hsol : (A + E).toEuclideanLin x = b + r) :
    ‖A.toEuclideanLin x - b‖ ^ 2 ≤ (‖E‖ ^ 2 + ‖r‖ ^ 2) * (‖x‖ ^ 2 + 1) := by
  let xAug : EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim x.ofLp (fun _ ↦ 1))
  let EAug : Matrix m (n ⊕ Unit) ℝ := tlsAugmentedPerturbation E r
  have haug_act : EAug.toEuclideanLin xAug = b - A.toEuclideanLin x := by
    rw [map_add, LinearMap.add_apply] at hsol
    apply WithLp.ofLp_injective 2
    ext i
    have hsol_i : (A.toEuclideanLin x).ofLp i + (E.toEuclideanLin x).ofLp i =
        b.ofLp i + r.ofLp i := congrFun (congrArg WithLp.ofLp hsol) i
    have hAx_i : (A.toEuclideanLin x).ofLp i = ∑ j : n, A i j * x.ofLp j := by
      simp [toLpLin_apply, Matrix.mulVec, dotProduct]
    have hEx_i : (E.toEuclideanLin x).ofLp i = ∑ j : n, E i j * x.ofLp j := by
      simp [toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [EAug, xAug, tlsAugmentedPerturbation_def, toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      mul_one, PiLp.sub_apply]
    linarith
  have hzero :
      ((0 : Matrix m (n ⊕ Unit) ℝ) + EAug).toEuclideanLin xAug = b - A.toEuclideanLin x := by
    simpa only [zero_add] using haug_act
  have hcs := sq_norm_sub_le_frobenius_sq_mul_sq_of_add_eq (0 : Matrix m (n ⊕ Unit) ℝ)
    (b - A.toEuclideanLin x) hzero
  have hlhs : ‖(0 : Matrix m (n ⊕ Unit) ℝ).toEuclideanLin xAug - (b - A.toEuclideanLin x)‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 := by
    simp only [map_zero, LinearMap.zero_apply, zero_sub, norm_neg]
    rw [← norm_neg, neg_sub]
  have hxAug : ‖xAug‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [xAug, Fintype.sum_sum_type]
  rw [hlhs, hxAug, frobenius_norm_sq_tlsAugmentedPerturbation] at hcs
  exact hcs

/-- **Fixed-`x` TLS variational equivalence (unconditional for all `x`)**:
`‖A x - b‖_2^2 / (‖x‖_2^2 + 1)` is the exact minimum of
`{‖E‖_F^2 + ‖r‖_2^2 | (A + E) x = b + r}`. -/
theorem isLeast_tls_fixed (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsLeast
      {v : ℝ | ∃ (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m),
        (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2}
      (‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by
  refine ⟨⟨tlsPerturbationMatrix A b x, tlsPerturbationVec A b x,
    toEuclideanLin_add_tlsPerturbation A b x,
    (frobenius_norm_sq_add_tlsPerturbation A b x).symm⟩, ?_⟩
  rintro v ⟨E, r, hsol, rfl⟩
  have hden_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  exact (div_le_iff₀ hden_pos).mpr (sq_norm_sub_le_frobenius_sq_add_norm_sq A b hsol)

end FixedPointReductions

section GlobalInfima

open scoped _root_.Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma sInf_eq_sInf_of_forall_mem_le {S₁ S₂ : Set ℝ}
    (h1_ne : S₁.Nonempty) (h2_ne : S₂.Nonempty) (h1_bdd : BddBelow S₁) (h2_bdd : BddBelow S₂)
    (h12 : ∀ a ∈ S₁, ∃ b ∈ S₂, b ≤ a) (h21 : ∀ b ∈ S₂, ∃ a ∈ S₁, a ≤ b) :
    sInf S₁ = sInf S₂ := by
  refine le_antisymm ?_ ?_
  · refine le_csInf h2_ne fun b hb ↦ ?_
    obtain ⟨a, ha, hab⟩ := h21 b hb
    exact (csInf_le h1_bdd ha).trans hab
  · refine le_csInf h1_ne fun a ha ↦ ?_
    obtain ⟨b, hb, hba⟩ := h12 a ha
    exact (csInf_le h2_bdd hb).trans hba

/-- **Global OLS variational equivalence**:
`sInf {‖r‖_2^2 | ∃ x, A x = b + r} = sInf (Set.range fun x ↦ ‖A x - b‖_2^2)`. -/
theorem sInf_ols_eq_sInf_range (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n),
        A.toEuclideanLin x = b + r ∧ v = ‖r‖ ^ 2} =
      sInf (Set.range fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - b‖ ^ 2) := by
  refine sInf_eq_sInf_of_forall_mem_le
    ⟨‖olsPerturbation A b 0‖ ^ 2, olsPerturbation A b 0, 0,
      (add_olsPerturbation A b 0).symm, rfl⟩
    ⟨‖A.toEuclideanLin 0 - b‖ ^ 2, 0, rfl⟩
    ⟨0, by rintro _ ⟨r, x, _, rfl⟩; positivity⟩
    ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
    ?_ ?_
  · rintro _ ⟨r, x, hsol, rfl⟩
    exact ⟨‖A.toEuclideanLin x - b‖ ^ 2, ⟨x, rfl⟩, (isLeast_ols_fixed A b x).2 ⟨r, hsol, rfl⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨‖olsPerturbation A b x‖ ^ 2,
      ⟨olsPerturbation A b x, x, (add_olsPerturbation A b x).symm, rfl⟩, le_rfl⟩

/-- **Global OLS attainment via Moore–Penrose pseudoinverse**:
`(olsPerturbation A b x₀, x₀)` with `x₀ = A.pinv.toEuclideanLin b` attains the global OLS minimum.
-/
theorem isLeast_ols_pinv [DecidableEq m] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsLeast
      {v : ℝ | ∃ (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n),
        A.toEuclideanLin x = b + r ∧ v = ‖r‖ ^ 2}
      (‖A.toEuclideanLin (A.pinv.toEuclideanLin b) - b‖ ^ 2) := by
  let x₀ := A.pinv.toEuclideanLin b
  refine ⟨⟨olsPerturbation A b x₀, x₀, (add_olsPerturbation A b x₀).symm, rfl⟩, ?_⟩
  rintro _ ⟨r, x, hsol, rfl⟩
  have h1 := (isLeast_ols_fixed A b x).2 ⟨r, hsol, rfl⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (isLeastSquaresSol_pinv A b x) 2
  exact h2.trans h1

/-- **Global DLS equivalence restricted to `x ≠ 0`** (valid for all `A` and `b`). -/
theorem sInf_dls_ne_zero_eq_sInf_ne_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        x ≠ 0 ∧ (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2} =
      sInf {v : ℝ | ∃ x : EuclideanSpace ℝ n,
        x ≠ 0 ∧ v = ‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2} := by
  by_cases hne : ∃ x : EuclideanSpace ℝ n, x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hne
    refine sInf_eq_sInf_of_forall_mem_le
      ⟨‖dlsPerturbation A b x₀‖ ^ 2, dlsPerturbation A b x₀, x₀, hx₀,
        toEuclideanLin_add_dlsPerturbation A b hx₀, rfl⟩
      ⟨‖A.toEuclideanLin x₀ - b‖ ^ 2 / ‖x₀‖ ^ 2, x₀, hx₀, rfl⟩
      ⟨0, by rintro _ ⟨E, x, _, _, rfl⟩; positivity⟩
      ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
      ?_ ?_
    · rintro _ ⟨E, x, hx, hsol, rfl⟩
      exact ⟨‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2, ⟨x, hx, rfl⟩,
        (isLeast_dls_fixed A b hx).2 ⟨E, hsol, rfl⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨‖dlsPerturbation A b x‖ ^ 2,
        ⟨dlsPerturbation A b x, x, hx, toEuclideanLin_add_dlsPerturbation A b hx, rfl⟩,
        (frobenius_norm_sq_dlsPerturbation A b x).le⟩
  · have hS1 : {v : ℝ | ∃ (E : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        x ≠ 0 ∧ (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨E, x, hx, _⟩; exact hne ⟨x, hx⟩
    have hS2 : {v : ℝ | ∃ x : EuclideanSpace ℝ n,
        x ≠ 0 ∧ v = ‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hne ⟨x, hx⟩
    rw [hS1, hS2]

/-- **Global DLS equivalence for nonzero observations `b ≠ 0`**: when `b ≠ 0`, every solution of
`(A + E) x = b` automatically satisfies `x ≠ 0`, so the unrestricted DLS infimum equals
`sInf {‖A x - b‖_2^2 / ‖x‖_2^2 | x ≠ 0}`. -/
theorem sInf_dls_eq_sInf_ne_zero_of_ne_zero (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m}
    (hb : b ≠ 0) :
    sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2} =
      sInf {v : ℝ | ∃ x : EuclideanSpace ℝ n,
        x ≠ 0 ∧ v = ‖A.toEuclideanLin x - b‖ ^ 2 / ‖x‖ ^ 2} := by
  have hset : {v : ℝ | ∃ (E : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2} =
      {v : ℝ | ∃ (E : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        x ≠ 0 ∧ (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2} := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨E, x, hsol, rfl⟩
      have hx : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0, map_zero] at hsol; exact hsol.symm)
      exact ⟨E, x, hx, hsol, rfl⟩
    · rintro ⟨E, x, _, hsol, rfl⟩
      exact ⟨E, x, hsol, rfl⟩
  rw [hset]
  exact sInf_dls_ne_zero_eq_sInf_ne_zero A b

/-- **Global TLS variational equivalence**: unconditionally for all `A` and `b`,
`sInf {‖E‖_F^2 + ‖r‖_2^2 | ∃ x, (A + E) x = b + r}` equals
`sInf (Set.range fun x ↦ ‖A x - b‖_2^2 / (‖x‖_2^2 + 1))`. -/
theorem sInf_tls_eq_sInf_range (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n),
        (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2} =
      sInf (Set.range fun x : EuclideanSpace ℝ n ↦
        ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by
  refine sInf_eq_sInf_of_forall_mem_le
    ⟨‖tlsPerturbationMatrix A b 0‖ ^ 2 + ‖tlsPerturbationVec A b 0‖ ^ 2,
      tlsPerturbationMatrix A b 0, tlsPerturbationVec A b 0, 0,
      toEuclideanLin_add_tlsPerturbation A b 0, rfl⟩
    ⟨‖A.toEuclideanLin 0 - b‖ ^ 2 / (‖(0 : EuclideanSpace ℝ n)‖ ^ 2 + 1), 0, rfl⟩
    ⟨0, by rintro _ ⟨E, r, x, _, rfl⟩; positivity⟩
    ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
    ?_ ?_
  · rintro _ ⟨E, r, x, hsol, rfl⟩
    exact ⟨‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1), ⟨x, rfl⟩,
      (isLeast_tls_fixed A b x).2 ⟨E, r, hsol, rfl⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨‖tlsPerturbationMatrix A b x‖ ^ 2 + ‖tlsPerturbationVec A b x‖ ^ 2,
      ⟨tlsPerturbationMatrix A b x, tlsPerturbationVec A b x, x,
        toEuclideanLin_add_tlsPerturbation A b x, rfl⟩,
      (frobenius_norm_sq_add_tlsPerturbation A b x).le⟩

/-- Indexed `iInf` form of the global TLS variational equivalence. -/
theorem sInf_tls_eq_iInf (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n),
        (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2} =
      ⨅ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) :=
  sInf_tls_eq_sInf_range A b

end GlobalInfima

section OneColumn

open scoped _root_.Matrix.Norms.Frobenius

variable {m : Type*}

/-- The action of the one-column matrix `Matrix.replicateCol (Fin 1) y.ofLp` on
`WithLp.toLp 2 ![α] : EuclideanSpace ℝ (Fin 1)` equals scalar multiplication `α • y`. -/
theorem toEuclideanLin_replicateCol_finOne (y : EuclideanSpace ℝ m) (α : ℝ) :
    (Matrix.replicateCol (Fin 1) y.ofLp).toEuclideanLin (WithLp.toLp 2 ![α]) = α • y := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Squared Euclidean norm of the one-dimensional coordinate vector `WithLp.toLp 2 ![α]`. -/
@[simp, grind =]
theorem norm_sq_withLp_finOne (α : ℝ) :
    ‖(WithLp.toLp 2 ![α] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = α ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
@[expose]
def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ ℝ where
  toFun x := x.ofLp 0
  invFun α := WithLp.toLp 2 ![α]
  left_inv x := WithLp.ofLp_injective 2 (by ext i; fin_cases i; rfl)
  right_inv _ := rfl

@[simp, grind =]
theorem euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = x.ofLp 0 := rfl

@[simp, grind =]
theorem euclideanFinOneEquiv_symm_apply (α : ℝ) :
    euclideanFinOneEquiv.symm α = WithLp.toLp 2 ![α] := rfl

section FintypeM

variable [Fintype m]

/-- One-column fixed-`α` OLS residual norm. -/
theorem ols_replicateCol_finOne_eq (y s : EuclideanSpace ℝ m) (α : ℝ) :
    ‖(Matrix.replicateCol (Fin 1) y.ofLp).toEuclideanLin (WithLp.toLp 2 ![α]) - s‖ ^ 2 =
      ‖α • y - s‖ ^ 2 := by
  rw [toEuclideanLin_replicateCol_finOne]

/-- One-column fixed-`α` DLS quotient. -/
theorem dls_replicateCol_finOne_eq (y s : EuclideanSpace ℝ m) (α : ℝ) :
    ‖(Matrix.replicateCol (Fin 1) y.ofLp).toEuclideanLin (WithLp.toLp 2 ![α]) - s‖ ^ 2 /
        ‖(WithLp.toLp 2 ![α] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
      ‖α • y - s‖ ^ 2 / α ^ 2 := by
  rw [toEuclideanLin_replicateCol_finOne, norm_sq_withLp_finOne]

/-- One-column fixed-`α` TLS quotient. -/
theorem tls_replicateCol_finOne_eq (y s : EuclideanSpace ℝ m) (α : ℝ) :
    ‖(Matrix.replicateCol (Fin 1) y.ofLp).toEuclideanLin (WithLp.toLp 2 ![α]) - s‖ ^ 2 /
        (‖(WithLp.toLp 2 ![α] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + 1) =
      ‖α • y - s‖ ^ 2 / (α ^ 2 + 1) := by
  rw [toEuclideanLin_replicateCol_finOne, norm_sq_withLp_finOne]

/-- One-column global OLS equivalence for `y α ≈ s`. -/
theorem sInf_ols_replicateCol_finOne (y s : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (r : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ (Fin 1)),
        (Matrix.replicateCol (Fin 1) y.ofLp).toEuclideanLin x = s + r ∧ v = ‖r‖ ^ 2} =
      sInf (Set.range fun α : ℝ ↦ ‖α • y - s‖ ^ 2) := by
  rw [sInf_ols_eq_sInf_range]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.ofLp 0, ?_⟩
    dsimp only
    rw [← ols_replicateCol_finOne_eq, show WithLp.toLp 2 ![x.ofLp 0] = x from
      euclideanFinOneEquiv.left_inv x]
  · rintro ⟨α, rfl⟩
    exact ⟨WithLp.toLp 2 ![α], ols_replicateCol_finOne_eq y s α⟩

/-- One-column global DLS equivalence for `y α ≈ s` when `s ≠ 0`. -/
theorem sInf_dls_replicateCol_finOne (y : EuclideanSpace ℝ m) {s : EuclideanSpace ℝ m}
    (hs : s ≠ 0) :
    sInf {v : ℝ | ∃ (E : Matrix m (Fin 1) ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        (Matrix.replicateCol (Fin 1) y.ofLp + E).toEuclideanLin x = s ∧ v = ‖E‖ ^ 2} =
      sInf {v : ℝ | ∃ α : ℝ, α ≠ 0 ∧ v = ‖α • y - s‖ ^ 2 / α ^ 2} := by
  rw [sInf_dls_eq_sInf_ne_zero_of_ne_zero _ hs]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx <| WithLp.ofLp_injective 2 (by
      ext i; fin_cases i; exact h0)
    refine ⟨x.ofLp 0, hx0, ?_⟩
    rw [← dls_replicateCol_finOne_eq, show WithLp.toLp 2 ![x.ofLp 0] = x from
      euclideanFinOneEquiv.left_inv x]
  · rintro ⟨α, hα, rfl⟩
    have hx : (WithLp.toLp 2 ![α] : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h0 ↦ hα <| by
      simpa using congrFun (congrArg WithLp.ofLp h0) 0
    exact ⟨WithLp.toLp 2 ![α], hx, (dls_replicateCol_finOne_eq y s α).symm⟩

/-- One-column global TLS equivalence for `y α ≈ s` (unconditional). -/
theorem sInf_tls_replicateCol_finOne (y s : EuclideanSpace ℝ m) :
    sInf {v : ℝ | ∃ (E : Matrix m (Fin 1) ℝ) (r : EuclideanSpace ℝ m)
          (x : EuclideanSpace ℝ (Fin 1)),
        (Matrix.replicateCol (Fin 1) y.ofLp + E).toEuclideanLin x = s + r ∧
          v = ‖E‖ ^ 2 + ‖r‖ ^ 2} =
      sInf (Set.range fun α : ℝ ↦ ‖α • y - s‖ ^ 2 / (α ^ 2 + 1)) := by
  rw [sInf_tls_eq_sInf_range]
  congr 1
  ext v
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.ofLp 0, ?_⟩
    dsimp only
    rw [← tls_replicateCol_finOne_eq, show WithLp.toLp 2 ![x.ofLp 0] = x from
      euclideanFinOneEquiv.left_inv x]
  · rintro ⟨α, rfl⟩
    exact ⟨WithLp.toLp 2 ![α], tls_replicateCol_finOne_eq y s α⟩

end FintypeM

end OneColumn

section Witnesses

open scoped _root_.Matrix.Norms.Frobenius

private lemma norm_sq_finTwo_sub (y b : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ‖α • y - b‖ ^ 2 = (α * y.ofLp 0 - b.ofLp 0) ^ 2 + (α * y.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Overdetermined `2 × 1` witness separating OLS, DLS, and TLS: for `y = (1, 1)` and
`b = (2, 0)`, the global infima satisfy `TLS < DLS < OLS` (with `OLS = 2`, `DLS = 1`, and
`TLS = 3 - √5 ≤ 4 / 5 < 1`). -/
theorem exists_ols_dls_tls_fin_two_by_one :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) y.ofLp
    let vOLS := sInf {v : ℝ | ∃ (r : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)),
      A.toEuclideanLin x = b + r ∧ v = ‖r‖ ^ 2}
    let vDLS := sInf {v : ℝ | ∃ (E : Matrix (Fin 2) (Fin 1) ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      (A + E).toEuclideanLin x = b ∧ v = ‖E‖ ^ 2}
    let vTLS := sInf {v : ℝ | ∃ (E : Matrix (Fin 2) (Fin 1) ℝ) (r : EuclideanSpace ℝ (Fin 2))
        (x : EuclideanSpace ℝ (Fin 1)),
      (A + E).toEuclideanLin x = b + r ∧ v = ‖E‖ ^ 2 + ‖r‖ ^ 2}
    b ≠ 0 ∧ vOLS = 2 ∧ vDLS = 1 ∧ vTLS = 3 - Real.sqrt 5 ∧ vTLS ≤ 4 / 5 ∧
      vTLS < vDLS ∧ vDLS < vOLS := by
  intro y b A vOLS vDLS vTLS
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    simp [b] at h0'
  have hq (α : ℝ) : ‖α • y - b‖ ^ 2 = 2 * α ^ 2 - 4 * α + 4 := by
    rw [norm_sq_finTwo_sub]
    simp [y, b]
    ring
  have hvOLS : vOLS = 2 := by
    dsimp [vOLS, A]
    rw [sInf_ols_replicateCol_finOne]
    refine IsLeast.csInf_eq ⟨⟨1, by dsimp only; rw [hq 1]; norm_num⟩, ?_⟩
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [hq α]
    nlinarith [sq_nonneg (α - 1)]
  have hvDLS : vDLS = 1 := by
    dsimp [vDLS, A]
    rw [sInf_dls_replicateCol_finOne y hb_ne]
    refine IsLeast.csInf_eq ⟨⟨2, two_ne_zero, by rw [hq 2]; norm_num⟩, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    rw [hq α, le_div_iff₀ (sq_pos_of_ne_zero hα)]
    nlinarith [sq_nonneg (α - 2)]
  have hvTLS : vTLS = 3 - Real.sqrt 5 := by
    dsimp [vTLS, A]
    rw [sInf_tls_replicateCol_finOne]
    set r5 : ℝ := Real.sqrt 5
    have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hr5_gt : 2 < r5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    let α₀ : ℝ := (r5 + 1) / 2
    have hα₀_sq : α₀ ^ 2 = (r5 + 3) / 2 := by
      dsimp [α₀]
      nlinarith [hr5_sq]
    have hval : ‖α₀ • y - b‖ ^ 2 / (α₀ ^ 2 + 1) = 3 - r5 := by
      have hden : α₀ ^ 2 + 1 ≠ 0 := by positivity
      rw [hq α₀, div_eq_iff hden, hα₀_sq]
      dsimp [α₀]
      nlinarith [hr5_sq]
    refine IsLeast.csInf_eq ⟨⟨α₀, hval⟩, ?_⟩
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [hq α, le_div_iff₀ (by positivity)]
    have hdiff : (2 * α ^ 2 - 4 * α + 4) - (3 - r5) * (α ^ 2 + 1) =
        (r5 - 1) * (α - α₀) ^ 2 := by
      have hcross : (r5 - 1) * α₀ = 2 := by
        dsimp [α₀]
        nlinarith [hr5_sq]
      have hconst : (r5 - 1) * α₀ ^ 2 = r5 + 1 := by
        rw [hα₀_sq]
        nlinarith [hr5_sq]
      calc (2 * α ^ 2 - 4 * α + 4) - (3 - r5) * (α ^ 2 + 1)
          = (r5 - 1) * α ^ 2 - 2 * ((r5 - 1) * α₀) * α + (r5 - 1) * α₀ ^ 2 := by
            rw [hcross, hconst]; ring
        _ = (r5 - 1) * (α - α₀) ^ 2 := by ring
    have hnn : 0 ≤ (r5 - 1) * (α - α₀) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hvTLS_le : vTLS ≤ 4 / 5 := by
    rw [hvTLS]
    have h5 : (11 / 5 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hb_ne, hvOLS, hvDLS, hvTLS, hvTLS_le, by linarith, by linarith⟩

/-- Sharpness witness for DLS when `b = 0`: for `y = (1, 1)` and `b = 0`, the unrestricted DLS
infimum is `0` (attained at `(E, x) = (0, 0)`), whereas restricting to `x ≠ 0` gives `2`. -/
theorem exists_dls_zero_rhs_gap_fin_two_by_one :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) y.ofLp
    sInf {v : ℝ | ∃ (E : Matrix (Fin 2) (Fin 1) ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        (A + E).toEuclideanLin x = 0 ∧ v = ‖E‖ ^ 2} = 0 ∧
      sInf {v : ℝ | ∃ (E : Matrix (Fin 2) (Fin 1) ℝ) (x : EuclideanSpace ℝ (Fin 1)),
        x ≠ 0 ∧ (A + E).toEuclideanLin x = 0 ∧ v = ‖E‖ ^ 2} = 2 := by
  intro y A
  refine ⟨?_, ?_⟩
  · refine IsLeast.csInf_eq ⟨⟨0, 0, by simp, by simp⟩, ?_⟩
    rintro _ ⟨E, x, _, rfl⟩
    positivity
  · rw [sInf_dls_ne_zero_eq_sInf_ne_zero]
    have hnorm (x : EuclideanSpace ℝ (Fin 1)) (hx : x ≠ 0) :
        ‖A.toEuclideanLin x - 0‖ ^ 2 / ‖x‖ ^ 2 = 2 := by
      have hxeq : x = WithLp.toLp 2 ![x.ofLp 0] := (euclideanFinOneEquiv.left_inv x).symm
      have hx0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx <| WithLp.ofLp_injective 2 (by
        ext i; fin_cases i; exact h0)
      rw [hxeq, sub_zero, toEuclideanLin_replicateCol_finOne, norm_sq_withLp_finOne, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, show ‖y‖ ^ 2 = 2 by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]; norm_num]
      field_simp [hx0]
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have he0 : e0 ≠ 0 := fun h0 ↦ by
      have h0' := congrFun (congrArg WithLp.ofLp h0) 0
      simp [e0] at h0'
    refine IsLeast.csInf_eq ⟨⟨e0, he0, (hnorm e0 he0).symm⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hnorm x hx]

end Witnesses

end PaperLib.Matrix
