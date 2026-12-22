module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complex Matrix Exponential Integrals, Exact Inverse Identities, and Neumann Series

This module establishes exact integral representations, resolvent-free inverse identities, and
convergent Neumann-series expansions for complex square matrices $A \in M_\iota(\mathbb{C})$ in
terms of the entire $\varphi$-function power series `NumericalAnalysis.phiSeries`:

1. **Single-integral $\varphi_1$ and exact matrix inverse identities**: norm-instance-free
   matrix-vector Bochner integral
   $\int_0^t \exp(\mathrm{i} \tau A) v\,d\tau = (t \varphi_1(\mathrm{i} t A)) v$, matrix-valued
   Bochner integral $\int_0^t \exp(\mathrm{i} \tau A)\,d\tau = t \varphi_1(\mathrm{i} t A)$,
   singularity-free algebraic relations
   $A (t \varphi_1(\mathrm{i} t A)) = \mathrm{i} (I - \exp(\mathrm{i} t A))$ and
   $((-\mathrm{i} t) \varphi_1(\mathrm{i} t A)) A = I - \exp(\mathrm{i} t A)$, and exact inverse
   identities $A^{-1} = -\mathrm{i} t (I - \exp(\mathrm{i} t A))^{-1} \varphi_1(\mathrm{i} t A) =
   -\mathrm{i} (I - \exp(\mathrm{i} t A))^{-1} \int_0^t \exp(\mathrm{i} \tau A)\,d\tau$.
2. **Neumann-series inverse expansion for diagonalizable matrices with positive-imaginary
   spectrum**: invertibility of $A$ and $I - \exp(\mathrm{i} t A)$ when $t > 0$ and every
   eigenvalue $d_i$ of $A$ satisfies $\mathrm{Im}(d_i) > 0$, entrywise convergence of
   $\sum_{n=0}^\infty \varphi_0(\mathrm{i} t A)^n = \sum_{n=0}^\infty \exp(\mathrm{i} n t A)$ to
   $(I - \exp(\mathrm{i} t A))^{-1}$, and the resulting series representation of $A^{-1}$.
3. **Double-integral $\varphi_2$ representations and inverse identity**:
   $\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A)\,d\tau\,ds = h \varphi_2(\mathrm{i} h A)$,
   the algebraic relation $A (h \varphi_2(\mathrm{i} h A)) = \mathrm{i} (I - \varphi_1(\mathrm{i} h
   A))$,
   and $A^{-1} = -\mathrm{i} h (I - \varphi_1(\mathrm{i} h A))^{-1} \varphi_2(\mathrm{i} h A)$.

## Main declarations

- `NumericalAnalysis.intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one`,
  `NumericalAnalysis.mul_phiSeries_one_eq_I_smul_one_sub_exp`,
  `NumericalAnalysis.neg_I_smul_phiSeries_one_mul_eq_one_sub_exp`,
  `NumericalAnalysis.intervalIntegral_exp_I_mul_eq_smul_phiSeries_one`,
  `NumericalAnalysis.intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp`,
  `NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one`,
  `NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral`: single-integral
  $\varphi_1$ identities and exact matrix inverse representations.
- `NumericalAnalysis.isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos`,
  `NumericalAnalysis.isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos`,
  `NumericalAnalysis.hasSum_phiSeries_zero_pow_inv_one_sub_exp`,
  `NumericalAnalysis.hasSum_exp_I_nsmul_inv_one_sub_exp`,
  `NumericalAnalysis.tsum_exp_I_nsmul_eq_inv_one_sub_exp`,
  `NumericalAnalysis.inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one`: Neumann-series
  expansion of $(I - \exp(\mathrm{i} t A))^{-1}$ and $A^{-1}$ for diagonalizable matrices with
  positive eigenvalue imaginary parts.
- `NumericalAnalysis.double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two`,
  `NumericalAnalysis.double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two`,
  `NumericalAnalysis.mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one`,
  `NumericalAnalysis.double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one`,
  `NumericalAnalysis.inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two`:
  double-integral $\varphi_2$ representations and exact $\varphi_2$ matrix inverse identity.

## References

* Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, Changqing Ye, *MatExPre: A matrix
  exponential preconditioner for the high-frequency Helmholtz equation*, arXiv:2506.03617 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open MeasureTheory Filter
open scoped Matrix Topology

/-! ### Single-Integral $\varphi_1$ Identities and Exact Matrix Inverse Formulas -/

section MatrixInverseFormulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_eq_of_mul_eq {R : Type*} [CommRing R] {A B X : Matrix ι ι R}
    (hA : IsUnit A) (hB : IsUnit B) (hX : X * A = B) :
    A⁻¹ = B⁻¹ * X := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [← Matrix.one_mul A⁻¹, ← Matrix.nonsing_inv_mul B hdetB, ← hX, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]

/-- Norm-instance-free matrix-vector single-integral identity: for any $A \in M_\iota(\mathbb{C})$,
$t \in \mathbb{R}$, and $v \in \mathbb{C}^\iota$,
$\int_0^t \exp(\mathrm{i} \tau A) v\,d\tau = (t \varphi_1(\mathrm{i} t A)) v$. -/
theorem intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one
    (A : Matrix ι ι ℂ) (t : ℝ) (v : ι → ℂ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v =
      ((t : ℂ) • phiSeries 1 ((Complex.I * (t : ℂ)) • A)) *ᵥ v := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := t) ht
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v =
        t • ∫ θ in (0 : ℝ)..1,
          NormedSpace.exp ((Complex.I * ((t * θ : ℝ) : ℂ)) • A) *ᵥ v := by
      rw [hcomp, smul_inv_smul₀ ht]
    rw [hsubst, Matrix.smul_mulVec, matrix_phiSeries_succ_mulVec_eq_integral_sub 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    have hsmul_eq : ∀ w : ι → ℂ, t • w = (t : ℂ) • w := fun w ↦ by
      ext i; simp [Complex.real_smul]
    rw [hsmul_eq]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hmat : ((Complex.I * ((t * θ : ℝ) : ℂ)) • A) =
        θ • ((Complex.I * (t : ℂ)) • A) := by
      ext r c; simp [Complex.real_smul]; ring
    rw [hmat]

/-- Singularity-free left algebraic $\varphi_1$ relation valid for all $A \in M_\iota(\mathbb{C})$
and $t \in \mathbb{R}$: $A (t \varphi_1(\mathrm{i} t A)) =
  \mathrm{i} (I - \exp(\mathrm{i} t A))$. -/
theorem mul_phiSeries_one_eq_I_smul_one_sub_exp (A : Matrix ι ι ℂ) (t : ℝ) :
    A * ((t : ℂ) • phiSeries 1 ((Complex.I * (t : ℂ)) • A)) =
      Complex.I • (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) := by
  have hrec := matrix_mul_phiSeries_succ 0 ((Complex.I * (t : ℂ)) • A)
  rw [matrix_phiSeries_zero] at hrec
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  have hsmul := congrArg (fun M : Matrix ι ι ℂ ↦ (-Complex.I) • M) hrec
  have hlhs : (-Complex.I) • (((Complex.I * (t : ℂ)) • A) *
      phiSeries 1 ((Complex.I * (t : ℂ)) • A)) =
      A * ((t : ℂ) • phiSeries 1 ((Complex.I * (t : ℂ)) • A)) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (-Complex.I) * (Complex.I * (t : ℂ)) = (t : ℂ) by simp [← mul_assoc]]
  have hrhs : (-Complex.I) • (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) - 1) =
      Complex.I • (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) := by
    ext r c; simp; ring
  rwa [hlhs, hrhs] at hsmul

/-- Right-multiplied algebraic $\varphi_1$ identity valid for all $A \in M_\iota(\mathbb{C})$ and
$t \in \mathbb{R}$: $((-\mathrm{i} t) \varphi_1(\mathrm{i} t A)) A = I - \exp(\mathrm{i} t A)$. -/
theorem neg_I_smul_phiSeries_one_mul_eq_one_sub_exp (A : Matrix ι ι ℂ) (t : ℝ) :
    ((-Complex.I * (t : ℂ)) • phiSeries 1 ((Complex.I * (t : ℂ)) • A)) * A =
      1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
  have hrec := matrix_phiSeries_succ_mul 0 ((Complex.I * (t : ℂ)) • A)
  rw [matrix_phiSeries_zero] at hrec
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  calc ((-Complex.I * (t : ℂ)) • phiSeries 1 ((Complex.I * (t : ℂ)) • A)) * A
      = -(phiSeries 1 ((Complex.I * (t : ℂ)) • A) * ((Complex.I * (t : ℂ)) • A)) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, neg_smul]
    _ = -(NormedSpace.exp ((Complex.I * (t : ℂ)) • A) - 1) := by rw [hrec]
    _ = 1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := neg_sub _ _

/-- Exact $\varphi_1$ matrix inverse identity: when $A$ and $I - \exp(\mathrm{i} t A)$ are
invertible, $A^{-1} = -\mathrm{i} t (I - \exp(\mathrm{i} t A))^{-1} \varphi_1(\mathrm{i} t A)$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one {A : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A) (hExp : IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) :
    A⁻¹ = (-Complex.I * (t : ℂ)) •
      ((1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ *
        phiSeries 1 ((Complex.I * (t : ℂ)) • A)) := by
  rw [← Algebra.mul_smul_comm]
  exact inv_eq_of_mul_eq hA hExp (neg_I_smul_phiSeries_one_mul_eq_one_sub_exp A t)

/-! ### Neumann-Series Inverse Formula for Diagonalizable Positive-Imaginary-Spectrum Matrices -/

private lemma conj_diagonal_mul_conj_diagonal {R : Type*} [CommRing R] {V : Matrix ι ι R}
    (hV : IsUnit V) (u w : ι → R) :
    (V * Matrix.diagonal u * V⁻¹) * (V * Matrix.diagonal w * V⁻¹) =
      V * Matrix.diagonal (fun i ↦ u i * w i) * V⁻¹ := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V⁻¹ V, Matrix.nonsing_inv_mul V hdetV, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal u), Matrix.diagonal_mul_diagonal]

private lemma conj_diagonal_pow {R : Type*} [CommRing R] {V : Matrix ι ι R}
    (hV : IsUnit V) (w : ι → R) (n : ℕ) :
    (V * Matrix.diagonal w * V⁻¹) ^ n = V * Matrix.diagonal (fun i ↦ w i ^ n) * V⁻¹ := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv V hdetV]
  | succ n ih =>
    rw [pow_succ, ih, conj_diagonal_mul_conj_diagonal hV]
    simp_rw [← pow_succ]

private lemma exp_I_mul_of_eq_mul_diagonal_mul_inv {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹) (c : ℂ) :
    NormedSpace.exp (c • A) =
      V * Matrix.diagonal (fun i ↦ Complex.exp (c * d i)) * V⁻¹ := by
  have hcA : c • A = V * Matrix.diagonal (fun i ↦ c * d i) * V⁻¹ := by
    rw [hAdiag, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
    have hcd : c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hcd]
  have hfun : NormedSpace.exp (fun i ↦ c * d i) = fun i ↦ Complex.exp (c * d i) := by
    ext i; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hcA, Matrix.exp_conj V _ hV, Matrix.exp_diagonal, hfun]

private lemma one_sub_exp_of_eq_mul_diagonal_mul_inv {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹) (c : ℂ) :
    (1 : Matrix ι ι ℂ) - NormedSpace.exp (c • A) =
      V * Matrix.diagonal (fun i ↦ 1 - Complex.exp (c * d i)) * V⁻¹ := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [exp_I_mul_of_eq_mul_diagonal_mul_inv hV hAdiag c]
  have hVone : (1 : Matrix ι ι ℂ) = V * Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) * V⁻¹ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_nonsing_inv V hdetV]
  rw [hVone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible and $\mathrm{Im}(d_i) > 0$ for all $i$,
then $A$ is invertible. -/
theorem isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) : IsUnit A := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [Matrix.isUnit_iff_isUnit_det, hAdiag, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_nonsing_inv]
  refine (hdetV.mul ?_).mul hdetV.ringInverse
  rw [isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ hdi ↦ ?_
  have him := hd i
  rw [hdi, Complex.zero_im] at him
  exact lt_irrefl 0 him

private lemma norm_exp_I_mul_lt_one {z : ℂ} {t : ℝ} (hz : 0 < z.im) (ht : 0 < t) :
    ‖Complex.exp (Complex.I * (t : ℂ) * z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (Complex.I * (t : ℂ) * z).re = -t * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  nlinarith

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$,
and $t > 0$, then $I - \exp(\mathrm{i} t A)$ is invertible. -/
theorem isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos {A V : Matrix ι ι ℂ} {d : ι → ℂ}
    {t : ℝ} (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [Matrix.isUnit_iff_isUnit_det,
    one_sub_exp_of_eq_mul_diagonal_mul_inv hV hAdiag (Complex.I * (t : ℂ)),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv]
  refine (hdetV.mul ?_).mul hdetV.ringInverse
  rw [isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
  have hlt := norm_exp_I_mul_lt_one (hd i) ht
  rw [← sub_eq_zero.mp h0, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- If $A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$,
and $t > 0$, the Neumann series $\sum_{n=0}^\infty \varphi_0(\mathrm{i} t A)^n$ converges in the
standard entrywise topology on $M_\iota(\mathbb{C})$ to $(I - \exp(\mathrm{i} t A))^{-1}$. -/
theorem hasSum_phiSeries_zero_pow_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n)
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  let q : ι → ℂ := fun i ↦ Complex.exp (Complex.I * (t : ℂ) * d i)
  have hq_norm : ∀ i, ‖q i‖ < 1 := fun i ↦ norm_exp_I_mul_lt_one (hd i) ht
  have hq_sum : HasSum (fun n : ℕ ↦ fun i : ι ↦ q i ^ n) (fun i : ι ↦ (1 - q i)⁻¹) :=
    Pi.hasSum.mpr fun i ↦ hasSum_geometric_of_norm_lt_one (hq_norm i)
  let conjHom : (ι → ℂ) →+ Matrix ι ι ℂ :=
    { toFun := fun w ↦ V * Matrix.diagonal w * V⁻¹
      map_zero' := by simp
      map_add' := fun u w ↦ by
        have hd_add : Matrix.diagonal (u + w) = Matrix.diagonal u + Matrix.diagonal w := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hd_add, Matrix.mul_add, Matrix.add_mul] }
  have hcont_diag : Continuous (fun w : ι → ℂ ↦ Matrix.diagonal w) := by
    refine continuous_matrix fun r c ↦ ?_
    by_cases hrc : r = c
    · subst hrc; simpa using continuous_apply r
    · simpa [Matrix.diagonal_apply_ne _ hrc] using continuous_const
  have hcont_conj : Continuous conjHom :=
    (continuous_const.matrix_mul hcont_diag).matrix_mul continuous_const
  have hmapped := hq_sum.map conjHom hcont_conj
  have hexp : NormedSpace.exp ((Complex.I * (t : ℂ)) • A) = V * Matrix.diagonal q * V⁻¹ :=
    exp_I_mul_of_eq_mul_diagonal_mul_inv hV hAdiag (Complex.I * (t : ℂ))
  have hterm : (fun n : ℕ ↦ conjHom (fun i ↦ q i ^ n)) =
      fun n : ℕ ↦ (phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n := by
    ext n r c
    rw [matrix_phiSeries_zero, hexp, conj_diagonal_pow hV q n]
    rfl
  have hinv_eq : conjHom (fun i ↦ (1 - q i)⁻¹) =
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ := by
    symm
    refine Matrix.inv_eq_right_inv ?_
    rw [one_sub_exp_of_eq_mul_diagonal_mul_inv hV hAdiag (Complex.I * (t : ℂ))]
    change (V * Matrix.diagonal (fun i ↦ 1 - q i) * V⁻¹) *
        (V * Matrix.diagonal (fun i ↦ (1 - q i)⁻¹) * V⁻¹) = 1
    rw [conj_diagonal_mul_conj_diagonal hV]
    have hdiag_one : Matrix.diagonal (fun i ↦ (1 - q i) * (1 - q i)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i
      have hqi_ne : 1 - q i ≠ 0 := fun h0 ↦
        lt_irrefl (1 : ℝ) (by have h := hq_norm i; rwa [← sub_eq_zero.mp h0, norm_one] at h)
      exact mul_inv_cancel₀ hqi_ne
    rw [hdiag_one, Matrix.mul_one, Matrix.mul_nonsing_inv V hdetV]
  simpa only [Function.comp_def, hterm, hinv_eq] using hmapped

/-- Exponential-multiple form of the Neumann-series identity: under the hypotheses of
`hasSum_phiSeries_zero_pow_inv_one_sub_exp`,
$\sum_{n=0}^\infty \exp(\mathrm{i} n t A) = (I - \exp(\mathrm{i} t A))^{-1}$. -/
theorem hasSum_exp_I_nsmul_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ NormedSpace.exp ((Complex.I * (((n : ℕ) : ℂ) * (t : ℂ))) • A))
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ := by
  refine (hasSum_phiSeries_zero_pow_inv_one_sub_exp hV hAdiag hd ht).congr_fun fun n ↦ ?_
  rw [matrix_phiSeries_zero, ← Matrix.exp_nsmul]
  congr 1
  ext r c
  simp [nsmul_eq_mul]
  ring

/-- Infinite-sum identity
$\sum_{n=0}^\infty \exp(\mathrm{i} n t A) = (I - \exp(\mathrm{i} t A))^{-1}$ in the entrywise
topology on $M_\iota(\mathbb{C})$. -/
theorem tsum_exp_I_nsmul_eq_inv_one_sub_exp {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    (∑' n : ℕ, NormedSpace.exp ((Complex.I * (((n : ℕ) : ℂ) * (t : ℂ))) • A)) =
      (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ :=
  (hasSum_exp_I_nsmul_inv_one_sub_exp hV hAdiag hd ht).tsum_eq

/-- Neumann-series matrix inverse formula in terms of $\varphi_0$ and $\varphi_1$: if
$A = V \mathrm{diag}(d) V^{-1}$ with $V$ invertible, $\mathrm{Im}(d_i) > 0$ for all $i$, and
$t > 0$, then
$A^{-1} = -\mathrm{i} t \left(\sum_{n=0}^\infty \varphi_0(\mathrm{i} t A)^n\right)
\varphi_1(\mathrm{i} t A)$. -/
theorem inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one
    {A V : Matrix ι ι ℂ} {d : ι → ℂ} {t : ℝ}
    (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (hd : ∀ i, 0 < (d i).im) (ht : 0 < t) :
    A⁻¹ = (-Complex.I * (t : ℂ)) •
      ((∑' n : ℕ, (phiSeries 0 ((Complex.I * (t : ℂ)) • A)) ^ n) *
        phiSeries 1 ((Complex.I * (t : ℂ)) • A)) := by
  have hA := isUnit_of_eq_mul_diagonal_mul_inv_of_im_pos hV hAdiag hd
  have hExp := isUnit_one_sub_exp_I_mul_of_diagonalizable_im_pos hV hAdiag hd ht
  rw [inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one hA hExp,
    (hasSum_phiSeries_zero_pow_inv_one_sub_exp hV hAdiag hd ht).tsum_eq]

/-! ### Double-Integral Representation and $\varphi_2$ Matrix Inverse Formula -/

private lemma double_intervalIntegral_eq_single {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} (hg : Continuous g) (h : ℝ) :
    (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s, g τ) =
      ∫ s in (0 : ℝ)..h, (h - s) • g s := by
  let F : ℝ → E := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt
  have hF_cont : Continuous F := Differentiable.continuous fun s ↦ (hF_deriv s).differentiableAt
  let H : ℝ → E := fun s ↦ (s - h) • F s
  have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt H (F s - (h - s) • g s) s :=
    fun s _ ↦ by
      refine (((hasDerivAt_id s).sub_const h).smul (hF_deriv s)).congr_deriv ?_
      dsimp only [id]
      rw [one_smul, add_comm, show h - s = -(s - h) by ring, neg_smul, sub_neg_eq_add]
  have hint1 : IntervalIntegrable F volume 0 h := hF_cont.intervalIntegrable 0 h
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (h - s) • g s) volume 0 h :=
    ((continuous_const.sub continuous_id).smul hg).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint1.sub hint2)
  have hHh : H h = 0 := by simp [H]
  have hH0 : H 0 = 0 := by simp [H, F]
  rw [hHh, hH0, sub_self, intervalIntegral.integral_sub hint1 hint2] at hftc
  exact sub_eq_zero.mp hftc

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_I_mul_matrix (A : Matrix ι ι ℂ) :
    Continuous (fun τ : ℝ ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) := by
  have hrew : (fun τ : ℝ ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) =
      fun τ : ℝ ↦ NormedSpace.exp (τ • (Complex.I • A)) := by
    funext τ; congr 1; ext r c; simp [Complex.real_smul]; ring
  rw [hrew]
  exact (differentiable_exp_smul_const ℝ (Complex.I • A)).continuous

private lemma continuous_exp_I_mul_mulVec (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    Continuous (fun τ : ℝ ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_exp_I_mul_matrix A).matrix_elem i l).mul continuous_const

/-- Norm-instance-free matrix-vector double-integral identity: for any $A \in M_\iota(\mathbb{C})$,
$h \ne 0$, and $v \in \mathbb{C}^\iota$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A) v\,d\tau\,ds =
(h \varphi_2(\mathrm{i} h A)) v$. -/
theorem double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two
    (A : Matrix ι ι ℂ) {h : ℝ} (hh : h ≠ 0) (v : ι → ℂ) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ v) =
      ((h : ℂ) • phiSeries 2 ((Complex.I * (h : ℂ)) • A)) *ᵥ v := by
  rw [double_intervalIntegral_eq_single (continuous_exp_I_mul_mulVec A v) h]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ (h - s) • (NormedSpace.exp ((Complex.I * (s : ℂ)) • A) *ᵥ v))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := h) hh
  simp only [mul_zero, mul_one] at hcomp
  have hsubst : ∫ s in (0 : ℝ)..h,
        (h - s) • (NormedSpace.exp ((Complex.I * (s : ℂ)) • A) *ᵥ v) =
      h • ∫ θ in (0 : ℝ)..1,
        (h - h * θ) • (NormedSpace.exp ((Complex.I * ((h * θ : ℝ) : ℂ)) • A) *ᵥ v) := by
    rw [hcomp, smul_inv_smul₀ hh]
  rw [hsubst, Matrix.smul_mulVec, matrix_phiSeries_succ_mulVec_eq_integral_sub 1]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hcancel : ∀ w : ι → ℂ, (h : ℂ)⁻¹ • (h • w) = w := fun w ↦ by
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh) (w i)
  rw [hcancel, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmat : ((Complex.I * ((h * θ : ℝ) : ℂ)) • A) =
      θ • ((Complex.I * (h : ℂ)) • A) := by
    ext r c; simp [Complex.real_smul]; ring
  rw [hmat]
  ext i
  simp [Complex.real_smul]
  ring

/-- Singularity-free algebraic $\varphi_2$ relation valid for all $A \in M_\iota(\mathbb{C})$ and
$h \in \mathbb{R}$: $A (h \varphi_2(\mathrm{i} h A)) =
  \mathrm{i} (I - \varphi_1(\mathrm{i} h A))$. -/
theorem mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one (A : Matrix ι ι ℂ) (h : ℝ) :
    A * ((h : ℂ) • phiSeries 2 ((Complex.I * (h : ℂ)) • A)) =
      Complex.I • (1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A)) := by
  have hrec := matrix_mul_phiSeries_succ 1 ((Complex.I * (h : ℂ)) • A)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hrec
  have hsmul := congrArg (fun M : Matrix ι ι ℂ ↦ (-Complex.I) • M) hrec
  have hlhs : (-Complex.I) • (((Complex.I * (h : ℂ)) • A) *
      phiSeries 2 ((Complex.I * (h : ℂ)) • A)) =
      A * ((h : ℂ) • phiSeries 2 ((Complex.I * (h : ℂ)) • A)) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (-Complex.I) * (Complex.I * (h : ℂ)) = (h : ℂ) by simp [← mul_assoc]]
  have hrhs : (-Complex.I) • (phiSeries 1 ((Complex.I * (h : ℂ)) • A) - 1) =
      Complex.I • (1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A)) := by
    ext r c; simp; ring
  rwa [hlhs, hrhs] at hsmul

/-- Exact $\varphi_2$ matrix inverse formula: when $A$ and $I - \varphi_1(\mathrm{i} h A)$ are
invertible, $A^{-1} =
  -\mathrm{i} h (I - \varphi_1(\mathrm{i} h A))^{-1} \varphi_2(\mathrm{i} h A)$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two
    {A : Matrix ι ι ℂ} {h : ℝ} (hA : IsUnit A)
    (hPhi : IsUnit (1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A))) :
    A⁻¹ = (-Complex.I * (h : ℂ)) •
      ((1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A))⁻¹ *
        phiSeries 2 ((Complex.I * (h : ℂ)) • A)) := by
  have hrec := matrix_phiSeries_succ_mul 1 ((Complex.I * (h : ℂ)) • A)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at hrec
  have hmul : ((-Complex.I * (h : ℂ)) •
      phiSeries 2 ((Complex.I * (h : ℂ)) • A)) * A =
      1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A) := by
    calc ((-Complex.I * (h : ℂ)) • phiSeries 2 ((Complex.I * (h : ℂ)) • A)) * A
        = -(phiSeries 2 ((Complex.I * (h : ℂ)) • A) * ((Complex.I * (h : ℂ)) • A)) := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, neg_smul]
      _ = -(phiSeries 1 ((Complex.I * (h : ℂ)) • A) - 1) := by rw [hrec]
      _ = 1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A) := neg_sub _ _
  rw [← Algebra.mul_smul_comm]
  exact inv_eq_of_mul_eq hA hPhi hmul

end MatrixInverseFormulas

/-! ### Matrix-Valued Bochner Integral Identities -/

section MatrixBochnerIntegrals

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def mulVecCLM (v : ι → ℂ) : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) :=
  { toLinearMap :=
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
    cont := continuous_pi fun i ↦
      continuous_finsetSum _ fun l _ ↦ (continuous_id.matrix_elem i l).mul continuous_const }

/-- Matrix-valued Bochner single-integral identity:
$\int_0^t \exp(\mathrm{i} \tau A)\,d\tau = t \varphi_1(\mathrm{i} t A)$. -/
theorem intervalIntegral_exp_I_mul_eq_smul_phiSeries_one (A : Matrix ι ι ℂ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) =
      (t : ℂ) • phiSeries 1 ((Complex.I * (t : ℂ)) • A) := by
  let _ : ENormedAddMonoid (Matrix ι ι ℂ) := NormedAddGroup.toENormedAddMonoid
  ext r c
  have hv := intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_one A t (Pi.single c 1)
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) volume 0 t :=
    (continuous_exp_I_mul_matrix A).intervalIntegrable 0 t
  have hcomm := (mulVecCLM (Pi.single c (1 : ℂ))).intervalIntegral_comp_comm hint
  change (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) *ᵥ Pi.single c 1) =
    (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) *ᵥ Pi.single c 1 at hcomm
  rw [hcomm] at hv
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hv r

/-- Resolvent-explicit matrix-valued Bochner single-integral identity: when $A$ is invertible,
$\int_0^t \exp(\mathrm{i} \tau A)\,d\tau = \mathrm{i} A^{-1} (I - \exp(\mathrm{i} t A))$. -/
theorem intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_exp
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A) =
      Complex.I • (A⁻¹ * (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) := by
  rw [intervalIntegral_exp_I_mul_eq_smul_phiSeries_one, ← Algebra.mul_smul_comm,
    ← mul_phiSeries_one_eq_I_smul_one_sub_exp, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

/-- Matrix-valued integral form of the exact exponential inverse identity: when $A$ and
$I - \exp(\mathrm{i} t A)$ are invertible,
$A^{-1} = -\mathrm{i} (I - \exp(\mathrm{i} t A))^{-1} \int_0^t \exp(\mathrm{i} \tau A)\,d\tau$. -/
theorem inv_eq_neg_I_smul_inv_one_sub_exp_mul_intervalIntegral {A : Matrix ι ι ℂ} {t : ℝ}
    (hA : IsUnit A) (hExp : IsUnit (1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))) :
    A⁻¹ = (-Complex.I) •
      ((1 - NormedSpace.exp ((Complex.I * (t : ℂ)) • A))⁻¹ *
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) := by
  rw [intervalIntegral_exp_I_mul_eq_smul_phiSeries_one, Algebra.mul_smul_comm, smul_smul,
    inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one hA hExp]

/-- Matrix-valued Bochner double-integral identity: for $h \ne 0$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A)\,d\tau\,ds = h \varphi_2(\mathrm{i} h A)$. -/
theorem double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two
    (A : Matrix ι ι ℂ) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) =
      (h : ℂ) • phiSeries 2 ((Complex.I * (h : ℂ)) • A) := by
  let _ : ENormedAddMonoid (Matrix ι ι ℂ) := NormedAddGroup.toENormedAddMonoid
  ext r c
  let v : ι → ℂ := Pi.single c 1
  have hg_mat := continuous_exp_I_mul_matrix A
  have hg_vec := continuous_exp_I_mul_mulVec A v
  have hint_outer : IntervalIntegrable
      (fun s : ℝ ↦ (h - s) • NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) volume 0 h :=
    ((continuous_const.sub continuous_id).smul hg_mat).intervalIntegrable 0 h
  have hcomm := (mulVecCLM v).intervalIntegral_comp_comm hint_outer
  change (∫ s in (0 : ℝ)..h, ((h - s) • NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) *ᵥ v) =
    (∫ s in (0 : ℝ)..h, (h - s) • NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) *ᵥ v at hcomm
  simp_rw [Matrix.smul_mulVec] at hcomm
  have hv := double_intervalIntegral_exp_I_mul_mulVec_eq_smul_phiSeries_two A hh v
  rw [double_intervalIntegral_eq_single hg_vec h, hcomm, ← Matrix.smul_mulVec] at hv
  rw [double_intervalIntegral_eq_single hg_mat h]
  simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hv r

/-- Resolvent-explicit matrix-valued Bochner double-integral identity: when $A$ is invertible and
$h \ne 0$,
$\frac{1}{h} \int_0^h \int_0^s \exp(\mathrm{i} \tau A)\,d\tau\,ds =
\mathrm{i} A^{-1} (I - \varphi_1(\mathrm{i} h A))$. -/
theorem double_intervalIntegral_exp_I_mul_eq_I_smul_inv_mul_one_sub_phiSeries_one
    {A : Matrix ι ι ℂ} (hA : IsUnit A) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ)⁻¹ • (∫ s in (0 : ℝ)..h, ∫ τ in (0 : ℝ)..s,
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • A)) =
      Complex.I • (A⁻¹ * (1 - phiSeries 1 ((Complex.I * (h : ℂ)) • A))) := by
  rw [double_intervalIntegral_exp_I_mul_eq_smul_phiSeries_two A hh, ← Algebra.mul_smul_comm,
    ← mul_phiSeries_two_eq_I_smul_one_sub_phiSeries_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

end MatrixBochnerIntegrals

end NumericalAnalysis
