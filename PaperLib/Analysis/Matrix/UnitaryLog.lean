module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Principal Logarithms of Unitary Matrices

This module develops the principal complex matrix logarithm `Matrix.IsPrincipalLog` (a matrix
logarithm whose eigenvalues all lie in the open-closed strip `-π < μ.im ≤ π`), proves
conjugation invariance and existence of a skew-Hermitian principal logarithm `X ∈ u N` for every
unitary matrix `U : unitaryGroup N ℂ`, and identifies the Mercator power-series logarithm
`NormedSpace.log U` as the unique skew-Hermitian principal logarithm on the open unit Frobenius
ball `‖U - 1‖ < 1`.

## Main declarations

- **Principal matrix logarithm**: `Matrix.IsPrincipalLog`, `Matrix.isPrincipalLog_def`,
  `Matrix.isPrincipalLog_iff`, `Matrix.isPrincipalLog_units_conj`,
  `Matrix.isPrincipalLog_unitary_conj`, `Matrix.isPrincipalLog_conj_unitary`,
  `Matrix.exists_mem_u_isPrincipalLog`.
- **Unit Frobenius ball identification**:
  `Matrix.spectrum_re_pos_of_frobenius_norm_sub_one_lt_one`,
  `Matrix.log_mem_u_of_frobenius_norm_sub_one_lt_one`,
  `Matrix.isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one`,
  `Matrix.eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one`.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### Private Norm, Diagonal, and Spectral Helpers -/

section FrobeniusNormNonnegHelper

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_nonneg {N : Type*} [Fintype N] (A : Matrix N N ℂ) : 0 ≤ ‖A‖ :=
  norm_nonneg A

private lemma frobenius_norm_sq_eq_sum {N : Type*} [Fintype N] (A : Matrix N N ℂ) :
    ‖A‖ ^ 2 = ∑ i : N, ∑ j : N, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_norm_sq _

end FrobeniusNormNonnegHelper

section L2OpBridge

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_frobenius {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) :
    ‖A‖ ≤ @Norm.norm (Matrix N N ℂ) frobeniusNormedAddCommGroup.toNorm A := by
  rw [← l2_opNorm_toEuclideanCLM]
  let nF : ℝ := @Norm.norm (Matrix N N ℂ) frobeniusNormedAddCommGroup.toNorm A
  have hnF_nonneg : 0 ≤ nF := frobenius_norm_nonneg A
  have hfrob : nF ^ 2 = ∑ i : N, ∑ j : N, ‖A i j‖ ^ 2 := frobenius_norm_sq_eq_sum A
  refine (toEuclideanCLM (n := N) (𝕜 := ℂ) A).opNorm_le_bound hnF_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnF_nonneg (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [ofLp_toEuclideanCLM, mulVec, dotProduct]
  calc
    ∑ i : N, ‖∑ j : N, A i j * x.ofLp j‖ ^ 2
        ≤ ∑ i : N, (∑ j : N, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsum : ‖∑ j : N, A i j * x.ofLp j‖ ≤ ∑ j : N, ‖A i j‖ * ‖x.ofLp j‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
          exact pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ ∑ i : N, (∑ j : N, ‖A i j‖ ^ 2) * (∑ j : N, ‖x.ofLp j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
    _ = (∑ i : N, ∑ j : N, ‖A i j‖ ^ 2) * (∑ j : N, ‖x.ofLp j‖ ^ 2) := by
          rw [← Finset.sum_mul]
    _ = nF ^ 2 * ∑ j : N, ‖x.ofLp j‖ ^ 2 := by rw [hfrob]

private lemma exp_log_of_l2_opNorm_sub_one_lt_one {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℂ} (hM : ‖M - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log M) = M := by
  let : NormedAlgebra ℚ (Matrix N N ℂ) := .restrictScalars ℚ ℂ (Matrix N N ℂ)
  exact NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hM)

end L2OpBridge

section Helpers

open scoped Matrix.Norms.Frobenius

private lemma isStarNormal_of_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.u N) : IsStarNormal X :=
  ⟨by
    rw [Commute, SemiconjBy, star_eq_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX, neg_mul, mul_neg]⟩

private lemma isStarNormal_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (U : unitaryGroup N ℂ) : IsStarNormal (U : Matrix N N ℂ) :=
  ⟨by
    rw [Commute, SemiconjBy, star_eq_conjTranspose]
    have h1 : (U : Matrix N N ℂ) * (U : Matrix N N ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
    have h2 : (U : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    exact h2.trans h1.symm⟩

private lemma coe_toUnits_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) :
    ((Unitary.toUnits V : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = (V : Matrix N N ℂ) := rfl

private lemma coe_toUnits_inv_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) :
    (((Unitary.toUnits V)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = (V : Matrix N N ℂ)ᴴ := rfl

private lemma spectrum_unitary_conj {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    spectrum ℂ ((V : Matrix N N ℂ) * A * (V : Matrix N N ℂ)ᴴ) = spectrum ℂ A := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    spectrum.units_conjugate (a := A) (u := Unitary.toUnits V)

private lemma spectrum_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    spectrum ℂ ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) = spectrum ℂ A := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    spectrum.units_conjugate' (a := A) (u := Unitary.toUnits V)

private lemma exp_unitary_conj {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.exp ((V : Matrix N N ℂ) * A * (V : Matrix N N ℂ)ᴴ) =
      (V : Matrix N N ℂ) * NormedSpace.exp A * (V : Matrix N N ℂ)ᴴ := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    Matrix.exp_units_conj (Unitary.toUnits V) A

private lemma exp_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.exp ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) =
      (V : Matrix N N ℂ)ᴴ * NormedSpace.exp A * (V : Matrix N N ℂ) := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    Matrix.exp_units_conj' (Unitary.toUnits V) A

private lemma log_unitary_conj {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.log ((V : Matrix N N ℂ) * A * (V : Matrix N N ℂ)ᴴ) =
      (V : Matrix N N ℂ) * NormedSpace.log A * (V : Matrix N N ℂ)ᴴ := by
  have h1 : (V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have h2 : (V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  let σ : Matrix N N ℂ ≃+* Matrix N N ℂ :=
    { toFun := fun x ↦ (V : Matrix N N ℂ) * x * (V : Matrix N N ℂ)ᴴ
      invFun := fun x ↦ (V : Matrix N N ℂ)ᴴ * x * (V : Matrix N N ℂ)
      left_inv := fun x ↦ by
        calc
          (V : Matrix N N ℂ)ᴴ * ((V : Matrix N N ℂ) * x * (V : Matrix N N ℂ)ᴴ) *
              (V : Matrix N N ℂ)
              = ((V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ)) * x *
                ((V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ)) := by simp only [Matrix.mul_assoc]
          _ = x := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun x ↦ by
        calc
          (V : Matrix N N ℂ) * ((V : Matrix N N ℂ)ᴴ * x * (V : Matrix N N ℂ)) *
              (V : Matrix N N ℂ)ᴴ
              = ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) * x *
                ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = x := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun x y ↦ by
        calc
          (V : Matrix N N ℂ) * (x * y) * (V : Matrix N N ℂ)ᴴ
              = (V : Matrix N N ℂ) * x * 1 * y * (V : Matrix N N ℂ)ᴴ := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = ((V : Matrix N N ℂ) * x * (V : Matrix N N ℂ)ᴴ) *
                ((V : Matrix N N ℂ) * y * (V : Matrix N N ℂ)ᴴ) := by
                rw [← h1]
                simp only [Matrix.mul_assoc]
      map_add' := fun x y ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hσ : Continuous (σ : Matrix N N ℂ → Matrix N N ℂ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hσ' : Continuous (σ.symm : Matrix N N ℂ → Matrix N N ℂ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (RingEquiv.map_log_of_continuous σ hσ hσ' A).symm

private lemma log_diagonal_eq {N : Type*} [Fintype N] [DecidableEq N]
    (d : N → ℂ) (hd : ∀ i, ‖d i - 1‖ < 1) :
    NormedSpace.log (diagonal d) = diagonal (fun i ↦ NormedSpace.log (d i)) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · ext i; exact (IsEmpty.false i).elim
  · let diagHom : (N → ℂ) →+* Matrix N N ℂ :=
      { toFun := diagonal
        map_one' := diagonal_one
        map_mul' := fun a b ↦ (diagonal_mul_diagonal a b).symm
        map_zero' := diagonal_zero
        map_add' := fun a b ↦ (diagonal_add a b).symm }
    have hcont : Continuous diagHom := by
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa [diagHom] using continuous_apply i
      · simp [diagHom, diagonal_apply_ne _ hij, continuous_const]
    have hball : d ∈ Metric.ball (1 : N → ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff zero_lt_one]
      intro i
      simpa using hd i
    have h1 : diagonal (NormedSpace.log d) = NormedSpace.log (diagonal d) :=
      NormedSpace.map_log_of_mem_ball diagHom hcont hball
    have h2 (i : N) : (NormedSpace.log d) i = NormedSpace.log (d i) :=
      NormedSpace.map_log_of_mem_ball (Pi.evalRingHom (fun _ : N ↦ ℂ) i) (continuous_apply i) hball
    rw [← h1]
    exact congrArg diagonal (funext h2)

private lemma unitary_conj_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.u N) :
    (V : Matrix N N ℂ) * X * (V : Matrix N N ℂ)ᴴ ∈ LieAlgebra.Unitary.u N := by
  rw [LieAlgebra.Unitary.mem_u, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma conj_unitary_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.u N) :
    (V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ) ∈ LieAlgebra.Unitary.u N := by
  rw [LieAlgebra.Unitary.mem_u, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma diagonal_ofReal_mul_I_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    (θ : N → ℝ) :
    diagonal (fun i ↦ (θ i : ℂ) * Complex.I) ∈ LieAlgebra.Unitary.u N := by
  rw [LieAlgebra.Unitary.mem_u, diagonal_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst h; simp [mul_neg]
  · simp [diagonal_apply_ne _ h]

private lemma one_half_lt_re_of_norm_eq_one_of_norm_sub_one_lt_one {z : ℂ}
    (hz1 : ‖z‖ = 1) (hz : ‖z - 1‖ < 1) : 1 / 2 < z.re := by
  have hsq : ‖z - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - 1)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
  rw [Complex.normSq_apply] at hnormSq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hsq
  linarith

private lemma abs_lt_pi_div_three_of_norm_exp_sub_one_lt_one {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hexp : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ < 1) :
    |θ| < Real.pi / 3 := by
  have hre : 1 / 2 < Real.cos θ := by
    have h := one_half_lt_re_of_norm_eq_one_of_norm_sub_one_lt_one
      (Complex.norm_exp_ofReal_mul_I θ) hexp
    simpa only [Complex.exp_ofReal_mul_I_re] using h
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · have hcos : Real.cos θ = 1 / 2 := by
      rw [← Real.cos_abs, ← heq, Real.cos_pi_div_three]
    linarith
  · have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hmem2 : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, abs_le.mpr ⟨hθ.1.le, hθ.2⟩⟩
    have hlt_cos := Real.strictAntiOn_cos hmem1 hmem2 hlt
    rw [Real.cos_pi_div_three, Real.cos_abs] at hlt_cos
    linarith

private lemma unitary_diagonalization_coe {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) [IsStarNormal A] :
    ∃ (V : unitaryGroup N ℂ) (d : N → ℂ),
      (V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ) = diagonal d ∧
      A = (V : Matrix N N ℂ) * diagonal d * (V : Matrix N N ℂ)ᴴ := by
  obtain ⟨Vmat, hVmem, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let V : unitaryGroup N ℂ := ⟨Vmat, hVmem⟩
  have hleft : (V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hVmem
  have hd' : (V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ) = diagonal d := by
    simpa only [V, star_eq_conjTranspose] using hd
  refine ⟨V, d, hd', ?_⟩
  calc
    A = ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) * A *
          ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) := by
          rw [hleft, Matrix.one_mul, Matrix.mul_one]
    _ = (V : Matrix N N ℂ) * ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) *
          (V : Matrix N N ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (V : Matrix N N ℂ) * diagonal d * (V : Matrix N N ℂ)ᴴ := by rw [hd']

private lemma frobenius_norm_conj_unitary_sub_one_lt {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) {U : Matrix N N ℂ} {d : N → ℂ}
    (hdiag : (V : Matrix N N ℂ)ᴴ * U * (V : Matrix N N ℂ) = diagonal d)
    (hU : ‖U - 1‖ < 1) :
    ∀ i : N, ‖d i - 1‖ < 1 := by
  have h1 : (V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hdiag_sub : (V : Matrix N N ℂ)ᴴ * (U - 1) * (V : Matrix N N ℂ) =
      diagonal (fun i ↦ d i - 1) := by
    calc
      (V : Matrix N N ℂ)ᴴ * (U - 1) * (V : Matrix N N ℂ)
          = (V : Matrix N N ℂ)ᴴ * U * (V : Matrix N N ℂ) -
            (V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = diagonal d - 1 := by rw [hdiag, h1]
      _ = diagonal (fun i ↦ d i - 1) := by rw [← diagonal_one, ← diagonal_sub]
  have hconj : ‖(V : Matrix N N ℂ)ᴴ * (U - 1) * (V : Matrix N N ℂ)‖ = ‖U - 1‖ := by
    have h := frobenius_norm_unitary_conj V⁻¹ (U - 1)
    simpa only [UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_conjTranspose] using h
  have hnorm_sub : ‖diagonal (fun i ↦ d i - 1)‖ < 1 := by
    rw [← hdiag_sub, hconj]
    exact hU
  intro i
  simpa only [diagonal_apply_eq] using
    (norm_apply_le_frobenius_norm (diagonal (fun j ↦ d j - 1)) i i).trans_lt hnorm_sub

private lemma exists_unitary_diag_log_of_frobenius_norm_sub_one_lt_one
    {N : Type*} [Fintype N] [DecidableEq N] {U : unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    ∃ (V : unitaryGroup N ℂ) (d : N → ℂ) (θ : N → ℝ),
      (V : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (V : Matrix N N ℂ) = diagonal d ∧
      (U : Matrix N N ℂ) = (V : Matrix N N ℂ) * diagonal d * (V : Matrix N N ℂ)ᴴ ∧
      (∀ i, d i = Complex.exp ((θ i : ℂ) * Complex.I)) ∧
      (∀ i, |θ i| < Real.pi / 3) ∧
      (∀ i, 1 / 2 < (d i).re) ∧
      NormedSpace.log (U : Matrix N N ℂ) =
        (V : Matrix N N ℂ) * diagonal (fun i ↦ (θ i : ℂ) * Complex.I) * (V : Matrix N N ℂ)ᴴ := by
  have : IsStarNormal (U : Matrix N N ℂ) := isStarNormal_unitary U
  obtain ⟨V, d, hdiag, hU_eq⟩ := unitary_diagonalization_coe (U : Matrix N N ℂ)
  have hd_unit : diagonal d ∈ unitaryGroup N ℂ := by
    have hcoe : ((V⁻¹ * U * V : unitaryGroup N ℂ) : Matrix N N ℂ) =
        (V : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (V : Matrix N N ℂ) := by
      simp [UnitaryGroup.inv_val, star_eq_conjTranspose]
    exact hdiag ▸ hcoe ▸ (V⁻¹ * U * V).property
  have hd_lt : ∀ i : N, ‖d i - 1‖ < 1 :=
    frobenius_norm_conj_unitary_sub_one_lt V hdiag hU
  let θ : N → ℝ := fun i ↦ Complex.arg (d i)
  have hd_norm : ∀ i : N, ‖d i‖ = 1 := fun i ↦
    CStarRing.norm_of_mem_unitary (Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hd_unit) i)
  have hd_exp : ∀ i : N, d i = Complex.exp ((θ i : ℂ) * Complex.I) := fun i ↦ by
    have hnorm := Complex.norm_mul_exp_arg_mul_I (d i)
    rw [hd_norm i, Complex.ofReal_one, one_mul] at hnorm
    exact hnorm.symm
  have hθ_lt : ∀ i : N, |θ i| < Real.pi / 3 := fun i ↦
    abs_lt_pi_div_three_of_norm_exp_sub_one_lt_one (Complex.arg_mem_Ioc (d i))
      (hd_exp i ▸ hd_lt i)
  have hre : ∀ i : N, 1 / 2 < (d i).re := fun i ↦
    one_half_lt_re_of_norm_eq_one_of_norm_sub_one_lt_one (hd_norm i) (hd_lt i)
  have hlog : NormedSpace.log (U : Matrix N N ℂ) =
      (V : Matrix N N ℂ) * diagonal (fun i ↦ (θ i : ℂ) * Complex.I) * (V : Matrix N N ℂ)ᴴ := by
    have hlog_diag : NormedSpace.log (diagonal d) =
        diagonal (fun i ↦ (θ i : ℂ) * Complex.I) := by
      rw [log_diagonal_eq d hd_lt]
      refine congrArg diagonal (funext fun i ↦ ?_)
      rw [hd_exp i, Complex.normedSpaceLog_exp_ofReal_mul_I (hθ_lt i)]
    conv_lhs => rw [hU_eq]
    rw [log_unitary_conj V (diagonal d), hlog_diag]
  exact ⟨V, d, θ, hdiag, hU_eq, hd_exp, hθ_lt, hre, hlog⟩

private lemma diag_of_mem_u_eq_ofReal_mul_I {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hXu : X ∈ LieAlgebra.Unitary.u N) :
    ∃ (W : unitaryGroup N ℂ) (α : N → ℝ),
      (W : Matrix N N ℂ)ᴴ * X * (W : Matrix N N ℂ) = diagonal (fun i ↦ (α i : ℂ) * Complex.I) ∧
      X = (W : Matrix N N ℂ) * diagonal (fun i ↦ (α i : ℂ) * Complex.I) * (W : Matrix N N ℂ)ᴴ := by
  have : IsStarNormal X := isStarNormal_of_mem_u hXu
  obtain ⟨W, eig, hWdiag, hX_eq⟩ := unitary_diagonalization_coe X
  have hD_u : diagonal eig ∈ LieAlgebra.Unitary.u N := by
    rw [← hWdiag]
    exact conj_unitary_mem_u W hXu
  let α : N → ℝ := fun i ↦ (eig i).im
  have heig_eq : eig = fun i ↦ (α i : ℂ) * Complex.I := funext fun i ↦ by
    have hre := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u hD_u i
    rw [diagonal_apply_eq] at hre
    exact Complex.ext (by simp [hre]) (by simp [α])
  exact ⟨W, α, heig_eq ▸ hWdiag, heig_eq ▸ hX_eq⟩

end Helpers

/-! ### Principal Matrix Logarithms and Unit-Ball Identification -/

/-- A complex matrix `X : Matrix N N ℂ` is a *principal logarithm* of `A : Matrix N N ℂ` when
`NormedSpace.exp X = A` and every complex eigenvalue `μ ∈ spectrum ℂ X` lies in the strip
`-π < μ.im ≤ π`. -/
@[expose]
def IsPrincipalLog {N : Type*} [Fintype N] [DecidableEq N] (A X : Matrix N N ℂ) : Prop :=
  NormedSpace.exp X = A ∧ ∀ μ ∈ spectrum ℂ X, -Real.pi < μ.im ∧ μ.im ≤ Real.pi

section PrincipalLogAPI

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Definitional characterization of `Matrix.IsPrincipalLog`. -/
theorem isPrincipalLog_def (A X : Matrix N N ℂ) :
    IsPrincipalLog A X ↔
      NormedSpace.exp X = A ∧ ∀ μ ∈ spectrum ℂ X, -Real.pi < μ.im ∧ μ.im ≤ Real.pi :=
  Iff.rfl

/-- Characterization of `Matrix.IsPrincipalLog` via `NormedSpace.exp` and `spectrum ℂ`. -/
@[simp, grind =]
theorem isPrincipalLog_iff (A X : Matrix N N ℂ) :
    IsPrincipalLog A X ↔
      NormedSpace.exp X = A ∧ ∀ μ ∈ spectrum ℂ X, -Real.pi < μ.im ∧ μ.im ≤ Real.pi :=
  Iff.rfl

/-- Conjugation by an invertible matrix preserves `Matrix.IsPrincipalLog`. -/
theorem isPrincipalLog_units_conj (V : (Matrix N N ℂ)ˣ) (A X : Matrix N N ℂ) :
    IsPrincipalLog ((V : Matrix N N ℂ) * A * ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ))
        ((V : Matrix N N ℂ) * X * ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) ↔
      IsPrincipalLog A X := by
  simp only [isPrincipalLog_iff, Matrix.exp_units_conj V X, spectrum.units_conjugate]
  constructor
  · rintro ⟨hexp, hspec⟩
    refine ⟨?_, hspec⟩
    calc
      NormedSpace.exp X =
          ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
            ((V : Matrix N N ℂ) * NormedSpace.exp X * ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) *
            (V : Matrix N N ℂ) := by
          simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]
      _ = ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) *
            ((V : Matrix N N ℂ) * A * ((V⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ)) *
            (V : Matrix N N ℂ) := by rw [hexp]
      _ = A := by
          simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]
  · rintro ⟨hexp, hspec⟩
    exact ⟨by rw [hexp], hspec⟩

/-- Unitary conjugation `V * · * Vᴴ` preserves `Matrix.IsPrincipalLog`. -/
theorem isPrincipalLog_unitary_conj (V : unitaryGroup N ℂ) (A X : Matrix N N ℂ) :
    IsPrincipalLog ((V : Matrix N N ℂ) * A * (V : Matrix N N ℂ)ᴴ)
        ((V : Matrix N N ℂ) * X * (V : Matrix N N ℂ)ᴴ) ↔
      IsPrincipalLog A X := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    isPrincipalLog_units_conj (Unitary.toUnits V) A X

/-- Unitary conjugation `Vᴴ * · * V` preserves `Matrix.IsPrincipalLog`. -/
theorem isPrincipalLog_conj_unitary (V : unitaryGroup N ℂ) (A X : Matrix N N ℂ) :
    IsPrincipalLog ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ))
        ((V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ)) ↔
      IsPrincipalLog A X := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary, inv_inv] using
    isPrincipalLog_units_conj (Unitary.toUnits V)⁻¹ A X

/-- Every complex unitary matrix `U : unitaryGroup N ℂ` admits a skew-Hermitian principal
logarithm `X ∈ LieAlgebra.Unitary.u N`. -/
theorem exists_mem_u_isPrincipalLog (U : unitaryGroup N ℂ) :
    ∃ X ∈ LieAlgebra.Unitary.u N, IsPrincipalLog (U : Matrix N N ℂ) X := by
  have : IsStarNormal (U : Matrix N N ℂ) := isStarNormal_unitary U
  obtain ⟨V, d, hdiag, hU_eq⟩ := unitary_diagonalization_coe (U : Matrix N N ℂ)
  have hd_unit : diagonal d ∈ unitaryGroup N ℂ := by
    have hcoe : ((V⁻¹ * U * V : unitaryGroup N ℂ) : Matrix N N ℂ) =
        (V : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (V : Matrix N N ℂ) := by
      simp [UnitaryGroup.inv_val, star_eq_conjTranspose]
    exact hdiag ▸ hcoe ▸ (V⁻¹ * U * V).property
  have hd_entries : ∀ i : N, ‖d i‖ = 1 := fun i ↦
    CStarRing.norm_of_mem_unitary (Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hd_unit) i)
  let θ : N → ℝ := fun i ↦ Complex.arg (d i)
  have hd_exp : d = fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I) := funext fun i ↦ by
    have hnorm := Complex.norm_mul_exp_arg_mul_I (d i)
    rw [hd_entries i, Complex.ofReal_one, one_mul] at hnorm
    exact hnorm.symm
  let D : Matrix N N ℂ := diagonal fun i ↦ (θ i : ℂ) * Complex.I
  let X : Matrix N N ℂ := (V : Matrix N N ℂ) * D * (V : Matrix N N ℂ)ᴴ
  refine ⟨X, unitary_conj_mem_u V (diagonal_ofReal_mul_I_mem_u θ), ?_⟩
  rw [isPrincipalLog_iff]
  refine ⟨?_, ?_⟩
  · have hexpD : NormedSpace.exp D = diagonal d := by
      rw [exp_diagonal, hd_exp]
      refine congrArg diagonal (funext fun i ↦ ?_)
      simp [Complex.exp_eq_exp_ℂ]
    rw [exp_unitary_conj V D, hexpD, ← hU_eq]
  · intro μ hμ
    rw [spectrum_unitary_conj, spectrum_diagonal] at hμ
    obtain ⟨i, rfl⟩ := hμ
    simpa [θ] using Complex.arg_mem_Ioc (d i)

end PrincipalLogAPI

section UnitBallIdentification

open scoped Matrix.Norms.Frobenius

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- If a unitary matrix `U` satisfies `‖U - 1‖_F < 1`, then every eigenvalue `μ ∈ spectrum ℂ U`
has `1 / 2 < μ.re`. -/
theorem spectrum_re_pos_of_frobenius_norm_sub_one_lt_one {U : unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    ∀ μ ∈ spectrum ℂ (U : Matrix N N ℂ), 1 / 2 < μ.re := by
  obtain ⟨V, d, _, hdiag, _, _, _, hre, _⟩ :=
    exists_unitary_diag_log_of_frobenius_norm_sub_one_lt_one hU
  intro μ hμ
  rw [← spectrum_conj_unitary V, hdiag, spectrum_diagonal] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hre i

/-- If `U : unitaryGroup N ℂ` satisfies `‖U - 1‖_F < 1`, then `NormedSpace.log U ∈ u N`. -/
theorem log_mem_u_of_frobenius_norm_sub_one_lt_one {U : unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    NormedSpace.log (U : Matrix N N ℂ) ∈ LieAlgebra.Unitary.u N := by
  obtain ⟨V, _, θ, _, _, _, _, _, hlog⟩ :=
    exists_unitary_diag_log_of_frobenius_norm_sub_one_lt_one hU
  rw [hlog]
  exact unitary_conj_mem_u V (diagonal_ofReal_mul_I_mem_u θ)

/-- If `U : unitaryGroup N ℂ` satisfies `‖U - 1‖_F < 1`, then `NormedSpace.log U` is a
principal logarithm of `U`. -/
theorem isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one {U : unitaryGroup N ℂ}
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    IsPrincipalLog (U : Matrix N N ℂ) (NormedSpace.log (U : Matrix N N ℂ)) := by
  obtain ⟨V, _, θ, _, _, _, hθ_lt, _, hlog⟩ :=
    exists_unitary_diag_log_of_frobenius_norm_sub_one_lt_one hU
  have hU_op : @Norm.norm (Matrix N N ℂ) instL2OpNormedAddCommGroup.toNorm
      ((U : Matrix N N ℂ) - 1) < 1 :=
    (l2_opNorm_le_frobenius ((U : Matrix N N ℂ) - 1)).trans_lt hU
  have hexp : NormedSpace.exp (NormedSpace.log (U : Matrix N N ℂ)) = (U : Matrix N N ℂ) :=
    exp_log_of_l2_opNorm_sub_one_lt_one hU_op
  refine ⟨hexp, fun μ hμ ↦ ?_⟩
  rw [hlog, spectrum_unitary_conj, spectrum_diagonal] at hμ
  obtain ⟨i, rfl⟩ := hμ
  have hlt := abs_lt.mp ((hθ_lt i).trans (div_lt_self Real.pi_pos (by norm_num)))
  simpa using ⟨hlt.1, hlt.2.le⟩

/-- On the open unit Frobenius ball around `1`, any skew-Hermitian principal logarithm `X ∈ u N`
of a unitary matrix `U` agrees with `NormedSpace.log U`. -/
theorem eq_log_of_mem_u_of_isPrincipalLog_of_frobenius_norm_sub_one_lt_one
    {U : unitaryGroup N ℂ} {X : Matrix N N ℂ}
    (hXu : X ∈ LieAlgebra.Unitary.u N)
    (hXlog : IsPrincipalLog (U : Matrix N N ℂ) X)
    (hU : ‖(U : Matrix N N ℂ) - 1‖ < 1) :
    X = NormedSpace.log (U : Matrix N N ℂ) := by
  obtain ⟨W, α, hWdiag, hX_eq⟩ := diag_of_mem_u_eq_ofReal_mul_I hXu
  have hα_Ioc : ∀ i : N, α i ∈ Set.Ioc (-Real.pi) Real.pi := fun i ↦ by
    have hmem : ((α i : ℂ) * Complex.I) ∈ spectrum ℂ X := by
      rw [← spectrum_conj_unitary W, hWdiag, spectrum_diagonal]
      exact ⟨i, rfl⟩
    simpa using hXlog.2 _ hmem
  have hU_conj : (W : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (W : Matrix N N ℂ) =
      diagonal (fun i ↦ Complex.exp ((α i : ℂ) * Complex.I)) := by
    rw [← hXlog.1, ← exp_conj_unitary W X, hWdiag, exp_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    simp [Complex.exp_eq_exp_ℂ]
  have hexp_lt : ∀ i : N, ‖Complex.exp ((α i : ℂ) * Complex.I) - 1‖ < 1 :=
    frobenius_norm_conj_unitary_sub_one_lt W hU_conj hU
  have hα_lt : ∀ i : N, |α i| < Real.pi / 3 := fun i ↦
    abs_lt_pi_div_three_of_norm_exp_sub_one_lt_one (hα_Ioc i) (hexp_lt i)
  have hU_eq : (U : Matrix N N ℂ) = (W : Matrix N N ℂ) *
      diagonal (fun i ↦ Complex.exp ((α i : ℂ) * Complex.I)) * (W : Matrix N N ℂ)ᴴ := by
    have h1 : (W : Matrix N N ℂ) * (W : Matrix N N ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp W.property
    calc
      (U : Matrix N N ℂ) = ((W : Matrix N N ℂ) * (W : Matrix N N ℂ)ᴴ) * (U : Matrix N N ℂ) *
            ((W : Matrix N N ℂ) * (W : Matrix N N ℂ)ᴴ) := by
            rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = (W : Matrix N N ℂ) * ((W : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (W : Matrix N N ℂ)) *
            (W : Matrix N N ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU_conj]
  have hlog_diag : NormedSpace.log (diagonal (fun i ↦ Complex.exp ((α i : ℂ) * Complex.I))) =
      diagonal (fun i ↦ (α i : ℂ) * Complex.I) := by
    rw [log_diagonal_eq _ hexp_lt]
    refine congrArg diagonal (funext fun i ↦ ?_)
    exact Complex.normedSpaceLog_exp_ofReal_mul_I (hα_lt i)
  rw [hU_eq, log_unitary_conj W _, hlog_diag, ← hX_eq]

end UnitBallIdentification

end Matrix
