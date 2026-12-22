module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Unshifted Mixed and Modulus Moments of Proper Complex Gaussians

This module establishes unshifted first-, second-, third-, and fourth-order mixed moments and
modulus moments for proper complex Gaussian distributions
`TauCeti.Probability.properComplexGaussianMeasure` with mean `m` and Hermitian
positive-semidefinite covariance `C`, along with `ProbabilityTheory.HasLaw` transfer lemmas on
arbitrary measurable spaces and concrete positive-definite and non-positive-semidefinite
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_norm_sq_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_sq_eval_properComplexGaussianMeasure`
- `ProbabilityTheory.integral_single_properComplexGaussianMeasure_zero`,
  `ProbabilityTheory.integrable_triple_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_triple_properComplexGaussianMeasure_zero`
- `ProbabilityTheory.integrable_mul_conj_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_mul_conj_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_norm_pow_four_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_pow_four_eval_properComplexGaussianMeasure`
- `ProbabilityTheory.HasLaw.integral_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.integral_mul_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.integral_norm_sq_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.integral_mul_conj_mul_conj_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure`,
  `ProbabilityTheory.HasLaw.integral_norm_pow_four_eval_properComplexGaussianMeasure`
- `ProbabilityTheory.exists_posDef_finTwo_properComplexGaussian_moments_witness`,
  `ProbabilityTheory.not_posSemidef_neg_one_finOne`,
  `ProbabilityTheory.exists_not_posSemidef_properComplex_moments_counterexample`

## References

* Jianxin Dai, Yuanyuan Wang, Cunhua Pan, Kangda Zhi, Hong Ren, et al., *Reconfigurable
  Intelligent Surface aided Massive MIMO Systems with Low-Resolution DACs*, arXiv:2103.08871
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Private `L^p` and Centered-Shift Helpers -/

section Helpers

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2', one_mul]

private lemma memLp_two_mul_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x ↦ f x * g x) 2 μ := by
  have h : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact hf.fun_mul hg

private lemma integrable_four_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℂ}
    (hf₁ : MemLp f₁ 4 μ) (hf₂ : MemLp f₂ 4 μ) (hf₃ : MemLp f₃ 4 μ) (hf₄ : MemLp f₄ 4 μ) :
    Integrable (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x) μ := by
  have h12 := memLp_two_mul_of_memLp_four hf₁ hf₂
  have h34 := memLp_two_mul_of_memLp_four hf₃ hf₄
  have hprod : Integrable (fun x ↦ (f₁ x * f₂ x) * (f₃ x * f₄ x)) μ :=
    h12.integrable_mul h34
  simpa only [mul_assoc] using hprod

private lemma integrable_three_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f₁ f₂ f₃ : α → ℂ}
    (hf₁ : MemLp f₁ 4 μ) (hf₂ : MemLp f₂ 4 μ) (hf₃ : MemLp f₃ 4 μ) :
    Integrable (fun x ↦ f₁ x * f₂ x * f₃ x) μ :=
  (memLp_two_mul_of_memLp_four hf₁ hf₂).integrable_mul
    (hf₃.mono_exponent (p := 2) (by norm_num))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma properComplexGaussianMeasure_eq_map_add (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) :
    properComplexGaussianMeasure m C =
      (properComplexGaussianMeasure 0 C).map (fun w ↦ w + m) := by
  simpa only [Matrix.one_mulVec, zero_add, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using
    (map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC 1 m).symm

private lemma integral_eq_zero_of_neg_smul (C : Matrix ι ι ℂ) {f : (ι → ℂ) → ℂ}
    (hf : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C))
    (hodd : ∀ z, f ((-1 : ℂ) • z) = -f z) :
    ∫ z, f z ∂properComplexGaussianMeasure 0 C = 0 := by
  have hrot := properComplexGaussianMeasure_centered_rotation C (u := -1) (by norm_num)
  have h1 : ∫ z, f z ∂properComplexGaussianMeasure 0 C =
      ∫ z, f ((-1 : ℂ) • z) ∂properComplexGaussianMeasure 0 C := by
    conv_lhs => rw [← hrot]
    exact integral_map (by fun_prop) (by rwa [hrot])
  have h2 : ∫ z, f ((-1 : ℂ) • z) ∂properComplexGaussianMeasure 0 C =
      -∫ z, f z ∂properComplexGaussianMeasure 0 C := by
    simp_rw [hodd]
    exact integral_neg f
  have hsum : (2 : ℂ) * ∫ z, f z ∂properComplexGaussianMeasure 0 C = 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [h1, h2]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

private lemma aemeasurable_eval_pcg (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    AEStronglyMeasurable (fun z : ι → ℂ ↦ z i) (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i 1 (by simp)).aestronglyMeasurable

private lemma aemeasurable_star_eval_pcg (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    AEStronglyMeasurable (fun z : ι → ℂ ↦ star (z i)) (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i 1 (by simp)).star.aestronglyMeasurable

private lemma integral_star_eval_zero (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z, star (z i) ∂properComplexGaussianMeasure 0 C = 0 :=
  integral_eq_zero_of_neg_smul C (aemeasurable_star_eval_pcg 0 C i) fun z ↦ by simp

private lemma integral_mul_conj_zero {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, z i * star (z j) ∂properComplexGaussianMeasure 0 C = C i j := by
  simpa using integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j

private lemma integral_mul_zero {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, z i * z j ∂properComplexGaussianMeasure 0 C = 0 := by
  simpa using integral_mul_sub_properComplexGaussianMeasure 0 hC i j

private lemma integral_star_mul_star_zero {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, star (z i) * star (z j) ∂properComplexGaussianMeasure 0 C = 0 := by
  have hconj := (@RCLike.conjLIE ℂ _).toLinearIsometry.integral_comp_comm
    (μ := properComplexGaussianMeasure 0 C) (fun z : ι → ℂ ↦ z i * z j)
  have hmul : (fun z : ι → ℂ ↦ star (z i) * star (z j)) =
      fun z : ι → ℂ ↦ RCLike.conjLIE.toLinearIsometry (z i * z j) := by
    ext z
    simp [RCLike.conjLIE_apply]
  rw [hmul, hconj, integral_mul_zero hC i j, map_zero]

private lemma integral_mul_conj_mul_conj_zero {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (i j k l : ι) :
    ∫ z, z i * star (z j) * z k * star (z l) ∂properComplexGaussianMeasure 0 C =
      C i j * C k l + C i l * C k j := by
  calc ∫ z : ι → ℂ, z i * star (z j) * z k * star (z l) ∂properComplexGaussianMeasure 0 C
      = ∫ z : ι → ℂ, (∏ a : Fin 2, (z (![i, k] a) - (0 : ι → ℂ) (![i, k] a))) *
          ∏ b : Fin 2, star (z (![j, l] b) - (0 : ι → ℂ) (![j, l] b))
          ∂properComplexGaussianMeasure 0 C :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp [Fin.prod_univ_two]; ring)
    _ = (C.submatrix ![i, k] ![j, l]).permanent :=
        integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
          (0 : ι → ℂ) hC ![i, k] ![j, l]
    _ = C i j * C k l + C i l * C k j := by
        rw [Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, Matrix.submatrix_submatrix,
          Matrix.submatrix_submatrix, Matrix.permanent_eq_elem_of_subsingleton _ 0,
          Matrix.permanent_eq_elem_of_subsingleton _ 0, Matrix.submatrix_apply,
          Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
        exact congrArg (C i j * C k l + ·) (mul_comm (C k j) (C i l))

private def unshiftedFourthTerm {κ : Type*} (m : κ → ℂ) (i j k l : κ)
    (a b c d : Bool) (w : κ → ℂ) : ℂ :=
  (if a then w i else m i) *
  (if b then star (w j) else star (m j)) *
  (if c then w k else m k) *
  (if d then star (w l) else star (m l))

private lemma unshiftedFourth_eq_sum {κ : Type*} (m : κ → ℂ) (i j k l : κ) (w : κ → ℂ) :
    (w i + m i) * star (w j + m j) * (w k + m k) * star (w l + m l) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        unshiftedFourthTerm m i j k l a b c d w := by
  simp only [unshiftedFourthTerm, Fintype.sum_bool, ite_true, ite_false,
    Bool.false_eq_true, star_add]
  ring

private lemma integrable_unshiftedFourthTerm (m : ι → ℂ) (C : Matrix ι ι ℂ) (i j k l : ι)
    (a b c d : Bool) :
    Integrable (fun w ↦ unshiftedFourthTerm m i j k l a b c d w)
      (properComplexGaussianMeasure 0 C) := by
  let μ₀ := properComplexGaussianMeasure 0 C
  have h4 r := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C r 4 (by simp)
  have h1 : MemLp (fun w : ι → ℂ ↦ if a then w i else m i) 4 μ₀ := by
    cases a
    · exact memLp_const (m i)
    · exact h4 i
  have h2 : MemLp (fun w : ι → ℂ ↦ if b then star (w j) else star (m j)) 4 μ₀ := by
    cases b
    · exact memLp_const (star (m j))
    · exact (h4 j).star
  have h3 : MemLp (fun w : ι → ℂ ↦ if c then w k else m k) 4 μ₀ := by
    cases c
    · exact memLp_const (m k)
    · exact h4 k
  have h4' : MemLp (fun w : ι → ℂ ↦ if d then star (w l) else star (m l)) 4 μ₀ := by
    cases d
    · exact memLp_const (star (m l))
    · exact (h4 l).star
  exact integrable_four_of_memLp_four h1 h2 h3 h4'

private lemma integral_unshiftedFourthTerm_sum (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (i j k l : ι) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      ∫ w, unshiftedFourthTerm m i j k l a b c d w ∂properComplexGaussianMeasure 0 C) =
      m i * star (m j) * m k * star (m l) +
      m i * star (m j) * C k l +
      m i * star (m l) * C k j +
      star (m j) * m k * C i l +
      m k * star (m l) * C i j +
      C i j * C k l +
      C i l * C k j := by
  let μ₀ := properComplexGaussianMeasure 0 C
  have hμ₀ : properComplexGaussianMeasure 0 C = μ₀ := rfl
  have h4 r := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C r 4 (by simp)
  have hodd3_1 : ∫ w, w i * star (w j) * w k ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C
      (integrable_three_of_memLp_four (h4 i) (h4 j).star (h4 k)).aestronglyMeasurable
      fun w ↦ by simp
  have hodd3_2 : ∫ w, w i * star (w j) * star (w l) ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C
      (integrable_three_of_memLp_four (h4 i) (h4 j).star (h4 l).star).aestronglyMeasurable
      fun w ↦ by simp
  have hodd3_3 : ∫ w, w i * w k * star (w l) ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C
      (integrable_three_of_memLp_four (h4 i) (h4 k) (h4 l).star).aestronglyMeasurable
      fun w ↦ by simp
  have hodd3_4 : ∫ w, star (w j) * w k * star (w l) ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C
      (integrable_three_of_memLp_four (h4 j).star (h4 k) (h4 l).star).aestronglyMeasurable
      fun w ↦ by simp
  have hodd1_1 : ∫ w, w i ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C i) fun w ↦ by simp
  have hodd1_3 : ∫ w, w k ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C k) fun w ↦ by simp
  have h2_jk : ∫ w, star (w j) * w k ∂μ₀ = C k j := by
    simpa only [mul_comm] using integral_mul_conj_zero hC k j
  simp only [Fintype.sum_bool, unshiftedFourthTerm, ite_true, ite_false,
    Bool.false_eq_true, hμ₀]
  rw [integral_const, probReal_univ, one_smul]
  rw [show (fun w : ι → ℂ ↦ m i * star (m j) * m k * star (w l)) =
      fun w ↦ (m i * star (m j) * m k) * star (w l) from funext fun w ↦ by ring,
    integral_const_mul, integral_star_eval_zero, mul_zero]
  rw [show (fun w : ι → ℂ ↦ m i * star (m j) * w k * star (m l)) =
      fun w ↦ (m i * star (m j) * star (m l)) * w k from funext fun w ↦ by ring,
    integral_const_mul, hodd1_3, mul_zero]
  rw [show (fun w : ι → ℂ ↦ m i * star (m j) * w k * star (w l)) =
      fun w ↦ (m i * star (m j)) * (w k * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, integral_mul_conj_zero hC k l]
  rw [show (fun w : ι → ℂ ↦ m i * star (w j) * m k * star (m l)) =
      fun w ↦ (m i * m k * star (m l)) * star (w j) from funext fun w ↦ by ring,
    integral_const_mul, integral_star_eval_zero, mul_zero]
  rw [show (fun w : ι → ℂ ↦ m i * star (w j) * m k * star (w l)) =
      fun w ↦ (m i * m k) * (star (w j) * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, integral_star_mul_star_zero hC j l, mul_zero]
  rw [show (fun w : ι → ℂ ↦ m i * star (w j) * w k * star (m l)) =
      fun w ↦ (m i * star (m l)) * (star (w j) * w k) from funext fun w ↦ by ring,
    integral_const_mul, h2_jk]
  rw [show (fun w : ι → ℂ ↦ m i * star (w j) * w k * star (w l)) =
      fun w ↦ m i * (star (w j) * w k * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, hodd3_4, mul_zero]
  rw [show (fun w : ι → ℂ ↦ w i * star (m j) * m k * star (m l)) =
      fun w ↦ (star (m j) * m k * star (m l)) * w i from funext fun w ↦ by ring,
    integral_const_mul, hodd1_1, mul_zero]
  rw [show (fun w : ι → ℂ ↦ w i * star (m j) * m k * star (w l)) =
      fun w ↦ (star (m j) * m k) * (w i * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, integral_mul_conj_zero hC i l]
  rw [show (fun w : ι → ℂ ↦ w i * star (m j) * w k * star (m l)) =
      fun w ↦ (star (m j) * star (m l)) * (w i * w k) from funext fun w ↦ by ring,
    integral_const_mul, integral_mul_zero hC i k, mul_zero]
  rw [show (fun w : ι → ℂ ↦ w i * star (m j) * w k * star (w l)) =
      fun w ↦ star (m j) * (w i * w k * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, hodd3_3, mul_zero]
  rw [show (fun w : ι → ℂ ↦ w i * star (w j) * m k * star (m l)) =
      fun w ↦ (m k * star (m l)) * (w i * star (w j)) from funext fun w ↦ by ring,
    integral_const_mul, integral_mul_conj_zero hC i j]
  rw [show (fun w : ι → ℂ ↦ w i * star (w j) * m k * star (w l)) =
      fun w ↦ m k * (w i * star (w j) * star (w l)) from funext fun w ↦ by ring,
    integral_const_mul, hodd3_2, mul_zero]
  rw [show (fun w : ι → ℂ ↦ w i * star (w j) * w k * star (m l)) =
      fun w ↦ star (m l) * (w i * star (w j) * w k) from funext fun w ↦ by ring,
    integral_const_mul, hodd3_1, mul_zero]
  rw [integral_mul_conj_mul_conj_zero hC i j k l]
  ring

end Helpers

/-! ### Unshifted First-, Second-, Third-, and Fourth-Order Mixed Moments -/

section UnshiftedMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrability of unshifted coordinate products `z ↦ z i * star (z j)` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_mul_conj_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ z i * star (z j)) (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).integrable_mul
    (memLp_apply_properComplexGaussianMeasure m C j 2 (by simp)).star

/-- Unshifted complex covariance identity for a proper complex Gaussian vector with mean `m` and
Hermitian positive-semidefinite covariance `C`:
`∫ z, z i * star (z j) ∂properComplexGaussianMeasure m C = m i * star (m j) + C i j`. -/
theorem integral_mul_conj_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, z i * star (z j) ∂properComplexGaussianMeasure m C = m i * star (m j) + C i j := by
  let μ₀ := properComplexGaussianMeasure 0 C
  have h4 r := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C r 2 (by simp)
  have h_int_ij : Integrable (fun w : ι → ℂ ↦ w i * star (w j)) μ₀ :=
    (h4 i).integrable_mul (h4 j).star
  have h_int_im : Integrable (fun w : ι → ℂ ↦ w i * star (m j)) μ₀ :=
    (h4 i).integrable_mul (memLp_const (p := 2) (star (m j)))
  have h_int_mj : Integrable (fun w : ι → ℂ ↦ m i * star (w j)) μ₀ :=
    (memLp_const (p := 2) (m i)).integrable_mul (h4 j).star
  have h_int_mm : Integrable (fun _ : ι → ℂ ↦ m i * star (m j)) μ₀ := integrable_const _
  have h_int_12 : Integrable (fun w : ι → ℂ ↦ w i * star (w j) + w i * star (m j)) μ₀ :=
    h_int_ij.add h_int_im
  have h_int_123 : Integrable
      (fun w : ι → ℂ ↦ (w i * star (w j) + w i * star (m j)) + m i * star (w j)) μ₀ :=
    h_int_12.add h_int_mj
  have hodd : ∫ w : ι → ℂ, w i ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C i) fun w ↦ by simp
  rw [properComplexGaussianMeasure_eq_map_add m hC,
    integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun w : ι → ℂ ↦ (w + m) i * star ((w + m) j)) =
      fun w ↦ ((w i * star (w j) + w i * star (m j)) + m i * star (w j)) + m i * star (m j) := by
    ext w
    simp only [Pi.add_apply, star_add]
    ring
  rw [hexp, show properComplexGaussianMeasure 0 C = μ₀ from rfl,
    integral_add h_int_123 h_int_mm,
    integral_add h_int_12 h_int_mj,
    integral_add h_int_ij h_int_im,
    integral_mul_conj_zero hC i j,
    integral_mul_const, hodd, zero_mul,
    integral_const_mul, integral_star_eval_zero C j, mul_zero,
    integral_const, probReal_univ, one_smul]
  ring

/-- Integrability of unshifted coordinate products `z ↦ z i * z j` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_mul_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z ↦ z i * z j) (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).integrable_mul
    (memLp_apply_properComplexGaussianMeasure m C j 2 (by simp))

/-- Unshifted complex pseudocovariance identity for a proper complex Gaussian vector with mean `m`
and Hermitian positive-semidefinite covariance `C`:
`∫ z, z i * z j ∂properComplexGaussianMeasure m C = m i * m j`. -/
theorem integral_mul_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z, z i * z j ∂properComplexGaussianMeasure m C = m i * m j := by
  let μ₀ := properComplexGaussianMeasure 0 C
  have h2 r := memLp_apply_properComplexGaussianMeasure (0 : ι → ℂ) C r 2 (by simp)
  have h_int_ij : Integrable (fun w : ι → ℂ ↦ w i * w j) μ₀ := (h2 i).integrable_mul (h2 j)
  have h_int_im : Integrable (fun w : ι → ℂ ↦ w i * m j) μ₀ :=
    (h2 i).integrable_mul (memLp_const (p := 2) (m j))
  have h_int_mj : Integrable (fun w : ι → ℂ ↦ m i * w j) μ₀ :=
    (memLp_const (p := 2) (m i)).integrable_mul (h2 j)
  have h_int_mm : Integrable (fun _ : ι → ℂ ↦ m i * m j) μ₀ := integrable_const _
  have h_int_12 : Integrable (fun w : ι → ℂ ↦ w i * w j + w i * m j) μ₀ :=
    h_int_ij.add h_int_im
  have h_int_123 : Integrable (fun w : ι → ℂ ↦ (w i * w j + w i * m j) + m i * w j) μ₀ :=
    h_int_12.add h_int_mj
  have hoddi : ∫ w : ι → ℂ, w i ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C i) fun w ↦ by simp
  have hoddj : ∫ w : ι → ℂ, w j ∂μ₀ = 0 :=
    integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C j) fun w ↦ by simp
  rw [properComplexGaussianMeasure_eq_map_add m hC,
    integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun w : ι → ℂ ↦ (w + m) i * (w + m) j) =
      fun w ↦ ((w i * w j + w i * m j) + m i * w j) + m i * m j := by
    ext w
    simp only [Pi.add_apply]
    ring
  rw [hexp, show properComplexGaussianMeasure 0 C = μ₀ from rfl,
    integral_add h_int_123 h_int_mm,
    integral_add h_int_12 h_int_mj,
    integral_add h_int_ij h_int_im,
    integral_mul_zero hC i j,
    integral_mul_const, hoddi, zero_mul,
    integral_const_mul, hoddj, mul_zero,
    integral_const, probReal_univ, one_smul]
  ring

/-- Integrability of the unshifted coordinate squared modulus `z ↦ ‖z i‖ ^ 2` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_norm_sq_eval_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 2) (properComplexGaussianMeasure m C) := by
  simpa only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    (integrable_mul_conj_properComplexGaussianMeasure m C i i).re

/-- Unshifted coordinate second-modulus moment for a proper complex Gaussian vector with mean `m`
and Hermitian positive-semidefinite covariance `C`:
`∫ z, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure m C = ‖m i‖ ^ 2 + (C i i).re`. -/
theorem integral_norm_sq_eval_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure m C = ‖m i‖ ^ 2 + (C i i).re := by
  simpa only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.add_re] using
    (integral_re (integrable_mul_conj_properComplexGaussianMeasure m C i i)).trans
      (congrArg RCLike.re (integral_mul_conj_properComplexGaussianMeasure m hC i i))

/-- Vanishing of the first coordinate moment for a centered proper complex Gaussian at arbitrary
covariance matrix `C`. -/
theorem integral_single_properComplexGaussianMeasure_zero (C : Matrix ι ι ℂ) (i : ι) :
    ∫ z, z i ∂properComplexGaussianMeasure 0 C = 0 :=
  integral_eq_zero_of_neg_smul C (aemeasurable_eval_pcg 0 C i) fun z ↦ by simp

/-- Integrability of third-order coordinate products `z ↦ z i * star (z j) * z k` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_triple_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j k : ι) :
    Integrable (fun z ↦ z i * star (z j) * z k) (properComplexGaussianMeasure m C) :=
  integrable_three_of_memLp_four
    (memLp_apply_properComplexGaussianMeasure m C i 4 (by simp))
    (memLp_apply_properComplexGaussianMeasure m C j 4 (by simp)).star
    (memLp_apply_properComplexGaussianMeasure m C k 4 (by simp))

/-- Vanishing of the third-order mixed moment `z ↦ z i * star (z j) * z k` for a centered proper
complex Gaussian at arbitrary covariance matrix `C`. -/
theorem integral_triple_properComplexGaussianMeasure_zero (C : Matrix ι ι ℂ) (i j k : ι) :
    ∫ z, z i * star (z j) * z k ∂properComplexGaussianMeasure 0 C = 0 :=
  integral_eq_zero_of_neg_smul C
    (integrable_triple_properComplexGaussianMeasure 0 C i j k).aestronglyMeasurable
    fun z ↦ by simp

/-- Integrability of unshifted fourth-order mixed coordinate products
`z ↦ z i * star (z j) * z k * star (z l)` under `properComplexGaussianMeasure m C` for arbitrary
parameters. -/
theorem integrable_mul_conj_mul_conj_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i j k l : ι) :
    Integrable (fun z ↦ z i * star (z j) * z k * star (z l))
      (properComplexGaussianMeasure m C) :=
  integrable_four_of_memLp_four
    (memLp_apply_properComplexGaussianMeasure m C i 4 (by simp))
    (memLp_apply_properComplexGaussianMeasure m C j 4 (by simp)).star
    (memLp_apply_properComplexGaussianMeasure m C k 4 (by simp))
    (memLp_apply_properComplexGaussianMeasure m C l 4 (by simp)).star

/-- Unshifted fourth-order mixed Wick moment for a proper complex Gaussian vector with mean `m`
and Hermitian positive-semidefinite covariance `C`. -/
theorem integral_mul_conj_mul_conj_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j k l : ι) :
    ∫ z, z i * star (z j) * z k * star (z l) ∂properComplexGaussianMeasure m C =
      m i * star (m j) * m k * star (m l) +
      m i * star (m j) * C k l +
      m i * star (m l) * C k j +
      star (m j) * m k * C i l +
      m k * star (m l) * C i j +
      C i j * C k l +
      C i l * C k j := by
  let μ₀ := properComplexGaussianMeasure 0 C
  let T := unshiftedFourthTerm m i j k l
  have hterm (a b c d : Bool) : Integrable (fun w ↦ T a b c d w) μ₀ :=
    integrable_unshiftedFourthTerm m C i j k l a b c d
  have hsumD (a b c : Bool) : Integrable (fun w ↦ ∑ d : Bool, T a b c d w) μ₀ :=
    integrable_finsetSum _ fun d _ ↦ hterm a b c d
  have hsumC (a b : Bool) : Integrable (fun w ↦ ∑ c : Bool, ∑ d : Bool, T a b c d w) μ₀ :=
    integrable_finsetSum _ fun c _ ↦ hsumD a b c
  have hsumB (a : Bool) :
      Integrable (fun w ↦ ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, T a b c d w) μ₀ :=
    integrable_finsetSum _ fun b _ ↦ hsumC a b
  rw [properComplexGaussianMeasure_eq_map_add m hC,
    integral_map (by fun_prop) (by fun_prop)]
  calc
    ∫ w, (w + m) i * star ((w + m) j) * (w + m) k * star ((w + m) l) ∂μ₀
      = ∫ w, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, T a b c d w ∂μ₀ := by
          congr 1
          funext w
          simpa only [Pi.add_apply] using unshiftedFourth_eq_sum m i j k l w
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∫ w, T a b c d w ∂μ₀ := by
          rw [integral_finsetSum _ fun a _ ↦ hsumB a]
          simp_rw [integral_finsetSum _ fun b _ ↦ hsumC _ b]
          simp_rw [integral_finsetSum _ fun c _ ↦ hsumD _ _ c]
          simp_rw [integral_finsetSum _ fun d _ ↦ hterm _ _ _ d]
    _ = _ := integral_unshiftedFourthTerm_sum m hC i j k l

/-- Integrability of cross-channel squared-modulus products `z ↦ ‖z i‖ ^ 2 * ‖z k‖ ^ 2` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i k : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 2 * ‖z k‖ ^ 2) (properComplexGaussianMeasure m C) := by
  have heq : (fun z : ι → ℂ ↦ ‖z i‖ ^ 2 * ‖z k‖ ^ 2) =
      fun z ↦ (z i * star (z i) * z k * star (z k)).re := by
    ext z
    have hi : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hk : z k * star (z k) = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_assoc (z i * star (z i)) (z k) (star (z k)), hi, hk, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [heq]
  exact (integrable_mul_conj_mul_conj_properComplexGaussianMeasure m C i i k k).re

/-- Cross-channel fourth-order squared-modulus moment for a proper complex Gaussian vector with
mean `m` and Hermitian positive-semidefinite covariance `C`. -/
theorem integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i k : ι) :
    ∫ z, ‖z i‖ ^ 2 * ‖z k‖ ^ 2 ∂properComplexGaussianMeasure m C =
      ‖m i‖ ^ 2 * ‖m k‖ ^ 2 +
      ‖m i‖ ^ 2 * (C k k).re +
      ‖m k‖ ^ 2 * (C i i).re +
      2 * (m i * star (m k) * C k i).re +
      (C i i).re * (C k k).re +
      ‖C k i‖ ^ 2 := by
  have heq : (fun z : ι → ℂ ↦ ‖z i‖ ^ 2 * ‖z k‖ ^ 2) =
      fun z ↦ (z i * star (z i) * z k * star (z k)).re := by
    ext z
    have hi : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hk : z k * star (z k) = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_assoc (z i * star (z i)) (z k) (star (z k)), hi, hk, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hre : ∫ z, (z i * star (z i) * z k * star (z k)).re ∂properComplexGaussianMeasure m C =
      (∫ z, z i * star (z i) * z k * star (z k) ∂properComplexGaussianMeasure m C).re := by
    simpa only [RCLike.re_eq_complex_re] using
      integral_re (integrable_mul_conj_mul_conj_properComplexGaussianMeasure m C i i k k)
  rw [heq, hre, integral_mul_conj_mul_conj_properComplexGaussianMeasure m hC i i k k]
  have hmi : m i * star (m i) = ((‖m i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hmk : m k * star (m k) = ((‖m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hHerm_ik : C i k = star (C k i) := (hC.isHermitian.apply i k).symm
  have hHerm_ii : (C i i).im = 0 := by
    have h := congrArg Complex.im (hC.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hHerm_kk : (C k k).im = 0 := by
    have h := congrArg Complex.im (hC.isHermitian.apply k k)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hterm1 : (m i * star (m i) * m k * star (m k)).re = ‖m i‖ ^ 2 * ‖m k‖ ^ 2 := by
    rw [mul_assoc (m i * star (m i)) (m k) (star (m k)), hmi, hmk, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hterm2 : (m i * star (m i) * C k k).re = ‖m i‖ ^ 2 * (C k k).re := by
    rw [hmi, Complex.re_ofReal_mul]
  have hterm3 : (m k * star (m k) * C i i).re = ‖m k‖ ^ 2 * (C i i).re := by
    rw [hmk, Complex.re_ofReal_mul]
  have hterm4 : (m i * star (m k) * C k i).re + (star (m i) * m k * C i k).re =
      2 * (m i * star (m k) * C k i).re := by
    have hconj : star (m i) * m k * C i k = star (m i * star (m k) * C k i) := by
      rw [hHerm_ik]
      simp [star_mul', mul_left_comm, mul_comm]
    rw [← Complex.add_re, hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hterm5 : (C i i * C k k).re = (C i i).re * (C k k).re := by
    rw [Complex.mul_re, hHerm_ii, hHerm_kk]
    ring
  have hterm6 : (C i k * C k i).re = ‖C k i‖ ^ 2 := by
    rw [hHerm_ik, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.add_re]
  linarith [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6]

/-- Integrability of the single-coordinate fourth modulus `z ↦ ‖z i‖ ^ 4` under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_norm_pow_four_eval_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) (i : ι) :
    Integrable (fun z ↦ ‖z i‖ ^ 4) (properComplexGaussianMeasure m C) := by
  have heq : (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) = fun z ↦ ‖z i‖ ^ 2 * ‖z i‖ ^ 2 := by
    ext z; ring
  rw [heq]
  exact integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure m C i i

/-- Single-coordinate fourth-modulus moment for a proper complex Gaussian vector with mean `m`
and Hermitian positive-semidefinite covariance `C`. -/
theorem integral_norm_pow_four_eval_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i : ι) :
    ∫ z, ‖z i‖ ^ 4 ∂properComplexGaussianMeasure m C =
      ‖m i‖ ^ 4 + 4 * ‖m i‖ ^ 2 * (C i i).re + 2 * (C i i).re ^ 2 := by
  have heq : (fun z : ι → ℂ ↦ ‖z i‖ ^ 4) = fun z ↦ ‖z i‖ ^ 2 * ‖z i‖ ^ 2 := by
    ext z; ring
  have hHerm_ii : (C i i).im = 0 := by
    have h := congrArg Complex.im (hC.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hmi : m i * star (m i) = ((‖m i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnorm_Cii : ‖C i i‖ ^ 2 = (C i i).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hHerm_ii]; ring
  have hcross : (m i * star (m i) * C i i).re = ‖m i‖ ^ 2 * (C i i).re := by
    rw [hmi, Complex.re_ofReal_mul]
  rw [heq, integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure m hC i i,
    hcross, hnorm_Cii]
  ring

section HasLawTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ}
  {m : ι → ℂ} {C : Matrix ι ι ℂ}

/-- Random-variable integrability of `ω ↦ Z ω i * star (Z ω j)` when `Z` has law
`properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_mul_conj_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i j : ι) :
    Integrable (fun ω ↦ Z ω i * star (Z ω j)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure m C i j)

/-- Random-variable unshifted complex covariance identity when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_mul_conj_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i j : ι) :
    ∫ ω, Z ω i * star (Z ω j) ∂P = m i * star (m j) + C i j :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure
      m C i j).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_conj_properComplexGaussianMeasure m hC i j)

/-- Random-variable integrability of `ω ↦ Z ω i * Z ω j` when `Z` has law
`properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_mul_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i j : ι) :
    Integrable (fun ω ↦ Z ω i * Z ω j) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_properComplexGaussianMeasure m C i j)

/-- Random-variable unshifted complex pseudocovariance identity when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_mul_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i j : ι) :
    ∫ ω, Z ω i * Z ω j ∂P = m i * m j :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_properComplexGaussianMeasure
      m C i j).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_properComplexGaussianMeasure m hC i j)

/-- Random-variable integrability of `ω ↦ ‖Z ω i‖ ^ 2` when `Z` has law
`properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_norm_sq_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i : ι) :
    Integrable (fun ω ↦ ‖Z ω i‖ ^ 2) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_sq_eval_properComplexGaussianMeasure m C i)

/-- Random-variable unshifted coordinate second-modulus moment when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_norm_sq_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i : ι) :
    ∫ ω, ‖Z ω i‖ ^ 2 ∂P = ‖m i‖ ^ 2 + (C i i).re :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_sq_eval_properComplexGaussianMeasure
      m C i).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_sq_eval_properComplexGaussianMeasure m hC i)

/-- Vanishing of the first coordinate moment for a centered proper complex Gaussian random
vector. -/
theorem HasLaw.integral_single_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : ι) :
    ∫ ω, Z ω i ∂P = 0 :=
  (hZ.integral_comp (aemeasurable_eval_pcg 0 C i)).trans
    (ProbabilityTheory.integral_single_properComplexGaussianMeasure_zero C i)

/-- Vanishing of the third-order mixed coordinate moment for a centered proper complex Gaussian
random vector. -/
theorem HasLaw.integral_triple_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i j k : ι) :
    ∫ ω, Z ω i * star (Z ω j) * Z ω k ∂P = 0 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_triple_properComplexGaussianMeasure
      0 C i j k).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_triple_properComplexGaussianMeasure_zero C i j k)

/-- Random-variable integrability of `ω ↦ Z ω i * star (Z ω j) * Z ω k * star (Z ω l)` when `Z`
has law `properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_mul_conj_mul_conj_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i j k l : ι) :
    Integrable (fun ω ↦ Z ω i * star (Z ω j) * Z ω k * star (Z ω l)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_conj_mul_conj_properComplexGaussianMeasure m C i j k l)

/-- Random-variable unshifted fourth-order mixed Wick moment when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_mul_conj_mul_conj_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i j k l : ι) :
    ∫ ω, Z ω i * star (Z ω j) * Z ω k * star (Z ω l) ∂P =
      m i * star (m j) * m k * star (m l) +
      m i * star (m j) * C k l +
      m i * star (m l) * C k j +
      star (m j) * m k * C i l +
      m k * star (m l) * C i j +
      C i j * C k l +
      C i l * C k j :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_conj_mul_conj_properComplexGaussianMeasure
      m C i j k l).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_conj_mul_conj_properComplexGaussianMeasure m hC i j k l)

/-- Random-variable integrability of `ω ↦ ‖Z ω i‖ ^ 2 * ‖Z ω k‖ ^ 2` when `Z` has law
`properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i k : ι) :
    Integrable (fun ω ↦ ‖Z ω i‖ ^ 2 * ‖Z ω k‖ ^ 2) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure m C i k)

/-- Random-variable cross-channel fourth-order squared-modulus moment when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i k : ι) :
    ∫ ω, ‖Z ω i‖ ^ 2 * ‖Z ω k‖ ^ 2 ∂P =
      ‖m i‖ ^ 2 * ‖m k‖ ^ 2 +
      ‖m i‖ ^ 2 * (C k k).re +
      ‖m k‖ ^ 2 * (C i i).re +
      2 * (m i * star (m k) * C k i).re +
      (C i i).re * (C k k).re +
      ‖C k i‖ ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure
      m C i k).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure m hC i k)

/-- Random-variable integrability of `ω ↦ ‖Z ω i‖ ^ 4` when `Z` has law
`properComplexGaussianMeasure m C`. -/
theorem HasLaw.integrable_norm_pow_four_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i : ι) :
    Integrable (fun ω ↦ ‖Z ω i‖ ^ 4) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_pow_four_eval_properComplexGaussianMeasure m C i)

/-- Random-variable single-coordinate fourth-modulus moment when `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`. -/
theorem HasLaw.integral_norm_pow_four_eval_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef) (i : ι) :
    ∫ ω, ‖Z ω i‖ ^ 4 ∂P =
      ‖m i‖ ^ 4 + 4 * ‖m i‖ ^ 2 * (C i i).re + 2 * (C i i).re ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_pow_four_eval_properComplexGaussianMeasure
      m C i).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_pow_four_eval_properComplexGaussianMeasure m hC i)

end HasLawTransfer

end UnshiftedMoments

/-! ### Active Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active non-vacuity witness on `Fin 2`: for `m = ![1, I]` and the Hermitian positive-definite
covariance `C = I₂ + g gᴴ` with `g = ![1, -I]` (which has `C 0 0 = 2`, `C 1 1 = 2`, and
`C 0 1 = -I ≠ 0`), the unshifted fourth-modulus moment is `17` and the cross-channel
squared-modulus moment is `12`. -/
theorem exists_posDef_finTwo_properComplexGaussian_moments_witness :
    ∃ (m : Fin 2 → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      m ≠ 0 ∧ C 0 1 ≠ 0 ∧ C.PosDef ∧
      ∫ z, ‖z 0‖ ^ 4 ∂properComplexGaussianMeasure m C = 17 ∧
      ∫ z, ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 ∂properComplexGaussianMeasure m C = 12 := by
  let m : Fin 2 → ℂ := ![1, Complex.I]
  let g : Fin 2 → ℂ := ![1, -Complex.I]
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.of fun i j : Fin 2 ↦ star (g i) * g j
  have hm_ne : m ≠ 0 := by intro h; have h0 := congrFun h 0; simp [m] at h0
  have hC01 : C 0 1 ≠ 0 := by simp [C, g]
  have hC_posDef : C.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_star_self g)
  have hC : C.PosSemidef := hC_posDef.posSemidef
  have hC00 : (C 0 0).re = 2 := by simp [C, g]; norm_num
  have hC11 : (C 1 1).re = 2 := by simp [C, g]; norm_num
  have hC10 : C 1 0 = Complex.I := by simp [C, g]
  have hm0_norm : ‖m 0‖ ^ 2 = 1 := by simp [m]
  have hm1_norm : ‖m 1‖ ^ 2 = 1 := by simp [m]
  have hm0_four : ‖m 0‖ ^ 4 = 1 := by simp [m]
  have hcross : (m 0 * star (m 1) * C 1 0).re = 1 := by rw [hC10]; simp [m]
  have hC10_norm : ‖C 1 0‖ ^ 2 = 1 := by rw [hC10]; simp
  refine ⟨m, C, hm_ne, hC01, hC_posDef, ?_, ?_⟩
  · rw [integral_norm_pow_four_eval_properComplexGaussianMeasure m hC 0,
      hm0_four, hm0_norm, hC00]
    norm_num
  · rw [integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure m hC 0 1,
      hm0_norm, hm1_norm, hC00, hC11, hcross, hC10_norm]
    norm_num

/-- The `1 × 1` matrix `-1` over `ℂ` is not Hermitian positive semidefinite. -/
theorem not_posSemidef_neg_one_finOne :
    ¬ (-1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := by
  intro hC
  have hdiag : 0 ≤ ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp hC.diag_nonneg).1
  simp at hdiag
  norm_num at hdiag

/-- Sharpness counterexample showing `hC : C.PosSemidef` cannot be omitted from the moment
formulas: for `C = -1` on `Fin 1`, `properComplexGaussianMeasure m (-1) = Measure.dirac m`, so
`∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure m (-1) = ‖m 0‖ ^ 2 ≠ ‖m 0‖ ^ 2 + (C 0 0).re`
and `∫ z, z 0 * star (z 0) ∂properComplexGaussianMeasure m (-1) ≠ m 0 * star (m 0) + C 0 0`. -/
theorem exists_not_posSemidef_properComplex_moments_counterexample (m : Fin 1 → ℂ) :
    ∃ C : Matrix (Fin 1) (Fin 1) ℂ,
      ¬ C.PosSemidef ∧
      properComplexGaussianMeasure m C = Measure.dirac m ∧
      ∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure m C = ‖m 0‖ ^ 2 ∧
      ∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure m C ≠ ‖m 0‖ ^ 2 + (C 0 0).re ∧
      ∫ z, z 0 * star (z 0) ∂properComplexGaussianMeasure m C ≠ m 0 * star (m 0) + C 0 0 := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := -1
  have hnot : ¬ C.PosSemidef := not_posSemidef_neg_one_finOne
  have hdirac : properComplexGaussianMeasure m C = Measure.dirac m :=
    properComplexGaussianMeasure_of_not_posSemidef m hnot
  have hnorm : ∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure m C = ‖m 0‖ ^ 2 := by
    rw [hdirac, integral_dirac]
  have hmul : ∫ z, z 0 * star (z 0) ∂properComplexGaussianMeasure m C = m 0 * star (m 0) := by
    rw [hdirac, integral_dirac]
  refine ⟨C, hnot, hdirac, hnorm, ?_, ?_⟩
  · rw [hnorm]; simp [C]
  · rw [hmul]; intro heq; have h0 := congrArg Complex.re heq; simp [C] at h0

end Witnesses

end ProbabilityTheory
