module

public import PaperLib.Analysis.Fourier.ComplexDetSqrt
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Complex Symmetric Gaussian Fourier Transforms

This module formalizes the $L^1$ and distributional Fourier transforms of complex symmetric
Gaussians (Hörmander Theorem 7.6.1) on $\mathbb{R}^m$ (`EuclideanSpace ℝ (Fin m)`), building on
the determinant square-root branch `MeasureTheory.complexDetSqrt` from
`PaperLib.Analysis.Fourier.ComplexDetSqrt`.

## Main results

* `MeasureTheory.integrable_cexp_neg_complexQuad_inv`: for $A^\top = A$ with
  $\mathrm{Re}(A) \succ 0$, $x \mapsto e^{-\frac{1}{4} x^\top A^{-1} x}$ is integrable on
  $\mathbb{R}^m$.
* `MeasureTheory.fourier_cexp_neg_complexQuad_inv`: for $A^\top = A$ with $\mathrm{Re}(A) \succ 0$,
  $(4\pi)^{-m/2} (\det^{1/2} A)^{-1} \mathscr{F}(e^{-\frac{1}{4} x^\top A^{-1} x})(\xi) =
  e^{-4\pi^2 \xi^\top A \xi}$.
* `MeasureTheory.integral_complexGaussian_fourier_pairing_general`: distributional Fourier pairing
  for all $A \in \mathrm{Mat}_{m \times m}(\mathbb{C})$ with $A^\top = A$, $\det A \ne 0$, and
  $\mathrm{Re}(A) \succeq 0$.
* `MeasureTheory.integral_complexGaussian_fourier_pairing`: oscillatory purely imaginary
  specialization $A = i A_0$ with $A_0 \succ 0$ real symmetric.
* `MeasureTheory.fourierInv_cexp_neg_four_pi_sq_I_mul_quadratic_mul_fourier`: explicit inverse
  Fourier oscillatory Gaussian convolution for Schwartz functions.

## References

* Nicola Garofalo, Alessandra Lunardi, *Schrödinger semigroups and the Hörmander hypoellipticity
  condition*, arXiv:2406.04441 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology Matrix
open scoped FourierTransform InnerProductSpace SchwartzMap ComplexOrder

namespace MeasureTheory

/-! ### Section 1: Congruence, Change-of-Variables, and Positive-Definite Inverse Helpers -/

private def cvec {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Fin m → ℂ :=
  fun i ↦ (x.ofLp i : ℂ)

private lemma continuous_finset_sum_c {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_c {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cpow_half_mul_of_re_pos {a : ℝ} (ha : 0 < a) {b : ℂ} (hb : 0 < b.re) :
    ((a : ℂ) * b) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) * b ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmul0 : (a : ℂ) * b ≠ 0 := mul_ne_zero ha0 hb0
  have harg_b : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have harg_sum : (a : ℂ).arg + b.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    have := abs_lt.mp harg_b
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.cpow_def_of_ne_zero hmul0, Complex.log_mul ha0 hb0 harg_sum, add_mul,
    Complex.exp_add, ← Complex.cpow_def_of_ne_zero ha0, ← Complex.cpow_def_of_ne_zero hb0,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
  norm_num

private noncomputable def mulVecMeasEquiv {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : W.det ≠ 0) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  let hW_unit : IsUnit W.det := hW.isUnit
  let eL : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := W.mulVec
      invFun := W⁻¹.mulVec
      map_add' := W.mulVec_add
      map_smul' := W.mulVec_smul
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW_unit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_unit, Matrix.one_mulVec] }
  eL.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma integral_comp_matrix_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.det ≠ 0) (f : (Fin m → ℝ) → ℂ) :
    ∫ y : Fin m → ℝ, f (W.mulVec y) = (|W.det|⁻¹ : ℝ) • ∫ x : Fin m → ℝ, f x := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin W
  have hdet : LinearMap.det L = W.det := Matrix.det_mulVecLin W
  have hLdet : LinearMap.det L ≠ 0 := hdet ▸ hW
  have hmap : Measure.map (mulVecMeasEquiv W hW) (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal |W.det⁻¹| • volume := by
    have hfun : (mulVecMeasEquiv W hW : (Fin m → ℝ) → (Fin m → ℝ)) = L := by
      ext y i; simp [mulVecMeasEquiv, L]
    rw [hfun, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hLdet, hdet]
  have heq : ∫ x : Fin m → ℝ, f (mulVecMeasEquiv W hW x) =
      ∫ y : Fin m → ℝ, f y ∂Measure.map (mulVecMeasEquiv W hW) volume :=
    (integral_map_equiv (μ := (volume : Measure (Fin m → ℝ))) (mulVecMeasEquiv W hW) f).symm
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at heq
  simpa [mulVecMeasEquiv, smul_eq_mul] using heq

private lemma integral_euclidean_comp_mulVec {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.det ≠ 0) (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin m), f x =
      ((|W.det| : ℝ) : ℂ) * ∫ y : Fin m → ℝ, f (WithLp.toLp 2 (W.mulVec y)) := by
  have heq : ∫ x : EuclideanSpace ℝ (Fin m), f x = ∫ y : Fin m → ℝ, f (WithLp.toLp 2 y) := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
    exact (hmp.integral_comp' f).symm
  have hcomp : ∫ y : Fin m → ℝ, f (WithLp.toLp 2 (W.mulVec y)) =
      (|W.det|⁻¹ : ℝ) • ∫ y : Fin m → ℝ, f (WithLp.toLp 2 y) :=
    integral_comp_matrix_mulVec hW (fun y ↦ f (WithLp.toLp 2 y))
  rw [heq, hcomp, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv]
  have hdet_ne : ((|W.det| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hW).ne'
  rw [mul_inv_cancel₀ hdet_ne, one_mul]

private lemma re_cvec_dotProduct_mulVec_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (cvec x ⬝ᵥ M.mulVec (cvec x)).re = star x.ofLp ⬝ᵥ (M.map Complex.re).mulVec x.ofLp := by
  simp only [dotProduct, Matrix.mulVec, cvec, star_trivial, Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.map_apply]

private lemma matrix_map_re_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : Aᵀ = A) : (A.map Complex.re)ᵀ = A.map Complex.re := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.re (congrFun (congrFun hA i) j)

private lemma inv_congruence_data {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    ∃ (T T' : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      T.det ≠ 0 ∧ T'.det ≠ 0 ∧ |T'.det| = |T.det|⁻¹ ∧
      (T'.map Complex.ofReal)ᵀ * A⁻¹ * (T'.map Complex.ofReal) =
        Matrix.diagonal (fun j ↦ ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹) ∧
      (T'.map Complex.ofReal) *
          Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ)) *
          (T'.map Complex.ofReal)ᵀ = A ∧
      complexDetSqrt A = ((|T.det|⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
  have hA_det : A.det ≠ 0 := det_ne_zero_of_re_posDef hA_sym hA_re
  have hA_unit : IsUnit A.det := hA_det.isUnit
  obtain ⟨T, μ, hT_det, hT_diag, hdet_sqrt⟩ :=
    exists_congruence_diag_and_complexDetSqrt hA_sym hA_re
  have hT_unit : IsUnit T.det := hT_det.isUnit
  let T' : Matrix (Fin m) (Fin m) ℝ := (T⁻¹)ᵀ
  have hT'_det_eq : T'.det = (T.det)⁻¹ := by
    dsimp only [T']
    rw [Matrix.det_transpose]
    have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv T hT_unit)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact mul_left_cancel₀ hT_det (by rw [h1, mul_inv_cancel₀ hT_det])
  have hT'_det : T'.det ≠ 0 := by rw [hT'_det_eq]; exact inv_ne_zero hT_det
  have hT'_abs : |T'.det| = |T.det|⁻¹ := by rw [hT'_det_eq, abs_inv]
  let TC : Matrix (Fin m) (Fin m) ℂ := T.map Complex.ofReal
  let TC' : Matrix (Fin m) (Fin m) ℂ := T'.map Complex.ofReal
  have hTC_mul : TC * TC'ᵀ = 1 := by
    have hrmul : T * T'ᵀ = 1 := by
      dsimp only [T']
      rw [Matrix.transpose_transpose, Matrix.mul_nonsing_inv T hT_unit]
    ext i j
    simp only [TC, TC', Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Matrix.one_apply]
    have hij := congrArg Complex.ofReal (congrFun (congrFun hrmul i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hij
  have hTC_tr_mul : TCᵀ * TC' = 1 := by
    have hrmul : Tᵀ * T' = 1 := by
      dsimp only [T']
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul T hT_unit, Matrix.transpose_one]
    ext i j
    simp only [TC, TC', Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Matrix.one_apply]
    have hij := congrArg Complex.ofReal (congrFun (congrFun hrmul i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hij
  have hTC'_tr : TC' * TCᵀ = 1 := by
    have hrmul : T' * Tᵀ = 1 := by
      dsimp only [T']
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv T hT_unit, Matrix.transpose_one]
    ext i j
    simp only [TC, TC', Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Matrix.one_apply]
    have hij := congrArg Complex.ofReal (congrFun (congrFun hrmul i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hij
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ))
  let Dinv : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal (fun j ↦ ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹)
  have hD_ne : ∀ j : Fin m, (1 : ℂ) + Complex.I * (μ j : ℂ) ≠ 0 := fun j h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hDinv_mul : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact inv_mul_cancel₀ (hD_ne i)
    · rfl
  have hT'_diag : TC'ᵀ * A⁻¹ * TC' = Dinv := by
    have hprod : D * (TC'ᵀ * A⁻¹ * TC') = 1 := by
      calc D * (TC'ᵀ * A⁻¹ * TC')
          = (TCᵀ * A * TC) * (TC'ᵀ * A⁻¹ * TC') := by rw [hT_diag]
        _ = TCᵀ * A * ((TC * TC'ᵀ) * A⁻¹ * TC') := by simp only [Matrix.mul_assoc]
        _ = TCᵀ * (A * A⁻¹) * TC' := by
          rw [hTC_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = TCᵀ * TC' := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
        _ = 1 := hTC_tr_mul
    calc TC'ᵀ * A⁻¹ * TC' = (Dinv * D) * (TC'ᵀ * A⁻¹ * TC') := by rw [hDinv_mul, Matrix.one_mul]
      _ = Dinv * (D * (TC'ᵀ * A⁻¹ * TC')) := Matrix.mul_assoc _ _ _
      _ = Dinv := by rw [hprod, Matrix.mul_one]
  have hA_back : TC' * D * TC'ᵀ = A := by
    calc TC' * D * TC'ᵀ
        = TC' * (TCᵀ * A * TC) * TC'ᵀ := by rw [hT_diag]
      _ = (TC' * TCᵀ) * A * (TC * TC'ᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hTC'_tr, hTC_mul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨T, T', μ, hT_det, hT'_det, hT'_abs, hT'_diag, hA_back, hdet_sqrt⟩

private lemma inv_re_posDef_of_re_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    (A⁻¹)ᵀ = A⁻¹ ∧ ((A⁻¹).map Complex.re).PosDef := by
  have hA_unit : IsUnit A.det := (det_ne_zero_of_re_posDef hA_sym hA_re).isUnit
  have hinv_sym : (A⁻¹)ᵀ = A⁻¹ := by
    calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA_unit]
      _ = ((A⁻¹)ᵀ * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (A * A⁻¹)ᵀ * A⁻¹ := by rw [Matrix.transpose_mul, hA_sym]
      _ = A⁻¹ := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.transpose_one, Matrix.one_mul]
  obtain ⟨_, T', μ, _, hT'_det, _, hT'_diag, _, _⟩ := inv_congruence_data hA_sym hA_re
  let TC' : Matrix (Fin m) (Fin m) ℂ := T'.map Complex.ofReal
  refine ⟨hinv_sym, matrix_map_re_transpose hinv_sym, fun x hx ↦ ?_⟩
  let w : Fin m → ℝ := (T'⁻¹).mulVec x
  have hx_eq : (x : Fin m → ℝ) = T'.mulVec w := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T' hT'_det.isUnit, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun h0 ↦ hx (by
    ext i; exact congrFun (by simpa [h0] using hx_eq) i)
  have hre_eq : star (x : Fin m → ℝ) ⬝ᵥ (A⁻¹.map Complex.re).mulVec (x : Fin m → ℝ) =
      ∑ j : Fin m, (w j) ^ 2 / (1 + (μ j) ^ 2) := by
    have hc : (fun i ↦ (x i : ℂ)) = TC'.mulVec (fun j ↦ (w j : ℂ)) := by
      have hx_eq' : ∀ i, x i = (T'.mulVec w) i := fun i ↦ congrFun hx_eq i
      ext i
      simp [hx_eq', TC', Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    have h1 : star (x : Fin m → ℝ) ⬝ᵥ (A⁻¹.map Complex.re).mulVec (x : Fin m → ℝ) =
        ((fun i ↦ (x i : ℂ)) ⬝ᵥ A⁻¹.mulVec (fun i ↦ (x i : ℂ))).re := by
      have heq := re_cvec_dotProduct_mulVec_eq A⁻¹ (WithLp.toLp 2 (x : Fin m → ℝ))
      exact heq.symm
    rw [h1, hc, Matrix.mulVec_mulVec]
    nth_rw 1 [← Matrix.vecMul_transpose]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hT'_diag,
      ← Matrix.dotProduct_mulVec]
    have hsum_c : (fun j ↦ (w j : ℂ)) ⬝ᵥ
        (Matrix.diagonal (fun j ↦ ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹)).mulVec
          (fun j ↦ (w j : ℂ)) =
        ∑ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹ * (w j : ℂ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_c, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnormSq : Complex.normSq ((1 : ℂ) + Complex.I * (μ j : ℂ)) = 1 + (μ j) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.inv_re, hnormSq]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hpos_sum : 0 < ∑ j : Fin m, (w j) ^ 2 / (1 + (μ j) ^ 2) := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun j _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      ⟨j₀, Finset.mem_univ j₀, div_pos (sq_pos_iff.mpr hj₀) (by positivity)⟩
  rw [← hre_eq] at hpos_sum
  have hfinsupp : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A⁻¹.map Complex.re) i j * xj) =
      star (x : Fin m → ℝ) ⬝ᵥ (A⁻¹.map Complex.re).mulVec (x : Fin m → ℝ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hfinsupp]

private lemma integrable_cexp_neg_complexQuad_div_four {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM_re : (M.map Complex.re).PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (-(cvec x ⬝ᵥ M.mulVec (cvec x)) / 4)) volume := by
  let lamMin : ℝ := if hm : 0 < m then
    Finset.univ.inf' (⟨⟨0, hm⟩, Finset.mem_univ _⟩) (fun j ↦ hM_re.1.eigenvalues j) else 1
  have hlamMin_pos : 0 < lamMin := by
    dsimp only [lamMin]
    split_ifs with hm
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
        (s := (Finset.univ : Finset (Fin m)))
        (⟨⟨0, hm⟩, Finset.mem_univ _⟩) (fun j ↦ hM_re.1.eigenvalues j)
      exact hj ▸ hM_re.eigenvalues_pos j
    · exact zero_lt_one
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-(lamMin / 4) * ‖x‖ ^ 2)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := ((lamMin / 4 : ℝ) : ℂ))
      (by simpa using (by positivity : 0 < lamMin / 4)) 0 0).norm.congr
      (.of_forall fun x ↦ by simp [Complex.norm_exp, sq])
  refine hdom.mono' (Continuous.aestronglyMeasurable (by
    have hci : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ cvec x i :=
      fun i ↦ Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_id)
    have hM_c : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ cvec x ⬝ᵥ M.mulVec (cvec x)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact continuous_finset_sum_c _ fun i _ ↦ continuous_finset_sum_c _ fun j _ ↦
        (hci i).mul (continuous_const.mul (hci j))
    exact Complex.continuous_exp.comp (hM_c.neg.div_const 4))) (.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp, neg_div, Complex.neg_re, div_ofNat_re, re_cvec_dotProduct_mulVec_eq]
  apply Real.exp_le_exp.mpr
  have hquad_ge : lamMin * ‖x‖ ^ 2 ≤ star x.ofLp ⬝ᵥ (M.map Complex.re).mulVec x.ofLp := by
    by_cases hm : 0 < m
    · let b := hM_re.1.eigenvectorBasis
      have hx_eq : x = ∑ j : Fin m, ⟪x, b j⟫_ℝ • b j := by
        apply b.repr.injective; ext j; simp [b.repr_apply_apply, real_inner_comm, Pi.single_apply]
      have hmul : (M.map Complex.re).mulVec x.ofLp =
          ∑ j : Fin m, (⟪x, b j⟫_ℝ * hM_re.1.eigenvalues j) • (b j).ofLp := by
        nth_rw 1 [hx_eq]
        rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hM_re.1.mulVec_eigenvectorBasis, mul_smul]
      have hquad : star x.ofLp ⬝ᵥ (M.map Complex.re).mulVec x.ofLp =
          ∑ j : Fin m, hM_re.1.eigenvalues j * ⟪x, b j⟫_ℝ ^ 2 := by
        rw [hmul]; nth_rw 1 [hx_eq]; rw [WithLp.ofLp_sum, star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_sum, Finset.sum_eq_single i]
        · rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
            dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
            b.orthonormal.norm_eq_one, one_pow]; simp only [smul_eq_mul]; ring
        · intro j _ hji
          rw [WithLp.ofLp_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
            dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
            b.orthonormal.inner_eq_zero hji.symm]; simp only [smul_eq_mul, mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      have hnorm : ‖x‖ ^ 2 = ∑ j : Fin m, ⟪x, b j⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map x x, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [b.repr_apply_apply, real_inner_comm, sq]
      rw [hquad, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [lamMin, hm, ↓reduceDIte]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0; simp [Subsingleton.elim x 0]
  linarith

/-! ### Section 2: General Complex Gaussian Fourier Transform and Pairing -/

/-- For `Aᵀ = A` and `(A.map Complex.re).PosDef`, the complex Gaussian kernel
`x ↦ exp (-xᵀ A⁻¹ x / 4)` is integrable on `EuclideanSpace ℝ (Fin m)`. -/
theorem integrable_cexp_neg_complexQuad_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
        A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) volume :=
  integrable_cexp_neg_complexQuad_div_four (inv_re_posDef_of_re_posDef hA_sym hA_re).2

/-- For `Aᵀ = A` and `(A.map Complex.re).PosDef`, the Fourier transform of
`x ↦ (4π)^(-m/2) (complexDetSqrt A)⁻¹ exp (-xᵀ A⁻¹ x / 4)` equals `exp (-4π² ξᵀ A ξ)`
(Hörmander Theorem 7.6.1, `Re(A) ≻ 0`). -/
theorem fourier_cexp_neg_complexQuad_inv {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_re : (A.map Complex.re).PosDef)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt A)⁻¹ *
      𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
          A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) ξ =
      Complex.exp (-4 * Real.pi ^ 2 *
        ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) := by
  obtain ⟨T, T', μ, hT_det, hT'_det, hT'_abs, hT'_diag, hA_back, hdet_sqrt⟩ :=
    inv_congruence_data hA_sym hA_re
  let TC' : Matrix (Fin m) (Fin m) ℂ := T'.map Complex.ofReal
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun j ↦ (1 : ℂ) + Complex.I * (μ j : ℂ))
  have hD_ne : ∀ j : Fin m, (1 : ℂ) + Complex.I * (μ j : ℂ) ≠ 0 := fun j h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  let a : Fin m → ℂ := fun j ↦ ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹ / 4
  have ha_re : ∀ j : Fin m, 0 < (a j).re := fun j ↦ by
    dsimp only [a]
    rw [div_ofNat_re, Complex.inv_re]
    have hden : 0 < Complex.normSq ((1 : ℂ) + Complex.I * (μ j : ℂ)) :=
      Complex.normSq_pos.mpr (hD_ne j)
    have hnum : ((1 : ℂ) + Complex.I * (μ j : ℂ)).re = 1 := by simp
    rw [hnum]
    positivity
  let v : Fin m → ℝ := T'ᵀ.mulVec ξ.ofLp
  have hF : 𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
        A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) ξ =
      ((|T'.det| : ℝ) : ℂ) * ∏ j : Fin m, ((Real.pi : ℂ) / a j) ^ (1 / 2 : ℂ) *
        Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (v j : ℂ)) ^ 2 / (4 * a j)) := by
    rw [fourier_eq', integral_euclidean_comp_mulVec hT'_det]
    congr 1
    simp_rw [smul_eq_mul, ofReal_mul, ofReal_neg, ofReal_ofNat]
    have harg : (fun y : Fin m → ℝ ↦
        Complex.exp (-2 * (Real.pi : ℂ) *
          (⟪WithLp.toLp 2 (T'.mulVec y), ξ⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp (-((fun i ↦ ((WithLp.toLp 2 (T'.mulVec y)).ofLp i : ℂ)) ⬝ᵥ
            A⁻¹.mulVec (fun i ↦ ((WithLp.toLp 2 (T'.mulVec y)).ofLp i : ℂ))) / 4)) =
        fun y ↦ Complex.exp (-∑ j : Fin m, a j * (y j : ℂ) ^ 2 +
          ∑ j : Fin m, (-2 * (Real.pi : ℂ) * Complex.I * (v j : ℂ)) * (y j : ℂ)) := by
      ext y
      rw [← Complex.exp_add]
      congr 1
      have hvec : (fun i ↦ ((WithLp.toLp 2 (T'.mulVec y)).ofLp i : ℂ)) =
          TC'.mulVec (fun j ↦ (y j : ℂ)) := by
        ext i; simp [TC', Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      have hquad_y : (fun i ↦ ((WithLp.toLp 2 (T'.mulVec y)).ofLp i : ℂ)) ⬝ᵥ
          A⁻¹.mulVec (fun i ↦ ((WithLp.toLp 2 (T'.mulVec y)).ofLp i : ℂ)) =
          ∑ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹ * (y j : ℂ) ^ 2 := by
        rw [hvec, Matrix.mulVec_mulVec]
        nth_rw 1 [← Matrix.vecMul_transpose]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hT'_diag,
          ← Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hinner_y : ⟪WithLp.toLp 2 (T'.mulVec y), ξ⟫_ℝ = ∑ j : Fin m, v j * y j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        dsimp only [v]
        rw [Matrix.dotProduct_mulVec, dotProduct_comm]
        simp only [dotProduct, Matrix.vecMul, Matrix.transpose_apply, Matrix.mulVec]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ x : Fin m, ξ.ofLp x * T' x j = ∑ i : Fin m, T' i j * ξ.ofLp i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcol, mul_comm]
      rw [hquad_y, hinner_y]
      push_cast
      simp only [a, Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [add_comm]
      exact congr_arg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [harg]
    exact GaussianFourier.integral_cexp_neg_sum_mul_add ha_re
      (fun j ↦ -2 * (Real.pi : ℂ) * Complex.I * (v j : ℂ))
  have hpref : ((|T'.det| : ℝ) : ℂ) * ∏ j : Fin m, ((Real.pi : ℂ) / a j) ^ (1 / 2 : ℂ) =
      (((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * complexDetSqrt A := by
    have hterm : ∀ j : Fin m,
        ((Real.pi : ℂ) / a j) ^ (1 / 2 : ℂ) =
          (Real.sqrt (4 * Real.pi) : ℂ) * ((1 : ℂ) + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
      intro j
      have hdiv_eq : (Real.pi : ℂ) / a j =
          ((4 * Real.pi : ℝ) : ℂ) * ((1 : ℂ) + Complex.I * (μ j : ℂ)) := by
        dsimp only [a]
        field_simp [hD_ne j]
        push_cast; ring
      rw [hdiv_eq]
      exact cpow_half_mul_of_re_pos (by positivity) (by simp)
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4pi : (Real.sqrt (4 * Real.pi) : ℂ) ^ m =
        (((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [hT'_abs, h4pi, hdet_sqrt]
    push_cast; ring
  have hexp_eq : (∏ j : Fin m,
      Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (v j : ℂ)) ^ 2 / (4 * a j))) =
      Complex.exp (-4 * Real.pi ^ 2 *
        ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) := by
    rw [← Complex.exp_sum]
    congr 1
    have hquad_ξ : (fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)) =
        ∑ j : Fin m, ((1 : ℂ) + Complex.I * (μ j : ℂ)) * (v j : ℂ) ^ 2 := by
      have hv_c : (fun j ↦ (v j : ℂ)) = TC'ᵀ.mulVec (fun i ↦ (ξ.ofLp i : ℂ)) := by
        ext j
        simp [v, TC', Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      let ξc : Fin m → ℂ := fun i ↦ (ξ.ofLp i : ℂ)
      change ξc ⬝ᵥ A.mulVec ξc = _
      have hA_eq : A = TC' * (D * TC'ᵀ) := hA_back.symm.trans (Matrix.mul_assoc _ _ _)
      rw [hA_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose]
      have hLHS : ξc ᵥ* TC' = TC'ᵀ.mulVec ξc := by
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hLHS, ← hv_c]
      simp only [dotProduct, D, Matrix.diagonal_transpose, Matrix.vecMul_diagonal]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad_ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-2 * (Real.pi : ℂ) * Complex.I * (v j : ℂ)) ^ 2 /
          (4 * (((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹ / 4))
        = (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (v j : ℂ) ^ 2) /
            ((1 : ℂ) + Complex.I * (μ j : ℂ))⁻¹ := by ring
      _ = -4 * Real.pi ^ 2 * (((1 : ℂ) + Complex.I * (μ j : ℂ)) * (v j : ℂ) ^ 2) := by
          rw [hI2, div_inv_eq_mul]; ring
  rw [hF, Finset.prod_mul_distrib, ← mul_assoc _ _ (∏ j, _), hpref, hexp_eq]
  have h4pi_cancel : (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      (((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  have hdet0 : complexDetSqrt A ≠ 0 :=
    complexDetSqrt_ne_zero hA_sym (det_ne_zero_of_re_posDef hA_sym hA_re) hA_re.posSemidef
  calc (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (complexDetSqrt A)⁻¹ *
        ((((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * complexDetSqrt A *
          Complex.exp (-4 * Real.pi ^ 2 *
            ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))))
      = ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            (((4 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
          ((complexDetSqrt A)⁻¹ * complexDetSqrt A) *
          Complex.exp (-4 * Real.pi ^ 2 *
            ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) := by ring
    _ = Complex.exp (-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) := by
        rw [h4pi_cancel, inv_mul_cancel₀ hdet0, one_mul, one_mul]

/-- General complex symmetric Gaussian distributional Fourier pairing (Hörmander Theorem 7.6.1):
for every complex symmetric matrix `A` with `Aᵀ = A`, `A.det ≠ 0`, and
`(A.map Complex.re).PosSemidef`, and every Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)`,
pairing the Gaussian `(4π)^(-m/2) (complexDetSqrt A)⁻¹ exp (-xᵀ A⁻¹ x / 4)` against `𝓕 φ` equals
pairing `exp (-4π² ξᵀ A ξ)` against `φ`. -/
theorem integral_complexGaussian_fourier_pairing_general {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA_sym : Aᵀ = A) (hA_det : A.det ≠ 0) (hA_re : (A.map Complex.re).PosSemidef)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
      ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt A)⁻¹ *
        Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
          A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x =
    ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (-4 * Real.pi ^ 2 *
        ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) * φ ξ := by
  let A_eps : ℝ → Matrix (Fin m) (Fin m) ℂ := fun eps ↦
    A + (eps : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have hA_eps_sym : ∀ eps : ℝ, (A_eps eps)ᵀ = A_eps eps := fun eps ↦ by
    dsimp only [A_eps]
    rw [Matrix.transpose_add, hA_sym, Matrix.transpose_smul, Matrix.transpose_one]
  have hA_eps_re : ∀ {eps : ℝ}, 0 < eps → ((A_eps eps).map Complex.re).PosDef := by
    intro eps heps
    have hmap : (A_eps eps).map Complex.re = A.map Complex.re + eps • 1 := by
      ext i j
      simp only [A_eps, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp
    rw [hmap]
    exact Matrix.PosDef.posSemidef_add hA_re (Matrix.PosDef.one.smul heps)
  have hA_eps_det : ∀ {eps : ℝ}, 0 < eps → (A_eps eps).det ≠ 0 := fun heps ↦
    det_ne_zero_of_re_posDef (hA_eps_sym _) (hA_eps_re heps)
  have hpair : ∀ {eps : ℝ}, 0 < eps →
      (∫ x : EuclideanSpace ℝ (Fin m),
        ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt (A_eps eps))⁻¹ *
          Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x) =
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) *
          φ ξ := by
    intro eps heps
    have hG_int := integrable_cexp_neg_complexQuad_inv (hA_eps_sym eps) (hA_eps_re heps)
    have hflip_eq := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (EuclideanSpace ℝ (Fin m)))
      Real.continuous_fourierChar continuous_inner hG_int φ.integrable
      (μ := volume) (ν := volume)
    have hflip : (innerₗ (EuclideanSpace ℝ (Fin m))).flip = innerₗ (EuclideanSpace ℝ (Fin m)) := by
      ext u v; exact real_inner_comm u v
    have hfeq : ∀ f : EuclideanSpace ℝ (Fin m) → ℂ,
        VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ (EuclideanSpace ℝ (Fin m))) f = 𝓕 f :=
      fun f ↦ by ext w; exact (fourier_eq f w).symm
    simp only [ContinuousLinearMap.mul_apply', hflip, hfeq] at hflip_eq
    let c_eps : ℂ := ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt (A_eps eps))⁻¹
    have hmul := congrArg (c_eps * ·) hflip_eq
    simp_rw [← MeasureTheory.integral_const_mul, ← mul_assoc] at hmul
    have heq_f : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
        c_eps * 𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) ξ * φ ξ) =
        fun ξ ↦ Complex.exp (-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) *
          φ ξ := by
      ext ξ
      dsimp only [c_eps]
      rw [fourier_cexp_neg_complexQuad_inv (hA_eps_sym eps) (hA_eps_re heps) ξ]
    calc (∫ x : EuclideanSpace ℝ (Fin m),
          ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt (A_eps eps))⁻¹ *
            Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
              (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x)
        = ∫ a : EuclideanSpace ℝ (Fin m),
            c_eps * Complex.exp (-((fun i ↦ (a.ofLp i : ℂ)) ⬝ᵥ
              (A_eps eps)⁻¹.mulVec (fun i ↦ (a.ofLp i : ℂ))) / 4) * (𝓕 φ) a := by
            simp only [c_eps, mul_assoc]
      _ = ∫ a : EuclideanSpace ℝ (Fin m),
            c_eps * 𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
              Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
                (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) a * φ a := hmul.symm
      _ = ∫ ξ : EuclideanSpace ℝ (Fin m),
            Complex.exp (-4 * Real.pi ^ 2 *
              ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) *
              φ ξ := integral_congr_ae (.of_forall fun ξ ↦ congrFun heq_f ξ)
  let c : ℝ → ℂ := fun eps ↦ ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt (A_eps eps))⁻¹
  let c₀ : ℂ := ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * (complexDetSqrt A)⁻¹
  have hA_eps_cont : Continuous A_eps :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hc_lim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 c₀) := by
    have hdet_lim : Tendsto (fun eps : ℝ ↦ complexDetSqrt (A_eps eps))
        (𝓝[>] (0 : ℝ)) (𝓝 (complexDetSqrt A)) := by
      have hcont := continuousOn_complexDetSqrt m A ⟨hA_sym, hA_det, hA_re⟩
      have hmaps : Tendsto A_eps (𝓝[>] (0 : ℝ))
          (𝓝[{M : Matrix (Fin m) (Fin m) ℂ |
            Mᵀ = M ∧ M.det ≠ 0 ∧ (M.map Complex.re).PosSemidef}] A) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h0 : A_eps 0 = A := by simp [A_eps]
          rw [← h0]
          exact hA_eps_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
          exact ⟨hA_eps_sym eps, hA_eps_det heps, (hA_eps_re heps).posSemidef⟩
      exact hcont.tendsto.comp hmaps
    exact tendsto_const_nhds.mul (hdet_lim.inv₀ (complexDetSqrt_ne_zero hA_sym hA_det hA_re))
  have hinv_lim : Tendsto (fun eps : ℝ ↦ (A_eps eps)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 A⁻¹) := by
    have hinv_cont : ContinuousAt (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) A :=
      continuousAt_matrix_inv A (by simpa [Ring.inverse] using continuousAt_inv₀ hA_det)
    have h0 : A_eps 0 = A := by simp [A_eps]
    exact hinv_cont.tendsto.comp
      (by rw [← h0]; exact hA_eps_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hc_bdd := Metric.tendsto_nhds.mp hc_lim 1 zero_lt_one
  have hlhs_lim : Tendsto (fun eps : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin m),
      c eps * Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
        (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin m),
        c₀ * Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
          A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4) * (𝓕 φ) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : EuclideanSpace ℝ (Fin m) ↦ (‖c₀‖ + 1) * ‖(𝓕 φ) x‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with eps _
      have hcont_exp : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
          c eps * Complex.exp (-((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) / 4)) := by
        have hci : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ cvec x i :=
          fun i ↦ Complex.continuous_ofReal.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_id)
        have hq : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
            cvec x ⬝ᵥ (A_eps eps)⁻¹.mulVec (cvec x)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact continuous_finset_sum_c _ fun i _ ↦ continuous_finset_sum_c _ fun j _ ↦
            (hci i).mul (continuous_const.mul (hci j))
        exact continuous_const.mul (Complex.continuous_exp.comp (hq.neg.div_const 4))
      exact hcont_exp.aestronglyMeasurable.mul (𝓕 φ).integrable.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hc_bdd] with eps (heps : 0 < eps) hdist
      have hc_le : ‖c eps‖ ≤ ‖c₀‖ + 1 := by
        rw [dist_eq_norm] at hdist; linarith [norm_sub_norm_le (c eps) c₀]
      have hinv_re := (inv_re_posDef_of_re_posDef (hA_eps_sym eps) (hA_eps_re heps)).2
      filter_upwards with x
      rw [norm_mul, norm_mul, Complex.norm_exp, neg_div, Complex.neg_re, div_ofNat_re]
      have hre_nonneg : 0 ≤ ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
          (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))).re := by
        have h1 := re_cvec_dotProduct_mulVec_eq (A_eps eps)⁻¹ x
        simpa [cvec] using h1 ▸ hinv_re.posSemidef.dotProduct_mulVec_nonneg x.ofLp
      have hexp_le : Real.exp
          (-(((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))).re / 4)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hre_nonneg (by norm_num)))
      have h1 : ‖c eps‖ * Real.exp
          (-(((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ
            (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))).re / 4)) ≤ (‖c₀‖ + 1) * 1 :=
        mul_le_mul hc_le hexp_le (Real.exp_pos _).le (by positivity)
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · exact (𝓕 φ).integrable.norm.const_mul _
    · filter_upwards with x
      have hq_lim : Tendsto (fun eps : ℝ ↦
          ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ (A_eps eps)⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))))) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine tendsto_finset_sum_c Finset.univ fun i _ ↦
          tendsto_finset_sum_c Finset.univ fun j _ ↦ ?_
        have hij := (continuous_apply j).comp (continuous_apply i) |>.continuousAt.tendsto.comp
          hinv_lim
        exact tendsto_const_nhds.mul (hij.mul tendsto_const_nhds)
      exact (hc_lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp
        (hq_lim.neg.div_const 4))).mul_const _
  have hrhs_lim : Tendsto (fun eps : ℝ ↦ ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (-4 * Real.pi ^ 2 *
        ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) * φ ξ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ : EuclideanSpace ℝ (Fin m),
        Complex.exp (-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ)))) * φ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ‖φ ξ‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with eps _
      have hcont_exp : Continuous (fun ξ : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-4 * Real.pi ^ 2 *
            ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ))))) := by
        have hci : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ cvec x i :=
          fun i ↦ Complex.continuous_ofReal.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_id)
        have hq : Continuous (fun ξ : EuclideanSpace ℝ (Fin m) ↦
            cvec ξ ⬝ᵥ (A_eps eps).mulVec (cvec ξ)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact continuous_finset_sum_c _ fun i _ ↦ continuous_finset_sum_c _ fun j _ ↦
            (hci i).mul (continuous_const.mul (hci j))
        exact Complex.continuous_exp.comp (continuous_const.mul hq)
      exact hcont_exp.aestronglyMeasurable.mul φ.integrable.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      filter_upwards with ξ
      rw [norm_mul, Complex.norm_exp]
      have hre_nonneg : 0 ≤ ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ
          (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ))).re := by
        have h1 := re_cvec_dotProduct_mulVec_eq (A_eps eps) ξ
        simpa [cvec] using h1 ▸ (hA_eps_re heps).posSemidef.dotProduct_mulVec_nonneg ξ.ofLp
      have hexp_re : (-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))).re ≤ 0 := by
        have hc_eq : (-4 * (Real.pi : ℂ) ^ 2 : ℂ) = (((-4 * Real.pi ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hc_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos, sq_nonneg Real.pi])
          hre_nonneg
      have hexp_le : Real.exp ((-4 * Real.pi ^ 2 *
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr hexp_re
      calc Real.exp ((-4 * Real.pi ^ 2 *
            ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ)))).re) *
            ‖φ ξ‖
          ≤ 1 * ‖φ ξ‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ = ‖φ ξ‖ := one_mul _
    · exact φ.integrable.norm
    · filter_upwards with ξ
      have hA_lim : Tendsto A_eps (𝓝[>] (0 : ℝ)) (𝓝 A) := by
        have h0 : A_eps 0 = A := by simp [A_eps]
        rw [← h0]
        exact hA_eps_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hq_lim : Tendsto (fun eps : ℝ ↦
          ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ (A_eps eps).mulVec (fun i ↦ (ξ.ofLp i : ℂ))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ))))) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine tendsto_finset_sum_c Finset.univ fun i _ ↦
          tendsto_finset_sum_c Finset.univ fun j _ ↦ ?_
        have hij := (continuous_apply j).comp (continuous_apply i) |>.continuousAt.tendsto.comp
          hA_lim
        exact tendsto_const_nhds.mul (hij.mul tendsto_const_nhds)
      exact (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hq_lim)).mul_const _
  exact tendsto_nhds_unique
    (hlhs_lim.congr' (eventuallyEq_nhdsWithin_of_eqOn fun eps heps ↦ hpair heps)) hrhs_lim

/-- Distributional Fourier pairing identity for the complex symmetric Gaussian kernel
associated to a real positive definite `m × m` matrix `A₀`: pairing the oscillatory inverse
quadratic kernel against `𝓕 φ` equals pairing `exp (-4 * π ^ 2 * I * ⟪ξ, A₀ ξ⟫)` against `φ`
for every Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)`. -/
theorem integral_complexGaussian_fourier_pairing {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    (hA₀ : A₀.PosDef) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
      ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
        ((A₀.det.sqrt)⁻¹ : ℝ) *
        Complex.exp (Complex.I * ((star x.ofLp ⬝ᵥ A₀⁻¹.mulVec x.ofLp : ℝ) : ℂ) / 4) *
        (𝓕 φ) x =
    ∫ ξ : EuclideanSpace ℝ (Fin m),
      Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
        ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ)) * φ ξ := by
  let A : Matrix (Fin m) (Fin m) ℂ := Complex.I • A₀.map Complex.ofReal
  have hA_sym : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    congr 1
    exact congrArg Complex.ofReal (congrFun (congrFun hA₀.isHermitian.isSymm.eq i) j)
  have hA_det : A.det ≠ 0 := by
    have hdet : A.det = Complex.I ^ m * (A₀.det : ℂ) := by
      dsimp only [A]
      rw [Matrix.det_smul, Fintype.card_fin,
        show A₀.map Complex.ofReal = Complex.ofRealHom.mapMatrix A₀ from rfl,
        ← RingHom.map_det, Complex.ofRealHom_eq_coe]
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero m I_ne_zero) (ofReal_ne_zero.mpr hA₀.det_pos.ne')
  have hA_re : (A.map Complex.re).PosSemidef := by
    have hmap : A.map Complex.re = 0 := by ext i j; simp [A]
    rw [hmap]; exact Matrix.PosSemidef.zero
  have hA_inv : A⁻¹ = (-Complex.I) • A₀⁻¹.map Complex.ofReal := by
    let N : Matrix (Fin m) (Fin m) ℂ := (-Complex.I) • A₀⁻¹.map Complex.ofReal
    have hmul : A * N = 1 := by
      have hreal : A₀.map Complex.ofReal * A₀⁻¹.map Complex.ofReal = 1 := by
        have h1 := Matrix.mul_nonsing_inv A₀ hA₀.det_pos.ne'.isUnit
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        rw [Matrix.one_apply]
        have hij := congrArg Complex.ofReal (congrFun (congrFun h1 i) j)
        simp only [Matrix.mul_apply, Matrix.one_apply] at hij
        simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hij
      calc A * N
          = (Complex.I * (-Complex.I)) • (A₀.map Complex.ofReal * A₀⁻¹.map Complex.ofReal) := by
            simp only [A, N, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; ring_nf
        _ = (1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
            rw [hreal, mul_neg, Complex.I_mul_I, neg_neg]
        _ = 1 := one_smul _ _
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * N) := by rw [hmul]
      _ = (A⁻¹ * A) * N := (Matrix.mul_assoc _ _ _).symm
      _ = N := by rw [Matrix.nonsing_inv_mul A hA_det.isUnit, Matrix.one_mul]
  have hdet_inv : (complexDetSqrt A)⁻¹ =
      Complex.exp (-Complex.I * Real.pi * m / 4) * ((A₀.det.sqrt)⁻¹ : ℝ) := by
    rw [complexDetSqrt_I_smul hA₀, mul_inv, ← Complex.exp_neg, Complex.ofReal_inv]
    congr 2; ring
  have hquad_A : ∀ ξ : EuclideanSpace ℝ (Fin m),
      ((fun i ↦ (ξ.ofLp i : ℂ)) ⬝ᵥ A.mulVec (fun i ↦ (ξ.ofLp i : ℂ))) =
        Complex.I * ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ) := fun ξ ↦ by
    simp only [A, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_inv : ∀ x : EuclideanSpace ℝ (Fin m),
      ((fun i ↦ (x.ofLp i : ℂ)) ⬝ᵥ A⁻¹.mulVec (fun i ↦ (x.ofLp i : ℂ))) =
        (-Complex.I) * ((star x.ofLp ⬝ᵥ A₀⁻¹.mulVec x.ofLp : ℝ) : ℂ) := fun x ↦ by
    rw [hA_inv]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hgen := integral_complexGaussian_fourier_pairing_general hA_sym hA_det hA_re φ
  simp_rw [hdet_inv, hquad_inv, hquad_A] at hgen
  refine Eq.trans ?_ (Eq.trans hgen ?_)
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [show -(-Complex.I * ((star x.ofLp ⬝ᵥ A₀⁻¹.mulVec x.ofLp : ℝ) : ℂ)) / 4 =
      Complex.I * ((star x.ofLp ⬝ᵥ A₀⁻¹.mulVec x.ofLp : ℝ) : ℂ) / 4 by ring]
    ring
  · refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [show -4 * (Real.pi : ℂ) ^ 2 *
        (Complex.I * ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ)) =
        -4 * Real.pi ^ 2 * Complex.I *
          ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ) by ring]

/-- Inverse Fourier transform of a complex quadratic Gaussian multiplier applied to `𝓕 φ`,
expressed as an explicit oscillatory Gaussian convolution for `φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)`
and `x : EuclideanSpace ℝ (Fin m)`. -/
theorem fourierInv_cexp_neg_four_pi_sq_I_mul_quadratic_mul_fourier {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} (hA₀ : A₀.PosDef)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
        ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ)) * (𝓕 φ) ξ) x =
    ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
      ((A₀.det.sqrt)⁻¹ : ℝ) *
      ∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ((star (x.ofLp - y.ofLp) ⬝ᵥ
          A₀⁻¹.mulVec (x.ofLp - y.ofLp) : ℝ) : ℂ) / 4) * φ y := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := φ.compSubConstCLM ℂ (-x)
  have hψ_apply : ∀ y : EuclideanSpace ℝ (Fin m), ψ y = φ (y + x) := fun y ↦ by
    simp [ψ, sub_neg_eq_add]
  have hFψ : ∀ ξ : EuclideanSpace ℝ (Fin m),
      (𝓕 ψ) ξ = Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (𝓕 φ) ξ := by
    intro ξ
    rw [SchwartzMap.fourier_coe, fourier_eq', SchwartzMap.fourier_coe, fourier_eq']
    simp_rw [hψ_apply, smul_eq_mul, ofReal_mul, ofReal_neg, ofReal_ofNat]
    have hshift := MeasureTheory.integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (-2 * (Real.pi : ℂ) * (⟪y, ξ⟫_ℝ : ℂ) * Complex.I) * φ (y + x)) (-x)
      (μ := volume)
    rw [← hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [neg_add_cancel_right, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hinner : ⟪z + -x, ξ⟫_ℝ = ⟪z, ξ⟫_ℝ - ⟪ξ, x⟫_ℝ := by
      rw [inner_add_left, inner_neg_left, real_inner_comm x ξ]; ring
    rw [hinner]; push_cast; ring
  let η : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := 𝓕 ψ
  have hFη_apply : ∀ z : EuclideanSpace ℝ (Fin m), (𝓕 η) z = φ (x - z) := by
    intro z
    have hff : (𝓕 (𝓕 ψ)) z = ψ (-z) := by
      have h1 : (𝓕 (𝓕 ψ)) z = (𝓕⁻ (𝓕 ψ)) (-z) := by
        rw [SchwartzMap.fourier_coe, fourier_eq', SchwartzMap.fourierInv_coe, fourierInv_eq']
        exact integral_congr_ae (.of_forall fun w ↦ by simp [inner_neg_right])
      rw [h1, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
      exact ψ.integrable.fourierInv_fourier_eq (𝓕 ψ).integrable ψ.continuous.continuousAt
    simpa [η, hψ_apply, sub_eq_add_neg, add_comm] using hff
  rw [fourierInv_eq']
  simp_rw [smul_eq_mul, ofReal_mul, ofReal_ofNat]
  calc (∫ v : EuclideanSpace ℝ (Fin m),
        Complex.exp (2 * Real.pi * (⟪v, x⟫_ℝ : ℂ) * Complex.I) *
          (Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
            ((star v.ofLp ⬝ᵥ A₀.mulVec v.ofLp : ℝ) : ℂ)) * (𝓕 φ) v))
      = ∫ ξ : EuclideanSpace ℝ (Fin m),
          Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
            ((star ξ.ofLp ⬝ᵥ A₀.mulVec ξ.ofLp : ℝ) : ℂ)) * η ξ := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hFψ, show (2 : ℂ) * Real.pi * (⟪ξ, x⟫_ℝ : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ) by ring]; ring
    _ = ∫ z : EuclideanSpace ℝ (Fin m),
          ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
            ((A₀.det.sqrt)⁻¹ : ℝ) *
            Complex.exp (Complex.I * ((star z.ofLp ⬝ᵥ A₀⁻¹.mulVec z.ofLp : ℝ) : ℂ) / 4) *
            (𝓕 η) z := (integral_complexGaussian_fourier_pairing hA₀ η).symm
    _ = ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
          ((A₀.det.sqrt)⁻¹ : ℝ) *
          ∫ z : EuclideanSpace ℝ (Fin m),
            Complex.exp (Complex.I * ((star z.ofLp ⬝ᵥ A₀⁻¹.mulVec z.ofLp : ℝ) : ℂ) / 4) *
              φ (x - z) := by
        simp_rw [mul_assoc (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) *
          Complex.exp (-Complex.I * Real.pi * m / 4) * ((A₀.det.sqrt)⁻¹ : ℝ)),
          MeasureTheory.integral_const_mul, hFη_apply]
    _ = ((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * Complex.exp (-Complex.I * Real.pi * m / 4) *
          ((A₀.det.sqrt)⁻¹ : ℝ) *
          ∫ y : EuclideanSpace ℝ (Fin m),
            Complex.exp (Complex.I * ((star (x.ofLp - y.ofLp) ⬝ᵥ
              A₀⁻¹.mulVec (x.ofLp - y.ofLp) : ℝ) : ℂ) / 4) * φ y := by
        congr 1
        have hshift2 := MeasureTheory.integral_sub_left_eq_self
          (fun y : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((star (x.ofLp - y.ofLp) ⬝ᵥ
              A₀⁻¹.mulVec (x.ofLp - y.ofLp) : ℝ) : ℂ) / 4) * φ y) volume x
        refine Eq.trans ?_ hshift2
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have hz : x.ofLp - (x - z).ofLp = z.ofLp := by
          rw [WithLp.ofLp_sub]; exact sub_sub_cancel x.ofLp z.ofLp
        dsimp only; rw [hz]

end MeasureTheory
