module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# General Fredholm Determinant Theory

This module develops a self-contained, measure-theoretic Fredholm determinant theory over `ℝ` and
`ℂ` on an arbitrary measurable space `(α, μ)`:

1. **Hadamard's inequality** (`norm_det_le_prod_sqrt_sum_sq_complex`, `abs_det_le_prod_sqrt_sum_sq`,
   and factored-weight corollaries) together with super-exponential summability of
   `|C|^k k^{k/2} / k!`.
2. **General measure-space Fredholm determinants** `measureFredholmDet` (real) and
   `measureFredholmDetC` (complex): Hadamard bounds, conjugation invariance, dominated convergence,
   and complex holomorphy (`differentiableOn_measureFredholmDetC`).
3. **Kernel powers, Newton--Girard recurrence, and Plemelj--Smithies formula**: under a small
   factorized bound `|K x y| ≤ w₁ x * w₂ y` with `∫ w₁ * w₂ < 1`, we prove the exact trace
   recurrence and `measureFredholmDet μ K = exp (-∑' m, Tr(K^{m+1}) / (m + 1))`.
4. **Step-kernel evaluation and general multiplicativity**: `(1 - A).det` via principal minors,
   `measureFredholmDet μ (twStepKer E M) = (1 - M * diag(μ(E))).det`, exact multiplicativity
   for step kernels, and dominated step-kernel approximation for general `kernelCompSub`.
## References
* Tom Claeys, Guilherme L. F. Silva, *Deformations of biorthogonal ensembles and universality*,
  arXiv:2411.15830 (2024) (CC BY 4.0). -/

public section
noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped Matrix

namespace ProbabilityTheory

/-! ### Part 1: Hadamard's inequality and super-exponential summability -/

/-- **Hadamard's inequality** for complex `n × n` matrices:
`‖M.det‖ ≤ ∏ i, √(∑ j, ‖M i j‖ ^ 2)`. -/
theorem norm_det_le_prod_sqrt_sum_sq_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, ‖M i j‖ ^ 2) := by
  let E := EuclideanSpace ℂ (Fin n)
  let e : OrthonormalBasis (Fin n) ℂ E := EuclideanSpace.basisFun (Fin n) ℂ
  let v : Fin n → E := fun i ↦ WithLp.toLp 2 (fun j ↦ M i j)
  have hdim : Module.finrank ℂ E = Fintype.card (Fin n) := by simp [E]
  let b : OrthonormalBasis (Fin n) ℂ E := InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k ↦ inner ℂ (e j) (b k)
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k i ↦ inner ℂ (b k) (v i)
  have hfac : Mᵀ = U * R := by
    ext j i
    rw [Matrix.transpose_apply, Matrix.mul_apply]
    have hterm : ∀ k : Fin n, U j k * R k i = inner ℂ (e j) (b k) * inner ℂ (b k) (v i) :=
      fun _ ↦ rfl
    simp_rw [hterm, b.sum_inner_mul_inner, ← e.repr_apply_apply]
    rfl
  have hU_mul : Uᴴ * U = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∀ j : Fin n, (Uᴴ) k j * U j l = inner ℂ (b k) (e j) * inner ℂ (e j) (b l) :=
      fun j ↦ by simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply,
        inner_conj_symm]
    simp_rw [h1, e.sum_inner_mul_inner]
    by_cases hkl : k = l
    · subst hkl; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    · simp [hkl, b.orthonormal.2 hkl]
  have hU_norm : ‖U.det‖ = 1 := by
    have h1 : ‖(Uᴴ * U).det‖ = 1 := by rw [hU_mul, Matrix.det_one, norm_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, ← sq] at h1
    nlinarith [norm_nonneg U.det]
  have hR_tri : R.BlockTriangular (fun x ↦ x) := fun k i hki ↦
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim v hki
  have hR_det : R.det = ∏ i : Fin n, inner ℂ (b i) (v i) :=
    Matrix.det_of_isUpperTriangular hR_tri
  have hnorm_eq : ‖M.det‖ = ∏ i : Fin n, ‖inner ℂ (b i) (v i)‖ := by
    rw [← Matrix.det_transpose, hfac, Matrix.det_mul, norm_mul, hU_norm, one_mul, hR_det, norm_prod]
  rw [hnorm_eq]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (b i) (v i)
  rw [b.orthonormal.1 i, one_mul] at hcs
  exact hcs.trans_eq (EuclideanSpace.norm_eq (𝕜 := ℂ) (v i))

/-- **Hadamard's inequality** for real `n × n` matrices: `|M.det| ≤ ∏ i, √(∑ j, M i j ^ 2)`. -/
theorem abs_det_le_prod_sqrt_sum_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, M i j ^ 2) := by
  have h := norm_det_le_prod_sqrt_sum_sq_complex (M.map Complex.ofReal)
  have hdet : ‖(M.map Complex.ofReal).det‖ = |M.det| := by
    have hm : M.map Complex.ofReal = Complex.ofRealHom.mapMatrix M := rfl
    rw [hm, ← RingHom.map_det Complex.ofRealHom M]; exact Complex.norm_real M.det
  rw [hdet] at h
  refine h.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.map_apply, Complex.norm_real, sq_abs]

/-- **Weighted Hadamard bound** for complex `n × n` matrices: if `‖M i j‖ ≤ a i * b j` with
`0 ≤ a i`, `0 ≤ b j`, then `‖M.det‖ ≤ n ^ (n / 2) * (∏ i, a i) * (∏ j, b j)`. -/
theorem norm_det_le_of_le_mul_complex {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hM : ∀ i j, ‖M i j‖ ≤ a i * b j) :
    ‖M.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (∏ i : Fin n, a i) * (∏ j : Fin n, b j) := by
  by_cases ha0 : ∃ i, a i = 0
  · obtain ⟨i₀, hi₀⟩ := ha0
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦
      norm_le_zero_iff.mp (by simpa [hi₀] using hM i₀ j), norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Finset.prod_nonneg fun i _ ↦ ha i)) (Finset.prod_nonneg fun j _ ↦ hb j)
  · by_cases hb0 : ∃ j, b j = 0
    · obtain ⟨j₀, hj₀⟩ := hb0
      rw [Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦
        norm_le_zero_iff.mp (by simpa [hj₀] using hM i j₀), norm_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Finset.prod_nonneg fun i _ ↦ ha i)) (Finset.prod_nonneg fun j _ ↦ hb j)
    · push Not at ha0 hb0
      have hapos : ∀ i, 0 < a i := fun i ↦ lt_of_le_of_ne (ha i) (Ne.symm (ha0 i))
      have hbpos : ∀ j, 0 < b j := fun j ↦ lt_of_le_of_ne (hb j) (Ne.symm (hb0 j))
      let N : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun i j ↦ ((a i : ℂ)⁻¹ * M i j * (b j : ℂ)⁻¹)
      have hMN : M = Matrix.diagonal (fun i ↦ (a i : ℂ)) * N *
          Matrix.diagonal (fun j ↦ (b j : ℂ)) := by
        ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, N, Matrix.of_apply]
        have ha' : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha0 i)
        have hb' : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 j)
        field_simp [ha', hb']
      have hdet : ‖M.det‖ = (∏ i : Fin n, a i) * ‖N.det‖ * (∏ j : Fin n, b j) := by
        rw [hMN, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
          norm_mul, norm_mul, norm_prod, norm_prod]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_
        · exact Finset.prod_congr rfl fun i _ ↦ abs_of_pos (hapos i)
        · exact Finset.prod_congr rfl fun j _ ↦ abs_of_pos (hbpos j)
      have hNle : ∀ i j, ‖N i j‖ ≤ 1 := fun i j ↦ by
        simp only [N, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hapos i), abs_of_pos (hbpos j)]
        rw [mul_comm (a i)⁻¹, mul_assoc, ← mul_inv]
        exact (mul_le_mul_of_nonneg_right (hM i j) (inv_nonneg.mpr (mul_nonneg (ha i) (hb j))))
          |>.trans_eq (mul_inv_cancel₀ (mul_ne_zero (ha0 i) (hb0 j)))
      have hNdet : ‖N.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
        calc ‖N.det‖ ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, ‖N i j‖ ^ 2) :=
              norm_det_le_prod_sqrt_sum_sq_complex N
          _ ≤ ∏ _i : Fin n, Real.sqrt (∑ _j : Fin n, (1 : ℝ) ^ 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦
                Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
                  sq_le_sq' (by linarith [norm_nonneg (N i j)]) (hNle i j))
          _ = (Real.sqrt (n : ℝ)) ^ n := by simp [Finset.sum_const, Finset.prod_const]
          _ = (n : ℝ) ^ ((n : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
              congr 1; ring
      rw [hdet]
      have hpa : 0 ≤ ∏ i : Fin n, a i := Finset.prod_nonneg fun i _ ↦ ha i
      have hpb : 0 ≤ ∏ j : Fin n, b j := Finset.prod_nonneg fun j _ ↦ hb j
      calc (∏ i, a i) * ‖N.det‖ * (∏ j, b j) = ‖N.det‖ * (∏ i, a i) * (∏ j, b j) := by ring
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (∏ i, a i) * (∏ j, b j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNdet hpa) hpb

/-- **Weighted Hadamard bound** for real `n × n` matrices: if `|M i j| ≤ a i * b j` with
`0 ≤ a i`, `0 ≤ b j`, then `|M.det| ≤ n ^ (n / 2) * (∏ i, a i) * (∏ j, b j)`. -/
theorem abs_det_le_of_le_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hM : ∀ i j, |M i j| ≤ a i * b j) :
    |M.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (∏ i : Fin n, a i) * (∏ j : Fin n, b j) := by
  have h := norm_det_le_of_le_mul_complex (M := M.map Complex.ofReal) ha hb fun i j ↦ by
    simpa [Matrix.map_apply, Complex.norm_real] using hM i j
  have hm : M.map Complex.ofReal = Complex.ofRealHom.mapMatrix M := rfl
  rw [hm, ← RingHom.map_det Complex.ofRealHom M] at h
  simpa [Complex.norm_real] using h

/-- Super-exponential summability of the Hadamard majorant `|C|^k * k^(k/2) / k!`. -/
theorem summable_pow_mul_rpow_div_factorial (C : ℝ) :
    Summable (fun k : ℕ ↦ |C| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) := by
  by_cases hC : C = 0
  · subst hC
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := by simpa using hk
      simp [zero_pow hk0]
  have hCpos : 0 < |C| := abs_pos.mpr hC
  let f : ℕ → ℝ := fun k ↦ |C| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)
  have hf_pos : ∀ k ≥ 1, 0 < f k := fun k hk ↦ by
    dsimp only [f]; have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  have hratio : ∀ k ≥ 1, f (k + 1) / f k ≤ |C| * Real.exp 1 / Real.sqrt (k + 1 : ℝ) := fun k hk ↦ by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_ratio : (((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) / ((k : ℝ) ^ ((k : ℝ) / 2)) =
        Real.sqrt (k + 1 : ℝ) * ((1 + (k : ℝ)⁻¹) ^ k) ^ ((1 : ℝ) / 2) := by
      have h1 : (((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) =
          Real.sqrt (k + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow, ← Real.rpow_add hk1_pos]; congr 1; ring
      have h2 : ((k + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((k : ℝ) / 2) =
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) :=
        (Real.div_rpow (Nat.cast_nonneg _) hk0.le ((k : ℝ) / 2)).symm
      have h3 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (k : ℝ)⁻¹ := by push_cast; field_simp [hk0.ne']
      rw [h1, mul_div_assoc, h2, h3, show (k : ℝ) / 2 = (k : ℝ) * (1 / 2) by ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hexp_le : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := by
      calc (1 + (k : ℝ)⁻¹) ^ k ≤ (Real.exp (k : ℝ)⁻¹) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)⁻¹]) k
        _ = Real.exp ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hk0.ne']
    have hsqrt_le : ((1 + (k : ℝ)⁻¹) ^ k) ^ ((1 : ℝ) / 2) ≤ Real.exp 1 :=
      (Real.rpow_le_rpow (by positivity) hexp_le (by norm_num)).trans
        (by rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num))
    have hcalc : f (k + 1) / f k =
        |C| * (((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / (k : ℝ) ^ ((k : ℝ) / 2)) /
          (k + 1 : ℝ) := by
      dsimp only [f]; rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast
      have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne2 : (k : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
      have hne3 : |C| ^ k ≠ 0 := pow_ne_zero k hCpos.ne'
      field_simp [hne1, hne2, hne3, hk1_pos.ne']
    rw [hcalc, hpow_ratio]
    have hsq : Real.sqrt (k + 1 : ℝ) / (k + 1 : ℝ) = 1 / Real.sqrt (k + 1 : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hmul : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt hk1_pos.le
      field_simp [hpos.ne', hk1_pos.ne']; linarith
    calc |C| * (Real.sqrt (k + 1 : ℝ) * ((1 + (k : ℝ)⁻¹) ^ k) ^ ((1 : ℝ) / 2)) / (k + 1 : ℝ)
        = |C| * ((1 + (k : ℝ)⁻¹) ^ k) ^ ((1 : ℝ) / 2) * (Real.sqrt (k + 1 : ℝ) / (k + 1 : ℝ)) := by
          ring
      _ = |C| * ((1 + (k : ℝ)⁻¹) ^ k) ^ ((1 : ℝ) / 2) / Real.sqrt (k + 1 : ℝ) := by rw [hsq]; ring
      _ ≤ |C| * Real.exp 1 / Real.sqrt (k + 1 : ℝ) := by gcongr
  have hlim : Tendsto (fun k : ℕ ↦ |C| * Real.exp 1 / Real.sqrt (k + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.sqrt (k + 1 : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (|C| * Real.exp 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  rw [Real.norm_of_nonneg (hf_pos (k + 1) (Nat.succ_pos k)).le,
    Real.norm_of_nonneg (hf_pos k hk1).le]
  have hfpos := hf_pos k hk1
  calc f (k + 1) = (f (k + 1) / f k) * f k := (div_mul_cancel₀ _ hfpos.ne').symm
    _ ≤ (1 / 2) * f k := mul_le_mul_of_nonneg_right ((hratio k hk1).trans (hN k hkN).le) hfpos.le

/-! ### Part 2: General measure-space Fredholm determinants (`ℝ` and `ℂ`) -/

section MeasureFredholm

variable {α : Type*} [MeasurableSpace α]

/-- The `k`-th Fredholm integral term of a real kernel `K` on `(α, μ)`. -/
def measureFredholmTerm (μ : Measure α) (K : α → α → ℝ) (k : ℕ) : ℝ :=
  ∫ x : Fin k → α, (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det ∂Measure.pi (fun _ ↦ μ)

/-- Definitional expansion of `ProbabilityTheory.measureFredholmTerm`. -/
theorem measureFredholmTerm_def (μ : Measure α) (K : α → α → ℝ) (k : ℕ) :
    measureFredholmTerm μ K k =
      ∫ x : Fin k → α, (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det ∂Measure.pi (fun _ ↦ μ) :=
  (rfl)

/-- The zeroth Fredholm term is `1`. -/
@[simp] theorem measureFredholmTerm_zero (μ : Measure α) (K : α → α → ℝ) :
    measureFredholmTerm μ K 0 = 1 := by
  rw [measureFredholmTerm_def]; simp [Matrix.det_isEmpty, Measure.real]

private lemma measurePreserving_funUnique_one (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) α) (Measure.pi (fun _ : Fin 1 ↦ μ)) μ := by
  refine ⟨(MeasurableEquiv.funUnique (Fin 1) α).measurable, ?_⟩
  have hemp : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simpa [hemp] using Measure.pi_map_eval (fun _ : Fin 1 ↦ μ) 0

/-- The first Fredholm term is the diagonal trace `∫ x, K x x ∂μ`. -/
theorem measureFredholmTerm_one (μ : Measure α) [SigmaFinite μ] (K : α → α → ℝ) :
    measureFredholmTerm μ K 1 = ∫ x : α, K x x ∂μ := by
  rw [measureFredholmTerm_def]
  have hdet : (fun x : Fin 1 → α ↦ (Matrix.of fun i j : Fin 1 ↦ K (x i) (x j)).det) = fun x ↦
      K (MeasurableEquiv.funUnique (Fin 1) α x) (MeasurableEquiv.funUnique (Fin 1) α x) :=
    funext fun x ↦ by simp [Matrix.det_unique]
  rw [hdet]; exact (measurePreserving_funUnique_one μ).integral_comp' (g := fun y ↦ K y y)

/-- The Fredholm determinant series `det(I - K) = ∑' k, (-1)^k / k! * measureFredholmTerm μ K k`. -/
def measureFredholmDet (μ : Measure α) (K : α → α → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ K k

/-- Definitional expansion of `ProbabilityTheory.measureFredholmDet`. -/
theorem measureFredholmDet_def (μ : Measure α) (K : α → α → ℝ) : measureFredholmDet μ K =
    ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ K k := (rfl)

private lemma measurable_det_kernel {R : Type*} [CommRing R] [MeasurableSpace R] [MeasurableAdd₂ R]
    [MeasurableMul₂ R] {K : α → α → R} (hKm : Measurable (Function.uncurry K)) (k : ℕ) :
    Measurable (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det) := by
  have hdet : (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : Fin k, Function.uncurry K (x (σ i), x i) := funext fun x ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdet]
  refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_mul _
  exact hKm.comp ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))

/-- The `k`-th Fredholm integral term of a complex kernel `K : α → α → ℂ` on `(α, μ)`. -/
def measureFredholmTermC (μ : Measure α) (K : α → α → ℂ) (k : ℕ) : ℂ :=
  ∫ x : Fin k → α, (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det ∂Measure.pi (fun _ ↦ μ)

/-- Definitional expansion of `ProbabilityTheory.measureFredholmTermC`. -/
theorem measureFredholmTermC_def (μ : Measure α) (K : α → α → ℂ) (k : ℕ) :
    measureFredholmTermC μ K k =
      ∫ x : Fin k → α, (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det ∂Measure.pi (fun _ ↦ μ) :=
  (rfl)

/-- The zeroth complex Fredholm term is `1`. -/
@[simp] theorem measureFredholmTermC_zero (μ : Measure α) (K : α → α → ℂ) :
    measureFredholmTermC μ K 0 = 1 := by
  rw [measureFredholmTermC_def]; simp [Matrix.det_isEmpty, Measure.real]

/-- The complex Fredholm determinant series `∑' k, (-1)^k / k! * measureFredholmTermC μ K k`. -/
def measureFredholmDetC (μ : Measure α) (K : α → α → ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k / (k.factorial : ℂ) * measureFredholmTermC μ K k

/-- Definitional expansion of `ProbabilityTheory.measureFredholmDetC`. -/
theorem measureFredholmDetC_def (μ : Measure α) (K : α → α → ℂ) : measureFredholmDetC μ K =
    ∑' k : ℕ, (-1 : ℂ) ^ k / (k.factorial : ℂ) * measureFredholmTermC μ K k := (rfl)

private lemma measureFredholmTermC_ofReal (μ : Measure α) (K : α → α → ℝ) (k : ℕ) :
    measureFredholmTermC μ (fun x y ↦ (K x y : ℂ)) k = (measureFredholmTerm μ K k : ℂ) := by
  rw [measureFredholmTermC_def, measureFredholmTerm_def]
  have hpt : (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ (K (x i) (x j) : ℂ)).det) =
      fun x ↦ (((Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det : ℝ) : ℂ) := funext fun x ↦ by
    have hmat : (Matrix.of fun i j : Fin k ↦ (K (x i) (x j) : ℂ)) =
        Complex.ofRealHom.mapMatrix (Matrix.of fun i j : Fin k ↦ K (x i) (x j)) := rfl
    rw [hmat, ← RingHom.map_det Complex.ofRealHom]; rfl
  rw [hpt]
  simpa using integral_ofReal (𝕜 := ℂ) (μ := Measure.pi (fun _ ↦ μ))
    (f := fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det)

/-- For a real kernel embedded into `ℂ`, `measureFredholmDetC` agrees with `measureFredholmDet`. -/
theorem measureFredholmDetC_ofReal (μ : Measure α) (K : α → α → ℝ) :
    measureFredholmDetC μ (fun x y ↦ (K x y : ℂ)) = (measureFredholmDet μ K : ℂ) := by
  rw [measureFredholmDetC_def, measureFredholmDet_def, Complex.ofReal_tsum]
  congr 1; funext k; rw [measureFredholmTermC_ofReal]; push_cast; rfl

/-- Complex Hadamard bound on `measureFredholmTermC`. -/
theorem norm_measureFredholmTermC_le {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℂ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, ‖K x y‖ ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (k : ℕ) :
    ‖measureFredholmTermC μ K k‖ ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ k := by
  rw [measureFredholmTermC_def]
  have hdom : Integrable
      (fun x : Fin k → α ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)))
      (Measure.pi (fun _ ↦ μ)) :=
    (Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y) (fun _ ↦ hint)).const_mul _
  have hpt : ∀ x : Fin k → α,
      ‖(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det‖ ≤
        (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)) := fun x ↦ by
    have h := norm_det_le_of_le_mul_complex (M := Matrix.of fun i j : Fin k ↦ K (x i) (x j))
      (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j)) (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j))
      (fun i j ↦ hK (x i) (x j))
    rw [mul_assoc, ← Finset.prod_mul_distrib] at h; exact h
  have hKint :=
    hdom.mono' (measurable_det_kernel hKm k).aestronglyMeasurable (Eventually.of_forall hpt)
  calc ‖∫ x : Fin k → α, (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det
          ∂Measure.pi (fun _ ↦ μ)‖
      ≤ ∫ x : Fin k → α, ‖(Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det‖
          ∂Measure.pi (fun _ ↦ μ) := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin k → α, (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i))
          ∂Measure.pi (fun _ ↦ μ) := integral_mono hKint.norm hdom hpt
    _ = (k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ k := by
        rw [integral_const_mul, integral_fintype_prod_eq_pow (f := fun y ↦ w₁ y * w₂ y)]; simp

/-- Hadamard bound for `measureFredholmTerm μ K k`. -/
theorem abs_measureFredholmTerm_le {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (k : ℕ) :
    |measureFredholmTerm μ K k| ≤
      (k : ℝ) ^ ((k : ℝ) / 2) * (∫ x, w₁ x * w₂ x ∂μ) ^ k := by
  have h := norm_measureFredholmTermC_le (K := fun x y ↦ (K x y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hKm) hw₁ hw₂
    (fun x y ↦ by simpa [Complex.norm_real] using hK x y) hint k
  rwa [measureFredholmTermC_ofReal, Complex.norm_real] at h

private lemma norm_fredholmSeriesTerm_le {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y) (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (k : ℕ) :
    ‖(-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ K k‖ ≤
      |∫ x, w₁ x * w₂ x ∂μ| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by
  set I := ∫ x, w₁ x * w₂ x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hI0]
  calc 1 / (k.factorial : ℝ) * |measureFredholmTerm μ K k|
      ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * I ^ k) :=
        mul_le_mul_of_nonneg_left (abs_measureFredholmTerm_le hKm hw₁ hw₂ hK hint k) (by positivity)
    _ = I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by ring

/-- Absolute summability of the Fredholm determinant series under a factorized integrable bound. -/
theorem summable_measureFredholmTerm {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y) (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ K k) :=
  Summable.of_norm_bounded (summable_pow_mul_rpow_div_factorial _)
    (norm_fredholmSeriesTerm_le hKm hw₁ hw₂ hK hint)

omit [MeasurableSpace α] in
/-- Pointwise similarity invariance of the `k × k` kernel determinant. -/
theorem det_conj_kernel {k : ℕ} (p : α → ℝ) (K : α → α → ℝ) (x : Fin k → α)
    (hp : ∀ i, p (x i) ≠ 0) :
    (Matrix.of fun i j : Fin k ↦ p (x i) * K (x i) (x j) * (p (x j))⁻¹).det =
      (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := by
  have heq : (Matrix.of fun i j : Fin k ↦ p (x i) * K (x i) (x j) * (p (x j))⁻¹) =
      Matrix.diagonal (fun i ↦ p (x i)) * (Matrix.of fun i j : Fin k ↦ K (x i) (x j)) *
        Matrix.diagonal (fun j ↦ (p (x j))⁻¹) := by
    ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_inv_distrib]
  have hne : ∏ i : Fin k, p (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i
  field_simp [hne]

/-- Conjugation invariance of `measureFredholmDet` under a nowhere-vanishing gauge `p`. -/
theorem measureFredholmDet_conj (μ : Measure α) {p : α → ℝ} (hp : ∀ x, p x ≠ 0)
    (K : α → α → ℝ) :
    measureFredholmDet μ (fun x y ↦ p x * K x y * (p y)⁻¹) = measureFredholmDet μ K := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  congr 1; funext x; exact det_conj_kernel p K x fun i ↦ hp (x i)

/-- Dominated convergence theorem for `measureFredholmDet`. -/
theorem tendsto_measureFredholmDet_of_dominated {μ : Measure α} [SigmaFinite μ]
    {K : ℕ → α → α → ℝ} {K₀ : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : ∀ n, Measurable (Function.uncurry (K n))) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ n x y, |K n x y| ≤ w₁ x * w₂ y) (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ)
    (hlim : ∀ x y, Tendsto (fun n ↦ K n x y) atTop (𝓝 (K₀ x y))) :
    Tendsto (fun n ↦ measureFredholmDet μ (K n)) atTop (𝓝 (measureFredholmDet μ K₀)) := by
  have hterm : ∀ k : ℕ, Tendsto (fun n ↦ measureFredholmTerm μ (K n) k) atTop
      (𝓝 (measureFredholmTerm μ K₀ k)) := fun k ↦ by
    rw [measureFredholmTerm_def]; simp_rw [measureFredholmTerm_def]
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin k → α ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)))
      (fun n ↦ (measurable_det_kernel (hKm n) k).aestronglyMeasurable)
      ((Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y)
        (fun _ ↦ hint)).const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        have h := abs_det_le_of_le_mul (M := Matrix.of fun i j : Fin k ↦ K n (x i) (x j))
          (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j)) (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j))
          (fun i j ↦ hK n (x i) (x j))
        rw [mul_assoc, ← Finset.prod_mul_distrib] at h; exact h)
      (Eventually.of_forall fun x ↦
        ((Continuous.matrix_det continuous_id).tendsto
          (Matrix.of fun i j : Fin k ↦ K₀ (x i) (x j))).comp
          (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hlim (x i) (x j)))
  simp_rw [measureFredholmDet_def]
  exact tendsto_tsum_of_dominated_convergence (summable_pow_mul_rpow_div_factorial _)
    (fun k ↦ (hterm k).const_mul _)
    (Eventually.of_forall fun n k ↦ norm_fredholmSeriesTerm_le (hKm n) hw₁ hw₂ (hK n) hint k)

/-- Complex holomorphy of `z ↦ measureFredholmDetC μ (K z)` on an open set `U ⊆ ℂ` when each
entry `z ↦ K z x y` is holomorphic on `U` and both `K` and `∂_z K` satisfy uniform factorized
integrable bounds on `U`. -/
theorem differentiableOn_measureFredholmDetC {μ : Measure α} [SigmaFinite μ]
    {K K' : ℂ → α → α → ℂ} {U : Set ℂ} (hU : IsOpen U) {w₁ w₂ : α → ℝ}
    (hKm : ∀ z ∈ U, Measurable (Function.uncurry (K z)))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ z ∈ U, ∀ x y, ‖K z x y‖ ≤ w₁ x * w₂ y)
    (hK' : ∀ z ∈ U, ∀ x y, ‖K' z x y‖ ≤ w₁ x * w₂ y)
    (hderiv : ∀ z ∈ U, ∀ x y, HasDerivAt (fun w ↦ K w x y) (K' z x y) z)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) :
    DifferentiableOn ℂ (fun z ↦ measureFredholmDetC μ (K z)) U := by
  set I := ∫ x, w₁ x * w₂ x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z ↦ measureFredholmTermC μ (K z) k) U := by
    intro k z₀ hz₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    have hdet_deriv : ∀ x : Fin k → α, ∀ z ∈ Metric.ball z₀ ε,
        HasDerivAt (fun w ↦ (Matrix.of fun i j : Fin k ↦ K w (x i) (x j)).det)
          (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, K z (x (σ j)) (x j)) *
              K' z (x (σ i)) (x i)) z := fun x z hz ↦ by
      have hfun : (fun w ↦ (Matrix.of fun i j : Fin k ↦ K w (x i) (x j)).det) =
          fun w ↦ ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin k, K w (x (σ i)) (x i) :=
        funext fun w ↦ by
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [hfun]
      exact HasDerivAt.fun_sum fun σ _ ↦
        (HasDerivAt.fun_finsetProd fun i _ ↦ hderiv z (hball hz) (x (σ i)) (x i)).const_mul _
    have hbound : ∀ x : Fin k → α, ∀ z ∈ Metric.ball z₀ ε,
        ‖∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, K z (x (σ j)) (x j)) *
              K' z (x (σ i)) (x i)‖ ≤
          (k.factorial : ℝ) * (k : ℝ) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)) := fun x z hz ↦ by
      have hzU := hball hz
      refine (norm_sum_le _ _).trans ?_
      calc ∑ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, K z (x (σ j)) (x j)) *
                K' z (x (σ i)) (x i)‖
          ≤ ∑ _σ : Equiv.Perm (Fin k), (k : ℝ) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)) := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [norm_mul, hsign, one_mul]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ i : Fin k, ‖(∏ j ∈ Finset.univ.erase i, K z (x (σ j)) (x j)) *
                    K' z (x (σ i)) (x i)‖
                ≤ ∑ _i : Fin k, ∏ j : Fin k, (w₁ (x j) * w₂ (x j)) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [norm_mul, norm_prod]
                  have h1 : ∏ j ∈ Finset.univ.erase i, ‖K z (x (σ j)) (x j)‖ ≤
                      ∏ j ∈ Finset.univ.erase i, (w₁ (x (σ j)) * w₂ (x j)) :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                      fun j _ ↦ hK z hzU (x (σ j)) (x j)
                  have hmul := mul_le_mul h1 (hK' z hzU (x (σ i)) (x i)) (norm_nonneg _)
                    (Finset.prod_nonneg fun j _ ↦ mul_nonneg (hw₁ _) (hw₂ _))
                  refine hmul.trans_eq ?_
                  rw [Finset.prod_erase_mul _ (fun j ↦ w₁ (x (σ j)) * w₂ (x j)) (Finset.mem_univ i),
                    Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                    Equiv.prod_comp σ (fun j ↦ w₁ (x j))]
              _ = (k : ℝ) * ∏ j : Fin k, (w₁ (x j) * w₂ (x j)) := by simp [Finset.sum_const]
        _ = (k.factorial : ℝ) * (k : ℝ) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)) := by
            simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, mul_assoc]
    have hK_int : ∀ z ∈ U, Integrable
        (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ K z (x i) (x j)).det)
        (Measure.pi (fun _ ↦ μ)) := fun z hz ↦
      ((Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y)
        (fun _ ↦ hint)).const_mul ((k : ℝ) ^ ((k : ℝ) / 2))).mono'
        (measurable_det_kernel (hKm z hz) k).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          have h := norm_det_le_of_le_mul_complex (M := Matrix.of fun i j : Fin k ↦ K z (x i) (x j))
            (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j)) (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j))
            (fun i j ↦ hK z hz (x i) (x j))
          rw [mul_assoc, ← Finset.prod_mul_distrib] at h; exact h)
    have hK'_meas : AEStronglyMeasurable
        (fun x : Fin k → α ↦ ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, K z₀ (x (σ j)) (x j)) *
            K' z₀ (x (σ i)) (x i))
        (Measure.pi (fun _ ↦ μ)) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h0 : Tendsto (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ) : ℂ))⁻¹) atTop (𝓝 0) :=
        ((Complex.continuous_ofReal.tendsto 0).comp hinv).congr fun m ↦ by simp
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((by simpa using tendsto_const_nhds.add h0 :
        Tendsto (fun m : ℕ ↦ z₀ + ((((m + 1 : ℕ) : ℝ) : ℂ))⁻¹) atTop (𝓝 z₀)).eventually
          (hU.mem_nhds hz₀))
      have hlim_pt : ∀ x : Fin k → α, Tendsto
          (fun m : ℕ ↦ ((((m + N₀ + 1 : ℕ) : ℝ) : ℂ) *
            ((Matrix.of fun i j : Fin k ↦
                K (z₀ + ((((m + N₀ + 1 : ℕ) : ℝ) : ℂ))⁻¹) (x i) (x j)).det -
              (Matrix.of fun i j : Fin k ↦ K z₀ (x i) (x j)).det)))
          atTop (𝓝 (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, K z₀ (x (σ j)) (x j)) *
              K' z₀ (x (σ i)) (x i))) := fun x ↦ by
        have hseq : Tendsto (fun m : ℕ ↦ ((((m + N₀ + 1 : ℕ) : ℝ) : ℂ))⁻¹) atTop (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨h0.comp (tendsto_add_atTop_nat N₀),
            Eventually.of_forall fun m ↦ inv_ne_zero (Complex.ofReal_ne_zero.mpr
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + N₀))))⟩
        refine ((hdet_deriv x z₀ (Metric.mem_ball_self hε)).tendsto_slope_zero.comp hseq).congr
          fun m ↦ by simp
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦
        (((hK_int _ (hN₀ (m + N₀) (Nat.le_add_left N₀ m))).aestronglyMeasurable.sub
          (hK_int _ hz₀).aestronglyMeasurable).const_mul _)) (Eventually.of_forall hlim_pt)
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hε) fun z hz ↦
        (hK_int z (hball hz)).aestronglyMeasurable)
      (hK_int z₀ hz₀) hK'_meas (Eventually.of_forall fun x z hz ↦ hbound x z hz)
      ((Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y) (fun _ ↦ hint)).const_mul
        ((k.factorial : ℝ) * (k : ℝ)))
      (Eventually.of_forall fun x z hz ↦ hdet_deriv x z hz)
    exact hhd.2.differentiableAt.differentiableWithinAt
  simp_rw [measureFredholmDetC_def]
  refine differentiableOn_tsum_of_summable_norm (summable_pow_mul_rpow_div_factorial I)
    (fun k ↦ (hterm_diff k).const_mul _) hU fun k z hz ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    abs_of_nonneg hI0]
  have hle := norm_measureFredholmTermC_le (hKm z hz) hw₁ hw₂ (hK z hz) hint k
  calc 1 / (k.factorial : ℝ) * ‖measureFredholmTermC μ (K z) k‖
      ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * I ^ k) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by ring

/-! ### Part 3: Kernel powers, Newton--Girard recurrence, and Plemelj--Smithies -/

/-- Integral kernel composition `(A * B)(x, y) = ∫ z, A x z * B z y ∂μ`. -/
def kernelMul (μ : Measure α) (A B : α → α → ℝ) (x y : α) : ℝ :=
  ∫ z : α, A x z * B z y ∂μ

/-- Definitional expansion of `ProbabilityTheory.kernelMul`. -/
theorem kernelMul_def (μ : Measure α) (A B : α → α → ℝ) (x y : α) :
    kernelMul μ A B x y = ∫ z : α, A x z * B z y ∂μ := (rfl)

/-- Iterated integral kernel `kernelPow μ K n = K^{n+1}` (`kernelPow μ K 0 = K`). -/
def kernelPow (μ : Measure α) (K : α → α → ℝ) : ℕ → α → α → ℝ
  | 0 => K
  | n + 1 => kernelMul μ (kernelPow μ K n) K

/-- The zeroth iterated kernel `kernelPow μ K 0` is `K`. -/
@[simp] theorem kernelPow_zero (μ : Measure α) (K : α → α → ℝ) : kernelPow μ K 0 = K := (rfl)

/-- Recursive step for `kernelPow μ K (n + 1)`. -/
theorem kernelPow_succ (μ : Measure α) (K : α → α → ℝ) (n : ℕ) :
    kernelPow μ K (n + 1) = kernelMul μ (kernelPow μ K n) K := (rfl)

/-- The trace of the `(n + 1)`-th power of `K`: `Tr(K^{n+1}) = ∫ x, K^{n+1}(x, x) ∂μ`. -/
def twKerTrPow₁ (μ : Measure α) (K : α → α → ℝ) (n : ℕ) : ℝ :=
  ∫ x : α, kernelPow μ K n x x ∂μ

/-- Definitional expansion of `ProbabilityTheory.twKerTrPow₁`. -/
theorem twKerTrPow_def₁ (μ : Measure α) (K : α → α → ℝ) (n : ℕ) :
    twKerTrPow₁ μ K n = ∫ x : α, kernelPow μ K n x x ∂μ := (rfl)

/-- Kernel composition corresponding to `I - C = (I - A)(I - B)`:
`C(x, y) = A(x, y) + B(x, y) - (A * B)(x, y)`. -/
def kernelCompSub (μ : Measure α) (A B : α → α → ℝ) (x y : α) : ℝ :=
  A x y + B x y - kernelMul μ A B x y

/-- Definitional expansion of `ProbabilityTheory.kernelCompSub`. -/
theorem kernelCompSub_def (μ : Measure α) (A B : α → α → ℝ) (x y : α) :
    kernelCompSub μ A B x y = A x y + B x y - kernelMul μ A B x y := (rfl)

private lemma measurable_kernelMul {μ : Measure α} [SigmaFinite μ]
    {A B : α → α → ℝ} (hAm : Measurable (Function.uncurry A))
    (hBm : Measurable (Function.uncurry B)) :
    Measurable (Function.uncurry (kernelMul μ A B)) :=
  (StronglyMeasurable.integral_prod_right
    (((hAm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hBm.comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable)).measurable

private lemma integrable_kernelMul_scaled {μ : Measure α}
    {A B : α → α → ℝ} {w₁ w₂ : α → ℝ} {cA cB : ℝ}
    (hAm : Measurable (Function.uncurry A)) (hBm : Measurable (Function.uncurry B))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x) (hcA : 0 ≤ cA) (_hcB : 0 ≤ cB)
    (hA : ∀ x y, |A x y| ≤ cA * (w₁ x * w₂ y)) (hB : ∀ x y, |B x y| ≤ cB * (w₁ x * w₂ y))
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (x y : α) :
    Integrable (fun z ↦ A x z * B z y) μ := by
  refine (hint.const_mul (cA * cB * w₁ x * w₂ y)).mono'
    (((hAm.comp (measurable_const.prodMk measurable_id)).mul
      (hBm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : 0 ≤ cA * (w₁ x * w₂ z) := mul_nonneg hcA (mul_nonneg (hw₁ x) (hw₂ z))
  exact (mul_le_mul (hA x z) (hB z y) (abs_nonneg _) h1).trans_eq (by ring)

private lemma abs_kernelMul_scaled {μ : Measure α}
    {A B : α → α → ℝ} {w₁ w₂ : α → ℝ} {cA cB : ℝ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hA : ∀ x y, |A x y| ≤ cA * (w₁ x * w₂ y)) (hB : ∀ x y, |B x y| ≤ cB * (w₁ x * w₂ y))
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (x y : α) :
    |kernelMul μ A B x y| ≤ ((∫ z, w₁ z * w₂ z ∂μ) * cA * cB) * (w₁ x * w₂ y) := by
  rw [kernelMul_def, ← Real.norm_eq_abs]
  have hcoef : 0 ≤ cA * cB * w₁ x * w₂ y :=
    mul_nonneg (mul_nonneg (mul_nonneg hcA hcB) (hw₁ x)) (hw₂ y)
  calc ‖∫ z, A x z * B z y ∂μ‖ ≤ ∫ z, ‖A x z * B z y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (cA * cB * w₁ x * w₂ y) * (w₁ z * w₂ z) ∂μ := by
        by_cases hi : Integrable (fun z ↦ ‖A x z * B z y‖) μ
        · refine integral_mono hi (hint.const_mul _) fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : 0 ≤ cA * (w₁ x * w₂ z) := mul_nonneg hcA (mul_nonneg (hw₁ x) (hw₂ z))
          exact (mul_le_mul (hA x z) (hB z y) (abs_nonneg _) h1).trans_eq (by ring)
        · rw [integral_undef hi]
          exact integral_nonneg fun z ↦ mul_nonneg hcoef (mul_nonneg (hw₁ z) (hw₂ z))
    _ = ((∫ z, w₁ z * w₂ z ∂μ) * cA * cB) * (w₁ x * w₂ y) := by rw [integral_const_mul]; ring

private lemma measurable_kernelPow {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} (hKm : Measurable (Function.uncurry K)) (n : ℕ) :
    Measurable (Function.uncurry (kernelPow μ K n)) := by
  induction n with
  | zero => exact hKm
  | succ m ih => exact measurable_kernelMul ih hKm

private lemma abs_kernelPow_scaled {μ : Measure α}
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ} {cK : ℝ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x) (hcK : 0 ≤ cK)
    (hK : ∀ x y, |K x y| ≤ cK * (w₁ x * w₂ y))
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (n : ℕ) (x y : α) :
    |kernelPow μ K n x y| ≤ (cK ^ (n + 1) * (∫ z, w₁ z * w₂ z ∂μ) ^ n) * (w₁ x * w₂ y) := by
  set I := ∫ z, w₁ z * w₂ z ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ mul_nonneg (hw₁ z) (hw₂ z)
  induction n generalizing x y with
  | zero => simp [hK x y]
  | succ m ih =>
    rw [kernelPow_succ]
    have h := abs_kernelMul_scaled hw₁ hw₂ (by positivity) hcK ih hK hint x y
    exact h.trans_eq (by rw [pow_succ (a := cK), pow_succ (a := I)]; ring)

private lemma abs_kernelTracePow_le {μ : Measure α} [SigmaFinite μ] {K : α → α → ℝ}
    {w₁ w₂ : α → ℝ} (hKm : Measurable (Function.uncurry K)) (hw₁ : ∀ x, 0 ≤ w₁ x)
    (hw₂ : ∀ x, 0 ≤ w₂ x) (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (n : ℕ) :
    |twKerTrPow₁ μ K n| ≤ (∫ z, w₁ z * w₂ z ∂μ) ^ (n + 1) := by
  rw [twKerTrPow_def₁, ← Real.norm_eq_abs]; set I := ∫ z, w₁ z * w₂ z ∂μ
  have hpt : ∀ x : α, ‖kernelPow μ K n x x‖ ≤ I ^ n * (w₁ x * w₂ x) := fun x ↦ by
    rw [Real.norm_eq_abs]
    have h := abs_kernelPow_scaled hw₁ hw₂ zero_le_one (fun a b ↦ by simpa using hK a b) hint n x x
    simpa using h
  have hint_diag := (hint.const_mul (I ^ n)).mono'
    ((measurable_kernelPow hKm n).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall hpt)
  calc ‖∫ x, kernelPow μ K n x x ∂μ‖ ≤ ∫ x, ‖kernelPow μ K n x x‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, I ^ n * (w₁ x * w₂ x) ∂μ := integral_mono hint_diag.norm (hint.const_mul _) hpt
    _ = I ^ (n + 1) := by rw [integral_const_mul, pow_succ]

/-- Open-chain auxiliary integral `Q(r, d)` for the Newton--Girard row-expansion recurrence. -/
private def openChainDet (μ : Measure α) (K : α → α → ℝ) (r d : ℕ) : ℝ :=
  ∫ x : Fin (d + 1) → α, (Matrix.of fun i j : Fin (d + 1) ↦
    if j = 0 then kernelPow μ K r (x i) (x 0) else K (x i) (x j)).det ∂Measure.pi (fun _ ↦ μ)

private lemma openChainDet_zero_right (μ : Measure α) [SigmaFinite μ] (K : α → α → ℝ) (r : ℕ) :
    openChainDet μ K r 0 = twKerTrPow₁ μ K r := by
  rw [openChainDet, twKerTrPow_def₁]
  have hdet : (fun x : Fin 1 → α ↦ (Matrix.of fun i j : Fin 1 ↦
      if j = 0 then kernelPow μ K r (x i) (x 0) else K (x i) (x j)).det) = fun x ↦
      kernelPow μ K r (MeasurableEquiv.funUnique (Fin 1) α x)
        (MeasurableEquiv.funUnique (Fin 1) α x) := funext fun x ↦ by simp [Matrix.det_unique]
  rw [hdet]
  exact (measurePreserving_funUnique_one μ).integral_comp' (g := fun y ↦ kernelPow μ K r y y)

private lemma openChainDet_zero_left (μ : Measure α) (K : α → α → ℝ) (d : ℕ) :
    openChainDet μ K 0 d = measureFredholmTerm μ K (d + 1) := by
  rw [openChainDet, measureFredholmTerm_def]
  congr 1; funext x; congr 1; ext i j; by_cases hj : j = 0 <;> simp [hj]

private lemma openChainDet_succ_right {μ : Measure α} [SigmaFinite μ] {K : α → α → ℝ}
    {w₁ w₂ : α → ℝ} (hKm : Measurable (Function.uncurry K)) (hw₁ : ∀ x, 0 ≤ w₁ x)
    (hw₂ : ∀ x, 0 ≤ w₂ x) (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (r d : ℕ) :
    openChainDet μ K r (d + 1) =
      twKerTrPow₁ μ K r * measureFredholmTerm μ K (d + 1) -
        ((d + 1 : ℕ) : ℝ) * openChainDet μ K (r + 1) d := by
  set I := ∫ z, w₁ z * w₂ z ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ mul_nonneg (hw₁ z) (hw₂ z)
  have hKr_bd : ∀ u v, |kernelPow μ K r u v| ≤ I ^ r * (w₁ u * w₂ v) := fun u v ↦ by
    have h := abs_kernelPow_scaled hw₁ hw₂ zero_le_one (fun a b ↦ by simpa using hK a b) hint r u v
    simpa using h
  have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 2) ↦ μ) 0).symm
  rw [openChainDet, ← hmp0.integral_comp']
  let M : α → (Fin (d + 1) → α) → Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := fun x₀ y ↦
    Matrix.of fun i j : Fin (d + 2) ↦
      if j = 0 then kernelPow μ K r (Fin.cons (α := fun _ ↦ α) x₀ y i) x₀
      else K (Fin.cons (α := fun _ ↦ α) x₀ y i) (Fin.cons (α := fun _ ↦ α) x₀ y j)
  have hcons : ∀ p : α × (Fin (d + 1) → α),
      (Matrix.of fun i j : Fin (d + 2) ↦
        if j = 0 then kernelPow μ K r ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm p i)
          ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm p 0)
        else K ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm p i)
          ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm p j)) = M p.1 p.2 := fun p ↦ by
    ext i j
    simp only [M, Matrix.of_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero, Fin.cons_zero, cast_eq]
  simp_rw [hcons]
  have hexp : ∀ p : α × (Fin (d + 1) → α),
      (M p.1 p.2).det =
        kernelPow μ K r p.1 p.1 * (Matrix.of fun i j : Fin (d + 1) ↦ K (p.2 i) (p.2 j)).det +
        ∑ j : Fin (d + 1), (-1 : ℝ) ^ ((j.succ : ℕ)) *
          (K p.1 (p.2 j) * ((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det) := fun p ↦ by
    rw [Matrix.det_succ_row_zero (M p.1 p.2), Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, M, Matrix.of_apply, Fin.cons_zero, ↓reduceIte]
      congr 2
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte,
        Fin.cons_succ, mul_assoc]
  simp_rw [hexp]
  have hdom_prod : Integrable (fun p : α × (Fin (d + 1) → α) ↦
      (w₁ p.1 * w₂ p.1) * ∏ i : Fin (d + 1), (w₁ (p.2 i) * w₂ (p.2 i)))
      (μ.prod (Measure.pi fun _ ↦ μ)) :=
    hint.mul_prod (Integrable.fintype_prod (f := fun _ : Fin (d + 1) ↦ fun y ↦ w₁ y * w₂ y)
      (fun _ ↦ hint))
  have hIr0 : 0 ≤ I ^ r := pow_nonneg hI0 r
  have hint0 : Integrable (fun p : α × (Fin (d + 1) → α) ↦
      kernelPow μ K r p.1 p.1 * (Matrix.of fun i j : Fin (d + 1) ↦ K (p.2 i) (p.2 j)).det)
      (μ.prod (Measure.pi fun _ ↦ μ)) := by
    refine (hdom_prod.const_mul (I ^ r * ((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2))).mono'
      ((((measurable_kernelPow hKm r).comp (measurable_fst.prodMk measurable_fst)).mul
        ((measurable_det_kernel hKm (d + 1)).comp measurable_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 := abs_det_le_of_le_mul (M := Matrix.of fun i j : Fin (d + 1) ↦ K (p.2 i) (p.2 j))
      (a := fun i ↦ w₁ (p.2 i)) (b := fun j ↦ w₂ (p.2 j)) (fun i ↦ hw₁ _) (fun j ↦ hw₂ _)
      (fun i j ↦ hK _ _)
    rw [mul_assoc, ← Finset.prod_mul_distrib] at h2
    have hbd1 : 0 ≤ I ^ r * (w₁ p.1 * w₂ p.1) := mul_nonneg hIr0 (mul_nonneg (hw₁ _) (hw₂ _))
    exact (mul_le_mul (hKr_bd p.1 p.1) h2 (abs_nonneg _) hbd1).trans_eq (by ring)
  have hint_j : ∀ j : Fin (d + 1), Integrable (fun p : α × (Fin (d + 1) → α) ↦
      (-1 : ℝ) ^ ((j.succ : ℕ)) *
        (K p.1 (p.2 j) * ((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det))
      (μ.prod (Measure.pi fun _ ↦ μ)) := fun j ↦ by
    have hmSub : Measurable (fun p : α × (Fin (d + 1) → α) ↦
        ((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det) := by
      have hdet : (fun p : α × (Fin (d + 1) → α) ↦
          ((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det) =
          fun p ↦ ∑ σ : Equiv.Perm (Fin (d + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin (d + 1), (M p.1 p.2) (Fin.succ (σ i)) (j.succ.succAbove i) :=
        funext fun p ↦ by
          rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [hdet]
      refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_mul _
      simp only [M, Matrix.of_apply, Fin.cons_succ]
      by_cases hi : j.succ.succAbove i = 0
      · simp only [hi, ↓reduceIte]
        change Measurable (fun p : α × (Fin (d + 1) → α) ↦
          Function.uncurry (kernelPow μ K r) (p.2 (σ i), p.1))
        exact (measurable_kernelPow hKm r).comp
          (((measurable_pi_apply (σ i)).comp measurable_snd).prodMk measurable_fst)
      · simp only [hi, ↓reduceIte]
        rcases Fin.eq_zero_or_eq_succ (j.succ.succAbove i) with h0 | ⟨k, hk⟩
        · exact absurd h0 hi
        · simp only [hk, Fin.cons_succ]
          change Measurable (fun p : α × (Fin (d + 1) → α) ↦
            Function.uncurry K (p.2 (σ i), p.2 k))
          exact hKm.comp (((measurable_pi_apply (σ i)).comp measurable_snd).prodMk
            ((measurable_pi_apply k).comp measurable_snd))
    refine (hdom_prod.const_mul (I ^ r * ((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2))).mono'
      (((hKm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).mul
        hmSub).const_mul _).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
    let bcol : Fin (d + 1) → ℝ := fun c ↦
      Fin.cases (I ^ r * w₂ p.1) (fun c' ↦ w₂ (p.2 (j.succAbove c'))) c
    have hsub_bd : |((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det| ≤
        ((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (∏ i : Fin (d + 1), w₁ (p.2 i)) *
          (I ^ r * w₂ p.1 * ∏ c : Fin d, w₂ (p.2 (j.succAbove c))) := by
      have h := abs_det_le_of_le_mul (M := (M p.1 p.2).submatrix Fin.succ j.succ.succAbove)
        (a := fun i ↦ w₁ (p.2 i)) (b := bcol) (fun i ↦ hw₁ _)
        (fun c ↦ Fin.cases (mul_nonneg hIr0 (hw₂ p.1)) (fun _ ↦ hw₂ _) c)
        (fun a c ↦ Fin.cases (by
          simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero, M, Matrix.of_apply,
            ↓reduceIte, Fin.cons_succ, bcol, Fin.cases_zero]
          linarith [hKr_bd (p.2 a) p.1]) (fun c' ↦ by
          simp only [Matrix.submatrix_apply, Fin.succ_succAbove_succ, M, Matrix.of_apply,
            Fin.succ_ne_zero, ↓reduceIte, Fin.cons_succ, bcol, Fin.cases_succ]
          exact hK _ _) c)
      refine h.trans_eq ?_; congr 1; rw [Fin.prod_univ_succ]; simp [bcol]
    have hmul := mul_le_mul (hK p.1 (p.2 j)) hsub_bd (abs_nonneg _)
      (mul_nonneg (hw₁ p.1) (hw₂ (p.2 j)))
    refine hmul.trans_eq ?_
    have hprod_j : w₂ (p.2 j) * ∏ c : Fin d, w₂ (p.2 (j.succAbove c)) =
        ∏ i : Fin (d + 1), w₂ (p.2 i) := (Fin.prod_univ_succAbove (fun i ↦ w₂ (p.2 i)) j).symm
    rw [Finset.prod_mul_distrib]
    calc w₁ p.1 * w₂ (p.2 j) * (((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
            (∏ i, w₁ (p.2 i)) * (I ^ r * w₂ p.1 * ∏ c, w₂ (p.2 (j.succAbove c))))
        = I ^ r * ((d + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
            ((w₁ p.1 * w₂ p.1) * ((∏ i, w₁ (p.2 i)) *
              (w₂ (p.2 j) * ∏ c, w₂ (p.2 (j.succAbove c))))) := by ring
      _ = _ := by rw [hprod_j]
  rw [integral_add hint0 (integrable_finsetSum _ fun j _ ↦ hint_j j),
    integral_finsetSum _ fun j _ ↦ hint_j j]
  have hfirst : ∫ p : α × (Fin (d + 1) → α),
      kernelPow μ K r p.1 p.1 * (Matrix.of fun i j : Fin (d + 1) ↦ K (p.2 i) (p.2 j)).det
      ∂μ.prod (Measure.pi fun _ ↦ μ) =
      twKerTrPow₁ μ K r * measureFredholmTerm μ K (d + 1) :=
    integral_prod_mul (fun a ↦ kernelPow μ K r a a)
      (fun y : Fin (d + 1) → α ↦ (Matrix.of fun i j : Fin (d + 1) ↦ K (y i) (y j)).det)
  have hterm_j : ∀ j : Fin (d + 1), ∫ p : α × (Fin (d + 1) → α),
      (-1 : ℝ) ^ ((j.succ : ℕ)) *
        (K p.1 (p.2 j) * ((M p.1 p.2).submatrix Fin.succ j.succ.succAbove).det)
      ∂μ.prod (Measure.pi fun _ ↦ μ) = -openChainDet μ K (r + 1) d := fun j ↦ by
    rw [integral_const_mul, integral_prod_symm _
      (((hint_j j).const_mul ((-1 : ℝ) ^ (j.succ : ℕ))).congr (Eventually.of_forall fun p ↦ by
        dsimp only
        rw [← mul_assoc, ← pow_add, show (j.succ : ℕ) + (j.succ : ℕ) = 2 * (j.succ : ℕ) by omega,
          pow_mul]; norm_num))]
    let σ : Equiv.Perm (Fin (d + 1)) := (Fin.cycleRange j)⁻¹
    let consJ : Fin (d + 1) → Fin (d + 1) := Fin.cons (α := fun _ ↦ Fin (d + 1)) j j.succAbove
    have hσ_eq : ∀ a : Fin (d + 1), σ a = consJ a := fun a ↦ by
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · simp [σ, consJ, Fin.cycleRange_symm_zero]
      · simp [σ, consJ, Fin.cycleRange_symm_succ]
    have hσ_sign : (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ (j : ℕ) := by simp [σ, Fin.sign_cycleRange]
    have hinner : ∀ y : Fin (d + 1) → α,
        ∫ x₀ : α, K x₀ (y j) * ((M x₀ y).submatrix Fin.succ j.succ.succAbove).det ∂μ =
        (-1 : ℝ) ^ (j : ℕ) *
          (Matrix.of fun a b : Fin (d + 1) ↦
            if b = 0 then kernelPow μ K (r + 1) (y (consJ a)) (y j)
            else K (y (consJ a)) (y (consJ b))).det := by
      intro y
      let N : α → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun x₀ ↦
        Matrix.of fun a b : Fin (d + 1) ↦
          if b = 0 then kernelPow μ K r (y (consJ a)) x₀ * K x₀ (y j)
          else K (y (consJ a)) (y (consJ b))
      have hdet_eq : ∀ x₀ : α,
          K x₀ (y j) * ((M x₀ y).submatrix Fin.succ j.succ.succAbove).det =
          (-1 : ℝ) ^ (j : ℕ) * (N x₀).det := fun x₀ ↦ by
        have hsub_eq : ((M x₀ y).submatrix Fin.succ j.succ.succAbove).submatrix σ id =
            Matrix.of fun a b : Fin (d + 1) ↦
              if b = 0 then kernelPow μ K r (y (consJ a)) x₀
              else K (y (consJ a)) (y (consJ b)) := by
          ext a b
          refine Fin.cases ?_ (fun b' ↦ ?_) b
          · simp [Matrix.submatrix_apply, hσ_eq, M]
          · simp [Matrix.submatrix_apply, hσ_eq, Fin.succ_succAbove_succ, M, consJ,
              Fin.succ_ne_zero]
        have hdet_perm : ((M x₀ y).submatrix Fin.succ j.succ.succAbove).det =
            (-1 : ℝ) ^ (j : ℕ) *
              (((M x₀ y).submatrix Fin.succ j.succ.succAbove).submatrix σ id).det := by
          rw [Matrix.det_permute, hσ_sign]
          have hsq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
            rw [← pow_add, show (j : ℕ) + (j : ℕ) = 2 * (j : ℕ) by omega, pow_mul]; norm_num
          linear_combination -(((M x₀ y).submatrix Fin.succ j.succ.succAbove).det) * hsq
        rw [hdet_perm, hsub_eq]
        have hcol0 : N x₀ =
            (Matrix.of fun a b : Fin (d + 1) ↦
              if b = 0 then kernelPow μ K r (y (consJ a)) x₀
              else K (y (consJ a)) (y (consJ b))) *
            Matrix.diagonal (fun b : Fin (d + 1) ↦ if b = 0 then K x₀ (y j) else 1) := by
          ext a b; simp only [N, Matrix.mul_diagonal, Matrix.of_apply]; split_ifs <;> ring
        rw [hcol0, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero, Finset.prod_const_one, mul_one]; ring
      simp_rw [hdet_eq, integral_const_mul]; congr 1
      let Cmat : Fin (d + 1) → Matrix (Fin d) (Fin d) ℝ := fun a ↦
        Matrix.of fun u v : Fin d ↦ K (y (consJ (a.succAbove u))) (y (j.succAbove v))
      have hexp0 : ∀ x₀ : α, (N x₀).det =
          ∑ a : Fin (d + 1), (-1 : ℝ) ^ (a : ℕ) *
            (kernelPow μ K r (y (consJ a)) x₀ * K x₀ (y j)) * (Cmat a).det := fun x₀ ↦ by
        rw [Matrix.det_succ_column_zero (N x₀)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsub : (N x₀).submatrix a.succAbove Fin.succ = Cmat a := by
          ext u v; simp [N, Cmat, consJ, Matrix.submatrix_apply, Fin.succ_ne_zero]
        rw [hsub]; simp only [N, Matrix.of_apply, ↓reduceIte, mul_assoc]
      simp_rw [hexp0]
      have hint_a : ∀ a : Fin (d + 1), Integrable (fun x₀ : α ↦
          (-1 : ℝ) ^ (a : ℕ) *
            (kernelPow μ K r (y (consJ a)) x₀ * K x₀ (y j)) * (Cmat a).det) μ := fun a ↦
        ((integrable_kernelMul_scaled (measurable_kernelPow hKm r) hKm hw₁ hw₂
          hIr0 zero_le_one hKr_bd (fun u v ↦ by simpa using hK u v) hint
          (y (consJ a)) (y j)).const_mul _).mul_const _
      rw [integral_finsetSum _ fun a _ ↦ hint_a a, Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
      have hsub2 : (Matrix.of fun a' b' : Fin (d + 1) ↦
            if b' = 0 then kernelPow μ K (r + 1) (y (consJ a')) (y j)
            else K (y (consJ a')) (y (consJ b'))).submatrix a.succAbove Fin.succ = Cmat a := by
        ext u v; simp [Cmat, consJ, Matrix.submatrix_apply, Fin.succ_ne_zero]
      rw [hsub2]; simp only [Matrix.of_apply, ↓reduceIte, kernelPow_succ, kernelMul_def]
    simp_rw [hinner, integral_const_mul]
    have hsign_tot : (-1 : ℝ) ^ (j.succ : ℕ) * (-1 : ℝ) ^ (j : ℕ) = -1 := by
      rw [Fin.val_succ, pow_succ, mul_comm ((-1 : ℝ) ^ (j : ℕ)) (-1), mul_assoc, ← pow_add,
        show (j : ℕ) + (j : ℕ) = 2 * (j : ℕ) by omega, pow_mul]; norm_num
    rw [← mul_assoc, hsign_tot, neg_one_mul]; congr 1
    have hmpσ := measurePreserving_piCongrLeft (fun _ : Fin (d + 1) ↦ μ) σ.symm
    conv_rhs => rw [openChainDet, ← hmpσ.integral_comp']
    congr 1; funext y; congr 1; ext a b
    have hσ_app : ∀ c : Fin (d + 1),
        MeasurableEquiv.piCongrLeft (fun _ ↦ α) σ.symm y c = y (consJ c) := fun c ↦ by
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, hσ_eq]
    simp only [Matrix.of_apply, hσ_app, consJ, Fin.cons_zero]
  rw [hfirst]; simp_rw [hterm_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Newton--Girard Fredholm trace recurrence**:
`(k + 1) * c_{k+1} = -∑_{m=0}^k Tr(K^{m+1}) * c_{k - m}`. -/
theorem measureFredholmTerm_newton_rec {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) * measureFredholmTerm μ K (k + 1)) =
      -∑ m ∈ Finset.range (k + 1),
        twKerTrPow₁ μ K m *
          ((-1 : ℝ) ^ (k - m) / (((k - m).factorial : ℕ) : ℝ) *
            measureFredholmTerm μ K (k - m)) := by
  have hunroll : ∀ d r : ℕ,
      openChainDet μ K r d = ∑ m ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ m * ((d.factorial : ℝ) / (((d - m).factorial : ℕ) : ℝ)) *
          twKerTrPow₁ μ K (r + m) * measureFredholmTerm μ K (d - m) := by
    intro d
    induction d with
    | zero => intro r; rw [openChainDet_zero_right]; simp
    | succ d ih =>
      intro r
      rw [openChainDet_succ_right hKm hw₁ hw₂ hK hint r d, ih (r + 1)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [add_zero, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hne1 : (((d + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      rw [div_self (mul_ne_zero hne1 hne), one_mul, sub_eq_add_neg, add_comm, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show r + (m + 1) = (r + 1) + m by omega, Nat.succ_sub_succ, pow_succ]; ring
  have hD := hunroll k 0
  rw [openChainDet_zero_left] at hD; simp only [zero_add] at hD
  have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne_k1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [hfac, hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (k - m)) := by
    have hsplit : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ (k - m) * (-1 : ℝ) ^ m) := by
      rw [← pow_add, Nat.sub_add_cancel hmle, pow_succ]; ring
    rw [hsplit]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, show m + m = 2 * m by omega, pow_mul]; norm_num
    linear_combination -((-1 : ℝ) ^ (k - m)) * hsq
  have hfac_km : (((k - m).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
  field_simp [hne_k, hne_k1, hfac_km]
  linear_combination (twKerTrPow₁ μ K m * measureFredholmTerm μ K (k - m)) * hpow

/-- **Plemelj--Smithies trace-logarithm formula**: if `|K x y| ≤ w₁ x * w₂ y` with
`∫ x, w₁ x * w₂ x ∂μ < 1`, then
`measureFredholmDet μ K = Real.exp (-∑' m, twKerTrPow₁ μ K m / (m + 1))`. -/
theorem measureFredholmDet_eq_exp_neg_tsum_trace {μ : Measure α} [SigmaFinite μ]
    {K : α → α → ℝ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, |K x y| ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ)
    (hsmall : ∫ x, w₁ x * w₂ x ∂μ < 1) :
    measureFredholmDet μ K =
      Real.exp (-∑' m : ℕ, twKerTrPow₁ μ K m / ((m + 1 : ℕ) : ℝ)) := by
  set I := ∫ x, w₁ x * w₂ x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  obtain ⟨r, hr1, hrI⟩ : ∃ r : ℝ, 1 < r ∧ r * I < 1 := by
    by_cases hI : I = 0
    · exact ⟨2, by norm_num, by simp [hI]⟩
    · have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hI)
      refine ⟨(1 + I⁻¹) / 2, by linarith [(one_lt_inv₀ hIpos).mpr hsmall], ?_⟩
      calc (1 + I⁻¹) / 2 * I = (I + 1) / 2 := by field_simp [hIpos.ne']
        _ < 1 := by linarith
  let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ K k
  let t : ℕ → ℝ := fun m ↦ twKerTrPow₁ μ K m
  let f : ℝ → ℝ := fun z ↦ ∑' k : ℕ, c k * z ^ k
  let g : ℝ → ℝ := fun z ↦ -∑' m : ℕ, t m / ((m + 1 : ℕ) : ℝ) * z ^ (m + 1)
  have hc_bd : ∀ k : ℕ, |c k| ≤ I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := fun k ↦ by
    dsimp only [c]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have h := abs_measureFredholmTerm_le hKm hw₁ hw₂ hK hint k
    calc 1 / (k.factorial : ℝ) * |measureFredholmTerm μ K k|
        ≤ 1 / (k.factorial : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2) * I ^ k) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have ht_bd : ∀ m : ℕ, |t m| ≤ I ^ (m + 1) := fun m ↦
    abs_kernelTracePow_le hKm hw₁ hw₂ hK hint m
  have hsum_c' : Summable (fun k : ℕ ↦
      ((k : ℝ) * (I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * r ^ k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (summable_pow_mul_rpow_div_factorial (2 * r * I))
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * r * I), mul_pow, mul_pow]
    have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hbase : 0 ≤ r ^ k * I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by positivity
    calc (k : ℝ) * (I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * r ^ k
        = (k : ℝ) * (r ^ k * I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) := by ring
      _ ≤ 2 ^ k * (r ^ k * I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hk2 hbase
      _ = 2 ^ k * r ^ k * I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by ring
  have hsum_t' : Summable (fun m : ℕ ↦ I ^ (m + 1) * r ^ m) := by
    refine ((summable_geometric_of_lt_one (by positivity) hrI).mul_left I).congr fun m ↦ ?_
    rw [mul_pow, pow_succ]; ring
  have hterm_c'_bd : ∀ k : ℕ, ∀ y ∈ Ioo (-r) r,
      ‖c k * ((k : ℝ) * y ^ (k - 1))‖ ≤
        (k : ℝ) * (I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * r ^ k := fun k y hy ↦ by
    rcases k with _ | k'
    · simp
    · rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul (c (k' + 1)),
        abs_mul (((k' + 1 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (a := ((k' + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)]
      have hr_le : r ^ k' ≤ r ^ (k' + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) k']
      have hpow : |y| ^ k' ≤ r ^ (k' + 1) :=
        (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr ⟨hy.1, hy.2⟩).le k').trans hr_le
      calc |c (k' + 1)| * (((k' + 1 : ℕ) : ℝ) * |y| ^ k')
          ≤ (I ^ (k' + 1) * ((k' + 1 : ℕ) : ℝ) ^ (((k' + 1 : ℕ) : ℝ) / 2) /
              (((k' + 1).factorial : ℕ) : ℝ)) * (((k' + 1 : ℕ) : ℝ) * r ^ (k' + 1)) :=
            mul_le_mul (hc_bd (k' + 1))
              (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity) (by positivity)
        _ = _ := by ring
  have hf_deriv : ∀ z ∈ Ioo (-r) r,
      HasDerivAt f (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * c (k + 1) * z ^ k) z := fun z hz ↦ by
    have h1 := hasDerivAt_tsum_of_isPreconnected hsum_c' isOpen_Ioo isPreconnected_Ioo
      (g := fun k y ↦ c k * y ^ k) (g' := fun k y ↦ c k * ((k : ℝ) * y ^ (k - 1)))
      (fun k y _ ↦ by
        rcases k with _ | k'
        · simp [hasDerivAt_const]
        · simpa [Nat.add_sub_cancel] using ((hasDerivAt_pow (k' + 1) y).const_mul (c (k' + 1))))
      hterm_c'_bd (y₀ := 0) ⟨by linarith, by linarith⟩
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        have hk0 : k ≠ 0 := by simpa using hk
        simp only [zero_pow hk0, mul_zero]) hz
    refine h1.congr_deriv ?_
    rw [(Summable.of_norm_bounded hsum_c' fun k ↦ hterm_c'_bd k z hz).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    congr 1; funext k; rw [Nat.add_sub_cancel]; ring
  have hg_deriv : ∀ z ∈ Ioo (-r) r, HasDerivAt g (-∑' m : ℕ, t m * z ^ m) z := fun z hz ↦
    (hasDerivAt_tsum_of_isPreconnected hsum_t' isOpen_Ioo isPreconnected_Ioo
      (g := fun m y ↦ t m / ((m + 1 : ℕ) : ℝ) * y ^ (m + 1)) (g' := fun m y ↦ t m * y ^ m)
      (fun m y _ ↦ by
        refine ((hasDerivAt_pow (m + 1) y).const_mul (t m / ((m + 1 : ℕ) : ℝ))).congr_deriv ?_
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [Nat.add_sub_cancel]; field_simp [hne])
      (fun m y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (ht_bd m)
          (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr ⟨hy.1, hy.2⟩).le m)
          (pow_nonneg (abs_nonneg y) m) (pow_nonneg hI0 (m + 1)))
      (y₀ := 0) ⟨by linarith, by linarith⟩ (by simp [summable_zero]) hz).neg
  have hode : ∀ z ∈ Ioo (-r) r, HasDerivAt (fun y ↦ f y * Real.exp (-g y)) 0 z := fun z hz ↦ by
    refine ((hf_deriv z hz).mul ((hg_deriv z hz).neg.exp)).congr_deriv ?_
    have hcauchy : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * c (k + 1) * z ^ k =
        -(∑' m : ℕ, t m * z ^ m) * f z := by
      have hzr : |z| ≤ r := (abs_lt.mpr ⟨hz.1, hz.2⟩).le
      have hst : Summable (fun m : ℕ ↦ ‖t m * z ^ m‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul (ht_bd m) (pow_le_pow_left₀ (abs_nonneg z) hzr m)
            (pow_nonneg (abs_nonneg z) m) (pow_nonneg hI0 (m + 1))) hsum_t'
      have hsc : Summable (fun k : ℕ ↦ ‖c k * z ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          calc |c k| * |z| ^ k ≤ (I ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ)) * r ^ k :=
                mul_le_mul (hc_bd k) (pow_le_pow_left₀ (abs_nonneg z) hzr k)
                  (pow_nonneg (abs_nonneg z) k) (by positivity)
            _ = |r * I| ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by
                rw [abs_of_nonneg (by positivity : 0 ≤ r * I), mul_pow]; ring)
          (summable_pow_mul_rpow_div_factorial (r * I))
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hst hsc
      rw [neg_mul, show f z = ∑' k : ℕ, c k * z ^ k from rfl, hprod, ← tsum_neg]
      congr 1; funext k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m j ↦ (t m * z ^ m) * (c j * z ^ j)) k]
      have hrec : ((k + 1 : ℕ) : ℝ) * c (k + 1) = -∑ m ∈ Finset.range (k + 1), t m * c (k - m) :=
        measureFredholmTerm_newton_rec hKm hw₁ hw₂ hK hint k
      rw [hrec, neg_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      calc t m * c (k - m) * z ^ k = t m * c (k - m) * (z ^ m * z ^ (k - m)) := by
            rw [← pow_add, Nat.add_sub_of_le hmle]
        _ = (t m * z ^ m) * (c (k - m) * z ^ (k - m)) := by ring
    rw [hcauchy]; ring
  have hconst : f 1 * Real.exp (-g 1) = f 0 * Real.exp (-g 0) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hode z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hode z hz).deriv) ⟨by linarith, hr1⟩ ⟨by linarith, by linarith⟩
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp [c]
  have hg0 : g 0 = 0 := by simp [g]
  have hf1 : f 1 = measureFredholmDet μ K := by simp [f, c, measureFredholmDet_def]
  have hg1 : g 1 = -∑' m : ℕ, twKerTrPow₁ μ K m / ((m + 1 : ℕ) : ℝ) := by simp [g, t]
  rw [hf1, hf0, hg0, neg_zero, Real.exp_zero, mul_one] at hconst
  calc measureFredholmDet μ K
      = (measureFredholmDet μ K * Real.exp (-g 1)) * Real.exp (g 1) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (g 1) := by rw [hconst, one_mul]
    _ = Real.exp (-∑' m : ℕ, twKerTrPow₁ μ K m / ((m + 1 : ℕ) : ℝ)) := by rw [hg1]

/-! ### Part 4: Step-kernel Fredholm determinant and general multiplicativity -/

/-- Principal-minor expansion of `(1 - A).det` for any finite `n × n` real matrix. -/
theorem tw_det_1sub_eq_sum_minors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 - A).det =
      ∑ S : Finset (Fin n), (-1 : ℝ) ^ S.card *
        (A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det := by
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (1 - A) (σ i) i =
        ∑ S : Finset (Fin n),
          (∏ i ∈ S, (-A (σ i) i)) * (∏ i ∈ Sᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) := fun σ ↦ by
    have h1 : ∀ i : Fin n, (1 - A) (σ i) i =
        (-A (σ i) i) + (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i := fun i ↦ by
      simp [sub_eq_add_neg, add_comm]
    simp_rw [h1, Finset.prod_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.compl_eq_univ_sdiff]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfix : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ Sᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) =
        if ∀ i : Fin n, i ∉ S → σ i = i then 1 else 0 := fun σ ↦ by
    split_ifs with h
    · exact Finset.prod_eq_one fun i hi ↦ by
        rw [h i (Finset.mem_compl.mp hi), Matrix.one_apply_eq]
    · push Not at h; obtain ⟨i, hiS, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (Matrix.one_apply_ne hne)
  simp_rw [hfix, mul_ite, mul_one, mul_zero, smul_ite, smul_zero, ← Finset.sum_filter]
  rw [Matrix.det_apply, Finset.mul_sum]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm S) _ ↦ Equiv.Perm.ofSubtype τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩)
    (fun τ₁ _ τ₂ _ h ↦ Equiv.Perm.ofSubtype_injective h)
    (fun σ hσ ↦ by
      have hfix' : ∀ i : Fin n, i ∉ S → σ i = i := (Finset.mem_filter.mp hσ).2
      have hmem : ∀ i : Fin n, σ i ∈ S ↔ i ∈ S := fun i ↦ by
        by_cases hi : i ∈ S
        · refine ⟨fun _ ↦ hi, fun _ ↦ ?_⟩
          by_contra hnot
          have h3 : σ i = i := σ.injective (hfix' (σ i) hnot)
          exact hnot (h3.symm ▸ hi)
        · rw [hfix' i hi]
      refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
      ext i
      by_cases hi : i ∈ S
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix' i hi])
    (fun τ _ ↦ by
      rw [Equiv.Perm.sign_ofSubtype, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      have hprod : ∏ i ∈ S, (-A (Equiv.Perm.ofSubtype τ i) i) =
          (-1 : ℝ) ^ S.card * ∏ i : S, A (τ i) i := by
        rw [← Finset.prod_coe_sort S (fun i ↦ -A (Equiv.Perm.ofSubtype τ i) i)]
        have h1 : ∀ i : S, -A (Equiv.Perm.ofSubtype τ i) i = (-1 : ℝ) * A (τ i) i := fun i ↦ by
          rw [Equiv.Perm.ofSubtype_apply_coe]; ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hprod]; simp only [Matrix.submatrix_apply]; ring)).symm

/-- Finite step kernel supported on sets `E : Fin N → Set α` with coefficient matrix `M`. -/
def twStepKer {N : ℕ} (E : Fin N → Set α) (M : Matrix (Fin N) (Fin N) ℝ) (x y : α) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 x * (E j).indicator 1 y

omit [MeasurableSpace α] in
/-- Definitional expansion of `ProbabilityTheory.twStepKer`. -/
theorem twStepKer_def {N : ℕ} (E : Fin N → Set α) (M : Matrix (Fin N) (Fin N) ℝ) (x y : α) :
    twStepKer E M x y =
      ∑ i : Fin N, ∑ j : Fin N, M i j * (E i).indicator 1 x * (E j).indicator 1 y := (rfl)

/-- Exact matrix-determinant evaluation of the Fredholm determinant of a step kernel on pairwise
disjoint finite-measure sets `E`. -/
theorem measureFredholmDet_step {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (hEf : ∀ i, μ (E i) ≠ ⊤) (M : Matrix (Fin N) (Fin N) ℝ) :
    measureFredholmDet μ (twStepKer E M) =
      (1 - M * Matrix.diagonal (fun j ↦ (μ (E j)).toReal)).det := by
  let m : Fin N → ℝ := fun j ↦ (μ (E j)).toReal
  let A : Matrix (Fin N) (Fin N) ℝ := M * Matrix.diagonal m
  have hval : ∀ {i j : Fin N} {x y : α}, x ∈ E i → y ∈ E j → twStepKer E M x y = M i j := by
    intro i j x y hx hy
    rw [twStepKer_def, Finset.sum_eq_single i
      (fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd hi'.symm) hx)])
      (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j
        (fun j' _ hj' ↦ by simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd hj'.symm) hy)])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  have hterm : ∀ k : ℕ, measureFredholmTerm μ (twStepKer E M) k =
      (k.factorial : ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k),
        (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
    intro k
    let P : (Fin k → Fin N) → Set (Fin k → α) := fun f ↦ Set.univ.pi (fun a ↦ E (f a))
    have hPm : ∀ f, MeasurableSet (P f) := fun f ↦ MeasurableSet.univ_pi fun a ↦ hEm (f a)
    have hPd : Pairwise (fun f g ↦ Disjoint (P f) (P g)) := fun f g hfg ↦
      Set.disjoint_left.mpr fun x hxf hxg ↦ hfg <| funext fun a ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hEd hne) (hxf a (Set.mem_univ a)) (hxg a (Set.mem_univ a))
    have hdet_on : ∀ f : Fin k → Fin N, ∀ x ∈ P f,
        (Matrix.of fun a b : Fin k ↦ twStepKer E M (x a) (x b)).det = (M.submatrix f f).det :=
      fun f x hx ↦ by congr 1; ext a b; exact hval (hx a (Set.mem_univ a)) (hx b (Set.mem_univ b))
    have hdet_off : ∀ x : Fin k → α, x ∉ ⋃ f : Fin k → Fin N, P f →
        (Matrix.of fun a b : Fin k ↦ twStepKer E M (x a) (x b)).det = 0 := fun x hx ↦ by
      have hex : ∃ a : Fin k, ∀ i : Fin N, x a ∉ E i := by
        by_contra hall; push Not at hall; choose f hf using hall
        exact hx (Set.mem_iUnion.mpr ⟨f, fun a _ ↦ hf a⟩)
      obtain ⟨a₀, ha₀⟩ := hex
      refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
      simp only [Matrix.of_apply, twStepKer_def]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [Set.indicator_of_notMem (ha₀ i)]
    have hU_eq : ∫ x : Fin k → α,
        (Matrix.of fun a b : Fin k ↦ twStepKer E M (x a) (x b)).det ∂Measure.pi (fun _ ↦ μ) =
        ∑ f : Fin k → Fin N, (A.submatrix f f).det := by
      have hsupp : ∫ x : Fin k → α,
          (Matrix.of fun a b : Fin k ↦ twStepKer E M (x a) (x b)).det ∂Measure.pi (fun _ ↦ μ) =
          ∫ x in ⋃ f ∈ (Finset.univ : Finset (Fin k → Fin N)), P f,
            (Matrix.of fun a b : Fin k ↦ twStepKer E M (x a) (x b)).det
            ∂Measure.pi (fun _ ↦ μ) := by
        have hunion : (⋃ f ∈ (Finset.univ : Finset (Fin k → Fin N)), P f) =
            ⋃ f : Fin k → Fin N, P f := by ext x; simp
        rw [hunion, ← integral_indicator (MeasurableSet.iUnion hPm)]
        congr 1; funext x
        by_cases hx : x ∈ ⋃ f : Fin k → Fin N, P f
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hdet_off x hx]
      rw [hsupp, integral_biUnion_finset (Finset.univ : Finset (Fin k → Fin N)) (fun f _ ↦ hPm f)
        (fun f _ g _ hfg ↦ hPd hfg) (fun f _ ↦ by
          have hfin : Measure.pi (fun _ : Fin k ↦ μ) (P f) < ⊤ := by
            rw [Measure.pi_pi]
            exact ENNReal.prod_lt_top (fun a _ ↦ lt_top_iff_ne_top.mpr (hEf (f a)))
          exact (integrableOn_const (C := (M.submatrix f f).det) (hs := hfin.ne)).congr_fun
            (fun x hx ↦ (hdet_on f x hx).symm) (hPm f))]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [setIntegral_congr_fun (hPm f) (hdet_on f), setIntegral_const, smul_eq_mul,
        Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hdiag : A.submatrix f f = M.submatrix f f * Matrix.diagonal (fun a ↦ m (f a)) := by
        ext a b; simp [A, Matrix.mul_diagonal]
      rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    rw [measureFredholmTerm_def, hU_eq]
    have hnoninj : ∀ f : Fin k → Fin N, ¬Function.Injective f → (A.submatrix f f).det = 0 := by
      intro f hf; unfold Function.Injective at hf; push Not at hf; obtain ⟨a, b, hab, hne⟩ := hf
      exact Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [Matrix.submatrix_apply, hab])
    rw [← Finset.sum_filter_of_ne (p := fun f : Fin k → Fin N ↦ Function.Injective f)
      (fun f _ hf ↦ by by_contra hni; exact hf (hnoninj f hni)),
      ← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f))
        (t := Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k))
        (g := fun f : Fin k → Fin N ↦ Finset.univ.image f)
        (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
            Fintype.card_fin]⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = k := (Finset.mem_filter.mp hS).2
    have hconst : ∀ f ∈ (Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
        (fun f ↦ Finset.univ.image f = S),
        (A.submatrix f f).det =
          (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := by
      intro f hf
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hf_img : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      let e : Fin k ≃ S := Equiv.ofBijective
        (fun a ↦ ⟨f a, hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ hf_inj (by
          simpa using congrArg Subtype.val h), by simp [hScard]⟩)
      have hsub : A.submatrix f f =
          (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).submatrix e e := by
        ext a b; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcard_eq : ((Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
        (fun f ↦ Finset.univ.image f = S)).card = k.factorial := by
      have hbij : ((Finset.univ.filter (fun f : Fin k → Fin N ↦ Function.Injective f)).filter
          (fun f ↦ Finset.univ.image f = S)).card = Fintype.card (Fin k ≃ S) := by
        refine (Finset.card_bij (fun (e : Fin k ≃ S) _ ↦ fun idx ↦ (e idx : Fin N))
          (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.val_injective.comp e.injective⟩, by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩)
          (fun e₁ _ e₂ _ h ↦ by ext idx; exact congrArg Fin.val (congrFun h idx))
          (fun f hf ↦ by
            have hf_inj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hf_img := (Finset.mem_filter.mp hf).2
            refine ⟨Equiv.ofBijective
              (fun idx ↦ ⟨f idx, hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ idx)⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun a b h ↦ hf_inj (by simpa using congrArg Subtype.val h), by simp [hScard]⟩),
              Finset.mem_univ _, rfl⟩)).symm
      rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
    exact_mod_cast hcard_eq
  rw [measureFredholmDet_def, tw_det_1sub_eq_sum_minors A]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
    have hkN : N < k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk) |> Nat.lt_of_succ_le
    rw [hterm k, Finset.filter_eq_empty_iff.mpr fun S _ ↦ by
      have hle : S.card ≤ N := by simpa using S.card_le_univ
      omega, Finset.sum_empty, mul_zero, mul_zero]]
  have hclean : ∀ k ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * measureFredholmTerm μ (twStepKer E M) k =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ S.card = k), (-1 : ℝ) ^ S.card *
        (A.submatrix (Subtype.val : S → Fin N) (Subtype.val : S → Fin N)).det := fun k _ ↦ by
    rw [hterm k, ← mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hclean,
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1))
      (g := fun S : Finset (Fin N) ↦ S.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]

/-- Kernel composition `kernelCompSub` of two step kernels on the same partition is a step kernel,
and its Fredholm determinant equals the product of their Fredholm determinants. -/
theorem measureFredholmDet_step_kernelCompSub {μ : Measure α} [SigmaFinite μ] {N : ℕ}
    {E : Fin N → Set α} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (hEf : ∀ i, μ (E i) ≠ ⊤) (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) :
    measureFredholmDet μ (kernelCompSub μ (twStepKer E M₁) (twStepKer E M₂)) =
      measureFredholmDet μ (twStepKer E M₁) * measureFredholmDet μ (twStepKer E M₂) := by
  let m : Fin N → ℝ := fun j ↦ (μ (E j)).toReal
  let M₃ : Matrix (Fin N) (Fin N) ℝ := M₁ + M₂ - M₁ * Matrix.diagonal m * M₂
  have hcomp : kernelCompSub μ (twStepKer E M₁) (twStepKer E M₂) = twStepKer E M₃ := by
    funext x; funext y
    rw [kernelCompSub_def, kernelMul_def]
    have hmul : ∫ z, twStepKer E M₁ x z * twStepKer E M₂ z y ∂μ =
        twStepKer E (M₁ * Matrix.diagonal m * M₂) x y := by
      have hterm : ∀ z, twStepKer E M₁ x z * twStepKer E M₂ z y =
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (M₁ i k * M₂ k j * (E i).indicator 1 x * (E j).indicator 1 y) *
              (E k).indicator 1 z := fun z ↦ by
        simp_rw [twStepKer_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
              M₁ i k * (E i).indicator 1 x * (E k).indicator 1 z *
                (M₂ l j * (E l).indicator 1 z * (E j).indicator 1 y)
            = ∑ k : Fin N, ∑ j : Fin N,
                M₁ i k * (E i).indicator 1 x * (E k).indicator 1 z *
                  (M₂ k j * (E k).indicator 1 z * (E j).indicator 1 y) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_eq_single k (fun l _ hlk ↦ Finset.sum_eq_zero fun j _ ↦ by
                by_cases hz : z ∈ E k
                · simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEd hlk.symm) hz)]
                · simp [Set.indicator_of_notMem hz]) (fun h ↦ absurd (Finset.mem_univ k) h)]
          _ = ∑ j : Fin N, ∑ k : Fin N,
                (M₁ i k * M₂ k j * (E i).indicator 1 x * (E j).indicator 1 y) *
                  (E k).indicator 1 z := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases hz : z ∈ E k
              · simp [Set.indicator_of_mem hz]; ring
              · simp [Set.indicator_of_notMem hz]
      simp_rw [hterm]
      have hint_ind : ∀ k : Fin N, Integrable (fun z ↦ (E k).indicator (1 : α → ℝ) z) μ := fun k ↦
        (integrableOn_const (C := (1 : ℝ)) (hs := hEf k)).integrable_indicator (hEm k)
      rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hint_ind k).const_mul _, twStepKer_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hint_ind k).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_ind k).const_mul _]
      simp_rw [integral_const_mul, integral_indicator_one (hEm _)]
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_diagonal, Measure.real, m]; ring
    rw [hmul, twStepKer_def, twStepKer_def, twStepKer_def, twStepKer_def]
    simp only [M₃, Matrix.sub_apply, Matrix.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hcomp, measureFredholmDet_step hEm hEd hEf M₃, measureFredholmDet_step hEm hEd hEf M₁,
    measureFredholmDet_step hEm hEd hEf M₂, ← Matrix.det_mul]
  congr 1; dsimp only [M₃]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]; abel

/-- **General multiplicativity of Fredholm determinants** from dominated step-kernel approximation:
whenever `A, B` are pointwise limits of step kernels on common finite partitions with a uniform
factorized integrable majorant, `det(I - (A + B - A B)) = det(I - A) * det(I - B)`. -/
theorem measureFredholmDet_kernelCompSub_of_step_approx {μ : Measure α} [SigmaFinite μ]
    {A B : α → α → ℝ} {w₁ w₂ : α → ℝ} (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) {N : ℕ → ℕ} {E : ∀ n, Fin (N n) → Set α}
    (hEm : ∀ n i, MeasurableSet (E n i))
    (hEd : ∀ n, Pairwise (fun i j ↦ Disjoint (E n i) (E n j))) (hEf : ∀ n i, μ (E n i) ≠ ⊤)
    {M₁ M₂ : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hA_bd : ∀ n x y, |twStepKer (E n) (M₁ n) x y| ≤ w₁ x * w₂ y)
    (hB_bd : ∀ n x y, |twStepKer (E n) (M₂ n) x y| ≤ w₁ x * w₂ y)
    (hA_lim : ∀ x y, Tendsto (fun n ↦ twStepKer (E n) (M₁ n) x y) atTop (𝓝 (A x y)))
    (hB_lim : ∀ x y, Tendsto (fun n ↦ twStepKer (E n) (M₂ n) x y) atTop (𝓝 (B x y))) :
    measureFredholmDet μ (kernelCompSub μ A B) =
      measureFredholmDet μ A * measureFredholmDet μ B := by
  set I := ∫ x, w₁ x * w₂ x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  have hSm : ∀ n (M : Matrix (Fin (N n)) (Fin (N n)) ℝ),
      Measurable (Function.uncurry (twStepKer (E n) M)) := fun n M ↦ by
    change Measurable fun p : α × α ↦ ∑ i : Fin (N n), ∑ j : Fin (N n),
      M i j * (E n i).indicator 1 p.1 * (E n j).indicator 1 p.2
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact (((measurable_const.indicator (hEm n i)).comp measurable_fst).const_mul _).mul
      ((measurable_const.indicator (hEm n j)).comp measurable_snd)
  have hlimA :=
    tendsto_measureFredholmDet_of_dominated (fun n ↦ hSm n (M₁ n)) hw₁ hw₂ hA_bd hint hA_lim
  have hlimB :=
    tendsto_measureFredholmDet_of_dominated (fun n ↦ hSm n (M₂ n)) hw₁ hw₂ hB_bd hint hB_lim
  have hlimC_pt : ∀ x y, Tendsto
      (fun n ↦ kernelCompSub μ (twStepKer (E n) (M₁ n)) (twStepKer (E n) (M₂ n)) x y)
      atTop (𝓝 (kernelCompSub μ A B x y)) := fun x y ↦ by
    simp only [kernelCompSub_def, kernelMul_def]
    refine ((hA_lim x y).add (hB_lim x y)).sub ?_
    refine tendsto_integral_of_dominated_convergence (fun z ↦ (w₁ x * w₂ y) * (w₁ z * w₂ z))
      (fun n ↦ (((hSm n (M₁ n)).comp (measurable_const.prodMk measurable_id)).mul
        ((hSm n (M₂ n)).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (hint.const_mul _) (fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hA_bd n x z) (hB_bd n z y) (abs_nonneg _)
          (mul_nonneg (hw₁ x) (hw₂ z))).trans_eq (by ring))
      (Eventually.of_forall fun z ↦ (hA_lim x z).mul (hB_lim z y))
  have hC_bd : ∀ n x y,
      |kernelCompSub μ (twStepKer (E n) (M₁ n)) (twStepKer (E n) (M₂ n)) x y| ≤
        ((2 + I) * w₁ x) * w₂ y := fun n x y ↦ by
    rw [kernelCompSub_def]
    have hmul : |kernelMul μ (twStepKer (E n) (M₁ n)) (twStepKer (E n) (M₂ n)) x y| ≤
        I * (w₁ x * w₂ y) := by
      simpa using abs_kernelMul_scaled hw₁ hw₂ zero_le_one zero_le_one
        (fun a b ↦ by simpa using hA_bd n a b) (fun a b ↦ by simpa using hB_bd n a b) hint x y
    calc |twStepKer (E n) (M₁ n) x y + twStepKer (E n) (M₂ n) x y -
            kernelMul μ (twStepKer (E n) (M₁ n)) (twStepKer (E n) (M₂ n)) x y|
        ≤ |twStepKer (E n) (M₁ n) x y + twStepKer (E n) (M₂ n) x y| +
            |kernelMul μ (twStepKer (E n) (M₁ n)) (twStepKer (E n) (M₂ n)) x y| := abs_sub _ _
      _ ≤ (|twStepKer (E n) (M₁ n) x y| + |twStepKer (E n) (M₂ n) x y|) + I * (w₁ x * w₂ y) :=
          add_le_add (abs_add_le _ _) hmul
      _ ≤ (2 + I) * w₁ x * w₂ y := by linarith [hA_bd n x y, hB_bd n x y]
  have hlimC := tendsto_measureFredholmDet_of_dominated
    (fun n ↦ ((hSm n (M₁ n)).add (hSm n (M₂ n))).sub
      (measurable_kernelMul (hSm n (M₁ n)) (hSm n (M₂ n))))
    (fun x ↦ mul_nonneg (by positivity) (hw₁ x)) hw₂ hC_bd
    ((hint.const_mul (2 + I)).congr (Eventually.of_forall fun z ↦ by ring)) hlimC_pt
  exact tendsto_nhds_unique hlimC ((hlimA.mul hlimB).congr fun n ↦
    (measureFredholmDet_step_kernelCompSub (hEm n) (hEd n) (hEf n) (M₁ n) (M₂ n)).symm)

end MeasureFredholm

end ProbabilityTheory
