module

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.HansonWright.Basic

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic

/-!
# Hsu–Kakade–Zhang Concentration for Sub-Gaussian Quadratic Forms

Sharp constant-explicit Hsu–Kakade–Zhang (2012, Theorem 2.1) moment-generating and tail
concentration inequalities for positive semidefinite quadratic forms of independent sub-Gaussian
random variables, together with Hilbert-space weighted vector-sum squared-norm corollaries:

1. **Gaussian linearization and spectral MGF comparison**: for mutually independent `v`-sub-Gaussian
   real random variables `X : ι → Ω → ℝ` and any real positive semidefinite matrix
   `A : Matrix ι ι ℝ`, Tonelli's theorem and the spectral expansion of `A` yield a direct MGF
   domination by the corresponding Gaussian quadratic form: whenever `2 * s * v * ‖A‖ < 1` and
   `0 ≤ s`, `exp (s * quadForm A X)` is integrable and
   `mgf (quadForm A X) μ s ≤ ∏ k, (1 - 2 * s * v * λ_k) ^ (-1 / 2)`.
2. **Sub-gamma MGF bound**: subtracting `v * A.trace` yields `HasSubGammaMGF` with variance factor
   `2 * v ^ 2 * Real.toNNReal (A * A).trace` and scale parameter `2 * v * ‖A‖₊`.
3. **Hsu–Kakade–Zhang tail bounds**: sharp spectral tail bound
   `μ.real {ω | v * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) < quadForm A X ω}`
   `≤ exp (-t)`, trace-only envelope `v * A.trace * (1 + 2 * √t + 2 * t)`, and weak-inequality (`≤`)
   variants under strict threshold slack or positivity guards.
4. **Hilbert-space vector-sum squared-norm corollaries**: the Gram matrix
   `Matrix.gram ℝ u` of a finite family `u : ι → H` in any real inner product space is positive
   semidefinite with trace `∑ i, ‖u i‖ ^ 2` and quadratic form `‖∑ i, X i ω • u i‖ ^ 2`, giving
   dimension-free HKZ concentration bounds for random vector sums.
5. **Nontrivial witnesses**: an active non-Gaussian `Fin 2` Rademacher witness on
   `EuclideanSpace ℝ (Fin 2)` and a sharpness witness at `A = 0` demonstrating why the weak
   inequality requires either strict slack or a positivity guard.

## Main declarations

* Gaussian linearization and sub-gamma MGF bounds:
  `ProbabilityTheory.iIndepFun.integrable_exp_mul_quadForm_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.mgf_quadForm_le_prod_eigenvalues_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.hasSubGammaMGF_quadForm_sub_mul_trace_of_hasSubgaussianMGF`.
* Hsu–Kakade–Zhang tail inequalities for PSD quadratic forms:
  `ProbabilityTheory.iIndepFun.measureReal_quadForm_gt_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_quadForm_ge_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_quadForm_gt_trace_mul_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_quadForm_ge_of_gt_trace_mul_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_quadForm_ge_trace_mul_le_of_hasSubgaussianMGF`.
* Hilbert-space Gram matrix and vector-sum norm corollaries:
  `ProbabilityTheory.trace_gram`, `ProbabilityTheory.norm_sq_sum_smul_eq_quadForm`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sq_sum_smul_gt_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sq_sum_smul_ge_of_gt_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sq_sum_smul_ge_le_of_hasSubgaussianMGF`.
* Nontrivial non-vacuity and sharpness witnesses:
  `ProbabilityTheory.exists_nontrivial_hkz_rademacher_vector_sum_witness`,
  `ProbabilityTheory.exists_nontrivial_hkz_zero_matrix_weak_tail_counterexample`.

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian linearization and spectral MGF comparison -/

section GaussianLinearization

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}

private lemma ofReal_integral_exp {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma quadForm_eq_sum_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) :
    quadForm A (fun i _ ↦ x i) () =
      ∑ k : ι, hA.eigenvalues k *
        (∑ i : ι, (hA.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) ^ 2 := by
  simp_rw [quadForm_def, hA.apply_eq_sum_eigenvalues, RCLike.ofReal_real_eq_id, id_eq,
    star_trivial]
  calc ∑ i : ι, ∑ j : ι,
        (∑ k : ι, hA.eigenvalues k * (hA.eigenvectorUnitary : Matrix ι ι ℝ) i k *
          (hA.eigenvectorUnitary : Matrix ι ι ℝ) j k) * x i * x j
      = ∑ i : ι, ∑ j : ι, ∑ k : ι, hA.eigenvalues k *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) j k * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, hA.eigenvalues k *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) j k * x j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, hA.eigenvalues k *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ) j k * x j) :=
        Finset.sum_comm
    _ = ∑ k : ι, hA.eigenvalues k *
          (∑ i : ι, (hA.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_sq_eigenvectorUnitary_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (a : ι → ℝ) :
    ∑ i : ι, (∑ k : ι, a k * (hA.eigenvectorUnitary : Matrix ι ι ℝ) i k) ^ 2 =
      ∑ k : ι, a k ^ 2 := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    have hmem := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hdot (k l : ι) : ∑ i : ι, U i k * U i l = if k = l then 1 else 0 := by
    have hkl := congr_fun (congr_fun hU k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkl
  calc ∑ i : ι, (∑ k : ι, a k * U i k) ^ 2
      = ∑ i : ι, ∑ k : ι, ∑ l : ι, a k * a l * (U i k * U i l) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : ι, ∑ l : ι, a k * a l * (∑ i : ι, U i k * U i l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]
    _ = ∑ k : ι, a k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [hdot]
        simp [sq]

private lemma ofReal_exp_mul_quadForm_eq_lintegral {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (x : ι → ℝ) :
    ENNReal.ofReal (Real.exp (s * quadForm A (fun i _ ↦ x i) ())) =
      ∫⁻ g : ι → ℝ, ENNReal.ofReal
        (Real.exp (∑ i : ι,
          (∑ k : ι, √(2 * s * hA.isHermitian.eigenvalues k) *
            (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k * g k) * x i))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  let y : ι → ℝ := fun k ↦ ∑ i : ι, U i k * x i
  have hlin (k : ι) :
      Real.exp (s * lam k * y k ^ 2) =
        ∫ u : ℝ, Real.exp (√(2 * s * lam k) * y k * u) ∂(gaussianReal 0 1) := by
    have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(2 * s * lam k) * y k)
    have h0 : 0 ≤ 2 * s * lam k := mul_nonneg (mul_nonneg zero_le_two hs) (hA.eigenvalues_nonneg k)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, Real.sq_sqrt h0] at hmgf
    rw [show s * lam k * y k ^ 2 = 2 * s * lam k * y k ^ 2 / 2 by ring, ← hmgf, mgf]
  have hprod :
      Real.exp (s * quadForm A (fun i _ ↦ x i) ()) =
        ∫ g : ι → ℝ, Real.exp (∑ k : ι, √(2 * s * lam k) * y k * g k)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    rw [quadForm_eq_sum_eigenvalues hA.isHermitian x, Finset.mul_sum, Real.exp_sum]
    have hprod_eq :
        ∏ k : ι, Real.exp (s * (hA.isHermitian.eigenvalues k *
            (∑ i : ι, (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k * x i) ^ 2)) =
          ∏ k : ι, ∫ u : ℝ, Real.exp (√(2 * s * lam k) * y k * u) ∂(gaussianReal 0 1) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [← mul_assoc]; exact hlin k
    rw [hprod_eq, ← integral_fintype_prod_eq_prod
      (fun (k : ι) (u : ℝ) ↦ Real.exp (√(2 * s * lam k) * y k * u))]
    exact integral_congr_ae (.of_forall fun g ↦ (Real.exp_sum Finset.univ _).symm)
  have hint :
      Integrable (fun g : ι → ℝ ↦ Real.exp (∑ k : ι, √(2 * s * lam k) * y k * g k))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    simp_rw [Real.exp_sum]
    exact Integrable.fintype_prod_dep (f := fun (k : ι) (u : ℝ) ↦
      Real.exp (√(2 * s * lam k) * y k * u)) fun k ↦ integrable_exp_mul_gaussianReal _
  rw [hprod, ofReal_integral_exp hint]
  refine lintegral_congr fun g ↦ ?_
  congr 2
  calc ∑ k : ι, √(2 * s * lam k) * y k * g k
      = ∑ k : ι, ∑ i : ι, √(2 * s * lam k) * U i k * g k * x i := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [y]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : ι, (∑ k : ι, √(2 * s * lam k) * U i k * g k) * x i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

private lemma lintegral_exp_mul_quadForm_le {X : ι → Ω → ℝ} {v : ℝ≥0}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasSubgaussianMGF (X i) v μ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (hsv : 2 * s * (v : ℝ) * ‖A‖ < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * quadForm A X ω)) ∂μ ≤
      ENNReal.ofReal (∏ k : ι, (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^
        (-(1 / 2 : ℝ))) := by
  let _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  let coeff : (ι → ℝ) → ι → ℝ := fun g i ↦ ∑ k : ι, √(2 * s * lam k) * U i k * g k
  have hX_meas (i : ι) : AEMeasurable (X i) μ := (hX i).aemeasurable
  have hmeas_prod :
      AEMeasurable (fun p : Ω × (ι → ℝ) ↦
        ENNReal.ofReal (Real.exp (∑ i : ι, coeff p.2 i * X i p.1))) (μ.prod γ) := by
    refine AEMeasurable.ennreal_ofReal (AEMeasurable.exp ?_)
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hcoeff_meas : Measurable (fun g : ι → ℝ ↦ coeff g i) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)
    exact (hcoeff_meas.comp measurable_snd).aemeasurable.mul
      ((hX_meas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hinner (g : ι → ℝ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : ι, coeff g i * X i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (∑ k : ι, (s * (v : ℝ) * lam k) * g k ^ 2)) := by
    have hscaled_indep : iIndepFun (fun i ω ↦ coeff g i * X i ω) μ :=
      hindep.comp (fun i x ↦ coeff g i * x) fun _ ↦ measurable_const_mul _
    have hscaled_meas (i : ι) : AEMeasurable (fun ω ↦ coeff g i * X i ω) μ :=
      (hX_meas i).const_mul _
    have hscaled_int (i : ι) :
        Integrable (fun ω ↦ Real.exp (1 * (coeff g i * X i ω))) μ := by
      simpa only [one_mul] using (hX i).integrable_exp_mul (coeff g i)
    have hint_sum : Integrable (fun ω ↦ Real.exp (∑ i : ι, coeff g i * X i ω)) μ := by
      simpa only [one_mul, Finset.sum_apply] using
        hscaled_indep.integrable_exp_mul_fun_sum (s := Finset.univ)
          (fun i _ ↦ hscaled_int i)
    rw [← ofReal_integral_exp hint_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmgf_eq :
        ∫ ω, Real.exp (∑ i : ι, coeff g i * X i ω) ∂μ =
          ∏ i : ι, mgf (X i) μ (coeff g i) := by
      have hm := hscaled_indep.mgf_sum₀ (t := 1) hscaled_meas Finset.univ
      simpa only [mgf, one_mul, Finset.sum_apply] using hm
    rw [hmgf_eq]
    calc ∏ i : ι, mgf (X i) μ (coeff g i)
        ≤ ∏ i : ι, Real.exp ((v : ℝ) * coeff g i ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ (hX i).mgf_le (coeff g i)
      _ = Real.exp ((v : ℝ) / 2 * ∑ i : ι, coeff g i ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = Real.exp (∑ k : ι, (s * (v : ℝ) * lam k) * g k ^ 2) := by
          congr 1
          have hnorm := sum_sq_eigenvectorUnitary_mul hA.isHermitian
            (fun k ↦ √(2 * s * lam k) * g k)
          have hcoeff_eq :
              ∑ i : ι, coeff g i ^ 2 = ∑ k : ι, (√(2 * s * lam k) * g k) ^ 2 := by
            convert hnorm using 2 with i
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hcoeff_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h0 : 0 ≤ 2 * s * lam k :=
            mul_nonneg (mul_nonneg zero_le_two hs) (hA.eigenvalues_nonneg k)
          rw [mul_pow, Real.sq_sqrt h0]; ring
  have ht_eig (k : ι) : 2 * 1 * (s * (v : ℝ) * lam k) < 1 := by
    have hle : lam k ≤ ‖A‖ := (le_abs_self _).trans (hA.isHermitian.abs_eigenvalues_le_l2_opNorm k)
    have hsv_nonneg : 0 ≤ 2 * s * (v : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle hsv_nonneg]
  have hint_g : Integrable (fun g : ι → ℝ ↦ Real.exp (∑ k : ι, (s * (v : ℝ) * lam k) * g k ^ 2))
      γ := by
    have hmem := (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun k ↦ s * (v : ℝ) * lam k) 1).mpr ht_eig
    simpa [integrableExpSet, one_mul] using hmem
  have hmgf_g :
      ∫ g : ι → ℝ, Real.exp (∑ k : ι, (s * (v : ℝ) * lam k) * g k ^ 2) ∂γ =
        ∏ k : ι, (1 - 2 * s * (v : ℝ) * lam k) ^ (-(1 / 2 : ℝ)) := by
    have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal ht_eig
    simpa [mgf, one_mul, γ, mul_assoc, neg_div] using hmgf
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * quadForm A X ω)) ∂μ
      = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (∑ i : ι, coeff g i * X i ω)) ∂γ ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        have hq_eq : quadForm A X ω = quadForm A (fun i _ ↦ X i ω) () := by
          simp only [quadForm_def]
        rw [hq_eq]
        exact ofReal_exp_mul_quadForm_eq_lintegral hA hs (fun i ↦ X i ω)
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i : ι, coeff g i * X i ω)) ∂μ ∂γ :=
        lintegral_lintegral_swap hmeas_prod
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (∑ k : ι, (s * (v : ℝ) * lam k) * g k ^ 2)) ∂γ :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (∏ k : ι, (1 - 2 * s * (v : ℝ) * lam k) ^ (-(1 / 2 : ℝ))) := by
        rw [← ofReal_integral_exp hint_g, hmgf_g]

omit [DecidableEq ι] in
private lemma aemeasurable_quadForm {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ)
    (A : Matrix ι ι ℝ) : AEMeasurable (quadForm A X) μ := by
  change AEMeasurable (fun ω ↦ quadForm A X ω) μ
  simp_rw [quadForm_def]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((hX i).const_mul (A i j)).mul (hX j)

/-- **Exponential integrability of PSD sub-Gaussian quadratic forms**: for mutually independent
`v`-sub-Gaussian variables `X : ι → Ω → ℝ`, positive semidefinite `A : Matrix ι ι ℝ`, and `s ≥ 0`
satisfying `2 * s * v * ‖A‖ < 1`, the function `ω ↦ exp (s * quadForm A X ω)` is `μ`-integrable. -/
theorem iIndepFun.integrable_exp_mul_quadForm_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (hsv : 2 * s * (v : ℝ) * ‖A‖ < 1) :
    Integrable (fun ω ↦ Real.exp (s * quadForm A X ω)) μ := by
  have hmeas := (aemeasurable_quadForm (fun i ↦ (hX i).aemeasurable) A).const_mul s
  refine ⟨hmeas.exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact (lintegral_exp_mul_quadForm_le hindep hX hA hs hsv).trans_lt ENNReal.ofReal_lt_top

/-- **Gaussian linearization MGF comparison for PSD sub-Gaussian quadratic forms**: for mutually
independent `v`-sub-Gaussian variables `X : ι → Ω → ℝ`, positive semidefinite `A : Matrix ι ι ℝ`,
and `s ≥ 0` with `2 * s * v * ‖A‖ < 1`,
`mgf (quadForm A X) μ s ≤ ∏ k, (1 - 2 * s * v * λ_k) ^ (-(1 / 2))`. -/
theorem iIndepFun.mgf_quadForm_le_prod_eigenvalues_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (hsv : 2 * s * (v : ℝ) * ‖A‖ < 1) :
    mgf (quadForm A X) μ s ≤
      ∏ k : ι, (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ (-(1 / 2 : ℝ)) := by
  have hint := hindep.integrable_exp_mul_quadForm_of_hasSubgaussianMGF hX hA hs hsv
  have hprod_nonneg :
      0 ≤ ∏ k : ι, (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ (-(1 / 2 : ℝ)) := by
    refine Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg ?_ _
    have hle : hA.isHermitian.eigenvalues k ≤ ‖A‖ :=
      (le_abs_self _).trans (hA.isHermitian.abs_eigenvalues_le_l2_opNorm k)
    have hsv0 : 0 ≤ 2 * s * (v : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle hsv0]
  have hle := lintegral_exp_mul_quadForm_le hindep hX hA hs hsv
  rw [← ofReal_integral_exp hint] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hprod_nonneg).mp hle

/-- **Sub-gamma MGF bound for PSD sub-Gaussian quadratic forms**: for mutually independent
`v`-sub-Gaussian variables `X : ι → Ω → ℝ` and positive semidefinite `A : Matrix ι ι ℝ`, the
shifted quadratic form `ω ↦ quadForm A X ω - v * A.trace` satisfies `HasSubGammaMGF` with variance
factor `2 * v ^ 2 * Real.toNNReal (A * A).trace` and scale parameter `2 * v * ‖A‖₊`. -/
theorem iIndepFun.hasSubGammaMGF_quadForm_sub_mul_trace_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    HasSubGammaMGF (fun ω ↦ quadForm A X ω - (v : ℝ) * A.trace)
      (2 * v ^ 2 * Real.toNNReal (A * A).trace) (2 * v * ‖A‖₊) μ := by
  have htr_nonneg : 0 ≤ (A * A).trace := hA.isHermitian.trace_mul_self_nonneg
  rw [hasSubGammaMGF_iff]
  refine ⟨fun s hs hcs ↦ ?_, fun s hs hcs ↦ ?_⟩
  · have hsv : 2 * s * (v : ℝ) * ‖A‖ < 1 := by push_cast at hcs; linarith
    have hint_raw := hindep.integrable_exp_mul_quadForm_of_hasSubgaussianMGF hX hA hs hsv
    rw [show (fun ω ↦ Real.exp (s * (quadForm A X ω - (v : ℝ) * A.trace))) =
        fun ω ↦ Real.exp (-(s * ((v : ℝ) * A.trace))) * Real.exp (s * quadForm A X ω) by
      funext ω; rw [← Real.exp_add]; congr 1; ring]
    exact hint_raw.const_mul _
  · have hsv : 2 * s * (v : ℝ) * ‖A‖ < 1 := by push_cast at hcs; linarith
    have hden : 0 < 1 - 2 * s * (v : ℝ) * ‖A‖ := sub_pos.mpr hsv
    have hmgf_raw := hindep.mgf_quadForm_le_prod_eigenvalues_of_hasSubgaussianMGF hX hA hs hsv
    rw [show (fun ω ↦ quadForm A X ω - (v : ℝ) * A.trace) =
        fun ω ↦ quadForm A X ω + -((v : ℝ) * A.trace) from funext fun _ ↦ sub_eq_add_neg _ _,
      mgf_add_const]
    have hterm (k : ι) :
        (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ (-(1 / 2 : ℝ)) =
          Real.exp (-(1 / 2 : ℝ) *
            Real.log (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k)) := by
      have hle : hA.isHermitian.eigenvalues k ≤ ‖A‖ :=
        (le_abs_self _).trans (hA.isHermitian.abs_eigenvalues_le_l2_opNorm k)
      have hsv0 : 0 ≤ 2 * s * (v : ℝ) := by positivity
      have hpos : 0 < 1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k := by
        nlinarith [mul_le_mul_of_nonneg_left hle hsv0]
      rw [Real.rpow_def_of_pos hpos]; congr 1; ring
    calc mgf (quadForm A X) μ s * Real.exp (s * -((v : ℝ) * A.trace))
        ≤ (∏ k : ι, (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ (-(1 / 2 : ℝ))) *
            Real.exp (s * -((v : ℝ) * A.trace)) :=
          mul_le_mul_of_nonneg_right hmgf_raw (Real.exp_nonneg _)
      _ = Real.exp (∑ k : ι,
            (-(1 / 2 : ℝ) * Real.log (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) -
              s * (v : ℝ) * hA.isHermitian.eigenvalues k)) := by
          simp_rw [hterm]
          rw [← Real.exp_sum, ← Real.exp_add, hA.isHermitian.trace_eq_sum_eigenvalues]
          congr 1
          simp only [RCLike.ofReal_real_eq_id, id_eq, mul_neg, Finset.mul_sum,
            ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.exp (((2 * v ^ 2 * Real.toNNReal (A * A).trace : ℝ≥0) : ℝ) * s ^ 2 /
            (2 * (1 - ((2 * v * ‖A‖₊ : ℝ≥0) : ℝ) * s))) := by
          refine Real.exp_le_exp.mpr ?_
          calc ∑ k : ι,
                (-(1 / 2 : ℝ) * Real.log (1 - 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k) -
                  s * (v : ℝ) * hA.isHermitian.eigenvalues k)
              ≤ ∑ k : ι, (s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ 2 /
                  (1 - 2 * s * (v : ℝ) * ‖A‖) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                set u : ℝ := 2 * s * (v : ℝ) * hA.isHermitian.eigenvalues k
                have hu0 : 0 ≤ u := by
                  dsimp [u]
                  exact mul_nonneg (by positivity) (hA.eigenvalues_nonneg k)
                have hle : hA.isHermitian.eigenvalues k ≤ ‖A‖ :=
                  (le_abs_self _).trans (hA.isHermitian.abs_eigenvalues_le_l2_opNorm k)
                have hu_le : u ≤ 2 * s * (v : ℝ) * ‖A‖ :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
                have hu1 : u < 1 := hu_le.trans_lt hsv
                have hrem := mul_le_mul_of_nonneg_left
                  (Real.neg_log_one_sub_sub_le hu0 hu1) (by positivity : (0 : ℝ) ≤ 1 / 2)
                refine le_trans ?_
                  (div_le_div_of_nonneg_left (sq_nonneg _) hden
                    (by linarith : 1 - 2 * s * (v : ℝ) * ‖A‖ ≤ 1 - u))
                calc -(1 / 2 : ℝ) * Real.log (1 - u) - s * (v : ℝ) * hA.isHermitian.eigenvalues k
                    = (1 / 2 : ℝ) * (-Real.log (1 - u) - u) := by dsimp [u]; ring
                  _ ≤ (1 / 2 : ℝ) * (u ^ 2 / (2 * (1 - u))) := hrem
                  _ = (s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ 2 / (1 - u) := by
                      have h1u : 0 < 1 - u := sub_pos.mpr hu1
                      dsimp [u]; field_simp
            _ = ((2 * v ^ 2 * Real.toNNReal (A * A).trace : ℝ≥0) : ℝ) * s ^ 2 /
                  (2 * (1 - ((2 * v * ‖A‖₊ : ℝ≥0) : ℝ) * s)) := by
                rw [← Finset.sum_div]
                have hsum_sq :
                    ∑ k : ι, (s * (v : ℝ) * hA.isHermitian.eigenvalues k) ^ 2 =
                      s ^ 2 * (v : ℝ) ^ 2 * (A * A).trace := by
                  rw [hA.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
                rw [hsum_sq]; push_cast; rw [Real.coe_toNNReal _ htr_nonneg]
                have hden' : 1 - 2 * (v : ℝ) * ‖A‖ * s ≠ 0 := by linarith
                have hden'' : 1 - 2 * s * (v : ℝ) * ‖A‖ ≠ 0 := hden.ne'
                field_simp

end GaussianLinearization

/-! ### 2. Hsu–Kakade–Zhang tail inequalities for PSD quadratic forms -/

section TailBounds

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}

private lemma two_mul_v_sqrt_eq {v : ℝ≥0} {a t : ℝ} (ha : 0 ≤ a) :
    √(2 * ((2 * v ^ 2 * Real.toNNReal a : ℝ≥0) : ℝ) * t) = (v : ℝ) * (2 * √(a * t)) := by
  push_cast
  rw [Real.coe_toNNReal _ ha,
    show 2 * (2 * (v : ℝ) ^ 2 * a) * t = (2 * (v : ℝ)) ^ 2 * (a * t) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- **Hsu–Kakade–Zhang spectral upper-tail inequality for PSD sub-Gaussian quadratic forms**:
for mutually independent `v`-sub-Gaussian variables `X : ι → Ω → ℝ`, positive semidefinite
`A : Matrix ι ι ℝ`, and `t ≥ 0`, the tail probability of exceeding
`v * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t)` is at most `exp (-t)`. -/
theorem iIndepFun.measureReal_quadForm_gt_le_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) <
        quadForm A X ω} ≤ Real.exp (-t) := by
  have hq := (hindep.hasSubGammaMGF_quadForm_sub_mul_trace_of_hasSubgaussianMGF
    hX hA).measureReal_gt_quantile_le ht
  rw [two_mul_v_sqrt_eq hA.isHermitian.trace_mul_self_nonneg] at hq
  push_cast at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

/-- **Weak-threshold spectral Hsu–Kakade–Zhang inequality**: when `0 < v` and `A ≠ 0` (positive
semidefinite), for every `t ≥ 0`, the probability that `quadForm A X ω` is at least
`v * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t)` is at most `exp (-t)`. -/
theorem iIndepFun.measureReal_quadForm_ge_le_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hv : 0 < v) (hA0 : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) ≤
        quadForm A X ω} ≤ Real.exp (-t) := by
  have htr_pos : 0 < (A * A).trace := lt_of_le_of_ne hA.isHermitian.trace_mul_self_nonneg
    (Ne.symm (hA.isHermitian.trace_mul_self_eq_zero_iff.not.mpr hA0))
  have hv_pos : 0 < (2 * v ^ 2 * Real.toNNReal (A * A).trace : ℝ≥0) :=
    mul_pos (mul_pos zero_lt_two (pow_pos hv 2)) (Real.toNNReal_pos.mpr htr_pos)
  have hq := (hindep.hasSubGammaMGF_quadForm_sub_mul_trace_of_hasSubgaussianMGF
    hX hA).measureReal_ge_quantile_le (Or.inl hv_pos) ht
  rw [two_mul_v_sqrt_eq hA.isHermitian.trace_mul_self_nonneg] at hq
  push_cast at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith

end TailBounds

section TraceTailBounds

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

/-- **Trace-only Hsu–Kakade–Zhang upper-tail inequality for PSD sub-Gaussian quadratic forms**:
for mutually independent `v`-sub-Gaussian variables `X : ι → Ω → ℝ`, positive semidefinite
`A : Matrix ι ι ℝ`, and `t ≥ 0`,
`μ.real {ω | v * A.trace * (1 + 2 * √t + 2 * t) < quadForm A X ω} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_quadForm_gt_trace_mul_le_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) < quadForm A X ω} ≤ Real.exp (-t) := by
  classical
  let _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hmaj :
      (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) ≤
        (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) := by
    rw [mul_assoc (v : ℝ) A.trace]
    exact mul_le_mul_of_nonneg_left (trace_add_hkz_le_trace_mul hA ht) v.coe_nonneg
  have hsub : {ω | (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) < quadForm A X ω} ⊆
      {ω | (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) < quadForm A X ω} :=
    fun _ hω ↦ hmaj.trans_lt hω
  exact (measureReal_mono hsub).trans
    (hindep.measureReal_quadForm_gt_le_of_hasSubgaussianMGF hX hA ht)

/-- **Weak-inequality trace-only HKZ bound under strict threshold slack**: for any `M : ℝ`
strictly exceeding `v * A.trace * (1 + 2 * √t + 2 * t)` (`t ≥ 0`),
`μ.real {ω | M ≤ quadForm A X ω} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_quadForm_ge_of_gt_trace_mul_le_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {t M : ℝ} (ht : 0 ≤ t) (hM : (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) < M) :
    μ.real {ω | M ≤ quadForm A X ω} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hsub : {ω | M ≤ quadForm A X ω} ⊆
      {ω | (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) < quadForm A X ω} :=
    fun _ hω ↦ hM.trans_le hω
  exact (measureReal_mono hsub).trans
    (hindep.measureReal_quadForm_gt_trace_mul_le_of_hasSubgaussianMGF hX hA ht)

/-- **Weak-inequality trace-only HKZ bound under positive trace scale**: when `0 < v * A.trace`
and `0 ≤ t`,
`μ.real {ω | v * A.trace * (1 + 2 * √t + 2 * t) ≤ quadForm A X ω} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_quadForm_ge_trace_mul_le_of_hasSubgaussianMGF
    {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hvA : 0 < (v : ℝ) * A.trace) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) ≤ quadForm A X ω} ≤ Real.exp (-t) := by
  classical
  let _ : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hv_pos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    simp [hv0] at hvA
  have hA0 : A ≠ 0 := by
    intro h0
    simp [h0] at hvA
  have hmaj :
      (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) ≤
        (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) := by
    rw [mul_assoc (v : ℝ) A.trace]
    exact mul_le_mul_of_nonneg_left (trace_add_hkz_le_trace_mul hA ht) v.coe_nonneg
  have hsub : {ω | (v : ℝ) * A.trace * (1 + 2 * √t + 2 * t) ≤ quadForm A X ω} ⊆
      {ω | (v : ℝ) * (A.trace + 2 * √((A * A).trace * t) + 2 * ‖A‖ * t) ≤ quadForm A X ω} :=
    fun _ hω ↦ hmaj.trans hω
  exact (measureReal_mono hsub).trans
    (hindep.measureReal_quadForm_ge_le_of_hasSubgaussianMGF hX hA hv_pos hA0 ht)

end TraceTailBounds

/-! ### 3. Hilbert-space Gram matrix and weighted vector-sum norm corollaries -/

section HilbertVectorSum

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The trace of `Matrix.gram ℝ u` equals `∑ i, ‖u i‖ ^ 2`. -/
@[simp, grind =]
theorem trace_gram [Fintype ι] (u : ι → H) :
    (Matrix.gram ℝ u).trace = ∑ i : ι, ‖u i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.gram_apply, real_inner_self_eq_norm_sq]

/-- Squared-norm expansion of a weighted vector sum as the quadratic form of `Matrix.gram ℝ u`:
`‖∑ i, X i ω • u i‖ ^ 2 = quadForm (Matrix.gram ℝ u) X ω`. -/
theorem norm_sq_sum_smul_eq_quadForm {Ω : Type*} [Fintype ι] (u : ι → H) (X : ι → Ω → ℝ)
    (ω : Ω) :
    ‖∑ i : ι, X i ω • u i‖ ^ 2 = quadForm (Matrix.gram ℝ u) X ω := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, quadForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, Matrix.gram_apply]
  ring

/-- **Hsu–Kakade–Zhang Hilbert-space vector-sum squared-norm upper-tail inequality**: for any real
inner product space `H`, finite family `u : ι → H`, mutually independent `v`-sub-Gaussian variables
`X : ι → Ω → ℝ`, and `t ≥ 0`,
`μ.real {ω | v * (∑ i, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t) < ‖∑ i, X i ω • u i‖ ^ 2} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_norm_sq_sum_smul_gt_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    (u : ι → H) {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * (∑ i : ι, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t) <
        ‖∑ i : ι, X i ω • u i‖ ^ 2} ≤ Real.exp (-t) := by
  have hq := hindep.measureReal_quadForm_gt_trace_mul_le_of_hasSubgaussianMGF hX
    (Matrix.posSemidef_gram ℝ u) ht
  rw [trace_gram] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, norm_sq_sum_smul_eq_quadForm]

/-- **Weak-inequality Hilbert-space vector-sum squared-norm bound under strict threshold slack**:
for any `M : ℝ` strictly exceeding `v * (∑ i, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t)` (`t ≥ 0`),
`μ.real {ω | M ≤ ‖∑ i, X i ω • u i‖ ^ 2} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_norm_sq_sum_smul_ge_of_gt_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    (u : ι → H) {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) {t M : ℝ} (ht : 0 ≤ t)
    (hM : (v : ℝ) * (∑ i : ι, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t) < M) :
    μ.real {ω | M ≤ ‖∑ i : ι, X i ω • u i‖ ^ 2} ≤ Real.exp (-t) := by
  have hq := hindep.measureReal_quadForm_ge_of_gt_trace_mul_le_of_hasSubgaussianMGF hX
    (Matrix.posSemidef_gram ℝ u) ht (by rwa [trace_gram])
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, norm_sq_sum_smul_eq_quadForm]

/-- **Weak-inequality Hilbert-space vector-sum squared-norm bound under positive variance scale**:
when `0 < v * ∑ i, ‖u i‖ ^ 2` and `0 ≤ t`,
`μ.real {ω | v * (∑ i, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t) ≤ ‖∑ i, X i ω • u i‖ ^ 2} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_norm_sq_sum_smul_ge_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    (u : ι → H) {X : ι → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) (hvu : 0 < (v : ℝ) * ∑ i : ι, ‖u i‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (v : ℝ) * (∑ i : ι, ‖u i‖ ^ 2) * (1 + 2 * √t + 2 * t) ≤
        ‖∑ i : ι, X i ω • u i‖ ^ 2} ≤ Real.exp (-t) := by
  have hq := hindep.measureReal_quadForm_ge_trace_mul_le_of_hasSubgaussianMGF hX
    (Matrix.posSemidef_gram ℝ u) (by rwa [trace_gram]) ht
  rw [trace_gram] at hq
  refine (le_of_eq ?_).trans hq
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, norm_sq_sum_smul_eq_quadForm]

end HilbertVectorSum

/-! ### 4. Nontrivial non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active non-Gaussian `Fin 2` Rademacher witness on `EuclideanSpace ℝ (Fin 2)`: independent
Rademacher coordinates satisfy the `1`-sub-Gaussian HKZ Hilbert-space vector-sum bound for
orthogonal vectors of squared norms `1` and `4` (trace `5`), while being genuinely non-Gaussian
(supported on `{-1, 1}` rather than having unbounded Gaussian support). -/
theorem exists_nontrivial_hkz_rademacher_vector_sum_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : Nontrivial H)
      (X : Fin 2 → Ω → ℝ) (u : Fin 2 → H),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, HasSubgaussianMGF (X i) 1 μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1) ∧
        (∑ i : Fin 2, ‖u i‖ ^ 2) = 5 ∧
        μ.real {ω | (5 : ℝ) * (1 + 2 * √1 + 2 * 1) ≤ ‖∑ i : Fin 2, X i ω • u i‖ ^ 2} ≤
          Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin 2) : HasLaw (X i) TauCeti.Probability.rademacherMeasure μ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hsub (i : Fin 2) : HasSubgaussianMGF (X i) 1 μ :=
    hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw i)
  have hrad (i : Fin 2) : ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw i).map_eq
  have hsum_norm : ∑ i : Fin 2, ‖u i‖ ^ 2 = 5 := by
    rw [Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    norm_num
  have htail := hindep.measureReal_norm_sq_sum_smul_ge_le_of_hasSubgaussianMGF u hsub
    (by rw [hsum_norm]; norm_num) (t := 1) zero_le_one
  rw [hsum_norm, NNReal.coe_one, one_mul] at htail
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, EuclideanSpace ℝ (Fin 2), inferInstance,
    inferInstance, inferInstance, X, u, inferInstance, hindep, hsub, hrad, hsum_norm, htail,
    Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- Sharpness witness for the strict-inequality / positivity guard: for `A = 0` on a nontrivial
`Fin 2` Rademacher probability space, the weak-inequality event
`{ω | 1 * (0 : Matrix (Fin 2) (Fin 2) ℝ).trace * (1 + 2 * √1 + 2 * 1) ≤ quadForm 0 X ω}`
equals `Set.univ` and has probability `1 > exp (-1)`, so the weak bound fails without strict slack
or a positivity assumption. -/
theorem exists_nontrivial_hkz_zero_matrix_weak_tail_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (X : Fin 2 → Ω → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, HasSubgaussianMGF (X i) 1 μ) ∧
        A.PosSemidef ∧
        Real.exp (-1) <
          μ.real {ω | (1 : ℝ) * A.trace * (1 + 2 * √1 + 2 * 1) ≤ quadForm A X ω} := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hsub (i : Fin 2) : HasSubgaussianMGF (X i) 1 μ :=
    hasSubgaussianMGF_of_hasLaw_rademacherMeasure
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, μ, X, 0, inferInstance, hindep, hsub,
    Matrix.PosSemidef.zero, ?_⟩
  have hset : {ω | (1 : ℝ) * (0 : Matrix (Fin 2) (Fin 2) ℝ).trace * (1 + 2 * √1 + 2 * 1) ≤
      quadForm (0 : Matrix (Fin 2) (Fin 2) ℝ) X ω} = Set.univ := by
    ext ω; simp
  rw [hset, probReal_univ]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

end Witnesses

end ProbabilityTheory

end
