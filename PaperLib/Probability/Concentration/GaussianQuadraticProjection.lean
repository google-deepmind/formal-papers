/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic
import PaperLib.Probability.Concentration.GaussianBilinearCompression
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail

/-!
# Gaussian Quadratic Forms and Quadratic Projection Norm Tails

This module establishes exponential upper-tail inequalities for three related Gaussian quadratic
functionals, proved under standard Lean axioms:

1. **Parametric chi-squared upper-tail bounds**: sharp Cramér–Chernoff upper-tail inequalities
   for sums of squares of mutually independent standard Gaussian random variables (including empty
   index sets) and their product-measure specialization.
2. **Parametric PSD Gaussian quadratic-form tail bounds**: exponential-tilt and trace-optimized
   upper-tail inequalities for positive-semidefinite quadratic forms of independent standard
   Gaussian vectors over arbitrary finite index types.
3. **Quadratic Gaussian projection norm tail bounds**: homogeneous concentration inequalities for
   matrix-weighted and diagonally weighted empirical quadratic Gaussian projections under
   `jlGaussianMatrixMeasure`, together with a private non-vacuity and boundary-sharpness check.

## Main results

* `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussianReal_ge_le_exp`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_sq_gaussianReal_gt_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sum_sq_pi_ge_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_sum_sq_pi_gt_le_exp`
* `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_ge_le_rpow_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_gt_le_rpow_mul_exp`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_ge_le_of_trace_le`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_gt_le_of_trace_le`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_ge_le_exp_of_trace_le`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_pi_ge_le_exp`
* `PaperLib.ProbabilityTheory.measureReal_matrix_gaussianProjection_norm_gt_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_diag_gaussianProjection_norm_gt_le_exp`

## References

* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*,
  Random Structures & Algorithms 22 (2003), no. 1, 60–65, `doi:10.1002/rsa.10073`.
* B. Laurent and P. Massart, *Adaptive estimation of a quadratic functional by model selection*,
  Ann. Statist. 28 (2000), no. 5, 1302–1338, `doi:10.1214/aos/1015957395`.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018, `doi:10.1017/9781108231596`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* Stanislav Budzinskiy, *When big data actually are low-rank, or entrywise approximation of
  certain function-generated matrices*, arXiv:2407.03250 (2024) (source licensed under CC BY
  4.0).

## Tags

chi-squared tail, Gaussian quadratic form, Chernoff bound, Gaussian random projection
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Parametric chi-squared upper tail bounds -/

section ParametricChiSquaredTail

/-- **Sharp Cramér–Chernoff chi-squared upper tail bound (weak threshold)**: for any finite index
type `ι` (including empty `ι`), mutually independent standard normal random variables
`(Z i)` on `(Ω, P)`, and `c ≥ 1`,
`P.real {ω | c * card ι ≤ ∑ i, Z i ω ^ 2} ≤ exp (-card ι * (c - 1 - log c) / 2)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussianReal_ge_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal (0 : ℝ) 1) P)
    {c : ℝ} (hc : 1 ≤ c) :
    P.real {ω | c * (Fintype.card ι : ℝ) ≤ ∑ i : ι, Z i ω ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (c - 1 - Real.log c) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hc_inv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  set lam : ℝ := (1 - c⁻¹) / 2
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  let α : ι → ℝ := fun _ ↦ 1
  let β : ι → ℝ := fun _ ↦ 0
  have hα : ∀ i : ι, 0 ≤ α i := fun _ ↦ zero_le_one
  have hα_norm : ‖α‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [α]
  have hlam_norm : 2 * ‖α‖ * lam < 1 := by
    have h2lam : 2 * lam = 1 - c⁻¹ := by dsimp [lam]; ring
    nlinarith
  have hlam_i : ∀ i : ι, 2 * α i * lam < 1 := fun _ ↦ by
    dsimp [α, lam]
    linarith
  have hint_raw :=
    (iIndepFun.integral_exp_sum_quad_add_linear_gaussianReal_le
      hindep hZ (β := β) hα hlam0 hlam_norm).left
  let S : Ω → ℝ := fun ω ↦ ∑ i : ι, Z i ω ^ 2
  have hint_S : Integrable (fun ω ↦ Real.exp (lam * S ω)) P := by
    refine hint_raw.congr (.of_forall fun ω ↦ ?_)
    simp [α, β, S]
  have hmarkov : P.real {ω | c * (Fintype.card ι : ℝ) ≤ S ω} ≤
      Real.exp (-lam * (c * (Fintype.card ι : ℝ))) * mgf S P lam :=
    measure_ge_le_exp_mul_mgf (c * (Fintype.card ι : ℝ)) hlam0 hint_S
  let Y : Ω → ℝ := fun ω ↦ lam * ∑ i : ι, α i * Z i ω ^ 2 + ∑ i : ι, β i * Z i ω
  have hmgf_eq : mgf S P lam = mgf Y P 1 := by
    simp only [mgf]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [Y, S, α, β]
  have hmgf_pos : 0 < mgf Y P 1 := by
    rw [← hmgf_eq]
    exact mgf_pos hint_S
  have hcgf := iIndepFun.cgf_sum_quad_add_linear_gaussianReal hindep hZ (α := α) (β := β)
    (lam := lam) hlam_i
  have hcgf_def : cgf Y P 1 = Real.log (mgf Y P 1) := rfl
  have hsum_zero : (∑ i : ι, β i ^ 2 / (1 - 2 * α i * lam)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [β]
  have hsum_log : (∑ i : ι, Real.log (1 - 2 * α i * lam)) =
      -(Fintype.card ι : ℝ) * Real.log c := by
    have hterm : ∀ i : ι, Real.log (1 - 2 * α i * lam) = -Real.log c := fun i ↦ by
      have h1 : 1 - 2 * α i * lam = c⁻¹ := by dsimp [α, lam]; ring
      rw [h1, Real.log_inv]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hmgf_val : mgf S P lam = Real.exp ((Fintype.card ι : ℝ) * Real.log c / 2) := by
    rw [hmgf_eq, ← Real.exp_log hmgf_pos, ← hcgf_def]
    rw [hcgf, hsum_zero, mul_zero, zero_sub, hsum_log]
    congr 1
    ring
  have hexp_comb :
      Real.exp (-lam * (c * (Fintype.card ι : ℝ))) *
          Real.exp ((Fintype.card ι : ℝ) * Real.log c / 2) =
        Real.exp (-(Fintype.card ι : ℝ) * (c - 1 - Real.log c) / 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [lam]
    field_simp [hc_pos.ne']
    ring
  exact hmarkov.trans (by rw [hmgf_val, hexp_comb])

/-- **Sharp Cramér–Chernoff chi-squared upper tail bound (strict threshold)**: for any finite index
type `ι` (including empty `ι`), mutually independent standard normal random variables `(Z i)` on
`(Ω, P)`, and `c ≥ 1`,
`P.real {ω | c * card ι < ∑ i, Z i ω ^ 2} ≤ exp (-card ι * (c - 1 - log c) / 2)`. -/
theorem iIndepFun.measureReal_sum_sq_gaussianReal_gt_le_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal (0 : ℝ) 1) P)
    {c : ℝ} (hc : 1 ≤ c) :
    P.real {ω | c * (Fintype.card ι : ℝ) < ∑ i : ι, Z i ω ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (c - 1 - Real.log c) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (measureReal_mono fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans
    (iIndepFun.measureReal_sum_sq_gaussianReal_ge_le_exp hindep hZ hc)

/-- **Product-Gaussian chi-squared upper tail bound (weak threshold)**: for any finite index type
`ι` (including empty `ι`) and `c ≥ 1`, under the product standard normal measure on `ι → ℝ`,
`μ.real {s | c * card ι ≤ ∑ l, s l ^ 2} ≤ exp (-card ι * (c - 1 - log c) / 2)`. -/
theorem measureReal_sum_sq_pi_ge_le_exp
    {ι : Type*} [Fintype ι] {c : ℝ} (hc : 1 ≤ c) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {s | c * (Fintype.card ι : ℝ) ≤ ∑ l : ι, s l ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (c - 1 - Real.log c) / 2) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep : iIndepFun (fun (l : ι) (s : ι → ℝ) ↦ s l) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ l : ι, HasLaw (fun s : ι → ℝ ↦ s l) (gaussianReal (0 : ℝ) 1) μ := fun l ↦
    ⟨(measurable_pi_apply l).aemeasurable, (measurePreserving_eval _ l).map_eq⟩
  exact iIndepFun.measureReal_sum_sq_gaussianReal_ge_le_exp hindep hZ hc

/-- **Product-Gaussian chi-squared upper tail bound (strict threshold)**: for any finite index type
`ι` (including empty `ι`) and `c ≥ 1`, under the product standard normal measure on `ι → ℝ`,
`μ.real {s | c * card ι < ∑ l, s l ^ 2} ≤ exp (-card ι * (c - 1 - log c) / 2)`. -/
theorem measureReal_sum_sq_pi_gt_le_exp
    {ι : Type*} [Fintype ι] {c : ℝ} (hc : 1 ≤ c) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {s | c * (Fintype.card ι : ℝ) < ∑ l : ι, s l ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (c - 1 - Real.log c) / 2) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep : iIndepFun (fun (l : ι) (s : ι → ℝ) ↦ s l) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hZ : ∀ l : ι, HasLaw (fun s : ι → ℝ ↦ s l) (gaussianReal (0 : ℝ) 1) μ := fun l ↦
    ⟨(measurable_pi_apply l).aemeasurable, (measurePreserving_eval _ l).map_eq⟩
  exact iIndepFun.measureReal_sum_sq_gaussianReal_gt_le_exp hindep hZ hc

end ParametricChiSquaredTail

/-! ### 2. Parametric PSD Gaussian quadratic form tail bounds -/

section ParametricQuadFormTail

/-- **Parametric exponential-tilt tail bound for PSD Gaussian quadratic forms (weak threshold)**:
for any finite index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ`, `s ≥ 0` with
`2 * s * M.trace < 1`, and arbitrary `τ : ℝ`,
`μ.real {u | τ ≤ ∑ j, ∑ k, u j * M j k * u k} ≤ (1 - 2 * s * M.trace) ^ (-1 / 2) * exp (-s * τ)`.
-/
theorem measureReal_quadForm_pi_ge_le_rpow_mul_exp
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hsM : 2 * s * M.trace < 1) (τ : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ ≤ ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hM_herm : M.IsHermitian := hM.isHermitian
  let lam : ι → ℝ := hM_herm.eigenvalues
  have hlam_nn : ∀ i : ι, 0 ≤ lam i := hM.eigenvalues_nonneg
  have hlam_sum : ∑ i : ι, lam i = M.trace := by
    have htr_eq := hM_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr_eq
    exact htr_eq.symm
  have htr_nn : 0 ≤ M.trace := hlam_sum ▸ Finset.sum_nonneg fun i _ ↦ hlam_nn i
  let V : Matrix ι ι ℝ := (hM_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  have hVtV : Vᵀ * (Vᵀ)ᵀ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.prop
    simpa only [Matrix.transpose_transpose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hM_spec : M = V * Matrix.diagonal lam * Vᵀ := by
    have hs := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa only [V, lam, RCLike.ofReal_real_eq_id, Function.id_comp, Function.comp_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hquad_eq : ∀ u : ι → ℝ,
      (∑ j : ι, ∑ k : ι, u j * M j k * u k) = ∑ i : ι, lam i * (Vᵀ.mulVec u i) ^ 2 := fun u ↦ by
    have h1 : (∑ j : ι, ∑ k : ι, u j * M j k * u k) = dotProduct u (M.mulVec u) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, hM_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvec : u ᵥ* V = Vᵀ.mulVec u := (Matrix.mulVec_transpose V u).symm
    rw [hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rcases htr_nn.eq_or_lt' with htr0 | htr_pos
  · have hlam_zero : ∀ i : ι, lam i = 0 := fun i ↦ by
      have hle : lam i ≤ ∑ j : ι, lam j :=
        Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)
      linarith [hlam_nn i, hlam_sum, htr0]
    have hquad_zero : ∀ u : ι → ℝ, (∑ j : ι, ∑ k : ι, u j * M j k * u k) = 0 := fun u ↦ by
      rw [hquad_eq u]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hlam_zero i, zero_mul]
    simp_rw [hquad_zero]
    rw [show (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) = 1 by
      rw [htr0, mul_zero, sub_zero, Real.one_rpow], one_mul]
    rcases le_or_gt τ 0 with hτ0 | hτ_pos
    · have hle_one : μ.real {u : ι → ℝ | τ ≤ 0} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))
      exact hle_one.trans (Real.one_le_exp (by nlinarith))
    · have hemp : {u : ι → ℝ | τ ≤ 0} = ∅ := by
        ext u
        simp [hτ_pos]
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le
  · have hmap : μ.map Vᵀ.mulVec = μ := map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hVtV
    let Qform : (ι → ℝ) → ℝ := fun u ↦ ∑ j : ι, ∑ k : ι, u j * M j k * u k
    let X : (ι → ℝ) → ℝ := fun c ↦ ∑ i : ι, lam i * (c i) ^ 2
    have hQ_comp : Qform = X ∘ Vᵀ.mulVec := funext hquad_eq
    have hmeasV : Measurable Vᵀ.mulVec :=
      Measurable.of_eval fun _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hmeasX : Measurable X := by fun_prop
    have hlam_le : ∀ i : ι, lam i ≤ M.trace := fun i ↦
      hlam_sum ▸ Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)
    have hlam_norm_le : ‖lam‖ ≤ M.trace :=
      (pi_norm_le_iff_of_nonneg htr_pos.le).mpr fun i ↦ by
        rw [Real.norm_of_nonneg (hlam_nn i)]
        exact hlam_le i
    have hs_norm : 2 * ‖lam‖ * s < 1 :=
      (by nlinarith : 2 * ‖lam‖ * s ≤ 2 * s * M.trace).trans_lt hsM
    have hs_i : ∀ i : ι, 2 * lam i * s < 1 := fun i ↦
      (by nlinarith [hlam_le i] : 2 * lam i * s ≤ 2 * s * M.trace).trans_lt hsM
    have hindep : iIndepFun (fun (i : ι) (c : ι → ℝ) ↦ c i) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hz : ∀ i : ι, HasLaw (fun c : ι → ℝ ↦ c i) (gaussianReal (0 : ℝ) 1) μ := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hint_X_raw :=
      (iIndepFun.integral_exp_sum_quad_add_linear_gaussianReal_le
        hindep hz (β := fun _ ↦ 0) hlam_nn hs0 hs_norm).left
    have hint_X : Integrable (fun c : ι → ℝ ↦ Real.exp (s * X c)) μ := by
      refine hint_X_raw.congr (.of_forall fun c ↦ ?_)
      simp [X]
    have hint_Q : Integrable (fun u : ι → ℝ ↦ Real.exp (s * Qform u)) μ := by
      have h1 : Integrable (fun c : ι → ℝ ↦ Real.exp (s * X c)) (μ.map Vᵀ.mulVec) := by
        rwa [hmap]
      have h2 : Integrable (fun u : ι → ℝ ↦ Real.exp (s * X (Vᵀ.mulVec u))) μ :=
        (integrable_map_measure (hmeasX.const_mul s).exp.aestronglyMeasurable
          hmeasV.aemeasurable).mp h1
      exact h2.congr (.of_forall fun u ↦ by simp only [Qform, X, hquad_eq u])
    have hmarkov : μ.real {u : ι → ℝ | τ ≤ Qform u} ≤
        Real.exp (-s * τ) * mgf Qform μ s :=
      measure_ge_le_exp_mul_mgf τ hs0 hint_Q
    have hmgf_eq : mgf Qform μ s = mgf X μ s := by
      rw [hQ_comp, ← mgf_map hmeasV.aemeasurable ((hmeasX.const_mul s).exp.aestronglyMeasurable),
        hmap]
    have hcgf := iIndepFun.cgf_sum_quad_add_linear_gaussianReal
      hindep hz (α := lam) (β := fun _ ↦ 0) (lam := s) hs_i
    let Y : (ι → ℝ) → ℝ := fun c ↦ s * ∑ i : ι, lam i * c i ^ 2 + ∑ i : ι, (0 : ℝ) * c i
    have hmgf_XY : mgf X μ s = mgf Y μ 1 := by
      simp only [mgf]
      refine integral_congr_ae (.of_forall fun c ↦ ?_)
      simp [X, Y]
    have hmgf_pos : 0 < mgf Y μ 1 := by
      rw [← hmgf_XY]
      exact mgf_pos hint_X
    have hcgf_def : cgf Y μ 1 = Real.log (mgf Y μ 1) := rfl
    have hmgf_val : mgf X μ s =
        Real.exp (-(1 / 2 : ℝ) * ∑ i : ι, Real.log (1 - 2 * lam i * s)) := by
      rw [hmgf_XY, ← Real.exp_log hmgf_pos, ← hcgf_def]
      rw [hcgf]
      congr 1
      have hzero : (∑ i : ι, (0 : ℝ) ^ 2 / (1 - 2 * lam i * s)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp
      rw [hzero, mul_zero, zero_sub]
      ring
    set θ : ℝ := 2 * s * M.trace
    have h1θ : 0 < 1 - θ := sub_pos.mpr hsM
    have hlog_conv : ∀ i : ι,
        (lam i / M.trace) * Real.log (1 - θ) ≤ Real.log (1 - 2 * lam i * s) := fun i ↦ by
      let x : ℝ := lam i / M.trace
      have hx0 : 0 ≤ x := div_nonneg (hlam_nn i) htr_pos.le
      have hx1 : x ≤ 1 := (div_le_one htr_pos).mpr (hlam_le i)
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 - θ)))
        (sub_nonneg.mpr hx1) hx0 (by ring)
      have harg : (1 - x) • (0 : ℝ) + x • Real.log (1 - θ) = x * Real.log (1 - θ) := by
        simp only [smul_eq_mul]
        ring
      have hrhs : (1 - x) • Real.exp (0 : ℝ) + x • Real.exp (Real.log (1 - θ)) =
          1 - 2 * lam i * s := by
        rw [Real.exp_zero, Real.exp_log h1θ]
        simp only [smul_eq_mul, x, θ]
        field_simp [htr_pos.ne']
        ring
      rw [harg, hrhs] at hconv
      have hlog := Real.log_le_log (Real.exp_pos _) hconv
      rwa [Real.log_exp] at hlog
    have hsum_log : Real.log (1 - θ) ≤ ∑ i : ι, Real.log (1 - 2 * lam i * s) := by
      have h1 : Real.log (1 - θ) = ∑ i : ι, (lam i / M.trace) * Real.log (1 - θ) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hlam_sum, div_self htr_pos.ne', one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun i _ ↦ hlog_conv i
    have hmgf_le : mgf X μ s ≤ (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) := by
      rw [hmgf_val, show (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) =
          Real.exp (-(1 / 2 : ℝ) * Real.log (1 - θ)) by
        rw [Real.rpow_def_of_pos h1θ]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      μ.real {u : ι → ℝ | τ ≤ Qform u} ≤ Real.exp (-s * τ) * mgf Qform μ s := hmarkov
      _ = Real.exp (-s * τ) * mgf X μ s := by rw [hmgf_eq]
      _ ≤ Real.exp (-s * τ) * (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      _ = (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) := by ring

/-- **Parametric exponential-tilt tail bound for PSD Gaussian quadratic forms (strict threshold)**:
for any finite index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ`, `s ≥ 0` with
`2 * s * M.trace < 1`, and arbitrary `τ : ℝ`,
`μ.real {u | τ < ∑ j, ∑ k, u j * M j k * u k} ≤ (1 - 2 * s * M.trace) ^ (-1 / 2) * exp (-s * τ)`.
-/
theorem measureReal_quadForm_pi_gt_le_rpow_mul_exp
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hsM : 2 * s * M.trace < 1) (τ : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ < ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) :=
  (measureReal_mono fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans
    (measureReal_quadForm_pi_ge_le_rpow_mul_exp hM hs0 hsM τ)

/-- **Trace-majorized exponential-tilt tail bound for PSD Gaussian quadratic forms (weak
threshold)**: for any finite index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ`,
trace majorant `T ≥ M.trace`, `s ≥ 0` with `2 * s * T < 1`, and arbitrary `τ : ℝ`,
`μ.real {u | τ ≤ ∑ j, ∑ k, u j * M j k * u k} ≤ (1 - 2 * s * T) ^ (-1 / 2) * exp (-s * τ)`. -/
theorem measureReal_quadForm_pi_ge_le_of_trace_le
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {T s : ℝ} (htr : M.trace ≤ T) (hs0 : 0 ≤ s) (hsT : 2 * s * T < 1) (τ : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ ≤ ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      (1 - 2 * s * T) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) := by
  have hsM : 2 * s * M.trace < 1 := (by nlinarith : 2 * s * M.trace ≤ 2 * s * T).trans_lt hsT
  have hrpow : (1 - 2 * s * M.trace) ^ (-1 / 2 : ℝ) ≤ (1 - 2 * s * T) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hsT) (by nlinarith) (by norm_num)
  exact (measureReal_quadForm_pi_ge_le_rpow_mul_exp hM hs0 hsM τ).trans
    (mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le)

/-- **Trace-majorized exponential-tilt tail bound for PSD Gaussian quadratic forms (strict
threshold)**: for any finite index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ`,
trace majorant `T ≥ M.trace`, `s ≥ 0` with `2 * s * T < 1`, and arbitrary `τ : ℝ`,
`μ.real {u | τ < ∑ j, ∑ k, u j * M j k * u k} ≤ (1 - 2 * s * T) ^ (-1 / 2) * exp (-s * τ)`. -/
theorem measureReal_quadForm_pi_gt_le_of_trace_le
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {T s : ℝ} (htr : M.trace ≤ T) (hs0 : 0 ≤ s) (hsT : 2 * s * T < 1) (τ : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ < ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      (1 - 2 * s * T) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) :=
  (measureReal_mono fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans
    (measureReal_quadForm_pi_ge_le_of_trace_le hM htr hs0 hsT τ)

/-- **Trace-majorized Cramér–Chernoff tail bound for PSD Gaussian quadratic forms**: for any finite
index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ`, `0 < T` with `M.trace ≤ T`, and
`T ≤ τ`,
`μ.real {u | τ ≤ ∑ j, ∑ k, u j * M j k * u k} ≤ exp (-(τ / T - 1 - log (τ / T)) / 2)`. -/
theorem measureReal_quadForm_pi_ge_le_exp_of_trace_le
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {T τ : ℝ} (hT : 0 < T) (htr : M.trace ≤ T) (hτ : T ≤ τ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ ≤ ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      Real.exp (-(τ / T - 1 - Real.log (τ / T)) / 2) := by
  have hτ_pos : 0 < τ := hT.trans_le hτ
  have hdiv_pos : 0 < T / τ := div_pos hT hτ_pos
  have hdiv_le : T / τ ≤ 1 := (div_le_one hτ_pos).mpr hτ
  set s : ℝ := (1 - T / τ) / (2 * T)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hdiv_le) (by positivity)
  have h2sT : 2 * s * T = 1 - T / τ := by
    dsimp [s]
    field_simp [hT.ne']
  have hsT : 2 * s * T < 1 := by linarith
  have hrhs : (1 - 2 * s * T) ^ (-1 / 2 : ℝ) * Real.exp (-s * τ) =
      Real.exp (-(τ / T - 1 - Real.log (τ / T)) / 2) := by
    have h1sub : 1 - 2 * s * T = T / τ := by linarith
    have hsτ : -s * τ = -(τ / T - 1) / 2 := by
      dsimp [s]
      field_simp [hT.ne', hτ_pos.ne']
    rw [h1sub, Real.rpow_def_of_pos hdiv_pos, ← Real.exp_add, hsτ,
      show Real.log (T / τ) = -Real.log (τ / T) by
        rw [Real.log_div hT.ne' hτ_pos.ne', Real.log_div hτ_pos.ne' hT.ne']; ring]
    congr 1
    ring
  exact (measureReal_quadForm_pi_ge_le_of_trace_le hM htr hs0 hsT τ).trans_eq hrhs

/-- **Trace-normalized Cramér–Chernoff tail bound for PSD Gaussian quadratic forms**: for any
finite index type `ι`, positive-semidefinite matrix `M : Matrix ι ι ℝ` with `0 < M.trace`, and
`M.trace ≤ τ`,
`μ.real {u | τ ≤ ∑ j, ∑ k, u j * M j k * u k} ≤ exp (-(τ / M.trace - 1 - log (τ / M.trace)) / 2)`.
-/
theorem measureReal_quadForm_pi_ge_le_exp
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hM_tr : 0 < M.trace) {τ : ℝ} (hτ : M.trace ≤ τ) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {u | τ ≤ ∑ j : ι, ∑ k : ι, u j * M j k * u k} ≤
      Real.exp (-(τ / M.trace - 1 - Real.log (τ / M.trace)) / 2) :=
  measureReal_quadForm_pi_ge_le_exp_of_trace_le hM hM_tr le_rfl hτ

end ParametricQuadFormTail

/-! ### 3. Matrix and diagonal quadratic Gaussian projection norm tail bounds -/

section QuadraticGaussianProjectionTail

private lemma measureReal_preimage_eq_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {Y : Ω → α} {ν : Measure α}
    (hY : HasLaw Y ν μ) {s : Set α} (hs : MeasurableSet s) :
    μ.real (Y ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← hY.map_eq,
    Measure.map_apply_of_aemeasurable hY.aemeasurable hs]

private lemma exists_orthogonal_col_zero_eq {d : ℕ}
    {w : EuclideanSpace ℝ (Fin (d + 1))} (hw : ‖w‖ = 1) :
    ∃ Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ ∀ q : Fin (d + 1), Q q 0 = w q := by
  let s : Set (Fin (d + 1)) := {0}
  let v₀ : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ w
  have horth : Orthonormal ℝ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    have hij : (⟨i, hi⟩ : s) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, v₀, real_inner_self_eq_norm_sq, hw, one_pow]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (d + 1)))
  have hb0 : b 0 = w := hb 0 (Set.mem_singleton 0)
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun q k ↦ b k q
  have hQtQ : Qᵀ * Q = 1 := by
    have hb_orth := orthonormal_iff_ite.mp b.orthonormal
    ext j k
    have hjk := hb_orth j k
    rw [PiLp.inner_apply] at hjk
    have hsum : (Qᵀ * Q) j k = ∑ q : Fin (d + 1), ⟪(b j).ofLp q, (b k).ofLp q⟫ := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
    rw [hsum, hjk, Matrix.one_apply]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  exact ⟨Q, hQQt, hQtQ, fun q ↦ by simp [Q, hb0]⟩

private lemma map_uncurry_jlGaussianMatrixMeasure (r d : ℕ) :
    (jlGaussianMatrixMeasure r d).map Function.uncurry =
      Measure.pi fun _ : Fin r × Fin d ↦ gaussianReal (0 : ℝ) 1 := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_uncurry :
      Measurable (Function.uncurry : (Fin r → Fin d → ℝ) → Fin r × Fin d → ℝ) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.snd).comp (measurable_pi_apply p.fst)
  have hmeas_pi : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi hs
  rw [Measure.map_apply hmeas_uncurry hmeas_pi]
  have hpre : Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi fun l : Fin r ↦ Set.univ.pi fun j : Fin d ↦ s (l, j) := by
    ext y
    simp [Set.mem_pi, Prod.forall]
  rw [hpre, jlGaussianMatrixMeasure_def, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin r × Fin d ↦ gaussianReal (0 : ℝ) 1 (s p)).symm

private lemma hasLaw_weighted_col_sum_jlGaussianMatrixMeasure
    {r d : ℕ} {shat : EuclideanSpace ℝ (Fin r)} (hshat : ‖shat‖ = 1) :
    HasLaw (fun (y : Fin r → Fin d → ℝ) (j : Fin d) ↦ ∑ l : Fin r, shat l * y l j)
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) (jlGaussianMatrixMeasure r d) := by
  let L : Matrix (Fin d) (Fin r × Fin d) ℝ :=
    Matrix.of fun j p ↦ if j = p.snd then shat p.fst else 0
  have hshat_sq : ∑ l : Fin r, (shat l) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq shat
    rw [hshat, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have hL : L * Lᵀ = 1 := by
    ext j₁ j₂
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [Matrix.one_apply_eq]
      have hinner : ∀ l : Fin r,
          (∑ k : Fin d, (if j₁ = k then shat l else 0) * (if j₁ = k then shat l else 0)) =
            (shat l) ^ 2 := fun l ↦ by
        have hterm : ∀ k : Fin d,
            (if j₁ = k then shat l else 0) * (if j₁ = k then shat l else 0) =
              if k = j₁ then (shat l) ^ 2 else 0 := fun k ↦ by
          by_cases hk : k = j₁
          · subst hk; simp [sq]
          · have hjk : j₁ ≠ k := Ne.symm hk
            simp [hk, hjk]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
        simp
      rw [Finset.sum_congr rfl fun l _ ↦ hinner l]
      exact hshat_sq
    · rw [Matrix.one_apply_ne hj]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : j₁ = k
      · subst hk
        simp [Ne.symm hj]
      · simp [hk]
  have hmeas_uncurry :
      Measurable (Function.uncurry : (Fin r → Fin d → ℝ) → Fin r × Fin d → ℝ) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.snd).comp (measurable_pi_apply p.fst)
  have hmeasL : Measurable L.mulVec :=
    Measurable.of_eval fun _ ↦
      Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.mul (measurable_pi_apply p)
  have hcomp : (fun (y : Fin r → Fin d → ℝ) (j : Fin d) ↦ ∑ l : Fin r, shat l * y l j) =
      L.mulVec ∘ Function.uncurry := by
    funext y j
    simp only [Function.comp_apply, L, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hterm : ∀ k : Fin d,
        (if j = k then shat l else 0) * Function.uncurry y (l, k) =
          if k = j then shat l * y l j else 0 := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp
      · have hjk : j ≠ k := Ne.symm hk
        simp [hk, hjk]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp
  refine ⟨by rw [hcomp]; exact (hmeasL.comp hmeas_uncurry).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hmeasL hmeas_uncurry, map_uncurry_jlGaussianMatrixMeasure,
    map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hL]

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_matrix_gaussianProjection_unit_gt_le_exp
    {κ : Type*} [Fintype κ] {r d : ℕ} (hr : 1 ≤ r) {c₁ c₂ θ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (A : Matrix κ (Fin (d + 1)) ℝ) (w : EuclideanSpace ℝ (Fin (d + 1)))
    (hA : ‖A‖ = 1) (hw : ‖w‖ = 1) :
    (jlGaussianMatrixMeasure r (d + 1)).real
        {G | c₁ + c₂ <
          ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
            ∑ l : Fin r, (1 / (r : ℝ)) *
              (∑ p : Fin (d + 1), G l p * w p) * G l q))‖} ≤
      Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) +
        (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hc₁_pos : (0 : ℝ) < c₁ := zero_lt_one.trans_le hc₁
  obtain ⟨Q, hQQt, hQtQ, hQ0⟩ := exists_orthogonal_col_zero_eq hw
  let T : (Fin r → Fin (d + 1) → ℝ) → (Fin r → Fin (d + 1) → ℝ) := fun H l ↦ Q.mulVec (H l)
  have hmeasQ : Measurable Q.mulVec :=
    Measurable.of_eval fun _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hmeasT : Measurable T :=
    Measurable.of_eval fun l ↦ hmeasQ.comp (measurable_pi_apply l)
  have hmapT : (jlGaussianMatrixMeasure r (d + 1)).map T = jlGaussianMatrixMeasure r (d + 1) := by
    rw [jlGaussianMatrixMeasure_def]
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin r ↦
      Measure.pi fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1) (f := fun _ ↦ Q.mulVec)
      (fun _ ↦ hmeasQ.aemeasurable)
    simpa only [T, map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hQQt] using hpi
  let Φ : (Fin r → Fin (d + 1) → ℝ) → EuclideanSpace ℝ κ := fun G ↦
    A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
      ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), G l p * w p) * G l q))
  have hmeasΦ : Measurable Φ := by
    refine A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun q ↦ ?_)
    fun_prop
  have hmeas_evt : MeasurableSet {G : Fin r → Fin (d + 1) → ℝ | c₁ + c₂ < ‖Φ G‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hmeasΦ)
  have hlawT :
      HasLaw T (jlGaussianMatrixMeasure r (d + 1)) (jlGaussianMatrixMeasure r (d + 1)) :=
    ⟨hmeasT.aemeasurable, hmapT⟩
  rw [← measureReal_preimage_eq_of_hasLaw hlawT hmeas_evt]
  let μs : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ gaussianReal (0 : ℝ) 1
  let μy : Measure (Fin r → Fin d → ℝ) := jlGaussianMatrixMeasure r d
  let eRow := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  let eArr := MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin r)
  let splitMap : (Fin r → Fin (d + 1) → ℝ) → (Fin r → ℝ) × (Fin r → Fin d → ℝ) :=
    fun H ↦ eArr (fun l ↦ eRow (H l))
  have hmeas_split : Measurable splitMap :=
    eArr.measurable.comp (Measurable.of_eval fun l ↦ eRow.measurable.comp (measurable_pi_apply l))
  have hmap_split : (jlGaussianMatrixMeasure r (d + 1)).map splitMap = μs.prod μy := by
    have hstep1 : (jlGaussianMatrixMeasure r (d + 1)).map (fun H l ↦ eRow (H l)) =
        Measure.pi fun _ : Fin r ↦
          (gaussianReal (0 : ℝ) 1).prod
            (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) := by
      rw [jlGaussianMatrixMeasure_def, Measure.pi_map_pi (fun _ ↦ eRow.measurable.aemeasurable)]
      simp only [eRow, (measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ gaussianReal (0 : ℝ) 1) 0).map_eq]
    have hstep2 := (measurePreserving_arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin r)
      (fun _ ↦ gaussianReal (0 : ℝ) 1)
      (fun _ ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1)).map_eq
    have hcomp_split : splitMap = eArr ∘ (fun H l ↦ eRow (H l)) := rfl
    have hmeas_rows : Measurable (fun (H : Fin r → Fin (d + 1) → ℝ) (l : Fin r) ↦ eRow (H l)) := by
      fun_prop
    rw [hcomp_split, ← Measure.map_map eArr.measurable hmeas_rows, hstep1]
    simpa only [eArr, μs, μy, jlGaussianMatrixMeasure_def] using hstep2
  have hlaw_split : HasLaw splitMap (μs.prod μy) (jlGaussianMatrixMeasure r (d + 1)) :=
    ⟨hmeas_split.aemeasurable, hmap_split⟩
  let Ψ : (Fin r → ℝ) × (Fin r → Fin d → ℝ) → EuclideanSpace ℝ κ := fun sy ↦
    A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
      ∑ j : Fin d, Q q j.succ * (∑ l : Fin r, sy.fst l * sy.snd l j)))
  have hΦ_decomp : ∀ H : Fin r → Fin (d + 1) → ℝ,
      Φ (T H) =
        ((∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ)) • A.toEuclideanLin w +
        (1 / (r : ℝ)) • Ψ (splitMap H) := fun H ↦ by
    have hsplit_fst : ∀ l : Fin r, (splitMap H).fst l = H l 0 := fun _ ↦ rfl
    have hsplit_snd : ∀ (l : Fin r) (j : Fin d), (splitMap H).snd l j = H l j.succ := fun _ _ ↦ rfl
    have hdot_w : ∀ l : Fin r, ∑ p : Fin (d + 1), T H l p * w p = H l 0 := fun l ↦ by
      have h1 : ∑ p : Fin (d + 1), T H l p * w p =
          ∑ k : Fin (d + 1), H l k * (Qᵀ * Q) 0 k := by
        simp only [T, Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.mul_apply,
          Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← hQ0 p]
        ring
      rw [h1, hQtQ]
      simp [Matrix.one_apply]
    let vVec : EuclideanSpace ℝ (Fin (d + 1)) :=
      WithLp.toLp 2 (fun q : Fin (d + 1) ↦
        ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), T H l p * w p) * T H l q)
    have hvVec : vVec =
        ((∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ)) • w +
        (1 / (r : ℝ)) • WithLp.toLp 2 (fun q : Fin (d + 1) ↦
          ∑ j : Fin d, Q q j.succ * ∑ l : Fin r, (splitMap H).fst l * (splitMap H).snd l j) := by
      apply PiLp.ext
      intro q
      simp only [vVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hsplit_fst, hsplit_snd, hdot_w]
      have hTHq : ∀ l : Fin r,
          T H l q = w q * H l 0 + ∑ j : Fin d, Q q j.succ * H l j.succ := fun l ↦ by
        simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hQ0 q]
      simp_rw [hTHq]
      have hinner_comm : (∑ l : Fin r, H l 0 * ∑ j : Fin d, Q q j.succ * H l j.succ) =
          ∑ j : Fin d, Q q j.succ * ∑ l : Fin r, H l 0 * H l j.succ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      calc
        (∑ l : Fin r, 1 / (r : ℝ) * H l 0 *
            (w q * H l 0 + ∑ j : Fin d, Q q j.succ * H l j.succ)) =
          (1 / (r : ℝ)) * ((∑ l : Fin r, (H l 0) ^ 2) * w q +
            ∑ l : Fin r, H l 0 * ∑ j : Fin d, Q q j.succ * H l j.succ) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (∑ l : Fin r, (H l 0) ^ 2) / (r : ℝ) * w q +
            (1 / (r : ℝ)) * ∑ j : Fin d, Q q j.succ * ∑ l : Fin r, H l 0 * H l j.succ := by
          rw [hinner_comm]
          ring
    calc
      Φ (T H) = A.toEuclideanLin vVec := rfl
      _ = ((∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ)) • A.toEuclideanLin w +
            (1 / (r : ℝ)) • Ψ (splitMap H) := by
          rw [hvVec, map_add, map_smul, map_smul]
  have hAw_norm : ‖A.toEuclideanLin w‖ ≤ 1 := by
    have hw_sq : ∑ q : Fin (d + 1), w q ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq w
      rw [hw, one_pow] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hA_sq : ∑ k : κ, ∑ q : Fin (d + 1), A k q ^ 2 = 1 := by
      rw [← Matrix.trace_transpose_mul_self_eq_sum_sq A,
        Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq A, hA, one_pow]
    have hnorm_sq : ‖A.toEuclideanLin w‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        (∑ k : κ, ‖(A.toEuclideanLin w).ofLp k‖ ^ 2)
          = ∑ k : κ, (∑ q : Fin (d + 1), A k q * w q) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ k : κ, (∑ q : Fin (d + 1), A k q ^ 2) * (∑ q : Fin (d + 1), w q ^ 2) :=
              Finset.sum_le_sum fun k _ ↦
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ A k q) (fun q ↦ w q)
        _ = ∑ k : κ, ∑ q : Fin (d + 1), A k q ^ 2 := by
              simp only [hw_sq, mul_one]
        _ = 1 := hA_sq
    nlinarith [norm_nonneg (A.toEuclideanLin w)]
  let E₁ : Set ((Fin r → ℝ) × (Fin r → Fin d → ℝ)) :=
    {sy | c₁ * (r : ℝ) < ∑ l : Fin r, (sy.fst l) ^ 2}
  let E₂ : Set ((Fin r → ℝ) × (Fin r → Fin d → ℝ)) :=
    {sy | (∑ l : Fin r, (sy.fst l) ^ 2 ≤ c₁ * (r : ℝ)) ∧ c₂ * (r : ℝ) < ‖Ψ sy‖}
  have hpre_sub : T ⁻¹' {G | c₁ + c₂ < ‖Φ G‖} ⊆ splitMap ⁻¹' (E₁ ∪ E₂) := fun H hH ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, E₁, E₂] at hH ⊢
    by_cases hs : c₁ * (r : ℝ) < ∑ l : Fin r, ((splitMap H).fst l) ^ 2
    · exact Or.inl hs
    · push Not at hs
      refine Or.inr ⟨hs, ?_⟩
      by_contra! hΨ_le
      have h1 : ‖((∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ)) • A.toEuclideanLin w‖ ≤
          c₁ := by
        have hdiv_nn : 0 ≤ (∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun l _ ↦ sq_nonneg _) hr_pos.le
        have hdiv_le : (∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ) ≤ c₁ :=
          (div_le_iff₀ hr_pos).mpr (by linarith)
        rw [norm_smul, Real.norm_of_nonneg hdiv_nn]
        nlinarith [norm_nonneg (A.toEuclideanLin w)]
      have h2 : ‖(1 / (r : ℝ)) • Ψ (splitMap H)‖ ≤ c₂ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ)),
          one_div, inv_mul_eq_div]
        exact (div_le_iff₀ hr_pos).mpr (by linarith)
      have h3 : ‖Φ (T H)‖ ≤ c₁ + c₂ := by
        rw [hΦ_decomp H]
        linarith [norm_add_le
          (((∑ l : Fin r, ((splitMap H).fst l) ^ 2) / (r : ℝ)) • A.toEuclideanLin w)
          ((1 / (r : ℝ)) • Ψ (splitMap H))]
      linarith
  have hmeas_sum_sq : Measurable (fun sy : (Fin r → ℝ) × (Fin r → Fin d → ℝ) ↦
      ∑ l : Fin r, (sy.fst l) ^ 2) :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_pi_apply l).comp measurable_fst).pow_const 2
  have hmeasΨ : Measurable Ψ := by
    refine A.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun q ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul ?_
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    exact ((measurable_pi_apply l).comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp measurable_snd))
  have hmeasE₁ : MeasurableSet E₁ := measurableSet_lt measurable_const hmeas_sum_sq
  have hmeasE₂ : MeasurableSet E₂ :=
    (measurableSet_le hmeas_sum_sq measurable_const).inter
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp hmeasΨ))
  have hE₁_bound : (μs.prod μy).real E₁ ≤
      Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) := by
    have hE₁_prod : E₁ =
        {s : Fin r → ℝ | c₁ * (Fintype.card (Fin r) : ℝ) < ∑ l : Fin r, (s l) ^ 2} ×ˢ
          Set.univ := by
      ext sy
      simp [E₁]
    rw [hE₁_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      ← Measure.real_def, probReal_univ (μ := μy), mul_one]
    simpa only [Fintype.card_fin] using measureReal_sum_sq_pi_gt_le_exp (ι := Fin r) hc₁
  have hE₂_bound : (μs.prod μy).real E₂ ≤
      (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
    let Q' : Matrix (Fin (d + 1)) (Fin d) ℝ := Matrix.of fun q j ↦ Q q j.succ
    let B : Matrix κ (Fin d) ℝ := A * Q'
    let M : Matrix (Fin d) (Fin d) ℝ := Bᵀ * B
    have hM_psd : M.PosSemidef := PaperLib.Matrix.posSemidef_transpose_mul_self_real B
    have hM_tr : M.trace ≤ 1 := by
      have hrow_le : ∀ k : κ, ∑ j : Fin d, B k j ^ 2 ≤ ∑ q : Fin (d + 1), A k q ^ 2 := fun k ↦ by
        have hBQ : ∀ j : Fin d, B k j = (Qᵀ *ᵥ A k) j.succ := fun j ↦ by
          simp only [B, Q', Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
        have hdrop : ∑ j : Fin d, (Qᵀ *ᵥ A k) j.succ ^ 2 ≤
            ∑ j' : Fin (d + 1), (Qᵀ *ᵥ A k) j' ^ 2 := by
          rw [Fin.sum_univ_succ]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have hQ_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by
          rw [Matrix.transpose_transpose]
          exact hQQt
        have hnorm_Q : ∑ j' : Fin (d + 1), (Qᵀ *ᵥ A k) j' ^ 2 =
            ∑ q : Fin (d + 1), A k q ^ 2 := by
          have h1 : ∑ j' : Fin (d + 1), (Qᵀ *ᵥ A k) j' ^ 2 =
              (A k) ⬝ᵥ (((Qᵀ)ᵀ * Qᵀ) *ᵥ A k) := by
            have h2 := PaperLib.Matrix.norm_toLp_mulVec_sq Qᵀ (A k)
            rw [EuclideanSpace.norm_sq_eq] at h2
            simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using h2
          rw [h1, hQ_orth, Matrix.one_mulVec]
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun q _ ↦ (sq (A k q)).symm
        calc
          ∑ j : Fin d, B k j ^ 2
              = ∑ j : Fin d, (Qᵀ *ᵥ A k) j.succ ^ 2 :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [hBQ j]
          _ ≤ ∑ j' : Fin (d + 1), (Qᵀ *ᵥ A k) j' ^ 2 := hdrop
          _ = ∑ q : Fin (d + 1), A k q ^ 2 := hnorm_Q
      calc
        M.trace = ∑ k : κ, ∑ j : Fin d, B k j ^ 2 :=
            Matrix.trace_transpose_mul_self_eq_sum_sq B
        _ ≤ ∑ k : κ, ∑ q : Fin (d + 1), A k q ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hrow_le k
        _ = (Aᵀ * A).trace := (Matrix.trace_transpose_mul_self_eq_sum_sq A).symm
        _ = ‖A‖ ^ 2 := Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq A
        _ = 1 := by rw [hA, one_pow]
    have hslice : ∀ s : Fin r → ℝ,
        μy (Prod.mk s ⁻¹' E₂) ≤
          ENNReal.ofReal ((1 - θ) ^ (-1 / 2 : ℝ) *
            Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)))) := fun s ↦ by
      by_cases hs_le : ∑ l : Fin r, (s l) ^ 2 ≤ c₁ * (r : ℝ)
      · let sVec : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 s
        by_cases hs0 : sVec = 0
        · have hs_coord : ∀ l : Fin r, s l = 0 := fun l ↦ by
            have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin r) ↦ x.ofLp l) hs0
            simpa [sVec] using h0
          have hemp : Prod.mk s ⁻¹' E₂ = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and, not_lt, E₂, Ψ]
            intro _
            have hzero : A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
                ∑ j : Fin d, Q q j.succ * ∑ l : Fin r, s l * y l j)) = 0 := by
              apply PiLp.ext
              intro k
              simp [hs_coord, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
                dotProduct]
            rw [hzero, norm_zero]
            exact (mul_pos hc₂ hr_pos).le
          rw [hemp, measure_empty]
          exact bot_le
        · have hs_pos : 0 < ‖sVec‖ := norm_pos_iff.mpr hs0
          have hs_sq_eq : ‖sVec‖ ^ 2 = ∑ l : Fin r, (s l) ^ 2 := by
            have h := EuclideanSpace.norm_sq_eq sVec
            simpa only [sVec, Real.norm_eq_abs, sq_abs] using h
          set shat : EuclideanSpace ℝ (Fin r) := ‖sVec‖⁻¹ • sVec
          have hshat : ‖shat‖ = 1 := by simp [shat, norm_smul, inv_mul_cancel₀ hs_pos.ne']
          let U : (Fin r → Fin d → ℝ) → (Fin d → ℝ) := fun y j ↦ ∑ l : Fin r, shat l * y l j
          have hlawU := hasLaw_weighted_col_sum_jlGaussianMatrixMeasure (d := d) hshat
          let Qset : Set (Fin d → ℝ) :=
            {u | (c₂ ^ 2 / c₁) * (r : ℝ) < ∑ j : Fin d, ∑ k : Fin d, u j * M j k * u k}
          have hmeasQset : MeasurableSet Qset := by
            refine measurableSet_lt measurable_const
              (Finset.measurable_sum Finset.univ fun j _ ↦
                Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
            exact ((measurable_pi_apply j).mul measurable_const).mul (measurable_pi_apply k)
          have hslice_sub : Prod.mk s ⁻¹' E₂ ⊆ U ⁻¹' Qset := fun y hy ↦ by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₂, Qset] at hy ⊢
            have hΨ_eq : Ψ (s, y) = ‖sVec‖ • WithLp.toLp 2 (B *ᵥ U y) := by
              apply PiLp.ext
              intro k
              simp only [Ψ, B, Q', PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
                Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
                Matrix.of_apply]
              have hscale : ∀ j : Fin d, (∑ l : Fin r, s l * y l j) = ‖sVec‖ * U y j := fun j ↦ by
                have hnorm_s : ‖WithLp.toLp 2 s‖ ≠ 0 := hs_pos.ne'
                simp only [U, shat, PiLp.smul_apply, smul_eq_mul, sVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                calc
                  s l * y l j = (‖WithLp.toLp 2 s‖ * ‖WithLp.toLp 2 s‖⁻¹) * s l * y l j := by
                    rw [mul_inv_cancel₀ hnorm_s, one_mul]
                  _ = _ := by ring
              calc
                (∑ q : Fin (d + 1), A k q * ∑ j : Fin d, Q q j.succ * ∑ l : Fin r, s l * y l j)
                  = ∑ q : Fin (d + 1), ∑ j : Fin d,
                      A k q * Q q j.succ * (‖sVec‖ * U y j) := by
                      refine Finset.sum_congr rfl fun q _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ ?_
                      rw [hscale j]
                      ring
                _ = ∑ j : Fin d, ∑ q : Fin (d + 1),
                      A k q * Q q j.succ * (‖sVec‖ * U y j) := Finset.sum_comm
                _ = ‖sVec‖ *
                      ∑ j : Fin d, (∑ q : Fin (d + 1), A k q * Q q j.succ) * U y j := by
                      simp only [Finset.mul_sum, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by
                        ring
            have hΨ_norm_sq : ‖Ψ (s, y)‖ ^ 2 =
                ‖sVec‖ ^ 2 * ∑ j : Fin d, ∑ k : Fin d, U y j * M j k * U y k := by
              rw [hΨ_eq, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow,
                PaperLib.Matrix.norm_toLp_mulVec_sq B (U y)]
              congr 1
              simp only [M, dotProduct, Matrix.mulVec, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
            have hr_sq_lt : (c₂ * (r : ℝ)) ^ 2 < ‖Ψ (s, y)‖ ^ 2 :=
              pow_lt_pow_left₀ hy.right (mul_nonneg hc₂.le hr_pos.le) (by norm_num)
            rw [hΨ_norm_sq] at hr_sq_lt
            have hquad_nn : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, U y j * M j k * U y k := by
              have h0 : 0 ≤ ‖sVec‖ ^ 2 * ∑ j : Fin d, ∑ k : Fin d, U y j * M j k * U y k := by
                linarith [sq_nonneg (c₂ * (r : ℝ))]
              exact nonneg_of_mul_nonneg_right h0 (sq_pos_of_pos hs_pos)
            have hs_sq_le : ‖sVec‖ ^ 2 ≤ c₁ * (r : ℝ) := hs_sq_eq ▸ hs_le
            have hmul_lt : (c₂ * (r : ℝ)) ^ 2 <
                (c₁ * (r : ℝ)) * ∑ j : Fin d, ∑ k : Fin d, U y j * M j k * U y k := by
              nlinarith
            refine lt_of_mul_lt_mul_left ?_ (mul_pos hc₁_pos hr_pos).le
            calc
              (c₁ * (r : ℝ)) * ((c₂ ^ 2 / c₁) * (r : ℝ)) = (c₂ * (r : ℝ)) ^ 2 := by
                field_simp [hc₁_pos.ne']
              _ < (c₁ * (r : ℝ)) * ∑ j : Fin d, ∑ k : Fin d, U y j * M j k * U y k := hmul_lt
          have hreal_le : μy.real (U ⁻¹' Qset) ≤
              (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
            rw [measureReal_preimage_eq_of_hasLaw hlawU hmeasQset]
            have hq := measureReal_quadForm_pi_gt_le_of_trace_le hM_psd (T := 1) (s := θ / 2)
              hM_tr (by linarith) (by linarith) ((c₂ ^ 2 / c₁) * (r : ℝ))
            have h1θ : 1 - 2 * (θ / 2) * 1 = 1 - θ := by ring
            have hexp_arg : -(θ / 2) * ((c₂ ^ 2 / c₁) * (r : ℝ)) =
                -(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)) := by ring
            simpa only [h1θ, hexp_arg] using hq
          calc
            μy (Prod.mk s ⁻¹' E₂) ≤ μy (U ⁻¹' Qset) := measure_mono hslice_sub
            _ = ENNReal.ofReal (μy.real (U ⁻¹' Qset)) :=
                (ENNReal.ofReal_toReal (measure_ne_top μy _)).symm
            _ ≤ ENNReal.ofReal ((1 - θ) ^ (-1 / 2 : ℝ) *
                  Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)))) :=
                ENNReal.ofReal_le_ofReal hreal_le
      · have hemp : Prod.mk s ⁻¹' E₂ = ∅ := by
          ext y
          simp [E₂, hs_le]
        rw [hemp, measure_empty]
        exact bot_le
    have hprod_le : (μs.prod μy) E₂ ≤
        ENNReal.ofReal ((1 - θ) ^ (-1 / 2 : ℝ) *
          Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)))) := by
      rw [Measure.prod_apply hmeasE₂]
      calc
        (∫⁻ s, μy (Prod.mk s ⁻¹' E₂) ∂μs) ≤
            ∫⁻ _s, ENNReal.ofReal ((1 - θ) ^ (-1 / 2 : ℝ) *
              Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)))) ∂μs := lintegral_mono hslice
        _ = ENNReal.ofReal ((1 - θ) ^ (-1 / 2 : ℝ) *
              Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁)))) := by simp [μs]
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal (by
        have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
        positivity))
  calc
    (jlGaussianMatrixMeasure r (d + 1)).real (T ⁻¹' {G | c₁ + c₂ < ‖Φ G‖}) ≤
        (jlGaussianMatrixMeasure r (d + 1)).real (splitMap ⁻¹' (E₁ ∪ E₂)) :=
      measureReal_mono hpre_sub
    _ = (μs.prod μy).real (E₁ ∪ E₂) :=
      measureReal_preimage_eq_of_hasLaw hlaw_split (hmeasE₁.union hmeasE₂)
    _ ≤ (μs.prod μy).real E₁ + (μs.prod μy).real E₂ := measureReal_union_le E₁ E₂
    _ ≤ Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) +
          (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) :=
        add_le_add hE₁_bound hE₂_bound

open scoped Matrix.Norms.Frobenius in
/-- **Matrix-weighted quadratic Gaussian projection norm tail bound**: for any finite index
type `κ`, dimensions `r, m : ℕ`, parameters `1 ≤ c₁`, `0 < c₂`, `0 ≤ θ < 1`, matrix
`A : Matrix κ (Fin m) ℝ` equipped with the Frobenius norm, and `w : EuclideanSpace ℝ (Fin m)`,
the Euclidean norm of `A.toEuclideanLin (q ↦ ∑ l, (1 / r) * (∑ p, G l p * w p) * G l q)` exceeds
`(c₁ + c₂) * ‖A‖ * ‖w‖` with probability at most
`exp (-r * (c₁ - 1 - log c₁) / 2) + (1 - θ) ^ (-1 / 2) * exp (-r * (θ * c₂ ^ 2 / (2 * c₁)))`
under `jlGaussianMatrixMeasure r m`. -/
theorem measureReal_matrix_gaussianProjection_norm_gt_le_exp
    {κ : Type*} [Fintype κ] {r m : ℕ} {c₁ c₂ θ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (A : Matrix κ (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    (jlGaussianMatrixMeasure r m).real
        {G | (c₁ + c₂) * ‖A‖ * ‖w‖ <
          ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
            ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} ≤
      Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) +
        (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
  have hrhs_nn : 0 ≤ Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) +
      (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  have hthresh_nn : 0 ≤ (c₁ + c₂) * ‖A‖ * ‖w‖ := by
    have h12 : 0 ≤ c₁ + c₂ := by linarith
    exact mul_nonneg (mul_nonneg h12 (norm_nonneg A)) (norm_nonneg w)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : {G : Fin 0 → Fin m → ℝ | (c₁ + c₂) * ‖A‖ * ‖w‖ <
        ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
          ∑ l : Fin 0, (1 / ((0 : ℕ) : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} = ∅ := by
      ext G
      have hzero : A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
          ∑ l : Fin 0, (1 / ((0 : ℕ) : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q)) = 0 := by
        apply PiLp.ext
        intro k
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero, norm_zero]
      exact hthresh_nn
    rw [hemp, measureReal_empty]
    exact hrhs_nn
  · by_cases hA0 : A = 0
    · subst hA0
      have hemp : {G : Fin r → Fin m → ℝ | (c₁ + c₂) * ‖(0 : Matrix κ (Fin m) ℝ)‖ * ‖w‖ <
          ‖(0 : Matrix κ (Fin m) ℝ).toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
            ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} = ∅ := by
        ext G
        have hzero : (0 : Matrix κ (Fin m) ℝ).toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
            ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q)) = 0 := by
          apply PiLp.ext
          intro k
          simp [Matrix.toEuclideanLin]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero, norm_zero,
          mul_zero, zero_mul, le_rfl]
      rw [hemp, measureReal_empty]
      exact hrhs_nn
    · by_cases hw0 : w = 0
      · subst hw0
        have hemp : {G : Fin r → Fin m → ℝ |
            (c₁ + c₂) * ‖A‖ * ‖(0 : EuclideanSpace ℝ (Fin m))‖ <
              ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
                ∑ l : Fin r, (1 / (r : ℝ)) *
                  (∑ p : Fin m, G l p * (0 : EuclideanSpace ℝ (Fin m)) p) * G l q))‖} = ∅ := by
          ext G
          have hzero : A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
              ∑ l : Fin r, (1 / (r : ℝ)) *
                (∑ p : Fin m, G l p * (0 : EuclideanSpace ℝ (Fin m)) p) * G l q)) = 0 := by
            apply PiLp.ext
            intro k
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero,
            norm_zero, mul_zero, le_rfl]
        rw [hemp, measureReal_empty]
        exact hrhs_nn
      · have hm_ne : m ≠ 0 := by
          intro hm0
          subst hm0
          exact hw0 (Subsingleton.elim w 0)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
        have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        set B : Matrix κ (Fin (d + 1)) ℝ := ‖A‖⁻¹ • A
        have hB : ‖B‖ = 1 := by simp [B, norm_smul, inv_mul_cancel₀ hA_pos.ne']
        set u : EuclideanSpace ℝ (Fin (d + 1)) := ‖w‖⁻¹ • w
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
        have hset : {G : Fin r → Fin (d + 1) → ℝ | (c₁ + c₂) * ‖A‖ * ‖w‖ <
              ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
                ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), G l p * w p) * G l q))‖} =
            {G : Fin r → Fin (d + 1) → ℝ | c₁ + c₂ <
              ‖B.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
                ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), G l p * u p) * G l q))‖} := by
          ext G
          simp only [Set.mem_ofPred_eq]
          have hscale :
              A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
                ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), G l p * w p) * G l q)) =
              (‖A‖ * ‖w‖) •
                B.toEuclideanLin (WithLp.toLp 2 (fun q : Fin (d + 1) ↦
                  ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin (d + 1), G l p * u p) * G l q)) := by
            apply PiLp.ext
            intro k
            simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, B, Matrix.smul_apply, u]
            have hp_sum : ∀ l : Fin r, (∑ p : Fin (d + 1), G l p * (‖w‖⁻¹ * w p)) =
                ‖w‖⁻¹ * ∑ p : Fin (d + 1), G l p * w p := fun l ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
            simp_rw [hp_sum]
            have hinner : ∀ q : Fin (d + 1),
                (∑ l : Fin r, 1 / (r : ℝ) * (‖w‖⁻¹ * ∑ p : Fin (d + 1), G l p * w p) * G l q) =
                ‖w‖⁻¹ * ∑ l : Fin r, 1 / (r : ℝ) *
                  (∑ p : Fin (d + 1), G l p * w p) * G l q := fun q ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
            simp_rw [hinner]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            calc
              A k q * ∑ l : Fin r, 1 / (r : ℝ) * (∑ p : Fin (d + 1), G l p * w p) * G l q
                = (‖A‖ * ‖A‖⁻¹) * (‖w‖ * ‖w‖⁻¹) *
                    (A k q * ∑ l : Fin r, 1 / (r : ℝ) *
                      (∑ p : Fin (d + 1), G l p * w p) * G l q) := by
                  rw [mul_inv_cancel₀ hA_pos.ne', mul_inv_cancel₀ hw_pos.ne', one_mul, one_mul]
              _ = ‖A‖ * ‖w‖ * (‖A‖⁻¹ * A k q * (‖w‖⁻¹ * ∑ l : Fin r, 1 / (r : ℝ) *
                    (∑ p : Fin (d + 1), G l p * w p) * G l q)) := by ring
          rw [hscale, norm_smul, Real.norm_of_nonneg (mul_nonneg hA_pos.le hw_pos.le)]
          have hAw_pos : 0 < ‖A‖ * ‖w‖ := mul_pos hA_pos hw_pos
          exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        rw [hset]
        exact measureReal_matrix_gaussianProjection_unit_gt_le_exp hr hc₁ hc₂ hθ0 hθ1 B u hB hu

/-- **Quadratic diagonal-projection norm tail bound**: for any dimensions `r, m : ℕ`, parameters
`1 ≤ c₁`, `0 < c₂`, `0 ≤ θ < 1`, and vectors `v, w : EuclideanSpace ℝ (Fin m)`, the Euclidean norm
of `q ↦ v q * ∑ l, (1 / r) * (∑ p, G l p * w p) * G l q` exceeds `(c₁ + c₂) * ‖v‖ * ‖w‖` with
probability at most
`exp (-r * (c₁ - 1 - log c₁) / 2) + (1 - θ) ^ (-1 / 2) * exp (-r * (θ * c₂ ^ 2 / (2 * c₁)))`
under `jlGaussianMatrixMeasure r m`. -/
theorem measureReal_diag_gaussianProjection_norm_gt_le_exp
    {r m : ℕ} {c₁ c₂ θ : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (jlGaussianMatrixMeasure r m).real
        {G | (c₁ + c₂) * ‖v‖ * ‖w‖ <
          ‖WithLp.toLp 2 (fun q : Fin m ↦
            v q * (∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} ≤
      Real.exp (-(r : ℝ) * (c₁ - 1 - Real.log c₁) / 2) +
        (1 - θ) ^ (-1 / 2 : ℝ) * Real.exp (-(r : ℝ) * (θ * c₂ ^ 2 / (2 * c₁))) := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal v.ofLp
  have hvec : ∀ G : Fin r → Fin m → ℝ,
      A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
        ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q)) =
      WithLp.toLp 2 (fun q : Fin m ↦
        v q * (∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q)) := fun G ↦ by
    apply PiLp.ext
    intro q
    simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_diagonal]
  open scoped Matrix.Norms.Frobenius in
  exact (by
    have hA_norm : ‖A‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg A) (norm_nonneg v)).mp ?_
      rw [← Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq A,
        Matrix.trace_transpose_mul_self_eq_sum_sq A, EuclideanSpace.norm_sq_eq]
      have hrow : ∀ i : Fin m, (∑ j : Fin m, A i j ^ 2) = ‖v.ofLp i‖ ^ 2 := fun i ↦ by
        simp only [A, Matrix.diagonal_apply, Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hij
          simp [Ne.symm hij]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      exact Finset.sum_congr rfl fun i _ ↦ hrow i
    have hset :
        {G : Fin r → Fin m → ℝ | (c₁ + c₂) * ‖v‖ * ‖w‖ <
          ‖WithLp.toLp 2 (fun q : Fin m ↦
            v q * (∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} =
        {G : Fin r → Fin m → ℝ | (c₁ + c₂) * ‖A‖ * ‖w‖ <
          ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin m ↦
            ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G l p * w p) * G l q))‖} := by
      ext G
      simp only [Set.mem_ofPred_eq, hA_norm, hvec G]
    rw [hset]
    exact measureReal_matrix_gaussianProjection_norm_gt_le_exp hc₁ hc₂ hθ0 hθ1 A w)

open scoped Matrix.Norms.Frobenius in
private theorem gaussianProjection_matrix_tail_witness_and_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 2]]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let E : Set (Fin 24 → Fin 2 → ℝ) :=
      {G | (2 + 1 : ℝ) * ‖A‖ * ‖w‖ <
        ‖A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
          ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, G l p * w p) * G l q))‖}
    A 0 1 ≠ 0 ∧ ‖A‖ = 3 ∧ 1 < ‖A‖ ∧ ‖w‖ = 5 ∧
      Real.exp (-(24 : ℝ) * (2 - 1 - Real.log 2) / 2) +
          (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
            Real.exp (-(24 : ℝ) * ((1 / 2 : ℝ) * 1 ^ 2 / (2 * 2))) < 1 ∧
      E.Nonempty ∧ Eᶜ.Nonempty ∧
      (jlGaussianMatrixMeasure 24 2).real E ≤
        Real.exp (-(24 : ℝ) * (2 - 1 - Real.log 2) / 2) +
          (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
            Real.exp (-(24 : ℝ) * ((1 / 2 : ℝ) * 1 ^ 2 / (2 * 2))) ∧
      ¬ ((jlGaussianMatrixMeasure 24 2).real
          {G | (2 + 1 : ℝ) * ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖w‖ ≤
            ‖(0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
              ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, G l p * w p) * G l q))‖} ≤
          Real.exp (-(24 : ℝ) * (2 - 1 - Real.log 2) / 2) +
            (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
              Real.exp (-(24 : ℝ) * ((1 / 2 : ℝ) * 1 ^ 2 / (2 * 2)))) := by
  intro A w E
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hA_norm : ‖A‖ = 3 := by
    refine (sq_eq_sq₀ (norm_nonneg A) (by norm_num)).mp ?_
    rw [← Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq A,
      Matrix.trace_transpose_mul_self_eq_sum_sq A]
    simp only [A, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hw_norm : ‖w‖ = 5 := by
    refine (sq_eq_sq₀ (norm_nonneg w) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hbound_lt : Real.exp (-(24 : ℝ) * (2 - 1 - Real.log 2) / 2) +
      (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
        Real.exp (-(24 : ℝ) * ((1 / 2 : ℝ) * 1 ^ 2 / (2 * 2))) < 1 := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hexp_neg1 : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    have hexp_neg3 : Real.exp (-3) < (2 / 5 : ℝ) ^ 3 := by
      have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      rw [h3]
      nlinarith [Real.exp_pos (-1)]
    have hfirst : Real.exp (-(24 : ℝ) * (2 - 1 - Real.log 2) / 2) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow_sq : ((1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ)) ^ 2 = 2 := by
      have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_one]
      norm_num
    have hrpow_nn : 0 ≤ (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_nonneg (by norm_num) _
    have hrpow_lt : (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) < 2 := by nlinarith
    have hsecond_arg : -(24 : ℝ) * ((1 / 2 : ℝ) * 1 ^ 2 / (2 * 2)) = -3 := by norm_num
    rw [hsecond_arg]
    nlinarith [Real.exp_pos (-3)]
  refine ⟨hA01, hA_norm, by linarith, hw_norm, hbound_lt, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ 10, ?_⟩
    simp only [Set.mem_ofPred_eq, E]
    have hcoord0 : (A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
        ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, (10 : ℝ) * w p) * 10))) 0 = 2100 := by
      simp only [A, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hle := PiLp.norm_apply_le (A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
      ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, (10 : ℝ) * w p) * 10))) 0
    have hnorm0 : ‖(A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
        ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, (10 : ℝ) * w p) * 10))) 0‖ = 2100 := by
      rw [hcoord0, Real.norm_of_nonneg (by norm_num)]
    rw [hA_norm, hw_norm]
    linarith
  · refine ⟨fun _ _ ↦ 0, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, E]
    have hzero : A.toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
        ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, (0 : ℝ) * w p) * 0)) = 0 := by
      apply PiLp.ext
      intro k
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hzero, norm_zero, hA_norm, hw_norm]
    norm_num
  · exact measureReal_matrix_gaussianProjection_norm_gt_le_exp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) A w
  · have huniv : {G : Fin 24 → Fin 2 → ℝ |
        (2 + 1 : ℝ) * ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖w‖ ≤
          ‖(0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
            ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, G l p * w p) * G l q))‖} =
        Set.univ := by
      ext G
      have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (WithLp.toLp 2 (fun q : Fin 2 ↦
          ∑ l : Fin 24, (1 / (24 : ℝ)) * (∑ p : Fin 2, G l p * w p) * G l q)) = 0 := by
        apply PiLp.ext
        intro k
        simp [Matrix.toEuclideanLin]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, hzero, norm_zero, mul_zero, zero_mul, le_rfl]
    rw [huniv, probReal_univ]
    linarith

end QuadraticGaussianProjectionTail

end PaperLib.ProbabilityTheory
