/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation
public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.Probability.Kernel.Condexp

import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Tropp's Matrix and Vector Freedman Inequalities

This module develops Tropp's (2011) discrete-time Matrix Freedman and Vector Freedman concentration
inequalities under standard Lean axioms via regular conditional probability kernels
(`ProbabilityTheory.condExpKernel`), Lieb's concavity theorem
(`Matrix.integral_trace_exp_add_le_real`), the Matrix Bernstein MGF bound
(`Matrix.exp_smul_le_one_add_add_sq`), and Ville's maximal inequality:

1. **Matrix predictable quadratic variation** (`MeasureTheory.matrixPredictableQuadVar`):
   `W n ω = ∑ k < n, μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω`, predictable, a.s. equal to
   `∑ k < n, ∫ y, (D k y) ^ 2 ∂(condExpKernel μ (ℱ k) ω)`, symmetric, PSD, and Loewner monotone.
2. **Tropp's exponential matrix supermartingale** (`MeasureTheory.matrixFreedmanProcess`,
   `MeasureTheory.supermartingale_matrixFreedmanProcess`): for `0 ≤ θ`, `θ * R < 3`,
   `S n ω = (NormedSpace.exp (θ • ∑ j < n, D j ω - freedmanCumulant R θ • W n ω)).trace` is a
   nonnegative `Supermartingale` with `S 0 = Fintype.card d`.
3. **One-sided and two-sided Matrix Freedman inequalities** (anytime `∃ k` and finite-horizon
   `∃ k ≤ N`) with prefactors `Fintype.card d` (`lambdaMax`) and `2 * Fintype.card d` (`‖·‖`).
4. **Vector Freedman inequalities for `EuclideanSpace ℝ d`** and **quantile corollaries** via
   `EuclideanSpace.hermitDilation` with prefactor `Fintype.card d + 1`, scalar predictable
   quadratic variation, and explicit quantile threshold `t = √(2 * v * Λ) + (2 / 3) * R * Λ`.
5. **Non-vacuity and sharpness witnesses** on `Bool`.

## Main declarations

* `MeasureTheory.matrixPredictableQuadVar`, `matrixPredictableQuadVar_def`,
  `matrixPredictableQuadVar_zero`, `matrixPredictableQuadVar_succ`, `matrixPredictableQuadVar_neg`,
  `stronglyAdapted_matrixPredictableQuadVar`, `stronglyMeasurable_matrixPredictableQuadVar_succ`,
  `matrixPredictableQuadVar_ae_eq_sum_integral_condExpKernel`,
  `ae_posSemidef_matrixPredictableQuadVar`, `ae_isSymm_matrixPredictableQuadVar`,
  `ae_mono_matrixPredictableQuadVar`.
* `MeasureTheory.matrixFreedmanProcess`, `matrixFreedmanProcess_def`,
  `matrixFreedmanProcess_zero`, `matrixFreedmanProcess_zero_theta`,
  `stronglyAdapted_matrixFreedmanProcess`, `ae_nonneg_matrixFreedmanProcess`,
  `supermartingale_matrixFreedmanProcess`, `integral_matrixFreedmanProcess_le_card`.
* `MeasureTheory.measureReal_exists_lambdaMax_sum_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_le_lambdaMax_sum_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_norm_sum_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_le_norm_sum_ge_and_quadVar_le`.
* `MeasureTheory.freedman_quantile_le`,
  `MeasureTheory.measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_le_norm_sum_euclidean_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_norm_sum_euclidean_quantile_le`,
  `MeasureTheory.measureReal_exists_le_norm_sum_euclidean_quantile_le`.
* `MeasureTheory.exists_nontrivial_matrix_freedman`,
  `MeasureTheory.exists_nontrivial_vector_freedman`,
  `MeasureTheory.not_matrix_freedman_without_zero_mean`.

## References

* Qihao Zhou, Shanshui Niu, *Accelerating Finite-Sum Bilevel Optimization with Fully First-Order
  Oracles*, arXiv:2610.24538 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Internal Helpers -/

private lemma continuous_exp_real_mat {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (NormedSpace.exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma continuous_trace_real_mat {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

private lemma cfc_real_exp_eq_exp_mat {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) : cfc Real.exp A = NormedSpace.exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma norm_exp_le_of_isSymm {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_mat hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  have hxi : |hH.eigenvalues i| ≤ r := by
    have hle := norm_le_pi_norm hH.eigenvalues i
    rw [← hH.l2_opNorm_eq_norm_eigenvalues] at hle; exact hle.trans hAr
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans hxi)

private lemma trace_exp_nonneg_of_isSymm {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) : 0 ≤ (NormedSpace.exp A).trace := by
  have hpos : (NormedSpace.exp A).PosDef := (Matrix.isHermitian_iff_isSymm.mpr hA).posDef_exp
  rw [hpos.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg fun i _ ↦ (hpos.eigenvalues_pos i).le

private lemma exp_lambdaMax_le_trace_exp {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) : Real.exp A.lambdaMax ≤ (NormedSpace.exp A).trace := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have htr : (NormedSpace.exp A).trace = ∑ i : d, Real.exp (hH.eigenvalues i) := by
    rw [← cfc_real_exp_eq_exp_mat hH, hH.cfc_eq Real.exp, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]; rfl
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax; rw [htr, ← hi₀]
  exact Finset.single_le_sum (f := fun i : d ↦ Real.exp (hH.eigenvalues i))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)

private lemma lambdaMax_sub_smul_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) (c : ℝ) :
    (A - c • (1 : Matrix d d ℝ)).lambdaMax = A.lambdaMax - c := by
  have hsub : (A - c • (1 : Matrix d d ℝ)).IsSymm := hA.sub (Matrix.isSymm_one.smul c)
  refine le_antisymm ?_ ?_
  · rw [hsub.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    simpa only [sub_smul, sub_sub_sub_cancel_right] using
      Matrix.le_iff.mp ((hA.lambdaMax_le_iff_le_smul_one A.lambdaMax).mp le_rfl)
  · rw [sub_le_iff_le_add, hA.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    simpa only [add_smul, sub_sub_eq_add_sub, add_comm, add_sub_assoc] using
      Matrix.le_iff.mp ((hsub.lambdaMax_le_iff_le_smul_one _).mp le_rfl)

private lemma isSymm_sum_range {d : Type*} (f : ℕ → Matrix d d ℝ) {n : ℕ}
    (hf : ∀ j < n, (f j).IsSymm) : (∑ j ∈ Finset.range n, f j).IsSymm := by
  induction n with
  | zero => simp [Matrix.IsSymm]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

private lemma stronglyMeasurable_sum_range {Ω d : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {D : ℕ → Ω → Matrix d d ℝ}
    (hD : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ ∑ j ∈ Finset.range n, D j ω) := by
  rw [show (fun ω ↦ ∑ j ∈ Finset.range n, D j ω) = ∑ j ∈ Finset.range n, D j by
    ext ω; simp only [Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun j hj ↦
    (hD j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

private lemma integral_isSymm_of_ae {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → Matrix d d ℝ}
    (hf_int : Integrable f ν) (hf_symm : ∀ᵐ ω ∂ν, (f ω).IsSymm) :
    (∫ ω, f ω ∂ν).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  have hcomm := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂ν)ᵀ = ∫ ω, (f ω)ᵀ ∂ν at hcomm
  change (∫ ω, f ω ∂ν)ᵀ = ∫ ω, f ω ∂ν; rw [hcomm]
  exact integral_congr_ae (by filter_upwards [hf_symm] with ω hω; exact hω.eq)

private lemma integral_posSemidef_of_ae {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → Matrix d d ℝ}
    (hf_int : Integrable f ν) (hf_psd : ∀ᵐ ω ∂ν, (f ω).PosSemidef) :
    (∫ ω, f ω ∂ν).PosSemidef := by
  have hsymm := integral_isSymm_of_ae hf_int (by
    filter_upwards [hf_psd] with ω hω; exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  let Lx : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ Lx (∫ ω, f ω ∂ν); rw [← Lx.integral_comp_comm hf_int]
  exact integral_nonneg_of_ae (by
    filter_upwards [hf_psd] with ω hω
    simpa only [Lx, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.re_to_real, Pi.zero_apply] using hω.re_dotProduct_nonneg x)

private lemma integral_le_integral_of_ae_le {Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → Matrix d d ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hfg : ∀ᵐ ω ∂ν, f ω ≤ g ω) :
    ∫ ω, f ω ∂ν ≤ ∫ ω, g ω ∂ν := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  exact integral_posSemidef_of_ae (hg.sub hf)
    (by filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω)

private lemma ae_ae_condExpKernel_of_ae {Ω : Type*} {m m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0)
    {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(condExpKernel μ m ω), P y := by
  refine ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp ?_); rwa [condExpKernel_comp_trim hm]

private lemma ae_condExpKernel_eq_of_stronglyMeasurable {Ω F : Type*}
    {m m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (hm : m ≤ m0) {g : Ω → F} (hg : StronglyMeasurable[m] g) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(condExpKernel μ m ω), g y = g ω := by
  have hg_m : Measurable[m] g := hg.measurable
  have hdiff : @Measurable (Ω × Ω) F (m.prod m0) _ (fun p ↦ g p.2 - g p.1) :=
    ((hg_m.mono hm le_rfl).comp measurable_snd).sub (hg_m.comp measurable_fst)
  have hS_meas : MeasurableSet[m.prod m0] {p : Ω × Ω | g p.2 = g p.1} := by
    rw [show {p : Ω × Ω | g p.2 = g p.1} = (fun p : Ω × Ω ↦ g p.2 - g p.1) ⁻¹' {0} by
      ext p; simp [sub_eq_zero]]
    exact hdiff (measurableSet_singleton 0)
  have hdiag : @Measurable Ω (Ω × Ω) m0 (m.prod m0) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hzero : ((μ.trim hm) ⊗ₘ condExpKernel μ m) {p : Ω × Ω | g p.2 = g p.1}ᶜ = 0 := by
    rw [compProd_trim_condExpKernel hm, Measure.map_apply hdiag hS_meas.compl,
      show Function.diag ⁻¹' {p : Ω × Ω | g p.2 = g p.1}ᶜ = (∅ : Set Ω) by ext ω; simp,
      measure_empty]
  have hae : ∀ᵐ p ∂((μ.trim hm) ⊗ₘ condExpKernel μ m), g p.2 = g p.1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with p hp; simpa using hp
  exact ae_of_ae_trim hm ((Measure.ae_compProd_iff hS_meas).mp hae)

private lemma integrable_sq_of_ae_norm_le {Ω d : Type*} [Fintype d] [DecidableEq d]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Matrix d d ℝ} (hf : StronglyMeasurable f) {R : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ R) : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  Integrable.of_bound (hf.pow 2).aestronglyMeasurable (R ^ 2) (by
    filter_upwards [hbdd] with ω hω
    exact (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-! ### 1. Matrix Predictable Quadratic Variation -/

section MatrixQuadVar

variable {Ω d : Type*} [Fintype d] [DecidableEq d] {m0 : MeasurableSpace Ω}

/-- The matrix predictable quadratic variation
`W n ω = ∑ k ∈ Finset.range n, μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω` of a discrete-time matrix
increment sequence `D : ℕ → Ω → Matrix d d ℝ` with respect to `(ℱ, μ)`. -/
def matrixPredictableQuadVar (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) : Matrix d d ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω

/-- Definitional equation for `MeasureTheory.matrixPredictableQuadVar`. -/
theorem matrixPredictableQuadVar_def (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    matrixPredictableQuadVar D ℱ μ n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω := by rfl

@[simp, grind =]
theorem matrixPredictableQuadVar_zero (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (ω : Ω) : matrixPredictableQuadVar D ℱ μ 0 ω = 0 := by
  simp [matrixPredictableQuadVar_def]

@[simp, grind =]
theorem matrixPredictableQuadVar_succ (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    matrixPredictableQuadVar D ℱ μ (n + 1) ω =
      matrixPredictableQuadVar D ℱ μ n ω + μ[fun ω' ↦ (D n ω') ^ 2 | ℱ n] ω := by
  rw [matrixPredictableQuadVar_def, Finset.sum_range_succ, ← matrixPredictableQuadVar_def]

@[simp]
theorem matrixPredictableQuadVar_neg (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    matrixPredictableQuadVar (-D) ℱ μ n ω = matrixPredictableQuadVar D ℱ μ n ω := by
  simp [matrixPredictableQuadVar_def]

/-- Predictability: `matrixPredictableQuadVar D ℱ μ (n + 1)` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_matrixPredictableQuadVar_succ (D : ℕ → Ω → Matrix d d ℝ)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    StronglyMeasurable[ℱ n] (matrixPredictableQuadVar D ℱ μ (n + 1)) := by
  rw [show matrixPredictableQuadVar D ℱ μ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] by
    ext ω; simp only [matrixPredictableQuadVar_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Strong adaptedness of `matrixPredictableQuadVar D ℱ μ` with respect to `ℱ`. -/
theorem stronglyAdapted_matrixPredictableQuadVar (D : ℕ → Ω → Matrix d d ℝ)
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    StronglyAdapted ℱ (matrixPredictableQuadVar D ℱ μ)
  | 0 => by
      rw [show matrixPredictableQuadVar D ℱ μ 0 = 0 by ext; simp]
      exact stronglyMeasurable_const
  | m + 1 =>
      (stronglyMeasurable_matrixPredictableQuadVar_succ D ℱ μ m).mono (ℱ.mono (Nat.le_succ m))

section QuadVarProps

variable [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  {D : ℕ → Ω → Matrix d d ℝ} {R : ℝ}

/-- Regular conditional kernel representation of `matrixPredictableQuadVar`: on a standard Borel
probability space, `matrixPredictableQuadVar D ℱ μ n` equals
`∑ k < n, ∫ y, (D k y) ^ 2 ∂(condExpKernel μ (ℱ k) ·)` almost surely. -/
theorem matrixPredictableQuadVar_ae_eq_sum_integral_condExpKernel
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (n : ℕ) :
    matrixPredictableQuadVar D ℱ μ n =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range n, ∫ y, (D k y) ^ 2 ∂(condExpKernel μ (ℱ k) ω) := by
  have hterm : ∀ k ∈ Finset.range n, μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ ∫ y, (D k y) ^ 2 ∂(condExpKernel μ (ℱ k) ω) := fun k _ ↦
    condExp_ae_eq_integral_condExpKernel (ℱ.le k)
      (integrable_sq_of_ae_norm_le ((hD_meas k).mono (ℱ.le (k + 1))) (hD_bdd k))
  filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr hterm] with ω hω
  exact Finset.sum_congr rfl fun k hk ↦ hω k hk

private lemma ae_posSemidef_condExp_sq (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (k : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω).PosSemidef := by
  have hsq_int := integrable_sq_of_ae_norm_le ((hD_meas k).mono (ℱ.le (k + 1))) (hD_bdd k)
  filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le k) hsq_int,
    hsq_int.condExpKernel_ae (m := ℱ k),
    ae_ae_condExpKernel_of_ae (ℱ.le k) (hD_symm k)] with ω hker hint hsymm
  rw [hker]; refine integral_posSemidef_of_ae hint ?_
  filter_upwards [hsymm] with y hy
  have hH : (D k y).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hy
  rw [sq]; nth_rw 1 [← hH.eq]; exact Matrix.posSemidef_conjTranspose_mul_self (D k y)

/-- Almost-sure positive semidefiniteness of `matrixPredictableQuadVar D ℱ μ n`. -/
theorem ae_posSemidef_matrixPredictableQuadVar (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (n : ℕ) :
    ∀ᵐ ω ∂μ, (matrixPredictableQuadVar D ℱ μ n ω).PosSemidef := by
  have hterm : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂μ, (μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k] ω).PosSemidef :=
    fun k _ ↦ ae_posSemidef_condExp_sq hD_meas hD_symm hD_bdd k
  filter_upwards [(ae_ball_iff (Finset.range n).countable_toSet).mpr hterm] with ω hω
  rw [matrixPredictableQuadVar_def, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun k hk ↦ Matrix.nonneg_iff_posSemidef.mpr (hω k hk)

/-- Almost-sure symmetry of `matrixPredictableQuadVar D ℱ μ n`. -/
theorem ae_isSymm_matrixPredictableQuadVar (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (n : ℕ) :
    ∀ᵐ ω ∂μ, (matrixPredictableQuadVar D ℱ μ n ω).IsSymm := by
  filter_upwards [ae_posSemidef_matrixPredictableQuadVar hD_meas hD_symm hD_bdd n] with ω hω
  exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian

/-- Almost-sure Loewner monotonicity in time `n` of `matrixPredictableQuadVar D ℱ μ`. -/
theorem ae_mono_matrixPredictableQuadVar (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, Monotone (fun n ↦ matrixPredictableQuadVar D ℱ μ n ω) := by
  filter_upwards [ae_all_iff.mpr (ae_posSemidef_condExp_sq hD_meas hD_symm hD_bdd)] with ω hω
  exact monotone_nat_of_le_succ fun n ↦ by
    rw [matrixPredictableQuadVar_succ, Matrix.le_iff, add_sub_cancel_left]; exact hω n

end QuadVarProps
end MatrixQuadVar

/-! ### 2. Tropp's Exponential Matrix Supermartingale -/

section TroppSupermartingale

variable {Ω d : Type*} [Fintype d] [DecidableEq d] {m0 : MeasurableSpace Ω}

/-- Tropp's exponential matrix supermartingale process
`S n ω = (NormedSpace.exp (θ • ∑ j < n, D j ω - freedmanCumulant R θ • W n ω)).trace`. -/
def matrixFreedmanProcess (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (R θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (NormedSpace.exp (θ • (∑ j ∈ Finset.range n, D j ω) -
    freedmanCumulant R θ • matrixPredictableQuadVar D ℱ μ n ω)).trace

/-- Definitional equation for `MeasureTheory.matrixFreedmanProcess`. -/
theorem matrixFreedmanProcess_def (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (R θ : ℝ) (n : ℕ) (ω : Ω) :
    matrixFreedmanProcess D ℱ μ R θ n ω =
      (NormedSpace.exp (θ • (∑ j ∈ Finset.range n, D j ω) -
        freedmanCumulant R θ • matrixPredictableQuadVar D ℱ μ n ω)).trace := by rfl

@[simp, grind =]
theorem matrixFreedmanProcess_zero (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (R θ : ℝ) (ω : Ω) :
    matrixFreedmanProcess D ℱ μ R θ 0 ω = (Fintype.card d : ℝ) := by
  simp [matrixFreedmanProcess_def]

@[simp, grind =]
theorem matrixFreedmanProcess_zero_theta (D : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (R : ℝ) (n : ℕ) (ω : Ω) :
    matrixFreedmanProcess D ℱ μ R 0 n ω = (Fintype.card d : ℝ) := by
  simp [matrixFreedmanProcess_def]

/-- Strong adaptedness of `matrixFreedmanProcess` for `(ℱ (k + 1))`-strongly measurable
increments. -/
theorem stronglyAdapted_matrixFreedmanProcess {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {D : ℕ → Ω → Matrix d d ℝ} (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (R θ : ℝ) : StronglyAdapted ℱ (matrixFreedmanProcess D ℱ μ R θ) := fun n ↦
  (continuous_trace_real_mat.comp continuous_exp_real_mat).comp_stronglyMeasurable
    (((stronglyMeasurable_sum_range hD_meas n).const_smul θ).sub
      ((stronglyAdapted_matrixPredictableQuadVar D ℱ μ n).const_smul (freedmanCumulant R θ)))

section SupermartingaleProof

variable [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  {D : ℕ → Ω → Matrix d d ℝ} {R θ : ℝ}

/-- Almost-sure nonnegativity of `matrixFreedmanProcess` for bounded symmetric increments. -/
theorem ae_nonneg_matrixFreedmanProcess
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (θ : ℝ) (n : ℕ) :
    0 ≤ᵐ[μ] matrixFreedmanProcess D ℱ μ R θ n := by
  filter_upwards [ae_all_iff.mpr hD_symm,
    ae_isSymm_matrixPredictableQuadVar hD_meas hD_symm hD_bdd n] with ω hDs hWn
  exact trace_exp_nonneg_of_isSymm
    (((isSymm_sum_range (fun j ↦ D j ω) (fun j _ ↦ hDs j)).smul θ).sub
      (hWn.smul (freedmanCumulant R θ)))

private lemma integrable_matrixFreedmanProcess
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hθ : 0 ≤ θ) (hθR : θ * R < 3) (n : ℕ) :
    Integrable (matrixFreedmanProcess D ℱ μ R θ n) μ := by
  let ψ : ℝ := freedmanCumulant R θ; have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hθR
  refine Integrable.of_bound
    (((stronglyAdapted_matrixFreedmanProcess hD_meas R θ n).mono (ℱ.le n)).aestronglyMeasurable)
    ((Fintype.card d : ℝ) * Real.exp (n * (θ * R))) ?_
  filter_upwards [ae_all_iff.mpr hD_symm, ae_all_iff.mpr hD_bdd,
    ae_posSemidef_matrixPredictableQuadVar hD_meas hD_symm hD_bdd n] with ω hDs hDb hWpsd
  have hMn_symm : (∑ j ∈ Finset.range n, D j ω).IsSymm :=
    isSymm_sum_range (fun j ↦ D j ω) (fun j _ ↦ hDs j)
  set A := θ • (∑ j ∈ Finset.range n, D j ω) - ψ • matrixPredictableQuadVar D ℱ μ n ω
  have hA_symm : A.IsSymm :=
    (hMn_symm.smul θ).sub ((Matrix.isHermitian_iff_isSymm.mp hWpsd.isHermitian).smul ψ)
  have hA_le : A ≤ θ • (∑ j ∈ Finset.range n, D j ω) := by
    rw [Matrix.le_iff]; simpa only [A, sub_sub_cancel] using hWpsd.smul hψ
  have hnormM : ‖θ • (∑ j ∈ Finset.range n, D j ω)‖ ≤ n * (θ * R) := by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    have hsum : ‖∑ j ∈ Finset.range n, D j ω‖ ≤ n * R :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hDb j).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    calc θ * ‖∑ j ∈ Finset.range n, D j ω‖ ≤ θ * (n * R) := mul_le_mul_of_nonneg_left hsum hθ
      _ = n * (θ * R) := by ring
  rw [matrixFreedmanProcess_def, Real.norm_of_nonneg (trace_exp_nonneg_of_isSymm hA_symm)]
  exact (Matrix.trace_exp_le_of_le_real hA_symm hA_le).trans <| (le_abs_self _).trans <|
    (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <|
      mul_le_mul_of_nonneg_left (norm_exp_le_of_isSymm (hMn_symm.smul θ) hnormM) (Nat.cast_nonneg _)

/-- **Tropp's exponential matrix supermartingale theorem**: on a standard Borel probability space,
if `D : ℕ → Ω → Matrix d d ℝ` has `(ℱ (k + 1))`-strongly measurable symmetric increments with
`‖D k‖ ≤ R` a.s. and `μ[D k | ℱ k] =ᵐ[μ] 0`, then for `0 ≤ θ` with `θ * R < 3`,
`matrixFreedmanProcess D ℱ μ R θ` is a nonnegative `Supermartingale`. -/
theorem supermartingale_matrixFreedmanProcess
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (hθ : 0 ≤ θ) (hθR : θ * R < 3) :
    Supermartingale (matrixFreedmanProcess D ℱ μ R θ) ℱ μ := by
  let ψ : ℝ := freedmanCumulant R θ; let S := matrixFreedmanProcess D ℱ μ R θ
  have hadp : StronglyAdapted ℱ S := stronglyAdapted_matrixFreedmanProcess hD_meas R θ
  have hintS : ∀ n, Integrable (S n) μ :=
    integrable_matrixFreedmanProcess hD_meas hD_symm hD_bdd hθ hθR
  refine supermartingale_nat hadp hintS fun k ↦ ?_
  let V : Ω → Matrix d d ℝ := μ[fun ω' ↦ (D k ω') ^ 2 | ℱ k]
  let H : Ω → Matrix d d ℝ := fun ω ↦
    θ • (∑ j ∈ Finset.range k, D j ω) - ψ • matrixPredictableQuadVar D ℱ μ (k + 1) ω
  have hH_meas : StronglyMeasurable[ℱ k] H :=
    ((stronglyMeasurable_sum_range hD_meas k).const_smul θ).sub
      ((stronglyMeasurable_matrixPredictableQuadVar_succ D ℱ μ k).const_smul ψ)
  have hS_succ (ω : Ω) : S (k + 1) ω = (NormedSpace.exp (H ω + θ • D k ω)).trace := by
    simp only [S, H, ψ, matrixFreedmanProcess_def, Finset.sum_range_succ, smul_add,
      add_sub_right_comm]
  have hDk_meas : StronglyMeasurable (D k) := (hD_meas k).mono (ℱ.le (k + 1))
  have hDk_int := Integrable.of_bound hDk_meas.aestronglyMeasurable R (hD_bdd k)
  have hDk2_int := integrable_sq_of_ae_norm_le hDk_meas (hD_bdd k)
  filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le k) (hintS (k + 1)),
    ae_condExpKernel_eq_of_stronglyMeasurable (ℱ.le k) hH_meas, ae_all_iff.mpr hD_symm,
    ae_isSymm_matrixPredictableQuadVar hD_meas hD_symm hD_bdd (k + 1),
    ae_posSemidef_condExp_sq hD_meas hD_symm hD_bdd k,
    ae_ae_condExpKernel_of_ae (ℱ.le k) (hD_symm k), ae_ae_condExpKernel_of_ae (ℱ.le k) (hD_bdd k),
    condExp_ae_eq_integral_condExpKernel (ℱ.le k) hDk_int, hD_mean k,
    condExp_ae_eq_integral_condExpKernel (ℱ.le k) hDk2_int] with
    ω hkerS hHeq hDs_all hW1_symm hV_psd hker_symm hker_bdd hker_D hmean_D hker_D2
  let ν : Measure Ω := condExpKernel μ (ℱ k) ω
  have hH_symm : (H ω).IsSymm :=
    ((isSymm_sum_range (fun j ↦ D j ω) (fun j _ ↦ hDs_all j)).smul θ).sub (hW1_symm.smul ψ)
  have hV_symm : (V ω).IsSymm := Matrix.isHermitian_iff_isSymm.mp hV_psd.isHermitian
  have hZ_meas : AEMeasurable (fun y ↦ θ • D k y) ν :=
    (hDk_meas.const_smul θ).measurable.aemeasurable
  have hZ_symm : ∀ᵐ y ∂ν, (θ • D k y).IsSymm := by
    filter_upwards [hker_symm] with y hy; exact hy.smul θ
  have hZ_bdd : ∀ᵐ y ∂ν, ‖θ • D k y‖ ≤ θ * R := by
    filter_upwards [hker_bdd] with y hy
    rw [norm_smul, Real.norm_of_nonneg hθ]; exact mul_le_mul_of_nonneg_left hy hθ
  have hD_ν_int : Integrable (D k) ν := Integrable.of_bound hDk_meas.aestronglyMeasurable R hker_bdd
  have hD2_ν_int := integrable_sq_of_ae_norm_le hDk_meas hker_bdd
  have hexp_ν_int : Integrable (fun y ↦ NormedSpace.exp (θ • D k y)) ν :=
    Integrable.of_bound
      ((continuous_exp_real_mat.comp (continuous_const_smul θ)).comp_stronglyMeasurable
        hDk_meas).aestronglyMeasurable (Real.exp (θ * R)) (by
          filter_upwards [hZ_symm, hZ_bdd] with y hys hyb; exact norm_exp_le_of_isSymm hys hyb)
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix d d ℝ)) ν := integrable_const _
  have h2 : Integrable (fun y ↦ θ • D k y) ν := hD_ν_int.smul θ
  have h12 : Integrable (fun y ↦ (1 : Matrix d d ℝ) + θ • D k y) ν := h1.add h2
  have h3 : Integrable (fun y ↦ ψ • (D k y) ^ 2) ν := hD2_ν_int.smul ψ
  have h123 : Integrable (fun y ↦ (1 : Matrix d d ℝ) + θ • D k y + ψ • (D k y) ^ 2) ν := h12.add h3
  have hint_exp_le : ∫ y, NormedSpace.exp (θ • D k y) ∂ν ≤ (1 : Matrix d d ℝ) + ψ • V ω := by
    have hle := integral_le_integral_of_ae_le hexp_ν_int h123 (by
      filter_upwards [hker_symm, hker_bdd] with y hys hyb
      simpa only [ψ, freedmanCumulant_def] using Matrix.exp_smul_le_one_add_add_sq hys hyb hθ hθR)
    have hrhs_eval : ∫ y, ((1 : Matrix d d ℝ) + θ • D k y + ψ • (D k y) ^ 2) ∂ν =
        (1 : Matrix d d ℝ) + ψ • V ω := by
      rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
        integral_smul, integral_smul, hker_D.symm.trans hmean_D, Pi.zero_apply, smul_zero,
        add_zero, hker_D2.symm]
    rwa [hrhs_eval] at hle
  have hlog_le : cfc Real.log (∫ y, NormedSpace.exp (θ • D k y) ∂ν) ≤ ψ • V ω := by
    have hψV_H := Matrix.isHermitian_iff_isSymm.mpr (hV_symm.smul ψ)
    have h2' := Matrix.cfc_log_le_cfc_log_of_le
      (Matrix.posDef_integral_exp_real hZ_meas hZ_symm hZ_bdd)
      (hint_exp_le.trans (Matrix.one_add_le_exp_of_isHermitian hψV_H))
    rwa [hψV_H.cfc_log_exp] at h2'
  have harg_le : H ω + cfc Real.log (∫ y, NormedSpace.exp (θ • D k y) ∂ν) ≤
      θ • (∑ j ∈ Finset.range k, D j ω) - ψ • matrixPredictableQuadVar D ℱ μ k ω := by
    rw [show θ • (∑ j ∈ Finset.range k, D j ω) - ψ • matrixPredictableQuadVar D ℱ μ k ω =
        H ω + ψ • V ω by simp only [H, V, matrixPredictableQuadVar_succ, smul_add]; abel]
    exact add_le_add_right hlog_le (H ω)
  have harg_symm : (H ω + cfc Real.log (∫ y, NormedSpace.exp (θ • D k y) ∂ν)).IsSymm :=
    hH_symm.add (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)))
  calc μ[S (k + 1) | ℱ k] ω
      = ∫ y, (NormedSpace.exp (H y + θ • D k y)).trace ∂ν := by rw [hkerS]; simp_rw [hS_succ]; rfl
    _ = ∫ y, (NormedSpace.exp (H ω + θ • D k y)).trace ∂ν :=
          integral_congr_ae (by filter_upwards [hHeq] with y hy; rw [hy])
    _ ≤ (NormedSpace.exp (H ω + cfc Real.log (∫ y, NormedSpace.exp (θ • D k y) ∂ν))).trace :=
          Matrix.integral_trace_exp_add_le_real hH_symm hZ_meas hZ_symm hZ_bdd
    _ ≤ S k ω := Matrix.trace_exp_le_of_le_real harg_symm harg_le

/-- Expectation upper bound for Tropp's exponential matrix supermartingale: at every time `n : ℕ`,
`∫ ω, matrixFreedmanProcess D ℱ μ R θ n ω ∂μ ≤ Fintype.card d`. -/
theorem integral_matrixFreedmanProcess_le_card
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R)
    (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) (hθ : 0 ≤ θ) (hθR : θ * R < 3) (n : ℕ) :
    ∫ ω, matrixFreedmanProcess D ℱ μ R θ n ω ∂μ ≤ (Fintype.card d : ℝ) := by
  have hle := (supermartingale_matrixFreedmanProcess hD_meas hD_symm hD_bdd hD_mean hθ hθR
    ).setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simpa only [Measure.restrict_univ, matrixFreedmanProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul] using hle

end SupermartingaleProof

end TroppSupermartingale

/-! ### 3. One-Sided and Two-Sided Matrix Freedman Inequalities -/

section MatrixFreedman

variable {Ω d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {m0 : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  {D : ℕ → Ω → Matrix d d ℝ} {R t v : ℝ}

/-- **One-sided anytime Matrix Freedman inequality (Tropp, 2011)**: for `(ℱ (k + 1))`-strongly
measurable symmetric matrix increments `D` with `‖D k‖ ≤ R` a.s. (`0 ≤ R`) and `μ[D k | ℱ k] =ᵐ 0`,
every `0 ≤ t` and `0 < v` satisfy
`μ.real {ω | ∃ k, t ≤ (∑ j < k, D j ω).lambdaMax ∧ ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
(Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3))`. -/
theorem measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hR : 0 ≤ R)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k : ℕ,
        t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      mul_zero, add_zero, Real.exp_zero, mul_one]
    have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hcard
  let denom : ℝ := v + R * t / 3; have hdenom : 0 < denom := by positivity
  let θ : ℝ := t / denom; have hθ : 0 ≤ θ := div_nonneg ht_pos.le hdenom.le
  have hθR : θ * R < 3 := by
    rw [show θ * R = t * R / denom from div_mul_eq_mul_div t denom R, div_lt_iff₀ hdenom]
    dsimp only [denom]; linarith
  let ψ : ℝ := freedmanCumulant R θ; have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hθR
  have hexp_id : θ * t - ψ * v = (t ^ 2 / 2) / denom := by
    have h1 : 1 - θ * R / 3 = v / denom := by dsimp only [θ, denom]; field_simp; ring
    dsimp only [ψ]; rw [freedmanCumulant_def, h1]; dsimp only [θ]; field_simp; ring
  let l : ℝ := Real.exp ((t ^ 2 / 2) / denom); have hl : 0 < l := Real.exp_pos _
  have hS := supermartingale_matrixFreedmanProcess hD_meas hD_symm hD_bdd hD_mean hθ hθR
  have hS0 := ae_nonneg_matrixFreedmanProcess hD_meas hD_symm hD_bdd θ
  have hsub : {ω | ∃ k : ℕ, t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤ᵐ[μ]
      {ω | ∃ k : ℕ, l ≤ matrixFreedmanProcess D ℱ μ R θ k ω} := by
    filter_upwards [ae_all_iff.mpr hD_symm,
      ae_all_iff.mpr (ae_posSemidef_matrixPredictableQuadVar hD_meas hD_symm hD_bdd)] with
      ω hDs hWpsd
    rintro ⟨k, hlam, hWv⟩; refine ⟨k, ?_⟩
    set M := ∑ j ∈ Finset.range k, D j ω
    have hM_symm : M.IsSymm := isSymm_sum_range (fun j ↦ D j ω) (fun j _ ↦ hDs j)
    have hW_le : matrixPredictableQuadVar D ℱ μ k ω ≤ v • (1 : Matrix d d ℝ) := by
      have hW_symm := Matrix.isHermitian_iff_isSymm.mp (hWpsd k).isHermitian
      rw [← hW_symm.lambdaMax_le_iff_le_smul_one, (hWpsd k).lambdaMax_eq_norm]; exact hWv
    have hψW_le : ψ • matrixPredictableQuadVar D ℱ μ k ω ≤ (ψ * v) • (1 : Matrix d d ℝ) := by
      rw [Matrix.le_iff] at hW_le ⊢; simpa only [mul_smul, ← smul_sub] using hW_le.smul hψ
    set B := θ • M - (ψ * v) • (1 : Matrix d d ℝ)
    have hB_symm : B.IsSymm := (hM_symm.smul θ).sub (Matrix.isSymm_one.smul (ψ * v))
    have hB_le : B ≤ θ • M - ψ • matrixPredictableQuadVar D ℱ μ k ω := by
      rw [Matrix.le_iff] at hψW_le ⊢; simpa only [B, sub_sub_sub_cancel_left] using hψW_le
    have hB_lam : θ * t - ψ * v ≤ B.lambdaMax := by
      rw [lambdaMax_sub_smul_one (hM_symm.smul θ) (ψ * v), hM_symm.lambdaMax_smul hθ]
      linarith [mul_le_mul_of_nonneg_left hlam hθ]
    exact (by rw [hexp_id] : l = Real.exp (θ * t - ψ * v)).trans_le <|
      (Real.exp_le_exp.mpr hB_lam).trans <| (exp_lambdaMax_le_trace_exp hB_symm).trans <|
        Matrix.trace_exp_le_of_le_real hB_symm hB_le
  have hint0 : ∫ ω, matrixFreedmanProcess D ℱ μ R θ 0 ω ∂μ = (Fintype.card d : ℝ) := by
    simp [integral_const, probReal_univ]
  calc μ.real {ω | ∃ k : ℕ, t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v}
      ≤ μ.real {ω | ∃ k : ℕ, l ≤ matrixFreedmanProcess D ℱ μ R θ k ω} := measureReal_mono_ae hsub
    _ ≤ (∫ ω, matrixFreedmanProcess D ℱ μ R θ 0 ω ∂μ) / l := hS.measureReal_exists_ge_le hS0 hl
    _ = (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / denom) := by
        rw [hint0, div_eq_mul_inv]; dsimp only [l]; rw [← Real.exp_neg, neg_div]

/-- **One-sided finite-horizon Matrix Freedman inequality**: horizon `k ≤ N` specialization of
`measureReal_exists_lambdaMax_sum_ge_and_quadVar_le`. -/
theorem measureReal_exists_le_lambdaMax_sum_ge_and_quadVar_le
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hR : 0 ≤ R)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
    (N : ℕ) (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k ≤ N,
        t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) :=
  (measureReal_mono (by rintro _ ⟨k, _, h1, h2⟩; exact ⟨k, h1, h2⟩)).trans
    (measureReal_exists_lambdaMax_sum_ge_and_quadVar_le hD_meas hD_symm hR hD_bdd hD_mean ht hv)

/-- **Two-sided anytime Matrix Freedman inequality (Tropp, 2011)**:
`μ.real {ω | ∃ k, t ≤ ‖∑ j < k, D j ω‖ ∧ ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3))`. -/
theorem measureReal_exists_norm_sum_ge_and_quadVar_le
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hR : 0 ≤ R)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k : ℕ,
        t ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) := by
  have hneg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] ((-D) k) := fun k ↦ (hD_meas k).neg
  have hneg_symm : ∀ k, ∀ᵐ ω ∂μ, ((-D) k ω).IsSymm := fun k ↦ by
    filter_upwards [hD_symm k] with ω hω; exact hω.neg
  have hneg_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖(-D) k ω‖ ≤ R := fun k ↦ by
    filter_upwards [hD_bdd k] with ω hω; simpa only [Pi.neg_apply, norm_neg] using hω
  have hneg_mean : ∀ k, μ[(-D) k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    refine (condExp_neg (D k) (ℱ k)).trans ?_
    filter_upwards [hD_mean k] with ω hω; simp only [Pi.neg_apply, Pi.zero_apply, hω, neg_zero]
  have hpos := measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
    hD_meas hD_symm hR hD_bdd hD_mean ht hv
  have hneg := measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
    hneg_meas hneg_symm hR hneg_bdd hneg_mean ht hv
  have hsub : {ω | ∃ k : ℕ, t ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤ᵐ[μ]
      ({ω | ∃ k : ℕ, t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ∪
        {ω | ∃ k : ℕ, t ≤ (∑ j ∈ Finset.range k, (-D) j ω).lambdaMax ∧
          ‖matrixPredictableQuadVar (-D) ℱ μ k ω‖ ≤ v}) := by
    filter_upwards [ae_all_iff.mpr hD_symm] with ω hDs
    rintro ⟨k, hnorm, hWv⟩
    have hM_symm : (∑ j ∈ Finset.range k, D j ω).IsSymm :=
      isSymm_sum_range (fun j ↦ D j ω) (fun j _ ↦ hDs j)
    rw [hM_symm.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hnorm
    rcases hnorm with h1 | h2
    · exact Or.inl ⟨k, h1, hWv⟩
    · exact Or.inr ⟨k, by simpa only [Pi.neg_apply, Finset.sum_neg_distrib] using h2,
        by simpa only [matrixPredictableQuadVar_neg] using hWv⟩
  have hunion := (measureReal_mono_ae hsub).trans (measureReal_union_le _ _)
  linarith

/-- **Two-sided finite-horizon Matrix Freedman inequality**: horizon `k ≤ N` specialization of
`measureReal_exists_norm_sum_ge_and_quadVar_le`. -/
theorem measureReal_exists_le_norm_sum_ge_and_quadVar_le
    (hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) (hR : 0 ≤ R)
    (hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R) (hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
    (N : ℕ) (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k ≤ N,
        t ≤ ‖∑ j ∈ Finset.range k, D j ω‖ ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) :=
  (measureReal_mono (by rintro _ ⟨k, _, h1, h2⟩; exact ⟨k, h1, h2⟩)).trans
    (measureReal_exists_norm_sum_ge_and_quadVar_le hD_meas hD_symm hR hD_bdd hD_mean ht hv)

end MatrixFreedman

/-! ### 4. Vector Freedman Inequalities for `EuclideanSpace ℝ d` and Quantile Corollaries -/

section VectorFreedman

/-- Scalar Bernstein–Freedman quantile inversion: for `0 ≤ R`, `0 < v`, and `0 ≤ Λ`, setting
`t = √(2 * v * Λ) + (2 / 3) * R * Λ` gives `Λ ≤ (t ^ 2 / 2) / (v + R * t / 3)`. -/
theorem freedman_quantile_le {R v Λ : ℝ} (hR : 0 ≤ R) (hv : 0 < v) (hΛ : 0 ≤ Λ) :
    Λ ≤ ((Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ) ^ 2 / 2) /
      (v + R * (Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ) / 3) := by
  set s : ℝ := Real.sqrt (2 * v * Λ); have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * v * Λ := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < v + R * (s + (2 / 3) * R * Λ) / 3)]
  have hdiff : (s + (2 / 3) * R * Λ) ^ 2 / 2 - Λ * (v + R * (s + (2 / 3) * R * Λ) / 3) =
      (1 / 3) * R * Λ * s := by linear_combination (1 / 2 : ℝ) * hs2
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 3) * R) hΛ) hs]

section EuclideanBounds

variable {Ω d : Type*} [Fintype d] {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → EuclideanSpace ℝ d} {R t v Λ : ℝ}

/-- **Anytime Vector Freedman inequality for `EuclideanSpace ℝ d`**: via `hermitDilation`, for
`(ℱ (k + 1))`-strongly measurable increments `X` with `‖X k‖ ≤ R` a.s. (`0 ≤ R`) and
`μ[X k | ℱ k] =ᵐ 0`, every `0 ≤ t` and `0 < v` satisfy
`μ.real {ω | ∃ k, t ≤ ‖∑ j < k, X j ω‖ ∧ ∑ j < k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤
(Fintype.card d + 1 : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3))`. -/
theorem measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k : ℕ,
        t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤
      (Fintype.card d + 1 : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) := by
  classical
  let L : EuclideanSpace ℝ d →L[ℝ] Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ :=
    (EuclideanSpace.hermitDilationLI d).toLinearMap.toContinuousLinearMap
  have hL_eq (x : EuclideanSpace ℝ d) : L x = EuclideanSpace.hermitDilation x :=
    EuclideanSpace.hermitDilationLI_apply x
  let D : ℕ → Ω → Matrix (d ⊕ Fin 1) (d ⊕ Fin 1) ℝ := fun k ω ↦ L (X k ω)
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦
    L.continuous.comp_stronglyMeasurable (hX_meas k)
  have hD_symm : ∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm := fun k ↦ ae_of_all _ fun ω ↦ by
    rw [show D k ω = L (X k ω) from rfl, hL_eq]; exact EuclideanSpace.isSymm_hermitDilation (X k ω)
  have hD_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ R := fun k ↦ by
    filter_upwards [hX_bdd k] with ω hω
    simpa only [D, hL_eq, EuclideanSpace.norm_hermitDilation] using hω
  have hD_mean : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have hXk_int : Integrable (X k) μ :=
      Integrable.of_bound ((hX_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable R (hX_bdd k)
    filter_upwards [(L.comp_condExp_comm hXk_int (m := ℱ k)).symm, hX_mean k] with ω hcomm hzero
    change μ[L ∘ X k | ℱ k] ω = 0
    rw [hcomm, Function.comp_apply, hzero, Pi.zero_apply, map_zero]
  have hvar_le : ∀ j,
      ∀ᵐ ω ∂μ, ‖μ[fun ω' ↦ (D j ω') ^ 2 | ℱ j] ω‖ ≤ μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω := fun j ↦ by
    have hDj2_int := integrable_sq_of_ae_norm_le ((hD_meas j).mono (ℱ.le (j + 1))) (hD_bdd j)
    have hXj2_int : Integrable (fun ω' ↦ ‖X j ω'‖ ^ 2) μ :=
      Integrable.of_bound (((hX_meas j).mono (ℱ.le (j + 1))).norm.pow 2).aestronglyMeasurable
        (R ^ 2) (by
          filter_upwards [hX_bdd j] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
    filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le j) hDj2_int,
      condExp_ae_eq_integral_condExpKernel (ℱ.le j) hXj2_int,
      hXj2_int.condExpKernel_ae (m := ℱ j)] with ω hkerD hkerX hintX
    rw [hkerD, hkerX]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hintX (ae_of_all _ fun y ↦ ?_))
    have hnormD : ‖D j y‖ = ‖X j y‖ := by
      rw [show D j y = L (X j y) from rfl, hL_eq, EuclideanSpace.norm_hermitDilation]
    exact (norm_pow_le' (D j y) two_pos).trans_eq (by rw [hnormD])
  have hsub : {ω | ∃ k : ℕ, t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤ᵐ[μ]
      {ω | ∃ k : ℕ, t ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
        ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ v} := by
    filter_upwards [ae_all_iff.mpr hvar_le] with ω hvar
    rintro ⟨k, hnorm, hqv⟩; refine ⟨k, ?_, ?_⟩
    · have hsumD : ∑ j ∈ Finset.range k, D j ω =
          EuclideanSpace.hermitDilation (∑ j ∈ Finset.range k, X j ω) := by rw [← hL_eq, map_sum]
      rwa [hsumD, EuclideanSpace.lambdaMax_hermitDilation]
    · exact (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ hvar j).trans hqv
  have hmat := measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
    hD_meas hD_symm hR hD_bdd hD_mean ht hv
  rw [show (Fintype.card (d ⊕ Fin 1) : ℝ) = (Fintype.card d + 1 : ℝ) by
    simp [Fintype.card_sum]] at hmat
  exact (measureReal_mono_ae hsub).trans hmat

/-- **Finite-horizon Vector Freedman inequality for `EuclideanSpace ℝ d`**: horizon `k ≤ N`
specialization of `measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le`. -/
theorem measureReal_exists_le_norm_sum_euclidean_ge_and_quadVar_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (N : ℕ) (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k ≤ N,
        t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤
      (Fintype.card d + 1 : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + R * t / 3)) :=
  (measureReal_mono (by rintro _ ⟨k, _, h1, h2⟩; exact ⟨k, h1, h2⟩)).trans
    (measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le
      hX_meas hR hX_bdd hX_mean ht hv)

/-- **Anytime Vector Freedman quantile corollary**: for `0 ≤ Λ`, setting
`t = √(2 * v * Λ) + (2 / 3) * R * Λ` yields tail probability at most
`(Fintype.card d + 1 : ℝ) * Real.exp (-Λ)`. -/
theorem measureReal_exists_norm_sum_euclidean_quantile_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (hv : 0 < v) (hΛ : 0 ≤ Λ) :
    μ.real {ω | ∃ k : ℕ,
        Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤
      (Fintype.card d + 1 : ℝ) * Real.exp (-Λ) := by
  set t : ℝ := Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ
  have htail := measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le
    hX_meas hR hX_bdd hX_mean (by positivity : 0 ≤ t) hv
  refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg (freedman_quantile_le hR hv hΛ))

/-- **Finite-horizon Vector Freedman quantile corollary**: horizon `k ≤ N` specialization of
`measureReal_exists_norm_sum_euclidean_quantile_le`. -/
theorem measureReal_exists_le_norm_sum_euclidean_quantile_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (N : ℕ) (hv : 0 < v) (hΛ : 0 ≤ Λ) :
    μ.real {ω | ∃ k ≤ N,
        Real.sqrt (2 * v * Λ) + (2 / 3) * R * Λ ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ v} ≤
      (Fintype.card d + 1 : ℝ) * Real.exp (-Λ) :=
  (measureReal_mono (by rintro _ ⟨k, _, h1, h2⟩; exact ⟨k, h1, h2⟩)).trans
    (measureReal_exists_norm_sum_euclidean_quantile_le hX_meas hR hX_bdd hX_mean hv hΛ)

end EuclideanBounds

end VectorFreedman

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Bool` -/

section Witnesses

private def pauliX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma pauliX_isSymm : pauliX.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma pauliX_sq : pauliX ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma norm_pauliX : ‖pauliX‖ ≤ 1 := by
  have h1 : pauliXᴴ * pauliX = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, pauliX_isSymm.eq, ← sq, pauliX_sq]
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self pauliX; rw [h1] at hsq
  nlinarith [Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ), norm_nonneg pauliX]

private lemma lambdaMax_pauliX_smul (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (s • pauliX).lambdaMax = 1 := by
  have hsymm : (s • pauliX).IsSymm := pauliX_isSymm.smul s
  have hnorm : ‖s • pauliX‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]; rcases hs with rfl | rfl <;> simpa using norm_pauliX
  refine le_antisymm (hsymm.lambdaMax_le_norm.trans hnorm) ?_
  set lam := (s • pauliX).lambdaMax
  have hle : s • pauliX ≤ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    (hsymm.lambdaMax_le_iff_le_smul_one _).mp le_rfl
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else s
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
  simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, v,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliX,
    Matrix.of_apply] at hq
  rcases hs with rfl | rfl <;> norm_num at hq <;> linarith

private def oneStepFairCoin {E : Type*} [Zero E] [SMul ℝ E] (v : E) : ℕ → Bool → E
  | 0, b => fairCoinWalk 1 b • v
  | _ + 1, _ => 0

private abbrev fairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma oneStepFairCoin_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E} (hv : ‖v‖ ≤ 1) :
    (∀ k, StronglyMeasurable[fairCoinFiltration (k + 1)] (oneStepFairCoin v k)) ∧
    (∀ k, ∀ᵐ b ∂fairCoinMeasure, ‖oneStepFairCoin v k b‖ ≤ 1) ∧
    (∀ k, fairCoinMeasure[oneStepFairCoin v k | fairCoinFiltration k] =ᵐ[fairCoinMeasure] 0) := by
  refine ⟨fun | 0 => (martingale_fairCoinWalk.stronglyAdapted 1).smul stronglyMeasurable_const
              | _ + 1 => stronglyMeasurable_const,
    fun | 0 => ae_of_all _ fun b ↦ by
            rw [show oneStepFairCoin v 0 b = fairCoinWalk 1 b • v from rfl, norm_smul,
              Real.norm_eq_abs]; cases b <;> simpa using hv
        | _ + 1 => ae_of_all _ fun _ ↦ by simp [oneStepFairCoin],
    fun | 0 => by
            let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
            have h0 : fairCoinMeasure[fairCoinWalk 1 | fairCoinFiltration 0] =ᵐ[fairCoinMeasure]
                0 := by
              filter_upwards [martingale_fairCoinWalk.condExp_ae_eq (Nat.zero_le 1)] with b hb
              simpa only [fairCoinWalk_zero, Pi.zero_apply] using hb
            filter_upwards [(L.comp_condExp_comm (martingale_fairCoinWalk.integrable 1)
              (m := fairCoinFiltration 0)).symm, h0] with b hcb hb0
            change fairCoinMeasure[L ∘ fairCoinWalk 1 | fairCoinFiltration 0] b = 0
            rw [hcb, Function.comp_apply, hb0, Pi.zero_apply, map_zero]
        | m + 1 => by
            change fairCoinMeasure[0 | fairCoinFiltration (m + 1)] =ᵐ[fairCoinMeasure] 0
            rw [condExp_zero]⟩

/-- Non-vacuity witness for Matrix Freedman on `Bool` with non-diagonal `2 × 2` Pauli increments. -/
theorem exists_nontrivial_matrix_freedman :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) ∧ (∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ 1) ∧
      (∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) ∧ D 0 true ≠ D 0 false ∧ D 0 true 0 1 ≠ 0 ∧
      0 < μ.real {ω | ∃ k : ℕ, 1 ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ 1} ∧
      μ.real {ω | ∃ k : ℕ, 1 ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ 1} ≤
        (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  let D := oneStepFairCoin pauliX
  obtain ⟨hD_meas, hD_bdd, hD_mean⟩ := oneStepFairCoin_props norm_pauliX
  have hD_symm : ∀ k, ∀ᵐ b ∂fairCoinMeasure, (D k b).IsSymm := fun k ↦ ae_of_all _ fun b ↦ by
    cases k with | zero => exact pauliX_isSymm.smul _ | succ _ => exact Matrix.isSymm_zero
  refine ⟨fairCoinMeasure, fairCoinFiltration, D, inferInstance, hD_meas, hD_symm, hD_bdd, hD_mean,
    fun h ↦ by
      have := congr_fun₂ h 0 1; simp [D, oneStepFairCoin, pauliX] at this; norm_num at this,
    by simp [D, oneStepFairCoin, pauliX], ?_,
    measureReal_exists_lambdaMax_sum_ge_and_quadVar_le
      hD_meas hD_symm zero_le_one hD_bdd hD_mean zero_le_one zero_lt_one⟩
  have hW1 (b : Bool) : matrixPredictableQuadVar D fairCoinFiltration fairCoinMeasure 1 b = 1 := by
    rw [matrixPredictableQuadVar_succ, matrixPredictableQuadVar_zero, zero_add,
      show (fun ω' : Bool ↦ (D 0 ω') ^ 2) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        ext ω' i j; have h1 : (D 0 ω') ^ 2 = 1 := by
          cases ω' <;> simp [D, oneStepFairCoin, pauliX_sq]
        rw [h1], condExp_const (fairCoinFiltration.le 0)]
  have huniv : {ω : Bool | ∃ k : ℕ, 1 ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
      ‖matrixPredictableQuadVar D fairCoinFiltration fairCoinMeasure k ω‖ ≤ 1} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨1, ?_, by rw [hW1 b]; exact Matrix.l2_opNorm_one_le⟩
    simp only [Finset.sum_range_one, D, oneStepFairCoin]
    exact (lambdaMax_pauliX_smul _ (by cases b <;> simp)).ge
  rw [huniv, probReal_univ]; exact zero_lt_one

/-- Non-vacuity witness for Vector Freedman on `Bool` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_vector_freedman :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ 1) ∧ (∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) ∧ X 0 true ≠ X 0 false ∧
      0 < μ.real {ω | ∃ k : ℕ, 1 ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
          ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ 1} ∧
      μ.real {ω | ∃ k : ℕ, 1 ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
          ∑ j ∈ Finset.range k, μ[fun ω' ↦ ‖X j ω'‖ ^ 2 | ℱ j] ω ≤ 1} ≤
        (Fintype.card (Fin 2) + 1 : ℝ) * Real.exp (-(1 ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let X := oneStepFairCoin e₀
  obtain ⟨hX_meas, hX_bdd, hX_mean⟩ := oneStepFairCoin_props he₀.le
  refine ⟨fairCoinMeasure, fairCoinFiltration, X, inferInstance, hX_meas, hX_bdd, hX_mean,
    fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [X, oneStepFairCoin, e₀] at this; norm_num at this, ?_,
    measureReal_exists_norm_sum_euclidean_ge_and_quadVar_le
      hX_meas zero_le_one hX_bdd hX_mean zero_le_one zero_lt_one⟩
  have hV1 (b : Bool) : ∑ j ∈ Finset.range 1,
      fairCoinMeasure[fun ω' ↦ ‖X j ω'‖ ^ 2 | fairCoinFiltration j] b = 1 := by
    rw [Finset.sum_range_one, show (fun ω' : Bool ↦ ‖X 0 ω'‖ ^ 2) = fun _ ↦ (1 : ℝ) by
      ext ω'; rw [show X 0 ω' = fairCoinWalk 1 ω' • e₀ from rfl, norm_smul, he₀, mul_one,
        Real.norm_eq_abs]; cases ω' <;> simp, condExp_const (fairCoinFiltration.le 0)]
  have huniv : {ω : Bool | ∃ k : ℕ, 1 ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
      ∑ j ∈ Finset.range k,
        fairCoinMeasure[fun ω' ↦ ‖X j ω'‖ ^ 2 | fairCoinFiltration j] ω ≤ 1} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨1, ?_, (hV1 b).le⟩
    simp only [Finset.sum_range_one, X, oneStepFairCoin, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    cases b <;> simp
  rw [huniv, probReal_univ]; exact zero_lt_one

/-- Sharpness counterexample when zero conditional mean is dropped (`D k ω = 1`, `t = v = 6`). -/
theorem not_matrix_freedman_without_zero_mean :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, (D k ω).IsSymm) ∧ (∀ k, ∀ᵐ ω ∂μ, ‖D k ω‖ ≤ 1) ∧
      ¬ (μ.real {ω | ∃ k ≤ 6, (6 : ℝ) ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
          ‖matrixPredictableQuadVar D ℱ μ k ω‖ ≤ 6} ≤
        (Fintype.card (Fin 2) : ℝ) * Real.exp (-((6 : ℝ) ^ 2 / 2) / (6 + 1 * 6 / 3))) := by
  let D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h6 : (6 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (6 : ℝ) • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 6 (1 : Matrix (Fin 2) (Fin 2) ℝ)]; norm_num
  refine ⟨fairCoinMeasure, fairCoinFiltration, D, inferInstance, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ae_of_all _ fun _ ↦ Matrix.isSymm_one,
    fun _ ↦ ae_of_all _ fun _ ↦ Matrix.l2_opNorm_one_le, ?_⟩
  have hW6 (b : Bool) : matrixPredictableQuadVar D fairCoinFiltration fairCoinMeasure 6 b =
      (6 : ℝ) • 1 := by
    rw [matrixPredictableQuadVar_def, Finset.sum_congr rfl fun k _ ↦ by
      rw [show (fun ω' : Bool ↦ (D k ω') ^ 2) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        ext ω' i j; simp [D], condExp_const (fairCoinFiltration.le k)],
      Finset.sum_const, Finset.card_range, h6]
  have huniv : {ω : Bool | ∃ k ≤ 6, (6 : ℝ) ≤ (∑ j ∈ Finset.range k, D j ω).lambdaMax ∧
      ‖matrixPredictableQuadVar D fairCoinFiltration fairCoinMeasure k ω‖ ≤ 6} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨6, le_rfl, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_range, h6,
        Matrix.isSymm_one.lambdaMax_smul (by norm_num : (0 : ℝ) ≤ 6), Matrix.lambdaMax_one, mul_one]
    · rw [hW6 b, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      linarith [Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ)]
  rw [huniv, probReal_univ, Fintype.card_fin]
  have hexp_neg : Real.exp (-((6 : ℝ) ^ 2 / 2) / (6 + 1 * 6 / 3)) ≤ 4 / 13 := by
    rw [show -((6 : ℝ) ^ 2 / 2) / (6 + 1 * 6 / 3) = -(9 / 4 : ℝ) by norm_num, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (9 / 4 : ℝ)])
  push Not; norm_num; linarith

end Witnesses
end MeasureTheory
end
