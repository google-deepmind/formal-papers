module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import PaperLib.Probability.Concentration.MatrixBernstein.Classic

/-!
# Classical Self-Adjoint Matrix Bernstein Inequalities

Compatibility and sharpness-witness module built on
`PaperLib.Probability.Concentration.MatrixBernstein.Classic`, delegating the abstract MGF-to-tail
reduction, the independent matrix-variance bounds, and the scalar variance-bound corollaries
directly to `Classic.lean` while preserving the `classical_matrix_bernstein_*` and
`probReal_lambdaMax_ge_le_of_trace_exp_mgf_card` compatibility API and providing sharpness
witnesses:

1. **Abstract MGF-to-tail reduction (`Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_card`)**:
   Delegates directly to `Matrix.probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf`.
2. **Independent classical Matrix Bernstein inequalities (matrix variance `V`)**:
   `Matrix.classical_matrix_bernstein_lambdaMax`, `Matrix.classical_matrix_bernstein_norm`, and
   `Matrix.classical_matrix_bernstein_norm_gt`, delegating directly to
   `Matrix.matrix_bernstein_lambdaMax`, `Matrix.matrix_bernstein_norm`, and
   `Matrix.matrix_bernstein_norm_gt` in `Classic.lean`.
3. **Scalar variance-bound corollaries (`‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`)**:
   `Matrix.classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le`,
   `Matrix.classical_matrix_bernstein_norm_of_norm_sum_sq_le`, and
   `Matrix.classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le`, delegating directly to
   `PaperLib.Probability.Concentration.MatrixBernstein.Classic`.
4. **Non-vacuity and sharpness witnesses**:
   An unnamed `Fin 2` Rademacher `example` witness and public sharpness witnesses
   `Matrix.not_classical_matrix_bernstein_without_centering_fin_two`,
   `Matrix.not_classical_matrix_bernstein_without_variance_bound_fin_two`, and
   `Matrix.not_classical_matrix_bernstein_empty`.

## Main declarations

* `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_card`
* `Matrix.classical_matrix_bernstein_lambdaMax`, `Matrix.classical_matrix_bernstein_norm`,
  `Matrix.classical_matrix_bernstein_norm_gt`
* `Matrix.classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le`,
  `Matrix.classical_matrix_bernstein_norm_of_norm_sum_sq_le`,
  `Matrix.classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le`
* `Matrix.not_classical_matrix_bernstein_without_centering_fin_two`,
  `Matrix.not_classical_matrix_bernstein_without_variance_bound_fin_two`,
  `Matrix.not_classical_matrix_bernstein_empty`

## References

* Jiale Linghu, Yangshuai Wang, *Residual-Christoffel Sampling for Random Feature Collocation of
  Linear PDEs*, arXiv:2607.13382 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Abstract Centered-MGF to Ambient-Dimension Tail Lemma -/

section AbstractTail

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- **Abstract centered-MGF to ambient-dimension one-sided tail lemma**: if `d` is nonempty and
centered bounded symmetric `Y` satisfies the matrix trace-exponential MGF bound
`∫ (exp (θ • Y) - 1).trace ≤ (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace` for all
`θ ≥ 0` with `θ * b < 3`, then for every `s ≥ 0` (including `(V = 0, s = 0)`),
`μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ (Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3))`.
-/
theorem probReal_lambdaMax_ge_le_of_trace_exp_mgf_card {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b : ℝ} (hb : 0 ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        (exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) • V) - 1).trace)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  suffices h : μ.real {ω | s ≤ (Y ω - ∫ ω', Y ω' ∂μ).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) by
    simpa [hYmean] using h
  rw [hYmean]
  simp only [sub_zero]
  exact probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf hYm hYs hYb hb hV.isHermitian hmgf hs

end AbstractTail

/-! ### 2. Classical Independent Matrix Bernstein Inequalities -/

section IndependentTail

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}

/-- **Classical self-adjoint Matrix Bernstein inequality (one-sided `lambdaMax`)** on nonempty
`d`, for independent centered bounded symmetric random matrices `Z i` (`i ∈ s_idx`) with
`∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V` and `V.PosSemidef`, with sharp ambient prefactor
`Fintype.card d`. -/
theorem classical_matrix_bernstein_lambdaMax [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have h := matrix_bernstein_lambdaMax hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV_le hs
  rw [← hV.lambdaMax_eq_norm] at h ⊢
  exact h

/-- **Classical self-adjoint Matrix Bernstein inequality (two-sided operator norm)** on nonempty
`d`, for independent centered bounded symmetric random matrices `Z i` (`i ∈ s_idx`), with sharp
ambient prefactor `2 * Fintype.card d`. -/
theorem classical_matrix_bernstein_norm [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have h := matrix_bernstein_norm hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV_le hs
  rw [← hV.lambdaMax_eq_norm] at h ⊢
  exact h

/-- **Classical self-adjoint Matrix Bernstein inequality (strict two-sided operator norm)** for all
finite `d` (including empty `d`). -/
theorem classical_matrix_bernstein_norm_gt (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := by
  have h := matrix_bernstein_norm_gt hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV_le hs
  rw [← hV.lambdaMax_eq_norm] at h ⊢
  exact h

/-- **Scalar-variance classical Matrix Bernstein inequality (one-sided `lambdaMax`)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax}` is at most
`(Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (v + b * s / 3))`. -/
theorem classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le [Nonempty d]
    (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) :=
  matrix_bernstein_lambdaMax_of_norm_sum_sq_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hv
    hV_norm hs

/-- **Scalar-variance classical Matrix Bernstein inequality (two-sided operator norm)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖}` is at most
`2 * (Fintype.card d : ℝ) * exp (-(s ^ 2 / 2) / (v + b * s / 3))`. -/
theorem classical_matrix_bernstein_norm_of_norm_sum_sq_le [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) :=
  matrix_bernstein_norm_of_norm_sum_sq_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hv hV_norm hs

/-- **Scalar-variance classical Matrix Bernstein inequality (strict two-sided operator norm)** for
all finite `d` (including empty `d`). -/
theorem classical_matrix_bernstein_norm_gt_of_norm_sum_sq_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) :=
  matrix_bernstein_norm_gt_of_norm_sum_sq_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hv hV_norm hs

end IndependentTail

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma prob_fin2_uniform_cl :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma iIndepFun_fin1_cl {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 1 → Ω → β) : iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp
  · have hs : s = {i} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
    subst hs; simp

private lemma iIndepFun_const_cl {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → β) :
    iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _
  by_cases hmem : ∀ i ∈ s, c i ∈ t i
  · have hlhs : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' t i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hmem
    have hrhs : ∀ i ∈ s, μ ((fun _ : Ω ↦ c i) ⁻¹' t i) = 1 := fun i hi ↦ by
      rw [show (fun _ : Ω ↦ c i) ⁻¹' t i = Set.univ by
        ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem i hi, measure_univ]
    rw [hlhs, measure_univ, Finset.prod_eq_one hrhs]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hnot⟩ := hmem
    have hlhs : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' t i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; exact hnot (h i₀ hi₀)
    have hi₀_empty : (fun _ : Ω ↦ c i₀) ⁻¹' t i₀ = ∅ := by ext ω; simp [hnot]
    rw [hlhs, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by rw [hi₀_empty, measure_empty])

private lemma rademacher_fin2_props :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
      (∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
      μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_fin1_cl Z
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (measurable_of_finite (Z i)).aemeasurable
  have hZ_symm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact isSymm_one
      · exact isSymm_one.neg
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun _ ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [μ, Z, Measure.real]
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := fun _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact l2_opNorm_one_le
      · rw [norm_neg]; exact l2_opNorm_one_le
  have hZ_sq : ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Finset.univ_unique, Fin.default_eq_zero, sum_singleton,
      integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    have h1 : ∀ ω : Fin 2, (Z 0 ω) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun ω ↦ by
      dsimp only [Z]; split_ifs <;> simp
    simp only [h1, Measure.real]
    rw [← add_smul]
    simp [μ]
    norm_num
  have hlam_neg : (-1 : Matrix (Fin 2) (Fin 2) ℝ).lambdaMax ≤ -1 :=
    (isSymm_one.neg.lambdaMax_le_iff_le_smul_one (-1)).mpr (by simp)
  have hprob_lam : μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 := by
    have hset : {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = {0} := by
      ext ω; rw [mem_ofPred_eq, mem_singleton_iff]
      fin_cases ω
      · simp [Z]
      · change 1 ≤ (∑ i : Fin 1, Z i 1).lambdaMax ↔ (1 : Fin 2) = 0
        have hsum1 : ∑ i : Fin 1, Z i 1 = -1 := by simp [Z]
        rw [hsum1]
        exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h (by decide)⟩
    rw [hset, Measure.real]; simp [μ]
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hprob_norm : μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    have hset : {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.univ_unique,
        Fin.default_eq_zero, sum_singleton, Z]
      split_ifs <;> simp [hnorm_one]
    rw [hset, probReal_univ]
  exact ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩

/-- **Positive `Fin 2` Rademacher witness**: under uniform `μ` on `Fin 2` with `Z 0 = ![1, -1]`
and `V = 1`, verifies non-vacuity of `classical_matrix_bernstein_lambdaMax` (tail `1 / 2`) and
`classical_matrix_bernstein_norm` (tail `1`), `V.intrinsicDim = 2`, and the strict prefactor gap
`2 * Fintype.card (Fin 2) < 4 * V.intrinsicDim` (`4 < 8`) relative to the intrinsic-dimension
Matrix Bernstein bound. -/
example :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧ V.PosSemidef ∧
        ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧ V.intrinsicDim = 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) < 4 * V.intrinsicDim := by
  obtain ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩ :=
    rademacher_fin2_props
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdim : V.intrinsicDim = 2 := by simp [V]
  have hlam_bound := classical_matrix_bernstein_lambdaMax hZ_ind hZ_meas zero_le_one
    (fun i _ ↦ hZ_symm i) (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i) PosDef.one.posSemidef
    hZ_sq.le zero_le_one
  have hnorm_bound := classical_matrix_bernstein_norm hZ_ind hZ_meas zero_le_one
    (fun i _ ↦ hZ_symm i) (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i) PosDef.one.posSemidef
    hZ_sq.le zero_le_one
  have hgap : 2 * (Fintype.card (Fin 2) : ℝ) < 4 * V.intrinsicDim := by
    rw [hdim, Fintype.card_fin]; norm_num
  exact ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, PosDef.one.posSemidef,
    hZ_sq.le, hdim, hprob_lam, hprob_norm, hlam_bound, hnorm_bound, hgap⟩

/-- **Sharpness witness for centering (`∫ Z = 0`)**: on `Fin 2` with `8` deterministic identity
summands `Z _ _ = 1` (`b = 1`, `V = (8 : ℝ) • 1`), every hypothesis of
`classical_matrix_bernstein_lambdaMax` and `classical_matrix_bernstein_norm` holds except
zero mean, and at `s = 8` both bounds fail (`1 > 4 * exp (-3) > 2 * exp (-3)`). -/
theorem not_classical_matrix_bernstein_without_centering_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let V : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        V.PosSemidef ∧ ∑ i : Fin 8, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        (∃ i : Fin 8, ∫ ω, Z i ω ∂μ ≠ 0) ∧
        μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = 1 ∧
        μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 8 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_const_cl (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun _ ↦ aemeasurable_const
  have hZ_symm : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ isSymm_one
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ l2_opNorm_one_le
  have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 8)
  have hV_le : ∑ i : Fin 8, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    simp only [Z, one_pow, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num [V]
  have hnot_zero : ∃ i : Fin 8, ∫ ω, Z i ω ∂μ ≠ 0 := ⟨0, by
    rw [integral_const, probReal_univ, one_smul]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp at h00⟩
  have hsum_eq : ∀ ω : Fin 2, ∑ i : Fin 8, Z i ω = V := fun ω ↦ by
    simp only [Z, sum_const, card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num [V]
  have hV_norm : ‖V‖ = 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← PosDef.one.posSemidef.lambdaMax_eq_norm,
      lambdaMax_one, mul_one]
  have hV_lam : V.lambdaMax = 8 := by rw [hV_psd.lambdaMax_eq_norm, hV_norm]
  have hprob_lam : μ.real {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = 1 := by
    rw [show {ω : Fin 2 | 8 ≤ (∑ i : Fin 8, Z i ω).lambdaMax} = Set.univ by
      ext ω; simp [hsum_eq ω, hV_lam], probReal_univ]
  have hprob_norm : μ.real {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = 1 := by
    rw [show {ω : Fin 2 | 8 ≤ ‖∑ i : Fin 8, Z i ω‖} = Set.univ by
      ext ω; simp [hsum_eq ω, hV_norm], probReal_univ]
  have hexp_lt : Real.exp (-(8 ^ 2 / 2) / (‖V‖ + 1 * 8 / 3)) < 1 / 4 := by
    rw [hV_norm, show -(8 ^ 2 / 2) / ((8 : ℝ) + 1 * 8 / 3) = -3 by norm_num, Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
    simp [sum_range_succ, Nat.factorial] at hsum
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_bdd, hV_psd, hV_le, hnot_zero,
    hprob_lam, hprob_norm, ?_, ?_⟩
  · rw [hprob_lam, hcard]; linarith
  · rw [hprob_norm, hcard]; linarith

/-- **Sharpness witness for the variance bound (`‖∑ ∫ (Z i)^2‖ ≤ v`)**: on `Fin 2` with the
centered Rademacher witness (`‖∑ ∫ (Z i)^2‖ = 1`), taking the smaller scalar proxy `v = 1 / 100`
strictly breaks both `classical_matrix_bernstein_lambdaMax_of_norm_sum_sq_le` and
`classical_matrix_bernstein_norm_of_norm_sum_sq_le` at `s = 1`. -/
theorem not_classical_matrix_bernstein_without_variance_bound_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let v : ℝ := 1 / 100
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧ (0 : ℝ) ≤ v ∧
        ¬ (‖∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) ∧
        μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 / 2 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (v + 1 * 1 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (v + 1 * 1 / 3))) := by
  obtain ⟨hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, hZ_sq, hprob_lam, hprob_norm⟩ :=
    rademacher_fin2_props
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ω ↦ if ω = 0 then 1 else -1
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]
  have hnot_var : ¬ (‖∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ (1 / 100 : ℝ)) := by
    rw [hZ_sq, hnorm_one]; norm_num
  have hexp_lt : Real.exp (-(1 ^ 2 / 2) / ((1 / 100 : ℝ) + 1 * 1 / 3)) < 1 / 4 := by
    rw [show -(1 ^ 2 / 2) / ((1 / 100 : ℝ) + 1 * 1 / 3) = -(150 / 103 : ℝ) by norm_num,
      Real.exp_neg]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 150 / 103) 5
    simp [sum_range_succ, Nat.factorial] at hsum
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  refine ⟨μ, Z, hμ_prob, hZ_ind, hZ_meas, hZ_symm, hZ_mean, hZ_bdd, by norm_num, hnot_var,
    hprob_lam, hprob_norm, ?_, ?_⟩
  · rw [hprob_lam, hcard]; linarith
  · rw [hprob_norm, hcard]; linarith

/-- **Sharpness witness for `[Nonempty d]` at `s = 0`**: on `d = Empty` with `Z = 0`, `V = 0`,
`b = 0`, and `s = 0`, every hypothesis except `[Nonempty d]` holds, yet both the one-sided and
two-sided ambient-dimension bounds fail (`1 > 0`). -/
theorem not_classical_matrix_bernstein_empty :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix Empty Empty ℝ),
      let V : Matrix Empty Empty ℝ := 0
      IsEmpty Empty ∧ IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i, AEMeasurable (Z i) μ) ∧ (∀ i, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧
        (∀ i, ∫ ω, Z i ω ∂μ = 0) ∧ (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        V.PosSemidef ∧ ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
          (Fintype.card Empty : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          2 * (Fintype.card Empty : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Z : Fin 1 → Fin 2 → Matrix Empty Empty ℝ := 0
  have hμ_prob : IsProbabilityMeasure μ := prob_fin2_uniform_cl
  have hZ_ind : iIndepFun Z μ := iIndepFun_fin1_cl Z
  have hlam : μ.real {ω : Fin 2 | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 := by
    simp [Z, probReal_univ]
  have hnorm : μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    simp [Z, probReal_univ]
  refine ⟨μ, Z, inferInstance, hμ_prob, hZ_ind, fun _ ↦ aemeasurable_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero, fun _ ↦ by simp [Z],
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Z], PosSemidef.zero,
    by simp [Z], hlam, hnorm, ?_, ?_⟩
  · rw [hlam, Fintype.card_empty]; norm_num
  · rw [hnorm, Fintype.card_empty]; norm_num

end Witnesses

end Matrix

end
