/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

/-!
# Oliveira's Matrix Bernstein Inequality for Uncentered Sums

This module formalizes Oliveira's (2010) Matrix Bernstein concentration inequality for sums of
independent, possibly uncentered, bounded symmetric real random matrices `M i : Ω → Matrix d d ℝ`
under `Matrix.Norms.L2Operator` and `MatrixOrder`:

1. **Centering and uncentered variance domination**:
   For `AEMeasurable` symmetric `M i` with `‖M i ω‖ ≤ D` a.e., the centered variables
   `Z i ω := M i ω - ∫ ω', M i ω' ∂μ` satisfy `‖∫ M i‖ ≤ D`, `‖Z i ω‖ ≤ 2 * D` a.e., symmetry,
   zero mean, and the exact second-moment centering identity
   `∫ ω, (Z i ω) ^ 2 ∂μ = ∫ ω, (M i ω) ^ 2 ∂μ - (∫ ω', M i ω' ∂μ) ^ 2 ≤ ∫ ω, (M i ω) ^ 2 ∂μ`
   in `MatrixOrder`. Consequently, `W := ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ` is positive semidefinite
   (by `Matrix.posSemidef_sum_integral_sq`) and dominates `∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ`.
2. **Oliveira's one-sided eigenvalue and two-sided norm tail inequalities**:
   Combining `Matrix.integral_trace_exp_sum_sub_one_le` with the rational tilt
   `θ := t / (4 * ‖W‖ + 2 * D * t)` (where `θ * (2 * D) ≤ 1 < 3` and
   `g := θ ^ 2 / (2 * (1 - θ * (2 * D) / 3)) ≤ (3 / 4) * θ ^ 2`), the trace-exponential Markov
   inequality, and `IsSymm.l2_opNorm_eq_max_lambdaMax` yields the one-sided prefactor
   `Fintype.card d` and two-sided prefactor `2 * Fintype.card d` for `0 < t` (and for `0 ≤ t`
   when `[Nonempty d]`).
3. **Concrete non-vacuity and threshold sharpness witnesses**:
   A non-commuting, non-centered `Fin 2` witness with exact tail probabilities `1 / 4`
   (`lambdaMax`) and `1 / 2` (operator norm) and strict variance gap `∑ ∫ (Z i) ^ 2 < W`, alongside
   a zero-threshold sharpness witness distinguishing `IsEmpty d` from `Nonempty d`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `Matrix.isSymm_integral_of_ae`, `Matrix.ae_isSymm_sub_integral`,
  `Matrix.norm_integral_le_of_ae_norm_le`, `Matrix.ae_norm_sub_integral_le`,
  `Matrix.integral_sub_integral_eq_zero`, `Matrix.integral_sub_integral_sq_eq`,
  `Matrix.integral_sub_integral_sq_le`, `Matrix.sum_integral_sub_integral_sq_le`:
  centering and uncentered Loewner variance domination.
* `Matrix.oliveira_matrix_bernstein_lambdaMax`,
  `Matrix.oliveira_matrix_bernstein_lambdaMax_of_nonneg`:
  Oliveira's one-sided largest-eigenvalue tail bounds.
* `Matrix.oliveira_matrix_bernstein_norm`,
  `Matrix.oliveira_matrix_bernstein_norm_of_nonneg`:
  Oliveira's two-sided operator-norm tail bounds.
* `Matrix.oliveira_matrix_bernstein_witness_fin_two`,
  `Matrix.not_oliveira_matrix_bernstein_of_isEmpty_zero_threshold`:
  non-vacuity and zero-threshold empty-dimension sharpness witnesses.

## References

* R. I. Oliveira, *Sums of random Hermitian matrices and an inequality by Rudelson*,
  Electron. Commun. Probab. **15** (2010), 203–212, `doi:10.1214/ecp.v15-1544`, Theorem 1.2.
* J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*,
  Found. Comput. Math. **12** (2012), no. 4, 389–434, `doi:10.1007/s10208-011-9099-z`.
* R. Vershynin, *High-Dimensional Probability*,
  Cambridge Univ. Press, 2018, `doi:10.1017/9781108231596`.
* Eero Räty, István Tomon, *Large cuts in hypergraphs via energy*, arXiv:2410.01682 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Internal Helpers -/

private lemma continuous_trace_oliveira {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

private lemma continuous_exp_real_oliveira {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm_oliveira {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma trace_exp_smul_eq_sum_oliveira {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  let : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hθA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← CFC.real_exp_eq_normedSpace_exp hθA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma isSymm_finsetSum_oliveira {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi

private lemma isSymm_sum_ae_oliveira {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω
  exact isSymm_finsetSum_oliveira hω

private lemma norm_sum_le_ae_oliveira {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma integrable_trace_exp_smul_oliveira {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {r : ℝ}
    (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ r) (θ : ℝ) :
    Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    (continuous_trace_oliveira (d := d)).comp
      ((continuous_exp_real_oliveira (d := d)).comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|θ| * r)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  have hYb' : ‖θ • Y ω‖ ≤ |θ| * r := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg θ)
  exact (norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_exp_le_of_symm_oliveira (hs.smul θ) hYb') (Nat.cast_nonneg _))

private lemma measureReal_norm_ge_le_add_lambdaMax_oliveira {d Ω : Type*} [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (t : ℝ) :
    μ.real {ω | t ≤ ‖Y ω‖} ≤
      μ.real {ω | t ≤ (Y ω).lambdaMax} + μ.real {ω | t ≤ (-Y ω).lambdaMax} := by
  have hsub : {ω | t ≤ ‖Y ω‖} ⊆
      ({ω | t ≤ (Y ω).lambdaMax} ∪ {ω | t ≤ (-Y ω).lambdaMax}) ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω; rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    else Or.inr hsy
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((by simp [Measure.real, ae_iff.mp hYs] : _ = _).trans_le (measureReal_union_le _ _)))

private lemma oliveira_exponent_le {w D t : ℝ} (hw : 0 ≤ w) (hD : 0 ≤ D) (ht : 0 < t)
    (hden : 0 < 4 * w + 2 * D * t) :
    let θ := t / (4 * w + 2 * D * t)
    (θ ^ 2 / (2 * (1 - θ * (2 * D) / 3))) * w - θ * t ≤
      -(t ^ 2 / (8 * w + 4 * D * t)) := by
  intro θ
  have hθ2D_le : θ * (2 * D) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hden]
    linarith
  have hg_le : θ ^ 2 / (2 * (1 - θ * (2 * D) / 3)) ≤ (3 / 4 : ℝ) * θ ^ 2 := by
    have hden_g : (4 / 3 : ℝ) ≤ 2 * (1 - θ * (2 * D) / 3) := by linarith
    exact (div_le_div_of_nonneg_left (sq_nonneg θ) (by norm_num) hden_g).trans_eq (by ring)
  have hstep1 : (θ ^ 2 / (2 * (1 - θ * (2 * D) / 3))) * w - θ * t ≤
      (3 / 4 : ℝ) * θ ^ 2 * w - θ * t :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hg_le hw) _
  have hden2 : 8 * w + 4 * D * t = 2 * (4 * w + 2 * D * t) := by ring
  have hdiff : -(t ^ 2 / (8 * w + 4 * D * t)) - ((3 / 4 : ℝ) * θ ^ 2 * w - θ * t) =
      t ^ 2 * (5 * w + 4 * D * t) / (4 * (4 * w + 2 * D * t) ^ 2) := by
    simp only [θ, hden2]
    field_simp [hden.ne']
    ring
  have hstep2 : (3 / 4 : ℝ) * θ ^ 2 * w - θ * t ≤ -(t ^ 2 / (8 * w + 4 * D * t)) := by
    rw [← sub_nonneg, hdiff]
    have hnum : 0 ≤ 5 * w + 4 * D * t := by nlinarith
    exact div_nonneg (mul_nonneg (sq_nonneg t) hnum) (by positivity)
  exact hstep1.trans hstep2

private lemma probReal_lambdaMax_ge_le_of_trace_exp_bound {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {θ t C : ℝ} (hθ : 0 ≤ θ) (ht : 0 < t)
    (hf_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ)
    (hmgf : ∫ ω, (exp (θ • Y ω)).trace ∂μ ≤ (Fintype.card d : ℝ) * Real.exp C) :
    μ.real {ω | t ≤ (Y ω).lambdaMax} ≤ (Fintype.card d : ℝ) * Real.exp (C - θ * t) := by
  have hf_nonneg : 0 ≤ᵐ[μ] fun ω ↦ (exp (θ • Y ω)).trace := by
    filter_upwards [hYs] with ω hω
    rw [trace_exp_smul_eq_sum_oliveira (isHermitian_iff_isSymm.mpr hω) θ]
    exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hsub : {ω | t ≤ (Y ω).lambdaMax} ⊆
      {ω | Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace} ∪ {ω | ¬ (Y ω).IsSymm} :=
    fun ω (hω : t ≤ (Y ω).lambdaMax) ↦
      if hsy : (Y ω).IsSymm then Or.inl (by
        have hd : Nonempty d := by
          by_contra hne
          have : IsEmpty d := not_nonempty_iff.mp hne
          rw [lambdaMax_empty] at hω
          linarith
        have hH := isHermitian_iff_isSymm.mpr hsy
        obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
        change Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace
        rw [trace_exp_smul_eq_sum_oliveira hH θ]
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hω) hθ)).trans ?_
        exact single_le_sum (f := fun i ↦ Real.exp (θ * hH.eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))
      else Or.inr hsy
  have hmarkov : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp C :=
    calc Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax}
        ≤ Real.exp (θ * t) * μ.real {ω | Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace} :=
          mul_le_mul_of_nonneg_left
            ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by simp [Measure.real, ae_iff.mp hYs]))) (Real.exp_pos _).le
      _ ≤ ∫ ω, (exp (θ • Y ω)).trace ∂μ :=
          mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (θ * t))
      _ ≤ (Fintype.card d : ℝ) * Real.exp C := hmgf
  rw [Real.exp_sub, div_eq_mul_inv, mul_comm (Real.exp C), ← mul_assoc,
    mul_comm _ (Real.exp (θ * t))⁻¹, mul_assoc]
  exact (le_inv_mul_iff₀ (Real.exp_pos (θ * t))).mpr hmarkov

/-! ### 1. Centering and Uncentered Variance Domination -/

section Centering

variable {Ω d : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Bochner integral of an a.e. symmetric real random matrix is symmetric. -/
lemma isSymm_integral_of_ae {X : Ω → Matrix d d ℝ}
    (hX_int : Integrable X μ) (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    (∫ ω, X ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, X ω ∂μ)ᵀ = ∫ ω, (X ω)ᵀ ∂μ := (T.integral_comp_comm hX_int).symm
  change (∫ ω, X ω ∂μ)ᵀ = ∫ ω, X ω ∂μ
  rw [hT]
  exact integral_congr_ae hX_symm

/-- Centering an a.e. symmetric integrable random matrix preserves a.e. symmetry. -/
lemma ae_isSymm_sub_integral {X : Ω → Matrix d d ℝ}
    (hX_int : Integrable X μ) (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    ∀ᵐ ω ∂μ, (X ω - ∫ ω', X ω' ∂μ).IsSymm := by
  have hm : (∫ ω', X ω' ∂μ).IsSymm := isSymm_integral_of_ae hX_int hX_symm
  filter_upwards [hX_symm] with ω hω
  exact hω.sub hm

variable [IsProbabilityMeasure μ]

/-- On a probability space, a.e. operator-norm bound `‖X ω‖ ≤ D` gives `‖∫ ω, X ω ∂μ‖ ≤ D`. -/
lemma norm_integral_le_of_ae_norm_le {X : Ω → Matrix d d ℝ} {D : ℝ}
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ D) : ‖∫ ω, X ω ∂μ‖ ≤ D := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hXb

/-- Centering a matrix-valued random variable bounded a.e. by `D` doubles the bound to `2 * D`. -/
lemma ae_norm_sub_integral_le {X : Ω → Matrix d d ℝ} {D : ℝ}
    (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ D) : ∀ᵐ ω ∂μ, ‖X ω - ∫ ω', X ω' ∂μ‖ ≤ 2 * D := by
  have hm : ‖∫ ω', X ω' ∂μ‖ ≤ D := norm_integral_le_of_ae_norm_le hXb
  filter_upwards [hXb] with ω hω
  exact (norm_sub_le _ _).trans (by linarith)

/-- Subtracting the Bochner expectation of an integrable random matrix produces mean zero. -/
lemma integral_sub_integral_eq_zero {X : Ω → Matrix d d ℝ} (hX_int : Integrable X μ) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ∂μ = 0 := by
  rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- **Matrix second-moment centering identity**: for an `AEMeasurable` bounded random matrix `X`,
`∫ (X - ∫ X) ^ 2 = ∫ X ^ 2 - (∫ X) ^ 2`. -/
theorem integral_sub_integral_sq_eq {X : Ω → Matrix d d ℝ} {D : ℝ}
    (hXm : AEMeasurable X μ) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ D) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ = ∫ ω, (X ω) ^ 2 ∂μ - (∫ ω', X ω' ∂μ) ^ 2 := by
  set m : Matrix d d ℝ := ∫ ω', X ω' ∂μ
  have hX_int : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable D hXb
  have hXsq_int : Integrable (fun ω ↦ (X ω) ^ 2) μ := Integrable.of_bound
    (hXm.pow_const 2).aestronglyMeasurable (D ^ 2) (by
      filter_upwards [hXb] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  let mulR : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * m
      map_add' := fun A B ↦ add_mul A B m
      map_smul' := fun c A ↦ smul_mul_assoc c A m }
  let mulL : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ m * A
      map_add' := fun A B ↦ mul_add m A B
      map_smul' := fun c A ↦ mul_smul_comm c m A }
  have hXR_int : Integrable (fun ω ↦ X ω * m) μ := mulR.integrable_comp hX_int
  have hLX_int : Integrable (fun ω ↦ m * X ω) μ := mulL.integrable_comp hX_int
  have hm2_int : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const _
  have hXR_eq : ∫ ω, X ω * m ∂μ = m ^ 2 := by
    rw [sq]; exact mulR.integral_comp_comm hX_int
  have hLX_eq : ∫ ω, m * X ω ∂μ = m ^ 2 := by
    rw [sq]; exact mulL.integral_comp_comm hX_int
  have hm2_eq : ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hsub1 : Integrable (fun ω ↦ (X ω) ^ 2 - X ω * m) μ := hXsq_int.sub hXR_int
  have hsub2 : Integrable (fun ω ↦ (X ω) ^ 2 - X ω * m - m * X ω) μ := hsub1.sub hLX_int
  have hexpand (ω : Ω) : (X ω - m) ^ 2 = (X ω) ^ 2 - X ω * m - m * X ω + m ^ 2 := by
    simp only [sq, sub_mul, mul_sub]; abel
  simp_rw [hexpand]
  rw [integral_add hsub2 hm2_int, integral_sub hsub1 hLX_int, integral_sub hXsq_int hXR_int,
    hXR_eq, hLX_eq, hm2_eq]
  abel

/-- **Uncentered variance domination** for a single a.e. symmetric bounded random matrix:
`∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (X ω) ^ 2 ∂μ` in `MatrixOrder`. -/
theorem integral_sub_integral_sq_le {X : Ω → Matrix d d ℝ} {D : ℝ}
    (hXm : AEMeasurable X μ) (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ D) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (X ω) ^ 2 ∂μ := by
  have hX_int : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable D hXb
  have hm_symm : (∫ ω', X ω' ∂μ).IsSymm := isSymm_integral_of_ae hX_int hXs
  rw [integral_sub_integral_sq_eq hXm hXb, Matrix.le_iff, sub_sub_cancel]
  rw [show (∫ ω', X ω' ∂μ) ^ 2 = (∫ ω', X ω' ∂μ)ᴴ * ∫ ω', X ω' ∂μ by
    rw [sq, conjTranspose_eq_transpose_of_trivial, hm_symm.eq]]
  exact posSemidef_conjTranspose_mul_self _

/-- **Finite-sum uncentered variance domination**: the sum of centered second moments is bounded
in `MatrixOrder` by `W := ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ`. -/
theorem sum_integral_sub_integral_sq_le {ι : Type*} {M : ι → Ω → Matrix d d ℝ} {s : Finset ι}
    {D : ℝ} (hM_meas : ∀ i ∈ s, AEMeasurable (M i) μ)
    (hM_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm)
    (hM_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ D) :
    ∑ i ∈ s, ∫ ω, (M i ω - ∫ ω', M i ω' ∂μ) ^ 2 ∂μ ≤ ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ :=
  Finset.sum_le_sum fun i hi ↦
    integral_sub_integral_sq_le (hM_meas i hi) (hM_symm i hi) (hM_bdd i hi)

end Centering

/-! ### 2. Oliveira Matrix Bernstein Eigenvalue and Norm Inequalities -/

section OliveiraTail

/-- **Oliveira's one-sided Matrix Bernstein inequality** for independent, possibly uncentered,
bounded symmetric real random matrices (`0 < t`), with prefactor `Fintype.card d` and variance
proxy `W := ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ`. -/
theorem oliveira_matrix_bernstein_lambdaMax {ι Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ι → Ω → Matrix d d ℝ} {s : Finset ι} {D t : ℝ}
    (hM_ind : iIndepFun M μ) (hM_meas : ∀ i, AEMeasurable (M i) μ)
    (hM_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm)
    (hM_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ D) (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ).lambdaMax} ≤
      (Fintype.card d : ℝ) *
        Real.exp (-(t ^ 2 / (8 * ‖∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ‖ + 4 * D * t))) := by
  classical
  set W : Matrix d d ℝ := ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ
  set Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ
  have hrhs_nonneg :
      0 ≤ (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / (8 * ‖W‖ + 4 * D * t))) := by
    positivity
  -- Step 1: Handle the degenerate empty-sum case.
  by_cases hs : s = ∅
  · subst hs
    have hY0 : ∀ ω, Y ω = 0 := fun ω ↦ by simp [Y]
    have hset : {ω | t ≤ (Y ω).lambdaMax} = ∅ := by
      ext ω; simp [hY0 ω, not_le.mpr ht]
    change μ.real {ω | t ≤ (Y ω).lambdaMax} ≤ _
    rw [hset, measureReal_empty]
    exact hrhs_nonneg
  · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hs
    have hD_nonneg : 0 ≤ D := by
      obtain ⟨ω₀, hω₀⟩ := (hM_bdd i₀ hi₀).exists
      exact (norm_nonneg _).trans hω₀
    have hM_int (i : ι) (hi : i ∈ s) : Integrable (M i) μ :=
      Integrable.of_bound (hM_meas i).aestronglyMeasurable D (hM_bdd i hi)
    set Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ M i ω - ∫ ω', M i ω' ∂μ
    have hY_eq (ω : Ω) : Y ω = ∑ i ∈ s, Z i ω := by
      simp only [Y, Z, sum_sub_distrib, integral_finsetSum s hM_int]
    -- Step 2: Handle the degenerate zero-variance, zero-bound case.
    by_cases hWD : ‖W‖ = 0 ∧ D ≤ 0
    · have hD0 : D = 0 := le_antisymm hWD.2 hD_nonneg
      have hZ_zero (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, Z i ω = 0 := by
        have hM_zero : ∀ᵐ ω ∂μ, M i ω = 0 := by
          filter_upwards [hM_bdd i hi] with ω hω
          exact norm_le_zero_iff.mp (hD0 ▸ hω)
        have hm0 : ∫ ω', M i ω' ∂μ = 0 := by rw [integral_congr_ae hM_zero, integral_zero]
        filter_upwards [hM_zero] with ω hω
        simp [Z, hω, hm0]
      have hY_zero : ∀ᵐ ω ∂μ, Y ω = 0 := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZ_zero] with ω hω
        rw [hY_eq ω, Finset.sum_eq_zero hω]
      have hnull : μ {ω | t ≤ (Y ω).lambdaMax} = 0 := by
        refine measure_mono_null (fun ω (hω : t ≤ (Y ω).lambdaMax) ↦ ?_) (ae_iff.mp hY_zero)
        intro h0
        rw [h0, lambdaMax_zero] at hω
        linarith
      change (μ {ω | t ≤ (Y ω).lambdaMax}).toReal ≤ _
      rw [hnull, ENNReal.toReal_zero]
      exact hrhs_nonneg
    · -- Step 3: Set the rational tilt θ and apply the centered trace-exponential MGF bound.
      have hden_pos : 0 < 4 * ‖W‖ + 2 * D * t := by
        rcases lt_or_eq_of_le (norm_nonneg W) with hWp | hW0
        · have : 0 ≤ D * t := mul_nonneg hD_nonneg ht.le
          linarith
        · have hDp : 0 < D := lt_of_not_ge fun hle ↦ hWD ⟨hW0.symm, hle⟩
          have : 0 < D * t := mul_pos hDp ht
          linarith
      set θ : ℝ := t / (4 * ‖W‖ + 2 * D * t)
      have hθ_nonneg : 0 ≤ θ := div_nonneg ht.le hden_pos.le
      have hθ2D_le : θ * (2 * D) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hden_pos]
        linarith [norm_nonneg W]
      have hθ2D_lt3 : θ * (2 * D) < 3 := lt_of_le_of_lt hθ2D_le (by norm_num)
      set g : ℝ := θ ^ 2 / (2 * (1 - θ * (2 * D) / 3))
      have hg_nonneg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
      have hZ_ind : iIndepFun Z μ :=
        hM_ind.comp (fun i A ↦ A - ∫ ω', M i ω' ∂μ)
          (fun _ ↦ (continuous_id.sub continuous_const).measurable)
      have hZ_meas (i : ι) : AEMeasurable (Z i) μ := (hM_meas i).sub aemeasurable_const
      have hZ_symm (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
        ae_isSymm_sub_integral (hM_int i hi) (hM_symm i hi)
      have hZ_mean (i : ι) (hi : i ∈ s) : ∫ ω, Z i ω ∂μ = 0 :=
        integral_sub_integral_eq_zero (hM_int i hi)
      have hZ_bdd (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 2 * D :=
        ae_norm_sub_integral_le (hM_bdd i hi)
      have hW_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ W :=
        sum_integral_sub_integral_sq_le (fun i _ ↦ hM_meas i) hM_symm hM_bdd
      have hmgf := integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
        hW_le hθ_nonneg hθ2D_lt3
      have hYm : AEMeasurable Y μ := by
        simpa only [show Y = fun ω ↦ ∑ i ∈ s, Z i ω from funext hY_eq] using
          Finset.aemeasurable_fun_sum s fun i _ ↦ hZ_meas i
      have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm := by
        simpa only [show Y = fun ω ↦ ∑ i ∈ s, Z i ω from funext hY_eq] using
          isSymm_sum_ae_oliveira s hZ_symm
      have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (s.card : ℝ) * (2 * D) := by
        simpa only [show Y = fun ω ↦ ∑ i ∈ s, Z i ω from funext hY_eq] using
          norm_sum_le_ae_oliveira s hZ_bdd
      have hf_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ :=
        integrable_trace_exp_smul_oliveira hYm hYs hYb θ
      have hmgf_tr : ∫ ω, (exp (θ • Y ω)).trace ∂μ ≤ (exp (g • W)).trace := by
        have hlhs_eq : ∫ ω, (exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ =
            (∫ ω, (exp (θ • Y ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
          simp_rw [← hY_eq, trace_sub]
          rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [hlhs_eq, trace_sub] at hmgf
        exact (sub_le_sub_iff_right _).mp hmgf
      have hW_psd : W.PosSemidef :=
        posSemidef_sum_integral_sq s (fun i _ ↦ hM_meas i) hM_symm hM_bdd
      have hW_symm : W.IsSymm := isHermitian_iff_isSymm.mp hW_psd.isHermitian
      have hexpW_le : (exp (g • W)).trace ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖W‖) := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
          (Nat.cast_nonneg _))
        refine norm_exp_le_of_symm_oliveira (hW_symm.smul g) ?_
        rw [norm_smul, Real.norm_of_nonneg hg_nonneg]
      -- Step 4: Apply the trace-exponential Markov inequality and rational-tilt exponent bound.
      have htail : μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
          (Fintype.card d : ℝ) * Real.exp (g * ‖W‖ - θ * t) :=
        probReal_lambdaMax_ge_le_of_trace_exp_bound hYs hθ_nonneg ht hf_int
          (hmgf_tr.trans hexpW_le)
      have halg : g * ‖W‖ - θ * t ≤ -(t ^ 2 / (8 * ‖W‖ + 4 * D * t)) :=
        oliveira_exponent_le (norm_nonneg W) hD_nonneg ht hden_pos
      exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr halg) (Nat.cast_nonneg _))

/-- **Oliveira's one-sided Matrix Bernstein inequality** extended to `0 ≤ t` on nonempty `d`. -/
theorem oliveira_matrix_bernstein_lambdaMax_of_nonneg {ι Ω d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ι → Ω → Matrix d d ℝ} {s : Finset ι} {D t : ℝ}
    (hM_ind : iIndepFun M μ) (hM_meas : ∀ i, AEMeasurable (M i) μ)
    (hM_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm)
    (hM_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ D) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ).lambdaMax} ≤
      (Fintype.card d : ℝ) *
        Real.exp (-(t ^ 2 / (8 * ‖∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ‖ + 4 * D * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    exact (measureReal_le_one (μ := μ)).trans hcard
  · exact oliveira_matrix_bernstein_lambdaMax hM_ind hM_meas hM_symm hM_bdd ht_pos

/-- **Oliveira's two-sided norm Matrix Bernstein inequality** for independent, possibly uncentered,
bounded symmetric real random matrices (`0 < t`), with prefactor `2 * Fintype.card d`. -/
theorem oliveira_matrix_bernstein_norm {ι Ω d : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ι → Ω → Matrix d d ℝ} {s : Finset ι} {D t : ℝ}
    (hM_ind : iIndepFun M μ) (hM_meas : ∀ i, AEMeasurable (M i) μ)
    (hM_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm)
    (hM_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ D) (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ‖} ≤
      2 * (Fintype.card d : ℝ) *
        Real.exp (-(t ^ 2 / (8 * ‖∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ‖ + 4 * D * t))) := by
  have hpos := oliveira_matrix_bernstein_lambdaMax hM_ind hM_meas hM_symm hM_bdd ht
  have hneg := oliveira_matrix_bernstein_lambdaMax (M := fun i ω ↦ -M i ω)
    (hM_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg)) (fun i ↦ (hM_meas i).neg)
    (fun i hi ↦ by filter_upwards [hM_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by filter_upwards [hM_bdd i hi] with ω hω; simpa only [norm_neg] using hω) ht
  simp_rw [neg_sq] at hneg
  have hM_int (i : ι) (hi : i ∈ s) : Integrable (M i) μ :=
    Integrable.of_bound (hM_meas i).aestronglyMeasurable D (hM_bdd i hi)
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, M i ω) μ := integrable_finsetSum s hM_int
  have hsum_symm : ∀ᵐ ω ∂μ, (∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ).IsSymm := by
    have hm := isSymm_integral_of_ae hsum_int (isSymm_sum_ae_oliveira s hM_symm)
    filter_upwards [isSymm_sum_ae_oliveira s hM_symm] with ω hω
    exact hω.sub hm
  have hunion := measureReal_norm_ge_le_add_lambdaMax_oliveira hsum_symm t
  rw [show {ω | t ≤ (-(∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ)).lambdaMax} =
      {ω | t ≤ (∑ i ∈ s, -M i ω - ∫ ω', ∑ i ∈ s, -M i ω' ∂μ).lambdaMax} by
    ext ω
    simp only [mem_ofPred_eq, sum_neg_distrib, integral_neg, neg_sub_neg, neg_sub]] at hunion
  linarith

/-- **Oliveira's two-sided norm Matrix Bernstein inequality** for `0 ≤ t` on nonempty `d`. -/
theorem oliveira_matrix_bernstein_norm_of_nonneg {ι Ω d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ι → Ω → Matrix d d ℝ} {s : Finset ι} {D t : ℝ}
    (hM_ind : iIndepFun M μ) (hM_meas : ∀ i, AEMeasurable (M i) μ)
    (hM_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm)
    (hM_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ D) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ‖} ≤
      2 * (Fintype.card d : ℝ) *
        Real.exp (-(t ^ 2 / (8 * ‖∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ‖ + 4 * D * t))) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    exact (measureReal_le_one (μ := μ)).trans (by linarith)
  · exact oliveira_matrix_bernstein_norm hM_ind hM_meas hM_symm hM_bdd ht_pos

end OliveiraTail

/-! ### 3. Concrete Non-Vacuity and Zero-Threshold Sharpness Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_posSemidef {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * d) :
    (mat2 a b b d).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr mat2_isSymm) fun x ↦ ?_
  rw [show star x ⬝ᵥ mat2 a b b d *ᵥ x = a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, mat2, Matrix.of_apply]; ring]
  have h1 : a * (a * (x 0) ^ 2 + 2 * b * x 0 * x 1 + d * (x 1) ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
  nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg (x 1))]

private lemma l2_opNorm_le_one_of_sq_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hsq : A * A = A) : ‖A‖ ≤ 1 := by
  have hAt : Aᴴ * A = A := by rw [conjTranspose_eq_transpose_of_trivial, hA.eq, hsq]
  have hnorm2 : ‖A‖ ^ 2 = ‖A‖ := by rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hAt]
  nlinarith [norm_nonneg A]

private lemma fin2_fun_cases (ω : Fin 2 → Fin 2) :
    ω = ![0, 0] ∨ ω = ![0, 1] ∨ ω = ![1, 0] ∨ ω = ![1, 1] := by
  have h0 : ω 0 = 0 ∨ ω 0 = 1 := by omega
  have h1 : ω 1 = 0 ∨ ω 1 = 1 := by omega
  rcases h0 with ha | ha <;> rcases h1 with hb | hb
  · exact Or.inl (by ext i; fin_cases i <;> simp [ha, hb])
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb])))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [ha, hb])))

/-- **Positive `Fin 2` non-vacuity witness**: two independent, non-commuting, uncentered symmetric
`2 × 2` random projections (`M 0` diagonal `e₀ e₀ᵀ`, `M 1` rank-1 `(1/2) [[1,1],[1,1]]`),
verifying strict uncentered variance gap `∑ ∫ (Z i)^2 < W`, exact nontrivial tail probabilities
`1 / 4` (one-sided `lambdaMax`) and `1 / 2` (two-sided norm) at `t = 3 / 4`, and both Oliveira
inequalities. -/
theorem oliveira_matrix_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Fin 2)) (M : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      let s : Finset (Fin 2) := Finset.univ
      let W : Matrix (Fin 2) (Fin 2) ℝ := ∑ i ∈ s, ∫ ω, (M i ω) ^ 2 ∂μ
      IsProbabilityMeasure μ ∧ iIndepFun M μ ∧ (∀ i, AEMeasurable (M i) μ) ∧
        (∀ i ∈ s, ∀ᵐ ω ∂μ, (M i ω).IsSymm) ∧ (∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ (1 : ℝ)) ∧
        (∃ ω, M 0 ω * M 1 ω ≠ M 1 ω * M 0 ω) ∧
        (∑ i ∈ s, ∫ ω, M i ω ∂μ ≠ 0) ∧
        (∑ i ∈ s, ∫ ω, (M i ω - ∫ ω', M i ω' ∂μ) ^ 2 ∂μ < W) ∧
        μ.real {ω | (3 / 4 : ℝ) ≤
          (∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ).lambdaMax} = 1 / 4 ∧
        μ.real {ω | (3 / 4 : ℝ) ≤
          ‖∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ‖} = 1 / 2 ∧
        μ.real {ω | (3 / 4 : ℝ) ≤
          (∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((3 / 4 : ℝ) ^ 2 / (8 * ‖W‖ + 4 * 1 * (3 / 4 : ℝ)))) ∧
        μ.real {ω | (3 / 4 : ℝ) ≤
          ‖∑ i ∈ s, M i ω - ∫ ω', ∑ i ∈ s, M i ω' ∂μ‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((3 / 4 : ℝ) ^ 2 / (8 * ‖W‖ + 4 * 1 * (3 / 4 : ℝ)))) := by
  -- Step 1: Build the uniform product probability space on `Fin 2 → Fin 2`.
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
  have : IsProbabilityMeasure μ := inferInstance
  let σ : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i f ↦ f i
  have hσ_ind : iIndepFun σ μ :=
    iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : Fin 2 → Fin 2)) fun _ ↦ aemeasurable_id
  have hσ_unif (i : Fin 2) : IsUniformFintype (σ i) μ := isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
  have hμ_unif : IsUniformFintype (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) μ :=
    IsUniformFintype.pi_of_iIndepFun hσ_ind hσ_unif
  -- Step 2: Define two independent non-commuting symmetric rank-1 projections.
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  let A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i x ↦
    match i with | 0 => if x = 0 then P₀ else 0 | 1 => if x = 0 then P₁ else 0
  let M : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ω ↦ A i (σ i ω)
  have hP₀_sq : P₀ * P₀ = P₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₁_sq : P₁ * P₁ = P₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hM_ind : iIndepFun M μ := hσ_ind.comp A fun _ ↦ measurable_of_finite _
  have hM_meas (i : Fin 2) : AEMeasurable (M i) μ :=
    ((measurable_of_finite (A i)).comp (hσ_unif i).measurable_of_discrete).aemeasurable
  have hM_symm (i : Fin 2) (_ : i ∈ (Finset.univ : Finset (Fin 2))) :
      ∀ᵐ ω ∂μ, (M i ω).IsSymm := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases i <;> dsimp only [M, A] <;> split_ifs <;>
      first | exact mat2_isSymm | exact isSymm_zero
  have hM_bdd (i : Fin 2) (_ : i ∈ (Finset.univ : Finset (Fin 2))) :
      ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases i <;> dsimp only [M, A] <;> split_ifs
    · exact l2_opNorm_le_one_of_sq_eq mat2_isSymm hP₀_sq
    · simp
    · exact l2_opNorm_le_one_of_sq_eq mat2_isSymm hP₁_sq
    · simp
  have hnoncomm : ∃ ω : Fin 2 → Fin 2, M 0 ω * M 1 ω ≠ M 1 ω * M 0 ω := by
    refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
    have h01 := congr_fun₂ h 0 1
    simp [M, A, σ, P₀, P₁, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  -- Step 3: Verify nonzero mean and strict Loewner variance gap.
  have hm0 : ∫ ω, M 0 ω ∂μ = (1 / 2 : ℝ) • P₀ := by
    rw [show (fun ω ↦ M 0 ω) = fun ω ↦ A 0 (σ 0 ω) from rfl, (hσ_unif 0).integral_comp (A 0)]
    simp [A]
  have hm1 : ∫ ω, M 1 ω ∂μ = (1 / 2 : ℝ) • P₁ := by
    rw [show (fun ω ↦ M 1 ω) = fun ω ↦ A 1 (σ 1 ω) from rfl, (hσ_unif 1).integral_comp (A 1)]
    simp [A]
  have hmean_ne : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, M i ω ∂μ ≠ 0 := by
    rw [Fin.sum_univ_two, hm0, hm1]
    intro h
    have h00 := congr_fun₂ h 0 0
    simp [P₀, P₁, mat2] at h00
    norm_num at h00
  have hvar_lt : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (M i ω - ∫ ω', M i ω' ∂μ) ^ 2 ∂μ <
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∫ ω, (M i ω) ^ 2 ∂μ := by
    refine lt_of_le_of_ne (sum_integral_sub_integral_sq_le (fun i _ ↦ hM_meas i) hM_symm hM_bdd)
      fun heq ↦ ?_
    have hsub0 : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (∫ ω', M i ω' ∂μ) ^ 2 = 0 := by
      have hsq_eq (i : Fin 2) : ∫ ω, (M i ω - ∫ ω', M i ω' ∂μ) ^ 2 ∂μ =
          ∫ ω, (M i ω) ^ 2 ∂μ - (∫ ω', M i ω' ∂μ) ^ 2 :=
        integral_sub_integral_sq_eq (hM_meas i) (hM_bdd i (mem_univ i))
      simp_rw [hsq_eq, sum_sub_distrib] at heq
      exact sub_eq_self.mp heq
    rw [Fin.sum_univ_two, hm0, hm1] at hsub0
    have h00 := congr_fun₂ hsub0 0 0
    simp only [sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, P₀, P₁, mat2, Matrix.of_apply] at h00
    norm_num at h00
  -- Step 4: Evaluate the centered sum `Y` at all four sample points.
  have hM_int (i : Fin 2) : Integrable (M i) μ := (hσ_unif i).integrable_comp (A i)
  have hmean_sum : ∫ ω', ∑ i ∈ (Finset.univ : Finset (Fin 2)), M i ω' ∂μ =
      (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hM_int i, Fin.sum_univ_two, hm0, hm1]
  let Y : (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)), M i ω -
      ∫ ω', ∑ i ∈ (Finset.univ : Finset (Fin 2)), M i ω' ∂μ
  have hY_ev (ω : Fin 2 → Fin 2) :
      Y ω = (M 0 ω + M 1 ω) - ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁) := by
    dsimp only [Y]
    rw [hmean_sum, Fin.sum_univ_two]
  have hY_00 : Y ![0, 0] = mat2 (3 / 4) (1 / 4) (1 / 4) (1 / 4) := by
    ext i j; rw [hY_ev]; fin_cases i <;> fin_cases j <;> simp [M, A, σ, P₀, P₁, mat2] <;> norm_num
  have hY_11 : Y ![1, 1] = -Y ![0, 0] := by
    ext i j; rw [hY_ev, hY_00]; fin_cases i <;> fin_cases j <;>
      simp [M, A, σ, P₀, P₁, mat2] <;> norm_num
  have hY_01 : Y ![0, 1] = mat2 (1 / 4) (-1 / 4) (-1 / 4) (-1 / 4) := by
    ext i j; rw [hY_ev]; fin_cases i <;> fin_cases j <;> simp [M, A, σ, P₀, P₁, mat2] <;> norm_num
  have hY_10 : Y ![1, 0] = -Y ![0, 1] := by
    ext i j; rw [hY_ev, hY_01]; fin_cases i <;> fin_cases j <;>
      simp [M, A, σ, P₀, P₁, mat2] <;> norm_num
  have hY_01_norm_lt : ‖Y ![0, 1]‖ < 3 / 4 := by
    have hsq : (Y ![0, 1])ᴴ * (Y ![0, 1]) = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hY_01, mat2, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;> norm_num
    have hnorm_sq : ‖Y ![0, 1]‖ ^ 2 ≤ 1 / 8 := by
      rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hsq, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      linarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ)]
    nlinarith [norm_nonneg (Y ![0, 1])]
  have hY_10_norm_lt : ‖Y ![1, 0]‖ < 3 / 4 := by
    rwa [hY_10, norm_neg]
  have hlam_00 : (3 / 4 : ℝ) ≤ (Y ![0, 0]).lambdaMax := by
    have hs00 : (Y ![0, 0]).IsSymm := by rw [hY_00]; exact mat2_isSymm
    by_contra hlt
    push Not at hlt
    have hle := (hs00.lambdaMax_le_iff_le_smul_one _).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![1, 0]
    simp only [RCLike.re_to_real, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mulVec, dotProduct] at hq
    have h00 : Y ![0, 0] 0 0 = 3 / 4 := by rw [hY_00]; rfl
    norm_num [h00] at hq
    linarith
  have hlam_11 : (Y ![1, 1]).lambdaMax < 3 / 4 := by
    have hs11 : (Y ![1, 1]).IsSymm := by rw [hY_11, hY_00]; exact mat2_isSymm.neg
    have hle : Y ![1, 1] ≤ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.le_iff, show (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Y ![1, 1] =
          mat2 (5 / 4) (1 / 4) (1 / 4) (3 / 4) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hY_11, hY_00, mat2] <;> norm_num]
      exact mat2_posSemidef (by norm_num) (by norm_num)
    exact lt_of_le_of_lt ((hs11.lambdaMax_le_iff_le_smul_one _).mpr hle) (by norm_num)
  have hlam_01 : (Y ![0, 1]).lambdaMax < 3 / 4 :=
    lt_of_le_of_lt (by rw [hY_01]; exact mat2_isSymm.lambdaMax_le_norm) hY_01_norm_lt
  have hlam_10 : (Y ![1, 0]).lambdaMax < 3 / 4 :=
    lt_of_le_of_lt (by rw [hY_10, hY_01]; exact mat2_isSymm.neg.lambdaMax_le_norm) hY_10_norm_lt
  have hnorm_00 : (3 / 4 : ℝ) ≤ ‖Y ![0, 0]‖ := by
    have h := norm_apply_le_l2_opNorm (Y ![0, 0]) 0 0
    have h00 : Y ![0, 0] 0 0 = 3 / 4 := by rw [hY_00]; rfl
    rw [h00, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h
    exact h
  have hnorm_11 : (3 / 4 : ℝ) ≤ ‖Y ![1, 1]‖ := by rwa [hY_11, norm_neg]
  -- Step 5: Compute exact tail probabilities and instantiate both Oliveira inequalities.
  have hprob_lam : μ.real {ω | (3 / 4 : ℝ) ≤ (Y ω).lambdaMax} = 1 / 4 := by
    have hset : {ω | (3 / 4 : ℝ) ≤ (Y ω).lambdaMax} = ({![0, 0]} : Finset (Fin 2 → Fin 2)) := by
      ext ω; simp only [mem_ofPred_eq, mem_coe, Finset.mem_singleton]
      rcases fin2_fun_cases ω with rfl | rfl | rfl | rfl
      · simp [hlam_00]
      · exact ⟨fun h ↦ absurd h (not_le_of_gt hlam_01), fun h ↦ absurd (congrFun h 1) (by decide)⟩
      · exact ⟨fun h ↦ absurd h (not_le_of_gt hlam_10), fun h ↦ absurd (congrFun h 0) (by decide)⟩
      · exact ⟨fun h ↦ absurd h (not_le_of_gt hlam_11), fun h ↦ absurd (congrFun h 0) (by decide)⟩
    rw [hset]
    simpa [Fintype.card_fin] using hμ_unif.measureReal_preimage_finset {![0, 0]}
  have hprob_norm : μ.real {ω | (3 / 4 : ℝ) ≤ ‖Y ω‖} = 1 / 2 := by
    have hne01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := fun h ↦ absurd (congrFun h 0) (by decide)
    have hset : {ω | (3 / 4 : ℝ) ≤ ‖Y ω‖} =
        ({![0, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) := by
      ext ω; simp only [mem_ofPred_eq, mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rcases fin2_fun_cases ω with rfl | rfl | rfl | rfl
      · simp [hnorm_00]
      · refine ⟨fun h ↦ absurd h (not_le_of_gt hY_01_norm_lt), fun h ↦ ?_⟩
        rcases h with h | h
        · exact absurd (congrFun h 1) (by decide)
        · exact absurd (congrFun h 0) (by decide)
      · refine ⟨fun h ↦ absurd h (not_le_of_gt hY_10_norm_lt), fun h ↦ ?_⟩
        rcases h with h | h
        · exact absurd (congrFun h 0) (by decide)
        · exact absurd (congrFun h 1) (by decide)
      · simp [hnorm_11]
    rw [hset]
    have hcard : ({![0, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)).card = 2 := card_pair hne01
    have hmeas := hμ_unif.measureReal_preimage_finset {![0, 0], ![1, 1]}
    rw [preimage_id, hcard] at hmeas
    rw [hmeas]
    norm_num [Fintype.card_fin]
  exact ⟨μ, M, inferInstance, hM_ind, hM_meas, hM_symm, hM_bdd, hnoncomm, hmean_ne, hvar_lt,
    hprob_lam, hprob_norm,
    oliveira_matrix_bernstein_lambdaMax hM_ind hM_meas hM_symm hM_bdd (by norm_num),
    oliveira_matrix_bernstein_norm hM_ind hM_meas hM_symm hM_bdd (by norm_num)⟩

/-- **Threshold sharpness witness at `t = 0`**: when `d = Empty` (`IsEmpty d`), both the
one-sided `lambdaMax` and two-sided norm Oliveira inequalities fail at `t = 0` (`1 > 0`), whereas
for any `[Nonempty d]` (`Fin 2` instantiated here) both inequalities hold at `t = 0` via
`oliveira_matrix_bernstein_lambdaMax_of_nonneg` and `oliveira_matrix_bernstein_norm_of_nonneg`. -/
theorem not_oliveira_matrix_bernstein_of_isEmpty_zero_threshold :
    ∃ (μ : Measure (Fin 1 → Fin 1))
      (M_empty : Fin 1 → (Fin 1 → Fin 1) → Matrix Empty Empty ℝ)
      (M_fin2 : Fin 1 → (Fin 1 → Fin 1) → Matrix (Fin 2) (Fin 2) ℝ),
      let s : Finset (Fin 1) := Finset.univ
      let W_empty : Matrix Empty Empty ℝ := ∑ i ∈ s, ∫ ω, (M_empty i ω) ^ 2 ∂μ
      let W_fin2 : Matrix (Fin 2) (Fin 2) ℝ := ∑ i ∈ s, ∫ ω, (M_fin2 i ω) ^ 2 ∂μ
      IsProbabilityMeasure μ ∧
        iIndepFun M_empty μ ∧ (∀ i, AEMeasurable (M_empty i) μ) ∧
        (∀ i ∈ s, ∀ᵐ ω ∂μ, (M_empty i ω).IsSymm) ∧
        (∀ i ∈ s, ∀ᵐ ω ∂μ, ‖M_empty i ω‖ ≤ (0 : ℝ)) ∧
        μ.real {ω | (0 : ℝ) ≤
          (∑ i ∈ s, M_empty i ω - ∫ ω', ∑ i ∈ s, M_empty i ω' ∂μ).lambdaMax} = 1 ∧
        μ.real {ω | (0 : ℝ) ≤
          ‖∑ i ∈ s, M_empty i ω - ∫ ω', ∑ i ∈ s, M_empty i ω' ∂μ‖} = 1 ∧
        ¬ (μ.real {ω | (0 : ℝ) ≤
          (∑ i ∈ s, M_empty i ω - ∫ ω', ∑ i ∈ s, M_empty i ω' ∂μ).lambdaMax} ≤
          (Fintype.card Empty : ℝ) *
            Real.exp (-((0 : ℝ) ^ 2 / (8 * ‖W_empty‖ + 4 * 0 * 0)))) ∧
        ¬ (μ.real {ω | (0 : ℝ) ≤
          ‖∑ i ∈ s, M_empty i ω - ∫ ω', ∑ i ∈ s, M_empty i ω' ∂μ‖} ≤
          2 * (Fintype.card Empty : ℝ) *
            Real.exp (-((0 : ℝ) ^ 2 / (8 * ‖W_empty‖ + 4 * 0 * 0)))) ∧
        μ.real {ω | (0 : ℝ) ≤
          (∑ i ∈ s, M_fin2 i ω - ∫ ω', ∑ i ∈ s, M_fin2 i ω' ∂μ).lambdaMax} ≤
          (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((0 : ℝ) ^ 2 / (8 * ‖W_fin2‖ + 4 * 0 * 0))) ∧
        μ.real {ω | (0 : ℝ) ≤
          ‖∑ i ∈ s, M_fin2 i ω - ∫ ω', ∑ i ∈ s, M_fin2 i ω' ∂μ‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) *
            Real.exp (-((0 : ℝ) ^ 2 / (8 * ‖W_fin2‖ + 4 * 0 * 0))) := by
  let ν : Measure (Fin 1) := Measure.dirac 0
  let μ : Measure (Fin 1 → Fin 1) := Measure.pi fun _ : Fin 1 ↦ ν
  have : IsProbabilityMeasure μ := inferInstance
  let M_empty : Fin 1 → (Fin 1 → Fin 1) → Matrix Empty Empty ℝ := fun _ _ ↦ 0
  let M_fin2 : Fin 1 → (Fin 1 → Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  have hσ_ind : iIndepFun (fun i (f : Fin 1 → Fin 1) ↦ f i) μ :=
    iIndepFun_pi (X := fun _ : Fin 1 ↦ (id : Fin 1 → Fin 1)) fun _ ↦ aemeasurable_id
  have hind_empty : iIndepFun M_empty μ := hσ_ind.comp (fun _ _ ↦ 0) fun _ ↦ measurable_const
  have hind_fin2 : iIndepFun M_fin2 μ := hσ_ind.comp (fun _ _ ↦ 0) fun _ ↦ measurable_const
  have hlhs_lam : μ.real {ω | (0 : ℝ) ≤
      (∑ i ∈ (Finset.univ : Finset (Fin 1)), M_empty i ω -
        ∫ ω', ∑ i ∈ (Finset.univ : Finset (Fin 1)), M_empty i ω' ∂μ).lambdaMax} = 1 := by
    simp [M_empty, probReal_univ]
  have hlhs_norm : μ.real {ω | (0 : ℝ) ≤
      ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), M_empty i ω -
        ∫ ω', ∑ i ∈ (Finset.univ : Finset (Fin 1)), M_empty i ω' ∂μ‖} = 1 := by
    simp [M_empty, probReal_univ]
  exact ⟨μ, M_empty, M_fin2, inferInstance, hind_empty, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [M_empty],
    hlhs_lam, hlhs_norm,
    by rw [hlhs_lam]; simp, by rw [hlhs_norm]; simp,
    oliveira_matrix_bernstein_lambdaMax_of_nonneg hind_fin2 (fun _ ↦ aemeasurable_const)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [M_fin2]) le_rfl,
    oliveira_matrix_bernstein_norm_of_nonneg hind_fin2 (fun _ ↦ aemeasurable_const)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [M_fin2]) le_rfl⟩

end Witnesses

end Matrix
