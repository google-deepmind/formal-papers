module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Bernstein Expectation Inequalities

For real symmetric random matrices `Matrix d d ℝ` under `Matrix.Norms.L2Operator` and the Loewner
partial order `MatrixOrder`, this module establishes Tropp's Matrix Bernstein expectation bounds
for both independent sums and sampling without replacement:

1. **Symmetric trace-exponential norm bound & MGF-to-expectation bridge**:
   For any symmetric `A : Matrix d d ℝ` on a nonempty finite index type `d` and any `θ : ℝ`,
   `exp (θ * ‖A‖) ≤ (exp (θ • A)).trace + (exp (θ • (-A))).trace`. Combining Jensen's
   inequality (`convexOn_exp.map_integral_le`), the intrinsic-dimension Matrix Bernstein
   MGF bound, and `V.intrinsicDim ≤ Fintype.card d` yields an abstract MGF-to-expectation bridge
   at the optimizer `u = √(‖V‖ / (2 * log (2 * card d)))`, `θ = 1 / (u + b / 3)`.
2. **Independent Matrix Bernstein expectation bounds**:
   For independent centered bounded symmetric `Z : ι → Ω → Matrix d d ℝ` (`i ∈ s_idx`) with
   `‖Z i ω‖ ≤ b` a.e. and `∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V` (`V.PosSemidef`),
   `∫ ω, ‖∑ i ∈ s_idx, Z i ω‖ ∂μ ≤ √(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d)`
   (handling `IsEmpty d` and `V = 0` cleanly), along with norm-upper-bound (`‖V‖ ≤ v`),
   nonnegative-scaling (`c • ∑`), and empirical-average (`P⁻¹ • ∑ k : Fin P`) corollaries.
3. **Without-replacement Matrix Bernstein expectation bounds**:
   Combines the Hoeffding–Gross–Nesme convex MGF comparison
   (`Matrix.integral_trace_exp_sum_sub_one_withoutReplacement_le`) with
   `Matrix.integral_trace_exp_sum_sub_one_le_intrinsicDim` to prove the same
   `√(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d)` expectation bound (and its
   `‖V‖ ≤ v` variant) for uniform without-replacement matrix sums.
4. **Concrete witnesses**:
   A nontrivial `Fin 2` two-coordinate Rademacher witness checking the exact independent expectation
   inequality (`1 ≤ √(4 * log 4) + (1 / 3) * log 4`), a `Fin 2` without-replacement Rademacher
   permutation witness, and a degenerate `(V = 0, b = 0)` witness attaining equality `0 = 0`.

## Main declarations

* `Matrix.IsSymm.exp_mul_l2_opNorm_le_trace_exp_add`,
  `Matrix.integral_l2_opNorm_le_of_trace_exp_mgf`
* `Matrix.integral_l2_opNorm_sum_le`, `Matrix.integral_l2_opNorm_sum_le_of_norm_le`,
  `Matrix.integral_l2_opNorm_smul_sum_le`, `Matrix.integral_l2_opNorm_inv_card_sum_le`,
  `Matrix.integral_l2_opNorm_inv_card_sum_le_of_sum_le`,
  `Matrix.integral_l2_opNorm_inv_card_sum_le_of_sq_le`
* `Matrix.integral_trace_exp_sum_sub_one_withoutReplacement_le_intrinsicDim`,
  `Matrix.integral_l2_opNorm_sum_withoutReplacement_le`,
  `Matrix.integral_l2_opNorm_sum_withoutReplacement_le_of_norm_le`
* `Matrix.matrixBernstein_expectation_witness_fin_two`,
  `Matrix.matrixBernstein_expectation_withoutReplacement_witness_fin_two`,
  `Matrix.matrixBernstein_expectation_zero_witness_fin_two`

## References

* Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, Constantinos Siettos, *RANDSMAPs:
  Random-Feature/multi-Scale Neural Decoders with Mass Preservation*, arXiv:2601.14794 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

private lemma isSymm_finsetSum_exp {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSymm_sum_ae_exp {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω
  exact isSymm_finsetSum_exp hω

private lemma aemeasurable_finsetSum_exp {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ)
    (s : Finset ι) : AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma continuous_trace_exp_local {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop

private lemma posSemidef_trace_nonneg_exp {d : Type*} [Fintype d] {V : Matrix d d ℝ}
    (hV : V.PosSemidef) : 0 ≤ V.trace := by
  classical
  rw [hV.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i

private lemma log_two_mul_card_nonneg {d : Type*} [Fintype d] :
    0 ≤ Real.log (2 * Fintype.card d) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have h1 : (1 : ℝ) ≤ 2 * (Fintype.card d : ℝ) := by
      have hc : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos
      linarith
    exact Real.log_nonneg h1
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_local {A : Matrix d d ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_real_local : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_symm_exp {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_local hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma trace_exp_smul_eq_sum_exp {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : d, Real.exp (c * hA.eigenvalues i) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_local hcA,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]

private lemma IsSymm.exp_mul_lambdaMax_le_trace_exp [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (θ : ℝ) : Real.exp (θ * A.lambdaMax) ≤ (exp (θ • A)).trace := by
  have hH := isHermitian_iff_isSymm.mpr hA
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum_exp hH θ, ← hi₀]
  exact single_le_sum (f := fun i ↦ Real.exp (θ * hH.eigenvalues i))
    (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀)

private lemma trace_exp_smul_nonneg {A : Matrix d d ℝ} (hA : A.IsSymm) (θ : ℝ) :
    0 ≤ (exp (θ • A)).trace := by
  rw [trace_exp_smul_eq_sum_exp (isHermitian_iff_isSymm.mpr hA) θ]
  exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le

private lemma IsSymm.trace_sq_eq_sum_sq {A : Matrix d d ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ j : d, ∑ k : d, (A j k) ^ 2 := by
  rw [sq, trace]
  simp only [diag_apply]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  have hkj : A k j = A j k := by
    simpa only [transpose_apply] using (congrFun (congrFun hA.eq k) j).symm
  change A j k * A k j = A j k ^ 2
  rw [hkj, sq]

private lemma integrable_trace_exp_smul_sub_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M) - 1).trace :=
    (continuous_trace_exp_local (d := d)).comp
      (((continuous_exp_real_local (d := d)).comp (continuous_const_smul θ)).sub continuous_const)
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B) + (Fintype.card d : ℝ)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  have h1 : ‖(exp (θ • Y ω)).trace‖ ≤ (Fintype.card d : ℝ) * Real.exp (θ * B) :=
    (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_exp_le_of_symm_exp (hs.smul θ) (by
        simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ))
      (Nat.cast_nonneg _))
  have h2 : ‖(1 : Matrix d d ℝ).trace‖ = (Fintype.card d : ℝ) := by
    rw [trace_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2.le)

private lemma ae_eq_zero_of_sum_integral_sq_le_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ}
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    (hV0 : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ 0) :
    ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, Z i ω = 0 := by
  have hZsq_int i (hi : i ∈ s_idx) : Integrable (fun ω ↦ (Z i ω) ^ 2) μ :=
    Integrable.of_bound ((hZ_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
      filter_upwards [hZ_bdd i hi] with ω hω
      exact (norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
  have hneg_psd : (-(∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ)).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp hV0
  have htr_nonpos : (∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).trace ≤ 0 := by
    have hnn := posSemidef_trace_nonneg_exp hneg_psd
    rw [trace_neg] at hnn
    linarith
  have hsum_tr_le : ∑ i ∈ s_idx, ∫ ω, ((Z i ω) ^ 2).trace ∂μ ≤ 0 := by
    have htr_eq : (∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).trace =
        ∑ i ∈ s_idx, ∫ ω, ((Z i ω) ^ 2).trace ∂μ := by
      rw [trace_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      exact (trCLM.integral_comp_comm (hZsq_int i hi)).symm
    rwa [← htr_eq]
  have htr_ae_nn i (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, 0 ≤ ((Z i ω) ^ 2).trace := by
    filter_upwards [hZ_symm i hi] with ω hω
    rw [hω.trace_sq_eq_sum_sq]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_zero : ∀ i ∈ s_idx, ∫ ω, ((Z i ω) ^ 2).trace ∂μ = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i hi ↦ integral_nonneg_of_ae (htr_ae_nn i hi)).mp
      (le_antisymm hsum_tr_le (sum_nonneg fun i hi ↦ integral_nonneg_of_ae (htr_ae_nn i hi)))
  intro i hi
  have hae_tr : ∀ᵐ ω ∂μ, ((Z i ω) ^ 2).trace = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (htr_ae_nn i hi)
      (trCLM.integrable_comp (hZsq_int i hi))).mp (hterm_zero i hi)
  filter_upwards [hZ_symm i hi, hae_tr] with ω hω htr
  rw [hω.trace_sq_eq_sum_sq] at htr
  have hrow : ∀ j ∈ (univ : Finset d), ∑ k : d, (Z i ω j k) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr
  ext j k
  have hent := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hrow j (mem_univ j)) k (mem_univ k)
  simpa using sq_eq_zero_iff.mp hent

/-! ### 1. Symmetric Trace-Exponential Norm Bound and MGF-to-Expectation Bridge -/

/-- **Symmetric trace-exponential norm bound**: on a nonempty finite index type `d`, every real
symmetric matrix `A` and `θ : ℝ` satisfy
`Real.exp (θ * ‖A‖) ≤ (exp (θ • A)).trace + (exp (θ • (-A))).trace`. -/
theorem IsSymm.exp_mul_l2_opNorm_le_trace_exp_add [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (θ : ℝ) :
    Real.exp (θ * ‖A‖) ≤ (exp (θ • A)).trace + (exp (θ • (-A))).trace := by
  rw [hA.l2_opNorm_eq_max_lambdaMax]
  rcases le_total (-A).lambdaMax A.lambdaMax with hle | hle
  · rw [max_eq_left hle]
    exact (hA.exp_mul_lambdaMax_le_trace_exp θ).trans
      (le_add_of_nonneg_right (trace_exp_smul_nonneg hA.neg θ))
  · rw [max_eq_right hle]
    exact (hA.neg.exp_mul_lambdaMax_le_trace_exp θ).trans
      (le_add_of_nonneg_left (trace_exp_smul_nonneg hA θ))

/-- **Abstract centered-MGF to expectation bound**: if a bounded a.e.-symmetric random matrix
`Y : Ω → Matrix d d ℝ` satisfies the intrinsic-dimension Matrix Bernstein trace-exponential MGF
bounds for both `+Y` and `-Y` on `0 ≤ θ` with `θ * b < 3` against a nonzero positive-semidefinite
variance matrix `V`, then
`∫ ω, ‖Y ω‖ ∂μ ≤ √(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d)`. -/
theorem integral_l2_opNorm_le_of_trace_exp_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    {b : ℝ} (hb : 0 ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef) (hV0 : V ≠ 0)
    (hmgf_pos : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1))
    (hmgf_neg : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • (-Y ω)) - 1).trace ∂μ ≤
        V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1)) :
    ∫ ω, ‖Y ω‖ ∂μ ≤
      Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d) := by
  have : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h; exact hV0 (Subsingleton.elim _ _)
  set L : ℝ := Real.log (2 * Fintype.card d)
  have h2d_pos : (0 : ℝ) < 2 * (Fintype.card d : ℝ) := by
    have hc : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  have hL_pos : 0 < L := Real.log_pos (by
    have hc : (1 : ℝ) ≤ Fintype.card d := Nat.one_le_cast.mpr Fintype.card_pos; linarith)
  have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV0
  set u : ℝ := Real.sqrt (‖V‖ / (2 * L))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hVn (by positivity))
  set θ : ℝ := 1 / (u + b / 3)
  have hden_pos : 0 < u + b / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos zero_lt_one hden_pos
  have hθb : θ * b < 3 := by
    rw [show θ * b = b / (u + b / 3) by simp [θ, div_eq_mul_inv, mul_comm],
      div_lt_iff₀ hden_pos]
    linarith
  have hYnorm_int : Integrable (fun ω ↦ ‖Y ω‖) μ :=
    Integrable.of_bound hYm.norm.aestronglyMeasurable B (by
      filter_upwards [hYb] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω)
  have h_exp_int : Integrable (fun ω ↦ Real.exp (θ * ‖Y ω‖)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable (hYm.norm.const_mul θ)).aestronglyMeasurable
      (Real.exp (θ * B)) (by
        filter_upwards [hYb] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_pos.le))
  have hjensen : Real.exp (θ * ∫ ω, ‖Y ω‖ ∂μ) ≤ ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ := by
    simpa only [Function.comp_def, integral_const_mul] using convexOn_exp.map_integral_le
      Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hYnorm_int.const_mul θ) h_exp_int
  have htr_pos_int := integrable_trace_exp_smul_sub_one hYm hYs hYb hθ_pos.le
  have htr_neg_int : Integrable (fun ω ↦ (exp (θ • (-Y ω)) - 1).trace) μ :=
    integrable_trace_exp_smul_sub_one (Y := fun ω ↦ -Y ω) hYm.neg
      (by filter_upwards [hYs] with ω hω; exact hω.neg)
      (by filter_upwards [hYb] with ω hω; simpa only [norm_neg] using hω) hθ_pos.le
  have h12_int : Integrable
      (fun ω ↦ (exp (θ • Y ω) - 1).trace + (exp (θ • (-Y ω)) - 1).trace) μ :=
    htr_pos_int.add htr_neg_int
  have hsum_int : Integrable (fun ω ↦
      ((exp (θ • Y ω) - 1).trace + (exp (θ • (-Y ω)) - 1).trace) +
        2 * (Fintype.card d : ℝ)) μ :=
    h12_int.add (integrable_const _)
  have hae_exp : ∀ᵐ ω ∂μ, Real.exp (θ * ‖Y ω‖) ≤
      ((exp (θ • Y ω) - 1).trace + (exp (θ • (-Y ω)) - 1).trace) +
        2 * (Fintype.card d : ℝ) := by
    filter_upwards [hYs] with ω hω
    have htr := hω.exp_mul_l2_opNorm_le_trace_exp_add θ
    rw [trace_sub, trace_sub, trace_one]
    linarith
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))
  have hgV_nn : 0 ≤ g * ‖V‖ := mul_nonneg (div_nonneg (sq_nonneg θ) (by linarith)) hVn.le
  have hexp_sub_nn : 0 ≤ Real.exp (g * ‖V‖) - 1 := sub_nonneg.mpr (Real.one_le_exp hgV_nn)
  have hdim_le : V.intrinsicDim * (Real.exp (g * ‖V‖) - 1) ≤
      (Fintype.card d : ℝ) * (Real.exp (g * ‖V‖) - 1) :=
    mul_le_mul_of_nonneg_right hV.intrinsicDim_le_card hexp_sub_nn
  have hbound : ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ ≤
      (2 * (Fintype.card d : ℝ)) * Real.exp (g * ‖V‖) := by
    calc ∫ ω, Real.exp (θ * ‖Y ω‖) ∂μ
        ≤ ∫ ω, (((exp (θ • Y ω) - 1).trace + (exp (θ • (-Y ω)) - 1).trace) +
            2 * (Fintype.card d : ℝ)) ∂μ := integral_mono_ae h_exp_int hsum_int hae_exp
      _ = (∫ ω, (exp (θ • Y ω) - 1).trace ∂μ) +
            (∫ ω, (exp (θ • (-Y ω)) - 1).trace ∂μ) + 2 * (Fintype.card d : ℝ) := by
          rw [integral_add h12_int (integrable_const _),
            integral_add htr_pos_int htr_neg_int, integral_const, probReal_univ, one_smul]
      _ ≤ (Fintype.card d : ℝ) * (Real.exp (g * ‖V‖) - 1) +
            (Fintype.card d : ℝ) * (Real.exp (g * ‖V‖) - 1) + 2 * (Fintype.card d : ℝ) := by
          linarith [hmgf_pos θ hθ_pos.le hθb, hmgf_neg θ hθ_pos.le hθb, hdim_le]
      _ = (2 * (Fintype.card d : ℝ)) * Real.exp (g * ‖V‖) := by ring
  have hexp_L : Real.exp L = 2 * (Fintype.card d : ℝ) := Real.exp_log h2d_pos
  have hlin_exp : θ * ∫ ω, ‖Y ω‖ ∂μ ≤ L + g * ‖V‖ := by
    rw [← Real.exp_le_exp, Real.exp_add, hexp_L]
    exact hjensen.trans hbound
  have h1sub : 1 - θ * b / 3 = θ * u := by
    simp only [θ]; field_simp [hden_pos.ne']; ring
  have hVnorm : ‖V‖ = 2 * L * u ^ 2 := by
    rw [show u ^ 2 = ‖V‖ / (2 * L) from Real.sq_sqrt (div_nonneg hVn.le (by positivity))]
    field_simp [hL_pos.ne']
  have hgV : g * ‖V‖ = θ * u * L := by
    dsimp only [g]; rw [h1sub, hVnorm]; field_simp [hθ_pos.ne', hu_pos.ne']
  rw [hgV] at hlin_exp
  have hdiv_le : ∫ ω, ‖Y ω‖ ∂μ ≤ 2 * u * L + (1 / 3 : ℝ) * b * L := by
    have hle := (le_div_iff₀' hθ_pos).mpr hlin_exp
    refine hle.trans_eq ?_
    rw [show (L + θ * u * L) / θ = (u + b / 3) * L + u * L by
      simp only [θ]; field_simp [hden_pos.ne']]
    ring
  have hsqrt : 2 * u * L = Real.sqrt (2 * ‖V‖ * L) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hVnorm]
    ring
  rwa [hsqrt] at hdiv_le

/-! ### 2. Independent Matrix Bernstein Expectation Inequalities -/

section IndependentExpectation
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

/-- **Tropp's Matrix Bernstein expectation inequality** for independent centered bounded symmetric
random matrices `Z i` (`i ∈ s_idx`):
`∫ ω, ‖∑ i ∈ s_idx, Z i ω‖ ∂μ ≤ √(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d)`
whenever `0 ≤ b`, `‖Z i ω‖ ≤ b` a.e., `V.PosSemidef`, and `∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V`.
Handles both `IsEmpty d` and `V = 0` unconditionally. -/
theorem integral_l2_opNorm_sum_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖∑ i ∈ s_idx, Z i ω‖ ∂μ ≤
      Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d) := by
  by_cases hd : IsEmpty d
  · have : IsEmpty d := hd
    have h0 (ω : Ω) : ∑ i ∈ s_idx, Z i ω = 0 := Subsingleton.elim _ _
    simp [h0, Subsingleton.elim V 0]
  · by_cases hV0 : V = 0
    · subst hV0
      have hZ0 := ae_eq_zero_of_sum_integral_sq_le_zero hZ_meas hZ_symm hZ_bdd hV_le
      have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s_idx, Z i ω = 0 := by
        filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ0] with ω hω
        exact sum_eq_zero hω
      have hlhs0 : ∫ ω, ‖∑ i ∈ s_idx, Z i ω‖ ∂μ = 0 := by
        rw [integral_congr_ae (by filter_upwards [hsum0] with ω hω; rw [hω, norm_zero]),
          integral_zero]
      rw [hlhs0, norm_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) hb) log_two_mul_card_nonneg
    · have hB_ae : ∀ᵐ ω ∂μ, ‖∑ i ∈ s_idx, Z i ω‖ ≤ (s_idx.card : ℝ) * b := by
        filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_bdd] with ω hω
        exact (norm_sum_le _ _).trans ((sum_le_sum fun i hi ↦ hω i hi).trans_eq (by simp))
      refine integral_l2_opNorm_le_of_trace_exp_mgf (aemeasurable_finsetSum_exp hZ_meas s_idx)
        (isSymm_sum_ae_exp s_idx hZ_symm) hB_ae hb hV hV0
        (fun θ hθ hθb ↦ integral_trace_exp_sum_sub_one_le_intrinsicDim hZ_ind hZ_meas hZ_symm
          hZ_mean hZ_bdd hV hV_le hθ hθb)
        (fun θ hθ hθb ↦ by
          have hneg := integral_trace_exp_sum_sub_one_le_intrinsicDim (Z := fun i ω ↦ -Z i ω)
            (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg)
            (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
            (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
            (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
            hV (by simpa only [neg_sq] using hV_le) hθ hθb
          simpa only [← sum_neg_distrib] using hneg)

/-- **Tropp's Matrix Bernstein expectation inequality (norm upper bound form)**:
same hypotheses as `Matrix.integral_l2_opNorm_sum_le` together with `hv : ‖V‖ ≤ v`. -/
theorem integral_l2_opNorm_sum_le_of_norm_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {v : ℝ} (hv : ‖V‖ ≤ v) :
    ∫ ω, ‖∑ i ∈ s_idx, Z i ω‖ ∂μ ≤
      Real.sqrt (2 * v * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d) := by
  refine (integral_l2_opNorm_sum_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV hV_le).trans ?_
  gcongr
  exact log_two_mul_card_nonneg

/-- **Scaled Matrix Bernstein expectation inequality**: for any `0 ≤ c`,
`∫ ω, ‖c • ∑ i ∈ s_idx, Z i ω‖ ∂μ ≤`
`c * (√(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d))`. -/
theorem integral_l2_opNorm_smul_sum_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, ‖c • ∑ i ∈ s_idx, Z i ω‖ ∂μ ≤
      c * (Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d)) := by
  simp_rw [norm_smul, Real.norm_of_nonneg hc, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_l2_opNorm_sum_le hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV hV_le) hc

/-- **Empirical-average Matrix Bernstein expectation inequality (average second-moment bound)**:
for `P > 0` independent centered bounded symmetric `Z : Fin P → Ω → Matrix d d ℝ` with
`‖Z k ω‖ ≤ b` a.e. and `(P : ℝ)⁻¹ • ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V`,
`∫ ω, ‖(P : ℝ)⁻¹ • ∑ k : Fin P, Z k ω‖ ∂μ ≤`
`√(2 * ‖V‖ * log (2 * card d) / P) + (1 / 3) * (b / P) * log (2 * card d)`. -/
theorem integral_l2_opNorm_inv_card_sum_le {P : ℕ} (hP : 0 < P)
    {Z : Fin P → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ k, AEMeasurable (Z k) μ) {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ k, ∀ᵐ ω ∂μ, (Z k ω).IsSymm) (hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0)
    (hZ_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : (P : ℝ)⁻¹ • ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(P : ℝ)⁻¹ • ∑ k : Fin P, Z k ω‖ ∂μ ≤
      Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d) / P) +
        (1 / 3 : ℝ) * (b / P) * Real.log (2 * Fintype.card d) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hV_sum : ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ (P : ℝ) • V := by
    rw [Matrix.le_iff]
    simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hP_pos.ne', one_smul] using
      (Matrix.le_iff.mp hV_le).smul hP_pos.le
  have hsmul := integral_l2_opNorm_smul_sum_le hZ_ind hZ_meas (s_idx := univ) hb
    (fun k _ ↦ hZ_symm k) (fun k _ ↦ hZ_mean k) (fun k _ ↦ hZ_bdd k)
    (hV.smul hP_pos.le) hV_sum (inv_nonneg.mpr hP_pos.le)
  refine hsmul.trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg hP_pos.le, mul_add]
  congr 1
  · rw [← Real.sqrt_sq (inv_nonneg.mpr hP_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [hP_pos.ne']
  · ring

/-- **Empirical-average Matrix Bernstein expectation inequality (sum second-moment bound)**:
specialization of `Matrix.integral_l2_opNorm_smul_sum_le` to `c = (P : ℝ)⁻¹` and `Fin P`. -/
theorem integral_l2_opNorm_inv_card_sum_le_of_sum_le {P : ℕ} {Z : Fin P → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ k, AEMeasurable (Z k) μ) {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ k, ∀ᵐ ω ∂μ, (Z k ω).IsSymm) (hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0)
    (hZ_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(P : ℝ)⁻¹ • ∑ k : Fin P, Z k ω‖ ∂μ ≤
      (P : ℝ)⁻¹ * (Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d)) :=
  integral_l2_opNorm_smul_sum_le hZ_ind hZ_meas (s_idx := univ) hb
    (fun k _ ↦ hZ_symm k) (fun k _ ↦ hZ_mean k) (fun k _ ↦ hZ_bdd k) hV hV_le
    (inv_nonneg.mpr (Nat.cast_nonneg P))

/-- **Empirical-average Matrix Bernstein expectation inequality (uniform per-sample variance)**:
corollary of `Matrix.integral_l2_opNorm_inv_card_sum_le` when `∀ k, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V`. -/
theorem integral_l2_opNorm_inv_card_sum_le_of_sq_le {P : ℕ} (hP : 0 < P)
    {Z : Fin P → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ k, AEMeasurable (Z k) μ) {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ k, ∀ᵐ ω ∂μ, (Z k ω).IsSymm) (hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0)
    (hZ_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∀ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(P : ℝ)⁻¹ • ∑ k : Fin P, Z k ω‖ ∂μ ≤
      Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d) / P) +
        (1 / 3 : ℝ) * (b / P) * Real.log (2 * Fintype.card d) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hsum : ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ (P : ℝ) • V := by
    rw [Matrix.le_iff, show (P : ℝ) • V = ∑ _k : Fin P, V by
      rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul], ← sum_sub_distrib]
    exact Finset.sum_induction _ (fun M : Matrix d d ℝ ↦ M.PosSemidef)
      (fun _ _ h1 h2 ↦ h1.add h2) PosSemidef.zero fun k _ ↦ Matrix.le_iff.mp (hV_le k)
  have havg : (P : ℝ)⁻¹ • ∑ k : Fin P, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V := by
    rw [Matrix.le_iff] at hsum ⊢
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hP_pos.ne', one_smul] using
      hsum.smul (inv_nonneg.mpr hP_pos.le)
  exact integral_l2_opNorm_inv_card_sum_le hP hZ_ind hZ_meas hb hZ_symm hZ_mean hZ_bdd hV havg

end IndependentExpectation

/-! ### 3. Without-Replacement Matrix Bernstein Expectation Inequalities -/

section WithoutReplacementExpectation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}

/-- **Intrinsic-dimension Matrix Bernstein MGF bound without replacement**: combines
`Matrix.integral_trace_exp_sum_sub_one_withoutReplacement_le` and
`Matrix.integral_trace_exp_sum_sub_one_le_intrinsicDim` via an internal canonical i.i.d. uniform
product space. -/
theorem integral_trace_exp_sum_sub_one_withoutReplacement_le_intrinsicDim (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm)
    (hX_sum : ∑ i : Fin n, X i = 0) {b : ℝ} (hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
    ∫ ω, (exp (θ • ∑ i : Fin m, X (π ω (e i))) - 1).trace ∂μ ≤
      V.intrinsicDim * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖) - 1) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [univ_eq_empty, sum_empty, smul_zero, exp_zero, sub_self, trace_zero, integral_zero]
    have hg : 0 ≤ (θ ^ 2 / (2 * (1 - θ * b / 3))) * ‖V‖ :=
      mul_nonneg (div_nonneg (sq_nonneg θ) (by linarith)) (norm_nonneg V)
    exact mul_nonneg hV.intrinsicDim_nonneg (sub_nonneg.mpr (Real.one_le_exp hg))
  · have hn : 0 < n := lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective)
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let ν : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count
    have hν : IsUniformFintype (id : Fin n → Fin n) ν :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ' : Measure (Fin m → Fin n) := Measure.pi fun _ : Fin m ↦ ν
    have _ : IsProbabilityMeasure μ' := inferInstance
    let σ : Fin m → (Fin m → Fin n) → Fin n := fun i f ↦ f i
    have hσ_ind : iIndepFun σ μ' :=
      iIndepFun_pi (X := fun (_ : Fin m) ↦ (id : Fin n → Fin n)) (fun _ ↦ aemeasurable_id)
    have hσ_unif (i : Fin m) : IsUniformFintype (σ i) μ' := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
    let Z : Fin m → (Fin m → Fin n) → Matrix d d ℝ := fun i f ↦ X (f i)
    have hZ_var : ∑ i ∈ (univ : Finset (Fin m)), ∫ f, (Z i f) ^ 2 ∂μ' ≤ V := by
      have h1 (i : Fin m) : ∫ f, (Z i f) ^ 2 ∂μ' = (n : ℝ)⁻¹ • ∑ j : Fin n, (X j) ^ 2 := by
        simpa only [Fintype.card_fin] using (hσ_unif i).integral_comp (fun j ↦ (X j) ^ 2)
      simp_rw [h1, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← div_eq_mul_inv]
      exact hV_le
    exact (integral_trace_exp_sum_sub_one_withoutReplacement_le e X hX_symm hπ hσ_ind hσ_unif
        θ).trans
      (integral_trace_exp_sum_sub_one_le_intrinsicDim
        (hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X))
        (fun i ↦ (measurable_of_finite (Z i)).aemeasurable)
        (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_symm (f i))
        (fun i _ ↦ by
          change ∫ f, X (σ i f) ∂μ' = 0
          rw [(hσ_unif i).integral_comp X, hX_sum, smul_zero])
        (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_bdd (f i)) hV hZ_var hθ hθb)

/-- **Tropp's Matrix Bernstein expectation inequality without replacement**: for a uniform random
permutation `π : Ω → Equiv.Perm (Fin n)` under `μ`, embedding `e : Fin m ↪ Fin n`, and centered
symmetric population `X : Fin n → Matrix d d ℝ` (`∑ i, X i = 0`, `‖X i‖ ≤ b`) with `0 ≤ b`,
`V.PosSemidef`, and `((m : ℝ) / (n : ℝ)) • ∑ i, (X i) ^ 2 ≤ V`,
`∫ ω, ‖∑ i : Fin m, X (π ω (e i))‖ ∂μ ≤`
`√(2 * ‖V‖ * log (2 * card d)) + (1 / 3) * b * log (2 * card d)`. -/
theorem integral_l2_opNorm_sum_withoutReplacement_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm)
    (hX_sum : ∑ i : Fin n, X i = 0) (hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V) :
    ∫ ω, ‖∑ i : Fin m, X (π ω (e i))‖ ∂μ ≤
      Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  by_cases hd : IsEmpty d
  · have : IsEmpty d := hd
    have h0 (ω : Ω) : ∑ i : Fin m, X (π ω (e i)) = 0 := Subsingleton.elim _ _
    simp [h0, Subsingleton.elim V 0]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [univ_eq_empty, sum_empty, norm_zero, integral_zero]
      exact add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hb) log_two_mul_card_nonneg)
    · by_cases hV0 : V = 0
      · subst hV0
        have hn : 0 < n :=
          lt_of_lt_of_le hm (by simpa using Fintype.card_le_of_injective e e.injective)
        have hmn_pos : (0 : ℝ) < (m : ℝ) / (n : ℝ) := by positivity
        have hsum_le : ∑ i : Fin n, (X i) ^ 2 ≤ 0 := by
          rw [Matrix.le_iff] at hV_le ⊢
          simpa only [sub_zero, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ hmn_pos.ne',
            one_smul] using hV_le.smul (inv_nonneg.mpr hmn_pos.le)
        have hneg_psd : (-(∑ i : Fin n, (X i) ^ 2)).PosSemidef := by
          simpa only [zero_sub] using Matrix.le_iff.mp hsum_le
        have htr_nonpos : ∑ i : Fin n, ((X i) ^ 2).trace ≤ 0 := by
          have hnn := posSemidef_trace_nonneg_exp hneg_psd
          rw [trace_neg, trace_sum] at hnn
          linarith
        have hsq_zero : ∀ i ∈ (univ : Finset (Fin n)), ((X i) ^ 2).trace = 0 :=
          (sum_eq_zero_iff_of_nonneg fun i _ ↦ by
            rw [(hX_symm i).trace_sq_eq_sum_sq]
            exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp
            (le_antisymm htr_nonpos (sum_nonneg fun i _ ↦ by
              rw [(hX_symm i).trace_sq_eq_sum_sq]
              exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hX0 (i : Fin n) : X i = 0 := by
          have htr := hsq_zero i (mem_univ i)
          rw [(hX_symm i).trace_sq_eq_sum_sq] at htr
          have hrow : ∀ j ∈ (univ : Finset d), ∑ k : d, (X i j k) ^ 2 = 0 :=
            (sum_eq_zero_iff_of_nonneg fun j _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr
          ext j k
          have hent := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
            (hrow j (mem_univ j)) k (mem_univ k)
          simpa using sq_eq_zero_iff.mp hent
        simp only [hX0, sum_const_zero, norm_zero, integral_zero, norm_zero, mul_zero, zero_mul,
          Real.sqrt_zero, zero_add]
        exact mul_nonneg (mul_nonneg (by norm_num) hb) log_two_mul_card_nonneg
      · let Y : Ω → Matrix d d ℝ := fun ω ↦ ∑ i : Fin m, X (π ω (e i))
        have hYm : AEMeasurable Y μ :=
          (show Measurable Y from fun t _ ↦
            hπ.measurable_preimage ((fun p ↦ ∑ i : Fin m, X (p (e i))) ⁻¹' t)).aemeasurable
        have hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm :=
          Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum_exp fun i _ ↦ hX_symm (π ω (e i))
        have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ (m : ℝ) * b :=
          Filter.Eventually.of_forall fun ω ↦
            (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hX_bdd _).trans_eq (by simp))
        refine integral_l2_opNorm_le_of_trace_exp_mgf hYm hYs hYb hb hV hV0
          (fun θ hθ hθb ↦
            integral_trace_exp_sum_sub_one_withoutReplacement_le_intrinsicDim e hπ X hX_symm
              hX_sum hX_bdd hV hV_le hθ hθb)
          (fun θ hθ hθb ↦ by
            have hneg := integral_trace_exp_sum_sub_one_withoutReplacement_le_intrinsicDim e hπ
              (fun i ↦ -X i) (fun i ↦ (hX_symm i).neg)
              (by rw [sum_neg_distrib, hX_sum, neg_zero])
              (fun i ↦ by simpa only [norm_neg] using hX_bdd i)
              hV (by simpa only [neg_sq] using hV_le) hθ hθb
            simpa only [Y, ← sum_neg_distrib] using hneg)

/-- **Without-replacement Matrix Bernstein expectation inequality (norm upper bound form)**:
same hypotheses as `Matrix.integral_l2_opNorm_sum_withoutReplacement_le` together with
`hv : ‖V‖ ≤ v`. -/
theorem integral_l2_opNorm_sum_withoutReplacement_le_of_norm_le (e : Fin m ↪ Fin n)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {b : ℝ} (hb : 0 ≤ b)
    (X : Fin n → Matrix d d ℝ) (hX_symm : ∀ i : Fin n, (X i).IsSymm)
    (hX_sum : ∑ i : Fin n, X i = 0) (hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ b)
    {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ((m : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V) {v : ℝ} (hv : ‖V‖ ≤ v) :
    ∫ ω, ‖∑ i : Fin m, X (π ω (e i))‖ ∂μ ≤
      Real.sqrt (2 * v * Real.log (2 * Fintype.card d)) +
        (1 / 3 : ℝ) * b * Real.log (2 * Fintype.card d) := by
  refine (integral_l2_opNorm_sum_withoutReplacement_le e hπ hb X hX_symm hX_sum hX_bdd hV
    hV_le).trans ?_
  gcongr
  exact log_two_mul_card_nonneg

end WithoutReplacementExpectation

/-! ### 4. Concrete Positive and Degenerate Witnesses -/

private def permFin2EquivExp : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j
    have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
    have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases h0 with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

private lemma norm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]

/-- Positive `Fin 2` independent Rademacher witness: two independent symmetric matrices `±I₂`
satisfy `‖V‖ = 2`, `b = 1`, exact expectation `∫ ω, ‖Z 0 ω + Z 1 ω‖ ∂μ = 1`, and
`1 ≤ √(2 * ‖V‖ * log (2 * card (Fin 2))) + (1 / 3) * 1 * log (2 * card (Fin 2))`. -/
theorem matrixBernstein_expectation_witness_fin_two :
    ∃ (μ : Measure (Fin 2 → Fin 2)),
      let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ω ↦ if ω i = 0 then 1 else -1
      let V : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧
        (∀ i : Fin 2, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ)) ∧
        V.PosSemidef ∧ ‖V‖ = 2 ∧
        ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 1 ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ ≤
          Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card (Fin 2))) +
            (1 / 3 : ℝ) * 1 * Real.log (2 * Fintype.card (Fin 2)) := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ : Measure (Fin 2 → Fin 2) := Measure.pi fun _ : Fin 2 ↦ ν
  have _ : IsProbabilityMeasure μ := inferInstance
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  let Z : Fin 2 → (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ω ↦ if ω i = 0 then 1 else -1
  have hZX (i : Fin 2) (ω : Fin 2 → Fin 2) : Z i ω = X (ω i) := by
    rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, X, h]
  let σ : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun i f ↦ f i
  have hσ_ind : iIndepFun σ μ :=
    iIndepFun_pi (X := fun (_ : Fin 2) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)
  have hσ_unif (i : Fin 2) : IsUniformFintype (σ i) μ := isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
  have hpi_unif : IsUniformFintype (id : (Fin 2 → Fin 2) → (Fin 2 → Fin 2)) μ :=
    IsUniformFintype.pi_of_iIndepFun hσ_ind hσ_unif
  have hZ_ind : iIndepFun Z μ := by
    have hZ_eq : Z = fun i ω ↦ X (σ i ω) := funext fun i ↦ funext fun ω ↦ hZX i ω
    rw [hZ_eq]
    exact hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X)
  have hZ_meas (i : Fin 2) : AEMeasurable (Z i) μ :=
    (measurable_of_finite (Z i)).aemeasurable
  have hZ_symm (i : Fin 2) : ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, h, isSymm_one]
  have hZ_mean (i : Fin 2) : ∫ ω, Z i ω ∂μ = 0 := by
    simp_rw [hZX]
    change ∫ ω, X (σ i ω) ∂μ = 0
    rw [(hσ_unif i).integral_comp X, Fin.sum_univ_two]
    simp [X]
  have hZ_bdd (i : Fin 2) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h
      · simp [Z, h]
      · simp only [Z, h, Fin.isValue, one_ne_zero, ↓reduceIte, norm_neg, norm_one_fin_two, le_refl]
  let V : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hV_psd : V.PosSemidef := PosDef.one.posSemidef.smul (by norm_num)
  have hV_norm : ‖V‖ = 2 := by
    simp [V, norm_smul]
  have hV_le : ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have h1 (i : Fin 2) : ∫ ω, (Z i ω) ^ 2 ∂μ = 1 := by
      have hsq (ω : Fin 2 → Fin 2) : (Z i ω) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rcases (by omega : ω i = 0 ∨ ω i = 1) with h | h <;> simp [Z, h]
      simp_rw [hsq, integral_const, probReal_univ, one_smul]
    simp_rw [h1, Fin.sum_univ_two, ← two_smul ℝ]
    exact le_rfl
  let eProd : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext j; fin_cases j <;> rfl }
  have hexp_eq : ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 1 := by
    change ∫ ω, ‖∑ i : Fin 2, Z i (id ω)‖ ∂μ = 1
    rw [hpi_unif.integral_comp (fun ω ↦ ‖∑ i : Fin 2, Z i ω‖), Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul, ← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    have he00 : eProd (0, 0) 0 = 0 ∧ eProd (0, 0) 1 = 0 := ⟨rfl, rfl⟩
    have he01 : eProd (0, 1) 0 = 0 ∧ eProd (0, 1) 1 = 1 := ⟨rfl, rfl⟩
    have he10 : eProd (1, 0) 0 = 1 ∧ eProd (1, 0) 1 = 0 := ⟨rfl, rfl⟩
    have he11 : eProd (1, 1) 0 = 1 ∧ eProd (1, 1) 1 = 1 := ⟨rfl, rfl⟩
    have h00 : ‖∑ i : Fin 2, Z i (eProd (0, 0))‖ = 2 := by
      rw [Fin.sum_univ_two]
      simp [Z, he00.1, he00.2, ← two_smul ℝ, norm_smul]
    have h01 : ‖∑ i : Fin 2, Z i (eProd (0, 1))‖ = 0 := by
      rw [Fin.sum_univ_two]; simp [Z, he01.1, he01.2]
    have h10 : ‖∑ i : Fin 2, Z i (eProd (1, 0))‖ = 0 := by
      rw [Fin.sum_univ_two]; simp [Z, he10.1, he10.2]
    have h11 : ‖∑ i : Fin 2, Z i (eProd (1, 1))‖ = 2 := by
      rw [Fin.sum_univ_two]
      have hneg2 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) + -1 = (-2 : ℝ) • 1 := by
        rw [neg_smul, show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 + 1 from two_smul ℝ 1]
        abel
      simp only [Z, he11.1, he11.2, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hneg2, norm_smul, Real.norm_eq_abs, norm_one_fin_two]
      norm_num
    have hrow0 : ∑ y : Fin 2, ‖∑ i : Fin 2, Z i (eProd (0, y))‖ = 2 := by
      rw [Fin.sum_univ_two, h00, h01, add_zero]
    have hrow1 : ∑ y : Fin 2, ‖∑ i : Fin 2, Z i (eProd (1, y))‖ = 2 := by
      rw [Fin.sum_univ_two, h10, h11, zero_add]
    rw [Fin.sum_univ_two, hrow0, hrow1]
    norm_num
  exact ⟨μ, inferInstance, hZ_ind, hZ_symm, hZ_mean, hZ_bdd, hV_psd, hV_norm, hV_le, hexp_eq,
    integral_l2_opNorm_sum_le hZ_ind hZ_meas zero_le_one (fun i _ ↦ hZ_symm i)
      (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i) hV_psd hV_le⟩

/-- Positive `Fin 2` without-replacement Rademacher witness (`X = ![1, -1]`, `V = 1`, `m = 1`,
`n = 2`): verifies exact expectation `1` and the without-replacement expectation bound. -/
theorem matrixBernstein_expectation_withoutReplacement_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
      let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsUniformFintype π μ ∧ V.PosSemidef ∧
        ((1 : ℝ) / 2) • ∑ i : Fin 2, (X i) ^ 2 ≤ V ∧
        ∫ ω, ‖∑ i : Fin 1, X (π ω (e i))‖ ∂μ = 1 ∧
        ∫ ω, ‖∑ i : Fin 1, X (π ω (e i))‖ ∂μ ≤
          Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card (Fin 2))) +
            (1 / 3 : ℝ) * 1 * Real.log (2 * Fintype.card (Fin 2)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_id : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have hπ : IsUniformFintype (permFin2EquivExp : Fin 2 → Equiv.Perm (Fin 2)) μ := by
    simpa only [Function.comp_id] using hμ_id.comp_equiv permFin2EquivExp
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hX_symm (i : Fin 2) : (X i).IsSymm := by
    fin_cases i <;> [exact isSymm_one; exact isSymm_one.neg]
  have hX_sum : ∑ i : Fin 2, X i = 0 := by
    rw [Fin.sum_univ_two]; change (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-1) = 0; abel
  have hX_bdd (i : Fin 2) : ‖X i‖ ≤ (1 : ℝ) := by
    fin_cases i
    · exact norm_one_fin_two.le
    · change ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1; rw [norm_neg, norm_one_fin_two]
  have hV_le : ((1 : ℝ) / (2 : ℝ)) • ∑ i : Fin 2, (X i) ^ 2 ≤ V := by
    rw [Fin.sum_univ_two]
    change ((1 : ℝ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 + (-1) ^ 2) ≤ 1
    rw [neg_sq, one_pow, ← two_smul ℝ, smul_smul]; norm_num
  have hexp_eq : ∫ ω, ‖∑ i : Fin 1, X (permFin2EquivExp ω (e i))‖ ∂μ = 1 := by
    have hnorm (ω : Fin 2) : ‖∑ i : Fin 1, X (permFin2EquivExp ω (e i))‖ = 1 := by
      simp only [Finset.univ_unique, e, Fin.castLEEmb_apply]
      fin_cases ω
      · simp [permFin2EquivExp, X]
      · simp [permFin2EquivExp, X]
    have _ : IsProbabilityMeasure μ := hμ_id.isProbabilityMeasure
    simp_rw [hnorm, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact ⟨μ, permFin2EquivExp, hπ, PosDef.one.posSemidef, hV_le, hexp_eq,
    integral_l2_opNorm_sum_withoutReplacement_le e hπ zero_le_one X hX_symm hX_sum hX_bdd
      PosDef.one.posSemidef (by simpa [V] using hV_le)⟩

/-- Degenerate zero-variance, zero-bound witness on `Fin 2`: at `V = 0` and `b = 0`, both sides
of `Matrix.integral_l2_opNorm_sum_le` vanish identically (`0 = 0`). -/
theorem matrixBernstein_expectation_zero_witness_fin_two :
    ∃ (μ : Measure (Fin 2)),
      let Z : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
      let V : Matrix (Fin 2) (Fin 2) ℝ := 0
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧
        (∀ i : Fin 2, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        V.PosSemidef ∧ ∑ i : Fin 2, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ = 0 ∧
        Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card (Fin 2))) +
          (1 / 3 : ℝ) * 0 * Real.log (2 * Fintype.card (Fin 2)) = 0 ∧
        ∫ ω, ‖∑ i : Fin 2, Z i ω‖ ∂μ ≤
          Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card (Fin 2))) +
            (1 / 3 : ℝ) * 0 * Real.log (2 * Fintype.card (Fin 2)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have _ : IsProbabilityMeasure μ := hν.isProbabilityMeasure
  let Z : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  have hZ_ind : iIndepFun Z μ := by
    rw [iIndepFun_iff]
    intro s f hf
    have hconst (i : Fin 2) (hi : i ∈ s) : f i = ∅ ∨ f i = univ := by
      obtain ⟨t, _, ht⟩ := hf i hi
      by_cases h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ t
      · right; rw [← ht]; ext _; simp [Z, h0]
      · left; rw [← ht]; ext _; simp [Z, h0]
    by_cases hall : ∀ i ∈ s, f i = univ
    · have hinter : (⋂ i ∈ s, f i) = univ := by
        ext ω; simp only [mem_iInter, mem_univ, iff_true]
        exact fun i hi ↦ by rw [hall i hi]; trivial
      rw [hinter, measure_univ]
      exact (Finset.prod_eq_one fun i hi ↦ by rw [hall i hi, measure_univ]).symm
    · push Not at hall
      obtain ⟨i₀, hi₀, hne⟩ := hall
      have h0 : f i₀ = ∅ := (hconst i₀ hi₀).resolve_right hne
      have hinter : (⋂ i ∈ s, f i) = ∅ := by
        ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, by simp [h0]⟩
      rw [hinter, measure_empty, eq_comm]
      exact Finset.prod_eq_zero hi₀ (by simp [h0])
  exact ⟨μ, inferInstance, hZ_ind, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero,
    fun _ ↦ integral_zero _ _, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    PosSemidef.zero, by simp, by simp, by simp,
    integral_l2_opNorm_sum_le hZ_ind (fun _ ↦ aemeasurable_const) le_rfl
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero)
      (fun _ _ ↦ integral_zero _ _) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Z])
      PosSemidef.zero (by simp [Z])⟩

end Matrix
