module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Classic Matrix Bernstein Inequalities

For real square matrices `Matrix d d ℝ` under `Matrix.Norms.L2Operator` and `MatrixOrder`, this
module establishes the classic dimension-dependent Matrix Bernstein inequalities (Tropp 2012,
Theorem 1.4; Vershynin 2018, Theorem 5.4.1) with prefactors `Fintype.card d` (one-sided) and
`2 * (Fintype.card d : ℝ)` (two-sided), avoiding the `1 - ...` subtraction loss of `Intrinsic.lean`:

1. **Positivity of variance sums and classic Matrix Bernstein for independent sums**:
   `posSemidef_integral_sq` and `posSemidef_sum_integral_sq` show that Bochner-integrated squared
   symmetric random matrices are positive semidefinite, so `∑ i ∈ s, ∫ (Z i) ^ 2 ≤ V` forces
   `V.PosSemidef` and `V.IsSymm`. An abstract MGF-to-tail theorem
   `probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf` yields the one-sided `lambdaMax` bound
   `matrix_bernstein_lambdaMax`, the two-sided norm bound `matrix_bernstein_norm`, the direct
   `σ² = ‖∑ i ∈ s, ∫ (Z i) ^ 2‖` specialization `matrix_bernstein_norm_eq`, the strict-threshold
   extension `matrix_bernstein_norm_gt`, scalar variance-proxy corollaries
   `matrix_bernstein_lambdaMax_of_norm_sum_sq_le`, `matrix_bernstein_norm_of_norm_sum_sq_le`,
   `matrix_bernstein_norm_gt_of_norm_sum_sq_le`, and empty-dimension-safe `0 < t` variants
   `matrix_bernstein_lambdaMax_of_pos` and `matrix_bernstein_norm_of_pos`.
2. **Classic Matrix Bernstein without replacement and uniform `N`-subsets**:
   Combining `integral_trace_exp_sum_sub_one_withoutReplacement_le` and
   `integral_trace_exp_sum_sub_one_le` yields `matrix_bernstein_withoutReplacement_lambdaMax` and
   `matrix_bernstein_withoutReplacement_norm` with prefactors `Fintype.card d` and
   `2 * Fintype.card d`. Transitive left-permutation action on equal-size subset fibers proves
   `isUniformFintype_perm_image_subtype`, transferring the without-replacement norm bound to uniform
   fixed-cardinality subsets `matrix_bernstein_uniformSubset_norm` and `HasLaw` / `uniformOn`
   `powersetCard` subsets `matrix_bernstein_powersetCard_norm`.
3. **Concrete positive and sharpness witnesses**:
   An unnamed `Fin 2` Rademacher/permutation `example` witness with `V = 1` and
   `V.intrinsicDim = 2` where the classic two-sided prefactor `2 * Fintype.card d = 4` strictly
   improves upon the intrinsic prefactor `4 * V.intrinsicDim = 8`, and a negative sharpness witness
   on `Fin 0` at `t = 0` (`not_classic_matrix_bernstein_isEmpty_zero_threshold`) showing necessity
   of `[Nonempty d]` (or `0 < t`).

## Main declarations

* `Matrix.posSemidef_integral_sq`, `Matrix.posSemidef_sum_integral_sq`
* `Matrix.probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf`,
  `Matrix.matrix_bernstein_lambdaMax`, `Matrix.matrix_bernstein_norm`,
  `Matrix.matrix_bernstein_norm_eq`, `Matrix.matrix_bernstein_norm_gt`,
  `Matrix.matrix_bernstein_lambdaMax_of_pos`, `Matrix.matrix_bernstein_norm_of_pos`,
  `Matrix.matrix_bernstein_lambdaMax_of_norm_sum_sq_le`,
  `Matrix.matrix_bernstein_norm_of_norm_sum_sq_le`,
  `Matrix.matrix_bernstein_norm_gt_of_norm_sum_sq_le`
* `Matrix.matrix_bernstein_withoutReplacement_lambdaMax`,
  `Matrix.matrix_bernstein_withoutReplacement_norm`,
  `Matrix.isUniformFintype_perm_image_subtype`,
  `Matrix.matrix_bernstein_uniformSubset_norm`,
  `Matrix.matrix_bernstein_powersetCard_norm`
* `Matrix.not_classic_matrix_bernstein_isEmpty_zero_threshold`

## Source correspondence

* J. A. Tropp (2012), *User-Friendly Tail Bounds for Sums of Random Matrices*, Found. Comput.
  Math. 12(4), 389–434, Theorem 1.4.
* R. Vershynin (2018), *High-Dimensional Probability*, Cambridge Univ. Press, Theorem 5.4.1.

## References

* Roman Vershynin, *Are most Boolean functions determined by low frequencies?*, arXiv:2401.13143
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

private lemma isSymm_finsetSum {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSymm_sum_ae {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω
  exact isSymm_finsetSum hω

private lemma aemeasurable_finsetSum {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma continuous_trace_local {d : Type*} [Fintype d] :
    Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
  change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i
  fun_prop

private lemma continuous_exp_real_local {d : Type*} [Fintype d] [DecidableEq d] :
    Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma cfc_real_exp_eq_exp_local {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) : cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma norm_exp_le_of_symm {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← cfc_real_exp_eq_exp_local hH]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

private lemma isSymm_integral {d Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]
  exact integral_congr_ae hf_symm

private lemma norm_sum_le_ae {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma measureReal_norm_ge_le_add_lambdaMax {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (t : ℝ) :
    μ.real {ω | t ≤ ‖Y ω‖} ≤
      μ.real {ω | t ≤ (Y ω).lambdaMax} + μ.real {ω | t ≤ (-Y ω).lambdaMax} := by
  have hsub : {ω | t ≤ ‖Y ω‖} ⊆
      ({ω | t ≤ (Y ω).lambdaMax} ∪ {ω | t ≤ (-Y ω).lambdaMax}) ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω
      rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    else Or.inr hsy
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((by simp [Measure.real, ae_iff.mp hYs] : _ = _).trans_le (measureReal_union_le _ _)))

private lemma integrable_trace_exp_smul {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    (continuous_trace_local (d := d)).comp
      ((continuous_exp_real_local (d := d)).comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_symm (hs.smul θ) ?_) (Nat.cast_nonneg _))
  simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ

private lemma trace_exp_smul_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (exp (c • A)).trace = ∑ i : d, Real.exp (c * hA.eigenvalues i) := by
  have hcA : (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [← cfc_real_exp_eq_exp_local hcA,
    ← cfc_comp_smul c Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc]
  rfl

private lemma exp_mul_lambdaMax_le_trace_exp {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : t ≤ A.lambdaMax) :
    Real.exp (θ * t) ≤ (exp (θ • A)).trace := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_smul_eq_sum hH θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)).trans
    (single_le_sum (f := fun i ↦ Real.exp (θ * hH.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i₀))

private lemma trace_exp_smul_le_card_mul_exp {d : Type*} [Fintype d] [DecidableEq d]
    {V : Matrix d d ℝ} (hV : V.IsSymm) {g : ℝ} (hg : 0 ≤ g) :
    (exp (g • V)).trace ≤ (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) := by
  have hH : V.IsHermitian := isHermitian_iff_isSymm.mpr hV
  rw [trace_exp_smul_eq_sum hH g]
  refine (sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((hH.le_lambdaMax_eigenvalues i).trans hV.lambdaMax_le_norm)
      hg)).trans_eq ?_
  simp [sum_const, nsmul_eq_mul]

private lemma posSemidef_of_le {d : Type*} [Finite d] {A B : Matrix d d ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : B.PosSemidef := by
  let _ : Fintype d := Fintype.ofFinite d
  simpa only [add_sub_cancel] using hA.add (Matrix.le_iff.mp hAB)

private lemma isSymm_of_posSemidef_le {d : Type*} [Finite d] {A B : Matrix d d ℝ}
    (hA : A.PosSemidef) (hAB : A ≤ B) : B.IsSymm :=
  isHermitian_iff_isSymm.mp (posSemidef_of_le hA hAB).isHermitian

/-! ### 1. Variance Positivity and Classic Independent Matrix Bernstein -/

section VariancePosSemidef

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Bochner expectation of the square `(Z ω) ^ 2` of an a.e. symmetric bounded random real
matrix under a finite measure is positive semidefinite. -/
theorem posSemidef_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → Matrix d d ℝ} (hZ_meas : AEMeasurable Z μ)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm) {M : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ M) :
    (∫ ω, (Z ω) ^ 2 ∂μ).PosSemidef := by
  have hZsq_int : Integrable (fun ω ↦ (Z ω) ^ 2) μ := Integrable.of_bound
    (hZ_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hZ_bdd] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hZsq_symm : ∀ᵐ ω ∂μ, ((Z ω) ^ 2).IsSymm := by
    filter_upwards [hZ_symm] with ω hω
    rw [sq, IsSymm, transpose_mul, hω.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_integral hZsq_int hZsq_symm)) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (Z ω) ^ 2 ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (Z ω) ^ 2 *ᵥ v) ∂μ :=
    (L.integral_comp_comm hZsq_int).symm
  rw [hL]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hZ_symm] with ω hω
  have hpsd : ((Z ω) ^ 2).PosSemidef := by
    have hsq : (Z ω) ^ 2 = (Z ω)ᴴ * (Z ω) := by
      rw [sq, conjTranspose_eq_transpose_of_trivial, hω.eq]
    rw [hsq]
    exact posSemidef_conjTranspose_mul_self (Z ω)
  exact hpsd.re_dotProduct_nonneg v

/-- A finite sum of Bochner expectations `∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ` of a.e. symmetric
bounded random real matrices under a finite measure is positive semidefinite. -/
theorem posSemidef_sum_integral_sq {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι)
    (hZ_meas : ∀ i ∈ s, AEMeasurable (Z i) μ)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    {M : ℝ} (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) :
    (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun i hi ↦ posSemidef_integral_sq (hZ_meas i hi) (hZ_symm i hi) (hZ_bdd i hi)

end VariancePosSemidef

section ClassicIndependent

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Abstract classic MGF-to-tail bound**: if a bounded a.e. symmetric random matrix `Y` on a
nonempty index set `d` satisfies the centered trace-exponential MGF bound up to `θ * M < 3`, then
for every `t ≥ 0`, `μ.real {ω | t ≤ (Y ω).lambdaMax} ≤ Fintype.card d * exp (-u)` without the
factor-of-2 subtraction loss. -/
theorem probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) {M : ℝ} (hM : 0 ≤ M)
    {V : Matrix d d ℝ} (hV : V.IsSymm)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * M < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        (exp ((θ ^ 2 / (2 * (1 - θ * M / 3))) • V) - 1).trace)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  have hmarkov {θ : ℝ} (hθ : 0 ≤ θ) (hθM : θ * M < 3) :
      μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        (Fintype.card d : ℝ) *
          Real.exp ((θ ^ 2 / (2 * (1 - θ * M / 3))) * ‖V‖ - θ * t) := by
    set g : ℝ := θ ^ 2 / (2 * (1 - θ * M / 3))
    have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
    have hexp_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ :=
      integrable_trace_exp_smul hYm hYs hYb hθ
    have hsub : {ω | t ≤ (Y ω).lambdaMax} ⊆
        {ω | Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
      if hsy : (Y ω).IsSymm then Or.inl (exp_mul_lambdaMax_le_trace_exp hsy hθ hω) else Or.inr hsy
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (θ • Y ω)).trace := by
      filter_upwards [hYs] with ω hω
      rw [trace_exp_smul_eq_sum (isHermitian_iff_isSymm.mpr hω) θ]
      exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    have hmeas : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        ∫ ω, (exp (θ • Y ω)).trace ∂μ := by
      calc Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax}
          ≤ Real.exp (θ * t) * μ.real {ω | Real.exp (θ * t) ≤ (exp (θ • Y ω)).trace} :=
              mul_le_mul_of_nonneg_left
                ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
                  (by simp [Measure.real, ae_iff.mp hYs])))
                (Real.exp_pos _).le
        _ ≤ ∫ ω, (exp (θ • Y ω)).trace ∂μ :=
              mul_meas_ge_le_integral_of_nonneg hnn hexp_int (Real.exp (θ * t))
    have htr_eq : ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ =
        (∫ ω, (exp (θ • Y ω)).trace ∂μ) - (1 : Matrix d d ℝ).trace := by
      simp_rw [trace_sub]
      rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hmgf_add : ∫ ω, (exp (θ • Y ω)).trace ∂μ ≤ (exp (g • V)).trace := by
      have hm := hmgf θ hθ hθM
      rw [htr_eq, trace_sub] at hm
      linarith
    have hprod : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).lambdaMax} ≤
        (Fintype.card d : ℝ) * Real.exp (g * ‖V‖) :=
      hmeas.trans (hmgf_add.trans (trace_exp_smul_le_card_mul_exp hV hg))
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos (θ * t)), mul_comm _ (Real.exp _)]
    exact hprod
  have hcard1 : (1 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rcases ht.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      mul_zero, add_zero, Real.exp_zero, mul_one]
    exact (measureReal_le_one).trans hcard1
  · by_cases hVnorm : ‖V‖ = 0
    · rcases hM.eq_or_lt with rfl | hMpos
      · rw [hVnorm, zero_mul, zero_div, add_zero, div_zero, Real.exp_zero, mul_one]
        exact (measureReal_le_one).trans hcard1
      · set θ : ℝ := 3 / (2 * M)
        have hθ : 0 ≤ θ := by positivity
        have hθM : θ * M < 3 := by
          rw [show θ * M = 3 / 2 by simp only [θ]; field_simp [hMpos.ne']]
          norm_num
        have hm := hmarkov hθ hθM
        rwa [hVnorm, mul_zero, zero_sub,
          show -(θ * t) = -(t ^ 2 / 2) / (‖V‖ + M * t / 3) by
            rw [hVnorm, zero_add]
            simp only [θ]
            field_simp [hMpos.ne', htpos.ne']] at hm
    · have hVpos : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg V) (Ne.symm hVnorm)
      set denom : ℝ := ‖V‖ + M * t / 3
      have hdenom : 0 < denom := by positivity
      set θ : ℝ := t / denom
      have hθ : 0 ≤ θ := by positivity
      have hθM : θ * M < 3 := by
        rw [show θ * M = t * M / denom by simp only [θ, div_mul_eq_mul_div], div_lt_iff₀ hdenom]
        simp only [denom]
        linarith
      have h1sub : 1 - θ * M / 3 = ‖V‖ / denom := by
        simp only [θ, denom]
        field_simp [hdenom.ne']
        ring
      have hm := hmarkov hθ hθM
      rwa [show (θ ^ 2 / (2 * (1 - θ * M / 3))) * ‖V‖ - θ * t = -(t ^ 2 / 2) / denom by
        rw [h1sub]
        simp only [θ, denom]
        field_simp [hdenom.ne', hVpos.ne']
        ring] at hm

section IndependentTail

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

/-- **Classic Matrix Bernstein inequality (one-sided `lambdaMax`)** for independent centered bounded
symmetric random matrices `Z i` (`i ∈ s`), with prefactor `Fintype.card d` (Tropp 2012). -/
theorem matrix_bernstein_lambdaMax [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  have hS_psd := posSemidef_sum_integral_sq s (fun i _ ↦ hZ_meas i) hZ_symm hZ_bdd
  exact probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf
    (aemeasurable_finsetSum hZ_meas s) (isSymm_sum_ae s hZ_symm) (norm_sum_le_ae s hZ_bdd)
    hM (isSymm_of_posSemidef_le hS_psd hV_le)
    (fun _ hθ hθM ↦ integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
      hV_le hθ hθM)
    ht

/-- **Classic Matrix Bernstein inequality (two-sided operator norm)** for independent centered
bounded symmetric random matrices `Z i` (`i ∈ s`), with prefactor `2 * Fintype.card d` (Tropp 2012;
Vershynin 2018). -/
theorem matrix_bernstein_norm [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  have hpos := matrix_bernstein_lambdaMax hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht
  have hneg := matrix_bernstein_lambdaMax (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ A ↦ -A) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg) hM
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (by simpa only [neg_sq] using hV_le) ht
  have hunion := measureReal_norm_ge_le_add_lambdaMax (μ := μ) (isSymm_sum_ae s hZ_symm) t
  rw [show {ω | t ≤ (-(∑ i ∈ s, Z i ω)).lambdaMax} =
      {ω | t ≤ (∑ i ∈ s, -Z i ω).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

/-- Direct Tropp/Vershynin specialization of `matrix_bernstein_norm` taking
`σ² = ‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖` without a separate Loewner upper bound `V`. -/
theorem matrix_bernstein_norm_eq [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ + M * t / 3)) :=
  matrix_bernstein_norm hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd le_rfl ht

/-- Empty-dimension-safe one-sided classic Matrix Bernstein inequality assuming `0 < t`. -/
theorem matrix_bernstein_lambdaMax_of_pos (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ (∑ i ∈ s, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact matrix_bernstein_lambdaMax hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht.le
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [not_le.mpr ht]

/-- Empty-dimension-safe two-sided classic Matrix Bernstein inequality assuming `0 < t`. -/
theorem matrix_bernstein_norm_of_pos (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact matrix_bernstein_norm hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht.le
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_le.mpr ht]

/-- Empty-dimension-safe strict-threshold two-sided classic Matrix Bernstein inequality for all
finite `d` (including empty `d`). -/
theorem matrix_bernstein_norm_gt (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact (measureReal_mono fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω))).trans
      (matrix_bernstein_norm hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_lt.mpr ht]

private lemma sum_integral_sq_le_smul_one [Nonempty d] (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s : Finset ι} {M : ℝ} (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {v : ℝ}
    (hV_norm : ‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) :
    ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ v • (1 : Matrix d d ℝ) := by
  have hS : (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).IsSymm :=
    isHermitian_iff_isSymm.mp
      (posSemidef_sum_integral_sq s (fun i _ ↦ hZ_meas i) hZ_symm hZ_bdd).isHermitian
  exact (hS.lambdaMax_le_iff_le_smul_one v).mp (hS.lambdaMax_le_norm.trans hV_norm)

private lemma norm_smul_one_eq [Nonempty d] {v : ℝ} (hv : 0 ≤ v) :
    ‖v • (1 : Matrix d d ℝ)‖ = v := by
  rw [norm_smul, Real.norm_of_nonneg hv, ← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one,
    mul_one]

/-- **Scalar-variance classic Matrix Bernstein inequality (one-sided `lambdaMax`)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | t ≤ (∑ i ∈ s, Z i ω).lambdaMax}` is at most
`(Fintype.card d : ℝ) * exp (-(t ^ 2 / 2) / (v + M * t / 3))`. -/
theorem matrix_bernstein_lambdaMax_of_norm_sum_sq_le [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, Z i ω).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  have hle := sum_integral_sq_le_smul_one hZ_meas hZ_symm hZ_bdd hV_norm
  have h := matrix_bernstein_lambdaMax hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hle ht
  rwa [norm_smul_one_eq hv] at h

/-- **Scalar-variance classic Matrix Bernstein inequality (two-sided operator norm)** on nonempty
`d`: if `0 ≤ v` and `‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v`, then
`μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖}` is at most
`2 * (Fintype.card d : ℝ) * exp (-(t ^ 2 / 2) / (v + M * t / 3))`. -/
theorem matrix_bernstein_norm_of_norm_sum_sq_le [Nonempty d] (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  have hle := sum_integral_sq_le_smul_one hZ_meas hZ_symm hZ_bdd hV_norm
  have h := matrix_bernstein_norm hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hle ht
  rwa [norm_smul_one_eq hv] at h

/-- **Scalar-variance classic Matrix Bernstein inequality (strict two-sided operator norm)** for
all finite `d` (including empty `d`). -/
theorem matrix_bernstein_norm_gt_of_norm_sum_sq_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M) {v : ℝ} (hv : 0 ≤ v)
    (hV_norm : ‖∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < ‖∑ i ∈ s, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  by_cases hd : Nonempty d
  · exact (measureReal_mono fun _ hω ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hω))).trans
      (matrix_bernstein_norm_of_norm_sum_sq_le hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hv
        hV_norm ht)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : ∀ ω, ∑ i ∈ s, Z i ω = 0 := fun _ ↦ Subsingleton.elim _ _
    simp [h0, not_lt.mpr ht]

end IndependentTail

end ClassicIndependent

/-! ### 2. Classic Matrix Bernstein Without Replacement and Uniform `N`-Subsets -/

section ClassicWithoutReplacement

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma posSemidef_scaled_sum_sq {K : ℕ} (c : ℝ) (hc : 0 ≤ c) (X : Fin K → Matrix d d ℝ)
    (hX_symm : ∀ i : Fin K, (X i).IsSymm) :
    (c • ∑ i : Fin K, (X i) ^ 2).PosSemidef := by
  have hsum : (∑ i : Fin K, (X i) ^ 2).PosSemidef :=
    Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun i _ ↦ by
        have hsq : (X i) ^ 2 = (X i)ᴴ * (X i) := by
          rw [sq, conjTranspose_eq_transpose_of_trivial, (hX_symm i).eq]
        rw [hsq]
        exact posSemidef_conjTranspose_mul_self (X i)
  exact hsum.smul hc

/-- **Classic Matrix Bernstein without replacement (one-sided `lambdaMax`)** with prefactor
`Fintype.card d` via Hoeffding–Gross–Nesme MGF comparison and `integral_trace_exp_sum_sub_one_le`.
-/
theorem matrix_bernstein_withoutReplacement_lambdaMax [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N K : ℕ} (e : Fin N ↪ Fin K)
    {π : Ω → Equiv.Perm (Fin K)} (hπ : IsUniformFintype π μ) {M : ℝ} (hM : 0 ≤ M)
    (X : Fin K → Matrix d d ℝ) (hX_symm : ∀ i : Fin K, (X i).IsSymm)
    (hX_sum : ∑ i : Fin K, X i = 0) (hX_bdd : ∀ i : Fin K, ‖X i‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i : Fin N, X (π ω (e i))).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [univ_eq_empty, sum_empty, lambdaMax_zero]
    rcases ht.eq_or_lt with rfl | htpos
    · have hcard1 : (1 : ℝ) ≤ (Fintype.card d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        mul_zero, add_zero, Real.exp_zero, mul_one]
      exact (measureReal_le_one).trans hcard1
    · rw [show {ω : Ω | t ≤ 0} = ∅ by ext ω; simp [not_le.mpr htpos], measureReal_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  · have hK : 0 < K := lt_of_lt_of_le hN (by simpa using Fintype.card_le_of_injective e e.injective)
    have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    let ν : Measure (Fin K) := (K : ℝ≥0∞)⁻¹ • Measure.count
    have hν : IsUniformFintype (id : Fin K → Fin K) ν :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
    have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let μ' : Measure (Fin N → Fin K) := Measure.pi fun _ : Fin N ↦ ν
    have _ : IsProbabilityMeasure μ' := inferInstance
    let σ : Fin N → (Fin N → Fin K) → Fin K := fun i f ↦ f i
    have hσ_ind : iIndepFun σ μ' :=
      iIndepFun_pi (X := fun (_ : Fin N) ↦ (id : Fin K → Fin K)) (fun _ ↦ aemeasurable_id)
    have hσ_unif (i : Fin N) : IsUniformFintype (σ i) μ' := isUniformFintype_iff.mpr
      ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
        rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
          (measurableSet_singleton a).nullMeasurableSet]
        simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
    let Z : Fin N → (Fin N → Fin K) → Matrix d d ℝ := fun i f ↦ X (f i)
    have hZ_var : ∑ i ∈ (univ : Finset (Fin N)), ∫ f, (Z i f) ^ 2 ∂μ' ≤ V := by
      have h1 (i : Fin N) : ∫ f, (Z i f) ^ 2 ∂μ' = (K : ℝ)⁻¹ • ∑ j : Fin K, (X j) ^ 2 := by
        simpa only [Fintype.card_fin] using (hσ_unif i).integral_comp (fun j ↦ (X j) ^ 2)
      simp_rw [h1, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        ← div_eq_mul_inv]
      exact hV_le
    have hV_symm : V.IsSymm := isSymm_of_posSemidef_le
      (posSemidef_scaled_sum_sq ((N : ℝ) / K) (by positivity) X hX_symm) hV_le
    refine probReal_lambdaMax_ge_le_of_classic_trace_exp_mgf (B := (N : ℝ) * M)
      (show Measurable (fun ω ↦ ∑ i : Fin N, X (π ω (e i))) from
        fun s _ ↦ hπ.measurable_preimage ((fun p ↦ ∑ i : Fin N, X (p (e i))) ⁻¹' s)).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum fun i _ ↦ hX_symm (π ω (e i)))
      (Filter.Eventually.of_forall fun ω ↦
        (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ hX_bdd _).trans_eq (by simp)))
      hM hV_symm (fun θ hθ hθM ↦
        (integral_trace_exp_sum_sub_one_withoutReplacement_le e X hX_symm hπ hσ_ind hσ_unif θ).trans
          (integral_trace_exp_sum_sub_one_le
            (hσ_ind.comp (fun _ ↦ X) (fun _ ↦ measurable_of_finite X))
            (fun i ↦ (measurable_of_finite (Z i)).aemeasurable)
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_symm (f i))
            (fun i _ ↦ by
              change ∫ f, X (σ i f) ∂μ' = 0
              rw [(hσ_unif i).integral_comp X, hX_sum, smul_zero])
            (fun i _ ↦ Filter.Eventually.of_forall fun f ↦ hX_bdd (f i)) hZ_var hθ hθM))
      ht

/-- **Classic Matrix Bernstein without replacement (two-sided operator norm)** with prefactor
`2 * Fintype.card d`. -/
theorem matrix_bernstein_withoutReplacement_norm [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N K : ℕ} (e : Fin N ↪ Fin K)
    {π : Ω → Equiv.Perm (Fin K)} (hπ : IsUniformFintype π μ) {M : ℝ} (hM : 0 ≤ M)
    (X : Fin K → Matrix d d ℝ) (hX_symm : ∀ i : Fin K, (X i).IsSymm)
    (hX_sum : ∑ i : Fin K, X i = 0) (hX_bdd : ∀ i : Fin K, ‖X i‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i : Fin N, X (π ω (e i))‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hpos := matrix_bernstein_withoutReplacement_lambdaMax e hπ hM X hX_symm hX_sum hX_bdd
    hV_le ht
  have hneg := matrix_bernstein_withoutReplacement_lambdaMax e hπ hM (fun i ↦ -X i)
    (fun i ↦ (hX_symm i).neg) (by rw [sum_neg_distrib, hX_sum, neg_zero])
    (fun i ↦ by simpa only [norm_neg] using hX_bdd i) (by simpa only [neg_sq] using hV_le) ht
  have hunion := measureReal_norm_ge_le_add_lambdaMax (μ := μ)
    (Y := fun ω ↦ ∑ i : Fin N, X (π ω (e i)))
    (Filter.Eventually.of_forall fun ω ↦ isSymm_finsetSum fun i _ ↦ hX_symm (π ω (e i))) t
  rw [show {ω | t ≤ (-(∑ i : Fin N, X (π ω (e i)))).lambdaMax} =
      {ω | t ≤ (∑ i : Fin N, -X (π ω (e i))).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

end ClassicWithoutReplacement

section UniformSubsets

/-- Mapping a uniform random permutation `π : Ω → Equiv.Perm (Fin K)` to the `N`-element image
`{π (0), ..., π (N - 1)} : {s : Finset (Fin K) // s.card = N}` yields a uniform random `N`-subset
whenever `N ≤ K`. -/
theorem isUniformFintype_perm_image_subtype {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} (hNK : N ≤ K) {π : Ω → Equiv.Perm (Fin K)} (hπ : IsUniformFintype π μ) :
    IsUniformFintype
      (fun ω ↦ (⟨Finset.univ.image (fun i : Fin N ↦ π ω (Fin.castLE hNK i)), by
        rw [Finset.card_image_of_injective Finset.univ
          (fun a b h ↦ Fin.castLE_injective hNK ((π ω).injective h)),
          Finset.card_univ, Fintype.card_fin]⟩ : {s : Finset (Fin K) // s.card = N})) μ := by
  classical
  let φ : Equiv.Perm (Fin K) → {s : Finset (Fin K) // s.card = N} := fun p ↦
    ⟨Finset.univ.image (fun i : Fin N ↦ p (Fin.castLE hNK i)), by
      rw [Finset.card_image_of_injective Finset.univ
        (fun a b h ↦ Fin.castLE_injective hNK (p.injective h)),
        Finset.card_univ, Fintype.card_fin]⟩
  let fiber : {s : Finset (Fin K) // s.card = N} → Finset (Equiv.Perm (Fin K)) :=
    fun u ↦ Finset.univ.filter fun p ↦ φ p = u
  have hφ_mul (σ p : Equiv.Perm (Fin K)) : (φ (σ * p)).val = (φ p).val.image σ := by
    simp only [φ, Equiv.Perm.mul_apply, Finset.image_image]
    rfl
  have hfiber_card (u₁ u₂ : {s : Finset (Fin K) // s.card = N}) :
      (fiber u₁).card = (fiber u₂).card := by
    obtain ⟨σ, hσ⟩ :=
        Equiv.Perm.exists_map_finset_eq u₁.val u₂.val (u₁.property.trans u₂.property.symm)
    have hσ_img : u₁.val.image σ = u₂.val := by
      rw [← hσ]
      ext x
      simp only [Finset.mem_image, Finset.mem_map_equiv]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa using ha,
        fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩⟩
    refine Finset.card_bij (fun p _ ↦ σ * p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      rw [hφ_mul, hp.2, hσ_img]
    · rw [Finset.mem_filter] at hq
      refine ⟨σ⁻¹ * q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩,
        mul_inv_cancel_left σ q⟩
      rw [hφ_mul, hq.2, ← hσ_img, Finset.image_image]
      simp
  let u₀ : {s : Finset (Fin K) // s.card = N} := φ 1
  have htotal : Fintype.card (Equiv.Perm (Fin K)) =
      Fintype.card {s : Finset (Fin K) // s.card = N} * (fiber u₀).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := φ)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin K))))
      (t := (Finset.univ : Finset {s : Finset (Fin K) // s.card = N}))
      (fun _ _ ↦ Finset.mem_univ _)
    simp_rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl fun u _ ↦ hfiber_card u u₀, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hfu₀_ne : (fiber u₀).card ≠ 0 := by
    have h1 : (1 : Equiv.Perm (Fin K)) ∈ fiber u₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact (Finset.card_pos.mpr ⟨1, h1⟩).ne'
  refine isUniformFintype_iff.mpr ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · exact hπ.measurable_preimage (φ ⁻¹' {u})
  · have hpre : (fun ω ↦ φ (π ω)) ⁻¹' {u} = π ⁻¹' ((fiber u : Finset (Equiv.Perm (Fin K))) :
        Set (Equiv.Perm (Fin K))) := by
      ext ω
      simp [fiber]
    rw [hpre, hπ.measure_preimage_finset, hfiber_card u u₀, htotal, Nat.cast_mul,
      ENNReal.mul_inv (by simp) (by simp [hfu₀_ne]),
      ← mul_assoc, mul_comm ((fiber u₀).card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hfu₀_ne) (ENNReal.natCast_ne_top _), mul_one]

/-- **Classic Matrix Bernstein for uniform `N`-subsets (`Subtype` form)**: if `I` is uniform on
`{s : Finset (Fin K) // s.card = N}` under `μ`, and `X : Fin K → Matrix d d ℝ` are centered
bounded symmetric matrices with `((N : ℝ) / K) • ∑ i, (X i) ^ 2 ≤ V`, then for every `t ≥ 0`,
`μ.real {ω | t ≤ ‖∑ i ∈ (I ω).1, X i‖}` is at most
`2 * Fintype.card d * exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3))`. -/
theorem matrix_bernstein_uniformSubset_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N K : ℕ} (hNK : N ≤ K)
    {I : Ω → {s : Finset (Fin K) // s.card = N}} (hI : IsUniformFintype I μ)
    {M : ℝ} (hM : 0 ≤ M) (X : Fin K → Matrix d d ℝ)
    (hX_symm : ∀ i : Fin K, (X i).IsSymm) (hX_sum : ∑ i : Fin K, X i = 0)
    (hX_bdd : ∀ i : Fin K, ‖X i‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ (I ω).val, X i‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ₀ : Measure (Equiv.Perm (Fin K)) :=
    (Fintype.card (Equiv.Perm (Fin K)) : ℝ≥0∞)⁻¹ • Measure.count
  have hπ₀ : IsUniformFintype (id : Equiv.Perm (Fin K) → Equiv.Perm (Fin K)) μ₀ :=
    isUniformFintype_iff.mpr ⟨fun _ ↦ trivial, fun p ↦ by simp [μ₀]⟩
  have hI₀ := isUniformFintype_perm_image_subtype hNK hπ₀
  let E : Set {s : Finset (Fin K) // s.card = N} := {u | t ≤ ‖∑ i ∈ u.val, X i‖}
  have heq : μ.real {ω | t ≤ ‖∑ i ∈ (I ω).val, X i‖} =
      μ₀.real {p : Equiv.Perm (Fin K) | t ≤ ‖∑ i : Fin N, X (p (Fin.castLEEmb hNK i))‖} := by
    have h1 := hI.measureReal_preimage E
    have h2 := hI₀.measureReal_preimage E
    have hsum_eq (p : Equiv.Perm (Fin K)) :
        ∑ i ∈ Finset.univ.image (fun i : Fin N ↦ p (Fin.castLE hNK i)), X i =
          ∑ i : Fin N, X (p (Fin.castLEEmb hNK i)) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hNK (p.injective hab))]
      rfl
    change μ.real (I ⁻¹' E) = _
    rw [h1, ← h2]
    congr 1
    ext p
    simp [E, hsum_eq p]
  rw [heq]
  exact matrix_bernstein_withoutReplacement_norm (Fin.castLEEmb hNK) hπ₀ hM X hX_symm hX_sum
    hX_bdd hV_le ht

/-- **Classic Matrix Bernstein for uniform `N`-subsets (`powersetCard` / `HasLaw` form)**:
if `I : Ω → Finset (Fin K)` has law `uniformOn (Finset.univ.powersetCard N)`, then under the
same hypotheses as `matrix_bernstein_uniformSubset_norm`, the two-sided tail bound holds with
prefactor `2 * Fintype.card d`. -/
theorem matrix_bernstein_powersetCard_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N K : ℕ} (hNK : N ≤ K)
    [MeasurableSpace (Finset (Fin K))] [MeasurableSingletonClass (Finset (Fin K))]
    {I : Ω → Finset (Fin K)}
    (hI : HasLaw I (uniformOn ((Finset.univ : Finset (Fin K)).powersetCard N :
      Set (Finset (Fin K)))) μ)
    {M : ℝ} (hM : 0 ≤ M) (X : Fin K → Matrix d d ℝ)
    (hX_symm : ∀ i : Fin K, (X i).IsSymm) (hX_sum : ∑ i : Fin K, X i = 0)
    (hX_bdd : ∀ i : Fin K, ‖X i‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ((N : ℝ) / K) • ∑ i : Fin K, (X i) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ I ω, X i‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  classical
  let P_N : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard N
  let E : Set (Finset (Fin K)) := {s | t ≤ ‖∑ i ∈ s, X i‖}
  have hE_meas : MeasurableSet E := E.toFinite.measurableSet
  have hlaw : μ.real {ω | t ≤ ‖∑ i ∈ I ω, X i‖} =
      (uniformOn (P_N : Set (Finset (Fin K)))).real E := by
    change μ.real (I ⁻¹' E) = _
    rw [Measure.real_def, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hI.aemeasurable hE_meas, hI.map_eq]
  have hcard_eval : (uniformOn (P_N : Set (Finset (Fin K)))).real E =
      ((P_N.filter (fun s ↦ s ∈ E)).card : ℝ) / (P_N.card : ℝ) := by
    simpa only [Measure.map_id, id_eq] using
      Finset.measureReal_map_uniformOn_finset_apply P_N id hE_meas
  let α := {s : Finset (Fin K) // s.card = N}
  let _ : MeasurableSpace α := ⊤
  let μ_sub : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hid_sub : IsUniformFintype (id : α → α) μ_sub :=
    isUniformFintype_iff.mpr ⟨fun _ ↦ trivial, fun u ↦ by simp [μ_sub]⟩
  have hsub_eval : μ_sub.real {u : α | t ≤ ‖∑ i ∈ u.val, X i‖} =
      ((Finset.univ.filter (fun u : α ↦ u.val ∈ E)).card : ℝ) / (Fintype.card α : ℝ) := by
    simpa [E] using hid_sub.measureReal_preimage_finset (Finset.univ.filter fun u : α ↦ u.val ∈ E)
  have hcard_total : P_N.card = Fintype.card α := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun s hs ↦ (⟨s, Finset.mem_powersetCard_univ.mp hs⟩ : α)) ?_ ?_ ?_
    · intro s _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.val, Finset.mem_powersetCard_univ.mpr u.property, rfl⟩
  have hcard_filt : (P_N.filter (fun s ↦ s ∈ E)).card =
      (Finset.univ.filter (fun u : α ↦ u.val ∈ E)).card := by
    refine Finset.card_bij (fun s hs ↦ (⟨s, Finset.mem_powersetCard_univ.mp
        (Finset.mem_filter.mp hs).1⟩ : α)) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Subtype.val h
    · intro u hu
      refine ⟨u.val, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard_univ.mpr u.property, (Finset.mem_filter.mp hu).2⟩, rfl⟩
  rw [hlaw, hcard_eval, hcard_total, hcard_filt, ← hsub_eval]
  exact matrix_bernstein_uniformSubset_norm hNK hid_sub hM X hX_symm hX_sum hX_bdd hV_le ht

end UniformSubsets

/-! ### 3. Concrete Positive and Negative Sharpness Witnesses -/

section Witnesses

private def permFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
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

private lemma l2_opNorm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← PosDef.one.posSemidef.lambdaMax_eq_norm, lambdaMax_one]

/-- Positive `Fin 2` Rademacher/permutation witness (`V = 1`, `intrinsicDim = 2`): verifies that
the classic Matrix Bernstein two-sided prefactor `2 * Fintype.card (Fin 2) = 4` strictly improves
upon the intrinsic-dimension prefactor `4 * V.intrinsicDim = 8` when `V` has full rank. -/
example :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)),
      let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
      let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      let V : Matrix (Fin 2) (Fin 2) ℝ := 1
      IsUniformFintype π μ ∧ V.PosSemidef ∧ V.intrinsicDim = 2 ∧
        2 * (Fintype.card (Fin 2) : ℝ) = 4 ∧ 4 * V.intrinsicDim = 8 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, X (π ω (e i))‖} = 1 ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, X (π ω (e i))‖} ≤
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, X (π ω (e i))‖} <
          2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) ∧
        2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) <
          4 * V.intrinsicDim * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, -1]
  let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hμ_id : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have hπ : IsUniformFintype (permFin2Equiv : Fin 2 → Equiv.Perm (Fin 2)) μ := by
    simpa only [Function.comp_id] using hμ_id.comp_equiv permFin2Equiv
  have _ : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hnormV : ‖V‖ = 1 := l2_opNorm_one_fin2
  have hXsq : ((1 : ℝ) / 2) • ∑ i : Fin 2, (X i) ^ 2 ≤ V := by
    rw [show ∑ i : Fin 2, (X i) ^ 2 = (2 : ℝ) • V by
      rw [Fin.sum_univ_two]
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 + (-1) ^ 2 = (2 : ℝ) • 1
      rw [neg_sq, one_pow, two_smul], smul_smul]
    norm_num
  have hbound := matrix_bernstein_withoutReplacement_norm e hπ zero_le_one X
    (fun i ↦ by fin_cases i <;> [exact isSymm_one; exact isSymm_one.neg])
    (by rw [Fin.sum_univ_two]; change (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-1) = 0; abel)
    (fun i ↦ by
      fin_cases i
      · exact l2_opNorm_one_le
      · change ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1
        rw [norm_neg]
        exact l2_opNorm_one_le)
    (by simpa using hXsq) zero_le_one
  have hprob : μ.real {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, X (permFin2Equiv ω (e i))‖} = 1 := by
    rw [show {ω : Fin 2 | 1 ≤ ‖∑ i : Fin 1, X (permFin2Equiv ω (e i))‖} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hsum : ∑ i : Fin 1, X (permFin2Equiv ω (e i)) = X (permFin2Equiv ω 0) := by simp [e]
      rw [hsum]
      fin_cases ω
      · simp [X, permFin2Equiv]
      · simp [X, permFin2Equiv]]
    exact probReal_univ
  have hexp_gt : 1 < 4 * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
    rw [hnormV]
    have hpow : Real.exp (3 / 8 : ℝ) < 3 :=
      (Real.exp_le_exp.mpr (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_lt
        (Real.exp_one_lt_d9.trans (by norm_num))
    have hinv : 1 / 3 < (Real.exp (3 / 8 : ℝ))⁻¹ := by
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) hpow
    rw [show -(1 ^ 2 / 2) / ((1 : ℝ) + 1 * 1 / 3) = -(3 / 8 : ℝ) by norm_num, Real.exp_neg]
    linarith
  have hlt_int :
      2 * (Fintype.card (Fin 2) : ℝ) * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) <
        4 * V.intrinsicDim * Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := by
    have hidim : V.intrinsicDim = 2 := by simp [V]
    rw [hidim, Fintype.card_fin]
    have hexp_pos : 0 < Real.exp (-(1 ^ 2 / 2) / (‖V‖ + 1 * 1 / 3)) := Real.exp_pos _
    nlinarith
  refine ⟨μ, permFin2Equiv, hπ, PosDef.one.posSemidef, by simp, by norm_num, by simp; norm_num,
    hprob, hbound, ?_, hlt_int⟩
  rw [hprob]
  simpa [V, hnormV, show (2 : ℝ) * 2 = 4 by norm_num] using hexp_gt

/-- Negative sharpness witness on `Fin 0` (`IsEmpty d`) at `t = 0`: every hypothesis of
`matrix_bernstein_lambdaMax` and `matrix_bernstein_norm` except `[Nonempty d]` (or `0 < t`) holds,
yet both LHS probabilities equal `1` while both RHS bounds equal `0`. -/
theorem not_classic_matrix_bernstein_isEmpty_zero_threshold :
    let μ : Measure Unit := Measure.dirac ()
    let Z : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
    let V : Matrix (Fin 0) (Fin 0) ℝ := 0
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, (Z i ω).IsSymm) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 ∧
      (Fintype.card (Fin 0) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} ≤
        (Fintype.card (Fin 0) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) ∧
      μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
      2 * (Fintype.card (Fin 0) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3)) = 0 ∧
      ¬ (μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
        2 * (Fintype.card (Fin 0) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (‖V‖ + 0 * 0 / 3))) := by
  let μ : Measure Unit := Measure.dirac ()
  let Z : Fin 1 → Unit → Matrix (Fin 0) (Fin 0) ℝ := fun _ _ ↦ 0
  let V : Matrix (Fin 0) (Fin 0) ℝ := 0
  have hind : iIndepFun Z μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS1 : S = {0} := by
        ext i
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by
          obtain ⟨j, hj⟩ := hSne
          rwa [hi, ← Fin.eq_zero j]⟩
      subst hS1
      simp
  have hlhs1 : μ.real {ω : Unit | (0 : ℝ) ≤ (∑ i : Fin 1, Z i ω).lambdaMax} = 1 := by
    simp [probReal_univ]
  have hlhs2 : μ.real {ω : Unit | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    simp [probReal_univ]
  refine ⟨inferInstance, hind, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isSymm_zero,
    fun _ _ ↦ by simp, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    by simp, hlhs1, by simp, by rw [hlhs1]; simp, hlhs2, by simp, by rw [hlhs2]; simp⟩

end Witnesses

end Matrix
