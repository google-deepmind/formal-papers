module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGaussCompare
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeLindeberg
public import PaperLib.Probability.RandomMatrixUniversality.EdgeRigidity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Four-Moment Edge Bridge: Poisson Sandwich and Three-Stage Comparison

Under standard Lean axioms, bridge from a bounded real symmetric asymptotic Wigner matrix `H₁` to
its
diagonal-adjusted Gaussian ensemble `gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)`:

1. **Vertical monotonicity and edge `edgeImTrace` expectation bounds (`edgeImTrace_mono_im`,
   `twoPointEnsembleMeasure_edgeImTrace_edge_le`, `gaussEnsembleMeasure_edgeImTrace_edge_le`)**:
   controls `E[edgeImTrace · E N^(-2/3)] ≤ C N^ζ` near the spectral edge `2` via the pure
   averaged strong local semicircle law.
2. **Three-stage smooth-cutoff comparison (`edgeCutoff_H1_to_Hadj`)**: chains
   `edgeCutoff_lindeberg_compare` (`H₁ ↔ H̃`), `edgeCutoff_tilde_gauss_compare`, and
   `edgeCutoff_diagAdj_compare` using `hasHybridStrongLocalLaw_twoPoint_truncGauss` and
   `hasHybridStrongLocalLaw_truncGauss_diagAdj`.
3. **Poisson sandwich CDF transfer (`cdf_H1_to_Hadj`)**: converts smooth-cutoff expectations
   into two-sided edge-CDF inequalities between `H₁` and `H_adj`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open Real (rpow_add rpow_mul rpow_neg rpow_neg_one rpow_natCast rpow_nonneg rpow_one
  rpow_pos_of_pos rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow
  rpow_le_one_of_one_le_of_nonpos rpow_two sqrt_eq_rpow sqrt_le_sqrt sqrt_mul sqrt_nonneg)
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Private Asymptotic, Spectral, Measurability, and Local-Law Helpers -/

section BridgeHelpers

private lemma eventually_mul_rpow_neg_le {C α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-α) ≤ τ := by
  have h1 := ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h1
  exact h1.eventually (Iic_mem_nhds hτ)

private lemma eventually_rpow_mul_exp_neg_le {C a c γ τ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ a * Real.exp (-c * (N : ℝ) ^ γ) ≤ τ := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / γ) c hc).comp
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)).const_mul C
  rw [mul_zero] at h1
  refine ((h1.eventually (Iic_mem_nhds hτ)).and (eventually_ge_atTop 1)).mono
    fun N ⟨hN, hN1⟩ ↦ ?_
  simpa [Function.comp_apply, ← rpow_mul (Nat.cast_pos.mpr hN1).le,
    mul_div_cancel₀ a hγ.ne', mul_assoc] using hN

private lemma im_inv_sub_complex (lam E η : ℝ) :
    (((lam : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im = η / ((E - lam) ^ 2 + η ^ 2) := by
  have hsub : (lam : ℂ) - (⟨E, η⟩ : ℂ) = ⟨lam - E, -η⟩ := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.inv_im, Complex.normSq_apply]; dsimp only; ring

private lemma edgeImTrace_eq_sum_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    edgeImTrace A E η =
      ∑ k : Fin (Fintype.card (Fin N)), η ^ 2 / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2) := by
  have hnot : (⟨E, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by change (⟨E, η⟩ : ℂ).im ≠ 0; exact hη.ne')
  rw [edgeImTrace_def, hA.trace_inv_sub_smul_one hnot, Complex.im_sum, Finset.mul_sum]
  change (∑ j : Fin N, η * (((hA.eigenvalues j : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im) = _
  simp_rw [im_inv_sub_complex, mul_div_assoc', ← sq]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k : Fin (Fintype.card (Fin N)) ↦ η ^ 2 / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2))

private lemma measurable_eigenvalues₀_of_entries {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ ω, (A ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j) (k : Fin (Fintype.card (Fin N))) :
    Measurable fun ω ↦ (hA ω).eigenvalues₀ k := by
  have hA_meas : Measurable A := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hmeas i j
  have hsub : Measurable (fun ω ↦ (⟨A ω, hA ω⟩ :
      {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian})) := hA_meas.subtype_mk
  exact (continuous_apply k).measurable.comp
    ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).measurable.comp hsub)

private lemma measurable_edgeImTrace_of_entries {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ ω, (A ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω ↦ edgeImTrace (A ω) E η := by
  have heq : (fun ω ↦ edgeImTrace (A ω) E η) =
      fun ω ↦ ∑ k : Fin (Fintype.card (Fin N)),
        η ^ 2 / ((E - (hA ω).eigenvalues₀ k) ^ 2 + η ^ 2) :=
    funext fun ω ↦ edgeImTrace_eq_sum_eigenvalues₀ (hA ω) E hη
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.div
      (((measurable_const.sub (measurable_eigenvalues₀_of_entries hA hmeas k)).pow_const 2).add
        measurable_const)

private lemma measurable_edgeResolventInt_of_entries {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ ω, (A ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω ↦ edgeResolventInt (A ω) E₁ E₂ η := by
  have heq : (fun ω ↦ edgeResolventInt (A ω) E₁ E₂ η) =
      fun ω ↦ ∑ k : Fin (Fintype.card (Fin N)), (1 / Real.pi) *
        (Real.arctan ((E₂ - (hA ω).eigenvalues₀ k) / η) -
          Real.arctan ((E₁ - (hA ω).eigenvalues₀ k) / η)) :=
    funext fun ω ↦ edgeResolventInt_eq_sum_arctan (hA ω) E₁ E₂ hη
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ by
    have hm := measurable_eigenvalues₀_of_entries hA hmeas k
    exact measurable_const.mul
      ((Real.continuous_arctan.measurable.comp ((measurable_const.sub hm).div_const η)).sub
        (Real.continuous_arctan.measurable.comp ((measurable_const.sub hm).div_const η)))

private lemma measurable_symmMatrixOfCoords_entry {N : ℕ} (i j : Fin N) :
    Measurable fun x : GoeUpTri N → ℝ ↦ symmMatrixOfCoords x i j :=
  ((continuous_apply j).comp
    ((continuous_apply i).comp (continuous_symmMatrixOfCoords N))).measurable

private lemma eigenvalues₀_symmMatrixOfCoords_eq_realSorted {N : ℕ} (hN : 0 < N)
    (x : GoeUpTri N → ℝ) :
    (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩ =
      realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ := by
  rw [realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_symmRealMatrixOfCoords x),
    ← isHermitian_map_ofReal_eigenvalues₀_eq (isHermitian_symmRealMatrixOfCoords x)]
  congr 1; exact (map_ofReal_symmRealMatrixOfCoords x).symm

private lemma wigner_S_M3_props {N : ℕ} (hN : 1 ≤ N) {c₁ c₂ c₃ M₄ B : ℝ}
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ}
    (hW₁ : IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃)
    (hB₁ : ∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ B)
    (h4₁ : ∀ i j : Fin N,
      ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
    let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
    S.IsSymm ∧ (∀ i, 0 ≤ S i i) ∧ (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) ∧
    (∀ i j, i ≠ j → c₁ / N ≤ S i j) ∧ (∀ i j, S i j ≤ c₂ / N) ∧
    M₃.IsSymm ∧ ∀ i j, |M₃ i j| ≤ ((c₂ + M₄) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, hrow, hlb, hub⟩ :=
    (isAsymptoticWignerMatrix_def H₁ P₁ c₁ c₂ c₃).mp hW₁
  have _ : IsProbabilityMeasure P₁ := hindep.isProbabilityMeasure
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro S M₃
  refine ⟨?_, fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _, hrow, hlb, hub, ?_, ?_⟩
  · ext i j; simp only [Matrix.transpose_apply]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hji : star (H₁ ω j i) = H₁ ω i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hherm ω) i) j
    rw [← norm_star (H₁ ω j i), hji]
  · ext i j; simp only [Matrix.transpose_apply]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hji : star (H₁ ω j i) = H₁ ω i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hherm ω) i) j
    have hre : (H₁ ω j i).re = (H₁ ω i j).re := by
      have := congrArg Complex.re hji; simpa [Complex.star_def] using this
    rw [hre]
  · intro i j
    have h2int : Integrable (fun ω ↦ ‖H₁ ω i j‖ ^ 2) P₁ :=
      Integrable.of_bound ((hmeas i j).norm.pow_const 2).aestronglyMeasurable (B ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB₁ ω i j) 2)
    have h4int : Integrable (fun ω ↦ ‖H₁ ω i j‖ ^ 4) P₁ :=
      Integrable.of_bound ((hmeas i j).norm.pow_const 4).aestronglyMeasurable (B ^ 4)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB₁ ω i j) 4)
    have h3int : Integrable (fun ω ↦ |(H₁ ω i j).re ^ 3|) P₁ :=
      Integrable.of_bound
        (continuous_abs.measurable.comp
          ((Complex.continuous_re.measurable.comp (hmeas i j)).pow_const 3)).aestronglyMeasurable
        (B ^ 3) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans (hB₁ ω i j)) 3)
    have hpt (ω : Ω₁) : |(H₁ ω i j).re ^ 3| ≤
        (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 2 +
          (N : ℝ) ^ ((1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 4) := by
      have hre : |(H₁ ω i j).re| ≤ ‖H₁ ω i j‖ := Complex.abs_re_le_norm _
      have h1 : |(H₁ ω i j).re ^ 3| ≤ ‖H₁ ω i j‖ ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hre 3
      set r : ℝ := ‖H₁ ω i j‖
      set sN : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
      have hsN_sq : sN ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp only [sN]; rw [← rpow_natCast, ← rpow_mul hNp.le]; norm_num
      have hsN_inv_sq : (sN⁻¹) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [inv_pow, hsN_sq, ← rpow_neg hNp.le]; congr 1; ring
      have hsq : 0 ≤ (sN⁻¹ * r - sN * r ^ 2) ^ 2 := sq_nonneg _
      have hmul : sN⁻¹ * sN = 1 := inv_mul_cancel₀ (rpow_pos_of_pos hNp _).ne'
      have h2 : 2 * r ^ 3 ≤ (sN⁻¹) ^ 2 * r ^ 2 + sN ^ 2 * r ^ 4 := by
        have : (sN⁻¹ * r - sN * r ^ 2) ^ 2 =
            (sN⁻¹) ^ 2 * r ^ 2 + sN ^ 2 * r ^ 4 - 2 * (sN⁻¹ * sN) * r ^ 3 := by ring
        rw [hmul, mul_one] at this; linarith
      rw [hsN_sq, hsN_inv_sq] at h2; linarith
    have hint_rhs : Integrable (fun ω ↦ (1 / 2 : ℝ) *
        ((N : ℝ) ^ (-(1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 2 +
          (N : ℝ) ^ ((1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 4)) P₁ :=
      ((h2int.const_mul _).add (h4int.const_mul _)).const_mul _
    calc |M₃ i j|
        ≤ ∫ ω, |(H₁ ω i j).re ^ 3| ∂P₁ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ (H₁ ω i j).re ^ 3)
      _ ≤ ∫ ω, (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 2 +
            (N : ℝ) ^ ((1 : ℝ) / 2) * ‖H₁ ω i j‖ ^ 4) ∂P₁ :=
          integral_mono h3int hint_rhs hpt
      _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2) * S i j +
            (N : ℝ) ^ ((1 : ℝ) / 2) * ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁) := by
          rw [integral_const_mul, integral_add (h2int.const_mul _) (h4int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 2) * (c₂ / (N : ℝ)) +
            (N : ℝ) ^ ((1 : ℝ) / 2) * (M₄ * (N : ℝ) ^ (-(2 : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hub i j) (by positivity))
            (mul_le_mul_of_nonneg_left (h4₁ i j) (by positivity))) (by norm_num)
      _ = ((c₂ + M₄) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
          have ht1 : (N : ℝ) ^ (-(1 : ℝ) / 2) * (c₂ / (N : ℝ)) =
              c₂ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [div_eq_mul_inv c₂ (N : ℝ),
              show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) by rw [rpow_neg_one],
              show (N : ℝ) ^ (-(1 : ℝ) / 2) * (c₂ * (N : ℝ) ^ (-(1 : ℝ))) =
                c₂ * ((N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ))) by ring,
              ← rpow_add hNp]; congr 2; norm_num
          have ht2 : (N : ℝ) ^ ((1 : ℝ) / 2) * (M₄ * (N : ℝ) ^ (-(2 : ℝ))) =
              M₄ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [show (N : ℝ) ^ ((1 : ℝ) / 2) * (M₄ * (N : ℝ) ^ (-(2 : ℝ))) =
                M₄ * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (-(2 : ℝ))) by ring,
              ← rpow_add hNp]; congr 2; norm_num
          rw [ht1, ht2]; ring

private lemma diagAdjVariance_wigner_bounds {N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hS_sym : S.IsSymm) (hS_diag : ∀ i, 0 ≤ S i i)
    (hrow : ∀ i, |∑ j, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j, S i j ≤ c₂ / N) :
    let S_adj := diagAdjVariance S c₂ c₃
    S_adj.IsSymm ∧ (∀ i, 0 ≤ S_adj i i) ∧
    (∀ i, |∑ j, S_adj i j - 1| ≤ (c₃ + 2 * c₂) / N) ∧
    (∀ i j, i ≠ j → c₁ / N ≤ S_adj i j) ∧
    (∀ i j, S_adj i j ≤ (2 * c₃ + 4 * c₂) / N) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro S_adj
  refine ⟨diagAdjVariance_isSymm hS_sym c₂ c₃, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i j ↦ ?_⟩
  · have hd := (abs_diagAdjVariance_sub_le hc₂ hrow i).1
    have h0 : 0 ≤ 2 * c₂ / (N : ℝ) := by positivity
    linarith [hS_diag i]
  · rw [sum_diagAdjVariance_row, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · rw [show S_adj i j = S i j by simp [S_adj, diagAdjVariance_def, hij]]; exact hlb i j hij
  · by_cases hij : i = j
    · subst hij
      have hhi := (abs_le.mp (abs_diagAdjVariance_sub_le hc₂ hrow i).2).2
      have h1 := hub i i
      have h2 : (2 * c₃ + 3 * c₂) / (N : ℝ) + c₂ / (N : ℝ) =
          (2 * c₃ + 4 * c₂) / (N : ℝ) := by ring
      linarith
    · rw [show S_adj i j = S i j by simp [S_adj, diagAdjVariance_def, hij]]
      exact (hub i j).trans (div_le_div_of_nonneg_right (by linarith) hNp.le)

private lemma twoPoint_coord_moments_five {N : ℕ} (hN : 1 ≤ N)
    {S M₃ : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ C₃ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hC₃ : 0 ≤ C₃) (hS_diag : ∀ i, 0 ≤ S i i)
    (hlb : ∀ i j, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j, S i j ≤ c₂ / N)
    (hM₃ : ∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) :
    let μ : GoeUpTri N → Measure ℝ := fun p ↦
      if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
      else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
    let C_sup : ℝ := C₃ / c₁ + Real.sqrt c₂
    (∀ q, IsProbabilityMeasure (μ q)) ∧
    (∀ q, ∀ᵐ t ∂(μ q), |t| ≤ C_sup / Real.sqrt (N : ℝ)) ∧
    (∀ q, ∫ t, t ∂(μ q) = 0) ∧
    (∀ q, ∫ t, t ^ 2 ∂(μ q) = S q.val.1 q.val.2) ∧
    (∀ q, ∫ t, |t| ^ 3 ∂(μ q) ≤ (C_sup * c₂) * (N : ℝ) ^ (-(3 : ℝ) / 2)) ∧
    (∀ q, ∫ t, t ^ 4 ∂(μ q) ≤ (C_sup ^ 2 * c₂) * (N : ℝ) ^ (-(2 : ℝ))) ∧
    (∀ q, ∫ t, |t| ^ 5 ∂(μ q) ≤ (C_sup ^ 3 * c₂) * (N : ℝ) ^ (-(5 : ℝ) / 2)) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNp
  intro μ C_sup
  have hC_nn : 0 ≤ C_sup := by dsimp only [C_sup]; positivity
  have hprob (q : GoeUpTri N) : IsProbabilityMeasure (μ q) := by
    dsimp only [μ]; split_ifs <;> infer_instance
  have hcore (q : GoeUpTri N) :
      (∀ᵐ t ∂(μ q), |t| ≤ C_sup / Real.sqrt (N : ℝ)) ∧
      (∫ t, t ∂(μ q) = 0) ∧ (∫ t, t ^ 2 ∂(μ q) = S q.val.1 q.val.2) := by
    dsimp only [μ]; split_ifs with h
    · have hS0 : 0 ≤ S q.val.1 q.val.2 := h ▸ hS_diag q.val.1
      obtain ⟨h1, h2, _, hsupp⟩ := symmTwoPointMeasure_moments hS0
      refine ⟨hsupp.mono fun t ht ↦ ht.trans ?_, h1, h2⟩
      have hsq : Real.sqrt (S q.val.1 q.val.2) ≤ Real.sqrt c₂ / Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_div hc₂.le]; exact Real.sqrt_le_sqrt (hub q.val.1 q.val.2)
      exact hsq.trans (div_le_div_of_nonneg_right
        (by dsimp only [C_sup]; linarith [div_nonneg hC₃ hc₁.le]) hsN.le)
    · have hSpos : 0 < S q.val.1 q.val.2 := lt_of_lt_of_le (div_pos hc₁ hNp) (hlb q.val.1 q.val.2 h)
      obtain ⟨h1, h2, _, hsupp⟩ := twoPointMatchMeasure_moments (m₃ := M₃ q.val.1 q.val.2) hSpos
      refine ⟨hsupp.mono fun t ht ↦ ht.trans ?_, h1, h2⟩
      have hsq : Real.sqrt (S q.val.1 q.val.2) ≤ Real.sqrt c₂ / Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_div hc₂.le]; exact Real.sqrt_le_sqrt (hub q.val.1 q.val.2)
      have hdiv : |M₃ q.val.1 q.val.2 / S q.val.1 q.val.2| ≤ (C₃ / c₁) / Real.sqrt (N : ℝ) := by
        rw [abs_div, abs_of_pos hSpos]
        calc |M₃ q.val.1 q.val.2| / S q.val.1 q.val.2
            ≤ (C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) / (c₁ / (N : ℝ)) :=
              div_le_div₀ (by positivity) (hM₃ q.val.1 q.val.2)
                (div_pos hc₁ hNp) (hlb q.val.1 q.val.2 h)
          _ = (C₃ / c₁) / Real.sqrt (N : ℝ) := by
              rw [sqrt_eq_rpow, div_div_eq_mul_div, div_eq_mul_inv (C₃ / c₁),
                ← rpow_neg hNp.le, div_eq_mul_inv _ c₁]
              calc C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) * c₁⁻¹
                  = (C₃ / c₁) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ)) := by
                    rw [rpow_one, div_eq_mul_inv]; ring
                _ = (C₃ / c₁) * (N : ℝ) ^ (-((1 : ℝ) / 2)) := by
                    rw [← rpow_add hNp]; congr 2; norm_num
      have hsum : (C₃ / c₁) / Real.sqrt (N : ℝ) + Real.sqrt c₂ / Real.sqrt (N : ℝ) =
          C_sup / Real.sqrt (N : ℝ) := by dsimp only [C_sup]; ring
      linarith
  have hmom_k (q : GoeUpTri N) (k : ℕ) :
      ∫ t, |t| ^ (k + 2) ∂(μ q) ≤
        (C_sup ^ k * c₂) * (N : ℝ) ^ (-((k : ℝ) + 2) / 2) := by
    have _ : IsProbabilityMeasure (μ q) := hprob q
    set R : ℝ := C_sup / Real.sqrt (N : ℝ)
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    have hsupp := (hcore q).1
    have hint_k : Integrable (fun t : ℝ ↦ |t| ^ (k + 2)) (μ q) :=
      Integrable.of_bound
        (continuous_abs.measurable.pow_const (k + 2)).aestronglyMeasurable (R ^ (k + 2))
        (hsupp.mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg t) ht (k + 2))
    have hint_2 : Integrable (fun t : ℝ ↦ R ^ k * t ^ 2) (μ q) :=
      (Integrable.of_bound
        ((measurable_id.pow_const 2 : Measurable fun t : ℝ ↦ t ^ 2)).aestronglyMeasurable
        (R ^ 2) (hsupp.mono fun t ht ↦ by
          dsimp only [id]
          rw [Real.norm_of_nonneg (sq_nonneg t), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg t) ht 2)).const_mul (R ^ k)
    have hle : ∫ t, |t| ^ (k + 2) ∂(μ q) ≤ ∫ t, R ^ k * t ^ 2 ∂(μ q) :=
      integral_mono_ae hint_k hint_2 (hsupp.mono fun t ht ↦ by
        dsimp only; rw [pow_add, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht k) (sq_nonneg t))
    rw [integral_const_mul, (hcore q).2.2] at hle
    calc ∫ t, |t| ^ (k + 2) ∂(μ q)
        ≤ R ^ k * S q.val.1 q.val.2 := hle
      _ ≤ R ^ k * (c₂ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hub q.val.1 q.val.2) (by positivity)
      _ = (C_sup ^ k * c₂) * (N : ℝ) ^ (-((k : ℝ) + 2) / 2) := by
          have hRk : R ^ k = C_sup ^ k * (N : ℝ) ^ (-((k : ℝ) / 2)) := by
            dsimp only [R]
            rw [div_pow, sqrt_eq_rpow, ← rpow_natCast ((N : ℝ) ^ _) k, ← rpow_mul hNp.le,
              div_eq_mul_inv (C_sup ^ k), ← rpow_neg hNp.le]
            congr 2; ring
          have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (rpow_neg_one (N : ℝ)).symm
          rw [hRk, div_eq_mul_inv c₂ (N : ℝ), hNinv,
            show C_sup ^ k * (N : ℝ) ^ (-((k : ℝ) / 2)) * (c₂ * (N : ℝ) ^ (-(1 : ℝ))) =
              (C_sup ^ k * c₂) * ((N : ℝ) ^ (-((k : ℝ) / 2)) * (N : ℝ) ^ (-(1 : ℝ))) by
                ring,
            ← rpow_add hNp]
          congr 2; ring
  refine ⟨hprob, fun q ↦ (hcore q).1, fun q ↦ (hcore q).2.1, fun q ↦ (hcore q).2.2,
    fun q ↦ (hmom_k q 1).trans_eq (by rw [pow_one]; congr 2; push_cast; ring),
    fun q ↦ ?_,
    fun q ↦ (hmom_k q 3).trans_eq (by congr 2; push_cast; ring)⟩
  have h4 : ∫ t, |t| ^ (2 + 2) ∂(μ q) ≤ (C_sup ^ 2 * c₂) * (N : ℝ) ^ (-(2 : ℝ)) :=
    (hmom_k q 2).trans_eq (by congr 2; norm_num)
  have heq : (fun t : ℝ ↦ t ^ 4) = fun t ↦ |t| ^ (2 + 2) := funext fun t ↦ by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |t| ^ (2 + 2) := by ring
  simpa only [heq] using h4

private def clampedSymmMat {N : ℕ} (B : ℝ) (x : GoeUpTri N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  symmMatrixOfCoords fun p ↦ max (-B) (min B (x p))

private lemma norm_clampedSymmMat_le {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (x : GoeUpTri N → ℝ)
    (i j : Fin N) : ‖clampedSymmMat B x i j‖ ≤ B := by
  have hcl (t : ℝ) : |max (-B) (min B t)| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  dsimp only [clampedSymmMat]; rcases le_or_gt i j with h | h
  · rw [symmMatrixOfCoords_apply_of_le _ h, Complex.norm_real, Real.norm_eq_abs]; exact hcl _
  · rw [symmMatrixOfCoords_apply_of_gt _ h, Complex.norm_real, Real.norm_eq_abs]; exact hcl _

private lemma ae_clampedSymmMat_eq {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ} (hB : ∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) :
    ∀ᵐ x ∂(Measure.pi ν), clampedSymmMat B x = symmMatrixOfCoords x := by
  have hall : ∀ᵐ x ∂(Measure.pi ν), ∀ p : GoeUpTri N, |x p| ≤ B :=
    ae_all_iff.mpr fun p ↦ (measurePreserving_eval ν p).quasiMeasurePreserving.ae (hB p)
  filter_upwards [hall] with x hx
  dsimp only [clampedSymmMat]; congr 1; funext p
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hx p)
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma isAsymptoticWignerMatrix_clampedSymmMat {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Matrix (Fin N) (Fin N) ℝ) {c₁ c₂ c₃ B : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB0 : 0 ≤ B)
    (hS_sym : S.IsSymm) (hrow : ∀ i, |∑ j, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j, S i j ≤ c₂ / N)
    (hB : ∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) (hmean : ∀ p, ∫ t, t ∂(ν p) = 0)
    (hvar : ∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) :
    IsAsymptoticWignerMatrix (clampedSymmMat (N := N) B) (Measure.pi ν) c₁ c₂ c₃ ∧
      IsRealSymmetricEnsemble (clampedSymmMat (N := N) B) := by
  have hae := ae_clampedSymmMat_eq ν hB
  have hcl_m : Measurable (fun t : ℝ ↦ max (-B) (min B t)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hmeas_entry (i j : Fin N) : Measurable (fun x ↦ clampedSymmMat B x i j) := by
    dsimp only [clampedSymmMat]; rcases le_or_gt i j with h | h
    · simp_rw [symmMatrixOfCoords_apply_of_le _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_m.comp (measurable_pi_apply _))
    · simp_rw [symmMatrixOfCoords_apply_of_gt _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_m.comp (measurable_pi_apply _))
  have hcoord_mom (p : GoeUpTri N) :
      (∫ x, symmMatrixOfCoords x p.val.1 p.val.2 ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖symmMatrixOfCoords x p.val.1 p.val.2‖ ^ 2 ∂(Measure.pi ν) = S p.val.1 p.val.2) := by
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x p) (ν p) (Measure.pi ν) :=
      ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval ν p).map_eq⟩
    refine ⟨?_, ?_⟩
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property]
      have hint : Integrable (id : ℝ → ℝ) (ν p) :=
        Integrable.of_bound aestronglyMeasurable_id B
          (by filter_upwards [hB p] with t ht; simpa [Real.norm_eq_abs] using ht)
      change ∫ x, (Complex.ofReal ∘ fun x : GoeUpTri N → ℝ ↦ x p) x ∂(Measure.pi ν) = 0
      rw [hlaw.integral_comp Complex.continuous_ofReal.aestronglyMeasurable]
      simpa [hmean p] using Complex.ofRealCLM.integral_comp_comm hint
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      exact (hlaw.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable).trans (hvar p)
  have hentry_mom (i j : Fin N) : (∫ x, clampedSymmMat B x i j ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖clampedSymmMat B x i j‖ ^ 2 ∂(Measure.pi ν) = S i j) := by
    have h1 : ∫ x, clampedSymmMat B x i j ∂(Measure.pi ν) =
        ∫ x, symmMatrixOfCoords x i j ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    have h2 : ∫ x, ‖clampedSymmMat B x i j‖ ^ 2 ∂(Measure.pi ν) =
        ∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    rw [h1, h2]; rcases le_or_gt i j with h | h
    · exact hcoord_mom ⟨(i, j), h⟩
    · have hc := hcoord_mom ⟨(j, i), h.le⟩
      simp_rw [show ∀ x, symmMatrixOfCoords x i j = symmMatrixOfCoords x j i from fun x ↦ by
        rw [symmMatrixOfCoords_apply_of_gt _ h, symmMatrixOfCoords_apply_of_le _ h.le]]
      exact ⟨hc.1, hc.2.trans (hS_sym.apply i j)⟩
  refine ⟨?_, (isRealSymmetricEnsemble_def _).mpr fun x i j ↦ (isRealSymmetricEnsemble_def _).mp
    (isRealSymmetricEnsemble_symmMatrixOfCoords N) (fun p ↦ max (-B) (min B (x p))) i j⟩
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨hc₁, hc₁₂, hc₃, fun x ↦ symmMatrixOfCoords_isHermitian _, hmeas_entry, ?_,
    fun i j ↦ MemLp.of_bound (hmeas_entry i j).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ norm_clampedSymmMat_le hB0 x i j),
    fun i j ↦ (hentry_mom i j).1, fun i ↦ by simp_rw [(hentry_mom i _).2]; exact hrow i,
    fun i j hij ↦ by rw [(hentry_mom i j).2]; exact hlb i j hij,
    fun i j ↦ by rw [(hentry_mom i j).2]; exact hub i j⟩
  have hpi := iIndepFun_pi (μ := ν) (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  convert hpi.comp (fun _ : GoeUpTri N ↦ fun t : ℝ ↦ ((max (-B) (min B t) : ℝ) : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hcl_m) using 2 with p
  ext x; exact symmMatrixOfCoords_apply_of_le _ p.property

private lemma edgeImTrace_integral_le_of_pure_avg {N : ℕ} (hN : 1 ≤ N)
    {P : Measure (GoeUpTri N → ℝ)} [IsProbabilityMeasure P] {K_E ζ : ℝ}
    (hK : 1 ≤ K_E) (hζ : 0 < ζ) (hKN : K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1)
    (hbad : P.real {x | ∃ z : ℂ, |z.re| ≤ 3 ∧
      (N : ℝ) ^ (-1 + (1 : ℝ) / 3) ≤ z.im ∧ z.im ≤ 1 ∧
      (N : ℝ) ^ ζ / ((N : ℝ) * z.im) <
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z‖} ≤ (N : ℝ) ^ (-(2 : ℝ)))
    {E : ℝ} (hE : |E - 2| ≤ K_E * (N : ℝ) ^ (-(2 : ℝ) / 3)) :
    ∫ x, edgeImTrace (symmMatrixOfCoords x) E ((N : ℝ) ^ (-(2 : ℝ) / 3)) ∂P ≤
      (2 * Real.sqrt (K_E + 1) + 2) * (N : ℝ) ^ ζ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hη₁_pos : 0 < η₁ := rpow_pos_of_pos hNp _
  have hη₁_le1 : η₁ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hNη₁ : (N : ℝ) * η₁ = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (N : ℝ) * η₁
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by rw [rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) := by rw [← rpow_add hNp]; congr 1; norm_num
  have hE3 : |E| ≤ 3 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hE.trans hKN)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hIm_msc : (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im ≤
      2 * Real.sqrt (K_E + 1) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h1 := im_resolventTransform_semicircleReal_le_two_sqrt_add (by positivity) hKN hE
      hη₁_pos hη₁_le1
    have h2 : K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) + η₁ =
        (K_E + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by dsimp only [η₁]; ring
    rw [h2, sqrt_mul (by linarith), sqrt_eq_rpow ((N : ℝ) ^ _), ← rpow_mul hNp.le,
      show -(2 : ℝ) / 3 * (1 / 2) = -(1 : ℝ) / 3 by norm_num] at h1
    linarith
  set R : ℝ := (2 * Real.sqrt (K_E + 1) + 1) * (N : ℝ) ^ ζ
  have hGood_compl : P.real {x | edgeImTrace (symmMatrixOfCoords x) E η₁ ≤ R}ᶜ ≤
      (N : ℝ) ^ (-(2 : ℝ)) := by
    refine (measureReal_mono fun x hx ↦ ?_).trans hbad
    by_contra hnot
    have hle : ‖((N : ℂ)⁻¹ *
          ∑ i : Fin N, (symmMatrixOfCoords x - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)‖ ≤
        (N : ℝ) ^ ζ / ((N : ℝ) * η₁) :=
      not_lt.mp fun hgt ↦ hnot ⟨(⟨E, η₁⟩ : ℂ), hE3,
        le_of_eq (by dsimp only [η₁]; congr 1; norm_num), hη₁_le1, hgt⟩
    have him_diff : (((N : ℂ)⁻¹ * ∑ i : Fin N,
        (symmMatrixOfCoords x - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im) -
        (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im ≤
        (N : ℝ) ^ ζ / ((N : ℝ) * η₁) := by
      rw [← Complex.sub_im]
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hle
    have hedge_eq : edgeImTrace (symmMatrixOfCoords x) E η₁ =
        ((N : ℝ) * η₁) * (((N : ℂ)⁻¹ * ∑ i : Fin N,
          (symmMatrixOfCoords x - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im) := by
      have hcast : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [edgeImTrace_def, Matrix.trace, hcast, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum, Complex.im_sum]
      simp only [Matrix.diag_apply]
      field_simp [hNp.ne']
    have hprod_msc : ((N : ℝ) * η₁) *
        (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im ≤
        2 * Real.sqrt (K_E + 1) := by
      calc ((N : ℝ) * η₁) * (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im
          ≤ (N : ℝ) ^ ((1 : ℝ) / 3) *
              (2 * Real.sqrt (K_E + 1) * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by
            rw [hNη₁]; exact mul_le_mul_of_nonneg_left hIm_msc (by positivity)
        _ = 2 * Real.sqrt (K_E + 1) *
              ((N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
        _ = 2 * Real.sqrt (K_E + 1) := by
            rw [← rpow_add hNp,
              show (1 : ℝ) / 3 + -(1 : ℝ) / 3 = 0 by norm_num, Real.rpow_zero, mul_one]
    have hmul_le := mul_le_mul_of_nonneg_left him_diff (mul_nonneg hNp.le hη₁_pos.le)
    rw [mul_sub, mul_div_cancel₀ _ (mul_pos hNp hη₁_pos).ne', ← hedge_eq] at hmul_le
    have hNζ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ζ := one_le_rpow hN1 hζ.le
    exact hx (show edgeImTrace (symmMatrixOfCoords x) E η₁ ≤ R by
      dsimp only [R]; nlinarith [Real.sqrt_nonneg (K_E + 1)])
  have hmom := edgeImTrace_moment_le_of_good_event (P := P) (p := 1)
    symmMatrixOfCoords_isHermitian hη₁_pos (by dsimp only [R]; positivity)
    (measurable_edgeImTrace_of_entries symmMatrixOfCoords_isHermitian
      measurable_symmMatrixOfCoords_entry E hη₁_pos).aestronglyMeasurable
    (measurableSet_le (measurable_edgeImTrace_of_entries symmMatrixOfCoords_isHermitian
      measurable_symmMatrixOfCoords_entry E hη₁_pos) measurable_const)
    (fun _ hx ↦ hx) hGood_compl
  simp only [pow_one] at hmom
  have hbad_le : (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ ζ := by
    calc (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ))
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := by rw [rpow_one]
      _ = (N : ℝ) ^ (-(1 : ℝ)) := by rw [← rpow_add hNp]; congr 1; norm_num
      _ ≤ (N : ℝ) ^ ζ := rpow_le_rpow_of_exponent_le hN1 (by linarith)
  dsimp only [R] at hmom; linarith

private lemma poisson_lower_of_no_outliers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ω, (A ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    {E₁ E₂ η l₁ : ℝ} (hη : 0 < η) (h4η : 4 * η ≤ l₁) :
    ∫ ω, twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η) ∂P ≤
      P.real {ω | (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁} +
      P.real {ω | E₂ - l₁ < (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩} := by
  have hlam_m := measurable_eigenvalues₀_of_entries hA hmeas ⟨0, by simp [hN]⟩
  set S₁ : Set Ω := {ω | (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁}
  set S₂ : Set Ω := {ω | E₂ - l₁ < (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩}
  have hS₁ : MeasurableSet S₁ := measurableSet_le hlam_m measurable_const
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_const hlam_m
  have hf_int : Integrable (fun ω ↦ twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η)) P :=
    Integrable.of_bound
      (tw_cd_edgeCut₁.continuous.measurable.comp
        (measurable_edgeResolventInt_of_entries hA hmeas E₁ E₂ hη)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        have hb := edgeCutoff_bounds (edgeResolventInt (A ω) E₁ E₂ η)
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have hi₁ : Integrable (S₁.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS₁
  have hi₂ : Integrable (S₂.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS₂
  have hle : ∫ ω, twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η) ∂P ≤
      ∫ ω, (S₁.indicator (1 : Ω → ℝ) ω + S₂.indicator (1 : Ω → ℝ) ω) ∂P :=
    integral_mono hf_int (hi₁.add hi₂) fun ω ↦ by
      simpa [Set.indicator, S₁, S₂, Set.mem_ofPred_eq] using
        edgeCutoff_edgeResolventInt_le_indicator_add hN (hA ω) hη h4η
  rwa [integral_add hi₁ hi₂, integral_indicator_one hS₁, integral_indicator_one hS₂] at hle

private lemma edgeCutoff_scale_bounds {N : ℕ} (hN : 1 ≤ N) {γ_B ζ γ₂ γ_η : ℝ}
    (hγB0 : 0 < γ_B) (hζ0 : 0 < ζ) (hγ₂0 : 0 < γ₂) (hγη0 : 0 < γ_η)
    (hB_exp : -(1 : ℝ) / 2 + γ_B ≤ -(1 : ℝ) / 3) (h5 : 5 * (N : ℝ) ^ (-ζ) ≤ 1) :
    let B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B)
    let κ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)
    let η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
    let δ₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2)
    let Ψ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * ζ + γ₂ / 2 + γ_η)
    (N : ℝ) ^ ζ * (Real.sqrt (2 * Real.sqrt (κ + η₁) / ((N : ℝ) * η₁)) +
        ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ ∧
      3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  intro B κ η₁ η₂ δ₁ Ψ
  have h5_le : (5 : ℝ) ≤ (N : ℝ) ^ ζ := by
    have hmul := mul_le_mul_of_nonneg_right h5 (rpow_nonneg hNp.le ζ)
    rw [mul_assoc, ← rpow_add hNp, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
  have hsqrt_κ : 2 * Real.sqrt (κ + η₁) ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) := by
    have hη_le_κ : η₁ ≤ κ := rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h1 : Real.sqrt (κ + η₁) ≤ Real.sqrt (2 * κ) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : Real.sqrt κ = (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) := by
      dsimp only [κ]; rw [sqrt_eq_rpow, ← rpow_mul hNp.le]; congr 1; ring
    rw [sqrt_mul zero_le_two, h3] at h1
    nlinarith [rpow_nonneg hNp.le (-(1 : ℝ) / 3 + γ₂ / 2)]
  have hNη₁ : (N : ℝ) * η₁ = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (N : ℝ) * η₁
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3) := by rw [rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) := by rw [← rpow_add hNp]; congr 1; norm_num
  constructor
  · have ht1 : Real.sqrt (2 * Real.sqrt (κ + η₁) / ((N : ℝ) * η₁)) ≤
        2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) := by
      have hdiv : 2 * Real.sqrt (κ + η₁) / ((N : ℝ) * η₁) ≤
          4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂ / 2) := by
        rw [hNη₁, div_eq_mul_inv, ← rpow_neg hNp.le]
        calc 2 * Real.sqrt (κ + η₁) * (N : ℝ) ^ (-((1 : ℝ) / 3))
            ≤ (4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2)) * (N : ℝ) ^ (-((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right hsqrt_κ (by positivity)
          _ = 4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂ / 2) := by
              rw [mul_assoc, ← rpow_add hNp]; congr 2; ring
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc Real.sqrt (2 * Real.sqrt (κ + η₁) / ((N : ℝ) * η₁))
          ≤ Real.sqrt (4 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂ / 2)) := Real.sqrt_le_sqrt hdiv
        _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 4) := by
            rw [sqrt_mul (by norm_num), hsq4,
              sqrt_eq_rpow ((N : ℝ) ^ _), ← rpow_mul hNp.le]; congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN1 (by linarith)) zero_le_two
    have ht2 : ((N : ℝ) * η₁)⁻¹ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) := by
      rw [hNη₁, ← rpow_neg hNp.le]; exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have ht3 : B ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2) :=
      rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (N : ℝ) ^ ζ * (Real.sqrt (2 * Real.sqrt (κ + η₁) / ((N : ℝ) * η₁)) +
            ((N : ℝ) * η₁)⁻¹ + B)
        ≤ (N : ℝ) ^ ζ * (4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ζ + γ₂ / 2) := by
          rw [show (N : ℝ) ^ ζ * (4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2)) =
              4 * ((N : ℝ) ^ ζ * (N : ℝ) ^ (-(1 : ℝ) / 3 + γ₂ / 2)) by ring,
            ← rpow_add hNp]
          congr 2; ring
      _ ≤ (N : ℝ) ^ ζ * (N : ℝ) ^ (-(1 : ℝ) / 3 + ζ + γ₂ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ₁ := by dsimp only [δ₁]; rw [← rpow_add hNp]; congr 1; ring
  · have hη_rat : η₁ / η₂ = (N : ℝ) ^ γ_η := by
      dsimp only [η₁, η₂]; rw [div_eq_mul_inv, ← rpow_neg hNp.le, ← rpow_add hNp]
      congr 1; ring
    have hsqrt_le : 2 * Real.sqrt (κ + η₁) ≤ 4 * δ₁ :=
      hsqrt_κ.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by norm_num))
    have hB_le : B ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η) :=
      rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hterm1 : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) ≤
        15 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η) := by
      rw [hη_rat]
      calc 3 * (N : ℝ) ^ γ_η * (2 * Real.sqrt (κ + η₁) + δ₁)
          ≤ 3 * (N : ℝ) ^ γ_η * (5 * δ₁) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 15 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η) := by
            dsimp only [δ₁]
            rw [show 3 * (N : ℝ) ^ γ_η *
                  (5 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2)) =
                15 * ((N : ℝ) ^ γ_η * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2)) by ring,
              ← rpow_add hNp]; congr 2; ring
    calc 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B
        ≤ 65 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η) := by linarith
      _ = 13 * (5 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η)) := by ring
      _ ≤ 13 * ((N : ℝ) ^ ζ * (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * ζ + γ₂ / 2 + γ_η)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h5_le (by positivity)) (by norm_num)
      _ = 13 * Ψ := by dsimp only [Ψ]; rw [← rpow_add hNp]; congr 2; ring

private lemma scaled_eig_le_iff {N : ℕ} (hN : 0 < N) (lam w : ℝ) :
    (N : ℝ) ^ ((2 : ℝ) / 3) * (lam - 2) ≤ w ↔
      lam ≤ 2 + w * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := rpow_pos_of_pos hNp _
  have hinv : ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← rpow_neg hNp.le]; congr 1; ring
  constructor <;> intro h
  · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hinv, mul_comm] at h1; linarith
  · have h1 : lam - 2 ≤ w * (N : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [← hinv, show (N : ℝ) ^ ((2 : ℝ) / 3) * (w * ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) = w by
      field_simp [hpos.ne']] at h2
    exact h2

end BridgeHelpers

/-! ### 1. Vertical Monotonicity and Local-Law Edge `edgeImTrace` Bounds -/

/-- **Vertical monotonicity of `edgeImTrace`**: for Hermitian `A` and `0 < l₁ ≤ η₁`,
`edgeImTrace A E l₁ ≤ edgeImTrace A E η₁`. -/
theorem edgeImTrace_mono_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (E : ℝ) {l₁ η₁ : ℝ} (hl₁ : 0 < l₁) (hle : l₁ ≤ η₁) :
    edgeImTrace A E l₁ ≤ edgeImTrace A E η₁ := by
  have hη₁ : 0 < η₁ := hl₁.trans_le hle
  rw [edgeImTrace_eq_sum_eigenvalues₀ hA E hl₁, edgeImTrace_eq_sum_eigenvalues₀ hA E hη₁]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : l₁ ^ 2 ≤ η₁ ^ 2 := pow_le_pow_left₀ hl₁.le hle 2
  nlinarith [sq_nonneg (E - hA.eigenvalues₀ k)]

/-- **Edge `edgeImTrace` expectation bound for `twoPointEnsembleMeasure`**: for `|E - 2| ≤
K_E N^(-2/3)` and `η₁ = N^(-2/3)`, `E[edgeImTrace · E η₁] ≤ (2 √(K_E + 1) + 2) N^ζ`. -/
theorem twoPointEnsembleMeasure_edgeImTrace_edge_le {c₁ c₂ c₃ C₃ K_E ζ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃)
    (hK : 1 ≤ K_E) (hζ : 0 < ζ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S M₃ : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        ∀ E : ℝ, |E - 2| ≤ K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) →
          ∫ x, edgeImTrace (symmMatrixOfCoords x) E ((N : ℝ) ^ (-(2 : ℝ) / 3))
              ∂twoPointEnsembleMeasure S M₃ ≤
            (2 * Real.sqrt (K_E + 1) + 2) * (N : ℝ) ^ ζ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set C_sup : ℝ := C₃ / c₁ + Real.sqrt c₂
  have hB₀ : 0 < C_sup + 1 := by dsimp only [C_sup]; positivity
  obtain ⟨N_sll, hSLL⟩ := strong_local_semicircle_law_bounded_pure_avg hc₁ hc₁₂ hc₃
    (γ_B := 0) (B₀ := C_sup + 1) (E₀ := 3) (η₀ := 1) (ε := 1 / 3) (ζ := ζ) (D := 2)
    le_rfl (by norm_num) (by linarith) hB₀ (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_mul_rpow_neg_le (C := K_E) (α := 2 / 3) (τ := 1) (by norm_num) zero_lt_one)
  refine ⟨max 1 (max N_sll N_ev), le_max_left _ _, ?_⟩
  intro N hN S M₃ h1 h2 h3 h4 h5 hM₃ E hE
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hKN : K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 := by
    have h0 := hN_ev N ((le_max_right _ _).trans ((le_max_right 1 _).trans hN))
    rwa [show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring] at h0
  let ν : GoeUpTri N → Measure ℝ := fun p ↦
    if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
    else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
  obtain ⟨hprob, hsupp, hmean, hvar, _, _, _⟩ :=
    twoPoint_coord_moments_five hN1 hc₁ hc₁₂ hC₃ h2 h4 h5 hM₃
  set B : ℝ := C_sup / Real.sqrt (N : ℝ)
  have hB0 : 0 ≤ B := by dsimp only [B, C_sup]; positivity
  have hBle : B ≤ (C_sup + 1) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 0) := by
    dsimp only [B]; rw [add_zero, sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hNp.le, ← neg_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hW_cl, hr_cl⟩ := isAsymptoticWignerMatrix_clampedSymmMat
    ν S hc₁ hc₁₂ hc₃ hB0 h1 h3 h4 h5 hsupp hmean hvar
  have hae := ae_clampedSymmMat_eq ν hsupp
  have hbad : (twoPointEnsembleMeasure S M₃).real
      {x | ∃ z : ℂ, |z.re| ≤ 3 ∧
        (N : ℝ) ^ (-1 + (1 : ℝ) / 3) ≤ z.im ∧ z.im ≤ 1 ∧
        (N : ℝ) ^ ζ / ((N : ℝ) * z.im) <
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
            resolventTransform (semicircleReal 0 1) z‖} ≤ (N : ℝ) ^ (-(2 : ℝ)) := by
    rw [twoPointEnsembleMeasure_def]
    exact (measureReal_congr (by filter_upwards [hae] with x hx; simp only [hx])).trans_le
      (hSLL ((le_max_left _ _).trans ((le_max_right 1 _).trans hN)) hW_cl hr_cl hBle
        (norm_clampedSymmMat_le hB0))
  exact edgeImTrace_integral_le_of_pure_avg hN1 hK hζ hKN hbad hE

/-- **Edge `edgeImTrace` expectation bound for `gaussEnsembleMeasure`**: for `|E - 2| ≤
K_E N^(-2/3)` and `η₁ = N^(-2/3)`, `E[edgeImTrace · E η₁] ≤ (2 √(K_E + 1) + 2) N^ζ`. -/
theorem gaussEnsembleMeasure_edgeImTrace_edge_le {c₁ c₂ c₃ K_E ζ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hK : 1 ≤ K_E)
    (hζ : 0 < ζ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        ∀ E : ℝ, |E - 2| ≤ K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) →
          ∫ x, edgeImTrace (symmMatrixOfCoords x) E ((N : ℝ) ^ (-(2 : ℝ) / 3))
              ∂gaussEnsembleMeasure S ≤
            (2 * Real.sqrt (K_E + 1) + 2) * (N : ℝ) ^ ζ := by
  obtain ⟨N_sll, hN_sll1, hSLL⟩ := strong_local_semicircle_law_gaussEnsemble_pure_avg
    hc₁ hc₁₂ hc₃ (E₀ := 3) (η₀ := 1) (ε := 1 / 3) (ζ := ζ) (D := 2)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) hζ (by norm_num)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_mul_rpow_neg_le (C := K_E) (α := 2 / 3) (τ := 1) (by norm_num) zero_lt_one)
  refine ⟨max N_sll N_ev, hN_sll1.trans (le_max_left _ _), ?_⟩
  intro N hN S h1 h2 h3 h4 h5 E hE
  have hN1 : 1 ≤ N := hN_sll1.trans ((le_max_left N_sll N_ev).trans hN)
  have hKN : K_E * (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 := by
    have h0 := hN_ev N ((le_max_right N_sll N_ev).trans hN)
    rwa [show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring] at h0
  exact edgeImTrace_integral_le_of_pure_avg hN1 hK hζ hKN
    (hSLL ((le_max_left N_sll N_ev).trans hN) h1 h2 h3 h4 h5) hE

/-! ### 2. Three-Stage Smooth-Cutoff Comparison (`H₁ ↔ H̃ ↔ H^G ↔ H_adj`) -/

private lemma eventually_edgeCutoff_base {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀_ub : δ₀ ≤ 1 / 4800) :
    let γ_B : ℝ := δ₀ / 4
    let γ₂ : ℝ := 11 * δ₀
    let γ_η : ℝ := 20 * δ₀
    ∀ᶠ N : ℕ in atTop,
      50 * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ 1 / 2 ∧
      (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) ≤ 1 / 2 ∧
      13 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η) ≤ 1 / 2 ∧
      5 * (N : ℝ) ^ (-δ₀) ≤ 1 := by
  intro γ_B γ₂ γ_η
  have h2 := eventually_mul_rpow_neg_le (C := 50) (α := 1 / 2 - γ_B) (τ := 1 / 2)
    (by dsimp only [γ_B]; linarith) (by norm_num)
  have h3 := eventually_mul_rpow_neg_le (C := 1) (α := 2 / 3 - γ₂) (τ := 1 / 2)
    (by dsimp only [γ₂]; linarith) (by norm_num)
  have h4 := eventually_mul_rpow_neg_le (C := 13) (α := 1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η))
    (τ := 1 / 2) (by dsimp only [γ₂, γ_η]; linarith) (by norm_num)
  have h5 := eventually_mul_rpow_neg_le (C := 5) (α := δ₀) (τ := 1) hδ₀0 zero_lt_one
  filter_upwards [h2, h3, h4, h5] with N a2 a3 a4 a5
  exact ⟨by rwa [show -(1 / 2 - γ_B) = -(1 : ℝ) / 2 + γ_B by ring] at a2,
    by rwa [one_mul, show -(2 / 3 - γ₂) = -(2 : ℝ) / 3 + γ₂ by ring] at a3,
    by rwa [show -(1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η)) =
      -(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η by ring] at a4, a5⟩

private lemma edgeCutoff_twoPoint_to_gauss {c₁ c₂ c₃ C₃ δ₀ τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃)
    (hδ₀0 : 0 < δ₀) (hδ₀_ub : δ₀ ≤ 1 / 4800) (hτ : 0 < τ) :
    let γ₂ : ℝ := 11 * δ₀
    let γ_η : ℝ := 20 * δ₀
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S M₃ : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        ∀ E₁ E₂ : ℝ, |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          |E₂ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
          |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂twoPointEnsembleMeasure S M₃ -
            ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂gaussEnsembleMeasure S| ≤ τ := by
  intro γ₂ γ_η
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set γ_B : ℝ := δ₀ / 4
  have hγB0 : 0 < γ_B := by dsimp only [γ_B]; positivity
  set C_sup : ℝ := C₃ / c₁ + Real.sqrt c₂
  have hCsup_nn : 0 ≤ C_sup := by dsimp only [C_sup]; positivity
  set m₃_c : ℝ := C_sup * c₂; set m₄_c : ℝ := C_sup ^ 2 * c₂; set m₅_c : ℝ := C_sup ^ 3 * c₂
  obtain ⟨C_g, _, hCmpG⟩ := edgeCutoff_tilde_gauss_compare
  obtain ⟨N_h1, hNh1_1, hHyb1⟩ := hasHybridStrongLocalLaw_twoPoint_truncGauss (c₁ := c₁)
    (c₂ := c₂) (c₃ := c₃) (C₃ := C₃) (γ_B := γ_B) (φ := 1 / 2 - γ_B) (B_lo := 1)
    (B_hi := 1) (ε := 1 / 3) (ζ := δ₀) (D := 10) hc₁ hc₁₂ hc₃ hC₃ hγB0
    (by dsimp only [γ_B]; linarith) (by dsimp only [γ_B]; linarith) zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hδ₀0 (by norm_num)
  set K_g : ℝ := C_g * (c₂ + c₃ + m₃_c + m₄_c + m₅_c + 1) ^ 5
  set c_e1 : ℝ := 1 / (4 * c₂)
  have hce1 : 0 < c_e1 := by dsimp only [c_e1]; positivity
  have h2γB : 0 < 2 * γ_B := by positivity
  have hτ5 : 0 < τ / 5 := by positivity
  have hev_b : ∀ᶠ N : ℕ in atTop,
      C_sup * (N : ℝ) ^ (-γ_B) ≤ 1 ∧
      K_g * (N : ℝ) ^ (-(1 : ℝ) / 6 + 6 * δ₀ + γ₂ + 2 * γ_η) ≤ τ / 5 ∧
      K_g * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η) ≤ τ / 5 ∧
      K_g * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ τ / 5 ∧
      K_g * (N : ℝ) ^ (-(37 : ℝ) / 6 + 5 * γ_η) ≤ τ / 5 ∧
      K_g * (N : ℝ) ^ ((10 : ℝ) / 3 + 2 * γ_η) *
        Real.exp (-c_e1 * (N : ℝ) ^ (2 * γ_B)) ≤ τ / 5 ∧
      4 * (N : ℝ) ^ (1 : ℝ) * Real.exp (-c_e1 * (N : ℝ) ^ (2 * γ_B)) ≤ 1 := by
    have h0 := eventually_mul_rpow_neg_le (C := C_sup) (α := γ_B) (τ := 1) hγB0 zero_lt_one
    have h1 := eventually_mul_rpow_neg_le (C := K_g) (α := 1 / 6 - (6 * δ₀ + γ₂ + 2 * γ_η))
      (τ := τ / 5) (by dsimp only [γ₂, γ_η]; linarith) hτ5
    have h2 := eventually_mul_rpow_neg_le (C := K_g) (α := 1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η))
      (τ := τ / 5) (by dsimp only [γ₂, γ_η]; linarith) hτ5
    have h3 := eventually_mul_rpow_neg_le (C := K_g) (α := 1 / 2) (τ := τ / 5)
      (by norm_num) hτ5
    have h4 := eventually_mul_rpow_neg_le (C := K_g) (α := 37 / 6 - 5 * γ_η) (τ := τ / 5)
      (by dsimp only [γ_η]; linarith) hτ5
    have h5 := eventually_rpow_mul_exp_neg_le (C := K_g) (a := (10 : ℝ) / 3 + 2 * γ_η)
      hce1 h2γB hτ5
    have h6 := eventually_rpow_mul_exp_neg_le (C := 4) (a := 1) hce1 h2γB zero_lt_one
    filter_upwards [h0, h1, h2, h3, h4, h5, h6] with N a6 b1 b2 b3 b4 b5 b6
    exact ⟨a6, by rwa [show -(1 / 6 - (6 * δ₀ + γ₂ + 2 * γ_η)) =
        -(1 : ℝ) / 6 + 6 * δ₀ + γ₂ + 2 * γ_η by ring] at b1,
      by rwa [show -(1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η)) =
        -(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η by ring] at b2,
      by rwa [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at b3,
      by rwa [show -(37 / 6 - 5 * γ_η) = -(37 : ℝ) / 6 + 5 * γ_η by ring] at b4, b5, b6⟩
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((eventually_edgeCutoff_base hδ₀0 hδ₀_ub).and hev_b)
  refine ⟨max N_ev N_h1, hNh1_1.trans (le_max_right _ _), ?_⟩
  intro N hN S M₃ hS_sym hS_diag hS_row hS_lb hS_ub hM₃_bd E₁ E₂ hE₁ hE₂ η₂
  have hN_h1 : N_h1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := hNh1_1.trans hN_h1
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  obtain ⟨⟨ha2, ha3, ha4, ha5⟩, ⟨ha6, hb1, hb2, hb3, hb4, hb5, hb6⟩⟩ :=
    hN_ev N ((le_max_left _ _).trans hN)
  set B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B); set κ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)
  set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  set δ₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * δ₀ + γ₂ / 2)
  set Ψ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η)
  set p_bad : ℝ := (N : ℝ) ^ (-(10 : ℝ))
  have hη₁1 : η₁ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1' (by norm_num)
  have hη₂le₁ : η₂ ≤ η₁ := rpow_le_rpow_of_exponent_le hN1' (by dsimp only [γ_η]; linarith)
  obtain ⟨hδ₁_cond, hΛΨ⟩ := edgeCutoff_scale_bounds (γ₂ := γ₂) (γ_η := γ_η) hN1 hγB0 hδ₀0
    (by positivity) (by positivity) (by dsimp only [γ_B]; linarith) ha5
  have hBsq_c₂ : -B ^ 2 / (4 * (c₂ / (N : ℝ))) = -c_e1 * (N : ℝ) ^ (2 * γ_B) := by
    dsimp only [B, c_e1]
    rw [← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le,
      show (-(1 : ℝ) / 2 + γ_B) * (2 : ℕ) = -1 + 2 * γ_B by push_cast; ring,
      rpow_add hNp, rpow_neg_one]
    field_simp [hc₂.ne', hNp.ne']
  have hexp1 : Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ (4 * (N : ℝ))⁻¹ := by
    rw [hBsq_c₂, ← one_div, le_div_iff₀' (by positivity)]
    simpa [rpow_one, mul_assoc] using hb6
  let e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N := (Fintype.equivFin (GoeUpTri N)).symm
  have hS_nn (i j : Fin N) : 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ) :=
    ⟨by by_cases h : i = j; · exact h ▸ hS_diag i
        · exact (div_nonneg hc₁.le hNp.le).trans (hS_lb i j h), hS_ub i j⟩
  have hHSLL1 := hHyb1 hN_h1 S M₃ e hS_sym hS_diag hS_row hS_lb hS_ub hM₃_bd
    (by rw [one_mul]) (by rw [one_mul]; exact le_of_eq (by congr 1; ring))
    (rpow_nonneg hNp.le _) (ha3.trans (by norm_num)) hE₁ hE₂
    (le_of_eq (by dsimp only [η₁]; congr 1; norm_num)) hη₁1 hδ₁_cond
  let μ : GoeUpTri N → Measure ℝ := fun p ↦
    if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
    else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
  obtain ⟨_, hμ_supp, hμ1, hμ2, hμ3, hμ4, hμ5⟩ :=
    twoPoint_coord_moments_five hN1 hc₁ hc₁₂ hC₃ hS_diag hS_lb hS_ub hM₃_bd
  have hCsup_B : C_sup / Real.sqrt (N : ℝ) ≤ B := by
    dsimp only [B]; rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hNp.le, ← neg_div]
    have hmul := mul_le_mul_of_nonneg_right ha6 (rpow_nonneg hNp.le (-(1 : ℝ) / 2 + γ_B))
    rw [mul_assoc, ← rpow_add hNp, one_mul,
      show -γ_B + (-(1 : ℝ) / 2 + γ_B) = -(1 : ℝ) / 2 by ring] at hmul
    exact hmul
  rw [twoPointEnsembleMeasure_def]
  have hcmp := hCmpG hN1 hc₂ hc₃ (rpow_pos_of_pos hNp _) ha2 (rpow_nonneg hNp.le _) ha3
    (rpow_pos_of_pos hNp _) hη₂le₁ hη₁1 (by positivity) (rpow_pos_of_pos hNp _) ha4 hΛΨ
    (by positivity) (by positivity) (by positivity) (by positivity) hexp1 E₁ E₂ hE₁ hE₂
    S hS_sym hS_nn hS_row μ (fun q ↦ (hμ_supp q).mono fun t ht ↦ ht.trans hCsup_B)
    hμ1 hμ2 hμ3 hμ4 hμ5 e hHSLL1
  have ht1 : (N : ℝ) ^ ((1 : ℝ) / 2) * Ψ ^ 2 =
      (N : ℝ) ^ (-(1 : ℝ) / 6 + 6 * δ₀ + γ₂ + 2 * γ_η) := by
    dsimp only [Ψ]
    rw [← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le, ← rpow_add hNp]
    congr 1; push_cast; ring
  have ht4 : (N : ℝ) ^ ((1 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad =
      (N : ℝ) ^ (-(37 : ℝ) / 6 + 5 * γ_η) := by
    dsimp only [η₂, p_bad]
    rw [← rpow_neg hNp.le, ← rpow_natCast ((N : ℝ) ^ _) 5, ← rpow_mul hNp.le,
      ← rpow_add hNp, ← rpow_add hNp]; congr 1; push_cast; ring
  have ht5 : (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) =
      (N : ℝ) ^ ((10 : ℝ) / 3 + 2 * γ_η) * Real.exp (-c_e1 * (N : ℝ) ^ (2 * γ_B)) := by
    rw [hBsq_c₂]; dsimp only [η₂]
    rw [← rpow_natCast (N : ℝ) 2, ← rpow_neg hNp.le, ← rpow_natCast ((N : ℝ) ^ _) 2,
      ← rpow_mul hNp.le, ← rpow_add hNp]; congr 2; push_cast; ring
  rw [ht1, ht4, ht5] at hcmp
  refine hcmp.trans ?_
  change K_g * _ ≤ τ
  rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc K_g]
  exact (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5).trans_eq
    (by ring)

private lemma edgeCutoff_gauss_to_Hadj {c₁ c₂ c₃ δ₀ τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hδ₀0 : 0 < δ₀) (hδ₀_ub : δ₀ ≤ 1 / 4800) (hτ : 0 < τ) :
    let γ₂ : ℝ := 11 * δ₀
    let γ_η : ℝ := 20 * δ₀
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        ∀ E₁ E₂ : ℝ, |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          |E₂ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
          |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂gaussEnsembleMeasure S -
            ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)| ≤ τ := by
  intro γ₂ γ_η
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set γ_B : ℝ := δ₀ / 4
  have hγB0 : 0 < γ_B := by dsimp only [γ_B]; positivity
  obtain ⟨C_d, _, hCmpD⟩ := edgeCutoff_diagAdj_compare
  obtain ⟨N_h2, hNh2_1, hHyb2⟩ := hasHybridStrongLocalLaw_truncGauss_diagAdj (c₁ := c₁)
    (c₂ := c₂) (c₃ := c₃) (γ_B := γ_B) (φ := 1 / 2 - γ_B) (B_lo := 1) (B_hi := 1)
    (ε := 1 / 3) (ζ := δ₀) (D := 10) hc₁ hc₁₂ hc₃ hγB0
    (by dsimp only [γ_B]; linarith) (by dsimp only [γ_B]; linarith) zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hδ₀0 (by norm_num)
  set K_d : ℝ := C_d * (c₂ + c₃ + 1) ^ 2
  set c_e2 : ℝ := 1 / (2 * (2 * c₃ + 4 * c₂))
  have hce2 : 0 < c_e2 := by dsimp only [c_e2]; positivity
  have h2γB : 0 < 2 * γ_B := by positivity
  have hτ3 : 0 < τ / 3 := by positivity
  have hev_c : ∀ᶠ N : ℕ in atTop,
      K_d * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η) ≤ τ / 3 ∧
      K_d * (N : ℝ) ^ (-(22 : ℝ) / 3 + 4 * γ_η) ≤ τ / 3 ∧
      K_d * (N : ℝ) ^ (2 : ℝ) * Real.exp (-c_e2 * (N : ℝ) ^ (2 * γ_B)) ≤ τ / 3 ∧
      2 * (N : ℝ) ^ (0 : ℝ) * Real.exp (-c_e2 * (N : ℝ) ^ (2 * γ_B)) ≤ 1 / 2 := by
    have h1 := eventually_mul_rpow_neg_le (C := K_d) (α := 1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η))
      (τ := τ / 3) (by dsimp only [γ₂, γ_η]; linarith) hτ3
    have h2 := eventually_mul_rpow_neg_le (C := K_d) (α := 22 / 3 - 4 * γ_η) (τ := τ / 3)
      (by dsimp only [γ_η]; linarith) hτ3
    have h3 := eventually_rpow_mul_exp_neg_le (C := K_d) (a := 2) hce2 h2γB hτ3
    have h4 := eventually_rpow_mul_exp_neg_le (C := 2) (a := 0) (τ := 1 / 2)
      hce2 h2γB (by norm_num)
    filter_upwards [h1, h2, h3, h4] with N d1 d2 d3 d4
    exact ⟨by rwa [show -(1 / 3 - (3 * δ₀ + γ₂ / 2 + γ_η)) =
        -(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η by ring] at d1,
      by rwa [show -(22 / 3 - 4 * γ_η) = -(22 : ℝ) / 3 + 4 * γ_η by ring] at d2, d3, d4⟩
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((eventually_edgeCutoff_base hδ₀0 hδ₀_ub).and hev_c)
  refine ⟨max N_ev N_h2, hNh2_1.trans (le_max_right _ _), ?_⟩
  intro N hN S hS_sym hS_diag hS_row hS_lb hS_ub E₁ E₂ hE₁ hE₂ η₂
  have hN_h2 : N_h2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := hNh2_1.trans hN_h2
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  obtain ⟨⟨ha2, ha3, ha4, ha5⟩, ⟨hd1, hd2, hd3, hd4⟩⟩ :=
    hN_ev N ((le_max_left _ _).trans hN)
  set B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B); set κ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)
  set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  set δ₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 2 * δ₀ + γ₂ / 2)
  set Ψ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 * δ₀ + γ₂ / 2 + γ_η)
  set p_bad : ℝ := (N : ℝ) ^ (-(10 : ℝ))
  have hη₁1 : η₁ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1' (by norm_num)
  have hη₂le₁ : η₂ ≤ η₁ := rpow_le_rpow_of_exponent_le hN1' (by dsimp only [γ_η]; linarith)
  obtain ⟨hδ₁_cond, hΛΨ⟩ := edgeCutoff_scale_bounds (γ₂ := γ₂) (γ_η := γ_η) hN1 hγB0 hδ₀0
    (by positivity) (by positivity) (by dsimp only [γ_B]; linarith) ha5
  have hBsq_adj : -B ^ 2 / (2 * ((2 * c₃ + 4 * c₂) / (N : ℝ))) =
      -c_e2 * (N : ℝ) ^ (2 * γ_B) := by
    dsimp only [B, c_e2]
    rw [← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le,
      show (-(1 : ℝ) / 2 + γ_B) * (2 : ℕ) = -1 + 2 * γ_B by push_cast; ring,
      rpow_add hNp, rpow_neg_one]
    have hden : 2 * c₃ + 4 * c₂ ≠ 0 := by linarith
    field_simp [hden, hNp.ne']
  have hexp2 : 2 * Real.exp (-B ^ 2 / (2 * ((2 * c₃ + 4 * c₂) / (N : ℝ)))) ≤ 1 / 2 := by
    rw [hBsq_adj]; simpa [Real.rpow_zero] using hd4
  let e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N := (Fintype.equivFin (GoeUpTri N)).symm
  have hS_nn (i j : Fin N) : 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ) :=
    ⟨by by_cases h : i = j; · exact h ▸ hS_diag i
        · exact (div_nonneg hc₁.le hNp.le).trans (hS_lb i j h), hS_ub i j⟩
  have hHSLL2 := hHyb2 hN_h2 S e hS_sym hS_diag hS_row hS_lb hS_ub
    (by rw [one_mul]) (by rw [one_mul]; exact le_of_eq (by congr 1; ring))
    (rpow_nonneg hNp.le _) (ha3.trans (by norm_num)) hE₁ hE₂
    (le_of_eq (by dsimp only [η₁]; congr 1; norm_num)) hη₁1 hδ₁_cond
  have hcmp := hCmpD hN1 hc₂ hc₃ (rpow_pos_of_pos hNp _) ha2 (rpow_nonneg hNp.le _) ha3
    (rpow_pos_of_pos hNp _) hη₂le₁ hη₁1 (by positivity) (rpow_pos_of_pos hNp _) ha4 hΛΨ
    (by positivity) hexp2 E₁ E₂ hE₁ hE₂ S hS_nn hS_row e hHSLL2
  have ht2 : η₂⁻¹ ^ 4 * p_bad = (N : ℝ) ^ (-(22 : ℝ) / 3 + 4 * γ_η) := by
    dsimp only [η₂, p_bad]
    rw [← rpow_neg hNp.le, ← rpow_natCast ((N : ℝ) ^ _) 4, ← rpow_mul hNp.le,
      ← rpow_add hNp]; congr 1; push_cast; ring
  have ht3 : (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * ((2 * c₃ + 4 * c₂) / (N : ℝ)))) =
      (N : ℝ) ^ (2 : ℝ) * Real.exp (-c_e2 * (N : ℝ) ^ (2 * γ_B)) := by
    rw [hBsq_adj, ← rpow_natCast (N : ℝ) 2]; norm_num
  rw [ht2, ht3] at hcmp
  refine hcmp.trans ?_
  change K_d * _ ≤ τ
  rw [mul_add, mul_add, ← mul_assoc K_d]
  exact (add_le_add (add_le_add hd1 hd2) hd3).trans_eq (by ring)

/-- **Three-stage smooth-cutoff comparison (`H₁ ↔ H_adj`)**: chains
`edgeCutoff_lindeberg_compare`, `edgeCutoff_tilde_gauss_compare`, and `edgeCutoff_diagAdj_compare`
for `twEdgeCut₁ (edgeResolventInt · E₁ E₂ η₂)` between `H₁` and
`gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)`. -/
theorem edgeCutoff_H1_to_Hadj {c₁ c₂ c₃ φ M₄ τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 4) (hM₄ : 0 < M₄) (hτ : 0 < τ) :
    let β : ℝ := min (1 / 24) (φ / 4)
    let δ₀ : ℝ := β / 200
    let γ₂ : ℝ := 11 * δ₀
    let γ_η : ℝ := 20 * δ₀
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
        {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ},
        IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃ →
        IsRealSymmetricEnsemble H₁ →
        (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ i j : Fin N,
          ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
        let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
        ∀ E₁ E₂ : ℝ, |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          |E₂ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
          |∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁ -
            ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)| ≤ τ := by
  intro β δ₀ γ₂ γ_η
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _
  have hδ₀0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_ub : δ₀ ≤ 1 / 4800 := by dsimp only [δ₀]; linarith
  have hγ₂0 : 0 < γ₂ := by dsimp only [γ₂]; positivity
  have hγ₂1 : γ₂ ≤ β / 4 := by dsimp only [γ₂, δ₀]; linarith
  have hγη0 : 0 < γ_η := by dsimp only [γ_η]; positivity
  have hγη1 : γ_η ≤ β / 4 := by dsimp only [γ_η, δ₀]; linarith
  obtain ⟨N_lin, C_lin, _, hLin⟩ := edgeCutoff_lindeberg_compare
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hM₄ hγ₂0 hγ₂1 hγη0 hγη1
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_mul_rpow_neg_le (C := C_lin) (α := β / 2) (τ := τ / 3)
      (by positivity) (by positivity))
  obtain ⟨N_2, hN2_1, h2⟩ := edgeCutoff_twoPoint_to_gauss (C₃ := (c₂ + M₄) / 2)
    hc₁ hc₁₂ hc₃ (by positivity) hδ₀0 hδ₀_ub (by positivity : 0 < τ / 3)
  obtain ⟨N_3, _, h3⟩ := edgeCutoff_gauss_to_Hadj
    hc₁ hc₁₂ hc₃ hδ₀0 hδ₀_ub (by positivity : 0 < τ / 3)
  refine ⟨max (max N_lin N_ev) (max N_2 N_3),
    hN2_1.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro N hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ S E₁ E₂ hE₁ hE₂ η₂
  have hN_lin : N_lin ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN_ev' : N_ev ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_2 : N_2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_3 : N_3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := hN2_1.trans hN_2
  set M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
  obtain ⟨hS_sym, hS_diag, hS_row, hS_lb, hS_ub, _, hM₃_bd⟩ :=
    wigner_S_M3_props hN1 hW₁ hB₁ h4₁
  have hstage1 : |∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁ -
      ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
        ∂twoPointEnsembleMeasure S M₃| ≤ τ / 3 := by
    have h0 := hN_ev N hN_ev'
    rw [show -(β / 2) = -β / 2 by ring] at h0
    exact (hLin hN_lin hW₁ hreal₁ hB₁ h4₁ E₁ E₂ hE₁ hE₂).trans h0
  have hstage2 : |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
        ∂twoPointEnsembleMeasure S M₃ -
      ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
        ∂gaussEnsembleMeasure S| ≤ τ / 3 :=
    h2 hN_2 hS_sym hS_diag hS_row hS_lb hS_ub hM₃_bd E₁ E₂ hE₁ hE₂
  have hstage3 : |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
        ∂gaussEnsembleMeasure S -
      ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
        ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)| ≤ τ / 3 :=
    h3 hN_3 hS_sym hS_diag hS_row hS_lb hS_ub E₁ E₂ hE₁ hE₂
  have htri1 := abs_sub_le
    (∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁)
    (∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      ∂twoPointEnsembleMeasure S M₃)
    (∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃))
  have htri2 := abs_sub_le
    (∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      ∂twoPointEnsembleMeasure S M₃)
    (∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      ∂gaussEnsembleMeasure S)
    (∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃))
  linarith only [hstage1, hstage2, hstage3, htri1, htri2]

/-! ### 3. Poisson Sandwich and Two-Sided CDF Transfer (`H₁ ↔ H_adj`) -/

private lemma poisson_upper_of_im_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ω, (A ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    {E₁ E₂ η₂ l₁ η₁ : ℝ} (hη₂ : 0 < η₂) (hl₁ : 0 < l₁)
    (hl₁η₁ : l₁ ≤ η₁) (hE : E₁ ≤ E₂) :
    P.real {ω | (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁} ≤
      ∫ ω, twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η₂) ∂P +
      3 * ((2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)) *
        ∫ ω, edgeImTrace (A ω) E₁ η₁ ∂P := by
  have hη₁ : 0 < η₁ := hl₁.trans_le hl₁η₁
  set c : ℝ := (2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hE12 : 0 ≤ E₂ - E₁ := by linarith
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hlam_m := measurable_eigenvalues₀_of_entries hA hmeas ⟨0, by simp [hN]⟩
  set S₁ : Set Ω := {ω | (hA ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁}
  have hS₁ : MeasurableSet S₁ := measurableSet_le hlam_m measurable_const
  have hi₁ : Integrable (S₁.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hS₁
  have hf_int : Integrable (fun ω ↦ twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η₂)) P :=
    Integrable.of_bound
      (tw_cd_edgeCut₁.continuous.measurable.comp
        (measurable_edgeResolventInt_of_entries hA hmeas E₁ E₂ hη₂)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        have hb := edgeCutoff_bounds (edgeResolventInt (A ω) E₁ E₂ η₂)
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have hg_int : Integrable (fun ω ↦ edgeImTrace (A ω) E₁ η₁) P :=
    Integrable.of_bound
      (measurable_edgeImTrace_of_entries hA hmeas E₁ hη₁).aestronglyMeasurable (N : ℝ)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (edgeImTrace_nonneg (hA ω) E₁ hη₁)]
        exact edgeImTrace_le_card (hA ω) E₁ hη₁)
  have hle : ∫ ω, S₁.indicator (1 : Ω → ℝ) ω ∂P ≤
      ∫ ω, (twEdgeCut₁ (edgeResolventInt (A ω) E₁ E₂ η₂) +
        (3 * c) * edgeImTrace (A ω) E₁ η₁) ∂P :=
    integral_mono hi₁ (hf_int.add (hg_int.const_mul (3 * c))) fun ω ↦ by
      have hb := edgeCutoff_bounds (edgeResolventInt (A ω) E₁ E₂ η₂)
      have him_nn := edgeImTrace_nonneg (hA ω) E₁ hη₁
      have hterm_nn : 0 ≤ (3 * c) * edgeImTrace (A ω) E₁ η₁ := by positivity
      by_cases hω : ω ∈ S₁
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        by_cases hsmall : c * edgeImTrace (A ω) E₁ η₁ ≤ 1 / 3
        · have htr_le : (2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁) *
              (((A ω - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im ≤ 1 / 3 := by
            have heq : (2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁) *
                (((A ω - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im =
                c * edgeImTrace (A ω) E₁ l₁ := by
              rw [edgeImTrace_def]; dsimp only [c]; field_simp [hl₁.ne']
            rw [heq]
            exact (mul_le_mul_of_nonneg_left
              (edgeImTrace_mono_im (hA ω) E₁ hl₁ hl₁η₁) hc_nn).trans hsmall
          rw [edgeCutoff_edgeResolventInt_eq_one_of_le hN (hA ω) hη₂ hl₁ hE hω htr_le]
          linarith
        · push Not at hsmall; linarith
      · rw [Set.indicator_of_notMem hω]; linarith
  rwa [integral_indicator_one hS₁, integral_add hf_int (hg_int.const_mul _),
    integral_const_mul] at hle

/-- **Two-sided edge-CDF transfer (`H₁ ↔ H_adj`)**: combines the three-stage smooth-cutoff
comparison with the upper and lower Poisson sandwiches for both `H₁` and
`gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)`. -/
theorem cdf_H1_to_Hadj {c₁ c₂ c₃ φ M₄ u η_s τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 4) (hM₄ : 0 < M₄) (hηs : 0 < η_s) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (hN : 0 < N),
      ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
        {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ}
        (hW₁ : IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃),
        IsRealSymmetricEnsemble H₁ →
        (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ i j : Fin N,
          ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
        let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
        (gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)).real
            {x | (N : ℝ) ^ ((2 : ℝ) / 3) *
              (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤
                u - η_s} - τ ≤
          P₁.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ u} ∧
        P₁.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ u} ≤
          (gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)).real
            {x | (N : ℝ) ^ ((2 : ℝ) / 3) *
              (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤
                u + η_s} + τ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set β : ℝ := min (1 / 24) (φ / 4)
  set δ₀ : ℝ := β / 200
  set γ₂ : ℝ := 11 * δ₀
  set γ₁ : ℝ := 3 * δ₀
  set γ_η : ℝ := 20 * δ₀
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _
  have hδ₀0 : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀60 : δ₀ < 1 / 60 := by dsimp only [δ₀]; linarith
  have hγ₂0 : 0 < γ₂ := by dsimp only [γ₂]; positivity
  have hγ₂1 : γ₂ ≤ 1 / 6 := by dsimp only [γ₂, δ₀]; linarith
  set C₃ : ℝ := (c₂ + M₄) / 2
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  set K_E : ℝ := max (|u| + 1) (|u - η_s| + 1)
  have hKE1 : 1 ≤ K_E :=
    (by linarith [abs_nonneg u] : (1 : ℝ) ≤ |u| + 1).trans (le_max_left _ _)
  set p_out : ℕ := Nat.ceil ((1 + 2 : ℝ) / min (min (1 / 24) (φ / 4) / 2) δ₀) + 1
  obtain ⟨N_mom, hNmom1, hMom2⟩ := twoPointEnsembleMeasure_edgeImTrace_moment_le
    hc₁ hc₁₂ hc₃ hC₃ hδ₀0 hδ₀60 p_out
  obtain ⟨N_out1, C_out1, _, hOut1⟩ := no_outliers_of_lindeberg
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hM₄ hδ₀0 hδ₀60 hδ₀0
    (C_tilde := (4 : ℝ) ^ p_out + 2) (by positivity) (D := 1) zero_lt_one
  obtain ⟨N_outG, _, hOutG⟩ := gaussEnsembleMeasure_no_outliers
    (c₁ := c₁) (c₂ := 2 * c₃ + 4 * c₂) (c₃ := c₃ + 2 * c₂) (δ := δ₀) (D := 1)
    hc₁ (by linarith) (by positivity) hδ₀0 hδ₀60 zero_lt_one
  obtain ⟨N_im1, C_im1, _, hIm1⟩ := integral_im_trace_lindeberg_le
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hM₄ hγ₂0 hγ₂1
  obtain ⟨N_im2, _, hIm2⟩ := twoPointEnsembleMeasure_edgeImTrace_edge_le
    hc₁ hc₁₂ hc₃ hC₃ hKE1 hδ₀0
  obtain ⟨N_imG, _, hImG⟩ := gaussEnsembleMeasure_edgeImTrace_edge_le
    (c₁ := c₁) (c₂ := 2 * c₃ + 4 * c₂) (c₃ := c₃ + 2 * c₂) (K_E := K_E) (ζ := δ₀)
    hc₁ (by linarith) (by positivity) hKE1 hδ₀0
  obtain ⟨N_cmp, _, hCmp⟩ := edgeCutoff_H1_to_Hadj
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hM₄ (τ := τ / 3) (by positivity)
  set C_tr : ℝ := 2 * Real.sqrt (K_E + 1) + 3
  set C_markov : ℝ := 3 * (2 / Real.pi) * 2 * C_tr
  have hev : ∀ᶠ N : ℕ in atTop,
      4 * (N : ℝ) ^ (-(17 * δ₀)) ≤ 1 ∧ 2 * (N : ℝ) ^ (-δ₀) ≤ 1 ∧
      2 * (N : ℝ) ^ (-γ₁) ≤ η_s ∧ K_E * (N : ℝ) ^ (-γ₂) ≤ 1 ∧
      C_out1 * (N : ℝ) ^ (-(1 : ℝ)) ≤ τ / 3 ∧ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) ≤ τ / 3 ∧
      C_im1 * (N : ℝ) ^ (-β / 2) ≤ 1 ∧ C_markov * (N : ℝ) ^ (-(2 * δ₀)) ≤ τ / 3 := by
    filter_upwards
      [eventually_mul_rpow_neg_le (C := 4) (α := 17 * δ₀) (τ := 1) (by positivity) zero_lt_one,
       eventually_mul_rpow_neg_le (C := 2) (α := δ₀) (τ := 1) hδ₀0 zero_lt_one,
       eventually_mul_rpow_neg_le (C := 2) (α := γ₁) (τ := η_s)
         (by dsimp only [γ₁]; positivity) hηs,
       eventually_mul_rpow_neg_le (C := K_E) (α := γ₂) (τ := 1) hγ₂0 zero_lt_one,
       eventually_mul_rpow_neg_le (C := C_out1) (α := 1) (τ := τ / 3) zero_lt_one (by positivity),
       eventually_mul_rpow_neg_le (C := 1) (α := 1) (τ := τ / 3) zero_lt_one (by positivity),
       eventually_mul_rpow_neg_le (C := C_im1) (α := β / 2) (τ := 1) (by positivity) zero_lt_one,
       eventually_mul_rpow_neg_le (C := C_markov) (α := 2 * δ₀) (τ := τ / 3)
         (by positivity) (by positivity)] with N a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, by rwa [show -(β / 2) = -β / 2 by ring] at a7, a8⟩
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp hev
  let N_all := max (max (max N_mom N_out1) (max N_outG N_im1))
    (max (max N_im2 N_imG) (max N_cmp N_ev))
  refine ⟨N_all, by omega, ?_⟩
  intro N hN_ge hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ S
  have hN_mom : N_mom ≤ N := by omega
  have hN_out1 : N_out1 ≤ N := by omega
  have hN_outG : N_outG ≤ N := by omega
  have hN_im1 : N_im1 ≤ N := by omega
  have hN_im2 : N_im2 ≤ N := by omega
  have hN_imG : N_imG ≤ N := by omega
  have hN_cmp : N_cmp ≤ N := by omega
  have hN_ev' : N_ev ≤ N := by omega
  have hN1 : 1 ≤ N := hN
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hW_def := (isAsymptoticWignerMatrix_def H₁ P₁ c₁ c₂ c₃).mp hW₁
  have _ : IsProbabilityMeasure P₁ := hW_def.2.2.2.2.2.1.isProbabilityMeasure
  have hmeas₁ := hW_def.2.2.2.2.1
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := hN_ev N hN_ev'
  set M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
  obtain ⟨hS_sym, hS_diag, hS_row, hS_lb, hS_ub, _, hM₃_bd⟩ :=
    wigner_S_M3_props hN1 hW₁ hB₁ h4₁
  set S_adj := diagAdjVariance S c₂ c₃
  obtain ⟨hSa_sym, hSa_diag, hSa_row, hSa_lb, hSa_ub⟩ :=
    diagAdjVariance_wigner_bounds hN1 hc₁ hc₁₂ hc₃ hS_sym hS_diag hS_row hS_lb hS_ub
  set E₂ : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂); set l₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ₁)
  set η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η); set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hl₁_pos : 0 < l₁ := rpow_pos_of_pos hNp _
  have hη₂_pos : 0 < η₂ := rpow_pos_of_pos hNp _
  have hl₁_le_η₁ : l₁ ≤ η₁ :=
    rpow_le_rpow_of_exponent_le hN1' (by dsimp only [γ₁]; linarith)
  have h4η₂_le_l₁ : 4 * η₂ ≤ l₁ := by
    have hmul := mul_le_mul_of_nonneg_right ha1 (rpow_nonneg hNp.le (-(2 : ℝ) / 3 - γ₁))
    rw [mul_assoc, ← rpow_add hNp, one_mul,
      show -(17 * δ₀) + (-(2 : ℝ) / 3 - γ₁) = -(2 : ℝ) / 3 - γ_η by
        dsimp only [γ₁, γ_η]; ring] at hmul
    exact hmul
  have h2l₁_le_ηs : 2 * l₁ ≤ η_s * η₁ := by
    have hmul := mul_le_mul_of_nonneg_right ha3 (rpow_nonneg hNp.le (-(2 : ℝ) / 3))
    rw [mul_assoc, ← rpow_add hNp,
      show -γ₁ + -(2 : ℝ) / 3 = -(2 : ℝ) / 3 - γ₁ by ring] at hmul
    exact hmul
  have hE₂_cut : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) ≤ E₂ - l₁ := by
    have hNδ_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ δ₀ := by
      have hmul := mul_le_mul_of_nonneg_right ha2 (rpow_nonneg hNp.le δ₀)
      rw [mul_assoc, ← rpow_add hNp, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
      exact hmul
    have hl₁_le : l₁ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) :=
      rpow_le_rpow_of_exponent_le hN1' (by dsimp only [γ₁]; linarith)
    have hE₂_ge : 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) ≤
        (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) := by
      calc 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀)
          ≤ (N : ℝ) ^ δ₀ * (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) :=
            mul_le_mul_of_nonneg_right hNδ_ge2 (by positivity)
        _ = (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) := by
            rw [← rpow_add hNp]; congr 1; dsimp only [γ₂]; ring
    dsimp only [E₂]; linarith
  have hE₂_abs : |E₂ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) := by
    dsimp only [E₂]; rw [add_sub_cancel_left, abs_of_pos (rpow_pos_of_pos hNp _)]
  have hKE_le_γ₂ : K_E * η₁ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) := by
    have hmul := mul_le_mul_of_nonneg_right ha4 (rpow_nonneg hNp.le (-(2 : ℝ) / 3 + γ₂))
    rw [mul_assoc, ← rpow_add hNp, one_mul,
      show -γ₂ + (-(2 : ℝ) / 3 + γ₂) = -(2 : ℝ) / 3 by ring] at hmul
    exact hmul
  have hfact_le (E₁ : ℝ) (hE₁_K : |E₁ - 2| ≤ K_E * η₁) :
      3 * ((2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)) * (C_tr * (N : ℝ) ^ δ₀) ≤
        τ / 3 := by
    have hE2E1 : E₂ - E₁ ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) := by
      have := (abs_le.mp (hE₁_K.trans hKE_le_γ₂)).1
      dsimp only [E₂]; linarith
    have hprod : (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)) * η₂ / l₁ ^ 2 * (N : ℝ) ^ δ₀ =
        2 * (N : ℝ) ^ (-(2 * δ₀)) := by
      dsimp only [η₂, l₁]
      rw [← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le, div_eq_mul_inv,
        ← rpow_neg hNp.le, mul_assoc 2, mul_assoc 2, mul_assoc 2, ← rpow_add hNp,
        ← rpow_add hNp, ← rpow_add hNp]
      congr 2; dsimp only [γ₂, γ₁, γ_η]; push_cast; ring
    have hCtr_nn : 0 ≤ C_tr := by dsimp only [C_tr]; positivity
    calc 3 * ((2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)) * (C_tr * (N : ℝ) ^ δ₀)
        ≤ 3 * ((2 / Real.pi) * ((2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)) * η₂ / l₁ ^ 2)) *
            (C_tr * (N : ℝ) ^ δ₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hE2E1 hη₂_pos.le) (sq_nonneg l₁))
              (div_nonneg zero_le_two Real.pi_pos.le)) (by norm_num)) (by positivity)
      _ = 3 * (2 / Real.pi) * C_tr *
            ((2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)) * η₂ / l₁ ^ 2 * (N : ℝ) ^ δ₀) := by
          ring
      _ = C_markov * (N : ℝ) ^ (-(2 * δ₀)) := by rw [hprod]; dsimp only [C_markov]; ring
      _ ≤ τ / 3 := ha8
  have hout1 : P₁.real {ω | E₂ - l₁ <
      (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} ≤ τ / 3 := by
    have hsub : {ω | E₂ - l₁ < (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} ⊆
        {ω | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) ≤
          (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} := fun ω hω ↦
      hE₂_cut.trans (Set.mem_ofPred_eq.mp hω).le
    have hno := hOut1 hN_out1 hN hW₁ hreal₁ hB₁ h4₁ fun E hElo hEhi ↦
      hMom2 hN_mom hS_sym hS_diag hS_row hS_lb hS_ub hM₃_bd E hElo hEhi
    exact ((measureReal_mono hsub).trans hno).trans ha5
  have houtG : (gaussEnsembleMeasure S_adj).real {x | E₂ - l₁ <
      (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩} ≤ τ / 3 := by
    have hsub : {x | E₂ - l₁ <
          (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩} ⊆
        {x | ∃ k : Fin N, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ₀) ≤
          |realSortedEigenvalues (symmRealMatrixOfCoords x) k|} := fun x hx ↦ by
      refine ⟨⟨0, hN⟩, hE₂_cut.trans ?_⟩
      rw [← eigenvalues₀_symmMatrixOfCoords_eq_realSorted hN x]
      exact (Set.mem_ofPred_eq.mp hx).le.trans (le_abs_self _)
    have hno := hOutG hN_outG hSa_sym hSa_diag hSa_row hSa_lb hSa_ub
    exact ((measureReal_mono hsub).trans hno).trans (by simpa using ha6)
  have heq_set1 (w : ℝ) :
      {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ w} =
      {ω | (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ 2 + w * η₁} :=
    Set.ext fun ω ↦ scaled_eig_le_iff hN _ w
  have heq_setG (w : ℝ) :
      {x | (N : ℝ) ^ ((2 : ℝ) / 3) *
        (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤ w} =
      {x | (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤
        2 + w * η₁} :=
    Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, ← eigenvalues₀_symmMatrixOfCoords_eq_realSorted hN x]
      exact scaled_eig_le_iff hN _ w
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · set E₁ : ℝ := 2 + (u - η_s) * η₁ + l₁
    have hE₁_K : |E₁ - 2| ≤ K_E * η₁ := by
      have h1 : E₁ - 2 = (u - η_s) * η₁ + l₁ := by dsimp only [E₁]; ring
      rw [h1]
      calc |(u - η_s) * η₁ + l₁| ≤ |(u - η_s) * η₁| + |l₁| := abs_add_le _ _
        _ = |u - η_s| * η₁ + l₁ := by
            rw [abs_mul, abs_of_pos (rpow_pos_of_pos hNp _), abs_of_pos hl₁_pos]
        _ ≤ (|u - η_s| + 1) * η₁ := by linarith
        _ ≤ K_E * η₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hNp.le _)
    have hE₁_γ₂ : |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) :=
      hE₁_K.trans hKE_le_γ₂
    have hE₁_le_E₂ : E₁ ≤ E₂ := by dsimp only [E₂]; linarith [(abs_le.mp hE₁_γ₂).2]
    have hE21_nn : 0 ≤ E₂ - E₁ := by linarith
    have hupG := poisson_upper_of_im_trace (P := gaussEnsembleMeasure S_adj) hN
      symmMatrixOfCoords_isHermitian measurable_symmMatrixOfCoords_entry
      hη₂_pos hl₁_pos hl₁_le_η₁ hE₁_le_E₂
    have himG : ∫ x, edgeImTrace (symmMatrixOfCoords x) E₁ η₁
        ∂gaussEnsembleMeasure S_adj ≤ C_tr * (N : ℝ) ^ δ₀ :=
      (hImG hN_imG hSa_sym hSa_diag hSa_row hSa_lb hSa_ub E₁ hE₁_K).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tr]; linarith) (by positivity))
    have hmkG : 3 * ((2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)) *
        ∫ x, edgeImTrace (symmMatrixOfCoords x) E₁ η₁ ∂gaussEnsembleMeasure S_adj ≤
        τ / 3 :=
      (mul_le_mul_of_nonneg_left himG (by positivity)).trans (hfact_le E₁ hE₁_K)
    have hcmp : -(τ / 3) ≤
        ∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁ -
          ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
            ∂gaussEnsembleMeasure S_adj :=
      (abs_le.mp (hCmp hN_cmp hW₁ hreal₁ hB₁ h4₁ E₁ E₂ hE₁_γ₂ hE₂_abs)).1
    have hlo1 := poisson_lower_of_no_outliers (P := P₁) hN hW₁.isHermitian hmeas₁
      (E₁ := E₁) (E₂ := E₂) hη₂_pos h4η₂_le_l₁
    have hmono1 : P₁.real {ω | (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤
        E₁ + l₁} ≤ P₁.real {ω |
          (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ 2 + u * η₁} :=
      measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        dsimp only [E₁] at hω; linarith
    have hE₁_sub : E₁ - l₁ = 2 + (u - η_s) * η₁ := by dsimp only [E₁]; ring
    rw [heq_setG, heq_set1]; rw [hE₁_sub] at hupG
    linarith only [hupG, hmkG, hcmp, hlo1, hmono1, hout1]
  · set E₁ : ℝ := 2 + u * η₁ + l₁
    have hE₁_K : |E₁ - 2| ≤ K_E * η₁ := by
      have h1 : E₁ - 2 = u * η₁ + l₁ := by dsimp only [E₁]; ring
      rw [h1]
      calc |u * η₁ + l₁| ≤ |u * η₁| + |l₁| := abs_add_le _ _
        _ = |u| * η₁ + l₁ := by
            rw [abs_mul, abs_of_pos (rpow_pos_of_pos hNp _), abs_of_pos hl₁_pos]
        _ ≤ (|u| + 1) * η₁ := by linarith
        _ ≤ K_E * η₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hNp.le _)
    have hE₁_γ₂ : |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) :=
      hE₁_K.trans hKE_le_γ₂
    have hE₁_le_E₂ : E₁ ≤ E₂ := by dsimp only [E₂]; linarith [(abs_le.mp hE₁_γ₂).2]
    have hE21_nn : 0 ≤ E₂ - E₁ := by linarith
    have hup1 := poisson_upper_of_im_trace (P := P₁) hN hW₁.isHermitian hmeas₁
      hη₂_pos hl₁_pos hl₁_le_η₁ hE₁_le_E₂
    have him1 : ∫ ω, edgeImTrace (H₁ ω) E₁ η₁ ∂P₁ ≤ C_tr * (N : ℝ) ^ δ₀ := by
      have hdiff : ∫ ω, edgeImTrace (H₁ ω) E₁ η₁ ∂P₁ -
          ∫ x, edgeImTrace (symmMatrixOfCoords x) E₁ η₁ ∂twoPointEnsembleMeasure S M₃ ≤ 1 :=
        (abs_le.mp ((hIm1 hN_im1 hW₁ hreal₁ hB₁ h4₁ E₁ hE₁_γ₂).trans ha7)).2
      have h2pt : ∫ x, edgeImTrace (symmMatrixOfCoords x) E₁ η₁
            ∂twoPointEnsembleMeasure S M₃ ≤ (2 * Real.sqrt (K_E + 1) + 2) * (N : ℝ) ^ δ₀ :=
        hIm2 hN_im2 hS_sym hS_diag hS_row hS_lb hS_ub hM₃_bd E₁ hE₁_K
      have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₀ := one_le_rpow hN1' hδ₀0.le
      have hsplit : (2 * Real.sqrt (K_E + 1) + 2) * (N : ℝ) ^ δ₀ + (N : ℝ) ^ δ₀ =
          C_tr * (N : ℝ) ^ δ₀ := by dsimp only [C_tr]; ring
      linarith only [hdiff, h2pt, hNδ1, hsplit]
    have hmk1 : 3 * ((2 / Real.pi) * ((E₂ - E₁) * η₂ / l₁ ^ 2)) *
        ∫ ω, edgeImTrace (H₁ ω) E₁ η₁ ∂P₁ ≤ τ / 3 :=
      (mul_le_mul_of_nonneg_left him1 (by positivity)).trans (hfact_le E₁ hE₁_K)
    have hcmp : ∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁ -
        ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
          ∂gaussEnsembleMeasure S_adj ≤ τ / 3 :=
      (abs_le.mp (hCmp hN_cmp hW₁ hreal₁ hB₁ h4₁ E₁ E₂ hE₁_γ₂ hE₂_abs)).2
    have hloG := poisson_lower_of_no_outliers (P := gaussEnsembleMeasure S_adj) hN
      symmMatrixOfCoords_isHermitian measurable_symmMatrixOfCoords_entry
      (E₁ := E₁) (E₂ := E₂) hη₂_pos h4η₂_le_l₁
    have hmonoG : (gaussEnsembleMeasure S_adj).real
        {x | (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤
          E₁ + l₁} ≤
        (gaussEnsembleMeasure S_adj).real
          {x | (symmMatrixOfCoords_isHermitian x).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤
            2 + (u + η_s) * η₁} :=
      measureReal_mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        dsimp only [E₁] at hx; linarith
    have hE₁_sub : E₁ - l₁ = 2 + u * η₁ := by dsimp only [E₁]; ring
    rw [heq_set1, heq_setG]; rw [hE₁_sub] at hup1
    linarith only [hup1, hmk1, hcmp, hloG, hmonoG, houtG]

end ProbabilityTheory
