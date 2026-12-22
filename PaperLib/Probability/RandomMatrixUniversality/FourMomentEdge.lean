module

public import PaperLib.Probability.RandomMatrixUniversality.DiscreteDysonEdge
public import PaperLib.Probability.RandomMatrixUniversality.FourMomentBridge
public import PaperLib.Probability.RandomMatrixUniversality.GOEEdgeLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Real Symmetric Wigner Soft-Edge Tracy--Widom Universality (under standard Lean axioms)

Completes the full proof under standard Lean axioms of Tracy--Widom `F₁` edge universality for
real symmetric
asymptotic Wigner matrices with uniform `(4 + ε)`-th moments by chaining:

1. **Truncation CDF sandwich (`trunc_cdf_sandwich`)**: passes from a general `(4 + ε)`-moment
   real symmetric asymptotic Wigner matrix `H` to its bounded centered truncation `H₁`.
2. **Gaussian divisibility + discrete Dyson relaxation (`gauss_diagAdj_to_goe_cdf`)**:
   rescales `diagAdjVariance S c₂ c₃` to `rescaledAdjVariance S c₂ c₃ =
   ouVarianceMatrix (baseDivVariance S c₁ c₂ c₃) T` at order-1 time `T = -log(1 - t_div)`,
   and applies `discrete_dyson_edge_relaxation` to compare its edge CDF to GOE.
3. **Finite-`N` Wigner-to-GOE edge CDF sandwich (`real_wigner_edge_cdf_sandwich_goe`)**:
   chains truncation (`H ↔ H₁`), the three-stage Poisson bridge (`H₁ ↔ H_adj` from
   `FourMomentBridge`), and OU/Dyson relaxation (`H_adj ↔ GOE`).
4. **standard Lean axioms Tracy--Widom `F₁` edge universality
   (`tracy_widom_goe_edge_universality_zfc`)**
   together with lower-edge (`tracy_widom_goe_lower_edge_universality_zfc`) and
   subexponential-tail (`tracy_widom_goe_of_subexp_tail_zfc`) corollaries.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open Real (rpow_add rpow_mul rpow_neg rpow_neg_one rpow_natCast rpow_nonneg rpow_one
  rpow_pos_of_pos rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow
  rpow_le_one_of_one_le_of_nonpos rpow_two sqrt_eq_rpow sqrt_le_sqrt sqrt_mul sqrt_nonneg)
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Private Helpers -/

section EdgeHelpers

private lemma eventually_mul_rpow_neg_le {C α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-α) ≤ τ := by
  have h1 := ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h1
  exact h1.eventually (Iic_mem_nhds hτ)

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

private lemma eigenvalues₀_goeScaledMatrix_eq_realSorted {N : ℕ} (hN : 0 < N)
    (g : Fin N × Fin N → ℝ) :
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ =
      realSortedEigenvalues (goeScaledMatrix N g) ⟨0, hN⟩ := by
  rw [realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_goeScaledMatrix N g),
    ← isHermitian_map_ofReal_eigenvalues₀_eq (isHermitian_goeScaledMatrix N g)]
  congr 1; exact (map_ofReal_goeScaledMatrix N g).symm

private lemma baseDivVariance_diag_ge {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN : max 2 (Nat.ceil (c₃ + 2 * c₂)) ≤ N)
    (hS_diag : ∀ i, 0 ≤ S i i) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (i : Fin N) :
    divisibleConst c₁ c₂ / (2 * (N : ℝ)) ≤ baseDivVariance S c₁ c₂ c₃ i i := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hN1 : 1 ≤ N := by have := (le_max_left 2 _).trans hN; omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge : c₃ + 2 * c₂ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hN)
  set α : ℝ := 1 + (c₃ + 2 * c₂) / (N : ℝ)
  have hα_le : α ≤ 2 := by dsimp only [α]; linarith [(div_le_one hNp).mpr hNge]
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_inv_ge : (1 / 2 : ℝ) ≤ α⁻¹ := by rw [one_div]; exact inv_anti₀ hα_pos hα_le
  set c₀ : ℝ := divisibleConst c₁ c₂
  set t : ℝ := twDivisTime₁ c₁ c₂
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; rw [divisibleConst_def]; positivity
  have hc₀_le2 : c₀ ≤ c₂ := by
    dsimp only [c₀]; rw [divisibleConst_def]; linarith [min_le_right c₁ (2 * c₂)]
  have ht_pos : 0 < t := by dsimp only [t]; rw [twDivisTime_def₁, divisibleConst_def]; positivity
  have ht_c₀ : t ≤ c₀ / 4 := by
    dsimp only [t, c₀]; rw [twDivisTime_def₁]; exact min_le_left _ _
  have ht_half : t ≤ 1 / 2 := divisibleTime_le_half c₁ c₂
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_inv_ge : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ h1t_pos).mpr (by linarith)
  have hd_ge : 2 * c₂ / (N : ℝ) ≤ diagAdjVariance S c₂ c₃ i i := by
    linarith [(abs_diagAdjVariance_sub_le hc₂ hrow i).1, hS_diag i]
  have hresc_lb : c₂ / (N : ℝ) ≤ rescaledAdjVariance S c₂ c₃ i i := by
    rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul]
    calc c₂ / (N : ℝ) = (1 / 2 : ℝ) * (2 * c₂ / (N : ℝ)) := by ring
      _ ≤ α⁻¹ * diagAdjVariance S c₂ c₃ i i :=
          mul_le_mul hα_inv_ge hd_ge (by positivity) (by linarith)
  rw [baseDivVariance_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, goeVarianceMatrix_apply, ite_eq_left rfl]
  have hsub_ge : c₀ / (2 * (N : ℝ)) ≤ rescaledAdjVariance S c₂ c₃ i i - t * (2 / (N : ℝ)) := by
    have h1 : t * (2 / (N : ℝ)) ≤ (c₂ / 2) / (N : ℝ) := by
      rw [show t * (2 / (N : ℝ)) = (2 * t) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hNp.le
    have h2 : c₀ / (2 * (N : ℝ)) = (c₀ / 2) / (N : ℝ) := by ring
    have h3 : (c₀ / 2) / (N : ℝ) ≤ (c₂ / 2) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hNp.le
    have h4 : c₂ / (N : ℝ) - (c₂ / 2) / (N : ℝ) = (c₂ / 2) / (N : ℝ) := by ring
    linarith
  exact (le_mul_of_one_le_left (by positivity) h1t_inv_ge).trans
    (mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr h1t_pos.le))

private lemma ouVarianceMatrix_baseDivVariance {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let T : ℝ := -Real.log (1 - twDivisTime₁ c₁ c₂)
    0 < T ∧ T ≤ 1 ∧ ouVarianceMatrix (baseDivVariance S c₁ c₂ c₃) T =
      rescaledAdjVariance S c₂ c₃ := by
  intro T
  set t : ℝ := twDivisTime₁ c₁ c₂
  have ht_pos : 0 < t := by dsimp only [t]; rw [twDivisTime_def₁, divisibleConst_def]; positivity
  have ht_half : t ≤ 1 / 2 := divisibleTime_le_half c₁ c₂
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_lt1 : 1 - t < 1 := by linarith
  have hT_pos : 0 < T := by
    dsimp only [T]; exact neg_pos.mpr (Real.log_neg h1t_pos h1t_lt1)
  have hT_le1 : T ≤ 1 := by
    dsimp only [T]
    have hlog_ge : -Real.log 2 ≤ Real.log (1 - t) := by
      rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hExp : Real.exp (-T) = 1 - t := by dsimp only [T]; rw [neg_neg, Real.exp_log h1t_pos]
  refine ⟨hT_pos, hT_le1, ?_⟩
  rw [ouVarianceMatrix_def, hExp, show 1 - (1 - t) = t by ring, baseDivVariance_def,
    smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, sub_add_cancel]

private lemma gaussEnsembleMeasure_diagAdj_scale_map {N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hS_diag : ∀ i, 0 ≤ S i i)
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) :
    let α : ℝ := 1 + (c₃ + 2 * c₂) / (N : ℝ)
    gaussEnsembleMeasure (diagAdjVariance S c₂ c₃) =
      (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).map
        (fun y p ↦ Real.sqrt α * y p) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro α
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  rw [gaussEnsembleMeasure_def, gaussEnsembleMeasure_def,
    Measure.pi_map_pi (f := fun (_ : GoeUpTri N) (t : ℝ) ↦ Real.sqrt α * t)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  congr 1; funext p
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1; ext
  have hdiag_nn : 0 ≤ diagAdjVariance S c₂ c₃ p.val.1 p.val.2 := by
    by_cases h : p.val.1 = p.val.2
    · rw [h]; have := (abs_diagAdjVariance_sub_le hc₂ hrow p.val.2).1
      linarith [hS_diag p.val.2, show (0 : ℝ) ≤ 2 * c₂ / (N : ℝ) by positivity]
    · rw [diagAdjVariance_def, Matrix.of_apply, ite_eq_right h]
      exact (div_nonneg hc₁.le hNp.le).trans (hlb p.val.1 p.val.2 h)
  have hresc_nn : 0 ≤ rescaledAdjVariance S c₂ c₃ p.val.1 p.val.2 := by
    rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hα_pos.le) hdiag_nn
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hα_pos.le,
    Real.coe_toNNReal _ hresc_nn, Real.coe_toNNReal _ hdiag_nn]
  rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]

private lemma symmRealMatrixOfCoords_const_mul {N : ℕ} (c : ℝ) (y : GoeUpTri N → ℝ) :
    symmRealMatrixOfCoords (fun p ↦ c * y p) = c • symmRealMatrixOfCoords y := by
  ext i j; rcases le_or_gt i j with h | h
  · simp [symmRealMatrixOfCoords_apply_of_le _ h]
  · simp [symmRealMatrixOfCoords_apply_of_gt _ h]

end EdgeHelpers

/-! ### 1. Truncation CDF Sandwich (`H ↔ H₁`) -/

/-- **Truncation CDF sandwich**: under uniform `(4 + ε)`-moment bounds on real symmetric
asymptotic Wigner ensembles `H`, passes to the centered truncated matrix
`H₁ = twTruncWigMat₁ H P (edgeTruncExp ε)` with parameters `(c₁ / 2, c₂, c₃ + 1)`, uniform
entry bound `2 N^(-φ)`, uniform 4th-moment bound `(16 (M + 1)) N^(-2)`, and a two-sided edge-CDF
sandwich. -/
theorem trunc_cdf_sandwich {c₁ c₂ c₃ ε M s η_s τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hηs : 0 < η_s) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (hN : 0 < N),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix (Fin N) (Fin N) ℂ}
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        IsRealSymmetricEnsemble H →
        (∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P) →
        (∀ i j : Fin N,
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) →
        let H₁ := twTruncWigMat₁ H P (edgeTruncExp ε)
        ∃ hW₁ : IsAsymptoticWignerMatrix H₁ P (c₁ / 2) c₂ (c₃ + 1),
          IsRealSymmetricEnsemble H₁ ∧
          (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-edgeTruncExp ε)) ∧
          (∀ i j : Fin N,
            ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P ≤ (16 * (M + 1)) * (N : ℝ) ^ (-(2 : ℝ))) ∧
          P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
              ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s - η_s} - τ ≤
            P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
              ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ∧
          P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
              ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ≤
            P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
              ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s + η_s} + τ := by
  obtain ⟨N_w, hNw⟩ := isAsymptoticWignerMatrix_truncWignerMatrix hc₁ hc₁₂ hc₃ hε hM
  have hev_M : ∀ᶠ N : ℕ in atTop, M * (N : ℝ) ^ (-(2 + ε / 4)) ≤ 1 :=
    eventually_mul_rpow_neg_le (by positivity) zero_lt_one
  have hev_tail : ∀ᶠ N : ℕ in atTop, M * (N : ℝ) ^ (-(ε / 4)) ≤ τ :=
    eventually_mul_rpow_neg_le (by positivity) hτ
  have hev_shift : ∀ᶠ N : ℕ in atTop, M * (N : ℝ) ^ (-((1 : ℝ) / 3 + ε / 4)) ≤ η_s :=
    eventually_mul_rpow_neg_le (by positivity) hηs
  obtain ⟨N_e, hNe⟩ := Filter.eventually_atTop.mp (hev_M.and (hev_tail.and hev_shift))
  refine ⟨max 1 (max N_w N_e), le_max_left _ _, ?_⟩
  intro N hN_ge hN Ω _ P H hW hsym hmem hmom H₁
  have hN1 : 1 ≤ N := hN
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_w : N_w ≤ N := (le_max_left _ _).trans ((le_max_right 1 _).trans hN_ge)
  have hN_e : N_e ≤ N := (le_max_right _ _).trans ((le_max_right 1 _).trans hN_ge)
  obtain ⟨hMN_ev, htail_ev, hshift_ev⟩ := hNe N hN_e
  have hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1 := by
    rwa [show -(2 + ε / 4) = -2 - ε / 4 by ring] at hMN_ev
  obtain ⟨hW₁, hsym₁⟩ := hNw hN_w hW hsym hmem hmom
  have htail : P.real {ω | H ω ≠ truncRawMatrix H (edgeTruncExp ε) ω} ≤ τ := by
    have h0 := htail_ev
    rw [show -(ε / 4) = -ε / 4 by ring] at h0
    exact (measureReal_ne_truncRawMatrix_le hN1 hW hε hmem hmom).trans h0
  have hshift : (N : ℝ) ^ ((2 : ℝ) / 3) * ‖truncMeanShift H P (edgeTruncExp ε)‖ ≤ η_s := by
    have hD := l2_opNorm_truncMeanShift_le hN1 hW hε hM hmem hmom
    have hφ0 : 0 < edgeTruncExp ε := edgeTruncExp_pos hε
    calc (N : ℝ) ^ ((2 : ℝ) / 3) * ‖truncMeanShift H P (edgeTruncExp ε)‖
        ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (M * (N : ℝ) ^ (-1 - ε / 4 - edgeTruncExp ε)) :=
          mul_le_mul_of_nonneg_left hD (rpow_nonneg hNp.le _)
      _ = M * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-1 - ε / 4 - edgeTruncExp ε)) := by ring
      _ = M * (N : ℝ) ^ (-((1 : ℝ) / 3 + ε / 4) - edgeTruncExp ε) := by
          rw [← rpow_add hNp]; congr 2; ring
      _ ≤ M * (N : ℝ) ^ (-((1 : ℝ) / 3 + ε / 4)) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN1' (by linarith)) hM.le
      _ ≤ η_s := hshift_ev
  have hW_def := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hW_def.2.2.2.2.2.1.isProbabilityMeasure
  have heig_close (ω : Ω) (hEq : H ω = truncRawMatrix H (edgeTruncExp ε) ω) :
      |(hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ -
        (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩| ≤
      ‖truncMeanShift H P (edgeTruncExp ε)‖ := by
    have hdiff : H ω - H₁ ω = truncMeanShift H P (edgeTruncExp ε) := by
      dsimp only [H₁]; rw [twTruncWigMat_def₁, hEq, sub_sub_cancel]
    have hweyl := (hW.isHermitian ω).abs_eigenvalues₀_sub_le_norm (hW₁.isHermitian ω)
      ⟨0, by simp [hN]⟩
    rwa [hdiff] at hweyl
  refine ⟨hW₁, hsym₁, norm_truncWignerMatrix_le hN1 hW hε hmem hmom hMN, fun i j ↦ ?_, ?_, ?_⟩
  · refine (integral_norm_truncWignerMatrix_pow_four_le hN1 hW hε hM hmem hmom hMN i j).trans_eq ?_
    rw [div_eq_mul_inv, show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) by norm_cast,
      ← rpow_neg hNp.le]
  · set E_bad : Set Ω := {ω | H ω ≠ truncRawMatrix H (edgeTruncExp ε) ω}
    have hsub : {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s - η_s} ⊆
      {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ∪ E_bad := by
      intro ω hω; by_cases hEq : H ω = truncRawMatrix H (edgeTruncExp ε) ω
      · left; simp only [Set.mem_ofPred_eq] at hω ⊢
        have h1 := (abs_le.mp (heig_close ω hEq)).2
        have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hNp.le ((2 : ℝ) / 3))
        linarith
      · exact Or.inr hEq
    have hmu := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    linarith
  · set E_bad : Set Ω := {ω | H ω ≠ truncRawMatrix H (edgeTruncExp ε) ω}
    have hsub : {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ⊆
      {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s + η_s} ∪ E_bad := by
      intro ω hω; by_cases hEq : H ω = truncRawMatrix H (edgeTruncExp ε) ω
      · left; simp only [Set.mem_ofPred_eq] at hω ⊢
        have h1 := (abs_le.mp (heig_close ω hEq)).1
        have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hNp.le ((2 : ℝ) / 3))
        linarith
      · exact Or.inr hEq
    have hmu := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    linarith

/-! ### 2. Gaussian Divisibility and Discrete Dyson Relaxation (`H_adj ↔ GOE`) -/

private lemma diagAdj_scale_shift_bounds {N : ℕ} (hN : 1 ≤ N) {c₂ c₃ u η_s : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hηs : 0 < η_s)
    (hscale : (2 + |u|) * (c₃ + 2 * c₂) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ η_s / 2) :
    let α : ℝ := 1 + (c₃ + 2 * c₂) / (N : ℝ)
    let c : ℝ := Real.sqrt α
    let η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    0 < c ∧ 2 + (u - η_s / 2) * η₁ ≤ (2 + u * η₁) / c ∧
      (2 + u * η₁) / c ≤ 2 + (u + η_s / 2) * η₁ := by
  intro α c η₁
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη₁_pos : 0 < η₁ := rpow_pos_of_pos hNp _
  have hη₁_le1 : η₁ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1' (by norm_num)
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α]; linarith [div_nonneg (by linarith : (0 : ℝ) ≤ c₃ + 2 * c₂) hNp.le]
  have hα_pos : 0 < α := by linarith
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα_ge1
  have hc_pos : 0 < c := by linarith
  have hc_sub_le : c - 1 ≤ (c₃ + 2 * c₂) / (N : ℝ) := by
    have hmul : (c - 1) * (c + 1) = (c₃ + 2 * c₂) / (N : ℝ) := by
      calc (c - 1) * (c + 1) = c ^ 2 - 1 := by ring
        _ = α - 1 := by dsimp only [c]; rw [Real.sq_sqrt hα_pos.le]
        _ = (c₃ + 2 * c₂) / (N : ℝ) := by dsimp only [α]; ring
    nlinarith
  have h1 : (2 + |u|) * ((c₃ + 2 * c₂) / (N : ℝ)) ≤ (η_s / 2) * η₁ := by
    have hpow : (c₃ + 2 * c₂) / (N : ℝ) =
        (c₃ + 2 * c₂) * ((N : ℝ) ^ (-(1 : ℝ) / 3) * η₁) := by
      dsimp only [η₁]
      rw [div_eq_mul_inv, ← rpow_neg_one (N : ℝ), ← rpow_add hNp]; congr 2; norm_num
    rw [hpow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale hη₁_pos.le
  have h4 : (η_s / 2) * η₁ ≤ (η_s / 2) * η₁ * c :=
    le_mul_of_one_le_right (by positivity) hc_ge1
  refine ⟨hc_pos, ?_, ?_⟩
  · rw [le_div_iff₀ hc_pos]
    have h2 : u * η₁ * (c - 1) ≤ |u| * (c - 1) := by
      have hu : u * η₁ ≤ |u| :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_pos hη₁_pos]
          exact mul_le_of_le_one_right (abs_nonneg u) hη₁_le1)
      exact mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : (2 + |u|) * (c - 1) ≤ (2 + |u|) * ((c₃ + 2 * c₂) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hc_sub_le (by positivity)
    nlinarith
  · rw [div_le_iff₀ hc_pos]
    have h2 : -(|u| * (c - 1)) ≤ u * η₁ * (c - 1) := by
      have hu : -|u| ≤ u * η₁ := by
        have h := neg_abs_le (u * η₁)
        rw [abs_mul, abs_of_pos hη₁_pos] at h
        have : |u| * η₁ ≤ |u| := mul_le_of_le_one_right (abs_nonneg u) hη₁_le1
        linarith
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : |u| * (c - 1) ≤ (2 + |u|) * ((c₃ + 2 * c₂) / (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hc_sub_le (by positivity : 0 ≤ 2 + |u|)
      nlinarith
    nlinarith

private lemma dyson_crossover_of_rpow {N : ℕ} (hN : 1 ≤ N) {C_gap T : ℝ}
    (hcross_ev : (9 / 4 : ℝ) * (N : ℝ) ^ (-(191 : ℝ) / 300) ≤
      dysonCrossoverConst C_gap * T ^ 2) :
    let ρ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 100)
    ρ * (Real.log (max 1 ((N : ℝ) * ρ ^ ((3 : ℝ) / 2)))) ^ 2 ≤
      dysonCrossoverConst C_gap * T ^ 2 := by
  intro ρ
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hρ0 : 0 < ρ := rpow_pos_of_pos hNp _
  have hprod : (N : ℝ) * ρ ^ ((3 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 200) := by
    dsimp only [ρ]
    rw [← rpow_mul hNp.le]
    conv_lhs => arg 1; rw [← rpow_one (N : ℝ)]
    rw [← rpow_add hNp]; congr 1; norm_num
  have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 200) := one_le_rpow hN1' (by norm_num)
  rw [hprod, max_eq_right hge1]
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) ^ ((3 : ℝ) / 200)) := Real.log_nonneg hge1
  have hlog_le : Real.log ((N : ℝ) ^ ((3 : ℝ) / 200)) ≤
      (3 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 100)) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
      linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hNp ((1 : ℝ) / 100))]
    rw [Real.log_rpow hNp] at h1 ⊢; linarith
  have hsq : (Real.log ((N : ℝ) ^ ((3 : ℝ) / 200))) ^ 2 ≤
      (9 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100) := by
    calc (Real.log ((N : ℝ) ^ ((3 : ℝ) / 200))) ^ 2
        ≤ ((3 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = (9 / 4 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ (2 : ℕ) := by ring
      _ = (9 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100) := by
          rw [← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le]; congr 2; norm_num
  have hcomb : ρ * ((9 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100)) =
      (9 / 4 : ℝ) * (N : ℝ) ^ (-(191 : ℝ) / 300) := by
    dsimp only [ρ]
    calc (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 100) * ((9 / 4 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100))
        = (9 / 4 : ℝ) * ((N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 100) * (N : ℝ) ^ ((2 : ℝ) / 100)) := by ring
      _ = (9 / 4 : ℝ) * (N : ℝ) ^ (-(191 : ℝ) / 300) := by
          rw [← rpow_add hNp]; congr 2; norm_num
  exact ((mul_le_mul_of_nonneg_left hsq hρ0.le).trans_eq hcomb).trans hcross_ev

private lemma dyson_err_le_of_rpow {N : ℕ} (hN : 1 ≤ N) {C_gap T C_256 η_s τ : ℝ}
    (hCgap : 0 < C_gap) (hT0 : 0 < T) (hC256 : 0 < C_256) (hηs : 0 < η_s)
    (hstep_le1 : dysonStepConst C_gap / (T / 5) ^ 3 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1)
    (hmos_le : dysonMoserConst C_gap * T ^ (-(3 : ℝ) / 2 + 3 / 64) / (η_s / 2) *
      (N : ℝ) ^ (-(1477 : ℝ) / 4800) ≤ τ / 2)
    (hbad_le : (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) / (η_s / 2) *
      (N : ℝ) ^ (-(473 : ℝ) / 384) ≤ τ / 2) :
    let η : ℝ := (η_s / 2) * (N : ℝ) ^ (-(2 : ℝ) / 3)
    (dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
        T ^ (-(3 : ℝ) / 2 + 3 / 64) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100) +
      dysonBadErrTerm C_gap N T (C_256 * (N : ℝ) ^ 258) ((N : ℝ) ^ (-(1000 : ℝ)))) / η ≤ τ := by
  intro η
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have ht1 : dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
      T ^ (-(3 : ℝ) / 2 + 3 / 64) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100) / η ≤ τ / 2 := by
    have heq : dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
        T ^ (-(3 : ℝ) / 2 + 3 / 64) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100) / η =
        dysonMoserConst C_gap * T ^ (-(3 : ℝ) / 2 + 3 / 64) / (η_s / 2) *
          (N : ℝ) ^ (-(1477 : ℝ) / 4800) := by
      dsimp only [η]
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((N : ℝ) ^ (-(2 : ℝ) / 3)),
        ← rpow_neg hNp.le]
      calc dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
            T ^ (-(3 : ℝ) / 2 + 3 / 64) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100) / (η_s / 2) *
            (N : ℝ) ^ (-(-(2 : ℝ) / 3))
          = (dysonMoserConst C_gap * T ^ (-(3 : ℝ) / 2 + 3 / 64) / (η_s / 2)) *
            ((N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100) *
              (N : ℝ) ^ (-(-(2 : ℝ) / 3))) := by ring
        _ = (dysonMoserConst C_gap * T ^ (-(3 : ℝ) / 2 + 3 / 64) / (η_s / 2)) *
            (N : ℝ) ^ (-(1477 : ℝ) / 4800) := by
            rw [← rpow_add hNp, ← rpow_add hNp]; congr 2; norm_num
    rw [heq]; exact hmos_le
  have ht2 : dysonBadErrTerm C_gap N T (C_256 * (N : ℝ) ^ 258) ((N : ℝ) ^ (-(1000 : ℝ))) /
      η ≤ τ / 2 := by
    rw [dysonBadErrTerm_def]
    have hq_le : dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3) ≤ 1 := by
      have h := hstep_le1
      rw [rpow_neg_one] at h
      rwa [show dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3) =
        dysonStepConst C_gap / (T / 5) ^ 3 * (N : ℝ)⁻¹ by ring]
    have hq_nn : 0 ≤ dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3) := by
      have := dysonStepConst_pos hCgap; positivity
    have hfac5 : 5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) ≤ 10 := by
      have hp : (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62 ≤ 1 :=
        pow_le_one₀ hq_nn hq_le
      linarith
    have hsqrt : Real.sqrt (C_256 * (N : ℝ) ^ 258 * (N : ℝ) ^ (-(1000 : ℝ))) =
        Real.sqrt C_256 * (N : ℝ) ^ (-(371 : ℝ)) := by
      rw [mul_assoc, ← rpow_natCast (N : ℝ) 258, ← rpow_add hNp,
        show (258 : ℕ) + -(1000 : ℝ) = -(742 : ℝ) by norm_num, sqrt_mul hC256.le,
        sqrt_eq_rpow ((N : ℝ) ^ _), ← rpow_mul hNp.le]; congr 2; norm_num
    have hinner : 5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) *
        ((2 * (N : ℝ)) ^ 128 * Real.sqrt (C_256 * (N : ℝ) ^ 258 * (N : ℝ) ^ (-(1000 : ℝ)))) ≤
        (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) * (N : ℝ) ^ (-(243 : ℝ)) := by
      rw [hsqrt, mul_pow, show (2 : ℝ) ^ 128 * (N : ℝ) ^ 128 *
            (Real.sqrt C_256 * (N : ℝ) ^ (-(371 : ℝ))) =
          ((2 : ℝ) ^ 128 * Real.sqrt C_256) *
            ((N : ℝ) ^ (128 : ℕ) * (N : ℝ) ^ (-(371 : ℝ))) by ring,
        ← rpow_natCast (N : ℝ) 128, ← rpow_add hNp,
        show (128 : ℕ) + -(371 : ℝ) = -(243 : ℝ) by norm_num, ← mul_assoc]
      have h5' : 5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) *
          ((2 : ℝ) ^ 128 * Real.sqrt C_256) ≤ 10 * (2 : ℝ) ^ 128 * Real.sqrt C_256 := by
        rw [mul_assoc (10 : ℝ)]
        exact mul_le_mul_of_nonneg_right hfac5 (by positivity)
      exact mul_le_mul_of_nonneg_right h5' (rpow_nonneg hNp.le _)
    have hrpow_le : (5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) *
          ((2 * (N : ℝ)) ^ 128 *
            Real.sqrt (C_256 * (N : ℝ) ^ 258 * (N : ℝ) ^ (-(1000 : ℝ))))) ^ ((1 : ℝ) / 128) ≤
        (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) *
          (N : ℝ) ^ (-(243 : ℝ) / 128) := by
      calc _ ≤ ((10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) *
              (N : ℝ) ^ (-(243 : ℝ))) ^ ((1 : ℝ) / 128) :=
            rpow_le_rpow (by positivity) hinner (by norm_num)
        _ = (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) *
              ((N : ℝ) ^ (-(243 : ℝ))) ^ ((1 : ℝ) / 128) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) *
              (N : ℝ) ^ (-(243 : ℝ) / 128) := by
            rw [← rpow_mul hNp.le]; congr 2; norm_num
    calc _ ≤ ((10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) *
            (N : ℝ) ^ (-(243 : ℝ) / 128)) / η :=
          div_le_div_of_nonneg_right hrpow_le hη_pos.le
      _ = (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) / (η_s / 2) *
            (N : ℝ) ^ (-(473 : ℝ) / 384) := by
          dsimp only [η]
          rw [div_mul_eq_div_div, mul_div_right_comm,
            div_eq_mul_inv _ ((N : ℝ) ^ (-(2 : ℝ) / 3)), ← rpow_neg hNp.le, mul_assoc,
            ← rpow_add hNp]; congr 2; norm_num
      _ ≤ τ / 2 := hbad_le
  rw [add_div]; linarith

/-- **Diagonal-adjusted Gaussian to GOE edge-CDF comparison**: rescales
`diagAdjVariance S c₂ c₃` to `rescaledAdjVariance S c₂ c₃ =
ouVarianceMatrix (baseDivVariance S c₁ c₂ c₃) T` and invokes `discrete_dyson_edge_relaxation`. -/
theorem gauss_diagAdj_to_goe_cdf {c₁ c₂ c₃ u η_s τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hηs : 0 < η_s) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (hN : 0 < N),
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (gaussianMatrixMeasure N).real {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤
              u - η_s} - τ ≤
          (gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)).real {x | (N : ℝ) ^ ((2 : ℝ) / 3) *
            (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤ u} ∧
        (gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)).real {x | (N : ℝ) ^ ((2 : ℝ) / 3) *
            (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤ u} ≤
          (gaussianMatrixMeasure N).real {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤
              u + η_s} + τ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set a_c : ℝ := divisibleConst c₁ c₂ / 2
  set b_c : ℝ := 4 * (c₃ + 2 * c₂)
  have ha_c : 0 < a_c := by dsimp only [a_c]; rw [divisibleConst_def]; positivity
  have hab_c : a_c ≤ b_c := by
    dsimp only [a_c, b_c]; rw [divisibleConst_def]; linarith [min_le_right c₁ (2 * c₂)]
  have hb_c : 0 < b_c := ha_c.trans_le hab_c
  set T : ℝ := -Real.log (1 - twDivisTime₁ c₁ c₂)
  have hT_props : 0 < T ∧ T ≤ 1 := by
    have h := ouVarianceMatrix_baseDivVariance (N := 1) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (c₃ := c₃) hc₁ hc₂
    exact ⟨h.1, h.2.1⟩
  have hT0 : 0 < T := hT_props.1
  have hT1 : T ≤ 1 := hT_props.2
  set C_gap : ℝ := (3 * Real.pi) ^ ((2 : ℝ) / 3)
  have hCgap : 0 < C_gap := rpow_pos_of_pos (by positivity) _
  obtain ⟨N_rigH, _, hRigH_all⟩ := ouVarianceMatrix_rigidity_and_dysonRigidityEvent
    (c₁ := a_c) (c₂ := b_c) (c₃ := 1) (ε_rig := 1 / 100) (D := 1000)
    ha_c hab_c zero_le_one (by norm_num) (by norm_num)
  obtain ⟨N_rigW, _, hRigW_all⟩ := goeScaledMatrix_rigidity_and_dysonRigidityEvent
    (ε_rig := 1 / 100) (D := 1000) (by norm_num) (by norm_num)
  obtain ⟨C_256, hC256, hMom_all⟩ :=
    ouVarianceMatrix_and_goeScaledMatrix_l2_opNorm_moment_explicit 256 hb_c
  obtain ⟨N_init, _, hInit_all⟩ := integral_dysonMomentPow_one_64_gauss_goe_le
    (c₁ := a_c) (c₂ := b_c) (c₃ := 1) (ε_rig := 1 / 100) ha_c hab_c zero_le_one (by norm_num)
  set K_mos : ℝ := dysonMoserConst C_gap * T ^ (-(3 : ℝ) / 2 + 3 / 64) / (η_s / 2)
  set K_bad : ℝ := (10 * (2 : ℝ) ^ 128 * Real.sqrt C_256) ^ ((1 : ℝ) / 128) / (η_s / 2)
  set K_step : ℝ := dysonStepConst C_gap / (T / 5) ^ 3
  have hev : ∀ᶠ N : ℕ in atTop,
      (2 + |u|) * (c₃ + 2 * c₂) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ η_s / 2 ∧
      (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 100) ≤ C_gap ∧
      (9 / 4 : ℝ) * (N : ℝ) ^ (-(191 : ℝ) / 300) ≤ dysonCrossoverConst C_gap * T ^ 2 ∧
      K_step * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 ∧
      K_mos * (N : ℝ) ^ (-(1477 : ℝ) / 4800) ≤ τ / 2 ∧
      K_bad * (N : ℝ) ^ (-(473 : ℝ) / 384) ≤ τ / 2 := by
    have hcr_pos : 0 < dysonCrossoverConst C_gap * T ^ 2 :=
      mul_pos (dysonCrossoverConst_pos hCgap) (sq_pos_of_pos hT0)
    filter_upwards
      [eventually_mul_rpow_neg_le (C := (2 + |u|) * (c₃ + 2 * c₂)) (α := 1 / 3)
         (τ := η_s / 2) (by norm_num) (by positivity),
       eventually_mul_rpow_neg_le (C := 1) (α := 2 / 3 - 1 / 100) (τ := C_gap)
         (by norm_num) hCgap,
       eventually_mul_rpow_neg_le (C := 9 / 4) (α := 191 / 300)
         (τ := dysonCrossoverConst C_gap * T ^ 2) (by norm_num) hcr_pos,
       eventually_mul_rpow_neg_le (C := K_step) (α := 1) (τ := 1) zero_lt_one zero_lt_one,
       eventually_mul_rpow_neg_le (C := K_mos) (α := 1477 / 4800) (τ := τ / 2)
         (by norm_num) (by positivity),
       eventually_mul_rpow_neg_le (C := K_bad) (α := 473 / 384) (τ := τ / 2)
         (by norm_num) (by positivity)] with N a1 a2 a3 a4 a5 a6
    exact ⟨by rwa [show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 by ring] at a1,
      by rwa [one_mul, show -((2 : ℝ) / 3 - 1 / 100) = -(2 : ℝ) / 3 + 1 / 100 by ring] at a2,
      by rwa [show -((191 : ℝ) / 300) = -(191 : ℝ) / 300 by ring] at a3, a4,
      by rwa [show -((1477 : ℝ) / 4800) = -(1477 : ℝ) / 4800 by ring] at a5,
      by rwa [show -((473 : ℝ) / 384) = -(473 : ℝ) / 384 by ring] at a6⟩
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp hev
  let N_div := max 2 (Nat.ceil (c₃ + 2 * c₂))
  let N_all := max (max N_div N_ev) (max (max N_rigH N_rigW) N_init)
  refine ⟨N_all, by omega, ?_⟩
  intro N hN_ge hN S hS_sym hS_diag hS_row hS_lb hS_ub
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_div : N_div ≤ N := by omega
  have hN_ev' : N_ev ≤ N := by omega
  have hN_rigH : N_rigH ≤ N := by omega
  have hN_rigW : N_rigW ≤ N := by omega
  have hN_init : N_init ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hscale, hρC, hcross_ev, hstep_le1, hmos_le, hbad_le⟩ := hN_ev N hN_ev'
  set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  set α : ℝ := 1 + (c₃ + 2 * c₂) / (N : ℝ)
  set c : ℝ := Real.sqrt α
  obtain ⟨hc_pos, hresc_shift_lo, hresc_shift_hi⟩ :=
    diagAdj_scale_shift_bounds hN1 hc₂ hc₃ hηs hscale
  have hscale_eq :
      (gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)).real
        {x | realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ ≤ 2 + u * η₁} =
      (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) ⟨0, hN⟩ ≤ (2 + u * η₁) / c} := by
    have hmap := gaussEnsembleMeasure_diagAdj_scale_map hN1 hc₁ hc₁₂ hc₃ hS_diag hS_row hS_lb
    have hm_sc : Measurable (fun y : GoeUpTri N → ℝ ↦ fun p ↦ c * y p) :=
      Measurable.of_eval fun p ↦ measurable_const.mul (measurable_pi_apply p)
    have hcont : Continuous (fun x : GoeUpTri N → ℝ ↦
        realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩) :=
      (continuous_apply (⟨0, hN⟩ : Fin N)).comp
        ((continuous_realSortedEigenvalues N).comp (continuous_symmRealMatrixOfCoords N))
    have hset_m : MeasurableSet
        {x : GoeUpTri N → ℝ |
          realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ ≤ 2 + u * η₁} :=
      measurableSet_le hcont.measurable measurable_const
    rw [hmap, Measure.real_def, Measure.map_apply hm_sc hset_m, ← Measure.real_def]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [symmRealMatrixOfCoords_const_mul,
      realSortedEigenvalues_smul_of_nonneg (isHermitian_symmRealMatrixOfCoords y) hc_pos.le,
      le_div_iff₀' hc_pos]
  set S₀ := baseDivVariance S c₁ c₂ c₃
  have hOU_eq : ouVarianceMatrix S₀ T = rescaledAdjVariance S c₂ c₃ :=
    (ouVarianceMatrix_baseDivVariance S hc₁ hc₂).2.2
  have hS₀_sym : S₀.IsSymm := baseDivVariance_isSymm hS_sym c₁ c₂ c₃
  obtain ⟨hS₀_row, hS₀_off, hS₀_diag⟩ :=
    baseDivVariance_bounds hc₁ hc₁₂ hc₃ hN_div hS_diag hS_row hS_lb hS_ub
  have hS₀_all (i j : Fin N) : a_c / (N : ℝ) ≤ S₀ i j ∧ S₀ i j ≤ b_c / (N : ℝ) := by
    by_cases h : i = j
    · subst h
      refine ⟨?_, (hS₀_diag i).2⟩
      rw [show a_c / (N : ℝ) = divisibleConst c₁ c₂ / (2 * (N : ℝ)) by dsimp only [a_c]; ring]
      exact baseDivVariance_diag_ge hc₁ hc₁₂ hc₃ hN_div hS_diag hS_row i
    · refine ⟨?_, (hS₀_off i j h).2⟩
      rw [show a_c / (N : ℝ) = divisibleConst c₁ c₂ / (2 * (N : ℝ)) by dsimp only [a_c]; ring]
      exact (hS₀_off i j h).1
  set ρ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 100)
  set M_256 : ℝ := C_256 * (N : ℝ) ^ 258
  set p_bad : ℝ := (N : ℝ) ^ (-(1000 : ℝ))
  set L₂ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 100)
  have hρ0 : 0 < ρ := rpow_pos_of_pos hNp _
  have hcross := dyson_crossover_of_rpow hN1 hcross_ev
  obtain ⟨⟨_, hMomW⟩, hMomH_raw⟩ := hMom_all hN1
  have hMomH (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256 ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤
        M_256 :=
    (hMomH_raw (fun i j ↦ ⟨(div_nonneg ha_c.le hNp.le).trans (hS₀_all i j).1,
      (hS₀_all i j).2⟩) ht.1).2
  have hRigH (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real
        {x | symmRealMatrixOfCoords x ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad :=
    (hRigH_all hN_rigH hS₀_sym (fun i ↦ (hS₀_diag i).1) hS₀_row
      (fun i j _ ↦ (hS₀_all i j).1) (fun i j ↦ (hS₀_all i j).2) ht.1).2
  have hRigW : (gaussianMatrixMeasure N).real
      {g | goeScaledMatrix N g ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad :=
    (hRigW_all hN_rigW).2
  have hInit : ∫ p : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ),
      dysonMomentPow 1 64 (fun i ↦
        realSortedEigenvalues (symmRealMatrixOfCoords p.1) i -
          realSortedEigenvalues (goeScaledMatrix N p.2) i)
      ∂((gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N)) ≤ L₂ ^ 128 :=
    hInit_all hN_init hS₀_sym (fun i ↦ (hS₀_diag i).1) hS₀_row
      (fun i j _ ↦ (hS₀_all i j).1) (fun i j ↦ (hS₀_all i j).2)
  set η : ℝ := (η_s / 2) * η₁
  have hη_pos : 0 < η := by dsimp only [η, η₁]; positivity
  have herr_le :
      (dysonMoserConst C_gap * (N : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 64) *
          T ^ (-(3 : ℝ) / 2 + 3 / 64) * L₂ +
        dysonBadErrTerm C_gap N T M_256 p_bad) / η ≤ τ :=
    dyson_err_le_of_rpow hN1 hCgap hT0 hC256 hηs hstep_le1 hmos_le hbad_le
  have heq_adj :
      {x : GoeUpTri N → ℝ | (N : ℝ) ^ ((2 : ℝ) / 3) *
        (realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ - 2) ≤ u} =
      {x : GoeUpTri N → ℝ |
        realSortedEigenvalues (symmRealMatrixOfCoords x) ⟨0, hN⟩ ≤ 2 + u * η₁} :=
    Set.ext fun x ↦ scaled_eig_le_iff hN _ u
  have heq_goe (w : ℝ) :
      {g : Fin N × Fin N → ℝ | (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ w} =
      {g : Fin N × Fin N → ℝ |
        realSortedEigenvalues (goeScaledMatrix N g) ⟨0, hN⟩ ≤ 2 + w * η₁} :=
    Set.ext fun g ↦ by
      simp only [Set.mem_ofPred_eq, eigenvalues₀_goeScaledMatrix_eq_realSorted hN g]
      exact scaled_eig_le_iff hN _ w
  rw [heq_adj, hscale_eq, heq_goe, heq_goe]
  constructor
  · have hrel := (PaperLib.Probability.RandomMatrixUniversality.discrete_dyson_edge_relaxation
      hN2 (div_pos ha_c hNp)
      (div_le_div_of_nonneg_right hab_c hNp.le) hS₀_all hT0 hT1 hCgap hρ0 hρC
      (by dsimp only [M_256]; positivity) (by dsimp only [p_bad]; positivity)
      (by dsimp only [L₂]; positivity) hcross hMomH hMomW hRigH hRigW hInit
      ⟨0, hN⟩ (2 + (u - η_s / 2) * η₁) η hη_pos).2
    rw [hOU_eq] at hrel
    have hsub_eq : 2 + (u - η_s / 2) * η₁ - η = 2 + (u - η_s) * η₁ := by dsimp only [η]; ring
    rw [hsub_eq] at hrel
    have hmono : (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) ⟨0, hN⟩ ≤
          2 + (u - η_s / 2) * η₁} ≤
      (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) ⟨0, hN⟩ ≤ (2 + u * η₁) / c} :=
      measureReal_mono fun y hy ↦ (Set.mem_ofPred_eq.mp hy).trans hresc_shift_lo
    linarith
  · have hrel := (PaperLib.Probability.RandomMatrixUniversality.discrete_dyson_edge_relaxation
      hN2 (div_pos ha_c hNp)
      (div_le_div_of_nonneg_right hab_c hNp.le) hS₀_all hT0 hT1 hCgap hρ0 hρC
      (by dsimp only [M_256]; positivity) (by dsimp only [p_bad]; positivity)
      (by dsimp only [L₂]; positivity) hcross hMomH hMomW hRigH hRigW hInit
      ⟨0, hN⟩ (2 + (u + η_s / 2) * η₁) η hη_pos).1
    rw [hOU_eq] at hrel
    have hadd_eq : 2 + (u + η_s / 2) * η₁ + η = 2 + (u + η_s) * η₁ := by dsimp only [η]; ring
    rw [hadd_eq] at hrel
    have hmono : (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) ⟨0, hN⟩ ≤ (2 + u * η₁) / c} ≤
      (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).real
        {y | realSortedEigenvalues (symmRealMatrixOfCoords y) ⟨0, hN⟩ ≤
          2 + (u + η_s / 2) * η₁} :=
      measureReal_mono fun y hy ↦ (Set.mem_ofPred_eq.mp hy).trans hresc_shift_hi
    linarith

/-! ### 3. Finite-`N` Wigner-to-GOE Edge CDF Sandwich -/

/-- **Uniform finite-`N` Wigner-to-GOE edge CDF sandwich**: chains truncation (`H ↔ H₁`),
the three-stage Poisson bridge (`H₁ ↔ H_adj`), and Gaussian divisibility / Dyson relaxation
(`H_adj ↔ GOE`). -/
theorem real_wigner_edge_cdf_sandwich_goe {c₁ c₂ c₃ ε M s η_s τ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hηs : 0 < η_s) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (hN : 0 < N),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix (Fin N) (Fin N) ℂ}
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        IsRealSymmetricEnsemble H →
        (∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P) →
        (∀ i j : Fin N,
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) →
        (gaussianMatrixMeasure N).real {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤
              s - η_s} - τ ≤
          P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ∧
        P.real {ω | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((hW.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤ s} ≤
          (gaussianMatrixMeasure N).real {g | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp [hN]⟩ - 2) ≤
              s + η_s} + τ := by
  have hc₁' : 0 < c₁ / 2 := half_pos hc₁
  have hc₁₂' : c₁ / 2 ≤ c₂ := by linarith
  have hc₃' : 0 ≤ c₃ + 1 := by linarith
  have hφ0 : 0 < edgeTruncExp ε := edgeTruncExp_pos hε
  have hφ1 : edgeTruncExp ε < 1 / 4 := edgeTruncExp_lt_quarter hε
  have hM₄ : 0 < 16 * (M + 1) := by positivity
  have hη3 : 0 < η_s / 3 := by positivity
  have hτ3 : 0 < τ / 3 := by positivity
  obtain ⟨N_tr, hNtr1, hTr⟩ := trunc_cdf_sandwich hc₁ hc₁₂ hc₃ hε hM
    (s := s) (η_s := η_s / 3) (τ := τ / 3) hη3 hτ3
  obtain ⟨N_bL, _, hBrL⟩ := cdf_H1_to_Hadj hc₁' hc₁₂' hc₃' hφ0 hφ1 hM₄
    (u := s - η_s / 3) (η_s := η_s / 3) (τ := τ / 3) hη3 hτ3
  obtain ⟨N_bU, _, hBrU⟩ := cdf_H1_to_Hadj hc₁' hc₁₂' hc₃' hφ0 hφ1 hM₄
    (u := s + η_s / 3) (η_s := η_s / 3) (τ := τ / 3) hη3 hτ3
  obtain ⟨N_gL, _, hGoL⟩ := gauss_diagAdj_to_goe_cdf hc₁' hc₁₂' hc₃'
    (u := s - 2 * (η_s / 3)) (η_s := η_s / 3) (τ := τ / 3) hη3 hτ3
  obtain ⟨N_gU, _, hGoU⟩ := gauss_diagAdj_to_goe_cdf hc₁' hc₁₂' hc₃'
    (u := s + 2 * (η_s / 3)) (η_s := η_s / 3) (τ := τ / 3) hη3 hτ3
  refine ⟨max N_tr (max (max N_bL N_bU) (max N_gL N_gU)), by omega, ?_⟩
  intro N hN_ge hN Ω _ P H hW hsym hmem hmom
  obtain ⟨hW₁, hsym₁, hB₁, h4₁, htr_lo, htr_hi⟩ := hTr (by omega) hN hW hsym hmem hmom
  have hW₁_def := (isAsymptoticWignerMatrix_def _ P (c₁ / 2) c₂ (c₃ + 1)).mp hW₁
  set S : Matrix (Fin N) (Fin N) ℝ :=
    fun i j ↦ ∫ ω, ‖twTruncWigMat₁ H P (edgeTruncExp ε) ω i j‖ ^ 2 ∂P
  have hS_sym : S.IsSymm := by
    ext i j; simp only [S]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hji : star (twTruncWigMat₁ H P (edgeTruncExp ε) ω j i) =
        twTruncWigMat₁ H P (edgeTruncExp ε) ω i j := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (hW₁_def.2.2.2.1 ω) i) j
    rw [← norm_star (twTruncWigMat₁ H P (edgeTruncExp ε) ω j i), hji]
  have hS_diag (i : Fin N) : 0 ≤ S i i := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_row := hW₁_def.2.2.2.2.2.2.2.2.1
  have hS_lb := hW₁_def.2.2.2.2.2.2.2.2.2.1
  have hS_ub := hW₁_def.2.2.2.2.2.2.2.2.2.2
  have hbr_lo := (hBrL (by omega) hN hW₁ hsym₁ hB₁ h4₁).1
  have hbr_hi := (hBrU (by omega) hN hW₁ hsym₁ hB₁ h4₁).2
  have hgo_lo := (hGoL (by omega) hN hS_sym hS_diag hS_row hS_lb hS_ub).1
  have hgo_hi := (hGoU (by omega) hN hS_sym hS_diag hS_row hS_lb hS_ub).2
  rw [show s - η_s / 3 - η_s / 3 = s - 2 * (η_s / 3) by ring] at hbr_lo
  rw [show s + η_s / 3 + η_s / 3 = s + 2 * (η_s / 3) by ring] at hbr_hi
  rw [show s - 2 * (η_s / 3) - η_s / 3 = s - η_s by ring] at hgo_lo
  rw [show s + 2 * (η_s / 3) + η_s / 3 = s + η_s by ring] at hgo_hi
  exact ⟨by linarith, by linarith⟩

/-! ### 4. standard Lean axioms Tracy--Widom `F₁` Edge Universality and Corollaries -/

/-- **Tracy--Widom `F₁` edge universality for real symmetric asymptotic Wigner matrices (in standard
Lean axioms)**: for any sequence of real symmetric asymptotic Wigner matrices `(H N, P N)`
with uniform
variance parameters `(c₁, c₂, c₃)` and uniform `(4 + ε)`-th moments `≤ M`, the edge-rescaled
largest eigenvalue `N^{2/3} (λ_max(H_N) - 2)` converges in distribution to the GOE Tracy--Widom
law `F₁(s) = airyHankelCdf s`. -/
theorem tracy_widom_goe_edge_universality_zfc {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (airyHankelCdf s)) := by
  obtain ⟨hc₁, hc₁₂, hc₃, _⟩ := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 Nat.one_pos)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η_s, hηs_pos, hηs_cont⟩ :=
    Metric.continuousAt_iff.mp continuous_airyHankelCdf.continuousAt (δ / 3) (by positivity)
  have hF_plus : |airyHankelCdf (s + η_s / 2) - airyHankelCdf s| < δ / 3 := by
    have h := hηs_cont (x := s + η_s / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hηs_pos)]; linarith)
    simpa [Real.dist_eq] using h
  have hF_minus : |airyHankelCdf (s - η_s / 2) - airyHankelCdf s| < δ / 3 := by
    have h := hηs_cont (x := s - η_s / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hηs_pos)]; linarith)
    simpa [Real.dist_eq] using h
  obtain ⟨N_sw, _, hSw⟩ := real_wigner_edge_cdf_sandwich_goe hc₁ hc₁₂ hc₃ hε hM
    (s := s) (η_s := η_s / 2) (τ := δ / 3) (half_pos hηs_pos) (by positivity)
  obtain ⟨N_hi, hGOE_hi⟩ := Metric.tendsto_atTop.mp
    (goe_tracy_widom_edge_law_zfc (s + η_s / 2)) (δ / 3) (by positivity)
  obtain ⟨N_lo, hGOE_lo⟩ := Metric.tendsto_atTop.mp
    (goe_tracy_widom_edge_law_zfc (s - η_s / 2)) (δ / 3) (by positivity)
  refine ⟨max N_sw (max N_hi N_lo), fun n hn ↦ ?_⟩
  have hn1 : N_sw ≤ n + 1 := by omega
  obtain ⟨hlo, hhi⟩ := hSw hn1 (Nat.succ_pos n) (hW (n + 1) (Nat.succ_pos n))
    (hsym (n + 1) (Nat.succ_pos n)) (hmem (n + 1) (Nat.succ_pos n))
    (hmom (n + 1) (Nat.succ_pos n))
  have hG_hi := hGOE_hi n (by omega)
  have hG_lo := hGOE_lo n (by omega)
  rw [Real.dist_eq, abs_lt] at hG_hi hG_lo ⊢
  simp only [Nat.cast_add, Nat.cast_one] at hlo hhi
  constructor
  · linarith [(abs_lt.mp hF_minus).1, hG_lo.1, hlo]
  · linarith [(abs_lt.mp hF_plus).2, hG_hi.2, hhi]

/-- **Lower-edge `TW₁` universality (under standard Lean axioms)**: `N^{2/3} (-λ_min(H_N) - 2) →
airyHankelCdf s`. -/
theorem tracy_widom_goe_lower_edge_universality_zfc {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (hmem : ∀ N, 0 < N → ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N))
    (hmom : ∀ N, 0 < N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (airyHankelCdf s)) := by
  have hneg := tracy_widom_goe_edge_universality_zfc P (fun N ω ↦ -H N ω) hε hM
    (fun N hN ↦ (hW N hN).neg) (fun N hN ↦ (hsym N hN).neg)
    (fun N hN i j ↦ (hmem N hN i j).neg.ae_eq (.of_forall fun ω ↦ by simp))
    (fun N hN i j ↦ by
      simpa only [Matrix.neg_apply, mul_neg, norm_neg] using hmom N hN i j) s
  refine hneg.congr fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have heig := ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀_neg_zero
    (Nat.succ_pos n)
  have heq : (((hW (n + 1) (Nat.succ_pos n)).neg.isHermitian ω).eigenvalues₀ ⟨0, by simp⟩) =
      -((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ := by
    simpa [Nat.add_sub_cancel] using heig
  rw [heq]

/-- **Subexponential real symmetric edge universality (under standard Lean axioms)**: uniform
subexponential
entry tails imply convergence to `airyHankelCdf s`. -/
theorem tracy_widom_goe_of_subexp_tail_zfc {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₁ c₂ c₃ ϑ B : ℝ} (hϑ : 0 < ϑ) (hB : 0 < B)
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hsym : ∀ N, 0 < N → IsRealSymmetricEnsemble (H N))
    (htail : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (airyHankelCdf s)) := by
  have hG : 0 < B * Real.Gamma ((4 + 1 : ℝ) / ϑ + 1) :=
    mul_pos hB (Real.Gamma_pos_of_pos (by positivity))
  refine tracy_widom_goe_edge_universality_zfc P H zero_lt_one hG hW hsym ?_ ?_ s
  · intro N hN i j
    have hdef := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)
    have _ : IsProbabilityMeasure (P N) := hdef.2.2.2.2.2.1.isProbabilityMeasure
    exact (htail N hN i j).memLp_of_pos
      (measurable_const.mul (hdef.2.2.2.2.1 i j)).aemeasurable (by norm_num)
  · intro N hN i j
    have hdef := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)
    have _ : IsProbabilityMeasure (P N) := hdef.2.2.2.2.2.1.isProbabilityMeasure
    exact (htail N hN i j).integral_norm_rpow_le
      (measurable_const.mul (hdef.2.2.2.2.1 i j)).aemeasurable (by norm_num)

end ProbabilityTheory
