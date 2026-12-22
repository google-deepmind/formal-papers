module

public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Exact Semidefinite Strong Duality for the Gelbrich Covariance Ball

Building directly on the canonical covariance Gelbrich ball `MeasureTheory.gelbrichCovBall`
(`PaperLib.MeasureTheory.OptimalTransport.GelbrichBall`), this module develops:

1. **Zero-radius singleton collapse, trace attainment, and explicit trace inequality**:
   `Optimization.mem_gelbrichCovBall_iff_trace`,
   `Optimization.gelbrichCovBall_zero_eq_singleton`, and
   `Optimization.exists_mem_gelbrichCovBall_trace_ge` (used for boundedness of compatible
   ambiguity parameter sets).
2. **Gelbrich LMI dual feasibility and weak duality**:
   `Optimization.IsGelbrichDualFeasible`, `Optimization.isGelbrichDualFeasible_def`,
   `Optimization.isGelbrichDualFeasible_iff`,
   `Optimization.isGelbrichDualFeasible_iff_of_nonempty`, and
   `Optimization.trace_mul_le_gelbrichCovBallDual`.
3. **Exact Gelbrich semidefinite strong duality for arbitrary PSD centers**:
   `Optimization.sSup_trace_mul_gelbrichCovBall_eq_sInf_lmi` for every `0 < ε` and arbitrary
   positive semidefinite `S_hat, Z : Matrix q q ℝ` (including singular `S_hat` and degenerate
   rank-deficient eigenspaces, where the dual infimum may be attained on the spectral boundary
   `γ = λ_max(Z)`), proved under standard Lean axioms.

## Main declarations

- `Optimization.mem_gelbrichCovBall_iff_trace`,
  `Optimization.gelbrichCovBall_zero_eq_singleton`,
  `Optimization.exists_mem_gelbrichCovBall_trace_ge`.
- `Optimization.IsGelbrichDualFeasible`, `Optimization.isGelbrichDualFeasible_def`,
  `Optimization.isGelbrichDualFeasible_iff`,
  `Optimization.isGelbrichDualFeasible_iff_of_nonempty`.
- `Optimization.trace_mul_le_gelbrichCovBallDual`,
  `Optimization.sSup_trace_mul_gelbrichCovBall_eq_sInf_lmi`.

## Formalization notes

None.

## References

* Robert D. McAllister, Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive
  Control: Closed-loop Guarantees and Scalable Algorithms*, arXiv:2309.12758 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius

namespace Optimization

section FintypeHelpers

variable {q : Type*} [Fintype q]

local instance instNonUnitalCFCMatrixReal :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix q q ℝ) IsSelfAdjoint := by
  classical
  infer_instance

local instance instNonnegSpectrumMatrixReal :
    NonnegSpectrumClass ℝ (Matrix q q ℝ) := by
  classical
  infer_instance

private lemma posSemidef_self_mul_transpose {m n : Type*} [Fintype n]
    (L : Matrix m n ℝ) : (L * Lᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L

private lemma posSemidef_cfc_sqrt (X : Matrix q q ℝ) : (CFC.sqrt X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)

private lemma transpose_cfc_sqrt (X : Matrix q q ℝ) : (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_cfc_sqrt X).isHermitian.eq

private lemma cfc_sqrt_mul_self_of_posSemidef {X : Matrix q q ℝ} (hX : X.PosSemidef) :
    CFC.sqrt X * CFC.sqrt X = X :=
  CFC.sqrt_mul_sqrt_self X hX.nonneg

private lemma cfc_sqrt_sq_of_posSemidef {X : Matrix q q ℝ} (hX : X.PosSemidef) :
    CFC.sqrt (X * X) = X := by
  have hsymm : Xᵀ = X := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have hXX : (X * X).PosSemidef := by
    simpa only [hsymm] using posSemidef_self_mul_transpose X
  exact (CFC.sqrt_eq_iff (X * X) X hXX.nonneg hX.nonneg).mpr rfl

private lemma trace_nonneg_of_posSemidef {X : Matrix q q ℝ} (hX : X.PosSemidef) :
    0 ≤ X.trace := by
  have hS : (CFC.sqrt X)ᵀ * CFC.sqrt X = X := by
    rw [transpose_cfc_sqrt, cfc_sqrt_mul_self_of_posSemidef hX]
  rw [← hS, ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  exact sq_nonneg _

private lemma exists_gamma_ge_of_pos_eigenweight {ε lmax : ℝ} {lam a : q → ℝ} {i₀ : q}
    (hε : 0 < ε) (hlmax : 0 < lmax) (ha : ∀ j, 0 ≤ a j) (hi₀ : lam i₀ = lmax)
    (hai₀ : 0 < a i₀) :
    ∃ γ₁ > lmax, ε ^ 2 ≤ ∑ j : q, (lam j ^ 2 / (γ₁ - lam j) ^ 2) * a j := by
  let γ₁ := lmax + lmax * Real.sqrt (a i₀) / ε
  have hstep : 0 < lmax * Real.sqrt (a i₀) / ε :=
    div_pos (mul_pos hlmax (Real.sqrt_pos.mpr hai₀)) hε
  refine ⟨γ₁, by linarith, ?_⟩
  have hterm : (lam i₀ ^ 2 / (γ₁ - lam i₀) ^ 2) * a i₀ = ε ^ 2 := by
    have hsub : γ₁ - lam i₀ = lmax * Real.sqrt (a i₀) / ε := by
      change lmax + lmax * Real.sqrt (a i₀) / ε - lam i₀ = _; rw [hi₀]; ring
    rw [hsub, hi₀, div_pow, mul_pow, Real.sq_sqrt hai₀.le]
    have hne1 : lmax ^ 2 ≠ 0 := pow_ne_zero 2 hlmax.ne'
    have hne2 : a i₀ ≠ 0 := hai₀.ne'
    have hne3 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    field_simp [hne1, hne2, hne3]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun j ↦ (lam j ^ 2 / (γ₁ - lam j) ^ 2) * a j)
    (fun j _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (ha j)) (Finset.mem_univ i₀)

private lemma exists_strict_gamma_saddle [Nonempty q] {ε : ℝ} (hε : 0 < ε)
    {lam a : q → ℝ} (ha : ∀ i, 0 ≤ a i)
    {γ₁ : ℝ} (hγ₁ : Finset.univ.sup' Finset.univ_nonempty lam < γ₁)
    (hg₁ : ε ^ 2 ≤ ∑ i : q, (lam i ^ 2 / (γ₁ - lam i) ^ 2) * a i) :
    ∃ γ_star > Finset.univ.sup' Finset.univ_nonempty lam,
      ∑ i : q, (lam i ^ 2 / (γ_star - lam i) ^ 2) * a i = ε ^ 2 := by
  let lmax := Finset.univ.sup' Finset.univ_nonempty lam
  have hlmax_ge : ∀ i, lam i ≤ lmax := fun i ↦ Finset.le_sup' lam (Finset.mem_univ i)
  let g : ℝ → ℝ := fun γ ↦ ∑ i : q, (lam i ^ 2 / (γ - lam i) ^ 2) * a i
  let M_num : ℝ := ∑ i : q, lam i ^ 2 * a i
  have hM_nonneg : 0 ≤ M_num := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (ha i)
  let γ₂ : ℝ := max γ₁ (lmax + 1 + Real.sqrt M_num / ε)
  have hγ₁_le_γ₂ : γ₁ ≤ γ₂ := le_max_left _ _
  have hγ₂_gt : lmax + 1 + Real.sqrt M_num / ε ≤ γ₂ := le_max_right _ _
  have hsqrt_div_nonneg : 0 ≤ Real.sqrt M_num / ε := div_nonneg (Real.sqrt_nonneg _) hε.le
  have hg₂_le : g γ₂ ≤ ε ^ 2 := by
    have hden_pos : 0 < 1 + Real.sqrt M_num / ε := by linarith
    have hden_sq : M_num / ε ^ 2 ≤ (1 + Real.sqrt M_num / ε) ^ 2 := by
      calc M_num / ε ^ 2 = (Real.sqrt M_num / ε) ^ 2 := by rw [div_pow, Real.sq_sqrt hM_nonneg]
        _ ≤ (1 + Real.sqrt M_num / ε) ^ 2 :=
            pow_le_pow_left₀ hsqrt_div_nonneg (by linarith) 2
    calc g γ₂ = ∑ i : q, (lam i ^ 2 * a i) / (γ₂ - lam i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : q, (lam i ^ 2 * a i) / (1 + Real.sqrt M_num / ε) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (ha i)) (pow_pos hden_pos 2)
            (pow_le_pow_left₀ hden_pos.le (by linarith [hlmax_ge i]) 2)
      _ = M_num / (1 + Real.sqrt M_num / ε) ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ ε ^ 2 := by
          rw [div_le_iff₀ (pow_pos hden_pos 2)]
          have hmul := mul_le_mul_of_nonneg_left hden_sq (sq_nonneg ε)
          linarith [mul_div_cancel₀ M_num (pow_ne_zero 2 hε.ne')]
  have hne_den : ∀ i, ∀ γ ∈ Set.Icc γ₁ γ₂, (γ - lam i) ^ 2 ≠ 0 := fun i γ hγ ↦
    pow_ne_zero 2 (sub_ne_zero.mpr (by linarith [hγ.1, hlmax_ge i]))
  have hg_cont : ContinuousOn g (Set.Icc γ₁ γ₂) := by
    fun_prop (disch := intro γ hγ; exact hne_den _ γ hγ)
  obtain ⟨γ_star, hγ_mem, hγ_eq⟩ := intermediate_value_Icc' hγ₁_le_γ₂ hg_cont ⟨hg₂_le, hg₁⟩
  exact ⟨γ_star, lt_of_lt_of_le hγ₁ hγ_mem.1, hγ_eq⟩

private lemma sum_eigenweight_boundary_le {ε lmax : ℝ} {lam a d₀ : q → ℝ}
    (hε : 0 < ε) (hlmax_ge : ∀ i, lam i ≤ lmax) (ha : ∀ i, 0 ≤ a i)
    (ha_max : ∀ i, lam i = lmax → a i = 0)
    (hd₀ : ∀ i, lam i ≠ lmax → d₀ i = (lmax - lam i)⁻¹)
    (hupper : ∀ γ > lmax, ∑ i : q, (lam i ^ 2 / (γ - lam i) ^ 2) * a i < ε ^ 2) :
    ∑ i : q, (lam i * d₀ i) ^ 2 * a i ≤ ε ^ 2 := by
  classical
  let g₀ := ∑ i : q, (lam i * d₀ i) ^ 2 * a i
  by_contra hg₀_gt
  push Not at hg₀_gt
  let S_lt := Finset.univ.filter (fun i : q ↦ lam i < lmax)
  have hS_lt_ne : S_lt.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hg₀_zero : g₀ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hnot_lt : ¬ lam i < lmax := fun h ↦ by
        have : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        simp [hempty] at this
      simp [ha_max i (le_antisymm (hlmax_ge i) (not_lt.mp hnot_lt))]
    linarith [sq_pos_of_pos hε]
  let δ_min := S_lt.inf' hS_lt_ne (fun i ↦ lmax - lam i)
  have hδ_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hS_lt_ne).mpr fun i hi ↦ sub_pos.mpr (Finset.mem_filter.mp hi).2
  let ratio := (g₀ + ε ^ 2) / (2 * ε ^ 2)
  have hratio_gt : 1 < ratio := by rw [lt_div_iff₀ (by positivity)]; linarith
  let c_step := Real.sqrt ratio - 1
  have hc_pos : 0 < c_step := by
    have : 1 < Real.sqrt ratio := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hratio_gt
    linarith
  have h1c_sq : (1 + c_step) ^ 2 = ratio := by
    rw [show 1 + c_step = Real.sqrt ratio by simp [c_step], Real.sq_sqrt (by linarith)]
  let γ_t := lmax + c_step * δ_min
  have hγ_t_gt : lmax < γ_t := by linarith [mul_pos hc_pos hδ_pos]
  have hg_lower : g₀ / ratio ≤ ∑ i : q, (lam i ^ 2 / (γ_t - lam i) ^ 2) * a i := by
    rw [← h1c_sq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : lam i = lmax
    · simp [ha_max i hi]
    · have hi_lt : lam i < lmax := lt_of_le_of_ne (hlmax_ge i) hi
      have hδ_le : δ_min ≤ lmax - lam i :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩)
      have hsub_pos : 0 < lmax - lam i := sub_pos.mpr hi_lt
      have hden_le : γ_t - lam i ≤ (1 + c_step) * (lmax - lam i) := by
        nlinarith [mul_le_mul_of_nonneg_left hδ_le hc_pos.le]
      have htest_pos : 0 < γ_t - lam i := by linarith
      have hlhs : ((lam i * d₀ i) ^ 2 * a i) / (1 + c_step) ^ 2 =
          (lam i ^ 2 * a i) / ((1 + c_step) * (lmax - lam i)) ^ 2 := by
        rw [hd₀ i hi]
        have hne1 : lmax - lam i ≠ 0 := hsub_pos.ne'
        have hne2 : 1 + c_step ≠ 0 := by linarith
        field_simp [hne1, hne2]
      rw [hlhs, show (lam i ^ 2 / (γ_t - lam i) ^ 2) * a i =
        (lam i ^ 2 * a i) / (γ_t - lam i) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (ha i))
        (pow_pos htest_pos 2) (pow_le_pow_left₀ htest_pos.le hden_le 2)
  have hg_gt_eps : ε ^ 2 < g₀ / ratio := by
    rw [lt_div_iff₀ (by linarith)]
    have hne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have hmul : ε ^ 2 * ratio = (g₀ + ε ^ 2) / 2 := by simp only [ratio]; field_simp [hne]
    linarith
  exact (hupper γ_t hγ_t_gt).not_ge (hg_gt_eps.le.trans hg_lower)

end FintypeHelpers

section GelbrichCore

variable {q : Type*} [Fintype q] [DecidableEq q]

/-! ### 1. Matrix-Trace Characterization, Zero-Radius Collapse, and Trace Attainment -/

/-- Explicit matrix-trace characterization of membership in `MeasureTheory.gelbrichCovBall`. -/
theorem mem_gelbrichCovBall_iff_trace {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix q q ℝ} (hS_hat : S_hat.PosSemidef) {S : Matrix q q ℝ} :
    S ∈ MeasureTheory.gelbrichCovBall S_hat ε ↔
      S.PosSemidef ∧
        S_hat.trace + S.trace -
          2 * (CFC.sqrt (CFC.sqrt S_hat * S * CFC.sqrt S_hat)).trace ≤ ε ^ 2 := by
  rw [MeasureTheory.mem_gelbrichCovBall_iff_sq_le hS_hat hε, and_congr_right_iff]
  intro hS
  rw [MeasureTheory.gaussianWassersteinSq_comm hS hS_hat, TauCeti.gaussianWassersteinSq_def]
  simp

/-- At zero radius, `MeasureTheory.gelbrichCovBall S_hat 0` collapses to `{S_hat}`. -/
theorem gelbrichCovBall_zero_eq_singleton {S_hat : Matrix q q ℝ} (hS_hat : S_hat.PosSemidef) :
    MeasureTheory.gelbrichCovBall S_hat 0 = {S_hat} := by
  ext S
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hmem ↦ ?_, fun hEq ↦ ?_⟩
  · rcases (MeasureTheory.mem_gelbrichCovBall_iff_sq_le hS_hat le_rfl).mp hmem with ⟨hS_psd, hW⟩
    let L := CFC.sqrt S_hat
    let M := CFC.sqrt S
    have hLL : L * Lᵀ = S_hat := hS_hat.sqrt_mul_transpose_sqrt
    have hMM : M * Mᵀ = S := hS_psd.sqrt_mul_transpose_sqrt
    obtain ⟨Q, hQ_orth, hQ_max⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    have hnorm_sq : ‖L - M * Q‖ ^ 2 ≤ 0 := by
      rw [(Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ_orth).mpr hQ_max,
        ← Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm L M, hLL, hMM,
        MeasureTheory.gaussianWassersteinSq_comm hS_hat hS_psd]
      simpa using hW
    have hLMQ : L = M * Q :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))
    calc S = M * (Q * Qᵀ) * Mᵀ := by rw [mul_eq_one_comm.mp hQ_orth, Matrix.mul_one, hMM]
      _ = (M * Q) * (M * Q)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = S_hat := by rw [← hLMQ, hLL]
  · subst hEq; exact MeasureTheory.self_mem_gelbrichCovBall hS_hat le_rfl

/-- Over a nonempty index type `q`, every Gelbrich ball `MeasureTheory.gelbrichCovBall S_hat ε`
of nonnegative radius `ε` around a positive-semidefinite nominal matrix contains an element `S`
with `ε ^ 2 ≤ S.trace`. -/
theorem exists_mem_gelbrichCovBall_trace_ge [Nonempty q] {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix q q ℝ} (hS_hat : S_hat.PosSemidef) :
    ∃ S ∈ MeasureTheory.gelbrichCovBall S_hat ε, ε ^ 2 ≤ S.trace := by
  have hcard_pos : (0 : ℝ) < Fintype.card q := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card q) := Real.sqrt_pos.mpr hcard_pos
  let A : Matrix q q ℝ := CFC.sqrt S_hat
  let δ : ℝ := ε / Real.sqrt (Fintype.card q)
  have hδ : 0 ≤ δ := div_nonneg hε hsqrt_pos.le
  let B : Matrix q q ℝ := A + δ • (1 : Matrix q q ℝ)
  have hA_psd : A.PosSemidef := posSemidef_cfc_sqrt S_hat
  have hA_sq : A * A = S_hat := cfc_sqrt_mul_self_of_posSemidef hS_hat
  have hB_psd : B.PosSemidef := hA_psd.add (PosSemidef.one.smul hδ)
  have hAB_eq : A * B = S_hat + δ • A := by
    simp only [B, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hA_sq]
  have hAB_psd : (A * B).PosSemidef := hAB_eq ▸ hS_hat.add (hA_psd.smul hδ)
  have hBA_eq : B * A = A * B := by
    simp only [B, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hA_sq, hAB_eq]
  let S : Matrix q q ℝ := B * B
  have hS_psd : S.PosSemidef := by
    have hB_symm : Bᵀ = B := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hB_psd.isHermitian.eq
    simpa only [S, hB_symm] using posSemidef_self_mul_transpose B
  have hASA : A * S * A = (A * B) * (A * B) := by
    rw [show A * (B * B) * A = (A * B) * (B * A) by simp only [Matrix.mul_assoc], hBA_eq]
  have hδ_sq : δ ^ 2 * Fintype.card q = ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hcard_pos.le, div_mul_cancel₀ _ hcard_pos.ne']
  have hB_sq : S = S_hat + (2 * δ) • A + (δ ^ 2) • (1 : Matrix q q ℝ) := by
    simp only [S, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA_sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr_S : S.trace = S_hat.trace + 2 * δ * A.trace + ε ^ 2 := by
    rw [hB_sq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, smul_eq_mul, hδ_sq]
  have htr_AB : (A * B).trace = S_hat.trace + δ * A.trace := by
    rw [hAB_eq, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  refine ⟨S, ?_, ?_⟩
  · rw [mem_gelbrichCovBall_iff_trace hε hS_hat]
    refine ⟨hS_psd, ?_⟩
    change S_hat.trace + S.trace - 2 * (CFC.sqrt (A * S * A)).trace ≤ ε ^ 2
    rw [hASA, cfc_sqrt_sq_of_posSemidef hAB_psd, htr_S, htr_AB]
    linarith
  · rw [htr_S]
    nlinarith [trace_nonneg_of_posSemidef hS_hat, trace_nonneg_of_posSemidef hA_psd]

/-! ### 2. Gelbrich Dual LMI Feasibility and Weak Duality -/

/-- Dual LMI feasibility for the Gelbrich worst-case linear covariance problem with nominal
covariance `S_hat` and objective matrix `Z`. -/
def IsGelbrichDualFeasible (S_hat Z : Matrix q q ℝ) (γ : ℝ) (Y : Matrix q q ℝ) : Prop :=
  0 ≤ γ ∧ (γ • (1 : Matrix q q ℝ) - Z).PosSemidef ∧
    (Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
      (γ • (1 : Matrix q q ℝ) - Z)).PosSemidef

theorem isGelbrichDualFeasible_def (S_hat Z : Matrix q q ℝ) (γ : ℝ) (Y : Matrix q q ℝ) :
    IsGelbrichDualFeasible S_hat Z γ Y =
      (0 ≤ γ ∧ (γ • (1 : Matrix q q ℝ) - Z).PosSemidef ∧
        (Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
          (γ • (1 : Matrix q q ℝ) - Z)).PosSemidef) := by
  rfl

@[simp, grind =]
theorem isGelbrichDualFeasible_iff {S_hat Z : Matrix q q ℝ} {γ : ℝ} {Y : Matrix q q ℝ} :
    IsGelbrichDualFeasible S_hat Z γ Y ↔
      0 ≤ γ ∧ (γ • (1 : Matrix q q ℝ) - Z).PosSemidef ∧
        (Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
          (γ • (1 : Matrix q q ℝ) - Z)).PosSemidef := by
  rfl

/-- Over a nonempty index type `q` and positive-semidefinite objective `Z`, nonnegativity `0 ≤ γ`
in `IsGelbrichDualFeasible` is redundant. -/
theorem isGelbrichDualFeasible_iff_of_nonempty [Nonempty q] {S_hat Z : Matrix q q ℝ}
    (hZ : Z.PosSemidef) {γ : ℝ} {Y : Matrix q q ℝ} :
    IsGelbrichDualFeasible S_hat Z γ Y ↔
      (γ • (1 : Matrix q q ℝ) - Z).PosSemidef ∧
        (Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
          (γ • (1 : Matrix q q ℝ) - Z)).PosSemidef := by
  rw [isGelbrichDualFeasible_iff]
  refine ⟨fun h ↦ h.2, fun ⟨hD, hM⟩ ↦ ⟨?_, hD, hM⟩⟩
  have hγ1 : (γ • (1 : Matrix q q ℝ)).PosSemidef := by
    simpa only [sub_add_cancel] using hD.add hZ
  obtain ⟨i₀⟩ := ‹Nonempty q›
  simpa using hγ1.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))

private lemma trace_block_congruence_gelbrichDual {S_hat Z S Y U : Matrix q q ℝ} {γ : ℝ}
    (hS : S.PosSemidef) (hU : Uᵀ * U = 1) :
    let A := CFC.sqrt S_hat
    let B := CFC.sqrt S
    let M := Matrix.fromBlocks Y (γ • A) (γ • A) (γ • (1 : Matrix q q ℝ) - Z)
    let C : Matrix (q ⊕ q) (q ⊕ q) ℝ := Matrix.fromBlocks Uᵀ 0 (-B) 0
    (Cᵀ * M * C).trace = Y.trace - 2 * γ * (A * B * U).trace + γ * S.trace - (Z * S).trace := by
  intro A B M C
  have hA_symm : Aᵀ = A := transpose_cfc_sqrt S_hat
  have hB_symm : Bᵀ = B := transpose_cfc_sqrt S
  have hB_sq : B * B = S := cfc_sqrt_mul_self_of_posSemidef hS
  have hCMC : Cᵀ * M * C = Matrix.fromBlocks
      (U * (Y * Uᵀ - (γ • A) * B) - B * ((γ • A) * Uᵀ - (γ • (1 : Matrix q q ℝ) - Z) * B))
      0 0 0 := by
    have hCt : Cᵀ = Matrix.fromBlocks U (-B) 0 0 := by
      simp [C, Matrix.fromBlocks_transpose, hB_symm]
    rw [Matrix.mul_assoc, hCt]
    simp only [M, C, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_neg, Matrix.neg_mul]
    congr 1
  have htr_fb : ∀ X : Matrix q q ℝ,
      (Matrix.fromBlocks X (0 : Matrix q q ℝ) 0 0).trace = X.trace :=
    fun X ↦ by simp [Matrix.trace, Matrix.diag]
  rw [hCMC, htr_fb]
  have h1 : (U * (Y * Uᵀ)).trace = Y.trace := by
    rw [Matrix.trace_mul_comm U (Y * Uᵀ), Matrix.mul_assoc Y Uᵀ U, hU, Matrix.mul_one]
  have h2 : (U * ((γ • A) * B)).trace = γ * (A * B * U).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm U (A * B), Matrix.mul_assoc]
  have h3 : (B * ((γ • A) * Uᵀ)).trace = γ * (A * B * U).trace := by
    rw [← Matrix.trace_transpose]
    simp only [transpose_mul, transpose_smul, transpose_transpose, hA_symm, hB_symm,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc U A B, Matrix.trace_mul_comm U (A * B), Matrix.mul_assoc]
  have h4 : (B * ((γ • (1 : Matrix q q ℝ) - Z) * B)).trace = γ * S.trace - (Z * S).trace := by
    rw [Matrix.trace_mul_comm B _, Matrix.mul_assoc, hB_sq, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
    h1, h2, h3, h4]
  ring

private lemma trace_maximizer_eq_trace_sqrt_sandwich {S_hat S U : Matrix q q ℝ}
    (hS_hat : S_hat.PosSemidef) (hS : S.PosSemidef)
    (hU_max : U ∈ Matrix.traceMaximizerSet (CFC.sqrt S_hat * CFC.sqrt S)) :
    (CFC.sqrt S_hat * CFC.sqrt S * U).trace =
      (CFC.sqrt (CFC.sqrt S_hat * S * CFC.sqrt S_hat)).trace := by
  rw [(Matrix.mem_traceMaximizerSet_iff.mp hU_max).2]
  have hns := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm
    (CFC.sqrt S_hat) (CFC.sqrt S)
  rw [hS_hat.sqrt_mul_transpose_sqrt, hS.sqrt_mul_transpose_sqrt, transpose_cfc_sqrt S_hat] at hns
  exact hns.symm

/-- **Gelbrich weak duality**: every primal matrix `S ∈ MeasureTheory.gelbrichCovBall S_hat ε`
and dual LMI feasible pair `(γ, Y)` satisfy
`(Z * S).trace ≤ (ε ^ 2 - S_hat.trace) * γ + Y.trace`. -/
theorem trace_mul_le_gelbrichCovBallDual {ε : ℝ} {S_hat Z S Y : Matrix q q ℝ} {γ : ℝ}
    (hS_hat : S_hat.PosSemidef) (hS : S ∈ MeasureTheory.gelbrichCovBall S_hat ε)
    (hdual : IsGelbrichDualFeasible S_hat Z γ Y) :
    (Z * S).trace ≤ (ε ^ 2 - S_hat.trace) * γ + Y.trace := by
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans hS.2
  rcases (mem_gelbrichCovBall_iff_trace hε hS_hat).mp hS with ⟨hS_psd, hW⟩
  rcases isGelbrichDualFeasible_iff.mp hdual with ⟨hγ, _, hM⟩
  let A := CFC.sqrt S_hat
  let B := CFC.sqrt S
  obtain ⟨U, hU_orth, hU_max⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (A * B)
  have hABU : (A * B * U).trace = (CFC.sqrt (A * S * A)).trace :=
    trace_maximizer_eq_trace_sqrt_sandwich hS_hat hS_psd hU_max
  let M := Matrix.fromBlocks Y (γ • A) (γ • A) (γ • (1 : Matrix q q ℝ) - Z)
  let C : Matrix (q ⊕ q) (q ⊕ q) ℝ := Matrix.fromBlocks Uᵀ 0 (-B) 0
  have hCMC_psd : (Cᵀ * M * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same C
  have hCMC_nonneg : 0 ≤ (Cᵀ * M * C).trace := trace_nonneg_of_posSemidef hCMC_psd
  have hCMC_eq := trace_block_congruence_gelbrichDual (Z := Z) (Y := Y) (γ := γ)
    (S_hat := S_hat) hS_psd hU_orth
  change (Cᵀ * M * C).trace = Y.trace - 2 * γ * (A * B * U).trace + γ * S.trace - (Z * S).trace
    at hCMC_eq
  rw [hCMC_eq, hABU] at hCMC_nonneg
  change S_hat.trace + S.trace - 2 * (CFC.sqrt (A * S * A)).trace ≤ ε ^ 2 at hW
  nlinarith

/-! ### 3. Exact Gelbrich SDP / LMI Strong Duality for General PSD Centers -/

private lemma exists_orthogonal_diagonal_of_posSemidef {Z : Matrix q q ℝ} (hZ : Z.PosSemidef) :
    ∃ (U : Matrix q q ℝ) (lam : q → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ lam i) ∧ Z = U * diagonal lam * Uᵀ := by
  obtain ⟨U, V, σ, hU, hV, _, hC⟩ := Matrix.exists_real_svd (CFC.sqrt Z)
  refine ⟨U, fun i ↦ σ i ^ 2, hU, mul_eq_one_comm.mp hU, fun i ↦ sq_nonneg (σ i), ?_⟩
  calc Z = (U * diagonal σ * Vᵀ) * (U * diagonal σ * Vᵀ)ᵀ := by
          rw [← hC]; exact hZ.sqrt_mul_transpose_sqrt.symm
    _ = U * diagonal σ * (Vᵀ * V) * diagonal σ * Uᵀ := by
          simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc U (diagonal σ) (diagonal σ),
            diagonal_mul_diagonal]
          simp only [sq]

private lemma trace_mul_diagonal_mul_transpose (W : Matrix q q ℝ) (c : q → ℝ) :
    (W * diagonal c * Wᵀ).trace = ∑ i : q, c i * (Wᵀ * W).diag i := by
  rw [Matrix.trace_mul_comm (W * diagonal c) Wᵀ, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dualFeasible_of_spectral_factors {S_hat Z U : Matrix q q ℝ} {lam c : q → ℝ}
    {γ : ℝ} (hU2 : U * Uᵀ = 1) (hZ_eq : Z = U * diagonal lam * Uᵀ)
    (hγ : 0 ≤ γ) (hlam_le : ∀ i, lam i ≤ γ)
    (hc : ∀ k i, (CFC.sqrt S_hat * U) k i * (c i * Real.sqrt (γ - lam i)) =
      γ * (CFC.sqrt S_hat * U) k i) :
    let W := CFC.sqrt S_hat * U
    let s : q → ℝ := fun i ↦ Real.sqrt (γ - lam i)
    let Y := W * diagonal (fun i ↦ c i ^ 2) * Wᵀ
    let K : Matrix (q ⊕ q) (q ⊕ q) ℝ := Matrix.fromBlocks 0 (W * diagonal c) 0 (U * diagonal s)
    K * Kᵀ = Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
      (γ • (1 : Matrix q q ℝ) - Z) ∧
    IsGelbrichDualFeasible S_hat Z γ Y := by
  intro W s Y K
  have hA_symm : (CFC.sqrt S_hat)ᵀ = CFC.sqrt S_hat := transpose_cfc_sqrt S_hat
  have hs_sq : (fun i ↦ s i * s i) = fun i ↦ γ - lam i := by
    ext i; exact Real.mul_self_sqrt (sub_nonneg.mpr (hlam_le i))
  have hD_eq : (U * diagonal s) * (U * diagonal s)ᵀ = γ • (1 : Matrix q q ℝ) - Z := by
    calc (U * diagonal s) * (U * diagonal s)ᵀ
        = U * (diagonal s * diagonal s) * Uᵀ := by
            simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = U * (γ • (1 : Matrix q q ℝ) - diagonal lam) * Uᵀ := by
            rw [diagonal_mul_diagonal, hs_sq]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
      _ = γ • (1 : Matrix q q ℝ) - Z := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hU2, hZ_eq]
  have hY_eq : (W * diagonal c) * (W * diagonal c)ᵀ = Y := by
    calc (W * diagonal c) * (W * diagonal c)ᵀ
        = W * (diagonal c * diagonal c) * Wᵀ := by
            simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = Y := by rw [diagonal_mul_diagonal]; simp only [Y, sq]
  have hWcs : W * diagonal (fun i ↦ c i * s i) = γ • W := by
    ext k i
    simpa only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, s] using hc k i
  have h12_eq : (W * diagonal c) * (U * diagonal s)ᵀ = γ • CFC.sqrt S_hat := by
    calc (W * diagonal c) * (U * diagonal s)ᵀ
        = (W * diagonal (fun i ↦ c i * s i)) * Uᵀ := by
            simp only [transpose_mul, diagonal_transpose, ← diagonal_mul_diagonal,
              Matrix.mul_assoc]
      _ = γ • (CFC.sqrt S_hat * (U * Uᵀ)) := by
            rw [hWcs]; simp only [W, Matrix.smul_mul, Matrix.mul_assoc]
      _ = γ • CFC.sqrt S_hat := by rw [hU2, Matrix.mul_one]
  have h21_eq : (U * diagonal s) * (W * diagonal c)ᵀ = γ • CFC.sqrt S_hat := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul, hA_symm] using
      congrArg Matrix.transpose h12_eq
  have hKKt : K * Kᵀ = Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
      (γ • (1 : Matrix q q ℝ) - Z) := by
    change Matrix.fromBlocks 0 (W * diagonal c) 0 (U * diagonal s) *
      (Matrix.fromBlocks 0 (W * diagonal c) 0 (U * diagonal s))ᵀ = _
    rw [Matrix.fromBlocks_transpose, transpose_zero, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, hY_eq, h12_eq, h21_eq, hD_eq]
  refine ⟨hKKt, hγ, ?_, ?_⟩
  · rw [← hD_eq]; exact posSemidef_self_mul_transpose (U * diagonal s)
  · rw [← hKKt]; exact posSemidef_self_mul_transpose K

private lemma primal_factor_identities {S_hat Z U : Matrix q q ℝ} {lam b : q → ℝ}
    (hS_hat : S_hat.PosSemidef) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hZ_eq : Z = U * diagonal lam * Uᵀ) (hb : ∀ i, 0 ≤ b i) :
    let A := CFC.sqrt S_hat
    let W := A * U
    let B₀ := U * diagonal b * Wᵀ
    (B₀ * B₀ᵀ).PosSemidef ∧
    CFC.sqrt (A * (B₀ * B₀ᵀ) * A) = W * diagonal b * Wᵀ ∧
    (B₀ * B₀ᵀ).trace = ∑ i : q, b i ^ 2 * (Wᵀ * W).diag i ∧
    (Z * (B₀ * B₀ᵀ)).trace = ∑ i : q, (lam i * b i ^ 2) * (Wᵀ * W).diag i ∧
    S_hat.trace = ∑ i : q, (Wᵀ * W).diag i := by
  intro A W B₀
  have hA_symm : Aᵀ = A := transpose_cfc_sqrt S_hat
  have hWWt : W * Wᵀ = S_hat := by
    calc W * Wᵀ = A * (U * Uᵀ) * Aᵀ := by simp only [W, transpose_mul, Matrix.mul_assoc]
      _ = S_hat := by rw [hU2, Matrix.mul_one, hA_symm, cfc_sqrt_mul_self_of_posSemidef hS_hat]
  have hAB₀ : A * B₀ = W * diagonal b * Wᵀ := by simp only [B₀, W, Matrix.mul_assoc]
  have hAB₀_psd : (W * diagonal b * Wᵀ).PosSemidef := by
    let sb : q → ℝ := fun i ↦ Real.sqrt (b i)
    have hsb_eq : (fun i ↦ sb i * sb i) = b := by
      ext i; exact Real.mul_self_sqrt (hb i)
    have hsb : (W * diagonal sb) * (W * diagonal sb)ᵀ = W * diagonal b * Wᵀ := by
      calc (W * diagonal sb) * (W * diagonal sb)ᵀ
          = W * (diagonal sb * diagonal sb) * Wᵀ := by
              simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
        _ = W * diagonal b * Wᵀ := by rw [diagonal_mul_diagonal, hsb_eq]
    rw [← hsb]; exact posSemidef_self_mul_transpose (W * diagonal sb)
  have hAB₀_symm : (A * B₀)ᵀ = A * B₀ := by
    rw [hAB₀]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hASA : A * (B₀ * B₀ᵀ) * A = (W * diagonal b * Wᵀ) * (W * diagonal b * Wᵀ) := by
    calc A * (B₀ * B₀ᵀ) * A = (A * B₀) * (A * B₀)ᵀ := by
          simp only [transpose_mul, hA_symm, Matrix.mul_assoc]
      _ = (W * diagonal b * Wᵀ) * (W * diagonal b * Wᵀ) := by rw [hAB₀_symm, hAB₀]
  have htr_B₀ : (B₀ * B₀ᵀ).trace = ∑ i : q, b i ^ 2 * (Wᵀ * W).diag i := by
    rw [Matrix.trace_mul_comm B₀ B₀ᵀ]
    have hB₀tB₀ : B₀ᵀ * B₀ = W * diagonal (fun i ↦ b i ^ 2) * Wᵀ := by
      calc B₀ᵀ * B₀ = W * diagonal b * (Uᵀ * U) * diagonal b * Wᵀ := by
            simp only [B₀, transpose_mul, transpose_transpose, diagonal_transpose,
              Matrix.mul_assoc]
        _ = W * diagonal (fun i ↦ b i ^ 2) * Wᵀ := by
            rw [hU1, Matrix.mul_one, Matrix.mul_assoc W (diagonal b) (diagonal b),
              diagonal_mul_diagonal]
            simp only [sq]
    rw [hB₀tB₀, trace_mul_diagonal_mul_transpose]
  have htr_ZB₀ : (Z * (B₀ * B₀ᵀ)).trace = ∑ i : q, (lam i * b i ^ 2) * (Wᵀ * W).diag i := by
    have hblam : (fun i ↦ b i * lam i * b i) = fun i ↦ lam i * b i ^ 2 := by
      ext i; ring
    have hZB₀ : B₀ᵀ * Z * B₀ = W * diagonal (fun i ↦ lam i * b i ^ 2) * Wᵀ := by
      calc B₀ᵀ * Z * B₀
          = W * diagonal b * (Uᵀ * U) * diagonal lam * (Uᵀ * U) * diagonal b * Wᵀ := by
              rw [hZ_eq]
              simp only [B₀, transpose_mul, transpose_transpose, diagonal_transpose,
                Matrix.mul_assoc]
        _ = W * (diagonal b * diagonal lam * diagonal b) * Wᵀ := by
              rw [hU1, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = W * diagonal (fun i ↦ lam i * b i ^ 2) * Wᵀ := by
              rw [diagonal_mul_diagonal, diagonal_mul_diagonal, hblam]
    have htr_cyc : (Z * (B₀ * B₀ᵀ)).trace = (B₀ᵀ * Z * B₀).trace := by
      rw [Matrix.trace_mul_comm Z (B₀ * B₀ᵀ), Matrix.mul_assoc B₀ B₀ᵀ Z,
        Matrix.trace_mul_comm B₀ (B₀ᵀ * Z)]
    rw [htr_cyc, hZB₀, trace_mul_diagonal_mul_transpose]
  have htr_hat : S_hat.trace = ∑ i : q, (Wᵀ * W).diag i := by
    have hW1 : W * diagonal (fun _ : q ↦ (1 : ℝ)) * Wᵀ = S_hat := by
      rw [diagonal_one, Matrix.mul_one, hWWt]
    rw [← hW1, trace_mul_diagonal_mul_transpose]
    exact Finset.sum_congr rfl fun i _ ↦ one_mul _
  exact ⟨posSemidef_self_mul_transpose B₀,
    by rw [hASA, cfc_sqrt_sq_of_posSemidef hAB₀_psd], htr_B₀, htr_ZB₀, htr_hat⟩

private lemma primal_dual_at_strict_gamma {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat Z U : Matrix q q ℝ} {lam : q → ℝ}
    (hS_hat : S_hat.PosSemidef) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hZ_eq : Z = U * diagonal lam * Uᵀ)
    {γ : ℝ} (hγ_gt : ∀ i, lam i < γ) (hγ_pos : 0 < γ)
    (hg_eq : ∑ i : q,
      (lam i ^ 2 / (γ - lam i) ^ 2) * ((CFC.sqrt S_hat * U)ᵀ * (CFC.sqrt S_hat * U)).diag i =
        ε ^ 2) :
    let W := CFC.sqrt S_hat * U
    let c : q → ℝ := fun i ↦ γ / Real.sqrt (γ - lam i)
    let s : q → ℝ := fun i ↦ Real.sqrt (γ - lam i)
    let Y := W * diagonal (fun i ↦ c i ^ 2) * Wᵀ
    let b : q → ℝ := fun i ↦ γ / (γ - lam i)
    let B₀ := U * diagonal b * Wᵀ
    let K : Matrix (q ⊕ q) (q ⊕ q) ℝ := Matrix.fromBlocks 0 (W * diagonal c) 0 (U * diagonal s)
    (B₀ * B₀ᵀ) ∈ MeasureTheory.gelbrichCovBall S_hat ε ∧
    IsGelbrichDualFeasible S_hat Z γ Y ∧
    K * Kᵀ = Matrix.fromBlocks Y (γ • CFC.sqrt S_hat) (γ • CFC.sqrt S_hat)
      (γ • (1 : Matrix q q ℝ) - Z) ∧
    (Z * (B₀ * B₀ᵀ)).trace = (ε ^ 2 - S_hat.trace) * γ + Y.trace ∧
    TauCeti.gaussianWassersteinSq 0 0 S_hat (B₀ * B₀ᵀ) = ε ^ 2 := by
  intro W c s Y b B₀ K
  have hsub_pos : ∀ i, 0 < γ - lam i := fun i ↦ sub_pos.mpr (hγ_gt i)
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg hγ_pos.le (hsub_pos i).le
  have hc_cond : ∀ k i, W k i * (c i * Real.sqrt (γ - lam i)) = γ * W k i := fun k i ↦ by
    rw [div_mul_cancel₀ γ (Real.sqrt_pos.mpr (hsub_pos i)).ne', mul_comm]
  obtain ⟨hKKt, hdual⟩ := dualFeasible_of_spectral_factors hU2 hZ_eq hγ_pos.le
    (fun i ↦ (hγ_gt i).le) hc_cond
  obtain ⟨hS_psd, hsqrt_ASA, htr_S, htr_ZS, htr_hat⟩ :=
    primal_factor_identities hS_hat hU1 hU2 hZ_eq hb_nonneg
  have htr_sqrt : (CFC.sqrt (CFC.sqrt S_hat * (B₀ * B₀ᵀ) * CFC.sqrt S_hat)).trace =
      ∑ i : q, b i * (Wᵀ * W).diag i := by
    rw [hsqrt_ASA, trace_mul_diagonal_mul_transpose]
  have htr_Y : Y.trace = ∑ i : q, (γ ^ 2 / (γ - lam i)) * (Wᵀ * W).diag i := by
    have hc_sq : (fun i ↦ c i ^ 2) = fun i ↦ γ ^ 2 / (γ - lam i) := by
      ext i; simp only [c, div_pow, Real.sq_sqrt (hsub_pos i).le]
    rw [show Y = W * diagonal (fun i ↦ c i ^ 2) * Wᵀ from rfl, hc_sq,
      trace_mul_diagonal_mul_transpose]
  have hW_val : TauCeti.gaussianWassersteinSq 0 0 S_hat (B₀ * B₀ᵀ) = ε ^ 2 := by
    rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      htr_hat, htr_S, htr_sqrt, ← hg_eq, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : γ - lam i ≠ 0 := (hsub_pos i).ne'
    simp only [b]; field_simp [hne]; ring
  have hmem : B₀ * B₀ᵀ ∈ MeasureTheory.gelbrichCovBall S_hat ε := by
    rw [MeasureTheory.mem_gelbrichCovBall_iff_sq_le hS_hat hε,
      MeasureTheory.gaussianWassersteinSq_comm hS_psd hS_hat]
    exact ⟨hS_psd, hW_val.le⟩
  have hval_eq : (Z * (B₀ * B₀ᵀ)).trace = (ε ^ 2 - S_hat.trace) * γ + Y.trace := by
    have hsum :
        (∑ i : q, (γ ^ 2 / (γ - lam i)) * (Wᵀ * W).diag i) +
            (∑ i : q, γ * ((lam i ^ 2 / (γ - lam i) ^ 2) * (Wᵀ * W).diag i)) =
          (∑ i : q, (Wᵀ * W).diag i * γ) + ∑ i : q, (lam i * b i ^ 2) * (Wᵀ * W).diag i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : γ - lam i ≠ 0 := (hsub_pos i).ne'
      simp only [b]; field_simp [hne]; ring
    have hmul1 : (∑ i : q, (Wᵀ * W).diag i) * γ = ∑ i : q, (Wᵀ * W).diag i * γ :=
      Finset.sum_mul _ _ _
    have hmul2 : γ * ε ^ 2 = ∑ i : q, γ * ((lam i ^ 2 / (γ - lam i) ^ 2) * (Wᵀ * W).diag i) := by
      rw [← hg_eq, Finset.mul_sum]
    rw [htr_hat, htr_Y, htr_ZS]
    linarith
  exact ⟨hmem, hdual, hKKt, hval_eq, hW_val⟩

private lemma exists_boundary_gamma_saddle {ε lmax : ℝ} {S_hat Z U : Matrix q q ℝ}
    {lam : q → ℝ} {i_star : q} (hε : 0 < ε) (hS_hat : S_hat.PosSemidef)
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) (hZ_eq : Z = U * diagonal lam * Uᵀ)
    (hlmax_pos : 0 < lmax) (hlmax_ge : ∀ i, lam i ≤ lmax) (hlmax_eq : lmax = lam i_star)
    (hcase2 : ∀ γ₁ > lmax,
      ∑ i : q, (lam i ^ 2 / (γ₁ - lam i) ^ 2) *
        ((CFC.sqrt S_hat * U)ᵀ * (CFC.sqrt S_hat * U)).diag i < ε ^ 2) :
    ∃ S_star ∈ MeasureTheory.gelbrichCovBall S_hat ε, ∃ Y₀ : Matrix q q ℝ,
      IsGelbrichDualFeasible S_hat Z lmax Y₀ ∧
        (Z * S_star).trace = (ε ^ 2 - S_hat.trace) * lmax + Y₀.trace := by
  let A := CFC.sqrt S_hat
  let W := A * U
  let a : q → ℝ := fun i ↦ (Wᵀ * W).diag i
  have ha_sum : ∀ i, a i = ∑ k : q, (W k i) ^ 2 := fun i ↦ by
    simp only [a, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
    rw [ha_sum i]; exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have ha_max_zero : ∀ i, lam i = lmax → a i = 0 := fun i hi ↦ by
    by_contra hai_ne
    obtain ⟨γ₁, hγ₁, hg₁⟩ := exists_gamma_ge_of_pos_eigenweight hε hlmax_pos ha_nonneg hi
      (lt_of_le_of_ne (ha_nonneg i) (Ne.symm hai_ne))
    exact (hcase2 γ₁ hγ₁).not_ge hg₁
  have hW_max_zero : ∀ k i, lam i = lmax → W k i = 0 := fun k i hi ↦ by
    have hsum0 : ∑ r : q, (W r i) ^ 2 = 0 := by rw [← ha_sum i, ha_max_zero i hi]
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ ↦ sq_nonneg (W r i))).mp hsum0 k (Finset.mem_univ k))
  let d₀ : q → ℝ := fun i ↦ if lam i = lmax then 0 else (lmax - lam i)⁻¹
  have hd₀_nonneg : ∀ i, 0 ≤ d₀ i := fun i ↦ by
    by_cases hi : lam i = lmax <;> simp [d₀, hi, inv_nonneg, sub_nonneg.mpr (hlmax_ge i)]
  let g₀ : ℝ := ∑ i : q, (lam i * d₀ i) ^ 2 * a i
  have hg₀_le : g₀ ≤ ε ^ 2 :=
    sum_eigenweight_boundary_le hε hlmax_ge ha_nonneg ha_max_zero
      (fun i hi ↦ by simp [d₀, hi]) hcase2
  let c₀ : q → ℝ := fun i ↦ if lam i = lmax then 0 else lmax / Real.sqrt (lmax - lam i)
  have hc₀_cond : ∀ k i, W k i * (c₀ i * Real.sqrt (lmax - lam i)) = lmax * W k i := by
    intro k i
    by_cases hi : lam i = lmax
    · simp [hW_max_zero k i hi]
    · have hsqrt_ne : Real.sqrt (lmax - lam i) ≠ 0 :=
        (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne (hlmax_ge i) hi))).ne'
      simp only [c₀, hi, ↓reduceIte, div_mul_cancel₀ lmax hsqrt_ne, mul_comm]
  obtain ⟨_, hdual₀⟩ := dualFeasible_of_spectral_factors hU2 hZ_eq hlmax_pos.le hlmax_ge hc₀_cond
  let Y₀ := W * diagonal (fun i ↦ c₀ i ^ 2) * Wᵀ
  let b₀ : q → ℝ := fun i ↦ lmax * d₀ i
  obtain ⟨hB₀_psd, hsqrt_AB₀, htr_B₀, htr_ZB₀, htr_hat⟩ :=
    primal_factor_identities hS_hat hU1 hU2 hZ_eq
      (fun i ↦ mul_nonneg hlmax_pos.le (hd₀_nonneg i))
  let B₀ := U * diagonal b₀ * Wᵀ
  let e_vec : q → ℝ := Pi.single (M := fun _ ↦ ℝ) i_star (ε ^ 2 - g₀)
  let E_star := U * diagonal e_vec * Uᵀ
  have hE_psd : E_star.PosSemidef := by
    let se : q → ℝ := Pi.single (M := fun _ ↦ ℝ) i_star (Real.sqrt (ε ^ 2 - g₀))
    have hse_eq : (fun i ↦ se i * se i) = e_vec := by
      ext i
      by_cases hi : i = i_star
      · subst hi
        simp only [se, e_vec, Pi.single_eq_same, Real.mul_self_sqrt (sub_nonneg.mpr hg₀_le)]
      · simp only [se, e_vec, Pi.single_eq_of_ne hi, mul_zero]
    have hse : (U * diagonal se) * (U * diagonal se)ᵀ = E_star := by
      calc (U * diagonal se) * (U * diagonal se)ᵀ
          = U * (diagonal se * diagonal se) * Uᵀ := by
              simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
        _ = E_star := by rw [diagonal_mul_diagonal, hse_eq]
    rw [← hse]; exact posSemidef_self_mul_transpose (U * diagonal se)
  have hAE : A * E_star * A = 0 := by
    have hW_single : W * diagonal e_vec = 0 := by
      ext k j; rw [Matrix.mul_diagonal, Matrix.zero_apply]
      by_cases hj : j = i_star
      · subst hj; simp [e_vec, hW_max_zero k j hlmax_eq.symm]
      · simp [e_vec, hj]
    have hWt : Wᵀ = Uᵀ * A := by
      rw [show W = A * U from rfl, transpose_mul, show Aᵀ = A from transpose_cfc_sqrt S_hat]
    calc A * E_star * A = (W * diagonal e_vec) * Wᵀ := by
          rw [hWt]; simp only [E_star, W, Matrix.mul_assoc]
      _ = 0 := by rw [hW_single, Matrix.zero_mul]
  let S_star := B₀ * B₀ᵀ + E_star
  have htr_E : E_star.trace = ε ^ 2 - g₀ := by
    rw [Matrix.trace_mul_comm (U * diagonal e_vec) Uᵀ, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, e_vec]
  have htr_ZE : (Z * E_star).trace = lmax * (ε ^ 2 - g₀) := by
    have hUZE : Uᵀ * Z * E_star * U = diagonal (fun i ↦ lam i * e_vec i) := by
      calc Uᵀ * Z * E_star * U
          = (Uᵀ * U) * diagonal lam * (Uᵀ * U) * diagonal e_vec * (Uᵀ * U) := by
              rw [hZ_eq]; simp only [E_star, Matrix.mul_assoc]
        _ = diagonal (fun i ↦ lam i * e_vec i) := by
              rw [hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal]
    rw [← Matrix.one_mul (Z * E_star), ← hU2, Matrix.mul_assoc U Uᵀ (Z * E_star),
      Matrix.trace_mul_comm U (Uᵀ * (Z * E_star)),
      show Uᵀ * (Z * E_star) * U = Uᵀ * Z * E_star * U by simp only [Matrix.mul_assoc], hUZE]
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq]
    rw [Finset.sum_eq_single i_star]
    · simp [e_vec, hlmax_eq]
    · intro i _ hi; simp [e_vec, hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htr_sqrt_star : (CFC.sqrt (A * S_star * A)).trace = ∑ i : q, b₀ i * a i := by
    have hASA_star : A * S_star * A = A * (B₀ * B₀ᵀ) * A := by
      simp only [S_star, Matrix.mul_add, Matrix.add_mul, hAE, add_zero]
    rw [hASA_star, hsqrt_AB₀, trace_mul_diagonal_mul_transpose]
  have htr_Y₀ : Y₀.trace = ∑ i : q, c₀ i ^ 2 * a i :=
    trace_mul_diagonal_mul_transpose W (fun i ↦ c₀ i ^ 2)
  refine ⟨S_star, ?_, Y₀, hdual₀, ?_⟩
  · rw [mem_gelbrichCovBall_iff_trace hε.le hS_hat]
    refine ⟨hB₀_psd.add hE_psd, ?_⟩
    change S_hat.trace + (B₀ * B₀ᵀ + E_star).trace -
      2 * (CFC.sqrt (A * S_star * A)).trace ≤ ε ^ 2
    rw [Matrix.trace_add, htr_hat, htr_B₀, htr_E, htr_sqrt_star]
    have hg₀_ident : (∑ i : q, a i) + (∑ i : q, b₀ i ^ 2 * a i) -
        2 * (∑ i : q, b₀ i * a i) = g₀ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lam i = lmax
      · simp [b₀, d₀, hi, ha_max_zero i hi]
      · have hne : lmax - lam i ≠ 0 := (sub_pos.mpr (lt_of_le_of_ne (hlmax_ge i) hi)).ne'
        simp only [b₀, d₀, hi, ↓reduceIte]; field_simp [hne]; ring
    linarith
  · change (Z * (B₀ * B₀ᵀ + E_star)).trace = (ε ^ 2 - S_hat.trace) * lmax + Y₀.trace
    rw [Matrix.mul_add, Matrix.trace_add, htr_ZB₀, htr_ZE, htr_hat, htr_Y₀]
    have hsum_ident :
        (∑ i : q, (lam i * b₀ i ^ 2) * a i) + (∑ i : q, a i * lmax) =
          (∑ i : q, lmax * ((lam i * d₀ i) ^ 2 * a i)) + ∑ i : q, c₀ i ^ 2 * a i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lam i = lmax
      · simp [b₀, d₀, c₀, hi, ha_max_zero i hi]
      · have hsub_pos : 0 < lmax - lam i := sub_pos.mpr (lt_of_le_of_ne (hlmax_ge i) hi)
        have hne : lmax - lam i ≠ 0 := hsub_pos.ne'
        simp only [b₀, d₀, c₀, hi, ↓reduceIte, div_pow, Real.sq_sqrt hsub_pos.le]
        field_simp [hne]; ring
    have hmul_lmax1 : (∑ i : q, a i) * lmax = ∑ i : q, a i * lmax := Finset.sum_mul _ _ _
    have hmul_lmax2 : lmax * g₀ = ∑ i : q, lmax * ((lam i * d₀ i) ^ 2 * a i) :=
      Finset.mul_sum _ _ _
    linarith

/-- **Exact Gelbrich semidefinite strong duality**: for every positive radius `0 < ε` and
arbitrary positive-semidefinite matrices `S_hat, Z` (including singular `S_hat`), the worst-case
covariance expectation over `MeasureTheory.gelbrichCovBall S_hat ε` equals the LMI dual infimum
with zero duality gap. -/
theorem sSup_trace_mul_gelbrichCovBall_eq_sInf_lmi {ε : ℝ} (hε : 0 < ε)
    {S_hat Z : Matrix q q ℝ} (hS_hat : S_hat.PosSemidef) (hZ : Z.PosSemidef) :
    sSup ((fun S ↦ (Z * S).trace) '' MeasureTheory.gelbrichCovBall S_hat ε) =
      sInf {v : ℝ | ∃ (γ : ℝ) (Y : Matrix q q ℝ),
        IsGelbrichDualFeasible S_hat Z γ Y ∧ v = (ε ^ 2 - S_hat.trace) * γ + Y.trace} := by
  let P := (fun S ↦ (Z * S).trace) '' MeasureTheory.gelbrichCovBall S_hat ε
  let D := {v : ℝ | ∃ (γ : ℝ) (Y : Matrix q q ℝ),
    IsGelbrichDualFeasible S_hat Z γ Y ∧ v = (ε ^ 2 - S_hat.trace) * γ + Y.trace}
  suffices hsaddle : ∃ S_star ∈ MeasureTheory.gelbrichCovBall S_hat ε, ∃ γ_star Y_star,
      IsGelbrichDualFeasible S_hat Z γ_star Y_star ∧
        (Z * S_star).trace = (ε ^ 2 - S_hat.trace) * γ_star + Y_star.trace by
    rcases hsaddle with ⟨S_star, hS_star, γ_star, Y_star, hdual_star, hval_eq⟩
    have hp_mem : (Z * S_star).trace ∈ P := ⟨S_star, hS_star, rfl⟩
    have hd_mem : (ε ^ 2 - S_hat.trace) * γ_star + Y_star.trace ∈ D :=
      ⟨γ_star, Y_star, hdual_star, rfl⟩
    have hP_bdd : BddAbove P := ⟨(ε ^ 2 - S_hat.trace) * γ_star + Y_star.trace, ?_⟩
    · have hD_bdd : BddBelow D := ⟨(Z * S_star).trace, ?_⟩
      · apply le_antisymm
        · refine csSup_le ⟨_, hp_mem⟩ ?_
          rintro _ ⟨S, hS, rfl⟩
          refine le_csInf ⟨_, hd_mem⟩ ?_
          rintro _ ⟨γ, Y, hdual, rfl⟩
          exact trace_mul_le_gelbrichCovBallDual hS_hat hS hdual
        · calc sInf D ≤ (ε ^ 2 - S_hat.trace) * γ_star + Y_star.trace := csInf_le hD_bdd hd_mem
            _ = (Z * S_star).trace := hval_eq.symm
            _ ≤ sSup P := le_csSup hP_bdd hp_mem
      · rintro _ ⟨γ, Y, hdual, rfl⟩; exact trace_mul_le_gelbrichCovBallDual hS_hat hS_star hdual
    · rintro _ ⟨S, hS, rfl⟩; exact trace_mul_le_gelbrichCovBallDual hS_hat hS hdual_star
  by_cases hq : Nonempty q
  · obtain ⟨U, lam, hU1, hU2, hlam, hZ_eq⟩ := exists_orthogonal_diagonal_of_posSemidef hZ
    let lmax := Finset.univ.sup' Finset.univ_nonempty lam
    have hlmax_ge : ∀ i, lam i ≤ lmax := fun i ↦ Finset.le_sup' lam (Finset.mem_univ i)
    obtain ⟨i_star, _, hi_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
    have hlmax_eq : lmax = lam i_star := hi_star
    have hlmax_nonneg : 0 ≤ lmax := hlmax_eq.symm ▸ hlam i_star
    let W := CFC.sqrt S_hat * U
    let a : q → ℝ := fun i ↦ (Wᵀ * W).diag i
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      have h : a i = ∑ k : q, (W k i) ^ 2 := by
        simp only [a, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [h]; exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    let g : ℝ → ℝ := fun γ ↦ ∑ i : q, (lam i ^ 2 / (γ - lam i) ^ 2) * a i
    by_cases hcase1 : ∃ γ₁ > lmax, ε ^ 2 ≤ g γ₁
    · rcases hcase1 with ⟨γ₁, hγ₁, hg₁⟩
      obtain ⟨γ_star, hγ_star, hg_star⟩ := exists_strict_gamma_saddle hε ha_nonneg hγ₁ hg₁
      obtain ⟨hprimal, hdual, _, hval, _⟩ := primal_dual_at_strict_gamma hε.le hS_hat hU1 hU2
        hZ_eq (fun i ↦ lt_of_le_of_lt (hlmax_ge i) hγ_star)
        (lt_of_le_of_lt hlmax_nonneg hγ_star) hg_star
      exact ⟨_, hprimal, _, _, hdual, hval⟩
    · push Not at hcase1
      by_cases hlmax_zero : lmax = 0
      · have hZ0 : Z = 0 := by
          have hlam0 : ∀ i, lam i = 0 := fun i ↦
            le_antisymm (by linarith [hlmax_ge i]) (hlam i)
          rw [hZ_eq, show lam = fun _ ↦ 0 from funext hlam0, diagonal_zero, Matrix.mul_zero,
            Matrix.zero_mul]
        refine ⟨S_hat, MeasureTheory.self_mem_gelbrichCovBall hS_hat hε.le, 0, 0, ?_, by simp [hZ0]⟩
        rw [isGelbrichDualFeasible_iff, hZ0]; simp [Matrix.PosSemidef.zero]
      · have hlmax_pos : 0 < lmax := lt_of_le_of_ne hlmax_nonneg (Ne.symm hlmax_zero)
        obtain ⟨S_star, hS_star, Y₀, hdual₀, hval₀⟩ :=
          exists_boundary_gamma_saddle hε hS_hat hU1 hU2 hZ_eq hlmax_pos hlmax_ge hlmax_eq hcase1
        exact ⟨S_star, hS_star, lmax, Y₀, hdual₀, hval₀⟩
  · have : IsEmpty q := not_nonempty_iff.mp hq
    refine ⟨S_hat, MeasureTheory.self_mem_gelbrichCovBall hS_hat hε.le, 0, 0, ?_,
      by simp [Matrix.trace]⟩
    rw [isGelbrichDualFeasible_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · convert Matrix.PosSemidef.zero; ext i; exact isEmptyElim i
    · convert Matrix.PosSemidef.zero; ext (i | i) <;> exact isEmptyElim i

end GelbrichCore

end Optimization
