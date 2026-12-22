module

public import PaperLib.Probability.SpikedSampleCovariance.BilinearConcentration

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Truncation Transfer and Real Secular Matrix Limits Outside the Bulk

This module transfers the bulk upper-edge bound from `stdTruncMatrix` to `nestedMatrixSlice`
(`ae_upper_of_ae_upper_stdTrunc`) and performs analytic continuation from `z_m = q + i / (m + 1)`
to real `q > generalizedMPBulkEdge c H` (`ae_tendsto_secular_of_ae_upper`), discharging the secular
hypothesis `hsec` of `bbp_phaseTransition_of_deterministic_limits`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section SecularLimits


private lemma l2_opNorm_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simp

private lemma map_ofReal_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma tendsto_matrix_of_entrywise {r : ℕ} {f : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {L : Matrix (Fin r) (Fin r) ℝ}
    (h : ∀ s t : Fin r, Tendsto (fun k ↦ f k s t) atTop (𝓝 (L s t))) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (M : Matrix (Fin r) (Fin r) ℝ) :
      ‖M‖ ≤ Real.sqrt (∑ s : Fin r, ∑ t : Fin r, (M s t) ^ 2) := by
    rw [← Matrix.frobeniusSq_def]
    exact (Real.le_sqrt (norm_nonneg M) (Matrix.frobeniusSq_nonneg M)).mpr
      (Matrix.l2_opNorm_sq_le_frobeniusSq M)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hle (f k - L)) ?_
  have hsum :
      Tendsto (fun k ↦ ∑ s : Fin r, ∑ t : Fin r, ((f k - L) s t) ^ 2) atTop (𝓝 0) := by
    have hsum0 : ∀ (S : Finset (Fin r)) (g : Fin r → ℕ → ℝ),
        (∀ i ∈ S, Tendsto (g i) atTop (𝓝 0)) →
        Tendsto (fun k ↦ ∑ i ∈ S, g i k) atTop (𝓝 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _ _; simp
      | cons a s ha ih =>
        intro g hg
        simp_rw [Finset.sum_cons]
        simpa using (hg a (Finset.mem_cons_self a s)).add
          (ih g fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
    refine hsum0 Finset.univ _ fun s _ ↦ hsum0 Finset.univ _ fun t _ ↦ ?_
    have hst : Tendsto (fun k ↦ f k s t - L s t) atTop (𝓝 0) := by
      simpa using (h s t).sub (tendsto_const_nhds (x := L s t))
    simpa [Matrix.sub_apply] using hst.pow 2
  simpa [Real.sqrt_zero] using hsum.sqrt

/-- **Truncation transfer of the bulk upper-edge bound**: if `λ₀(S₀(stdTrunc)) < q` eventually
almost surely for all rational `q > generalizedMPBulkEdge c H`, then the same holds for the
untruncated `nestedMatrixSlice`. -/
theorem ae_upper_of_ae_upper_stdTrunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (hupper_tr : ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0 < q) :
    ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue 0 < q := by
  intro q hq
  obtain ⟨q', hbq', hq'q⟩ := exists_rat_btwn hq
  filter_upwards [hupper_tr q' hbq',
    ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix hS hn_mono hM₄ hX,
    ae_eventually_l2_opNorm_stdTruncMatrix_le hS hn_mono hX] with ω htr hdiff htr_bd
  set C : ℝ := Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hS_diff_lim : Tendsto (fun k ↦
      ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
        Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖)
      atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦
        ‖(Real.sqrt (n k : ℝ))⁻¹ •
          (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖ *
          U * (‖(Real.sqrt (n k : ℝ))⁻¹ •
            (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖ + 2 * C))
        atTop (𝓝 (0 * U * (0 + 2 * C))) :=
      ((hdiff.mul tendsto_const_nhds).mul (hdiff.add tendsto_const_nhds))
    rw [zero_mul, zero_mul] at htop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
    filter_upwards [hB_norm, htr_bd] with k hBk hCk
    set X₁ := (Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω
    set X₂ := (Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω
    have hcomp (Z : Matrix (Fin (p k)) (Fin (n k)) ℝ) :
        Matrix.companionSampleCovariance (B k) Z =
          ((Real.sqrt (n k : ℝ))⁻¹ • Z)ᵀ * B k * ((Real.sqrt (n k : ℝ))⁻¹ • Z) := by
      rw [Matrix.companionSampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hsub_eq :
        Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
          Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω) =
        (X₁ - X₂)ᵀ * B k * X₁ + X₂ᵀ * B k * (X₁ - X₂) := by
      rw [hcomp, hcomp]
      simp only [X₁, X₂, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hX12 : X₁ - X₂ = (Real.sqrt (n k : ℝ))⁻¹ •
        (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω) :=
      (smul_sub _ _ _).symm
    have hX1_bd : ‖X₁‖ ≤ ‖X₁ - X₂‖ + C := by
      calc ‖X₁‖ = ‖(X₁ - X₂) + X₂‖ := by simp
        _ ≤ ‖X₁ - X₂‖ + ‖X₂‖ := norm_add_le _ _
        _ ≤ ‖X₁ - X₂‖ + C := add_le_add le_rfl hCk
    rw [hsub_eq]
    have htr1 : ‖(X₁ - X₂)ᵀ * B k * X₁‖ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ := by
      calc ‖(X₁ - X₂)ᵀ * B k * X₁‖
          ≤ ‖(X₁ - X₂)ᵀ * B k‖ * ‖X₁‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(X₁ - X₂)ᵀ‖ * ‖B k‖) * ‖X₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖X₁ - X₂‖ * ‖B k‖ * ‖X₁‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ := by gcongr
    have htr2 : ‖X₂ᵀ * B k * (X₁ - X₂)‖ ≤ C * U * ‖X₁ - X₂‖ := by
      calc ‖X₂ᵀ * B k * (X₁ - X₂)‖
          ≤ ‖X₂ᵀ * B k‖ * ‖X₁ - X₂‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖X₂ᵀ‖ * ‖B k‖) * ‖X₁ - X₂‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖X₂‖ * ‖B k‖ * ‖X₁ - X₂‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ C * U * ‖X₁ - X₂‖ := by gcongr
    calc ‖(X₁ - X₂)ᵀ * B k * X₁ + X₂ᵀ * B k * (X₁ - X₂)‖
        ≤ ‖(X₁ - X₂)ᵀ * B k * X₁‖ + ‖X₂ᵀ * B k * (X₁ - X₂)‖ :=
          norm_add_le _ _
      _ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ + C * U * ‖X₁ - X₂‖ := add_le_add htr1 htr2
      _ = ‖X₁ - X₂‖ * U * (‖X₁‖ + C) := by ring
      _ ≤ ‖X₁ - X₂‖ * U * (‖X₁ - X₂‖ + 2 * C) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ‖(Real.sqrt (n k : ℝ))⁻¹ •
            (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖ *
            U * (‖(Real.sqrt (n k : ℝ))⁻¹ •
              (nestedMatrixSlice X (p k) (n k) ω -
                stdTruncMatrix X P (p k) (n k) ω)‖ + 2 * C) := by rw [hX12]
  have hS_small : ∀ᶠ k in atTop,
      ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
        Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖ <
      (q : ℝ) - (q' : ℝ) :=
    hS_diff_lim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [htr, hS_small] with k htrk hdk
  have hpsd1 := Matrix.posSemidef_companionSampleCovariance (hB_psd k)
    (nestedMatrixSlice X (p k) (n k) ω)
  have hpsd2 := Matrix.posSemidef_companionSampleCovariance (hB_psd k)
    (stdTruncMatrix X P (p k) (n k) ω)
  have h1 : (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
      (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue 0 =
      ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω)‖ :=
    hpsd1.l2_opNorm_eq_nthEigenvalue_zero.symm
  have h2 : (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
      (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0 =
      ‖Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖ :=
    hpsd2.l2_opNorm_eq_nthEigenvalue_zero.symm
  rw [h1]
  rw [h2] at htrk
  have htri : ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω)‖ ≤
      ‖Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖ +
        ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
          Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖ := by
    calc ‖Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω)‖
        = ‖Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω) +
            (Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
              Matrix.companionSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω))‖ := by
          simp
      _ ≤ _ := norm_add_le _ _
  linarith

private lemma l2_opNorm_inv_smul_sub_and_complex_le {n : ℕ} [Nonempty (Fin n)]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {q δ : ℝ} (hδ : 0 < δ)
    (hgap : hS.nthEigenvalue 0 ≤ q - δ) :
    IsUnit (q • (1 : Matrix (Fin n) (Fin n) ℝ) - S) ∧
    ‖(q • (1 : Matrix (Fin n) (Fin n) ℝ) - S)⁻¹‖ ≤ δ⁻¹ ∧
    ∀ {v : ℝ}, 0 < v →
      IsUnit (S.map Complex.ofReal - ((q : ℂ) + (v : ℂ) * I) • 1) ∧
      ‖(S.map Complex.ofReal - ((q : ℂ) + (v : ℂ) * I) • 1)⁻¹‖ ≤ δ⁻¹ := by
  have heig (i : Fin n) : hS.eigenvalues i ≤ q - δ := by
    have h0 : hS.nthEigenvalue 0 = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hS.nthEigenvalue_of_lt Fintype.card_pos
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have heq : hS.eigenvalues i = hS.eigenvalues₀ (e.symm i) := by
      simpa [e] using hS.eigenvalues_apply_equivOfCardEq (e.symm i)
    have hle : hS.eigenvalues₀ (e.symm i) ≤ hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hS.eigenvalues₀_antitone (Fin.zero_le _)
    linarith
  -- Real spectral diagonalization `S = U * diag(λ) * Uᵀ`
  set U : Matrix (Fin n) (Fin n) ℝ := (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have h1U : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hS_spec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_real_eq_id] using hS.spectral_theorem
  have hR_eq : q • (1 : Matrix (Fin n) (Fin n) ℝ) - S =
      U * Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [hS_spec]
    calc q • 1 - U * Matrix.diagonal hS.eigenvalues * Uᵀ
        = U * (q • 1 - Matrix.diagonal hS.eigenvalues) * Uᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hU1]
      _ = U * Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hd_pos (i : Fin n) : 0 < q - hS.eigenvalues i := by linarith [heig i]
  have hR_mul : (q • 1 - S) *
      (U * Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * Uᵀ) = 1 := by
    rw [hR_eq]
    calc U * Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) * Uᵀ *
            (U * Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) *
            Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹)) * Uᵀ := by
          rw [h1U, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hd_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hR_lmul : (U * Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * Uᵀ) *
      (q • 1 - S) = 1 := by
    rw [hR_eq]
    calc U * Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * Uᵀ *
            (U * Matrix.diagonal (fun i ↦ q - hS.eigenvalues i) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ q - hS.eigenvalues i)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) *
            Matrix.diagonal (fun i ↦ q - hS.eigenvalues i)) * Uᵀ := by
          rw [h1U, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [inv_mul_cancel₀ (hd_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hR_unit : IsUnit (q • (1 : Matrix (Fin n) (Fin n) ℝ) - S) :=
    ⟨⟨_, _, hR_mul, hR_lmul⟩, rfl⟩
  have hR_inv : (q • (1 : Matrix (Fin n) (Fin n) ℝ) - S)⁻¹ =
      U * Matrix.diagonal (fun i ↦ (q - hS.eigenvalues i)⁻¹) * Uᵀ :=
    Matrix.inv_eq_right_inv hR_mul
  have hR_norm : ‖(q • (1 : Matrix (Fin n) (Fin n) ℝ) - S)⁻¹‖ ≤ δ⁻¹ := by
    rw [hR_inv]
    have hU_eq : Uᵀ = ((star hS.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) := by
      simp [U, Matrix.star_eq_conjTranspose]
    have hU0 : U = (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [hU_eq, CStarRing.norm_mul_coe_unitary, hU0, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd_pos i))]
    exact inv_anti₀ hδ (by linarith [heig i])
  refine ⟨hR_unit, hR_norm, fun {v} hv ↦ ?_⟩
  set z : ℂ := (q : ℂ) + (v : ℂ) * I
  set Uℂ : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  have hUℂ_mem : Uℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hct : Uℂᴴ = Uᵀ.map Complex.ofReal := by
      ext i j; simp [Uℂ, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Matrix.star_eq_conjTranspose, hct, show Uℂ = U.map Complex.ofReal from rfl,
      ← map_ofReal_mul, hU1, Matrix.map_one Complex.ofReal (by simp) (by simp)]
  let uℂ : Matrix.unitaryGroup (Fin n) ℂ := ⟨Uℂ, hUℂ_mem⟩
  have hUℂ1 : Uℂ * Uℂᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUℂ_mem
  have h1Uℂ : Uℂᴴ * Uℂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hUℂ_mem
  have hSC : S.map Complex.ofReal - z • 1 =
      Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * Uℂᴴ := by
    have hct : Uℂᴴ = Uᵀ.map Complex.ofReal := by
      ext i j; simp [Uℂ, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hSm : S.map Complex.ofReal =
        Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * Uℂᴴ := by
      conv_lhs => rw [hS_spec]
      rw [map_ofReal_mul, map_ofReal_mul, hct]; congr 2
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hSm]
    calc Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * Uℂᴴ - z • 1
        = Uℂ * (Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) - z • 1) * Uℂᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hUℂ1]
      _ = Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * Uℂᴴ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hd_ge (i : Fin n) : δ ≤ ‖(hS.eigenvalues i : ℂ) - z‖ := by
    have hre : ((hS.eigenvalues i : ℂ) - z).re = hS.eigenvalues i - q := by simp [z]
    calc δ ≤ q - hS.eigenvalues i := by linarith [heig i]
      _ = |hS.eigenvalues i - q| := by rw [abs_sub_comm, abs_of_pos (hd_pos i)]
      _ = |((hS.eigenvalues i : ℂ) - z).re| := by rw [hre]
      _ ≤ ‖(hS.eigenvalues i : ℂ) - z‖ := Complex.abs_re_le_norm _
  have hne (i : Fin n) : (hS.eigenvalues i : ℂ) - z ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hd_ge i))
  have hC_mul : (S.map Complex.ofReal - z • 1) *
      (Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ) = 1 := by
    rw [hSC]
    calc Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * Uℂᴴ *
            (Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ)
        = Uℂ * (Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * (Uℂᴴ * Uℂ) *
            Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹)) * Uℂᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Uℂ * (Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) *
            Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹)) * Uℂᴴ := by
          rw [h1Uℂ, Matrix.mul_one]
      _ = Uℂ * 1 * Uℂᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hne i)]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUℂ1]
  have hC_lmul :
      (Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ) *
        (S.map Complex.ofReal - z • 1) = 1 := by
    rw [hSC]
    calc (Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ) *
            (Uℂ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * Uℂᴴ)
        = Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * (Uℂᴴ * Uℂ) *
            Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z) * Uℂᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Uℂ * (Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) *
            Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ) - z)) * Uℂᴴ := by
          rw [h1Uℂ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uℂ * 1 * Uℂᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [inv_mul_cancel₀ (hne i)]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUℂ1]
  have hC_unit : IsUnit (S.map Complex.ofReal - z • 1) := ⟨⟨_, _, hC_mul, hC_lmul⟩, rfl⟩
  have hC_inv : (S.map Complex.ofReal - z • 1)⁻¹ =
      Uℂ * Matrix.diagonal (fun i ↦ ((hS.eigenvalues i : ℂ) - z)⁻¹) * Uℂᴴ :=
    Matrix.inv_eq_right_inv hC_mul
  refine ⟨hC_unit, ?_⟩
  rw [hC_inv]
  have hUℂ_st :
      Uℂᴴ = ((star uℂ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    simp [uℂ, Matrix.star_eq_conjTranspose]
  have hUℂ_coe : Uℂ = (uℂ : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hUℂ_st, CStarRing.norm_mul_coe_unitary, hUℂ_coe, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).2 fun i ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hδ (hd_ge i)

/-- **Almost-sure convergence of the real `r × r` secular matrix outside the bulk**:
discharges `hsec` of `bbp_phaseTransition_of_deterministic_limits` from the upper bulk-edge bound
for `stdTruncMatrix` and `ae_tendsto_bilinear_compRes_stdTrunc`. -/
theorem ae_tendsto_secular_of_ae_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ} (hS : IsMarchenkoPasturSchedule p n c)
    (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {r : ℕ} {U₁ : ∀ k, Matrix (Fin (p k)) (Fin r) ℝ}
    (hU₁_ortho : ∀ᶠ k in atTop, (U₁ k)ᵀ * U₁ k = 1)
    (hTU₁ : ∀ᶠ k in atTop, CFC.sqrt (B k) * U₁ k = 0)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    (hupper_tr : ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0 < q) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      Tendsto (fun k ↦
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
          (Real.sqrt (n k : ℝ))⁻¹ • ((nestedMatrixSlice X (p k) (n k) ω)ᵀ * U₁ k)
        let S₀k := Matrix.companionSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω)
        Wkᵀ * ((q : ℝ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ) - S₀k)⁻¹ * Wk)
        atTop (𝓝 ((realCompanionNegStieltjes c H (q : ℝ)) •
          (1 : Matrix (Fin r) (Fin r) ℝ))) := by
  have hc := hS.aspectRatio_pos
  have hae_up : ∀ᵐ ω ∂P, ∀ q : ℚ, generalizedMPBulkEdge c H < (q : ℝ) →
      ∀ᶠ k in atTop,
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (stdTruncMatrix X P (p k) (n k) ω)).nthEigenvalue 0 < q :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : generalizedMPBulkEdge c H < (q : ℝ)
      · filter_upwards [hupper_tr q hq] with ω hω _; exact hω
      · exact ae_of_all _ fun _ h ↦ absurd h hq
  have hae_bilin : ∀ᵐ ω ∂P, ∀ (q : ℚ) (m : ℕ) (s t : Fin r),
      Tendsto (fun k ↦
        let Zk := stdTruncMatrix X P (p k) (n k) ω
        let Wk : Matrix (Fin (n k)) (Fin r) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • (Zkᵀ * U₁ k)
        let zm : ℂ := ((q : ℝ) : ℂ) + ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * I
        ((Wk.map Complex.ofReal)ᵀ * compRes (scaledSqrtMul (B k) Zk) zm *
          Wk.map Complex.ofReal) s t)
        atTop (𝓝 (if s = t then
          generalizedCompanionMPStieltjes c H
            (((q : ℝ) : ℂ) + ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * I) else 0)) :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun s ↦
      ae_all_iff.mpr fun t ↦
        ae_tendsto_bilinear_compRes_stdTrunc hS hn_mono hM₄ hB_psd hH hU hB_norm hB_spec
          hU₁_ortho hTU₁ hX
          (z := ((q : ℝ) : ℂ) + ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * I)
          (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
                zero_add, add_zero]
              positivity) s t
  filter_upwards [hae_up, hae_bilin,
    ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix hS hn_mono hM₄ hX,
    ae_eventually_l2_opNorm_stdTruncMatrix_le hS hn_mono hX]
    with ω hup_ω hbilin_ω hdiff_ω htr_bd_ω
  set C : ℝ := Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  intro q hq
  obtain ⟨q', hbq', hq'q⟩ := exists_rat_btwn hq
  set δ : ℝ := ((q : ℝ) - (q' : ℝ)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Companion MP measure support lies in `[0, b + (q' - b) / 4]`
  have hμb_cnp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have _ := hμb_cnp.isProbabilityMeasure
  have hμb_ae : ∀ᵐ x ∂generalizedCompanionMPMeasure c H, x ≤ (q' : ℝ) := by
    have hε0 : 0 < (q' : ℝ) - generalizedMPBulkEdge c H := by linarith
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hev⟩ :=
      eventually_outside_support_silverstein_bounds (c_seq := fun _ ↦ c) (fun _ ↦ hc) hc
        tendsto_const_nhds (H_seq := fun _ ↦ H) (fun _ ↦ hH) hH tendsto_const_nhds
        tendsto_const_nhds hε0 (le_refl _)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    have hsub := (hk₀ k₀ le_rfl).1
    rw [ae_iff]
    refine measure_mono_null (fun x (hx : ¬x ≤ (q' : ℝ)) ↦
      show x ∈ (generalizedCompanionMPMeasure c H).supportᶜ from fun hmem ↦ ?_)
      Measure.measure_compl_support
    have hx_le : x ≤ generalizedMPBulkEdge c H + ((q' : ℝ) - generalizedMPBulkEdge c H) / 4 :=
      (hsub hmem).2
    exact hx (by linarith)
  -- Operator-norm convergence of `S₀_raw - S₀_tr` and `W_raw - W_tr`
  let Z_raw (k : ℕ) := nestedMatrixSlice X (p k) (n k) ω
  let Z_tr (k : ℕ) := stdTruncMatrix X P (p k) (n k) ω
  let W_raw (k : ℕ) : Matrix (Fin (n k)) (Fin r) ℝ :=
    (Real.sqrt (n k : ℝ))⁻¹ • ((Z_raw k)ᵀ * U₁ k)
  let W_tr (k : ℕ) : Matrix (Fin (n k)) (Fin r) ℝ :=
    (Real.sqrt (n k : ℝ))⁻¹ • ((Z_tr k)ᵀ * U₁ k)
  let S_raw (k : ℕ) := Matrix.companionSampleCovariance (B k) (Z_raw k)
  let S_tr (k : ℕ) := Matrix.companionSampleCovariance (B k) (Z_tr k)
  have hU₁_norm : ∀ᶠ k in atTop, ‖U₁ k‖ ≤ 1 := by
    filter_upwards [hU₁_ortho] with k hk
    have hsq : ‖U₁ k‖ ^ 2 = ‖(U₁ k)ᵀ * U₁ k‖ := by
      simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose_mul_self (U₁ k)).symm
    rw [hk] at hsq
    have h1 : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (U₁ k)]
  have hW_diff_lim : Tendsto (fun k ↦ ‖W_raw k - W_tr k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_ω
    filter_upwards [hU₁_norm] with k hUk
    have heq : W_raw k - W_tr k =
        ((Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k))ᵀ * U₁ k := by
      simp only [W_raw, W_tr, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul,
        Matrix.sub_mul, smul_sub]
    rw [heq]
    calc ‖((Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k))ᵀ * U₁ k‖
        ≤ ‖((Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k))ᵀ‖ * ‖U₁ k‖ :=
          Matrix.l2_opNorm_mul _ _
      _ = ‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ * ‖U₁ k‖ := by
          rw [l2_opNorm_transpose_eq]
      _ ≤ ‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ * 1 :=
          mul_le_mul_of_nonneg_left hUk (norm_nonneg _)
      _ = ‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ := mul_one _
  have hW_tr_bd : ∀ᶠ k in atTop, ‖W_tr k‖ ≤ C := by
    filter_upwards [htr_bd_ω, hU₁_norm] with k hCk hUk
    have heq : W_tr k = ((Real.sqrt (n k : ℝ))⁻¹ • Z_tr k)ᵀ * U₁ k := by
      simp [W_tr, Matrix.transpose_smul, Matrix.smul_mul]
    rw [heq]
    calc ‖((Real.sqrt (n k : ℝ))⁻¹ • Z_tr k)ᵀ * U₁ k‖
        ≤ ‖((Real.sqrt (n k : ℝ))⁻¹ • Z_tr k)ᵀ‖ * ‖U₁ k‖ :=
          Matrix.l2_opNorm_mul _ _
      _ = ‖(Real.sqrt (n k : ℝ))⁻¹ • Z_tr k‖ * ‖U₁ k‖ := by
          rw [l2_opNorm_transpose_eq]
      _ ≤ C * 1 := mul_le_mul hCk hUk (norm_nonneg _) hC_nn
      _ = C := mul_one _
  have hS_diff_lim : Tendsto (fun k ↦ ‖S_raw k - S_tr k‖) atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦
        ‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ *
          U * (‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ + 2 * C))
        atTop (𝓝 (0 * U * (0 + 2 * C))) :=
      ((hdiff_ω.mul tendsto_const_nhds).mul (hdiff_ω.add tendsto_const_nhds))
    rw [zero_mul, zero_mul] at htop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
    filter_upwards [hB_norm, htr_bd_ω] with k hBk hCk
    set X₁ := (Real.sqrt (n k : ℝ))⁻¹ • Z_raw k
    set X₂ := (Real.sqrt (n k : ℝ))⁻¹ • Z_tr k
    have hcomp (Z : Matrix (Fin (p k)) (Fin (n k)) ℝ) :
        Matrix.companionSampleCovariance (B k) Z =
          ((Real.sqrt (n k : ℝ))⁻¹ • Z)ᵀ * B k * ((Real.sqrt (n k : ℝ))⁻¹ • Z) := by
      rw [Matrix.companionSampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hsub_eq : S_raw k - S_tr k =
        (X₁ - X₂)ᵀ * B k * X₁ + X₂ᵀ * B k * (X₁ - X₂) := by
      dsimp only [S_raw, S_tr]; rw [hcomp, hcomp]
      simp only [X₁, X₂, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hX12 : X₁ - X₂ = (Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k) :=
      (smul_sub _ _ _).symm
    have hX1_bd : ‖X₁‖ ≤ ‖X₁ - X₂‖ + C := by
      calc ‖X₁‖ = ‖(X₁ - X₂) + X₂‖ := by simp
        _ ≤ ‖X₁ - X₂‖ + ‖X₂‖ := norm_add_le _ _
        _ ≤ ‖X₁ - X₂‖ + C := add_le_add le_rfl hCk
    rw [hsub_eq]
    have htr1 : ‖(X₁ - X₂)ᵀ * B k * X₁‖ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ := by
      calc ‖(X₁ - X₂)ᵀ * B k * X₁‖
          ≤ ‖(X₁ - X₂)ᵀ * B k‖ * ‖X₁‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(X₁ - X₂)ᵀ‖ * ‖B k‖) * ‖X₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖X₁ - X₂‖ * ‖B k‖ * ‖X₁‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ := by gcongr
    have htr2 : ‖X₂ᵀ * B k * (X₁ - X₂)‖ ≤ C * U * ‖X₁ - X₂‖ := by
      calc ‖X₂ᵀ * B k * (X₁ - X₂)‖
          ≤ ‖X₂ᵀ * B k‖ * ‖X₁ - X₂‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖X₂ᵀ‖ * ‖B k‖) * ‖X₁ - X₂‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖X₂‖ * ‖B k‖ * ‖X₁ - X₂‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ C * U * ‖X₁ - X₂‖ := by gcongr
    calc ‖(X₁ - X₂)ᵀ * B k * X₁ + X₂ᵀ * B k * (X₁ - X₂)‖
        ≤ ‖(X₁ - X₂)ᵀ * B k * X₁‖ + ‖X₂ᵀ * B k * (X₁ - X₂)‖ :=
          norm_add_le _ _
      _ ≤ ‖X₁ - X₂‖ * U * ‖X₁‖ + C * U * ‖X₁ - X₂‖ := add_le_add htr1 htr2
      _ = ‖X₁ - X₂‖ * U * (‖X₁‖ + C) := by ring
      _ ≤ ‖X₁ - X₂‖ * U * (‖X₁ - X₂‖ + 2 * C) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ * U *
            (‖(Real.sqrt (n k : ℝ))⁻¹ • (Z_raw k - Z_tr k)‖ + 2 * C) := by rw [hX12]
  -- Perturbation: `‖W_rawᵀ (q - S_raw)⁻¹ W_raw - W_trᵀ (q - S_tr)⁻¹ W_tr‖ → 0`
  have hraw_tr_lim : Tendsto (fun k ↦
      ‖(W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k -
        (W_tr k)ᵀ * ((q : ℝ) • 1 - S_tr k)⁻¹ * W_tr k‖) atTop (𝓝 0) := by
    have htop : Tendsto (fun k ↦
        ‖W_raw k - W_tr k‖ * δ⁻¹ * (‖W_raw k - W_tr k‖ + 2 * C) +
          C * (δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹) * C) atTop (𝓝 0) := by
      have h1 := ((hW_diff_lim.mul (tendsto_const_nhds (x := δ⁻¹))).mul
        (hW_diff_lim.add (tendsto_const_nhds (x := 2 * C))))
      have h2 := (((tendsto_const_nhds (x := C)).mul
        (((tendsto_const_nhds (x := δ⁻¹)).mul hS_diff_lim).mul
          (tendsto_const_nhds (x := δ⁻¹)))).mul (tendsto_const_nhds (x := C)))
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
    filter_upwards [hup_ω q' hbq', hS_diff_lim.eventually (Iio_mem_nhds hδ), hW_tr_bd]
      with k htr_k hSd_k hWtk
    have hgap_tr : (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
        (Z_tr k)).nthEigenvalue 0 ≤ (q : ℝ) - δ := by
      dsimp only [δ]; linarith
    have hgap_raw : (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
        (Z_raw k)).nthEigenvalue 0 ≤ (q : ℝ) - δ := by
      have hpsd1 := Matrix.posSemidef_companionSampleCovariance (hB_psd k) (Z_raw k)
      have hpsd2 := Matrix.posSemidef_companionSampleCovariance (hB_psd k) (Z_tr k)
      rw [← hpsd1.l2_opNorm_eq_nthEigenvalue_zero]
      rw [← hpsd2.l2_opNorm_eq_nthEigenvalue_zero] at htr_k
      have htri : ‖S_raw k‖ ≤ ‖S_tr k‖ + ‖S_raw k - S_tr k‖ := by
        calc ‖S_raw k‖ = ‖S_tr k + (S_raw k - S_tr k)‖ := by simp
          _ ≤ _ := norm_add_le _ _
      dsimp only [δ] at hSd_k ⊢; linarith
    obtain ⟨hu_tr, hn_tr, _⟩ := l2_opNorm_inv_smul_sub_and_complex_le
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z_tr k)) hδ hgap_tr
    obtain ⟨hu_raw, hn_raw, _⟩ := l2_opNorm_inv_smul_sub_and_complex_le
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z_raw k)) hδ hgap_raw
    set R1 := ((q : ℝ) • 1 - S_raw k)⁻¹
    set R2 := ((q : ℝ) • 1 - S_tr k)⁻¹
    have hR_sub : R1 - R2 = R1 * (S_raw k - S_tr k) * R2 := by
      have h1 : R1 * ((q : ℝ) • 1 - S_raw k) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_raw)
      have h2 : ((q : ℝ) • 1 - S_tr k) * R2 = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_tr)
      calc R1 - R2
          = R1 * (((q : ℝ) • 1 - S_tr k) * R2) -
              (R1 * ((q : ℝ) • 1 - S_raw k)) * R2 := by
            rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
        _ = R1 * (((q : ℝ) • 1 - S_tr k) - ((q : ℝ) • 1 - S_raw k)) * R2 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = R1 * (S_raw k - S_tr k) * R2 := by congr 2; abel
    have hR_diff : ‖R1 - R2‖ ≤ δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹ := by
      rw [hR_sub]
      calc ‖R1 * (S_raw k - S_tr k) * R2‖
          ≤ ‖R1 * (S_raw k - S_tr k)‖ * ‖R2‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖R1‖ * ‖S_raw k - S_tr k‖) * ‖R2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹ := by gcongr
    have hdecomp : (W_raw k)ᵀ * R1 * W_raw k - (W_tr k)ᵀ * R2 * W_tr k =
        ((W_raw k - W_tr k)ᵀ * R1 * W_raw k + (W_tr k)ᵀ * R1 * (W_raw k - W_tr k)) +
          (W_tr k)ᵀ * (R1 - R2) * W_tr k := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hW1_bd : ‖W_raw k‖ ≤ ‖W_raw k - W_tr k‖ + C := by
      calc ‖W_raw k‖ = ‖(W_raw k - W_tr k) + W_tr k‖ := by simp
        _ ≤ ‖W_raw k - W_tr k‖ + ‖W_tr k‖ := norm_add_le _ _
        _ ≤ ‖W_raw k - W_tr k‖ + C := add_le_add le_rfl hWtk
    have h1 : ‖(W_raw k - W_tr k)ᵀ * R1 * W_raw k‖ ≤
        ‖W_raw k - W_tr k‖ * δ⁻¹ * ‖W_raw k‖ := by
      calc ‖(W_raw k - W_tr k)ᵀ * R1 * W_raw k‖
          ≤ ‖(W_raw k - W_tr k)ᵀ * R1‖ * ‖W_raw k‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(W_raw k - W_tr k)ᵀ‖ * ‖R1‖) * ‖W_raw k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖W_raw k - W_tr k‖ * ‖R1‖ * ‖W_raw k‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ ‖W_raw k - W_tr k‖ * δ⁻¹ * ‖W_raw k‖ := by gcongr
    have h2 : ‖(W_tr k)ᵀ * R1 * (W_raw k - W_tr k)‖ ≤
        C * δ⁻¹ * ‖W_raw k - W_tr k‖ := by
      calc ‖(W_tr k)ᵀ * R1 * (W_raw k - W_tr k)‖
          ≤ ‖(W_tr k)ᵀ * R1‖ * ‖W_raw k - W_tr k‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(W_tr k)ᵀ‖ * ‖R1‖) * ‖W_raw k - W_tr k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖W_tr k‖ * ‖R1‖ * ‖W_raw k - W_tr k‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ C * δ⁻¹ * ‖W_raw k - W_tr k‖ := by gcongr
    have h3 : ‖(W_tr k)ᵀ * (R1 - R2) * W_tr k‖ ≤
        C * (δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹) * C := by
      calc ‖(W_tr k)ᵀ * (R1 - R2) * W_tr k‖
          ≤ ‖(W_tr k)ᵀ * (R1 - R2)‖ * ‖W_tr k‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(W_tr k)ᵀ‖ * ‖R1 - R2‖) * ‖W_tr k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖W_tr k‖ * ‖R1 - R2‖ * ‖W_tr k‖ := by rw [l2_opNorm_transpose_eq]
        _ ≤ C * (δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹) * C := by gcongr
    rw [hdecomp]
    calc ‖((W_raw k - W_tr k)ᵀ * R1 * W_raw k + (W_tr k)ᵀ * R1 * (W_raw k - W_tr k)) +
            (W_tr k)ᵀ * (R1 - R2) * W_tr k‖
        ≤ (‖(W_raw k - W_tr k)ᵀ * R1 * W_raw k‖ +
            ‖(W_tr k)ᵀ * R1 * (W_raw k - W_tr k)‖) +
            ‖(W_tr k)ᵀ * (R1 - R2) * W_tr k‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖W_raw k - W_tr k‖ * δ⁻¹ * ‖W_raw k‖ +
            C * δ⁻¹ * ‖W_raw k - W_tr k‖) +
            C * (δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹) * C :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ ‖W_raw k - W_tr k‖ * δ⁻¹ * (‖W_raw k - W_tr k‖ + 2 * C) +
            C * (δ⁻¹ * ‖S_raw k - S_tr k‖ * δ⁻¹) * C := by
          refine add_le_add ?_ le_rfl
          have heq : ‖W_raw k - W_tr k‖ * δ⁻¹ * ‖W_raw k‖ +
              C * δ⁻¹ * ‖W_raw k - W_tr k‖ =
              ‖W_raw k - W_tr k‖ * δ⁻¹ * (‖W_raw k‖ + C) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Entrywise convergence via `ε / 4` analytic continuation from `z_m = q + i / (m + 1)`
  refine tendsto_matrix_of_entrywise fun s t ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (show (0 : ℝ) < ε * δ ^ 2 / (4 * (C ^ 2 + 1)) by positivity)
  set vm : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  have hvm_pos : 0 < vm := by positivity
  set zm : ℂ := ((q : ℝ) : ℂ) + (vm : ℂ) * I
  have hzm_im : 0 < zm.im := by simp [zm, hvm_pos]
  have hvm_bd : (C ^ 2 + 1) * (vm / δ ^ 2) < ε / 4 := by
    have hm' : vm < ε * δ ^ 2 / (4 * (C ^ 2 + 1)) := by simpa [vm, one_div] using hm
    calc (C ^ 2 + 1) * (vm / δ ^ 2)
        < (C ^ 2 + 1) * ((ε * δ ^ 2 / (4 * (C ^ 2 + 1))) / δ ^ 2) := by gcongr
      _ = ε / 4 := by field_simp [hδ.ne', (show (0 : ℝ) < C ^ 2 + 1 by positivity).ne']
  -- Limit-side error: `‖realCompanionNegStieltjes c H q - (-m_∞(zm))‖ ≤ vm / δ^2`
  have hlim_err :
      ‖((if s = t then realCompanionNegStieltjes c H (q : ℝ) else 0 : ℝ) : ℂ) -
          (-(if s = t then generalizedCompanionMPStieltjes c H zm else 0))‖ ≤ vm / δ ^ 2 := by
    split_ifs with hst
    · have hreal_int : Integrable (fun x : ℝ ↦ ((q : ℝ) - x)⁻¹)
          (generalizedCompanionMPMeasure c H) :=
        Integrable.of_bound
          ((measurable_const.sub measurable_id).inv).aestronglyMeasurable δ⁻¹
          (hμb_ae.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by dsimp [δ] at *; linarith)]
            exact inv_anti₀ hδ (by dsimp [δ] at *; linarith))
      have hreal_intC : Integrable (fun x : ℝ ↦ (((q : ℝ) - x)⁻¹ : ℂ))
          (generalizedCompanionMPMeasure c H) := by
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hreal_int
      have hcast : (realCompanionNegStieltjes c H (q : ℝ) : ℂ) =
          ∫ x : ℝ, (((q : ℝ) - x)⁻¹ : ℂ) ∂generalizedCompanionMPMeasure c H := by
        rw [realCompanionNegStieltjes_def]
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hreal_int).symm
      have hm_eq : -generalizedCompanionMPStieltjes c H zm =
          ∫ x : ℝ, (zm - (x : ℂ))⁻¹ ∂generalizedCompanionMPMeasure c H := by
        rw [← resolventTransform_generalizedCompanionMPMeasure hc.le hH hzm_im,
          resolventTransform_def, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
        rw [← inv_neg]; congr 1; ring
      have hzm_int : Integrable (fun x : ℝ ↦ (zm - (x : ℂ))⁻¹)
          (generalizedCompanionMPMeasure c H) :=
        Integrable.of_bound
          ((measurable_const.sub Complex.continuous_ofReal.measurable).inv).aestronglyMeasurable
          vm⁻¹ (ae_of_all _ fun x ↦ by
            rw [norm_inv]
            refine inv_anti₀ hvm_pos ?_
            have him : (zm - (x : ℂ)).im = vm := by simp [zm]
            calc vm = |(zm - (x : ℂ)).im| := by rw [him, abs_of_pos hvm_pos]
              _ ≤ ‖zm - (x : ℂ)‖ := Complex.abs_im_le_norm _)
      rw [hcast, hm_eq, ← integral_sub hreal_intC hzm_int]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ᵐ (x : ℝ) ∂generalizedCompanionMPMeasure c H,
          ‖(((q : ℝ) - x)⁻¹ : ℂ) - (zm - (x : ℂ))⁻¹‖ ≤ vm / δ ^ 2 := by
        filter_upwards [hμb_ae] with x hx
        have hqx : δ ≤ (q : ℝ) - x := by dsimp [δ]; linarith
        have hqx_ne : ((q : ℝ) - x : ℂ) ≠ 0 := by
          exact_mod_cast (hδ.trans_le hqx).ne'
        have hzx_ge : δ ≤ ‖zm - (x : ℂ)‖ := by
          have hre : (zm - (x : ℂ)).re = (q : ℝ) - x := by simp [zm]
          calc δ ≤ (q : ℝ) - x := hqx
            _ = |(zm - (x : ℂ)).re| := by rw [hre, abs_of_pos (hδ.trans_le hqx)]
            _ ≤ ‖zm - (x : ℂ)‖ := Complex.abs_re_le_norm _
        have hzx_ne : zm - (x : ℂ) ≠ 0 := norm_pos_iff.mp (hδ.trans_le hzx_ge)
        have hsub : (((q : ℝ) - x)⁻¹ : ℂ) - (zm - (x : ℂ))⁻¹ =
            ((vm : ℂ) * I) / (((q : ℝ) - x : ℂ) * (zm - (x : ℂ))) := by
          have : (((q : ℝ) - x)⁻¹ : ℂ) = (((q : ℝ) - x : ℂ))⁻¹ := by simp
          rw [this]; field_simp [hqx_ne, hzx_ne]; dsimp [zm]; ring
        rw [hsub, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos hvm_pos]
        have h1 : ‖((q : ℝ) - x : ℂ)‖ = (q : ℝ) - x := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hδ.trans_le hqx)]
        rw [h1]
        have hden : δ ^ 2 ≤ ((q : ℝ) - x) * ‖zm - (x : ℂ)‖ := by
          rw [sq]; exact mul_le_mul hqx hzx_ge hδ.le (hδ.trans_le hqx).le
        exact div_le_div_of_nonneg_left hvm_pos.le (by positivity) hden
      have hint_sub : Integrable
          (fun x : ℝ ↦ ‖(((q : ℝ) - x)⁻¹ : ℂ) - (zm - (x : ℂ))⁻¹‖)
          (generalizedCompanionMPMeasure c H) :=
        (hreal_intC.sub hzm_int).norm
      exact (integral_mono_ae hint_sub (integrable_const (vm / δ ^ 2)) hpt).trans_eq (by simp)
    · simp only [Complex.ofReal_zero, neg_zero, sub_self, norm_zero]; positivity
  -- Combine all four pieces for eventually all `k`
  have hev_bilin : ∀ᶠ k in atTop,
      ‖(((W_tr k).map Complex.ofReal)ᵀ * compRes (scaledSqrtMul (B k) (Z_tr k)) zm *
          (W_tr k).map Complex.ofReal) s t -
        (if s = t then generalizedCompanionMPStieltjes c H zm else 0)‖ < ε / 4 := by
    have hbil_ev : ∀ᶠ k in atTop,
        dist
          (((let Zk := stdTruncMatrix X P (p k) (n k) ω
             let Wk : Matrix (Fin (n k)) (Fin r) ℝ :=
               (Real.sqrt (n k : ℝ))⁻¹ • (Zkᵀ * U₁ k)
             (Wk.map Complex.ofReal)ᵀ * compRes (scaledSqrtMul (B k) Zk) zm *
               Wk.map Complex.ofReal) s t))
          (if s = t then generalizedCompanionMPStieltjes c H zm else 0) < ε / 4 :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hbilin_ω q m s t)) (ε / 4) (by positivity))
    filter_upwards [hbil_ev] with k hk
    simpa [Z_tr, W_tr, zm, Complex.dist_eq] using hk
  have hev_all : ∀ᶠ k in atTop,
      dist (((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k) s t)
        (((realCompanionNegStieltjes c H (q : ℝ)) •
          (1 : Matrix (Fin r) (Fin r) ℝ)) s t) < ε := by
    filter_upwards [hraw_tr_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
      hup_ω q' hbq', hW_tr_bd, hev_bilin] with k hrt_k hup_k hWtk hbil_k
    have hgap_tr : (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
        (Z_tr k)).nthEigenvalue 0 ≤ (q : ℝ) - δ := by
      dsimp only [δ]; linarith
    obtain ⟨hu_tr, hn_tr, hzm_props⟩ := l2_opNorm_inv_smul_sub_and_complex_le
      (Matrix.isHermitian_companionSampleCovariance (hB_psd k) (Z_tr k)) hδ hgap_tr
    obtain ⟨hu_zm, hn_zm'⟩ := hzm_props hvm_pos
    -- Complex-continuation error on `tr`: `‖R_trℂ - (-compRes_tr(zm))‖ ≤ vm / δ^2`
    set R_tr := ((q : ℝ) • 1 - S_tr k)⁻¹
    set R_trℂ := R_tr.map Complex.ofReal
    set C_zm := compRes (scaledSqrtMul (B k) (Z_tr k)) zm
    have hC_zm_eq : C_zm = ((S_tr k).map Complex.ofReal - zm • 1)⁻¹ :=
      compRes_scaledSqrtMul_eq (hB_psd k) (Z_tr k) zm
    have hR_subC : R_trℂ - (-C_zm) = R_trℂ * (((vm : ℂ) * I) • 1) * (-C_zm) := by
      have h1 : R_trℂ * (((q : ℝ) • 1 - S_tr k).map Complex.ofReal) = 1 := by
        rw [show R_trℂ = R_tr.map Complex.ofReal from rfl, ← map_ofReal_mul,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_tr),
          Matrix.map_one Complex.ofReal (by simp) (by simp)]
      have h2 : (zm • 1 - (S_tr k).map Complex.ofReal) * (-C_zm) = 1 := by
        have hcomm : ((S_tr k).map Complex.ofReal - zm • 1) * C_zm = 1 := by
          rw [hC_zm_eq]
          exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_zm)
        calc (zm • 1 - (S_tr k).map Complex.ofReal) * (-C_zm)
            = ((S_tr k).map Complex.ofReal - zm • 1) * C_zm := by
              simp only [Matrix.mul_neg, Matrix.sub_mul]; abel
          _ = 1 := hcomm
      have hdiff_mat : (zm • 1 - (S_tr k).map Complex.ofReal) -
          (((q : ℝ) • 1 - S_tr k).map Complex.ofReal) = ((vm : ℂ) * I) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, zm]
      calc R_trℂ - (-C_zm)
          = R_trℂ * ((zm • 1 - (S_tr k).map Complex.ofReal) * (-C_zm)) -
              (R_trℂ * (((q : ℝ) • 1 - S_tr k).map Complex.ofReal)) * (-C_zm) := by
            rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
        _ = R_trℂ * ((zm • 1 - (S_tr k).map Complex.ofReal) -
              (((q : ℝ) • 1 - S_tr k).map Complex.ofReal)) * (-C_zm) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = R_trℂ * (((vm : ℂ) * I) • 1) * (-C_zm) := by rw [hdiff_mat]
    have hR_normC : ‖R_trℂ - (-C_zm)‖ ≤ vm / δ ^ 2 := by
      rw [hR_subC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, norm_smul, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hvm_pos]
      calc vm * ‖R_trℂ * (-C_zm)‖
          ≤ vm * (‖R_trℂ‖ * ‖-C_zm‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hvm_pos.le
        _ = vm * (‖R_tr‖ * ‖C_zm‖) := by rw [l2_opNorm_map_ofReal_eq, norm_neg]
        _ ≤ vm * (δ⁻¹ * δ⁻¹) := by
            rw [hC_zm_eq]; gcongr
        _ = vm / δ ^ 2 := by rw [div_eq_mul_inv, sq, mul_inv]
    have htr_zm_err :
        ‖((((W_tr k)ᵀ * R_tr * W_tr k) s t : ℝ) : ℂ) -
            (-((((W_tr k).map Complex.ofReal)ᵀ * C_zm * (W_tr k).map Complex.ofReal) s t))‖ ≤
          C ^ 2 * (vm / δ ^ 2) := by
      set Wℂ := (W_tr k).map Complex.ofReal
      have hmat : (((W_tr k)ᵀ * R_tr * W_tr k).map Complex.ofReal) - (-(Wℂᵀ * C_zm * Wℂ)) =
          Wℂᵀ * (R_trℂ - (-C_zm)) * Wℂ := by
        have h1 : ((W_tr k)ᵀ * R_tr * W_tr k).map Complex.ofReal = Wℂᵀ * R_trℂ * Wℂ := by
          rw [map_ofReal_mul, map_ofReal_mul]; rfl
        rw [h1]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
      have hent : ((((W_tr k)ᵀ * R_tr * W_tr k) s t : ℝ) : ℂ) -
          (-((Wℂᵀ * C_zm * Wℂ) s t)) = (Wℂᵀ * (R_trℂ - (-C_zm)) * Wℂ) s t := by
        simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply] using
          congrFun (congrFun hmat s) t
      rw [hent]
      refine (Matrix.norm_apply_le_l2_opNorm _ s t).trans ?_
      have hWℂ_norm : ‖Wℂ‖ ≤ C := by rw [l2_opNorm_map_ofReal_eq]; exact hWtk
      have hWℂT_norm : ‖Wℂᵀ‖ ≤ C := by
        have hct : Wℂᵀ = Wℂᴴ := by
          ext i j; simp [Wℂ, Matrix.conjTranspose_apply, Matrix.transpose_apply]
        rw [hct, Matrix.l2_opNorm_conjTranspose]; exact hWℂ_norm
      calc ‖Wℂᵀ * (R_trℂ - (-C_zm)) * Wℂ‖
          ≤ ‖Wℂᵀ * (R_trℂ - (-C_zm))‖ * ‖Wℂ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Wℂᵀ‖ * ‖R_trℂ - (-C_zm)‖) * ‖Wℂ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (C * (vm / δ ^ 2)) * C := by gcongr
        _ = C ^ 2 * (vm / δ ^ 2) := by ring
    -- Piece 1: raw vs tr entrywise
    have hp1 : ‖((((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k) s t : ℝ) : ℂ) -
        ((((W_tr k)ᵀ * R_tr * W_tr k) s t : ℝ) : ℂ)‖ < ε / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      have h1 := Matrix.norm_apply_le_l2_opNorm
        ((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k -
          (W_tr k)ᵀ * R_tr * W_tr k) s t
      simpa [Matrix.sub_apply] using h1.trans_lt hrt_k
    -- Piece 3: tr(zm) vs limit(zm)
    have hp3 : ‖(-((((W_tr k).map Complex.ofReal)ᵀ * C_zm * (W_tr k).map Complex.ofReal) s t)) -
        (-(if s = t then generalizedCompanionMPStieltjes c H zm else 0))‖ < ε / 4 := by
      rw [show -((((W_tr k).map Complex.ofReal)ᵀ * C_zm * (W_tr k).map Complex.ofReal) s t) -
          (-(if s = t then generalizedCompanionMPStieltjes c H zm else 0)) =
          -((((W_tr k).map Complex.ofReal)ᵀ * C_zm * (W_tr k).map Complex.ofReal) s t -
            (if s = t then generalizedCompanionMPStieltjes c H zm else 0)) by ring, norm_neg]
      exact hbil_k
    have htarget_eq :
        ((realCompanionNegStieltjes c H (q : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)) s t =
          if s = t then realCompanionNegStieltjes c H (q : ℝ) else 0 := by
      simp [Matrix.smul_apply, Matrix.one_apply]
    rw [htarget_eq, Real.dist_eq]
    have hnormC :
        |((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k) s t -
            (if s = t then realCompanionNegStieltjes c H (q : ℝ) else 0)| =
          ‖((((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k) s t : ℝ) : ℂ) -
            ((if s = t then realCompanionNegStieltjes c H (q : ℝ) else 0 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormC]
    set a1 : ℂ := ((((W_raw k)ᵀ * ((q : ℝ) • 1 - S_raw k)⁻¹ * W_raw k) s t : ℝ) : ℂ)
    set a2 : ℂ := ((((W_tr k)ᵀ * R_tr * W_tr k) s t : ℝ) : ℂ)
    set a3 : ℂ := -((((W_tr k).map Complex.ofReal)ᵀ * C_zm * (W_tr k).map Complex.ofReal) s t)
    set a4 : ℂ := -(if s = t then generalizedCompanionMPStieltjes c H zm else 0)
    set a5 : ℂ := ((if s = t then realCompanionNegStieltjes c H (q : ℝ) else 0 : ℝ) : ℂ)
    have htri :
        ‖a1 - a5‖ ≤ ‖a1 - a2‖ + ‖a2 - a3‖ + ‖a3 - a4‖ + ‖a5 - a4‖ := by
      have h12 : ‖a1 - a5‖ ≤ ‖a1 - a2‖ + ‖a2 - a5‖ :=
        norm_sub_le_norm_sub_add_norm_sub a1 a2 a5
      have h23 : ‖a2 - a5‖ ≤ ‖a2 - a3‖ + ‖a3 - a5‖ :=
        norm_sub_le_norm_sub_add_norm_sub a2 a3 a5
      have h34 : ‖a3 - a5‖ ≤ ‖a3 - a4‖ + ‖a4 - a5‖ :=
        norm_sub_le_norm_sub_add_norm_sub a3 a4 a5
      rw [norm_sub_rev a4 a5] at h34
      linarith
    have hsum24 : ‖a2 - a3‖ + ‖a5 - a4‖ < ε / 4 := by
      calc ‖a2 - a3‖ + ‖a5 - a4‖
          ≤ C ^ 2 * (vm / δ ^ 2) + vm / δ ^ 2 := add_le_add htr_zm_err hlim_err
        _ = (C ^ 2 + 1) * (vm / δ ^ 2) := by ring
        _ < ε / 4 := hvm_bd
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  exact ⟨N, fun k hk ↦ hN k hk⟩

end SecularLimits

end ProbabilityTheory
