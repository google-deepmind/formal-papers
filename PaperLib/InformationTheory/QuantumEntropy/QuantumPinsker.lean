module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.QuantumEntropy.PowersStormer
import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Projective Pinching DPI, Binary KL Comparison, and Quantum Pinsker's Inequality

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
establishes the Data Processing Inequality for Umegaki relative entropy under two-outcome
projective pinching (`Matrix.PosSemidef.relativeEntropy_pinch_le`), the classical binary
Kullback–Leibler comparison for two-outcome projective measurements
(`Matrix.IsDensityMatrix.binaryKL_pinch_le_ofReal_toReal_relativeEntropy`), Quantum Pinsker's
inequality (`Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_toReal_relativeEntropy`),
relative-entropy lower bounds on Uhlmann–Jozsa root fidelity, and `Fin 2` non-commuting and
support-failure sharpness witnesses under standard Lean axioms.

## Main declarations

- `Matrix.PosSemidef.relativeEntropy_pinch_le`.
- `Matrix.IsDensityMatrix.re_trace_mul_mem_unitInterval`,
  `Matrix.IsDensityMatrix.binaryKL_pinch_le_ofReal_toReal_relativeEntropy`,
  `Matrix.IsDensityMatrix.toReal_binaryKL_pinch_le_toReal_relativeEntropy`.
- `Matrix.IsDensityMatrix.two_mul_sq_traceDist_le_toReal_relativeEntropy`,
  `Matrix.IsDensityMatrix.schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy`,
  `Matrix.IsDensityMatrix.traceDist_le_sqrt_half_relativeEntropy`,
  `Matrix.IsDensityMatrix.traceDist_le_sqrt_two_mul_relativeEntropy`,
  `Matrix.IsDensityMatrix.one_sub_sqrt_div_two_le_rootFidelity_of_relativeEntropy_le`,
  `Matrix.IsDensityMatrix.one_sub_sqrt_le_rootFidelity_of_relativeEntropy_le`.
- `Matrix.exists_rootFidelity_pinsker_witness_fin_two`,
  `Matrix.exists_relativeEntropy_top_witness_fin_two`.

tex`,
Section (

 ). Classic references: F. Hiai, M. Ohya, and M. Tsukada,
*Pacific J. Math.* 96 (1981), 99–109; M. Ohya and D. Petz, *Quantum Entropy and Its Use*,
Springer, 1993.

## References

* Youle Wang, Guangxi Li, Xin Wang, *Variational quantum Gibbs state preparation with a
  truncated Taylor series*, arXiv:2005.08797 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Projective Pinching DPI and Quantum Pinsker's Inequality -/

section QuantumPinsker

variable {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma re_trace_nonneg_of_posSemidef {ι 𝔽 : Type*} [RCLike 𝔽] [Fintype ι]
    {A : Matrix ι ι 𝔽} (hA : A.PosSemidef) : 0 ≤ RCLike.re A.trace :=
  (RCLike.nonneg_iff.mp hA.trace_nonneg).1

private lemma isHermitian_pinch {P A : Matrix m m 𝕜} (hPh : P.IsHermitian) (hA : A.IsHermitian) :
    (P * A * P + (1 - P) * A * (1 - P)).IsHermitian := by
  have h1P : (1 - P).IsHermitian := isHermitian_one.sub hPh
  exact IsHermitian.add
    (by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hPh.eq, hA.eq, Matrix.mul_assoc])
    (by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, h1P.eq, hA.eq, Matrix.mul_assoc])

private lemma posSemidef_pinch {P A : Matrix m m 𝕜} (hPh : P.IsHermitian) (hA : A.PosSemidef) :
    (P * A * P + (1 - P) * A * (1 - P)).PosSemidef := by
  have h1P : (1 - P).IsHermitian := isHermitian_one.sub hPh
  have h1 : (P * A * P).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same P; rwa [hPh.eq] at h
  have h2 : ((1 - P) * A * (1 - P)).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same (1 - P); rwa [h1P.eq] at h
  exact h1.add h2

private lemma pinch_one {P : Matrix m m 𝕜} (hPidem : P * P = P) :
    P * (1 : Matrix m m 𝕜) * P + (1 - P) * (1 : Matrix m m 𝕜) * (1 - P) = 1 := by
  calc P * 1 * P + (1 - P) * 1 * (1 - P) = 2 • (P * P) - 2 • P + 1 := by noncomm_ring
    _ = 1 := by rw [hPidem]; noncomm_ring

private lemma trace_pinch {P : Matrix m m 𝕜} (A : Matrix m m 𝕜) (hPidem : P * P = P) :
    (P * A * P + (1 - P) * A * (1 - P)).trace = A.trace := by
  have h1P : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = P * P - 2 • P + 1 := by noncomm_ring
      _ = 1 - P := by rw [hPidem]; noncomm_ring
  rw [trace_add, trace_mul_cycle, hPidem, trace_mul_cycle, h1P, ← trace_add, ← add_mul,
    add_sub_cancel, Matrix.one_mul]

private lemma isDensityMatrix_pinch {P ρ : Matrix m m 𝕜} (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hρ : ρ.IsDensityMatrix) :
    (P * ρ * P + (1 - P) * ρ * (1 - P)).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨posSemidef_pinch hPh hρ.posSemidef, (trace_pinch ρ hPidem).trans hρ.trace⟩

private lemma pinch_unitary {P : Matrix m m 𝕜} (hPh : P.IsHermitian) (hPidem : P * P = P) :
    ∃ U : unitaryGroup m 𝕜, ∀ A : Matrix m m 𝕜,
      P * A * P + (1 - P) * A * (1 - P) =
        (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • ((U : Matrix m m 𝕜) * A * (U : Matrix m m 𝕜)ᴴ) := by
  let U0 : Matrix m m 𝕜 := (2 : ℕ) • P - 1
  have hU0_herm : U0.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_nsmul, conjTranspose_one, hPh.eq]
  have hU0_sq : U0 * U0 = 1 := by
    calc U0 * U0 = 4 • (P * P) - 4 • P + 1 := by dsimp only [U0]; noncomm_ring
      _ = 1 := by rw [hPidem]; noncomm_ring
  have hU0_unit : star U0 * U0 = 1 := by rwa [Matrix.star_eq_conjTranspose, hU0_herm.eq]
  refine ⟨⟨U0, Unitary.mem_iff.mpr ⟨hU0_unit, by
    rwa [Matrix.star_eq_conjTranspose, hU0_herm.eq]⟩⟩, fun A ↦ ?_⟩
  change P * A * P + (1 - P) * A * (1 - P) = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (U0 * A * U0ᴴ)
  rw [hU0_herm.eq]
  have hid : (2 : ℝ) • (P * A * P + (1 - P) * A * (1 - P)) = A + U0 * A * U0 := by
    rw [two_smul]; dsimp only [U0]; noncomm_ring
  rw [← smul_add, ← hid, smul_smul]; norm_num

private lemma posDef_unitary_conj {U : unitaryGroup m 𝕜} {σ : Matrix m m 𝕜} (hσ : σ.PosDef) :
    ((U : Matrix m m 𝕜) * σ * (U : Matrix m m 𝕜)ᴴ).PosDef := by
  refine hσ.mul_mul_conjTranspose_same fun v₁ v₂ hv ↦ ?_
  have hmul : (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self U
  simpa only [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] using
    congrArg (fun w ↦ Matrix.vecMul w (U : Matrix m m 𝕜)ᴴ) hv

private lemma posDef_pinch {P σ : Matrix m m 𝕜} (hPh : P.IsHermitian) (hPidem : P * P = P)
    (hσ : σ.PosDef) : (P * σ * P + (1 - P) * σ * (1 - P)).PosDef := by
  obtain ⟨U, hU⟩ := pinch_unitary hPh hPidem
  rw [hU σ]; exact (hσ.smul (by norm_num)).add ((posDef_unitary_conj hσ).smul (by norm_num))

private lemma pinch_relativeEntropy_posDef {P ρ σ : Matrix m m 𝕜} (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    relativeEntropy (P * ρ * P + (1 - P) * ρ * (1 - P))
      (P * σ * P + (1 - P) * σ * (1 - P)) ≤ relativeEntropy ρ σ := by
  obtain ⟨U, hU⟩ := pinch_unitary hPh hPidem
  rw [hU ρ, hU σ]
  have hjc := jointConvex_relativeEntropy_posDef hρ (posDef_unitary_conj (U := U) hρ) hσ
    (posDef_unitary_conj (U := U) hσ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [relativeEntropy_conj_of_unitary U.property ρ σ] at hjc
  refine hjc.trans_eq ?_
  rw [relativeEntropy_of_posDef hσ, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private lemma pinch_relativeEntropy_posDef_right {P ρ σ : Matrix m m 𝕜} (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    relativeEntropy (P * ρ * P + (1 - P) * ρ * (1 - P))
      (P * σ * P + (1 - P) * σ * (1 - P)) ≤ relativeEntropy ρ σ := by
  let σ' : Matrix m m 𝕜 := P * σ * P + (1 - P) * σ * (1 - P)
  have hPσ : σ'.PosDef := posDef_pinch hPh hPidem hσ
  let ρt : ℝ → Matrix m m 𝕜 := fun t ↦ (1 - t) • ρ + t • σ
  let Pρt : ℝ → Matrix m m 𝕜 := fun t ↦ (1 - t) • (P * ρ * P + (1 - P) * ρ * (1 - P)) + t • σ'
  have hPρt_eq (t : ℝ) : P * ρt t * P + (1 - P) * ρt t * (1 - P) = Pρt t := by
    simp only [ρt, Pρt, σ', mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add]; abel
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(Pρt t).vonNeumannEntropy - RCLike.re (Pρt t * cfc Real.log σ').trace ≤
      -(ρt t).vonNeumannEntropy - RCLike.re (ρt t * cfc Real.log σ).trace := fun t ht ↦ by
    have hρt_pd : (ρt t).PosDef := by
      rw [show ρt t = t • σ + (1 - t) • ρ from add_comm _ _]
      exact (hσ.smul ht.1).add_posSemidef (hρ.smul (sub_nonneg.mpr ht.2.le))
    have hPρt_pd : (Pρt t).PosDef := by rw [← hPρt_eq t]; exact posDef_pinch hPh hPidem hρt_pd
    have hjc := pinch_relativeEntropy_posDef hPh hPidem hρt_pd hσ
    have hker1 : LinearMap.ker σ'.mulVecLin ≤ LinearMap.ker (Pρt t).mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hPσ.mulVec_injective]; exact bot_le
    have hker2 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker (ρt t).mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le
    rwa [hPρt_eq t, hPρt_pd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker1,
      hρt_pd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker2,
      EReal.coe_le_coe_iff] at hjc
  have hcont_S (A B : Matrix m m 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian) :
      Continuous (fun t : ℝ ↦ ((1 - t) • A + t • B).vonNeumannEntropy) := by
    have hf : ContinuousOn (fun M : Matrix m m 𝕜 ↦ RCLike.re (cfc Real.negMulLog M).trace)
        {M : Matrix m m 𝕜 | M.IsHermitian} :=
      (by fun_prop : Continuous fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace).comp_continuousOn
        (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)
    simpa only [Function.comp_def, ← vonNeumannEntropy_def] using
      hf.comp_continuous (by fun_prop) fun t ↦
        (hA.smul (IsSelfAdjoint.all (1 - t))).add (hB.smul (IsSelfAdjoint.all t))
  have hlimL := (((hcont_S _ _ (isHermitian_pinch hPh hρ.isHermitian) hPσ.isHermitian).tendsto 0
      |>.neg).sub ((by fun_prop : Continuous fun t : ℝ ↦
      RCLike.re (Pρt t * cfc Real.log σ').trace).tendsto 0)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlimR := (((hcont_S ρ σ hρ.isHermitian hσ.isHermitian).tendsto 0).neg.sub
    ((by fun_prop : Continuous fun t : ℝ ↦
      RCLike.re (ρt t * cfc Real.log σ).trace).tendsto 0)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Pρt, ρt, sub_zero, one_smul, zero_smul, add_zero] at hlimL hlimR
  have hkerP : LinearMap.ker σ'.mulVecLin ≤
      LinearMap.ker (P * ρ * P + (1 - P) * ρ * (1 - P)).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hPσ.mulVec_injective]; exact bot_le
  have hkerS : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le
  rw [(isHermitian_pinch hPh hρ.isHermitian).relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerP,
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerS, EReal.coe_le_coe_iff]
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)

private lemma re_trace_mul_cfc_log_add_smul_one_eq {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {ε : ℝ} :
    RCLike.re (A * cfc Real.log (B + ε • (1 : Matrix m m 𝕜))).trace =
      ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j + ε) *
        ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hBadd : B + ε • (1 : Matrix m m 𝕜) = cfc (fun x : ℝ ↦ x + ε) B := by
    rw [cfc_add B (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ε)
        (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ B hB.1.isSelfAdjoint, cfc_const ε B hB.1.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [hBadd, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) B
      ((B.finite_real_spectrum.image _).continuousOn _) (B.finite_real_spectrum.continuousOn _)
      hB.1.isSelfAdjoint,
    show A * cfc (fun x : ℝ ↦ Real.log (x + ε)) B =
        cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ Real.log (x + ε)) B by
      rw [cfc_id' ℝ A hA.1.isSelfAdjoint]]
  exact IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x) (fun x : ℝ ↦ Real.log (x + ε))

private lemma re_trace_mul_cfc_log_le_add_smul_one {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    {ε : ℝ} (hε : 0 < ε) :
    RCLike.re (A * cfc Real.log B).trace ≤
      RCLike.re (A * cfc Real.log (B + ε • (1 : Matrix m m 𝕜))).trace := by
  rw [re_trace_mul_cfc_log_add_smul_one_eq hA hB,
    show A * cfc Real.log B = cfc (fun x : ℝ ↦ x) A * cfc Real.log B by
      rw [cfc_id' ℝ A hA.1.isSelfAdjoint],
    IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x) Real.log]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · rcases (hB.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
    · simp [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij h0.symm]
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) (hA.eigenvalues_nonneg i))
        (sq_nonneg _)

private lemma tendsto_re_trace_mul_cfc_log_add_smul_one {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun ε : ℝ ↦ RCLike.re (A * cfc Real.log (B + ε • (1 : Matrix m m 𝕜))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (A * cfc Real.log B).trace)) := by
  have heq : (fun ε : ℝ ↦ RCLike.re (A * cfc Real.log (B + ε • (1 : Matrix m m 𝕜))).trace) =
      fun ε : ℝ ↦ ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j + ε) *
        ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 :=
    funext fun ε ↦ re_trace_mul_cfc_log_add_smul_one_eq hA hB
  rw [heq,
    show A * cfc Real.log B = cfc (fun x : ℝ ↦ x) A * cfc Real.log B by
      rw [cfc_id' ℝ A hA.1.isSelfAdjoint],
    IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x) Real.log]
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · rcases (hB.eigenvalues_nonneg j).eq_or_lt with h0 | hpos
    · simp [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij h0.symm]
    · have hcont : ContinuousAt (fun ε : ℝ ↦ Real.log (hB.1.eigenvalues j + ε)) 0 :=
        (continuous_const.add continuous_id).continuousAt.log (by simp [hpos.ne'])
      simpa using ((hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul _).mul_const _

omit [DecidableEq m] in
private lemma mulVec_eq_zero_of_dotProduct_mulVec_eq_zero {A : Matrix m m 𝕜} (hA : A.PosSemidef)
    {x : m → 𝕜} (hx : star x ⬝ᵥ A *ᵥ x = 0) : A *ᵥ x = 0 := by
  classical
  let S : Matrix m m 𝕜 := CFC.sqrt A
  have hS2 : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 x
  have hS_adj : LinearMap.adjoint S.toEuclideanLin = S.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hinner : ⟪S.toEuclideanLin y, S.toEuclideanLin y⟫_𝕜 = 0 := by
    rw [← hS_adj, LinearMap.adjoint_inner_left, hS_adj,
      show S.toEuclideanLin (S.toEuclideanLin y) = (S * S).toEuclideanLin y by
        simp [toEuclideanLin],
      hS2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [y, toLpLin_apply] using hx
  have hSx : S *ᵥ x = 0 := by
    simpa [y, toEuclideanLin, toLpLin_apply] using
      congrArg WithLp.ofLp (inner_self_eq_zero.mp hinner)
  rw [← hS2, ← mulVec_mulVec, hSx, mulVec_zero]

omit [DecidableEq m] in
private lemma ker_block_le {Q ρ σ : Matrix m m 𝕜} (hQh : Q.IsHermitian) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (Q * σ * Q).mulVecLin ≤ LinearMap.ker (Q * ρ * Q).mulVecLin := fun v hv ↦ by
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hquad : star (Q *ᵥ v) ⬝ᵥ σ *ᵥ (Q *ᵥ v) = 0 := by
    calc star (Q *ᵥ v) ⬝ᵥ σ *ᵥ (Q *ᵥ v)
        = star v ⬝ᵥ (Q * σ * Q) *ᵥ v := by
            simp only [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, hQh.eq]
      _ = 0 := by rw [hv, dotProduct_zero]
  have hρQ : ρ *ᵥ (Q *ᵥ v) = 0 := hker (mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hσ hquad)
  simp only [← mulVec_mulVec, hρQ, mulVec_zero]

private lemma ker_pinch_le {P ρ σ : Matrix m m 𝕜} (hPh : P.IsHermitian) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (P * σ * P + (1 - P) * σ * (1 - P)).mulVecLin ≤
      LinearMap.ker (P * ρ * P + (1 - P) * ρ * (1 - P)).mulVecLin := fun v hv ↦ by
  simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have h1P : (1 - P).IsHermitian := isHermitian_one.sub hPh
  have hdot_conj (Q : Matrix m m 𝕜) (hQ : Q.IsHermitian) :
      star v ⬝ᵥ (Q * σ * Q) *ᵥ v = star (Q *ᵥ v) ⬝ᵥ σ *ᵥ (Q *ᵥ v) := by
    simp only [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, hQ.eq]
  have hquad : star (P *ᵥ v) ⬝ᵥ σ *ᵥ (P *ᵥ v) +
      star ((1 - P) *ᵥ v) ⬝ᵥ σ *ᵥ ((1 - P) *ᵥ v) = 0 := by
    rw [← hdot_conj P hPh, ← hdot_conj (1 - P) h1P, ← dotProduct_add, ← add_mulVec, hv,
      dotProduct_zero]
  have hq1_nn := (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg (P *ᵥ v))).1
  have hq2_nn := (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg ((1 - P) *ᵥ v))).1
  have hre0 := congrArg RCLike.re hquad
  rw [map_add, map_zero] at hre0
  have hdot1 : star (P *ᵥ v) ⬝ᵥ σ *ᵥ (P *ᵥ v) = 0 := RCLike.ext
    (by simp only [map_zero]; linarith)
    (by simpa using (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg (P *ᵥ v))).2)
  have hdot2 : star ((1 - P) *ᵥ v) ⬝ᵥ σ *ᵥ ((1 - P) *ᵥ v) = 0 := RCLike.ext
    (by simp only [map_zero]; linarith)
    (by simpa using (RCLike.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg ((1 - P) *ᵥ v))).2)
  have hρ1 : ρ *ᵥ (P *ᵥ v) = 0 := hker (mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hσ hdot1)
  have hρ2 : ρ *ᵥ ((1 - P) *ᵥ v) = 0 := hker (mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hσ hdot2)
  simp only [add_mulVec, ← mulVec_mulVec, hρ1, hρ2, mulVec_zero, add_zero]

/-- **Projective pinching Data Processing Inequality**: for positive semidefinite matrices `ρ, σ`
and any orthogonal star projection `P` (`Pᴴ = P` and `P * P = P`),
`D(P ρ P + (1 - P) ρ (1 - P) ‖ P σ P + (1 - P) σ (1 - P)) ≤ D(ρ ‖ σ)`. -/
theorem PosSemidef.relativeEntropy_pinch_le {ρ σ P : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hPh : P.IsHermitian) (hPidem : P * P = P) :
    relativeEntropy (P * ρ * P + (1 - P) * ρ * (1 - P))
      (P * σ * P + (1 - P) * σ * (1 - P)) ≤ relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerP := ker_pinch_le hPh hσ hker
    have hPρ_psd := posSemidef_pinch hPh hρ
    have hPσ_psd := posSemidef_pinch hPh hσ
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        -(P * ρ * P + (1 - P) * ρ * (1 - P)).vonNeumannEntropy -
          RCLike.re ((P * ρ * P + (1 - P) * ρ * (1 - P)) *
            cfc Real.log ((P * σ * P + (1 - P) * σ * (1 - P)) +
              ε • (1 : Matrix m m 𝕜))).trace ≤
        -ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hσε : (σ + ε • (1 : Matrix m m 𝕜)).PosDef := by
        have h := (PosDef.one.smul hε).add_posSemidef hσ; rwa [add_comm] at h
      have hPσε_eq : P * (σ + ε • (1 : Matrix m m 𝕜)) * P +
          (1 - P) * (σ + ε • (1 : Matrix m m 𝕜)) * (1 - P) =
          (P * σ * P + (1 - P) * σ * (1 - P)) + ε • (1 : Matrix m m 𝕜) := by
        rw [mul_add, add_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, add_add_add_comm, ← smul_add, pinch_one hPidem]
      have h1 := pinch_relativeEntropy_posDef_right hPh hPidem hρ hσε
      have hPσε_pd : ((P * σ * P + (1 - P) * σ * (1 - P)) +
          ε • (1 : Matrix m m 𝕜)).PosDef := by
        rw [← hPσε_eq]; exact posDef_pinch hPh hPidem hσε
      have hkerε : LinearMap.ker (σ + ε • (1 : Matrix m m 𝕜)).mulVecLin ≤
          LinearMap.ker ρ.mulVecLin := by
        rw [LinearMap.ker_eq_bot.mpr hσε.mulVec_injective]; exact bot_le
      have hkerPε : LinearMap.ker ((P * σ * P + (1 - P) * σ * (1 - P)) +
          ε • (1 : Matrix m m 𝕜)).mulVecLin ≤
          LinearMap.ker (P * ρ * P + (1 - P) * ρ * (1 - P)).mulVecLin := by
        rw [LinearMap.ker_eq_bot.mpr hPσε_pd.mulVec_injective]; exact bot_le
      rw [hPσε_eq, hPρ_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerPε,
        hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerε,
        EReal.coe_le_coe_iff] at h1
      linarith [re_trace_mul_cfc_log_le_add_smul_one hρ hσ hker hε]
    have hlim :=
      (tendsto_const_nhds (x := -(P * ρ * P + (1 - P) * ρ * (1 - P)).vonNeumannEntropy)).sub
        (tendsto_re_trace_mul_cfc_log_add_smul_one hPρ_psd hPσ_psd hkerP)
    rw [hPρ_psd.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hkerP,
      hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff]
    exact le_of_tendsto hlim hbound
  · rw [relativeEntropy_of_not_ker_le hker]; exact le_top

private lemma cfc_add_orthogonal_projection {P A : Matrix m m 𝕜} (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hA : A.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (P * A * P + (1 - P) * A * (1 - P)) =
      cfc f (P * A * P) + cfc f ((1 - P) * A * (1 - P)) := by
  let A1 := P * A * P
  let A0 := (1 - P) * A * (1 - P)
  have h1P : (1 - P).IsHermitian := isHermitian_one.sub hPh
  have hA1 : A1.IsHermitian := by
    dsimp only [A1]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hPh.eq, hA.eq, Matrix.mul_assoc]
  have hA0 : A0.IsHermitian := by
    dsimp only [A0]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, h1P.eq, hA.eq, Matrix.mul_assoc]
  have hAsum : (A1 + A0).IsHermitian := hA1.add hA0
  have hP1P : P * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hPidem, sub_self]
  have h1PP : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hPidem, sub_self]
  have hA1P : A1 * P = P * A1 := by
    dsimp only [A1]; simp only [Matrix.mul_assoc, hPidem]
    conv_rhs => rw [← Matrix.mul_assoc P P, hPidem]
  have hA1_0 : A1 * (1 - P) = (1 - P) * 0 := by
    rw [Matrix.mul_zero]; dsimp only [A1]; rw [Matrix.mul_assoc, hP1P, Matrix.mul_zero]
  have hA0_1P : A0 * (1 - P) = (1 - P) * A0 := by
    have h1P2 : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = P * P - 2 • P + 1 := by noncomm_ring
        _ = 1 - P := by rw [hPidem]; noncomm_ring
    dsimp only [A0]; simp only [Matrix.mul_assoc, h1P2]
    conv_rhs => rw [← Matrix.mul_assoc (1 - P) (1 - P), h1P2]
  have hA0_P : A0 * P = P * 0 := by
    rw [Matrix.mul_zero]; dsimp only [A0]; rw [Matrix.mul_assoc, h1PP, Matrix.mul_zero]
  have hc1 : cfc f (A1 + A0) * P = cfc f A1 := by
    rw [hAsum.cfc_mul_eq_mul_cfc hA1 (by rw [add_mul, hA1P, hA0_P, Matrix.mul_zero, add_zero]) f]
    have hc0 := hA1.cfc_mul_eq_mul_cfc isHermitian_zero hA1_0 f
    rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, hf0, zero_smul,
      Matrix.mul_zero] at hc0
    calc P * cfc f A1 = cfc f A1 * P + cfc f A1 * (1 - P) := by
          rw [(hA1.cfc_mul_eq_mul_cfc hA1 hA1P f).symm, hc0, add_zero]
      _ = cfc f A1 := by rw [← mul_add, add_sub_cancel, Matrix.mul_one]
  have hc0 : cfc f (A1 + A0) * (1 - P) = cfc f A0 := by
    rw [hAsum.cfc_mul_eq_mul_cfc hA0 (by rw [add_mul, hA1_0, hA0_1P, Matrix.mul_zero, zero_add]) f]
    have hcP := hA0.cfc_mul_eq_mul_cfc isHermitian_zero hA0_P f
    rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, hf0, zero_smul,
      Matrix.mul_zero] at hcP
    calc (1 - P) * cfc f A0 = cfc f A0 * P + cfc f A0 * (1 - P) := by
          rw [(hA0.cfc_mul_eq_mul_cfc hA0 hA0_1P f).symm, hcP, zero_add]
      _ = cfc f A0 := by rw [← mul_add, add_sub_cancel, Matrix.mul_one]
  calc cfc f (A1 + A0) = cfc f (A1 + A0) * (P + (1 - P)) := by rw [add_sub_cancel, Matrix.mul_one]
    _ = cfc f A1 + cfc f A0 := by rw [mul_add, hc1, hc0]

private lemma mul_cfc_orthogonal_block {P A B : Matrix m m 𝕜} (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hB : B.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (P * A * P) * cfc f ((1 - P) * B * (1 - P)) = 0 ∧
      ((1 - P) * A * (1 - P)) * cfc f (P * B * P) = 0 := by
  have h1P : (1 - P).IsHermitian := isHermitian_one.sub hPh
  have hP1P : P * (1 - P) = 0 := by rw [mul_sub, Matrix.mul_one, hPidem, sub_self]
  have h1PP : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hPidem, sub_self]
  have hB0 : ((1 - P) * B * (1 - P)).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, h1P.eq, hB.eq, Matrix.mul_assoc]
  have hB1 : (P * B * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hPh.eq, hB.eq, Matrix.mul_assoc]
  have hc1 : P * cfc f ((1 - P) * B * (1 - P)) = 0 := by
    have hc := (isHermitian_zero (n := m) (α := 𝕜)).cfc_mul_eq_mul_cfc hB0 (by
      rw [Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP1P, Matrix.zero_mul,
        Matrix.zero_mul]) f
    rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, hf0, zero_smul,
      Matrix.zero_mul] at hc
    exact hc.symm
  have hc0 : (1 - P) * cfc f (P * B * P) = 0 := by
    have hc := (isHermitian_zero (n := m) (α := 𝕜)).cfc_mul_eq_mul_cfc hB1 (by
      rw [Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1PP, Matrix.zero_mul,
        Matrix.zero_mul]) f
    rw [cfc_apply_zero (R := ℝ), Algebra.algebraMap_eq_smul_one, hf0, zero_smul,
      Matrix.zero_mul] at hc
    exact hc.symm
  exact ⟨by rw [Matrix.mul_assoc, hc1, Matrix.mul_zero],
    by rw [Matrix.mul_assoc, hc0, Matrix.mul_zero]⟩

private lemma re_trace_mul_log_div_le_relativeEntropy {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hb : 0 < RCLike.re B.trace) :
    RCLike.re A.trace * Real.log (RCLike.re A.trace / RCLike.re B.trace) ≤
      RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace := by
  set a : ℝ := RCLike.re A.trace
  set b : ℝ := RCLike.re B.trace
  rcases (re_trace_nonneg_of_posSemidef hA).eq_or_lt with ha0 | ha_pos
  · have hA0 : A = 0 := hA.re_trace_eq_zero_iff.mp ha0.symm
    simp [a, hA0]
  · set c : ℝ := a / b
    have hc : 0 < c := div_pos ha_pos hb
    have hker_c : LinearMap.ker (c • B).mulVecLin ≤ LinearMap.ker A.mulVecLin := fun v hv ↦ by
      simp only [LinearMap.mem_ker, mulVecLin_apply, smul_mulVec, smul_eq_zero] at hv ⊢
      exact hker (by simpa [LinearMap.mem_ker] using hv.resolve_left (by exact_mod_cast hc.ne'))
    have hklein := hA.re_trace_sub_trace_le_relativeEntropy (hB.smul hc.le)
    rw [relativeEntropy_of_ker_le hker_c, EReal.coe_le_coe_iff] at hklein
    have htr_diff : RCLike.re (A.trace - (c • B).trace) = 0 := by
      rw [map_sub, trace_smul, RCLike.smul_re]; change a - c * b = 0
      dsimp only [c]; field_simp [hb.ne']; ring
    have hlog_smul : RCLike.re (A * cfc Real.log (c • B)).trace =
        Real.log c * a + RCLike.re (A * cfc Real.log B).trace := by
      rw [← cfc_comp_smul c Real.log B
          ((B.finite_real_spectrum.image (fun x : ℝ ↦ c • x)).continuousOn Real.log)
          hB.1.isSelfAdjoint,
        show A * cfc (fun x : ℝ ↦ Real.log (c • x)) B =
            cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ Real.log (c • x)) B by
          rw [cfc_id' ℝ A hA.1.isSelfAdjoint],
        IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x)
          (fun x : ℝ ↦ Real.log (c • x))]
      have hAtr : a = ∑ i, ∑ j, hA.1.eigenvalues i *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
        simpa only [a, cfc_const_one ℝ B hB.1.isSelfAdjoint, mul_one,
          cfc_id' ℝ A hA.1.isSelfAdjoint] using
          IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x) (fun _ ↦ 1)
      have hABlog : RCLike.re (A * cfc Real.log B).trace = ∑ i, ∑ j, hA.1.eigenvalues i *
          Real.log (hB.1.eigenvalues j) *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
        rw [show A * cfc Real.log B = cfc (fun x : ℝ ↦ x) A * cfc Real.log B by
          rw [cfc_id' ℝ A hA.1.isSelfAdjoint]]
        exact IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 (fun x : ℝ ↦ x) Real.log
      rw [hAtr, hABlog, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
      · simp [hij]
      · rcases (hB.eigenvalues_nonneg j).eq_or_lt with hb0 | hbpos
        · simp [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij hb0.symm]
        · rw [smul_eq_mul, Real.log_mul hc.ne' hbpos.ne']; ring
    rw [htr_diff, mul_sub, trace_sub, map_sub, hlog_smul] at hklein
    rw [mul_sub, trace_sub, map_sub]
    change a * Real.log c ≤ _
    linarith

omit [DecidableEq m] in
private lemma trace_conj_idem {Q : Matrix m m 𝕜} (hQidem : Q * Q = Q) (A : Matrix m m 𝕜) :
    (Q * A * Q).trace = (Q * A).trace := by
  rw [trace_mul_comm (Q * A) Q, ← Matrix.mul_assoc, hQidem]

omit [DecidableEq m] in
/-- For a density matrix `ρ` and an orthogonal star projection `P` (`Pᴴ = P` and `P * P = P`),
the outcome probability `Re Tr(P ρ)` lies in `[0, 1]`. -/
theorem IsDensityMatrix.re_trace_mul_mem_unitInterval {ρ P : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hPh : P.IsHermitian) (hPidem : P * P = P) :
    RCLike.re (P * ρ).trace ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hP_pos : 0 ≤ RCLike.re (P * ρ).trace := by
    have hpsd : (P * ρ * P).PosSemidef := by
      have h := hρ.posSemidef.mul_mul_conjTranspose_same P; rwa [hPh.eq] at h
    rw [← trace_conj_idem hPidem ρ]; exact re_trace_nonneg_of_posSemidef hpsd
  have h1P_pos : 0 ≤ RCLike.re ((1 - P) * ρ).trace := by
    have h1Ph : (1 - P).IsHermitian := isHermitian_one.sub hPh
    have h1Pidem : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = P * P - 2 • P + 1 := by noncomm_ring
        _ = 1 - P := by rw [hPidem]; noncomm_ring
    have hpsd : ((1 - P) * ρ * (1 - P)).PosSemidef := by
      have h := hρ.posSemidef.mul_mul_conjTranspose_same (1 - P); rwa [h1Ph.eq] at h
    rw [← trace_conj_idem h1Pidem ρ]; exact re_trace_nonneg_of_posSemidef hpsd
  have hsum : RCLike.re (P * ρ).trace + RCLike.re ((1 - P) * ρ).trace = 1 := by
    rw [← map_add, ← trace_add, ← add_mul, add_sub_cancel, Matrix.one_mul, hρ.re_trace]
  exact ⟨hP_pos, by linarith⟩

/-- **Two-outcome projective pinching comparison with classical binary KL**: for density
matrices `ρ, σ` with `relativeEntropy ρ σ ≠ ⊤` and an orthogonal star projection `P`, the
classical binary relative entropy between `Re Tr(P ρ)` and `Re Tr(P σ)` is at most
`ENNReal.ofReal (relativeEntropy ρ σ).toReal`. -/
theorem IsDensityMatrix.binaryKL_pinch_le_ofReal_toReal_relativeEntropy {ρ σ P : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    InformationTheory.binaryKL
        ⟨RCLike.re (P * ρ).trace, hρ.re_trace_mul_mem_unitInterval hPh hPidem⟩
        ⟨RCLike.re (P * σ).trace, hσ.re_trace_mul_mem_unitInterval hPh hPidem⟩ ≤
      ENNReal.ofReal (relativeEntropy ρ σ).toReal := by
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    not_not.mp (mt relativeEntropy_of_not_ker_le hfin)
  let p : Set.Icc (0 : ℝ) 1 :=
    ⟨RCLike.re (P * ρ).trace, hρ.re_trace_mul_mem_unitInterval hPh hPidem⟩
  let q : Set.Icc (0 : ℝ) 1 :=
    ⟨RCLike.re (P * σ).trace, hσ.re_trace_mul_mem_unitInterval hPh hPidem⟩
  have h1Ph : (1 - P).IsHermitian := isHermitian_one.sub hPh
  have h1Pidem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = P * P - 2 • P + 1 := by noncomm_ring
      _ = 1 - P := by rw [hPidem]; noncomm_ring
  have hzero_block {Q : Matrix m m 𝕜} (hQh : Q.IsHermitian) (hQidem : Q * Q = Q)
      (hz : RCLike.re (Q * σ).trace = 0) : RCLike.re (Q * ρ).trace = 0 := by
    have hQσ_psd : (Q * σ * Q).PosSemidef := by
      have h := hσ.posSemidef.mul_mul_conjTranspose_same Q; rwa [hQh.eq] at h
    have hQσ0 : Q * σ * Q = 0 :=
      hQσ_psd.re_trace_eq_zero_iff.mp (by rw [trace_conj_idem hQidem σ, hz])
    have hkerQ := ker_block_le hQh hσ.posSemidef hker
    have hQρ0 : Q * ρ * Q = 0 := by
      ext i j
      have hv : (Q * ρ * Q) *ᵥ Pi.single j (1 : 𝕜) = 0 := hkerQ (by simp [hQσ0])
      simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply, Pi.zero_apply,
        Matrix.zero_apply] using congr_fun hv i
    rw [← trace_conj_idem hQidem ρ, hQρ0, trace_zero, map_zero]
  have h1P_tr (A : Matrix m m 𝕜) (htr : RCLike.re A.trace = 1) :
      RCLike.re ((1 - P) * A).trace = 1 - RCLike.re (P * A).trace := by
    have h := congrArg (fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace)
      (show P * A + (1 - P) * A = A by rw [← add_mul, add_sub_cancel, Matrix.one_mul])
    rw [trace_add, map_add, htr] at h; linarith
  rcases q.property.1.eq_or_lt with hq0 | hq0_pos
  · have hpq : p = q := Subtype.ext ((hzero_block hPh hPidem hq0.symm).trans hq0)
    change InformationTheory.binaryKL p q ≤ _
    rw [hpq, InformationTheory.binaryKL_self]; exact bot_le
  · rcases q.property.2.eq_or_lt with hq1 | hq1_lt
    · have h1p0 : RCLike.re ((1 - P) * ρ).trace = 0 := hzero_block h1Ph h1Pidem <| by
        rw [h1P_tr σ hσ.re_trace]; change 1 - (q : ℝ) = 0; linarith
      have hp1 : (p : ℝ) = 1 := by
        rw [h1P_tr ρ hρ.re_trace] at h1p0; change 1 - (p : ℝ) = 0 at h1p0; linarith
      have hpq : p = q := Subtype.ext (hp1.trans hq1.symm)
      change InformationTheory.binaryKL p q ≤ _
      rw [hpq, InformationTheory.binaryKL_self]; exact bot_le
    · change InformationTheory.binaryKL p q ≤ _
      rw [InformationTheory.binaryKL_of_pos_of_lt_one p hq0_pos hq1_lt]
      refine ENNReal.ofReal_le_ofReal ?_
      have hPρ_psd : (P * ρ * P).PosSemidef := by
        have h := hρ.posSemidef.mul_mul_conjTranspose_same P; rwa [hPh.eq] at h
      have hPσ_psd : (P * σ * P).PosSemidef := by
        have h := hσ.posSemidef.mul_mul_conjTranspose_same P; rwa [hPh.eq] at h
      have h1Pρ_psd : ((1 - P) * ρ * (1 - P)).PosSemidef := by
        have h := hρ.posSemidef.mul_mul_conjTranspose_same (1 - P); rwa [h1Ph.eq] at h
      have h1Pσ_psd : ((1 - P) * σ * (1 - P)).PosSemidef := by
        have h := hσ.posSemidef.mul_mul_conjTranspose_same (1 - P); rwa [h1Ph.eq] at h
      have h1 := re_trace_mul_log_div_le_relativeEntropy hPρ_psd hPσ_psd
        (ker_block_le hPh hσ.posSemidef hker) (by rwa [trace_conj_idem hPidem σ])
      have h0 := re_trace_mul_log_div_le_relativeEntropy h1Pρ_psd h1Pσ_psd
        (ker_block_le h1Ph hσ.posSemidef hker)
        (by rw [trace_conj_idem h1Pidem σ, h1P_tr σ hσ.re_trace]; exact sub_pos.mpr hq1_lt)
      rw [trace_conj_idem hPidem ρ, trace_conj_idem hPidem σ] at h1
      rw [trace_conj_idem h1Pidem ρ, trace_conj_idem h1Pidem σ,
        h1P_tr ρ hρ.re_trace, h1P_tr σ hσ.re_trace] at h0
      let ρ' := P * ρ * P + (1 - P) * ρ * (1 - P)
      let σ' := P * σ * P + (1 - P) * σ * (1 - P)
      have hcρ := mul_cfc_orthogonal_block (A := ρ) (B := ρ) hPh hPidem hρ.isHermitian Real.log_zero
      have hcσ := mul_cfc_orthogonal_block (A := ρ) (B := σ) hPh hPidem hσ.isHermitian Real.log_zero
      have halg {A1 A0 M1 M0 N1 N0 : Matrix m m 𝕜} (z1 : A1 * M0 = 0) (z2 : A0 * M1 = 0)
          (z3 : A1 * N0 = 0) (z4 : A0 * N1 = 0) :
          (A1 + A0) * (M1 + M0 - (N1 + N0)) = A1 * (M1 - N1) + A0 * (M0 - N0) := by
        calc (A1 + A0) * (M1 + M0 - (N1 + N0))
            = (A1 * M1 + A1 * M0 - (A1 * N1 + A1 * N0)) +
                (A0 * M1 + A0 * M0 - (A0 * N1 + A0 * N0)) := by noncomm_ring
          _ = A1 * (M1 - N1) + A0 * (M0 - N0) := by rw [z1, z2, z3, z4]; noncomm_ring
      have hlog_sum : RCLike.re (ρ' * (cfc Real.log ρ' - cfc Real.log σ')).trace =
          RCLike.re ((P * ρ * P) * (cfc Real.log (P * ρ * P) - cfc Real.log (P * σ * P))).trace +
            RCLike.re (((1 - P) * ρ * (1 - P)) *
              (cfc Real.log ((1 - P) * ρ * (1 - P)) -
                cfc Real.log ((1 - P) * σ * (1 - P)))).trace := by
        dsimp only [ρ', σ']
        rw [cfc_add_orthogonal_projection hPh hPidem hρ.isHermitian Real.log_zero,
          cfc_add_orthogonal_projection hPh hPidem hσ.isHermitian Real.log_zero,
          halg hcρ.1 hcρ.2 hcσ.1 hcσ.2, trace_add, map_add]
      have hpinch_nn : 0 ≤ relativeEntropy ρ' σ' :=
        (isDensityMatrix_pinch hPh hPidem hρ).relativeEntropy_nonneg
          (isDensityMatrix_pinch hPh hPidem hσ)
      have hdpi_real := EReal.toReal_le_toReal
        (hρ.posSemidef.relativeEntropy_pinch_le hσ.posSemidef hPh hPidem)
        (fun hbot ↦ absurd (hbot ▸ hpinch_nn) (by simp)) hfin
      rw [relativeEntropy_of_ker_le (ker_pinch_le hPh hσ.posSemidef hker),
        EReal.toReal_coe] at hdpi_real
      calc (p : ℝ) * Real.log ((p : ℝ) / q) +
            (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))
          ≤ RCLike.re (ρ' * (cfc Real.log ρ' - cfc Real.log σ')).trace := by
              rw [hlog_sum]; exact add_le_add h1 h0
        _ ≤ (relativeEntropy ρ σ).toReal := hdpi_real

/-- Real-valued comparison between projective pinching binary KL and Umegaki relative entropy. -/
theorem IsDensityMatrix.toReal_binaryKL_pinch_le_toReal_relativeEntropy {ρ σ P : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hPh : P.IsHermitian)
    (hPidem : P * P = P) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    (InformationTheory.binaryKL
        ⟨RCLike.re (P * ρ).trace, hρ.re_trace_mul_mem_unitInterval hPh hPidem⟩
        ⟨RCLike.re (P * σ).trace, hσ.re_trace_mul_mem_unitInterval hPh hPidem⟩).toReal ≤
      (relativeEntropy ρ σ).toReal :=
  ENNReal.toReal_le_of_le_ofReal (EReal.toReal_nonneg (hρ.relativeEntropy_nonneg hσ))
    (hρ.binaryKL_pinch_le_ofReal_toReal_relativeEntropy hσ hPh hPidem hfin)

/-- **Quantum Pinsker's inequality**: for density matrices `ρ, σ : Matrix m m 𝕜` with
`relativeEntropy ρ σ ≠ ⊤`, `2 * T(ρ, σ)^2 ≤ D(ρ ‖ σ)`. -/
theorem IsDensityMatrix.two_mul_sq_traceDist_le_toReal_relativeEntropy
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hfin : relativeEntropy ρ σ ≠ ⊤) :
    2 * traceDist ρ σ ^ 2 ≤ (relativeEntropy ρ σ).toReal := by
  let A : Matrix m m 𝕜 := ρ - σ
  have hA : A.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let P : Matrix m m 𝕜 := cfc (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) A
  have hPh : P.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hPidem : P * P = P := by
    dsimp only [P]
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ by split_ifs <;> norm_num
  have hPA : P * A = hA.posSemidefPart := by
    dsimp only [P]; rw [hA.cfc_mul, hA.posSemidefPart_eq_cfc]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t
    · simp [ht, max_eq_left ht.le]
    · simp [ht, max_eq_right (not_lt.mp ht)]
  have hdiff : RCLike.re (P * ρ).trace - RCLike.re (P * σ).trace = traceDist ρ σ := by
    rw [← map_sub, ← trace_sub, ← mul_sub]
    change RCLike.re (P * A).trace = traceDist ρ σ
    rw [hPA, ← posPartTrace_eq hA,
      show posPartTrace (ρ - σ) = hockeyStickDiv 1 ρ σ by simp [hockeyStickDiv_def],
      ← traceDist_eq_hockeyStickDiv hρ.isHermitian hσ.isHermitian
        (hρ.trace.trans hσ.trace.symm)]
  let p : Set.Icc (0 : ℝ) 1 :=
    ⟨RCLike.re (P * ρ).trace, hρ.re_trace_mul_mem_unitInterval hPh hPidem⟩
  let q : Set.Icc (0 : ℝ) 1 :=
    ⟨RCLike.re (P * σ).trace, hσ.re_trace_mul_mem_unitInterval hPh hPidem⟩
  have hbin := (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL p q).trans
    (hρ.binaryKL_pinch_le_ofReal_toReal_relativeEntropy hσ hPh hPidem hfin)
  rw [ENNReal.ofReal_le_ofReal_iff (EReal.toReal_nonneg (hρ.relativeEntropy_nonneg hσ))] at hbin
  simpa [p, q, hdiff] using hbin

/-- **Quantum Pinsker's inequality** in Schatten `1`-norm form: for density matrices `ρ, σ` with
`relativeEntropy ρ σ ≠ ⊤`, `‖ρ - σ‖₁ ≤ √(2 * D(ρ ‖ σ))`. -/
theorem IsDensityMatrix.schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    schattenNorm 1 (ρ - σ) ≤ Real.sqrt (2 * (relativeEntropy ρ σ).toReal) := by
  have hpin := hρ.two_mul_sq_traceDist_le_toReal_relativeEntropy hσ hfin
  rw [traceDist_def] at hpin
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Quantum Pinsker's inequality** in square-root trace-distance form:
`T(ρ, σ) ≤ √(D(ρ ‖ σ) / 2)`. -/
theorem IsDensityMatrix.traceDist_le_sqrt_half_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    traceDist ρ σ ≤ Real.sqrt ((relativeEntropy ρ σ).toReal / 2) :=
  Real.le_sqrt_of_sq_le
    (by linarith [hρ.two_mul_sq_traceDist_le_toReal_relativeEntropy hσ hfin])

/-- **Quantum Pinsker's inequality** in loose square-root form:
`T(ρ, σ) ≤ √(2 * D(ρ ‖ σ))`. -/
theorem IsDensityMatrix.traceDist_le_sqrt_two_mul_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : relativeEntropy ρ σ ≠ ⊤) :
    traceDist ρ σ ≤ Real.sqrt (2 * (relativeEntropy ρ σ).toReal) := by
  have hnn : 0 ≤ (relativeEntropy ρ σ).toReal := EReal.toReal_nonneg (hρ.relativeEntropy_nonneg hσ)
  exact (hρ.traceDist_le_sqrt_half_relativeEntropy hσ hfin).trans
    (Real.sqrt_le_sqrt (by linarith))

/-- **Relative-entropy root-fidelity lower bound** (sharp constant `δ / 2`): if `D(ρ ‖ σ) ≤ δ`
for density matrices `ρ, σ`, then `1 - √(δ / 2) ≤ rootFidelity ρ σ`
(note `0 ≤ D(ρ ‖ σ) ≤ δ` forces `0 ≤ δ`). -/
theorem IsDensityMatrix.one_sub_sqrt_div_two_le_rootFidelity_of_relativeEntropy_le
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {δ : ℝ}
    (hrel : relativeEntropy ρ σ ≤ (δ : EReal)) :
    1 - Real.sqrt (δ / 2) ≤ rootFidelity ρ σ := by
  have hfin : relativeEntropy ρ σ ≠ ⊤ := fun htop ↦ absurd (htop ▸ hrel) (by simp)
  have hnn : 0 ≤ relativeEntropy ρ σ := hρ.relativeEntropy_nonneg hσ
  have htoReal : (relativeEntropy ρ σ).toReal ≤ δ := by
    simpa using EReal.toReal_le_toReal hrel
      (fun hbot ↦ absurd (hbot ▸ hnn) (by simp)) (EReal.coe_ne_top δ)
  have hpin := (hρ.traceDist_le_sqrt_half_relativeEntropy hσ hfin).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htoReal (by norm_num)))
  linarith [hρ.one_sub_rootFidelity_le_traceDist hσ]

/-- **Relative-entropy root-fidelity lower bound**: if `D(ρ ‖ σ) ≤ δ` for density matrices `ρ, σ`,
then `1 - √(2 * δ) ≤ rootFidelity ρ σ` (note `0 ≤ D(ρ ‖ σ) ≤ δ` forces `0 ≤ δ`). -/
theorem IsDensityMatrix.one_sub_sqrt_le_rootFidelity_of_relativeEntropy_le
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {δ : ℝ}
    (hrel : relativeEntropy ρ σ ≤ (δ : EReal)) :
    1 - Real.sqrt (2 * δ) ≤ rootFidelity ρ σ := by
  have hδ : 0 ≤ δ := EReal.coe_le_coe_iff.mp ((hρ.relativeEntropy_nonneg hσ).trans hrel)
  have hsharp := hρ.one_sub_sqrt_div_two_le_rootFidelity_of_relativeEntropy_le hσ hrel
  linarith [Real.sqrt_le_sqrt (by linarith : δ / 2 ≤ 2 * δ)]

end QuantumPinsker

section Witnesses

/-- **Non-commuting `Fin 2` witness**: on qubits (`Fin 2` over any `[RCLike 𝕜]`), `ρ = |+⟩⟨+|`
and `σ = diag(7/8, 1/8)` are non-commuting density matrices verifying strict positivity and strict
inequalities across root fidelity, trace distance, Fuchs–van de Graaf, and Quantum Pinsker:
`√F(ρ, σ) = √(1/2)`, `T(ρ, σ) = 5/8`, `1 - √F < T`, and `2 * T^2 = 25/32 < 1 < (1/2) log(64/7) =
D(ρ ‖ σ)`. -/
theorem exists_rootFidelity_pinsker_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ ≠ σ * ρ ∧
      0 < rootFidelity ρ σ ∧ rootFidelity ρ σ < 1 ∧
      0 < traceDist ρ σ ∧
      1 - rootFidelity ρ σ < traceDist ρ σ ∧
      relativeEntropy ρ σ ≠ ⊤ ∧
      2 * traceDist ρ σ ^ 2 < (relativeEntropy ρ σ).toReal := by
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ : Fin 2 ↦ ((2⁻¹ : ℝ) : 𝕜)
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 7 / 8 else 1 / 8
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hρ_herm : ρ.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hρ_sq : ρ * ρ = ρ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [ρ, Matrix.mul_apply, Fin.sum_univ_two, of_apply] <;> norm_cast <;> norm_num
  have hρ_psd : ρ.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ρ; rwa [hρ_herm.eq, hρ_sq] at h
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_psd, by
    simp only [ρ, trace, Fin.sum_univ_two, diag_apply, of_apply]; norm_cast; norm_num⟩
  have hσ_pd : σ.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [d]
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, by
    simp only [σ, d, trace_diagonal, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_cast; norm_num⟩
  have hnc : ρ * σ ≠ σ * ρ := fun heq ↦ by
    have h01 := congrArg RCLike.re (congr_fun₂ heq 0 1)
    simp only [ρ, σ, d, Matrix.mul_apply, Fin.sum_univ_two, of_apply, diagonal_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
      ← RCLike.ofReal_mul, RCLike.ofReal_re] at h01
    norm_num at h01
  have hsqrt_ρ : CFC.sqrt ρ = ρ := by
    conv_lhs => rw [← hρ_sq]; exact CFC.sqrt_mul_self ρ hρ_psd.nonneg
  have hsand : CFC.sqrt ρ * σ * CFC.sqrt ρ = (2⁻¹ : ℝ) • ρ := by
    rw [hsqrt_ρ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [ρ, σ, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
        diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
        zero_add] <;> rw [RCLike.real_smul_eq_coe_mul] <;> push_cast <;> norm_num
  have hfid_val : rootFidelity ρ σ = Real.sqrt (2⁻¹ : ℝ) := by
    let S : Matrix (Fin 2) (Fin 2) 𝕜 := Real.sqrt (2⁻¹ : ℝ) • ρ
    have hS_psd : S.PosSemidef := hρ_psd.smul (Real.sqrt_nonneg _)
    have hS_sq : S * S = (2⁻¹ : ℝ) • ρ := by
      simp only [S, smul_mul_assoc, mul_smul_comm, smul_smul, hρ_sq,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [hσ.posSemidef.rootFidelity_eq_re_trace_sqrt, hsand, ← hS_sq,
      CFC.sqrt_mul_self S hS_psd.nonneg]
    simp [S, trace_smul, RCLike.smul_re, hρ.re_trace]
  have hdiff : ρ - σ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then ((-3 / 8 : ℝ) : 𝕜) else ((2⁻¹ : ℝ) : 𝕜)
      else if j = 0 then star ((2⁻¹ : ℝ) : 𝕜) else ((3 / 8 : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [ρ, σ, d, Matrix.sub_apply, of_apply, diagonal_apply, Fin.isValue, ↓reduceIte,
        RCLike.star_def, RCLike.conj_ofReal] <;> push_cast <;> norm_num
  have htd_val : traceDist ρ σ = 5 / 8 := by
    rw [traceDist_eq_hockeyStickDiv hρ.isHermitian hσ.isHermitian
        (hρ.trace.trans hσ.trace.symm),
      hockeyStickDiv_def, RCLike.ofReal_one, one_smul, hdiff,
      posPartTrace_fin_two (-3 / 8 : ℝ) (3 / 8 : ℝ) ((2⁻¹ : ℝ) : 𝕜)]
    have hdisc :
        ((-3 / 8 : ℝ) - (3 / 8 : ℝ)) ^ 2 + 4 * ‖((2⁻¹ : ℝ) : 𝕜)‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
      rw [RCLike.norm_ofReal]; norm_num
    rw [show (-3 / 8 : ℝ) + (3 / 8 : ℝ) = 0 by norm_num, hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  have hS_ρ : ρ.vonNeumannEntropy = 0 := by
    rw [hρ_herm.vonNeumannEntropy_eq_sum_negMulLog]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv := hρ_herm.mulVec_eigenvectorBasis i
    have hv2 := congrArg (ρ *ᵥ ·) hv
    rw [mulVec_mulVec, hρ_sq, hv, mulVec_smul, hv, smul_smul, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at hv2
    have hne : (hρ_herm.eigenvectorBasis i : Fin 2 → 𝕜) ≠ 0 :=
      WithLp.ofLp_injective 2 |>.ne (hρ_herm.eigenvectorBasis.orthonormal.ne_zero i)
    rcases hv2 with hlam | h0
    · rcases mul_eq_zero.mp (show hρ_herm.eigenvalues i * (hρ_herm.eigenvalues i - 1) = 0 by
        linarith) with h | h
      · simp [h]
      · simp [sub_eq_zero.mp h]
    · exact absurd h0 hne
  have hrel_fin : relativeEntropy ρ σ ≠ ⊤ := by
    rw [relativeEntropy_of_posDef hσ_pd]; exact EReal.coe_ne_top _
  let a : ℝ := (4 / 3 : ℝ) * (Real.log (7 / 8 : ℝ) - Real.log (1 / 8 : ℝ))
  let b : ℝ := Real.log (1 / 8 : ℝ) - a * (1 / 8 : ℝ)
  have hspec : ∀ r ∈ spectrum ℝ σ, r = 7 / 8 ∨ r = 1 / 8 := by
    intro r hr; by_contra hne; push Not at hne
    have hdiag : algebraMap ℝ (Matrix (Fin 2) (Fin 2) 𝕜) r - σ =
        diagonal fun i ↦ ((r - d i : ℝ) : 𝕜) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [σ, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    let invM : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (((r - d i)⁻¹ : ℝ) : 𝕜)
    have hne_i (i : Fin 2) : r - d i ≠ 0 := by
      fin_cases i
      · exact sub_ne_zero.mpr hne.1
      · exact sub_ne_zero.mpr hne.2
    have hmul1 : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) 𝕜) r - σ) * invM = 1 := by
      rw [hdiag, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hne_i i), RCLike.ofReal_one]
    have hmul2 : invM * (algebraMap ℝ (Matrix (Fin 2) (Fin 2) 𝕜) r - σ) = 1 := by
      rw [hdiag, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (hne_i i), RCLike.ofReal_one]
    exact hr ⟨⟨_, _, hmul1, hmul2⟩, rfl⟩
  have hcfc_log : cfc Real.log σ = a • σ + b • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have hcongr : cfc Real.log σ = cfc (fun r : ℝ ↦ a • r + b) σ := cfc_congr fun r hr ↦ by
      rcases hspec r hr with rfl | rfl <;> dsimp only [a, b, smul_eq_mul] <;> ring
    rw [hcongr, cfc_add σ (fun r : ℝ ↦ a • r) (fun _ : ℝ ↦ b)
        (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
      cfc_smul a (fun r : ℝ ↦ r) σ (σ.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ σ hσ_pd.isHermitian.isSelfAdjoint,
      cfc_const b σ hσ_pd.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hrel_val : (relativeEntropy ρ σ).toReal = (1 / 2 : ℝ) * Real.log (64 / 7 : ℝ) := by
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
    rw [hρ_herm.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.toReal_coe, hS_ρ, neg_zero,
      zero_sub, hcfc_log, mul_add, mul_smul_comm, mul_smul_comm, Matrix.mul_one, trace_add,
      trace_smul, trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, hρ.re_trace]
    have hρσ : RCLike.re (ρ * σ).trace = 1 / 2 := by
      have htr : (ρ * σ).trace = ((1 / 2 : ℝ) : 𝕜) := by
        simp only [ρ, σ, d, trace, Fin.sum_univ_two, diag_apply, Matrix.mul_apply, of_apply,
          diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
          zero_add]
        norm_cast; norm_num
      rw [htr, RCLike.ofReal_re]
    rw [hρσ]
    have hlin : a * (1 / 2 : ℝ) + b * 1 =
        (1 / 2 : ℝ) * (Real.log (7 / 8 : ℝ) + Real.log (1 / 8 : ℝ)) := by dsimp only [a, b]; ring
    rw [hlin, ← Real.log_mul (by norm_num) (by norm_num),
      show (7 / 8 : ℝ) * (1 / 8 : ℝ) = (64 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  refine ⟨ρ, σ, hρ, hσ, hnc, by rw [hfid_val]; positivity,
    by rw [hfid_val]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    by rw [htd_val]; norm_num, ?_, hrel_fin, ?_⟩
  · rw [hfid_val, htd_val]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3 / 8 : ℝ) ^ 2 < 2⁻¹)]
  · rw [htd_val, hrel_val]
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp : Real.exp (2 : ℝ) < (64 / 7 : ℝ) := by
      calc Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 2.72 * 2.72 := mul_lt_mul h1 h1.le (Real.exp_pos 1) (by norm_num)
        _ < 64 / 7 := by norm_num
    have hlog : (2 : ℝ) < Real.log (64 / 7 : ℝ) := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hexp
    linarith

/-- **Support-failure sharpness witness**: orthogonal pure states `ρ, σ : Matrix (Fin 2) (Fin 2) 𝕜`
have `relativeEntropy ρ σ = ⊤`, so `(relativeEntropy ρ σ).toReal = 0 < 2 * T(ρ, σ) ^ 2`; the
finiteness / support condition `relativeEntropy ρ σ ≠ ⊤` in `toReal` Quantum Pinsker is
essential. -/
theorem exists_relativeEntropy_top_witness_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      ¬ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
      relativeEntropy ρ σ = ⊤ ∧
      0 < traceDist ρ σ ∧
      (relativeEntropy ρ σ).toReal < 2 * traceDist ρ σ ^ 2 := by
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i : Fin 2 ↦ if i = 0 then (0 : 𝕜) else 1
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else 0
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp, by simp [ρ, trace_diagonal]⟩
  have hσ : σ.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp, by simp [σ, trace_diagonal]⟩
  have hnker : ¬ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := fun hle ↦ by
    have hvρ := hle (show Pi.single (1 : Fin 2) (1 : 𝕜) ∈ LinearMap.ker σ.mulVecLin by
      simp [LinearMap.mem_ker, σ])
    simp only [LinearMap.mem_ker, mulVecLin_apply, ρ] at hvρ
    simpa using congr_fun hvρ 1
  have htop : relativeEntropy ρ σ = ⊤ := relativeEntropy_of_not_ker_le hnker
  have hdiff : ρ - σ = diagonal fun i : Fin 2 ↦ ((if i = 0 then (-1 : ℝ) else 1 : ℝ) : 𝕜) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ]
  have htd : traceDist ρ σ = 1 := by
    rw [traceDist_eq_hockeyStickDiv hρ.isHermitian hσ.isHermitian
        (hρ.trace.trans hσ.trace.symm),
      hockeyStickDiv_def, RCLike.ofReal_one, one_smul, hdiff,
      posPartTrace_diagonal (𝕜 := 𝕜) fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1,
      Fin.sum_univ_two]
    norm_num
  refine ⟨ρ, σ, hρ, hσ, hnker, htop, by rw [htd]; norm_num, ?_⟩
  rw [htop, EReal.toReal_top, htd]; norm_num

end Witnesses

end Matrix
