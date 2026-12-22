module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity

import PaperLib.Analysis.Matrix.UnitaryProcrustes.Contraction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Root Quantum Fidelity: Variational Calculus, Block-PSD Duality, and Concavity

Extending `PaperLib.InformationTheory.QuantumEntropy.Fidelity` (`Matrix.rootFidelity`), this
module establishes the scaling, continuity, commuting factorization, polar-contraction and Watrous
block-PSD variational theory, and joint/strict concavity properties of root quantum fidelity on
finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`):

1. **Scaling, continuity, and commuting factorization**: square-root homogeneity
   `rootFidelity (c • ρ) σ = Real.sqrt c * rootFidelity ρ σ` and
   `rootFidelity ρ (c • σ) = Real.sqrt c * rootFidelity ρ σ`, joint and separate continuity on the
   positive semidefinite cone, commuting functional-calculus preservation `commute_cfc_sqrt_left`
   and `commute_cfc_sqrt_of_commute`, and
   `rootFidelity ρ σ = RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace` when `ρ` and `σ` commute.
2. **Polar contraction duality & Watrous block-PSD SDP**: contraction trace upper bound
   `RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace ≤ rootFidelity ρ σ` (`‖U‖ ≤ 1`), `IsGreatest`
   attainment over the contraction unit ball `{U | ‖U‖ ≤ 1}`, unitary polar-factor realization,
   Watrous's block-PSD maximization over `{X | (fromBlocks ρ X Xᴴ σ).PosSemidef}`, the
   geometric-mean block witness `TauCeti.geometricMean σ⁻¹ʳ ρ * σ`, and uniqueness of the optimal
   off-diagonal block when `ρ` and `σ` are positive definite.
3. **Joint concavity, strict concavity, and Cauchy–Schwarz bound**: joint and separate concavity
   on the positive semidefinite cone, Loewner operator concavity of `CFC.sqrt`, strict concavity of
   `M ↦ RCLike.re (CFC.sqrt M).trace` and of `σ ↦ rootFidelity ρ σ` when `ρ.PosDef`, and the
   Cauchy–Schwarz trace bound
   `rootFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace) * Real.sqrt (RCLike.re σ.trace)`.
4. **Non-vacuity & sharpness witnesses (`Fin 2`)**: explicit non-commuting full-rank `2 × 2`
   complex density matrices witnessing `0 < rootFidelity ρ σ₁ < 1`, Watrous block-PSD optimality
   and uniqueness, and strict midpoint concavity, together with orthogonal pure states and singular
   contraction non-uniqueness.

## Main declarations

- **Scaling, continuity & commuting factorization**: `Matrix.rootFidelity_smul_left`,
  `Matrix.rootFidelity_smul_right`, `Matrix.continuousOn_rootFidelity`,
  `Matrix.continuousOn_rootFidelity_right`, `Matrix.continuousOn_rootFidelity_left`,
  `Matrix.commute_cfc_sqrt_left`, `Matrix.commute_cfc_sqrt_of_commute`,
  `Matrix.rootFidelity_eq_re_trace_sqrt_mul_sqrt_of_commute`.
- **Variational contraction & Watrous SDP**: `Matrix.re_trace_sqrt_mul_le_rootFidelity`,
  `Matrix.isGreatest_re_trace_contraction_rootFidelity`,
  `Matrix.exists_mem_unitaryGroup_re_trace_mul_eq_rootFidelity`,
  `Matrix.re_trace_le_rootFidelity_of_posSemidef_fromBlocks`,
  `Matrix.isGreatest_re_trace_fromBlocks_posSemidef`,
  `Matrix.posSemidef_fromBlocks_geometricMean_mul`,
  `Matrix.re_trace_eq_rootFidelity_iff_of_posDef`.
- **Concavity & Cauchy–Schwarz bound**: `Matrix.concaveOn_rootFidelity_prod`,
  `Matrix.rootFidelity_convex_comb_ge`, `Matrix.concaveOn_rootFidelity_right`,
  `Matrix.concaveOn_rootFidelity_left`, `Matrix.PosSemidef.add_smul_sqrt_le_sqrt_add_smul`,
  `Matrix.strictConcaveOn_re_trace_cfc_sqrt`, `Matrix.strictConcaveOn_rootFidelity_of_posDef`,
  `Matrix.rootFidelity_le_sqrt_re_trace_mul`.
- **`Fin 2` witnesses**: `Matrix.exists_noncommuting_rootFidelity_witness_fin_two`,
  `Matrix.exists_orthogonal_pure_states_rootFidelity_witness_fin_two`.

## References

* A. Afham, Richard Kueng, Chris Ferrie, *Quantum mean states are nicer than you think: fast
  algorithms to compute states maximizing average fidelity*, arXiv:2206.08183 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped ComplexOrder MatrixOrder PaperLib.Matrix Ring

namespace Matrix

/-! ### Private Algebraic and Inner-Product Helpers -/

section PrivateHelpers

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

private lemma posSemidef_re_trace_nonneg {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  classical
  rw [hA.1.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i

omit [Fintype m] in
private lemma fromBlocks_smul_real (c : ℝ) (A B C D : Matrix m m 𝕜) :
    c • fromBlocks A B C D = fromBlocks (c • A) (c • B) (c • C) (c • D) := by
  ext (i | i) (j | j) <;> simp

omit [Fintype m] in
private lemma fromBlocks_add_blocks (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix m m 𝕜) :
    fromBlocks A₁ B₁ C₁ D₁ + fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext (i | i) (j | j) <;> simp

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

private lemma re_trace_conjTranspose_mul_le_sqrt_mul_sqrt (A B : Matrix m m 𝕜) :
    RCLike.re (Aᴴ * B).trace ≤
      Real.sqrt (RCLike.re (Aᴴ * A).trace) * Real.sqrt (RCLike.re (Bᴴ * B).trace) := by
  have hre : RCLike.re (Aᴴ * B).trace ≤ ‖(Aᴴ * B).trace‖ := RCLike.re_le_norm _
  have hcs : ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul]
    exact norm_inner_le_norm A B
  have hnA : ‖A‖ = Real.sqrt (RCLike.re (Aᴴ * A).trace) := by
    rw [← Real.sqrt_sq (norm_nonneg A), norm_sq_eq_re_inner (𝕜 := 𝕜) A,
      frobenius_inner_eq_trace_conjTranspose_mul]
  have hnB : ‖B‖ = Real.sqrt (RCLike.re (Bᴴ * B).trace) := by
    rw [← Real.sqrt_sq (norm_nonneg B), norm_sq_eq_re_inner (𝕜 := 𝕜) B,
      frobenius_inner_eq_trace_conjTranspose_mul]
  exact hre.trans (hcs.trans_eq (by rw [hnA, hnB]))

end FrobeniusHelpers

section CFCHelpers

private lemma cfc_sqrt_isHermitian (A : Matrix m m 𝕜) : (CFC.sqrt A).IsHermitian :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma cfc_sqrt_conjTranspose (A : Matrix m m 𝕜) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (cfc_sqrt_isHermitian A).eq

private lemma cfc_sqrt_real_smul {c : ℝ} (hc : 0 ≤ c) (A : Matrix m m 𝕜) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hA : 0 ≤ A
    · have hcA : 0 ≤ c • A := (nonneg_iff_posSemidef.mp hA).smul hc |>.nonneg
      have hsc : 0 ≤ Real.sqrt c • CFC.sqrt A :=
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).smul (Real.sqrt_nonneg c) |>.nonneg
      refine CFC.sqrt_unique (b := Real.sqrt c • CFC.sqrt A) ?_ hsc
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
        CFC.sqrt_mul_sqrt_self A hA]
    · have hnot : ¬ 0 ≤ c • A := fun hcA ↦ hA <| by
        have hinv := (nonneg_iff_posSemidef.mp hcA).smul (inv_nonneg.mpr hc)
        simpa [smul_smul, inv_mul_cancel₀ hc_pos.ne'] using hinv.nonneg
      rw [CFC.sqrt_of_not_nonneg hnot, CFC.sqrt_of_not_nonneg hA, smul_zero]

private lemma cfc_abs_sqrt_mul_sqrt {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (σ : Matrix m m 𝕜) :
    CFC.abs (CFC.sqrt ρ * CFC.sqrt σ) = CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ) := by
  set M : Matrix m m 𝕜 := CFC.sqrt ρ * CFC.sqrt σ
  have hsq : CFC.abs M * CFC.abs M = CFC.sqrt σ * ρ * CFC.sqrt σ := by
    rw [abs_mul_self]
    calc Mᴴ * M
        = (CFC.sqrt σ)ᴴ * (CFC.sqrt ρ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ) := by
          simp only [M, conjTranspose_mul, Matrix.mul_assoc]
      _ = CFC.sqrt σ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt σ := by
          rw [cfc_sqrt_conjTranspose ρ, cfc_sqrt_conjTranspose σ]
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt σ * ρ * CFC.sqrt σ := by
          rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  exact (CFC.sqrt_unique hsq (CFC.abs_nonneg M)).symm

private lemma continuousOn_cfc_sqrt_psd :
    ContinuousOn (CFC.sqrt : Matrix m m 𝕜 → Matrix m m 𝕜) {A | A.PosSemidef} := by
  classical
  exact ((TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono
    (show {A : Matrix m m 𝕜 | A.PosSemidef} ⊆ {A | A.IsHermitian} from
      fun _ hA ↦ hA.isHermitian)).congr
    fun _ hA ↦ cfc_sqrt_eq_cfc_real_sqrt hA

private lemma mul_eq_zero_of_conjTranspose_mul_self_eq_zero {X : Matrix m m 𝕜}
    (hX : Xᴴ * X = 0) : X = 0 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hsq : ‖X‖ * ‖X‖ = 0 := by
    rw [← l2_opNorm_conjTranspose_mul_self X, hX, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)

end CFCHelpers

end PrivateHelpers

/-! ### Section 1: Scaling Homogeneity, Continuity, and Commuting Factorization -/

section FidelityBasic

section CommuteCFC

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- If a matrix `A` commutes with a matrix `B`, then `CFC.sqrt A` commutes with `B`. -/
theorem commute_cfc_sqrt_left {A B : Matrix m m 𝕜} (hcomm : Commute A B) :
    Commute (CFC.sqrt A) B :=
  Commute.cfcₙ_nnreal hcomm NNReal.sqrt

/-- If two matrices `A` and `B` commute, then their square roots `CFC.sqrt A` and `CFC.sqrt B`
commute. -/
theorem commute_cfc_sqrt_of_commute {A B : Matrix m m 𝕜} (hcomm : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt B) :=
  commute_cfc_sqrt_left (commute_cfc_sqrt_left hcomm.symm).symm

end CommuteCFC

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Positive square-root homogeneity in the first argument: for `0 ≤ c`,
`rootFidelity (c • ρ) σ = Real.sqrt c * rootFidelity ρ σ`. -/
theorem rootFidelity_smul_left {c : ℝ} (hc : 0 ≤ c) (ρ σ : Matrix m m 𝕜) :
    rootFidelity (c • ρ) σ = Real.sqrt c * rootFidelity ρ σ := by
  rw [rootFidelity_def, cfc_sqrt_real_smul hc, Matrix.smul_mul,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), schattenNorm_smul zero_lt_one,
    RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg c), rootFidelity_def]

/-- Positive square-root homogeneity in the second argument: for `0 ≤ c`,
`rootFidelity ρ (c • σ) = Real.sqrt c * rootFidelity ρ σ`. -/
theorem rootFidelity_smul_right {c : ℝ} (hc : 0 ≤ c) (ρ σ : Matrix m m 𝕜) :
    rootFidelity ρ (c • σ) = Real.sqrt c * rootFidelity ρ σ := by
  rw [rootFidelity_comm, rootFidelity_smul_left hc, rootFidelity_comm]

/-- **Joint continuity** of `rootFidelity` on the product of positive semidefinite cones
`{ρ | ρ.PosSemidef} ×ˢ {σ | σ.PosSemidef}`. -/
theorem continuousOn_rootFidelity :
    ContinuousOn (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ rootFidelity p.1 p.2)
      ({ρ : Matrix m m 𝕜 | ρ.PosSemidef} ×ˢ {σ : Matrix m m 𝕜 | σ.PosSemidef}) := by
  let S : Set (Matrix m m 𝕜) := {A : Matrix m m 𝕜 | A.PosSemidef}
  have h2 : ContinuousOn (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ CFC.sqrt p.2) (S ×ˢ S) :=
    continuousOn_cfc_sqrt_psd.comp continuousOn_snd fun _ hp ↦ hp.2
  have hsand : ContinuousOn (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦
      CFC.sqrt p.2 * p.1 * CFC.sqrt p.2) (S ×ˢ S) :=
    (h2.mul continuousOn_fst).mul h2
  have hmaps : MapsTo (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦
      CFC.sqrt p.2 * p.1 * CFC.sqrt p.2) (S ×ˢ S) S := by
    rintro ⟨ρ, σ⟩ ⟨hρ, _⟩
    change (CFC.sqrt σ * ρ * CFC.sqrt σ).PosSemidef
    simpa only [cfc_sqrt_conjTranspose σ] using hρ.mul_mul_conjTranspose_same (CFC.sqrt σ)
  have hroot : ContinuousOn (fun p : Matrix m m 𝕜 × Matrix m m 𝕜 ↦
      RCLike.re (CFC.sqrt (CFC.sqrt p.2 * p.1 * CFC.sqrt p.2)).trace) (S ×ˢ S) := by
    have htr : Continuous (fun A : Matrix m m 𝕜 ↦ RCLike.re A.trace) :=
      RCLike.continuous_re.comp (@continuous_id (Matrix m m 𝕜) _).matrix_trace
    exact htr.comp_continuousOn (continuousOn_cfc_sqrt_psd.comp hsand hmaps)
  refine hroot.congr fun p hp ↦ ?_
  exact (rootFidelity_comm p.1 p.2).trans hp.1.rootFidelity_eq_re_trace_sqrt

/-- Continuity of `σ ↦ rootFidelity ρ σ` on `{σ | σ.PosSemidef}` for positive semidefinite
`ρ`. -/
theorem continuousOn_rootFidelity_right {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    ContinuousOn (fun σ : Matrix m m 𝕜 ↦ rootFidelity ρ σ)
      {σ : Matrix m m 𝕜 | σ.PosSemidef} := by
  have h2 : ContinuousOn (fun σ : Matrix m m 𝕜 ↦ CFC.sqrt σ) {σ : Matrix m m 𝕜 | σ.PosSemidef} :=
    continuousOn_cfc_sqrt_psd
  have hsand : ContinuousOn (fun σ : Matrix m m 𝕜 ↦ CFC.sqrt σ * ρ * CFC.sqrt σ)
      {σ : Matrix m m 𝕜 | σ.PosSemidef} :=
    (h2.mul continuousOn_const).mul h2
  have hmaps : MapsTo (fun σ : Matrix m m 𝕜 ↦ CFC.sqrt σ * ρ * CFC.sqrt σ)
      {σ : Matrix m m 𝕜 | σ.PosSemidef} {A : Matrix m m 𝕜 | A.PosSemidef} := by
    intro σ _
    change (CFC.sqrt σ * ρ * CFC.sqrt σ).PosSemidef
    simpa only [cfc_sqrt_conjTranspose σ] using hρ.mul_mul_conjTranspose_same (CFC.sqrt σ)
  have hroot : ContinuousOn (fun σ : Matrix m m 𝕜 ↦
      RCLike.re (CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace)
      {σ : Matrix m m 𝕜 | σ.PosSemidef} := by
    have htr : Continuous (fun A : Matrix m m 𝕜 ↦ RCLike.re A.trace) :=
      RCLike.continuous_re.comp (@continuous_id (Matrix m m 𝕜) _).matrix_trace
    exact htr.comp_continuousOn (continuousOn_cfc_sqrt_psd.comp hsand hmaps)
  refine hroot.congr fun σ _ ↦ ?_
  exact (rootFidelity_comm ρ σ).trans hρ.rootFidelity_eq_re_trace_sqrt

/-- Continuity of `ρ ↦ rootFidelity ρ σ` on `{ρ | ρ.PosSemidef}`. -/
theorem continuousOn_rootFidelity_left (σ : Matrix m m 𝕜) :
    ContinuousOn (fun ρ : Matrix m m 𝕜 ↦ rootFidelity ρ σ)
      {ρ : Matrix m m 𝕜 | ρ.PosSemidef} := by
  have hsand : Continuous (fun ρ : Matrix m m 𝕜 ↦ CFC.sqrt σ * ρ * CFC.sqrt σ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hmaps : MapsTo (fun ρ : Matrix m m 𝕜 ↦ CFC.sqrt σ * ρ * CFC.sqrt σ)
      {ρ : Matrix m m 𝕜 | ρ.PosSemidef} {A : Matrix m m 𝕜 | A.PosSemidef} := by
    intro ρ hρ
    change (CFC.sqrt σ * ρ * CFC.sqrt σ).PosSemidef
    simpa only [cfc_sqrt_conjTranspose σ] using hρ.mul_mul_conjTranspose_same (CFC.sqrt σ)
  have hroot : ContinuousOn (fun ρ : Matrix m m 𝕜 ↦
      RCLike.re (CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace)
      {ρ : Matrix m m 𝕜 | ρ.PosSemidef} := by
    have htr : Continuous (fun A : Matrix m m 𝕜 ↦ RCLike.re A.trace) :=
      RCLike.continuous_re.comp (@continuous_id (Matrix m m 𝕜) _).matrix_trace
    exact htr.comp_continuousOn (continuousOn_cfc_sqrt_psd.comp hsand.continuousOn hmaps)
  refine hroot.congr fun ρ hρ ↦ ?_
  exact (rootFidelity_comm ρ σ).trans hρ.rootFidelity_eq_re_trace_sqrt

/-- **Commuting fidelity formula**: if positive semidefinite `ρ` commutes with `σ`, then
`rootFidelity ρ σ = RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace`. -/
theorem rootFidelity_eq_re_trace_sqrt_mul_sqrt_of_commute {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hcomm : Commute ρ σ) :
    rootFidelity ρ σ = RCLike.re (CFC.sqrt ρ * CFC.sqrt σ).trace := by
  have hc_rs : Commute (CFC.sqrt ρ) (CFC.sqrt σ) := commute_cfc_sqrt_of_commute hcomm
  have hc_rss : Commute (CFC.sqrt ρ) (CFC.sqrt (CFC.sqrt σ)) :=
    (commute_cfc_sqrt_left hc_rs.symm).symm
  have hprod_psd : (CFC.sqrt ρ * CFC.sqrt σ).PosSemidef := by
    have hT : (CFC.sqrt σ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
    have hS : (CFC.sqrt ρ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
    have heq : CFC.sqrt (CFC.sqrt σ) * CFC.sqrt ρ * (CFC.sqrt (CFC.sqrt σ))ᴴ =
        CFC.sqrt ρ * CFC.sqrt σ := by
      rw [cfc_sqrt_conjTranspose, hc_rss.symm.eq, Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self _ hT.nonneg]
    exact heq ▸ hS.mul_mul_conjTranspose_same (CFC.sqrt (CFC.sqrt σ))
  have hsq : (CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ) =
      CFC.sqrt σ * ρ * CFC.sqrt σ := by
    calc (CFC.sqrt ρ * CFC.sqrt σ) * (CFC.sqrt ρ * CFC.sqrt σ)
        = (CFC.sqrt σ * CFC.sqrt ρ) * (CFC.sqrt ρ * CFC.sqrt σ) := by rw [hc_rs.eq]
      _ = CFC.sqrt σ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt σ := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt σ * ρ * CFC.sqrt σ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  rw [rootFidelity_comm ρ σ, hρ.rootFidelity_eq_re_trace_sqrt,
    CFC.sqrt_unique hsq hprod_psd.nonneg]

end FidelityBasic

/-! ### Section 2: Polar Contraction Variational Formula and Watrous Block-PSD SDP -/

section VariationalAndWatrous

open scoped Matrix.Norms.L2Operator

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Contraction trace duality upper bound**: for any matrices `ρ, σ` and any contraction `U`
(`‖U‖ ≤ 1`), `RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace ≤ rootFidelity ρ σ`. -/
theorem re_trace_sqrt_mul_le_rootFidelity (ρ σ : Matrix m m 𝕜) {U : Matrix m m 𝕜} (hU : ‖U‖ ≤ 1) :
    RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace ≤ rootFidelity ρ σ := by
  have htr : (CFC.sqrt ρ * U * CFC.sqrt σ).trace = (U * (CFC.sqrt σ * CFC.sqrt ρ)).trace := by
    rw [Matrix.mul_assoc (CFC.sqrt ρ), trace_mul_comm (CFC.sqrt ρ),
      ← Matrix.mul_assoc U (CFC.sqrt σ) (CFC.sqrt ρ)]
  rw [htr, rootFidelity_comm ρ σ, rootFidelity_def]
  exact PaperLib.Matrix.re_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one
    (CFC.sqrt σ * CFC.sqrt ρ) hU

/-- **Uhlmann–Alberti contraction variational formula**: for any matrices `ρ` and `σ`,
the maximum of `U ↦ RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace` over the contraction unit ball
`{U : Matrix m m 𝕜 | ‖U‖ ≤ 1}` is `rootFidelity ρ σ`. -/
theorem isGreatest_re_trace_contraction_rootFidelity (ρ σ : Matrix m m 𝕜) :
    IsGreatest ((fun U : Matrix m m 𝕜 ↦ RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace) ''
      {U : Matrix m m 𝕜 | ‖U‖ ≤ 1}) (rootFidelity ρ σ) := by
  have heq : (fun U : Matrix m m 𝕜 ↦ RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace) =
      fun U : Matrix m m 𝕜 ↦ RCLike.re (U * (CFC.sqrt σ * CFC.sqrt ρ)).trace := by
    funext U
    rw [Matrix.mul_assoc (CFC.sqrt ρ), trace_mul_comm (CFC.sqrt ρ),
      ← Matrix.mul_assoc U (CFC.sqrt σ) (CFC.sqrt ρ)]
  rw [heq, rootFidelity_comm ρ σ, rootFidelity_def]
  exact PaperLib.Matrix.isGreatest_re_trace_mul_contractions (CFC.sqrt σ * CFC.sqrt ρ)

/-- **Unitary polar realization of fidelity**: for positive semidefinite `ρ`, there exists
`U : unitaryGroup m 𝕜` attaining
`RCLike.re (CFC.sqrt ρ * U * CFC.sqrt σ).trace = rootFidelity ρ σ`
together with the right and left polar factorizations
`(CFC.sqrt σ * CFC.sqrt ρ) * U = CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)` and
`Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ) = CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)`. -/
theorem exists_mem_unitaryGroup_re_trace_mul_eq_rootFidelity {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (σ : Matrix m m 𝕜) :
    ∃ U : unitaryGroup m 𝕜,
      RCLike.re (CFC.sqrt ρ * (U : Matrix m m 𝕜) * CFC.sqrt σ).trace = rootFidelity ρ σ ∧
        (CFC.sqrt σ * CFC.sqrt ρ) * (U : Matrix m m 𝕜) =
          CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ) ∧
        (U : Matrix m m 𝕜)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ) =
          CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ) := by
  obtain ⟨U, -, -, hUhM, -⟩ :=
    PaperLib.Matrix.exists_unitary_polar_factor (CFC.sqrt ρ * CFC.sqrt σ)
  have hleft : (U : Matrix m m 𝕜)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ) =
      CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ) :=
    hUhM.trans (cfc_abs_sqrt_mul_sqrt hρ σ)
  have hright : (CFC.sqrt σ * CFC.sqrt ρ) * (U : Matrix m m 𝕜) =
      CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ) := by
    have hc := congrArg conjTranspose hleft
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      cfc_sqrt_conjTranspose, cfc_sqrt_conjTranspose, cfc_sqrt_conjTranspose] at hc
  have htr : RCLike.re (CFC.sqrt ρ * (U : Matrix m m 𝕜) * CFC.sqrt σ).trace =
      rootFidelity ρ σ := by
    have hcyc : (CFC.sqrt ρ * (U : Matrix m m 𝕜) * CFC.sqrt σ).trace =
        ((CFC.sqrt σ * CFC.sqrt ρ) * (U : Matrix m m 𝕜)).trace :=
      trace_mul_cycle (CFC.sqrt ρ) (U : Matrix m m 𝕜) (CFC.sqrt σ)
    rw [hcyc, hright, rootFidelity_comm ρ σ, hρ.rootFidelity_eq_re_trace_sqrt]
  exact ⟨U, htr, hright, hleft⟩

/-- **Watrous block-PSD upper bound**: if `fromBlocks ρ X Xᴴ σ` is positive semidefinite, then
`RCLike.re X.trace ≤ rootFidelity ρ σ`. -/
theorem re_trace_le_rootFidelity_of_posSemidef_fromBlocks {ρ σ X : Matrix m m 𝕜}
    (h : (fromBlocks ρ X Xᴴ σ).PosSemidef) : RCLike.re X.trace ≤ rootFidelity ρ σ := by
  obtain ⟨_, _, U, hU, rfl⟩ :=
    (PaperLib.Matrix.posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one ρ σ X).mp h
  exact re_trace_sqrt_mul_le_rootFidelity ρ σ hU

/-- **Watrous semidefinite program for root quantum fidelity**: for positive semidefinite `ρ` and
`σ`, the maximum of `X ↦ RCLike.re X.trace` over `{X | (fromBlocks ρ X Xᴴ σ).PosSemidef}` is
`rootFidelity ρ σ`. -/
theorem isGreatest_re_trace_fromBlocks_posSemidef {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    IsGreatest ((fun X : Matrix m m 𝕜 ↦ RCLike.re X.trace) ''
      {X : Matrix m m 𝕜 | (fromBlocks ρ X Xᴴ σ).PosSemidef}) (rootFidelity ρ σ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, htr, -, -⟩ := exists_mem_unitaryGroup_re_trace_mul_eq_rootFidelity hρ σ
    refine ⟨CFC.sqrt ρ * (U : Matrix m m 𝕜) * CFC.sqrt σ, ?_, htr⟩
    exact (PaperLib.Matrix.posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one ρ σ _).mpr
      ⟨hρ, hσ, U, PaperLib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup U.property, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact re_trace_le_rootFidelity_of_posSemidef_fromBlocks hX

/-- **Geometric-mean Watrous block-PSD feasibility**: for positive semidefinite `ρ` and positive
definite `σ`, the block matrix with off-diagonal block `TauCeti.geometricMean σ⁻¹ʳ ρ * σ` is
positive semidefinite. -/
theorem posSemidef_fromBlocks_geometricMean_mul {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    (fromBlocks ρ (TauCeti.geometricMean σ⁻¹ʳ ρ * σ)
      (TauCeti.geometricMean σ⁻¹ʳ ρ * σ)ᴴ σ).PosSemidef := by
  set G : Matrix m m 𝕜 := TauCeti.geometricMean σ⁻¹ʳ ρ
  have hσinv : σ.hermitianPseudoInverse = σ⁻¹ := hermitianPseudoInverse_of_posDef hσ
  have hσ_mul_inv : σ * σ⁻¹ = 1 :=
    mul_nonsing_inv σ ((isUnit_iff_isUnit_det σ).mp hσ.isUnit)
  rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  refine ⟨hσ.posSemidef, ?_, ?_⟩
  · rw [hσinv, hσ_mul_inv, sub_self, Matrix.mul_zero]
  · have hschur : (G * σ) * σ.hermitianPseudoInverse * (G * σ)ᴴ = ρ := by
      rw [hσinv, conjTranspose_mul, hσ.isHermitian.eq]
      calc (G * σ) * σ⁻¹ * (σ * Gᴴ)
          = G * (σ * σ⁻¹) * σ * Gᴴ := by simp only [Matrix.mul_assoc]
        _ = G * σ * Gᴴ := by rw [hσ_mul_inv, Matrix.mul_one]
        _ = ρ := hσ.mul_mul_conjTranspose_geometricMean hρ
    rw [hschur, sub_self]
    exact PosSemidef.zero

/-- **Uniqueness of the Watrous SDP maximizer on positive definite pairs**: for positive definite
`ρ` and `σ`, a block-PSD extension `fromBlocks ρ X Xᴴ σ` attains `RCLike.re X.trace =
rootFidelity ρ σ` if and only if `X = TauCeti.geometricMean σ⁻¹ʳ ρ * σ`. -/
theorem re_trace_eq_rootFidelity_iff_of_posDef {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {X : Matrix m m 𝕜}
    (hblk : (fromBlocks ρ X Xᴴ σ).PosSemidef) :
    RCLike.re X.trace = rootFidelity ρ σ ↔ X = TauCeti.geometricMean σ⁻¹ʳ ρ * σ := by
  refine ⟨fun htr ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨_, _, U, hU, hX⟩ :=
      (PaperLib.Matrix.posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one ρ σ X).mp hblk
    set A : Matrix m m 𝕜 := CFC.sqrt ρ
    set B : Matrix m m 𝕜 := CFC.sqrt σ
    set N : Matrix m m 𝕜 := A * B
    set R : Matrix m m 𝕜 := CFC.sqrt (B * ρ * B)
    have hA_det : A.det ≠ 0 := fun h0 ↦ hρ.det_pos.ne' <| by
      rw [← CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, det_mul, h0, mul_zero]
    have hB_det : B.det ≠ 0 := fun h0 ↦ hσ.det_pos.ne' <| by
      rw [← CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg, det_mul, h0, mul_zero]
    have hN_det : N.det ≠ 0 := by simp [N, det_mul, hA_det, hB_det]
    have hB_unit : IsUnit B :=
      (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_det)
    have hAbsN : CFC.abs N = R := cfc_abs_sqrt_mul_sqrt hρ.posSemidef σ
    obtain ⟨V, hNV, -, -, -⟩ := PaperLib.Matrix.exists_unitary_polar_factor N
    have hUh_norm : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    have hUhN_tr : RCLike.re (Uᴴ * N).trace = schattenNorm 1 N := by
      have htr_eq : (Uᴴ * N).trace = star X.trace := by
        have hXh : Xᴴ = B * Uᴴ * A := by
          rw [hX, conjTranspose_mul, conjTranspose_mul, cfc_sqrt_conjTranspose,
            cfc_sqrt_conjTranspose]
          simp only [A, B, Matrix.mul_assoc]
        rw [← trace_conjTranspose, hXh, Matrix.mul_assoc B Uᴴ A, trace_mul_comm B,
          Matrix.mul_assoc Uᴴ A B]
      rw [htr_eq, RCLike.star_def, RCLike.conj_re, htr, rootFidelity_def]
    obtain ⟨-, hUhN_eq, -, -⟩ :=
      PaperLib.Matrix.eq_conjTranspose_polar_of_re_trace_mul_eq_schattenNorm_one_of_det_ne_zero
        hN_det V hNV hUh_norm hUhN_tr
    have hBAU : B * (A * U) = R := by
      have hc := congrArg conjTranspose (hUhN_eq.trans hAbsN)
      simpa only [N, A, B, R, conjTranspose_mul, conjTranspose_conjTranspose,
        cfc_sqrt_conjTranspose, Matrix.mul_assoc] using hc
    have hAU : A * U = B⁻¹ * R := by
      calc A * U = (B⁻¹ * B) * (A * U) := by
            rw [nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB_unit), Matrix.one_mul]
        _ = B⁻¹ * (B * (A * U)) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * R := by rw [hBAU]
    calc X = (A * U) * B := by simp only [hX, A, B]
      _ = B⁻¹ * R * B := by rw [hAU]
      _ = (B⁻¹ * R * B⁻¹) * (B * B) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B⁻¹ B B,
            nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB_unit), Matrix.one_mul]
      _ = TauCeti.geometricMean σ⁻¹ʳ ρ * σ := by
          rw [← hσ.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
            CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
  · rw [hX, hσ.trace_geometricMean_ringInverse_mul, rootFidelity_comm,
      hρ.posSemidef.rootFidelity_eq_re_trace_sqrt]

end VariationalAndWatrous

/-! ### Section 3: Joint Concavity, Strict Concavity, and Cauchy–Schwarz Trace Bound -/

section ConcavityAndBounds

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

section RootFidelityConcavity

variable [DecidableEq m]

/-- **Joint concavity of root quantum fidelity** on `{ρ | ρ.PosSemidef} ×ˢ {σ | σ.PosSemidef}`. -/
theorem concaveOn_rootFidelity_prod :
    ConcaveOn ℝ ({ρ : Matrix m m 𝕜 | ρ.PosSemidef} ×ˢ {σ : Matrix m m 𝕜 | σ.PosSemidef})
      (fun p ↦ rootFidelity p.1 p.2) := by
  have hconv_psd : Convex ℝ {A : Matrix m m 𝕜 | A.PosSemidef} :=
    fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  refine ⟨hconv_psd.prod hconv_psd, ?_⟩
  rintro ⟨ρ₁, σ₁⟩ ⟨hρ₁, hσ₁⟩ ⟨ρ₂, σ₂⟩ ⟨hρ₂, hσ₂⟩ a b ha hb hab
  obtain ⟨⟨X₁, hblk₁, htr₁⟩, -⟩ := isGreatest_re_trace_fromBlocks_posSemidef hρ₁ hσ₁
  obtain ⟨⟨X₂, hblk₂, htr₂⟩, -⟩ := isGreatest_re_trace_fromBlocks_posSemidef hρ₂ hσ₂
  set X : Matrix m m 𝕜 := a • X₁ + b • X₂
  have hX_conj : Xᴴ = a • X₁ᴴ + b • X₂ᴴ := by
    simp only [X, conjTranspose_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul,
      RCLike.star_def, RCLike.conj_ofReal]
  have hblk : (fromBlocks (a • ρ₁ + b • ρ₂) X Xᴴ (a • σ₁ + b • σ₂)).PosSemidef := by
    have hcomb : fromBlocks (a • ρ₁ + b • ρ₂) X Xᴴ (a • σ₁ + b • σ₂) =
        a • fromBlocks ρ₁ X₁ X₁ᴴ σ₁ + b • fromBlocks ρ₂ X₂ X₂ᴴ σ₂ := by
      rw [fromBlocks_smul_real, fromBlocks_smul_real, fromBlocks_add_blocks, hX_conj]
    rw [hcomb]
    exact (hblk₁.smul ha).add (hblk₂.smul hb)
  have hle := re_trace_le_rootFidelity_of_posSemidef_fromBlocks hblk
  have htrX : RCLike.re X.trace = a * rootFidelity ρ₁ σ₁ + b * rootFidelity ρ₂ σ₂ := by
    simp only [X, trace_add, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, htr₁, htr₂]
  simpa only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, htrX]
    using hle

/-- Explicit joint concavity inequality for `rootFidelity` on positive semidefinite matrices. -/
theorem rootFidelity_convex_comb_ge {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m 𝕜} (hρ₁ : ρ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a * rootFidelity ρ₁ σ₁ + b * rootFidelity ρ₂ σ₂ ≤
      rootFidelity (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) := by
  have h := concaveOn_rootFidelity_prod.2 (x := (ρ₁, σ₁)) ⟨hρ₁, hσ₁⟩
    (y := (ρ₂, σ₂)) ⟨hρ₂, hσ₂⟩ ha hb hab
  simpa only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] using h

/-- Concavity of `σ ↦ rootFidelity ρ σ` on `{σ | σ.PosSemidef}` for positive semidefinite
`ρ`. -/
theorem concaveOn_rootFidelity_right {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    ConcaveOn ℝ {σ : Matrix m m 𝕜 | σ.PosSemidef} (rootFidelity ρ) := by
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb), ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  have h := rootFidelity_convex_comb_ge hρ hρ hσ₁ hσ₂ ha hb hab
  have hρ_comb : a • ρ + b • ρ = ρ := by rw [← add_smul, hab, one_smul]
  simpa only [hρ_comb, smul_eq_mul] using h

/-- Concavity of `ρ ↦ rootFidelity ρ σ` on `{ρ | ρ.PosSemidef}` for positive semidefinite
`σ`. -/
theorem concaveOn_rootFidelity_left {σ : Matrix m m 𝕜} (hσ : σ.PosSemidef) :
    ConcaveOn ℝ {ρ : Matrix m m 𝕜 | ρ.PosSemidef} (fun ρ ↦ rootFidelity ρ σ) := by
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb), ?_⟩
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  have h := rootFidelity_convex_comb_ge hρ₁ hρ₂ hσ hσ ha hb hab
  have hσ_comb : a • σ + b • σ = σ := by rw [← add_smul, hab, one_smul]
  simpa only [hσ_comb, smul_eq_mul] using h

end RootFidelityConcavity

private lemma add_smul_cfc_sqrt_sq_add_smul_sub_sq {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) {a b : ℝ} (hab : a + b = 1) :
    (a • CFC.sqrt C + b • CFC.sqrt D) * (a • CFC.sqrt C + b • CFC.sqrt D) +
      (a * b) • ((CFC.sqrt C - CFC.sqrt D) * (CFC.sqrt C - CFC.sqrt D)) = a • C + b • D := by
  set R : Matrix m m 𝕜 := CFC.sqrt C
  set S : Matrix m m 𝕜 := CFC.sqrt D
  have hRR : R * R = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  change (a • R + b • S) * (a • R + b • S) + (a * b) • ((R - S) * (R - S)) = a • C + b • D
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, hRR, hSS]
  have habC : a * a + a * b = a := by linear_combination a * hab
  have habD : b * b + a * b = b := by linear_combination b * hab
  calc (a * a) • C + (a * b) • (S * R) + ((b * a) • (R * S) + (b * b) • D) +
        ((a * b) • C - (a * b) • (S * R) - ((a * b) • (R * S) - (a * b) • D))
      = (a * a + a * b) • C + (b * b + a * b) • D +
          ((a * b - a * b) • (S * R) + (b * a - a * b) • (R * S)) := by
          simp only [add_smul, sub_smul]; abel
    _ = a • C + b • D := by
          rw [habC, habD, sub_self, mul_comm b a, sub_self, zero_smul, zero_smul, add_zero,
            add_zero]

/-- **Loewner operator concavity of `CFC.sqrt`**: for positive semidefinite `C, D` and `a, b ≥ 0`
with `a + b = 1`, `a • CFC.sqrt C + b • CFC.sqrt D ≤ CFC.sqrt (a • C + b • D)`. -/
theorem PosSemidef.add_smul_sqrt_le_sqrt_add_smul {C D : Matrix m m 𝕜} (hC : C.PosSemidef)
    (hD : D.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • CFC.sqrt C + b • CFC.sqrt D ≤ CFC.sqrt (a • C + b • D) := by
  classical
  set T : Matrix m m 𝕜 := a • CFC.sqrt C + b • CFC.sqrt D
  set E : Matrix m m 𝕜 := CFC.sqrt C - CFC.sqrt D
  have hT_psd : T.PosSemidef :=
    ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).smul ha).add
      ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).smul hb)
  have hE_herm : E.IsHermitian := (cfc_sqrt_isHermitian C).sub (cfc_sqrt_isHermitian D)
  have hEE_psd : (E * E).PosSemidef := by
    simpa only [E, hE_herm.eq] using posSemidef_conjTranspose_mul_self E
  have hTT_psd : (T * T).PosSemidef := by
    simpa only [hT_psd.isHermitian.eq] using posSemidef_conjTranspose_mul_self T
  have hle_sq : T * T ≤ a • C + b • D := by
    rw [Matrix.le_iff, ← add_smul_cfc_sqrt_sq_add_smul_sub_sq hC hD hab, add_sub_cancel_left]
    exact hEE_psd.smul (mul_nonneg ha hb)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrpow := hTT_psd.rpow_le_rpow_of_mem_Icc_zero_one hhalf hle_sq
  rwa [← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow, CFC.sqrt_mul_self T hT_psd.nonneg] at hrpow

/-- **Strict concavity of `M ↦ RCLike.re (CFC.sqrt M).trace`** on the positive semidefinite cone
`{M | M.PosSemidef}`. -/
theorem strictConcaveOn_re_trace_cfc_sqrt :
    StrictConcaveOn ℝ {M : Matrix m m 𝕜 | M.PosSemidef}
      (fun M ↦ RCLike.re (CFC.sqrt M).trace) := by
  classical
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb), ?_⟩
  intro C hC D hD hne a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hC hD
  set T : Matrix m m 𝕜 := a • CFC.sqrt C + b • CFC.sqrt D
  set M : Matrix m m 𝕜 := a • C + b • D
  have hle : T ≤ CFC.sqrt M := hC.add_smul_sqrt_le_sqrt_add_smul hD ha.le hb.le hab
  have hdiff_psd : (CFC.sqrt M - T).PosSemidef := Matrix.le_iff.mp hle
  have htr_le : a * RCLike.re (CFC.sqrt C).trace + b * RCLike.re (CFC.sqrt D).trace ≤
      RCLike.re (CFC.sqrt M).trace := by
    have hnn := posSemidef_re_trace_nonneg hdiff_psd
    rw [trace_sub, map_sub, sub_nonneg] at hnn
    simpa only [T, trace_add, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul] using hnn
  refine lt_of_le_of_ne (by simpa only [smul_eq_mul] using htr_le) fun heq ↦ hne ?_
  have hdiff_tr : RCLike.re (CFC.sqrt M - T).trace = 0 := by
    rw [trace_sub, map_sub, sub_eq_zero]
    simpa only [T, trace_add, trace_smul, map_add, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, smul_eq_mul, eq_comm] using heq
  have hsqrtM_eq : CFC.sqrt M = T :=
    sub_eq_zero.mp (hdiff_psd.re_trace_eq_zero_iff.mp hdiff_tr)
  have hM_psd : M.PosSemidef := (hC.smul ha.le).add (hD.smul hb.le)
  have hTT_eq : T * T = M := by
    rw [← hsqrtM_eq, CFC.sqrt_mul_sqrt_self M hM_psd.nonneg]
  have habE : (a * b) • ((CFC.sqrt C - CFC.sqrt D) * (CFC.sqrt C - CFC.sqrt D)) = 0 := by
    have hid := add_smul_cfc_sqrt_sq_add_smul_sub_sq hC hD hab
    change T * T + (a * b) • ((CFC.sqrt C - CFC.sqrt D) * (CFC.sqrt C - CFC.sqrt D)) = M at hid
    rw [hTT_eq] at hid
    exact add_left_cancel (hid.trans (add_zero M).symm)
  have hEE : (CFC.sqrt C - CFC.sqrt D) * (CFC.sqrt C - CFC.sqrt D) = 0 := by
    have hab_ne : a * b ≠ 0 := (mul_pos ha hb).ne'
    simpa only [smul_smul, inv_mul_cancel₀ hab_ne, one_smul, smul_zero] using
      congrArg ((a * b)⁻¹ • ·) habE
  have hE_herm : (CFC.sqrt C - CFC.sqrt D).IsHermitian :=
    (cfc_sqrt_isHermitian C).sub (cfc_sqrt_isHermitian D)
  have hE_zero : CFC.sqrt C - CFC.sqrt D = 0 := by
    refine mul_eq_zero_of_conjTranspose_mul_self_eq_zero ?_
    rwa [hE_herm.eq]
  have hsqrt_eq : CFC.sqrt C = CFC.sqrt D := sub_eq_zero.mp hE_zero
  calc C = CFC.sqrt C * CFC.sqrt C := (CFC.sqrt_mul_sqrt_self C hC.nonneg).symm
    _ = CFC.sqrt D * CFC.sqrt D := by rw [hsqrt_eq]
    _ = D := CFC.sqrt_mul_sqrt_self D hD.nonneg

variable [DecidableEq m]

/-- **Strict concavity of root quantum fidelity in the second argument** whenever the first
argument `ρ` is positive definite. -/
theorem strictConcaveOn_rootFidelity_of_posDef {ρ : Matrix m m 𝕜} (hρ : ρ.PosDef) :
    StrictConcaveOn ℝ {σ : Matrix m m 𝕜 | σ.PosSemidef} (fun σ ↦ rootFidelity ρ σ) := by
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb), ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ hne a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hσ₁ hσ₂
  let R : Matrix m m 𝕜 := CFC.sqrt ρ
  have hR_det : R.det ≠ 0 := fun h0 ↦ hρ.det_pos.ne' <| by
    rw [← CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, det_mul, h0, mul_zero]
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hR_det)
  let L : Matrix m m 𝕜 → Matrix m m 𝕜 := fun σ ↦ R * σ * R
  have hL_psd : ∀ {σ : Matrix m m 𝕜}, σ.PosSemidef → (L σ).PosSemidef := fun {σ} hσ ↦ by
    have h := hσ.mul_mul_conjTranspose_same R
    rwa [show Rᴴ = R from cfc_sqrt_conjTranspose ρ] at h
  have hL_ne : L σ₁ ≠ L σ₂ := fun heq ↦ hne <| by
    have hmul := congrArg (fun M ↦ R⁻¹ * M * R⁻¹) heq
    have hinv : R⁻¹ * R = 1 := nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR_unit)
    have hinv' : R * R⁻¹ = 1 := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR_unit)
    simpa only [L, Matrix.mul_assoc, hinv', Matrix.mul_one, ← Matrix.mul_assoc R⁻¹ R, hinv,
      Matrix.one_mul] using hmul
  have hL_comb : L (a • σ₁ + b • σ₂) = a • L σ₁ + b • L σ₂ := by
    simp only [L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hstrict := strictConcaveOn_re_trace_cfc_sqrt.2 (hL_psd hσ₁) (hL_psd hσ₂) hL_ne ha hb hab
  dsimp only [smul_eq_mul] at hstrict ⊢
  have hfid_eq : ∀ {σ : Matrix m m 𝕜}, σ.PosSemidef →
      rootFidelity ρ σ = RCLike.re (CFC.sqrt (L σ)).trace := fun {σ} hσ ↦ by
    exact hσ.rootFidelity_eq_re_trace_sqrt
  rw [hfid_eq hσ₁, hfid_eq hσ₂, hfid_eq ((hσ₁.smul ha.le).add (hσ₂.smul hb.le)), hL_comb]
  exact hstrict

/-- **Cauchy–Schwarz trace bound**: for positive semidefinite `ρ` and `σ`,
`rootFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace) * Real.sqrt (RCLike.re σ.trace)`. -/
theorem rootFidelity_le_sqrt_re_trace_mul {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ Real.sqrt (RCLike.re ρ.trace) * Real.sqrt (RCLike.re σ.trace) := by
  obtain ⟨U, htr, -, -⟩ := exists_mem_unitaryGroup_re_trace_mul_eq_rootFidelity hρ σ
  let A : Matrix m m 𝕜 := CFC.sqrt ρ
  let B : Matrix m m 𝕜 := (U : Matrix m m 𝕜) * CFC.sqrt σ
  have hA_sq : Aᴴ * A = ρ := by
    rw [show Aᴴ = A from cfc_sqrt_conjTranspose ρ, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have hB_sq : Bᴴ * B = σ := by
    have hUhU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
    calc Bᴴ * B
        = CFC.sqrt σ * ((U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜)) * CFC.sqrt σ := by
          simp only [B, conjTranspose_mul, cfc_sqrt_conjTranspose σ, Matrix.mul_assoc]
      _ = σ := by rw [hUhU, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  have hAB : Aᴴ * B = CFC.sqrt ρ * (U : Matrix m m 𝕜) * CFC.sqrt σ := by
    simp only [A, B, cfc_sqrt_conjTranspose ρ, Matrix.mul_assoc]
  rw [← htr, ← hAB]
  simpa only [hA_sq, hB_sq] using re_trace_conjTranspose_mul_le_sqrt_mul_sqrt A B

end ConcavityAndBounds

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Non-commuting full-rank qubit fidelity witness on `Fin 2` over `ℂ`**:
`ρ = [[1/2, 1/4], [1/4, 1/2]]`, `σ₁ = diag(3/4, 1/4)`, and `σ₂ = diag(1/4, 3/4)` are positive
definite density matrices with `¬ Commute ρ σ₁`, `0 < rootFidelity ρ σ₁ < 1`, unique Watrous
block-PSD optimal extension `X = TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁`, and strict midpoint
concavity `(1/2) * F(ρ, σ₁) + (1/2) * F(ρ, σ₂) < F(ρ, (1/2) • σ₁ + (1/2) • σ₂)`. -/
theorem exists_noncommuting_rootFidelity_witness_fin_two :
    ∃ ρ σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.PosDef ∧ ρ.IsDensityMatrix ∧ σ₁.PosDef ∧ σ₁.IsDensityMatrix ∧
      σ₂.PosDef ∧ σ₂.IsDensityMatrix ∧ ¬ Commute ρ σ₁ ∧
      0 < rootFidelity ρ σ₁ ∧ rootFidelity ρ σ₁ < 1 ∧
      (fromBlocks ρ (TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁)
        (TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁)ᴴ σ₁).PosSemidef ∧
      RCLike.re (TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁).trace = rootFidelity ρ σ₁ ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) ℂ, (fromBlocks ρ Y Yᴴ σ₁).PosSemidef →
        (RCLike.re Y.trace = rootFidelity ρ σ₁ ↔
          Y = TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁)) ∧
      (1 / 2 : ℝ) * rootFidelity ρ σ₁ + (1 / 2 : ℝ) * rootFidelity ρ σ₂ <
        rootFidelity ρ ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ)
  let σ₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i ↦ if i = 0 then (3 / 4 : ℂ) else (1 / 4 : ℂ)
  let σ₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal fun i ↦ if i = 0 then (1 / 4 : ℂ) else (3 / 4 : ℂ)
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then ((1 / 2 : ℝ) : ℂ) else 0
  have hρ_split : ρ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Eᴴ * E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ρ, E, Matrix.mul_apply] <;> norm_num
  have hρ_pd : ρ.PosDef := hρ_split ▸
    (PosDef.one.smul (by norm_num)).add_posSemidef (posSemidef_conjTranspose_mul_self E)
  have hρ_dm : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_pd.posSemidef, by
    simp [ρ, trace]⟩
  have hσ₁_pd : σ₁.PosDef := by
    refine posDef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hσ₁_dm : σ₁.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ₁_pd.posSemidef, by
    simp [σ₁, trace, Fin.sum_univ_two]; norm_num⟩
  have hσ₂_pd : σ₂.PosDef := by
    refine posDef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hσ₂_dm : σ₂.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hσ₂_pd.posSemidef, by
    simp [σ₂, trace, Fin.sum_univ_two]; norm_num⟩
  have hnc : ¬ Commute ρ σ₁ := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [ρ, σ₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hfid_pos : 0 < rootFidelity ρ σ₁ := by
    refine lt_of_le_of_ne (rootFidelity_nonneg ρ σ₁) (Ne.symm ?_)
    rw [ne_eq, (hρ_pd.posSemidef.rootFidelity_eq_zero_iff_mul_eq_zero hσ₁_pd.posSemidef)]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [ρ, σ₁, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hρ_ne_σ₁ : ρ ≠ σ₁ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [ρ, σ₁] at h01
  have hfid_lt : rootFidelity ρ σ₁ < 1 := lt_of_le_of_ne (hρ_dm.rootFidelity_le_one hσ₁_dm)
    (fun h ↦ hρ_ne_σ₁ ((hρ_dm.rootFidelity_eq_one_iff hσ₁_dm).mp h))
  have hblk := posSemidef_fromBlocks_geometricMean_mul hρ_pd.posSemidef hσ₁_pd
  have hopt := (re_trace_eq_rootFidelity_iff_of_posDef hρ_pd hσ₁_pd hblk).mpr rfl
  have huniq : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, (fromBlocks ρ Y Yᴴ σ₁).PosSemidef →
      (RCLike.re Y.trace = rootFidelity ρ σ₁ ↔ Y = TauCeti.geometricMean σ₁⁻¹ʳ ρ * σ₁) :=
    fun _ hY ↦ re_trace_eq_rootFidelity_iff_of_posDef hρ_pd hσ₁_pd hY
  have hσ₁₂_ne : σ₁ ≠ σ₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [σ₁, σ₂] at h00
    norm_num at h00
  have hstrict := (strictConcaveOn_rootFidelity_of_posDef hρ_pd).2
    hσ₁_pd.posSemidef hσ₂_pd.posSemidef hσ₁₂_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  exact ⟨ρ, σ₁, σ₂, hρ_pd, hρ_dm, hσ₁_pd, hσ₁_dm, hσ₂_pd, hσ₂_dm, hnc,
    hfid_pos, hfid_lt, hblk, hopt, huniq, hstrict⟩

/-- **Orthogonal pure states and singular contraction non-uniqueness on `Fin 2` over `ℂ`**:
`e₀ = diag(1, 0)` and `e₁ = diag(0, 1)` are nonzero orthogonal density matrices with
`rootFidelity e₀ e₁ = 0`, while on `(e₀, e₀)` both the non-unitary contraction `U₁ = e₀` and the
unitary `U₂ = 1` attain `RCLike.re (CFC.sqrt e₀ * Uᵢ * CFC.sqrt e₀).trace = rootFidelity e₀ e₀`.
-/
theorem exists_orthogonal_pure_states_rootFidelity_witness_fin_two :
    open scoped Matrix.Norms.L2Operator in
    ∃ e₀ e₁ U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ,
      e₀.IsDensityMatrix ∧ e₁.IsDensityMatrix ∧ e₀ ≠ 0 ∧ e₁ ≠ 0 ∧ e₀ * e₁ = 0 ∧
      rootFidelity e₀ e₁ = 0 ∧
      ‖U₁‖ ≤ 1 ∧ U₁ ∉ unitaryGroup (Fin 2) ℂ ∧ U₂ ∈ unitaryGroup (Fin 2) ℂ ∧ U₁ ≠ U₂ ∧
      RCLike.re (CFC.sqrt e₀ * U₁ * CFC.sqrt e₀).trace = rootFidelity e₀ e₀ ∧
      RCLike.re (CFC.sqrt e₀ * U₂ * CFC.sqrt e₀).trace = rootFidelity e₀ e₀ := by
  open scoped Matrix.Norms.L2Operator in
  let e₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let e₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
  have he₀_psd : e₀.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  have he₁_psd : e₁.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  have he₀_dm : e₀.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨he₀_psd, by
    simp [e₀, trace]⟩
  have he₁_dm : e₁.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨he₁_psd, by
    simp [e₁, trace]⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [e₀] at h00
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [e₁] at h11
  have he₀₁_mul : e₀ * e₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, e₁]
  have hfid_zero : rootFidelity e₀ e₁ = 0 :=
    (he₀_psd.rootFidelity_eq_zero_iff_mul_eq_zero he₁_psd).mpr he₀₁_mul
  have he₀_sq : e₀ * e₀ = e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀]
  have hsqrt_e₀ : CFC.sqrt e₀ = e₀ := CFC.sqrt_unique he₀_sq he₀_psd.nonneg
  have he₀_norm : ‖e₀‖ ≤ 1 := by
    rw [show e₀ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) from rfl,
      l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have he₀_not_u : e₀ ∉ unitaryGroup (Fin 2) ℂ := fun hu ↦ by
    have h11 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hu) 1) 1
    simp [e₀, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have h1_ne : e₀ ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [e₀] at h11
  have htr₁ : RCLike.re (CFC.sqrt e₀ * e₀ * CFC.sqrt e₀).trace = rootFidelity e₀ e₀ := by
    rw [hsqrt_e₀, he₀_sq, he₀_sq, he₀_psd.rootFidelity_self, he₀_dm.re_trace]
  have htr₂ : RCLike.re (CFC.sqrt e₀ * 1 * CFC.sqrt e₀).trace = rootFidelity e₀ e₀ := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self e₀ he₀_psd.nonneg, he₀_psd.rootFidelity_self]
  exact ⟨e₀, e₁, e₀, 1, he₀_dm, he₁_dm, he₀_ne, he₁_ne, he₀₁_mul, hfid_zero,
    he₀_norm, he₀_not_u, (1 : unitaryGroup (Fin 2) ℂ).property, h1_ne, htr₁, htr₂⟩

end FinTwoWitnesses

end Matrix

end
