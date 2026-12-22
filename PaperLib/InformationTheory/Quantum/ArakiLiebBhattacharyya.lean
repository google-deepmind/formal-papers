/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
import PaperLib.InformationTheory.QuantumEntropy.DataProcessing
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Araki–Lieb Triangle Inequality, Quantum Bhattacharyya Bound, and Kronecker Trace Formulas

For finite-dimensional real or complex matrix algebras (`[RCLike 𝕜]`), this module establishes:

1. **Kronecker scalar-identity formulas** for logarithmic trace pairings and Umegaki relative
   entropy against `A ⊗ₖ (c • 1)`.
2. **Araki–Lieb triangle inequality** (`|S(ρ_A) - S(ρ_B)| ≤ S(ρ)`) via purification `A = √ρ`,
   Schmidt duality, and subadditivity of von Neumann entropy.
3. **Quantum Bhattacharyya (Petz Rényi-`1/2`) lower bound**
   `-2 log Re Tr(√ρ √σ) ≤ D(ρ ‖ σ)` and its exponential fidelity corollary.
4. **Entanglement sharpness and positivity-necessity benchmarks** on the two-qubit Bell state and
   on a non-positive Hermitian unit-trace matrix.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `Matrix.PosSemidef.re_trace_mul_cfc_log_kronecker_smul_one`,
  `Matrix.PosSemidef.relativeEntropy_kronecker_smul_one`: Kronecker scalar-identity logarithmic
  trace formula and relative entropy invariance under tensoring with normalized identity `c • 1`.
- `Matrix.IsDensityMatrix.vonNeumannEntropy_partialTraceRight_le_add`,
  `Matrix.IsDensityMatrix.vonNeumannEntropy_partialTraceLeft_le_add`,
  `Matrix.IsDensityMatrix.abs_vonNeumannEntropy_partialTrace_sub_le`: Araki–Lieb marginal bounds
  and triangle inequality `|S(Tr₂ ρ) - S(Tr₁ ρ)| ≤ S(ρ)`.
- `Matrix.IsDensityMatrix.neg_two_mul_log_re_trace_sqrt_le_relativeEntropy`,
  `Matrix.IsDensityMatrix.exp_neg_toReal_relativeEntropy_le_sq_re_trace_sqrt`: quantum
  Bhattacharyya (Petz Rényi-`1/2`) lower bound and exponential fidelity corollary.
- `Matrix.exists_bell_state_strict_data_processing_and_araki_lieb_eq`,
  `Matrix.exists_isHermitian_trace_one_not_partialTrace_mono_and_araki_lieb`: two-qubit Bell-state
  saturation/strict-contraction benchmark and indefinite Hermitian sharpness counterexample.

## References

* H. Araki and E. H. Lieb, *Entropy inequalities*, Comm. Math. Phys. **18** (1970), 160–170,
  doi:10.1007/bf01646092.
* A. Bhattacharyya, *On a measure of divergence between two statistical populations defined by
  their probability distributions*, Bull. Calcutta Math. Soc. **35** (1943), 99–109.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer, New York, 1997,
  doi:10.1007/978-1-4612-0653-8.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, Cambridge, 2000, ISBN 9780521635035.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, Cambridge, 2018,
  doi:10.1017/9781316848142, ISBN 9781107180567.
* Yuanchen Zhao, Dong E. Liu, *Extracting Error Thresholds through the Framework of Approximate
  Quantum Error Correction Condition*, arXiv:2312.16991 (2023) (source licensed under CC0 1.0).

## Tags

quantum information, von Neumann entropy, relative entropy, Araki-Lieb inequality,
Bhattacharyya bound, partial trace, Kronecker product
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### Section 1: Kernel Inclusion Under Partial Trace & Kronecker Scalar-Identity Formulas -/

private lemma cfc_sqrt_mul_self_of_posSemidef {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ]
    [DecidableEq κ] {ρ : Matrix κ κ 𝕜} (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  rw [← cfc_mul Real.sqrt Real.sqrt ρ (ρ.finite_real_spectrum.continuousOn _)
    (ρ.finite_real_spectrum.continuousOn _)]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (fun x : ℝ ↦ x) ρ := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
  rw [hcongr, cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]

private def sliceEmbedVec {𝕜 m k : Type*} [Zero 𝕜] [DecidableEq k]
    (v : m → 𝕜) (y : k) : m × k → 𝕜 :=
  fun p ↦ if p.2 = y then v p.1 else 0

private lemma dotProduct_partialTraceRight_mulVec {𝕜 m k : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] (ρ : Matrix (m × k) (m × k) 𝕜) (v : m → 𝕜) :
    star v ⬝ᵥ (ρ.partialTraceRight *ᵥ v) =
      ∑ y : k, star (sliceEmbedVec v y) ⬝ᵥ (ρ *ᵥ sliceEmbedVec v y) := by
  simp only [dotProduct, mulVec, partialTraceRight_apply, sliceEmbedVec, Pi.star_apply]
  trans ∑ i : m, ∑ j : m, ∑ y : k, star (v i) * (ρ (i, y) (j, y) * v j)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  · conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mem_ker_partialTraceRight_iff {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [DecidableEq k] {ρ : Matrix (m × k) (m × k) 𝕜} (hρ : ρ.PosSemidef) (v : m → 𝕜) :
    v ∈ LinearMap.ker ρ.partialTraceRight.mulVecLin ↔
      ∀ y : k, sliceEmbedVec v y ∈ LinearMap.ker ρ.mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply,
    ← hρ.partialTraceRight.dotProduct_mulVec_zero_iff,
    ← hρ.dotProduct_mulVec_zero_iff, dotProduct_partialTraceRight_mulVec]
  refine ⟨fun h y ↦ ?_, fun h ↦ Finset.sum_eq_zero fun y _ ↦ h y⟩
  have hnonneg : ∀ z ∈ (Finset.univ : Finset k),
      0 ≤ star (sliceEmbedVec v z) ⬝ᵥ (ρ *ᵥ sliceEmbedVec v z) :=
    fun z _ ↦ hρ.dotProduct_mulVec_nonneg (sliceEmbedVec v z)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h y (Finset.mem_univ y)

private lemma mulVec_kronecker_smul_one_apply {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [DecidableEq k] (A : Matrix m m 𝕜) (c : ℝ) (w : m × k → 𝕜) (i : m) (y : k) :
    ((A ⊗ₖ (c • (1 : Matrix k k 𝕜))) *ᵥ w) (i, y) =
      (c : 𝕜) * (A *ᵥ fun j ↦ w (j, y)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, mul_left_comm, mul_assoc]
  · intro z _ hzy; simp [Matrix.smul_apply, Ne.symm hzy]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mem_ker_kronecker_smul_one_iff {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [DecidableEq k] (A : Matrix m m 𝕜) {c : ℝ} (hc : c ≠ 0) (w : m × k → 𝕜) :
    w ∈ LinearMap.ker (A ⊗ₖ (c • (1 : Matrix k k 𝕜))).mulVecLin ↔
      ∀ y : k, (fun j ↦ w (j, y)) ∈ LinearMap.ker A.mulVecLin := by
  have hcK : (c : 𝕜) ≠ 0 := RCLike.ofReal_eq_zero.not.mpr hc
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Prod.forall, Pi.zero_apply,
    mulVec_kronecker_smul_one_apply, mul_eq_zero, hcK, false_or]
  exact ⟨fun h y i ↦ h i y, fun h i y ↦ h y i⟩

private lemma cfc_log_smul_eq_cfc_comp {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    cfc Real.log (c • A) = cfc (fun x ↦ Real.log (c * x)) A := by
  have hcont1 : ContinuousOn (fun x : ℝ ↦ c * x) (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn _
  have hcont2 : ContinuousOn Real.log ((fun x : ℝ ↦ c * x) '' spectrum ℝ A) :=
    (A.finite_real_spectrum.image _).continuousOn _
  have hsmul : c • A = cfc (fun x : ℝ ↦ c * x) A := by
    rw [cfc_const_mul c (fun x : ℝ ↦ x) A (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hA.isSelfAdjoint]
  rw [hsmul, cfc_comp' Real.log (fun x : ℝ ↦ c * x) A hcont2 hcont1 hA.isSelfAdjoint]

private lemma re_trace_mul_cfc_log_smul {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {M A : Matrix m m 𝕜} (hM : M.PosSemidef) (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    RCLike.re (M * cfc Real.log (c • A)).trace =
      RCLike.re (M * cfc Real.log A).trace + Real.log c * RCLike.re M.trace := by
  have hM_id : M = cfc (fun x : ℝ ↦ x) M := (cfc_id' ℝ M hM.isHermitian.isSelfAdjoint).symm
  have hMtr : RCLike.re M.trace = ∑ i, ∑ j, hM.isHermitian.eigenvalues i *
      ‖⟪hM.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    simpa only [cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint, mul_one,
      cfc_id' ℝ M hM.isHermitian.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hM.isHermitian hA.isHermitian (fun x ↦ x) (fun _ ↦ 1)
  have hL : RCLike.re (M * cfc Real.log (c • A)).trace = ∑ i, ∑ j,
      hM.isHermitian.eigenvalues i * Real.log (c * hA.isHermitian.eigenvalues j) *
        ‖⟪hM.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hprod : M * cfc Real.log (c • A) =
        cfc (fun x : ℝ ↦ x) M * cfc (fun x ↦ Real.log (c * x)) A := by
      rw [← hM_id, cfc_log_smul_eq_cfc_comp hA.isHermitian c]
    rw [hprod, IsHermitian.re_trace_cfc_mul_cfc hM.isHermitian hA.isHermitian]
  have hR : RCLike.re (M * cfc Real.log A).trace = ∑ i, ∑ j,
      hM.isHermitian.eigenvalues i * Real.log (hA.isHermitian.eigenvalues j) *
        ‖⟪hM.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have hprod : M * cfc Real.log A = cfc (fun x : ℝ ↦ x) M * cfc Real.log A := by rw [← hM_id]
    rw [hprod, IsHermitian.re_trace_cfc_mul_cfc hM.isHermitian hA.isHermitian]
  rw [hL, hR, hMtr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : ⟪hM.isHermitian.eigenvectorBasis i, hA.isHermitian.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · by_cases hj : hA.isHermitian.eigenvalues j = 0
    · simp [hM.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hA.isHermitian hker hij hj, hj]
    · rw [Real.log_mul hc.ne' hj]; ring

/-- **Kronecker scalar-identity trace formula**: for positive semidefinite `ρ` on `m × k` and `A`
on `m` with `0 < c` and `ker (A ⊗ₖ (c • 1)) ≤ ker ρ`, the logarithmic trace pairing against
`A ⊗ₖ (c • 1)` splits into the reduced trace pairing on `m` plus `log c · Re Tr ρ`. -/
theorem PosSemidef.re_trace_mul_cfc_log_kronecker_smul_one {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k]
    {ρ : Matrix (m × k) (m × k) 𝕜} (hρ : ρ.PosSemidef) {A : Matrix m m 𝕜} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c)
    (hker : LinearMap.ker (A ⊗ₖ (c • (1 : Matrix k k 𝕜))).mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    RCLike.re (ρ * cfc Real.log (A ⊗ₖ (c • (1 : Matrix k k 𝕜)))).trace =
      RCLike.re (ρ.partialTraceRight * cfc Real.log A).trace +
        Real.log c * RCLike.re ρ.trace := by
  -- Step 1: Transfer the kernel inclusion to `ker A ≤ ker (Tr₂ ρ)` via slice embeddings.
  have hkerA : LinearMap.ker A.mulVecLin ≤ LinearMap.ker ρ.partialTraceRight.mulVecLin := by
    intro v hv
    rw [mem_ker_partialTraceRight_iff hρ]
    intro y
    refine hker ((mem_ker_kronecker_smul_one_iff A hc.ne' (sliceEmbedVec v y)).mpr fun z ↦ ?_)
    by_cases hzy : z = y
    · subst hzy; simpa [sliceEmbedVec] using hv
    · have hz0 : (fun j ↦ sliceEmbedVec v y (j, z)) = 0 := by ext j; simp [sliceEmbedVec, hzy]
      rw [hz0]; exact LinearMap.map_zero _
  -- Step 2: Move `c` to the left tensor factor and pull out `log c`.
  have hkron : A ⊗ₖ (c • (1 : Matrix k k 𝕜)) = (c • A) ⊗ₖ (1 : Matrix k k 𝕜) := by
    rw [kronecker_smul, smul_kronecker]
  rw [hkron, cfc_kronecker_one, ← trace_partialTraceRight (ρ * _),
    partialTraceRight_mul_kronecker_one, ← trace_partialTraceRight ρ]
  exact re_trace_mul_cfc_log_smul hρ.partialTraceRight hA hc hkerA

/-- **Kronecker scalar-identity invariance of relative entropy**: tensoring two positive
semidefinite matrices `A` and `B` with the normalized identity `c • 1` (`c * card k = 1`, `0 < c`)
preserves Umegaki relative entropy. -/
theorem PosSemidef.relativeEntropy_kronecker_smul_one {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype k] [DecidableEq k] [Nonempty k] {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hc_card : c * (Fintype.card k : ℝ) = 1) :
    relativeEntropy (A ⊗ₖ (c • (1 : Matrix k k 𝕜))) (B ⊗ₖ (c • (1 : Matrix k k 𝕜))) =
      relativeEntropy A B := by
  have hker_iff : LinearMap.ker (B ⊗ₖ (c • (1 : Matrix k k 𝕜))).mulVecLin ≤
      LinearMap.ker (A ⊗ₖ (c • (1 : Matrix k k 𝕜))).mulVecLin ↔
      LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    constructor
    · intro h v hv
      obtain ⟨y₀⟩ := ‹Nonempty k›
      have hw : (fun p : m × k ↦ v p.1) ∈
          LinearMap.ker (B ⊗ₖ (c • (1 : Matrix k k 𝕜))).mulVecLin :=
        (mem_ker_kronecker_smul_one_iff B hc.ne' _).mpr fun _ ↦ hv
      exact (mem_ker_kronecker_smul_one_iff A hc.ne' _).mp (h hw) y₀
    · intro h w hw
      exact (mem_ker_kronecker_smul_one_iff A hc.ne' w).mpr fun y ↦
        h ((mem_ker_kronecker_smul_one_iff B hc.ne' w).mp hw y)
  by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · have hkerK := hker_iff.mpr hker
    have hAK_psd : (A ⊗ₖ (c • (1 : Matrix k k 𝕜))).PosSemidef :=
      hA.kronecker (PosSemidef.one.smul hc.le)
    have hptr : (A ⊗ₖ (c • (1 : Matrix k k 𝕜))).partialTraceRight = A := by
      rw [partialTraceRight_kronecker, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul,
        ← RCLike.ofReal_natCast, ← RCLike.ofReal_mul, hc_card, RCLike.ofReal_one, one_smul]
    rw [relativeEntropy_of_ker_le hkerK, relativeEntropy_of_ker_le hker, EReal.coe_eq_coe_iff,
      mul_sub, trace_sub, map_sub, mul_sub, trace_sub, map_sub,
      hAK_psd.re_trace_mul_cfc_log_kronecker_smul_one hA hc le_rfl,
      hAK_psd.re_trace_mul_cfc_log_kronecker_smul_one hB hc hkerK, hptr]
    ring
  · rw [relativeEntropy_of_not_ker_le (mt hker_iff.mp hker), relativeEntropy_of_not_ker_le hker]


/-! ### Section 2: Araki–Lieb Triangle Inequality -/

section ArakiLieb

/-- **Araki–Lieb inequality (right marginal)**: for any bipartite density matrix `ρ` on `m × n`,
`S(Tr₂ ρ) ≤ S(ρ) + S(Tr₁ ρ)`. -/
theorem IsDensityMatrix.vonNeumannEntropy_partialTraceRight_le_add {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.vonNeumannEntropy ≤
      ρ.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy := by
  -- Step 1: Purify `ρ` via `A = √ρ` and reshape it into `B : Matrix m (n × (m × n)) 𝕜`.
  set A : Matrix (m × n) (m × n) 𝕜 := cfc Real.sqrt ρ
  have hA_herm : A.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ρ)
  have hAA : A * A = ρ := cfc_sqrt_mul_self_of_posSemidef hρ.posSemidef
  let B : Matrix m (n × (m × n)) 𝕜 := Matrix.of fun i jp ↦ A (i, jp.1) jp.2
  -- Step 2: Identify `B * Bᴴ` and the partial traces of `Bᴴ * B` with `Tr₂ ρ`, `(Tr₁ ρ)ᵀ`, `ρ`.
  have hBBH : B * Bᴴ = ρ.partialTraceRight := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, partialTraceRight_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    trans (A * A) (i₁, j) (i₂, j)
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hstar : star (A (i₂, j) p) = A p (i₂, j) := by
        simpa [conjTranspose_apply] using congr_fun₂ hA_herm.eq p (i₂, j)
      simp only [B, of_apply, conjTranspose_apply, hstar]
    · rw [hAA]
  have hBHB_right : (Bᴴ * B).partialTraceRight = (ρ.partialTraceLeft)ᵀ := by
    ext j₁ j₂
    rw [partialTraceRight_apply, transpose_apply, partialTraceLeft_apply]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans (A * A) (i, j₂) (i, j₁)
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hstar : star (A (i, j₁) p) = A p (i, j₁) := by
        simpa [conjTranspose_apply] using congr_fun₂ hA_herm.eq p (i, j₁)
      simp only [B, of_apply, conjTranspose_apply, hstar, mul_comm]
    · rw [hAA]
  have hBHB_left : (Bᴴ * B).partialTraceLeft = ρ := by
    ext p₁ p₂
    rw [partialTraceLeft_apply]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hstep : ∑ i : m, ∑ j : n, Bᴴ (j, p₁) i * B i (j, p₂) =
        ∑ i : m, ∑ j : n, A p₁ (i, j) * A (i, j) p₂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hstar : star (A (i, j) p₁) = A p₁ (i, j) := by
        simpa [conjTranspose_apply] using congr_fun₂ hA_herm.eq p₁ (i, j)
      simp only [B, of_apply, conjTranspose_apply, hstar]
    rw [hstep, ← Fintype.sum_prod_type fun q : m × n ↦ A p₁ q * A q p₂,
      ← Matrix.mul_apply, hAA]
  -- Step 3: Combine subadditivity on `Bᴴ * B` with Schmidt duality `S(Bᴴ * B) = S(B * Bᴴ)`.
  have htr_BHB : (Bᴴ * B).trace = 1 := by
    rw [trace_mul_comm, hBBH, trace_partialTraceRight, hρ.trace]
  have hpsd_BHB := posSemidef_conjTranspose_mul_self B
  have hsub := hpsd_BHB.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft htr_BHB
  rw [vonNeumannEntropy_conjTranspose_mul_self B, hBBH, hBHB_right, hBHB_left,
    vonNeumannEntropy_transpose, add_comm] at hsub
  exact hsub

/-- **Araki–Lieb inequality (left marginal)**: for any bipartite density matrix `ρ` on `m × n`,
`S(Tr₁ ρ) ≤ S(ρ) + S(Tr₂ ρ)`. -/
theorem IsDensityMatrix.vonNeumannEntropy_partialTraceLeft_le_add {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.vonNeumannEntropy ≤
      ρ.vonNeumannEntropy + ρ.partialTraceRight.vonNeumannEntropy := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have hρ' : (ρ.submatrix e e).IsDensityMatrix := (isDensityMatrix_submatrix_equiv e).mpr hρ
  have hR : (ρ.submatrix e e).partialTraceRight = ρ.partialTraceLeft := by
    ext i j; simp [partialTraceRight_apply, partialTraceLeft_apply, e]
  have hL : (ρ.submatrix e e).partialTraceLeft = ρ.partialTraceRight := by
    ext i j; simp [partialTraceRight_apply, partialTraceLeft_apply, e]
  simpa only [hR, hL, vonNeumannEntropy_submatrix_equiv e ρ] using
    hρ'.vonNeumannEntropy_partialTraceRight_le_add

/-- **Araki–Lieb triangle inequality**: for any bipartite density matrix `ρ` on `m × n`,
`|S(Tr₂ ρ) - S(Tr₁ ρ)| ≤ S(ρ)`. -/
theorem IsDensityMatrix.abs_vonNeumannEntropy_partialTrace_sub_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| ≤
      ρ.vonNeumannEntropy := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hρ.vonNeumannEntropy_partialTraceRight_le_add],
    by linarith [hρ.vonNeumannEntropy_partialTraceLeft_le_add]⟩

end ArakiLieb

/-! ### Section 3: Quantum Bhattacharyya (Petz Rényi-1/2) Lower Bound -/

/-- **Quantum Bhattacharyya / Petz Rényi-`1/2` bound**: for density matrices `ρ` and `σ`
satisfying the support condition `ker σ ≤ ker ρ`, the Petz `1/2`-affinity `Re Tr(√ρ √σ)` is
strictly positive and `-2 log Re Tr(√ρ √σ) ≤ D(ρ ‖ σ)`. -/
theorem IsDensityMatrix.neg_two_mul_log_re_trace_sqrt_le_relativeEntropy {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 < RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace ∧
      ((-2 * Real.log (RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace) : ℝ) : EReal) ≤
        relativeEntropy ρ σ := by
  -- Step 1: Set up the Nussbaum–Szkoła eigenbasis overlap distribution `w (i, j) = p i * c (i, j)`.
  have hρH := hρ.isHermitian
  have hσH := hσ.isHermitian
  let p : m → ℝ := hρH.eigenvalues
  let q : m → ℝ := hσH.eigenvalues
  let c : m × m → ℝ := fun ij ↦
    ‖⟪hρH.eigenvectorBasis ij.1, hσH.eigenvectorBasis ij.2⟫_𝕜‖ ^ 2
  let w : m × m → ℝ := fun ij ↦ p ij.1 * c ij
  let x : m × m → ℝ := fun ij ↦ Real.sqrt (q ij.2 / p ij.1)
  have hp0 : ∀ i, 0 ≤ p i := hρ.posSemidef.eigenvalues_nonneg
  have hq0 : ∀ j, 0 ≤ q j := hσ.posSemidef.eigenvalues_nonneg
  have hc0 : ∀ ij, 0 ≤ c ij := fun _ ↦ sq_nonneg _
  have hw0 : ∀ ij, 0 ≤ w ij := fun ij ↦ mul_nonneg (hp0 ij.1) (hc0 ij)
  let S : Finset (m × m) := Finset.univ.filter fun ij ↦ 0 < w ij
  have hS_props : ∀ ij ∈ S, 0 < p ij.1 ∧ 0 < q ij.2 ∧ 0 < c ij ∧ 0 < x ij := by
    intro ij hij
    have hw_pos : 0 < p ij.1 * c ij := (Finset.mem_filter.mp hij).2
    have hp_ne : p ij.1 ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
    have hc_ne : c ij ≠ 0 := fun h0 ↦ by simp [h0] at hw_pos
    have hp_pos : 0 < p ij.1 := lt_of_le_of_ne (hp0 ij.1) hp_ne.symm
    have hc_pos : 0 < c ij := lt_of_le_of_ne (hc0 ij) hc_ne.symm
    have hij_ne : ⟪hρH.eigenvectorBasis ij.1, hσH.eigenvectorBasis ij.2⟫_𝕜 ≠ 0 := by
      intro h0; exact hc_ne (by simp [c, h0])
    have hq_ne : q ij.2 ≠ 0 := fun hq_zero ↦
      hp_ne (hρH.eigenvalues_eq_zero_of_inner_ne_zero hσH hker hij_ne hq_zero)
    have hq_pos : 0 < q ij.2 := lt_of_le_of_ne (hq0 ij.2) hq_ne.symm
    exact ⟨hp_pos, hq_pos, hc_pos, Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)⟩
  have hnotS : ∀ ij, ij ∉ S → p ij.1 = 0 ∨ c ij = 0 := by
    intro ij hij
    have hw_le : w ij ≤ 0 := le_of_not_gt fun hpos ↦ hij (Finset.mem_filter.mpr
      ⟨Finset.mem_univ ij, hpos⟩)
    exact mul_eq_zero.mp (le_antisymm hw_le (hw0 ij))
  have hsum_w : ∑ ij ∈ S, w ij = 1 := by
    have hfull : ∑ ij : m × m, w ij = 1 := by
      rw [Fintype.sum_prod_type]
      have hρtr : RCLike.re ρ.trace = ∑ i, ∑ j, p i * c (i, j) := by
        simpa only [cfc_const_one ℝ σ hσH.isSelfAdjoint, mul_one,
          cfc_id' ℝ ρ hρH.isSelfAdjoint] using
          IsHermitian.re_trace_cfc_mul_cfc hρH hσH (fun t ↦ t) (fun _ ↦ 1)
      linarith [hρ.re_trace]
    rw [← hfull]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hij ↦ ?_
    rcases hnotS ij hij with hpz | hcz
    · simp [w, hpz]
    · simp [w, hcz]
  -- Step 2: Express `Re Tr(√ρ √σ)` as `∑ ij ∈ S, w ij * x ij` and prove strict positivity.
  have hF_eq : RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace =
      ∑ ij ∈ S, w ij * x ij := by
    rw [IsHermitian.re_trace_cfc_mul_cfc hρH hσH Real.sqrt Real.sqrt]
    change ∑ i : m, ∑ j : m, Real.sqrt (p i) * Real.sqrt (q j) * c (i, j) = ∑ ij ∈ S, w ij * x ij
    rw [← Fintype.sum_prod_type fun ij : m × m ↦ Real.sqrt (p ij.1) * Real.sqrt (q ij.2) * c ij]
    trans ∑ ij ∈ S, Real.sqrt (p ij.1) * Real.sqrt (q ij.2) * c ij
    · symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hij ↦ ?_
      rcases hnotS ij hij with hpz | hcz
      · simp [hpz]
      · simp [hcz]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      obtain ⟨hp_pos, _, _, _⟩ := hS_props ij hij
      have hsp_ne : Real.sqrt (p ij.1) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      dsimp only [w, x]
      rw [Real.sqrt_div (hq0 ij.2)]
      calc Real.sqrt (p ij.1) * Real.sqrt (q ij.2) * c ij
          = (Real.sqrt (p ij.1) * Real.sqrt (p ij.1)) * c ij *
              (Real.sqrt (q ij.2) / Real.sqrt (p ij.1)) := by field_simp [hsp_ne]
        _ = p ij.1 * c ij * (Real.sqrt (q ij.2) / Real.sqrt (p ij.1)) := by
            rw [Real.mul_self_sqrt (hp0 ij.1)]
  have hS_ne : S.Nonempty := by
    refine Finset.nonempty_of_ne_empty fun hempty ↦ ?_
    rw [hempty, Finset.sum_empty] at hsum_w
    norm_num at hsum_w
  have hF_pos : 0 < RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace := by
    rw [hF_eq]
    exact Finset.sum_pos (fun ij hij ↦
      mul_pos (Finset.mem_filter.mp hij).2 (hS_props ij hij).2.2.2) hS_ne
  refine ⟨hF_pos, ?_⟩
  -- Step 3: Apply Jensen's inequality to `Real.log` on `S` and identify `-2 ∑ w log x = D(ρ ‖ σ)`.
  rw [relativeEntropy_of_ker_le hker, EReal.coe_le_coe_iff]
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun ij hij ↦ (Finset.mem_filter.mp hij).2.le) hsum_w
    (fun ij hij ↦ Set.mem_Ioi.mpr (hS_props ij hij).2.2.2)
  simp only [smul_eq_mul, ← hF_eq] at hjensen
  have hD_eq : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      ∑ ij ∈ S, -2 * (w ij * Real.log (x ij)) := by
    have hD_prod : ρ * (cfc Real.log ρ - cfc Real.log σ) =
        cfc (fun t ↦ t * Real.log t) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
          cfc (fun t : ℝ ↦ t) ρ * cfc Real.log σ := by
      rw [mul_sub, hρH.mul_cfc, cfc_const_one ℝ σ hσH.isSelfAdjoint, mul_one,
        cfc_id' ℝ ρ hρH.isSelfAdjoint]
    rw [hD_prod, trace_sub, map_sub, IsHermitian.re_trace_cfc_mul_cfc hρH hσH,
      IsHermitian.re_trace_cfc_mul_cfc hρH hσH, ← Finset.sum_sub_distrib]
    conv_lhs =>
      arg 2; ext i
      rw [← Finset.sum_sub_distrib]
    change ∑ i : m, ∑ j : m,
        (p i * Real.log (p i) * 1 * c (i, j) - p i * Real.log (q j) * c (i, j)) =
      ∑ ij ∈ S, -2 * (w ij * Real.log (x ij))
    rw [← Fintype.sum_prod_type fun ij : m × m ↦
      p ij.1 * Real.log (p ij.1) * 1 * c ij - p ij.1 * Real.log (q ij.2) * c ij]
    trans ∑ ij ∈ S, (p ij.1 * Real.log (p ij.1) * 1 * c ij -
        p ij.1 * Real.log (q ij.2) * c ij)
    · symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hij ↦ ?_
      rcases hnotS ij hij with hpz | hcz
      · simp [hpz]
      · simp [hcz]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      obtain ⟨hp_pos, hq_pos, _, _⟩ := hS_props ij hij
      dsimp only [w, x]
      rw [Real.log_sqrt (div_pos hq_pos hp_pos).le, Real.log_div hq_pos.ne' hp_pos.ne']
      ring
  rw [hD_eq, ← Finset.mul_sum]
  linarith

/-- **Exponential quantum Bhattacharyya / Petz Rényi-`1/2` bound**: for density matrices `ρ` and
`σ` satisfying `ker σ ≤ ker ρ`, `exp (-D(ρ ‖ σ)) ≤ (Re Tr(√ρ √σ)) ^ 2`. -/
theorem IsDensityMatrix.exp_neg_toReal_relativeEntropy_le_sq_re_trace_sqrt {𝕜 m : Type*}
    [RCLike 𝕜] [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Real.exp (-(relativeEntropy ρ σ).toReal) ≤
      (RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace) ^ 2 := by
  obtain ⟨hF_pos, hbound⟩ := hρ.neg_two_mul_log_re_trace_sqrt_le_relativeEntropy hσ hker
  rw [relativeEntropy_of_ker_le hker, EReal.coe_le_coe_iff] at hbound
  rw [relativeEntropy_of_ker_le hker, EReal.toReal_coe]
  set F := RCLike.re (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace
  have hlog : -(RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace) ≤ Real.log (F ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (pow_pos hF_pos 2))

/-! ### Section 4: Entanglement Sharpness & Non-Positivity Counterexample Benchmarks -/

section Benchmarks

private def bellKetMatrix : Matrix (Fin 2 × Fin 2) Unit ℂ :=
  Matrix.of fun p _ ↦ if p = (0, 0) ∨ p = (1, 1) then 1 else 0

private lemma conjTranspose_mul_self_bellKetMatrix :
    bellKetMatrixᴴ * bellKetMatrix = (2 : ℝ) • (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, conjTranspose_apply,
    bellKetMatrix, of_apply, Matrix.smul_apply, Matrix.one_apply]
  norm_num

/-- **Two-qubit Bell-state benchmark**: on `Fin 2 × Fin 2`, the maximally entangled Bell density
matrix `ρ` and maximally mixed state `σ = 4⁻¹ • 1` achieve `S(ρ) = 0`,
`S(Tr₂ ρ) = S(Tr₁ ρ) = log 2`, saturate the Araki–Lieb inequality with
`|S(Tr₂ ρ) - S(Tr₁ ρ)| = 0 = S(ρ)`, and exhibit strict data-processing contraction
`0 = D(Tr₂ ρ ‖ Tr₂ σ) < D(ρ ‖ σ) = 2 log 2`. -/
theorem exists_bell_state_strict_data_processing_and_araki_lieb_eq :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      ρ.vonNeumannEntropy = 0 ∧
      ρ.partialTraceRight.vonNeumannEntropy = Real.log 2 ∧
      ρ.partialTraceLeft.vonNeumannEntropy = Real.log 2 ∧
      |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| =
        ρ.vonNeumannEntropy ∧
      relativeEntropy ρ.partialTraceRight σ.partialTraceRight < relativeEntropy ρ σ := by
  -- Step 1: Define the Bell density matrix `ρ = 2⁻¹ • P` and maximally mixed state `σ = 4⁻¹ • 1`.
  set P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := bellKetMatrix * bellKetMatrixᴴ
  set ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (2⁻¹ : ℝ) • P
  set σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  have hP_psd : P.PosSemidef := by
    simpa [P] using posSemidef_conjTranspose_mul_self bellKetMatrixᴴ
  have hP_tr : P.trace = 2 := by
    rw [trace_mul_comm, conjTranspose_mul_self_bellKetMatrix]; simp
  have hρ_dens : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨hP_psd.smul (by positivity), ?_⟩
    rw [trace_smul, hP_tr, RCLike.real_smul_eq_coe_mul]; norm_num
  have hσ_dens : σ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  -- Step 2: Compute `S(ρ) = 0`, the marginals `Tr₂ ρ = Tr₁ ρ = Tr₂ σ = 2⁻¹ • 1`, and `D(ρ ‖ σ)`.
  have hS_P : P.vonNeumannEntropy = -2 * Real.log 2 := by
    have hswap : P = (bellKetMatrixᴴ)ᴴ * bellKetMatrixᴴ := by simp [P]
    rw [hswap, vonNeumannEntropy_conjTranspose_mul_self, conjTranspose_conjTranspose,
      conjTranspose_mul_self_bellKetMatrix, isHermitian_one.vonNeumannEntropy_smul]
    simp [Real.negMulLog]
  have hS_ρ : ρ.vonNeumannEntropy = 0 := by
    rw [hP_psd.isHermitian.vonNeumannEntropy_smul, hS_P, hP_tr]
    simp only [Real.negMulLog, Real.log_inv]; norm_num; ring
  let μ2 : Matrix (Fin 2) (Fin 2) ℂ :=
    (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρR : ρ.partialTraceRight = μ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ρ, P, μ2, bellKetMatrix, partialTraceRight_apply, Matrix.mul_apply]
  have hρL : ρ.partialTraceLeft = μ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ρ, P, μ2, bellKetMatrix, partialTraceLeft_apply, Matrix.mul_apply]
  have hσR : σ.partialTraceRight = μ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [σ, μ2, partialTraceRight_apply]
  have hS_μ2 : μ2.vonNeumannEntropy = Real.log 2 := by
    simpa [μ2] using (vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hD_ρσ : relativeEntropy ρ σ = ((2 * Real.log 2 : ℝ) : EReal) := by
    rw [show σ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) by simp [σ],
      hρ_dens.isHermitian.relativeEntropy_smul_one (by norm_num), hS_ρ, hρ_dens.re_trace]
    congr 1
    rw [Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
  refine ⟨ρ, σ, hρ_dens, hσ_dens, hS_ρ, ?_, ?_, ?_, ?_⟩
  · rw [hρR, hS_μ2]
  · rw [hρL, hS_μ2]
  · rw [hρR, hρL, sub_self, abs_zero, hS_ρ]
  · rw [hρR, hσR, relativeEntropy_self, hD_ρσ, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    positivity

/-- **Sharpness of positivity**: there exist a Hermitian unit-trace matrix `M` on `Fin 2 × Fin 2`
that is not positive semidefinite and the positive definite maximally mixed state `σ = 4⁻¹ • 1`
such that both partial-trace monotonicity of relative entropy and the Araki–Lieb inequality fail:
`D(M ‖ σ) < D(Tr₂ M ‖ Tr₂ σ)` and `S(M) < |S(Tr₂ M) - S(Tr₁ M)|`. -/
theorem exists_isHermitian_trace_one_not_partialTrace_mono_and_araki_lieb :
    ∃ M σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M.IsHermitian ∧ M.trace = 1 ∧ ¬M.PosSemidef ∧ σ.IsDensityMatrix ∧
      relativeEntropy M σ < relativeEntropy M.partialTraceRight σ.partialTraceRight ∧
      M.vonNeumannEntropy <
        |M.partialTraceRight.vonNeumannEntropy - M.partialTraceLeft.vonNeumannEntropy| := by
  -- Step 1: Define `M = diag(1, 1, -1, 0)` and verify Hermitian, trace `1`, and `¬M.PosSemidef`.
  let d : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then 1 else if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal fun p ↦ (d p : ℂ)
  let σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  have hM_herm : M.IsHermitian := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [M]
    · simp [M, hpq, Ne.symm hpq]
  have hM_tr : M.trace = 1 := by
    simp [M, d, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hM_not_psd : ¬M.PosSemidef := by
    intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg (Pi.single ((1 : Fin 2), (0 : Fin 2)) (1 : ℂ))
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, M, d,
      diagonal_apply, Pi.star_apply, Pi.single_apply] at hq
    have hre := (Complex.nonneg_iff.mp hq).1
    norm_num at hre
  have hσ_dens : σ.IsDensityMatrix := isDensityMatrix_inv_card_smul_one
  -- Step 2: Evaluate `S(M)`, `Tr₂ M`, `Tr₁ M`, and the reversed relative-entropy inequality.
  have hS_M : M.vonNeumannEntropy = 0 := by
    rw [show M = Matrix.diagonal fun p ↦ (RCLike.ofReal (d p) : ℂ) from rfl,
      vonNeumannEntropy_diagonal d]
    simp [d, Fintype.sum_prod_type, Fin.sum_univ_two, Real.negMulLog]
  let dR : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -1
  have hMR : M.partialTraceRight = Matrix.diagonal fun i ↦ (RCLike.ofReal (dR i) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, d, dR, partialTraceRight_apply, Fin.sum_univ_two]
  let dL : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  have hML : M.partialTraceLeft = Matrix.diagonal fun j ↦ (RCLike.ofReal (dL j) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, d, dL, partialTraceLeft_apply, Fin.sum_univ_two]
  have hS_MR : M.partialTraceRight.vonNeumannEntropy = -2 * Real.log 2 := by
    rw [hMR, vonNeumannEntropy_diagonal dR]
    simp [dR, Fin.sum_univ_two, Real.negMulLog]
  have hS_ML : M.partialTraceLeft.vonNeumannEntropy = 0 := by
    rw [hML, vonNeumannEntropy_diagonal dL]
    simp [dL, Fin.sum_univ_two, Real.negMulLog]
  have hD_Mσ : relativeEntropy M σ = ((2 * Real.log 2 : ℝ) : EReal) := by
    rw [show σ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) by simp [σ],
      hM_herm.relativeEntropy_smul_one (by norm_num), hS_M, hM_tr, RCLike.one_re]
    congr 1
    rw [Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; ring
  have hσR : σ.partialTraceRight = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [σ, partialTraceRight_apply]
  have hMR_herm : M.partialTraceRight.IsHermitian := by
    rw [IsHermitian, ← partialTraceRight_conjTranspose M, hM_herm.eq]
  have hMR_tr : M.partialTraceRight.trace = 1 := by
    rw [trace_partialTraceRight, hM_tr]
  have hD_MR : relativeEntropy M.partialTraceRight σ.partialTraceRight =
      ((3 * Real.log 2 : ℝ) : EReal) := by
    rw [hσR, hMR_herm.relativeEntropy_smul_one (by norm_num), hS_MR, hMR_tr, RCLike.one_re]
    congr 1; rw [Real.log_inv]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M, σ, hM_herm, hM_tr, hM_not_psd, hσ_dens, ?_, ?_⟩
  · rw [hD_Mσ, hD_MR, EReal.coe_lt_coe_iff]; linarith
  · rw [hS_M, hS_MR, hS_ML, sub_zero, abs_of_neg (by linarith)]; linarith

end Benchmarks

end Matrix

end
