/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.RealWeightedGraph
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous-Time Quantum Walks, Mixing Matrices, State Transfer, and Canonical Formulas

Continuous-time quantum walks `Matrix.quantumWalk`, mixing matrices `Matrix.mixingMatrix`,
algebraic/analytic/spectral walk identities, state-transfer and revival predicates (`IsPeriodicAt`,
`IsPeriodic`, `minPeriod`, `HasPerfectStateTransferAt`, `HasPerfectStateTransfer`, `minPSTTime`,
`HasPGSTWith`, `HasPrettyGoodStateTransfer`, `HasProperPGST`, `HasFractionalRevivalWithAt`,
`HasFractionalRevivalAt`, `HasFractionalRevival`, `HasProperFractionalRevivalWithAt`,
`HasProperFractionalRevivalAt`, `HasProperFractionalRevival`,
`HasBalancedFractionalRevivalWithAt`, `HasBalancedFractionalRevivalAt`,
`HasBalancedFractionalRevival`, `HasLocalUniformMixingAt`, `HasLocalUniformMixing`,
`HasGeneralizedFractionalRevivalAt`, `HasProperGeneralizedFractionalRevivalAt`), bridges to
`SimpleGraph` and `RealWeightedGraph` (`AreWalkEquivalent`, `AreWalkEquivalentAt`), canonical
walk formulas for `weightedComplete` and `cocktailPartyGraph`, and concrete `[Nontrivial]`
witnesses.

## Main declarations

- **Walk & mixing**: `Matrix.quantumWalk`, `Matrix.quantumWalk_zero`, `Matrix.quantumWalk_add`,
  `Matrix.quantumWalk_transpose`, `Matrix.quantumWalk_apply_comm`,
  `Matrix.quantumWalk_conjTranspose`, `Matrix.quantumWalk_mul_conjTranspose`,
  `Matrix.quantumWalk_conjTranspose_mul`, `Matrix.sum_norm_sq_quantumWalk_eq_one`,
  `Matrix.norm_quantumWalk_apply_le_one`, `Matrix.quantumWalk_eq_sum_realSpectralProj`,
  `Matrix.quantumWalk_apply_eq_sum_realSpectralProj`,
  `Matrix.quantumWalk_apply_eq_sum_eigenvalueSupport`,
  `Matrix.realSpectralProj_map_mul_quantumWalk`,
  `Matrix.quantumWalk_continuous`, `Matrix.hasDerivAt_quantumWalk`,
  `Matrix.hasDerivAt_quantumWalk_zero`, `Matrix.quantumWalk_mulVec_single_eq_smul_iff`,
  `Matrix.quantumWalk_mulVec_eq_exp_iff_forall`, `Matrix.quantumWalk_reindex_apply`,
  `Matrix.quantumWalk_submatrix_equiv`, `Matrix.mixingMatrix`, `Matrix.mixingMatrix_apply`,
  `Matrix.mixingMatrix_nonneg`, `Matrix.mixingMatrix_isSymm`,
  `Matrix.sum_mixingMatrix_row_eq_one`, `Matrix.sum_mixingMatrix_col_eq_one`.
- **State transfer & revival**: `Matrix.IsPeriodicAt`, `Matrix.IsPeriodic`, `Matrix.minPeriod`,
  `Matrix.isPeriodicAt_iff_norm_eq_one`, `Matrix.isPeriodicAt_iff_exists_mulVec`,
  `Matrix.HasPerfectStateTransferAt`, `Matrix.HasPerfectStateTransfer`, `Matrix.minPSTTime`,
  `Matrix.hasPerfectStateTransferAt_iff_norm_eq_one`,
  `Matrix.hasPerfectStateTransferAt_iff_exists_mulVec`, `Matrix.HasPerfectStateTransferAt.symm`,
  `Matrix.HasPerfectStateTransfer.symm`, `Matrix.HasPerfectStateTransferAt.isPeriodicAt_two_mul`,
  `Matrix.HasPGSTWith`, `Matrix.HasPrettyGoodStateTransfer`, `Matrix.HasProperPGST`,
  `Matrix.hasPrettyGoodStateTransfer_iff_forall_lt_norm`,
  `Matrix.hasPrettyGoodStateTransfer_iff_exists_phase_forall`,
  `Matrix.HasPrettyGoodStateTransfer.symm`,
  `Matrix.HasPerfectStateTransfer.hasPrettyGoodStateTransfer`,
  `Matrix.HasFractionalRevivalWithAt`, `Matrix.HasFractionalRevivalAt`,
  `Matrix.HasFractionalRevival`, `Matrix.HasProperFractionalRevivalWithAt`,
  `Matrix.HasProperFractionalRevivalAt`, `Matrix.HasProperFractionalRevival`,
  `Matrix.HasBalancedFractionalRevivalWithAt`, `Matrix.HasBalancedFractionalRevivalAt`,
  `Matrix.HasBalancedFractionalRevival`, `Matrix.hasFractionalRevivalWithAt_iff_entries`,
  `Matrix.hasFractionalRevivalAt_iff_norm_sq_add`, `Matrix.HasLocalUniformMixingAt`,
  `Matrix.HasLocalUniformMixing`, `Matrix.HasGeneralizedFractionalRevivalAt`,
  `Matrix.HasProperGeneralizedFractionalRevivalAt`,
  `Matrix.hasGeneralizedFractionalRevivalAt_compl_iff`.
- **Bridges, canonical formulas & witnesses**: `SimpleGraph.adjMatrix_quantumWalk`,
  `SimpleGraph.adjMatrix_areStronglyCospectral_iff`, `SimpleGraph.adjMatrix_isPeriodicAt_iff`,
  `SimpleGraph.adjMatrix_hasPerfectStateTransferAt_iff`,
  `SimpleGraph.adjMatrix_hasPrettyGoodStateTransfer_iff`,
  `RealWeightedGraph.Iso.quantumWalk_adjMatrix_apply`,
  `RealWeightedGraph.Iso.quantumWalk_laplacianMatrix_apply`,
  `RealWeightedGraph.Iso.mixingMatrix_adjMatrix_apply`,
  `RealWeightedGraph.Iso.mixingMatrix_laplacianMatrix_apply`,
  `RealWeightedGraph.AreWalkEquivalent`, `RealWeightedGraph.AreWalkEquivalentAt`,
  `RealWeightedGraph.weightedComplete_adjMatrix_quantumWalk`,
  `RealWeightedGraph.norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne`,
  `RealWeightedGraph.cocktailPartyGraph_adjMatrix_quantumWalk`,
  `RealWeightedGraph.hasPerfectStateTransferAt_weightedComplete_two`,
  `RealWeightedGraph.isPeriodicAt_weightedComplete_three`,
  `RealWeightedGraph.not_hasPerfectStateTransfer_weightedComplete_three`,
  `RealWeightedGraph.hasBalancedFractionalRevivalAt_weightedComplete_two`,
  `RealWeightedGraph.hasLocalUniformMixingAt_weightedComplete_two`,
  `RealWeightedGraph.hasPerfectStateTransferAt_cocktailPartyGraph_two`.

## References

* Stephen Kirkland, Hermie Monterde, Sarah Plosker, *Quantum state transfer between twins in
  weighted graphs*, arXiv:2201.02720 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Kronecker Topology

private lemma exp_rat_hasSum_matrix {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
  have hOp : open scoped Matrix.Norms.Operator in
      HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A
  have hEntry (u v : V) :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • A ^ k) u v) (NormedSpace.exp A u v) := by
    open scoped Matrix.Norms.Operator in
    let entryCLM : Matrix V V ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun B ↦ B u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun B ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm B u v)
    open scoped Matrix.Norms.Operator in exact hOp.map entryCLM.toAddMonoidHom entryCLM.continuous
  refine tendsto_pi_nhds.2 fun u ↦ tendsto_pi_nhds.2 fun v ↦ ?_
  have he := hEntry u v; rw [HasSum] at he; simpa only [Matrix.sum_apply] using he

namespace Matrix

/-! ### 1. Continuous-Time Quantum Walk & Mixing Matrix -/

section QuantumWalk
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The continuous-time quantum walk transition matrix `U_M(t) = exp (i t M)` of `M : Matrix V V ℝ`.
-/
noncomputable def quantumWalk (M : Matrix V V ℝ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom)

theorem quantumWalk_def (M : Matrix V V ℝ) (t : ℝ) :
    M.quantumWalk t = NormedSpace.exp ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) := rfl

@[simp, grind =] theorem quantumWalk_zero (M : Matrix V V ℝ) : M.quantumWalk 0 = 1 := by
  simp [quantumWalk_def, NormedSpace.exp_zero]

/-- One-parameter group law: `U_M(s + t) = U_M(s) * U_M(t)`. -/
theorem quantumWalk_add (M : Matrix V V ℝ) (s t : ℝ) :
    M.quantumWalk (s + t) = M.quantumWalk s * M.quantumWalk t := by
  rw [quantumWalk_def, quantumWalk_def, quantumWalk_def, ← Matrix.exp_add_of_commute]
  · congr 1; push_cast; rw [mul_add, add_smul]
  · exact ((Commute.refl _).smul_left _).smul_right _

theorem quantumWalk_transpose_eq (M : Matrix V V ℝ) (t : ℝ) :
    (M.quantumWalk t)ᵀ = Mᵀ.quantumWalk t := by
  rw [quantumWalk_def, quantumWalk_def, ← Matrix.exp_transpose, Matrix.transpose_smul]; rfl

theorem quantumWalk_conjTranspose_eq (M : Matrix V V ℝ) (t : ℝ) :
    (M.quantumWalk t)ᴴ = Mᵀ.quantumWalk (-t) := by
  rw [quantumWalk_def, quantumWalk_def, ← Matrix.exp_conjTranspose]
  congr 1; ext u v; simp [Matrix.conjTranspose_apply]

@[grind =] theorem quantumWalk_transpose {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (M.quantumWalk t)ᵀ = M.quantumWalk t := by rw [quantumWalk_transpose_eq, hM.isSymm]

/-- Entrywise symmetry for real Hermitian `M`: `U_M(t)_{u, v} = U_M(t)_{v, u}`. -/
theorem quantumWalk_apply_comm {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) (u v : V) :
    M.quantumWalk t u v = M.quantumWalk t v u := by
  simpa using congrArg (fun N : Matrix V V ℂ ↦ N v u) (quantumWalk_transpose hM t)

@[grind =] theorem quantumWalk_conjTranspose {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (t : ℝ) : (M.quantumWalk t)ᴴ = M.quantumWalk (-t) := by
  rw [quantumWalk_conjTranspose_eq, hM.isSymm]

/-- Right unitarity for real Hermitian `M`: `U_M(t) * U_M(t)ᴴ = 1`. -/
theorem quantumWalk_mul_conjTranspose {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    M.quantumWalk t * (M.quantumWalk t)ᴴ = 1 := by
  rw [quantumWalk_conjTranspose hM, ← M.quantumWalk_add, add_neg_cancel, M.quantumWalk_zero]

/-- Left unitarity for real Hermitian `M`: `U_M(t)ᴴ * U_M(t) = 1`. -/
theorem quantumWalk_conjTranspose_mul {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (M.quantumWalk t)ᴴ * M.quantumWalk t = 1 := by
  rw [quantumWalk_conjTranspose hM, ← M.quantumWalk_add, neg_add_cancel, M.quantumWalk_zero]

/-- Probability conservation for real Hermitian `M`: `∑ v, ‖U_M(t)_{u, v}‖ ^ 2 = 1`. -/
theorem sum_norm_sq_quantumWalk_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) (u : V) :
    ∑ v : V, ‖M.quantumWalk t u v‖ ^ 2 = 1 := by
  have h := congrArg (fun N : Matrix V V ℂ ↦ (N u u).re) (quantumWalk_mul_conjTranspose hM t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at h
  rw [← h]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Every entry of `M.quantumWalk t` has modulus at most `1` when `M` is Hermitian. -/
theorem norm_quantumWalk_apply_le_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) (u v : V) :
    ‖M.quantumWalk t u v‖ ≤ 1 := by
  have hsq : ‖M.quantumWalk t u v‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_quantumWalk_eq_one hM t u]
    exact Finset.single_le_sum (f := fun w ↦ ‖M.quantumWalk t u w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
  nlinarith [norm_nonneg (M.quantumWalk t u v)]

private lemma map_pow_ofRealHom (M : Matrix V V ℝ) (k : ℕ) :
    (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom := by
  induction k with
  | zero => ext u v; by_cases h : u = v <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]

/-- **Spectral decomposition of the continuous-time quantum walk** for real Hermitian `M`. -/
theorem quantumWalk_eq_sum_realSpectralProj {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    M.quantumWalk t = ∑ θ ∈ M.charpoly.roots.toFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
          (M.realSpectralProj θ).map Complex.ofRealHom := by
  rw [quantumWalk_def, NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) : (k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k =
      ∑ θ ∈ M.charpoly.roots.toFinset, ((k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k) •
        (M.realSpectralProj θ).map Complex.ofRealHom := by
    rw [smul_pow, map_pow_ofRealHom, ← sum_pow_smul_realSpectralProj_eq_pow hM k]; ext u v
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, smul_eq_mul, Finset.mul_sum,
      Rat.smul_def, mul_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; refine (hasSum_sum fun θ _ ↦ ?_).tsum_eq
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * (θ : ℂ)) ^ k)
      (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t : ℂ) * (θ : ℂ))
  exact hexp.smul_const ((M.realSpectralProj θ).map Complex.ofRealHom)

theorem quantumWalk_apply_eq_sum_realSpectralProj {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (t : ℝ) (u v : V) :
    M.quantumWalk t u v = ∑ θ ∈ M.charpoly.roots.toFinset,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (M.realSpectralProj θ u v : ℂ) := by
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    smul_eq_mul] using
    congrArg (fun N : Matrix V V ℂ ↦ N u v) (quantumWalk_eq_sum_realSpectralProj hM t)

theorem quantumWalk_apply_eq_sum_eigenvalueSupport {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (t : ℝ) (u v : V) :
    M.quantumWalk t u v = ∑ θ ∈ M.eigenvalueSupport u,
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (M.realSpectralProj θ u v : ℂ) := by
  rw [quantumWalk_apply_eq_sum_realSpectralProj hM]; symm
  refine Finset.sum_subset (M.eigenvalueSupport_subset_roots u) fun θ _ hnot ↦ ?_
  rw [M.realSpectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left hnot v]; simp

/-- Left multiplication of `M.quantumWalk t` by `E_θ(M)` scales `E_θ(M)` by `exp (i t θ)`. -/
theorem realSpectralProj_map_mul_quantumWalk {M : Matrix V V ℝ} (hM : M.IsHermitian) (θ t : ℝ) :
    (M.realSpectralProj θ).map Complex.ofRealHom * M.quantumWalk t =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
        (M.realSpectralProj θ).map Complex.ofRealHom := by
  rw [quantumWalk_eq_sum_realSpectralProj hM, Matrix.mul_sum]
  by_cases hθ : θ ∈ M.charpoly.roots.toFinset
  · rw [Finset.sum_eq_single θ]
    · rw [Matrix.mul_smul, ← Matrix.map_mul, M.realSpectralProj_mul_self]
    · intro μ _ hne; rw [Matrix.mul_smul, ← Matrix.map_mul,
        realSpectralProj_mul_realSpectralProj_of_ne hM hne.symm,
        Matrix.map_zero _ (map_zero Complex.ofRealHom), smul_zero]
    · intro hnot; exact absurd hθ hnot
  · simp [M.realSpectralProj_eq_zero_of_notMem hθ]

private lemma quantumWalk_eq_exp_smul (M : Matrix V V ℝ) (s : ℝ) :
    M.quantumWalk s = NormedSpace.exp (s • (Complex.I • M.map Complex.ofRealHom)) := by
  rw [quantumWalk_def, ← smul_assoc, Complex.real_smul, mul_comm]

theorem hasDerivAt_quantumWalk_apply (M : Matrix V V ℝ) (t : ℝ) (u v : V) :
    HasDerivAt (fun s : ℝ ↦ M.quantumWalk s u v)
      ((Complex.I • (M.map Complex.ofRealHom * M.quantumWalk t)) u v) t := by
  simp_rw [quantumWalk_eq_exp_smul]
  have hOp : open scoped Matrix.Norms.Operator in
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Complex.I • M.map Complex.ofRealHom)))
        ((Complex.I • M.map Complex.ofRealHom) *
          NormedSpace.exp (t • (Complex.I • M.map Complex.ofRealHom))) t := by
    open scoped Matrix.Norms.Operator in
    exact hasDerivAt_exp_smul_const' (Complex.I • M.map Complex.ofRealHom) t
  have hEntry : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • (Complex.I • M.map Complex.ofRealHom)) u v)
      (((Complex.I • M.map Complex.ofRealHom) *
        NormedSpace.exp (t • (Complex.I • M.map Complex.ofRealHom))) u v) t := by
    open scoped Matrix.Norms.Operator in
    let entryCLM : Matrix V V ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun A ↦ A u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun A ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm A u v)
    exact entryCLM.hasFDerivAt.comp_hasDerivAt t hOp
  refine hEntry.congr_deriv ?_; rw [Matrix.smul_mul, ← quantumWalk_eq_exp_smul]

/-- Matrix-valued derivative of the quantum walk: `U_M'(t) = i M U_M(t)`. -/
theorem hasDerivAt_quantumWalk (M : Matrix V V ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ M.quantumWalk s)
      (Complex.I • (M.map Complex.ofRealHom * M.quantumWalk t)) t := by
  have h1 (u v : V) := hasDerivAt_quantumWalk_apply M t u v
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at h1 ⊢
  refine Asymptotics.isLittleOTVS_pi.2 fun u ↦ Asymptotics.isLittleOTVS_pi.2 fun v ↦ ?_
  simpa only [Matrix.sub_apply, ContinuousLinearMap.toSpanSingleton_apply, Matrix.smul_apply] using
    h1 u v

/-- Generator derivative at `t = 0`: `U_M'(0) = i M`. -/
theorem hasDerivAt_quantumWalk_zero (M : Matrix V V ℝ) :
    HasDerivAt (fun s : ℝ ↦ M.quantumWalk s) (Complex.I • M.map Complex.ofRealHom) 0 := by
  simpa [M.quantumWalk_zero] using M.hasDerivAt_quantumWalk 0

/-- Matrix-valued continuity of `t ↦ M.quantumWalk t`. -/
theorem continuous_quantumWalk (M : Matrix V V ℝ) : Continuous (fun t : ℝ ↦ M.quantumWalk t) :=
  continuous_matrix fun u v ↦
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_quantumWalk_apply M t u v).continuousAt

/-- Every entry `t ↦ M.quantumWalk t u v` is continuous in `t : ℝ`. -/
theorem quantumWalk_continuous (M : Matrix V V ℝ) (u v : V) :
    Continuous (fun t : ℝ ↦ M.quantumWalk t u v) := (M.continuous_quantumWalk).matrix_elem u v

/-- Unitary column criterion for Hermitian `M`: `U_M(t) e_u = γ e_v` iff
`U_M(t)_{u, v} = γ` and `‖γ‖ = 1`. -/
theorem quantumWalk_mulVec_single_eq_smul_iff {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (t : ℝ) (u v : V) (γ : ℂ) :
    M.quantumWalk t *ᵥ Pi.single u 1 = γ • Pi.single v 1 ↔ M.quantumWalk t u v = γ ∧ ‖γ‖ = 1 := by
  constructor
  · intro h
    have huv : M.quantumWalk t u v = γ := by
      simpa [quantumWalk_apply_comm hM t v u] using congrFun h v
    refine ⟨huv, ?_⟩
    have hsum := sum_norm_sq_quantumWalk_eq_one hM t u
    have hcoord (w : V) : M.quantumWalk t u w = (γ • Pi.single v (1 : ℂ)) w := by
      rw [quantumWalk_apply_comm hM t u w]; simpa using congrFun h w
    simp_rw [hcoord] at hsum
    have hnorm_sq : ‖γ‖ ^ 2 = 1 := by
      rw [← hsum, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    nlinarith [norm_nonneg γ]
  · rintro ⟨huv, hγ⟩; funext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, quantumWalk_apply_comm hM t w u]
    by_cases hw : w = v
    · subst hw; simp [huv]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hw, smul_zero]
      have hsplit := Finset.add_sum_erase Finset.univ (fun x ↦ ‖M.quantumWalk t u x‖ ^ 2)
        (Finset.mem_univ v)
      rw [sum_norm_sq_quantumWalk_eq_one hM, huv, hγ, one_pow] at hsplit
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (by linarith : ∑ x ∈ Finset.univ.erase v, ‖M.quantumWalk t u x‖ ^ 2 = 0) w
        (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Eigenvector evolution equivalence: `U_M(t) w = exp (i t θ) w` for all `t : ℝ` iff
`M w = θ w`. -/
theorem quantumWalk_mulVec_eq_exp_iff_forall (M : Matrix V V ℝ) (w : V → ℂ) (θ : ℂ) :
    (∀ t : ℝ, M.quantumWalk t *ᵥ w = Complex.exp (Complex.I * (t : ℂ) * θ) • w) ↔
      M.map Complex.ofRealHom *ᵥ w = θ • w := by
  constructor
  · intro h
    have hL (i : V) : HasDerivAt (fun s : ℝ ↦ (M.quantumWalk s *ᵥ w) i)
        ((Complex.I • (M.map Complex.ofRealHom *ᵥ w)) i) 0 := by
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : V, M.quantumWalk s i j * w j)
          (∑ j : V, (Complex.I • M.map Complex.ofRealHom) i j * w j) 0 :=
        HasDerivAt.fun_sum fun j _ ↦ ((M.hasDerivAt_quantumWalk_apply 0 i j).congr_deriv
          (by simp [M.quantumWalk_zero])).mul_const (w j)
      refine hsum.congr_deriv ?_; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hR (i : V) : HasDerivAt (fun s : ℝ ↦ (Complex.exp (Complex.I * (s : ℂ) * θ) • w) i)
        ((Complex.I • (θ • w)) i) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * θ) (Complex.I * θ) 0 := by
        simpa [mul_assoc, mul_comm] using
          ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I).mul_const θ
      exact (hlin.cexp.mul_const (w i)).congr_deriv (by simp [mul_assoc, mul_left_comm])
    ext i
    have heq : (Complex.I • (M.map Complex.ofRealHom *ᵥ w)) i = (Complex.I • (θ • w)) i :=
      ((hL i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
        (congrFun (h s) i).symm)).unique (hR i)
    simp only [Pi.smul_apply, smul_eq_mul] at heq ⊢; exact mul_left_cancel₀ Complex.I_ne_zero heq
  · intro heig t
    have hpow (k : ℕ) : ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k *ᵥ w =
        (Complex.I * (t : ℂ) * θ) ^ k • w := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, heig,
          smul_smul, smul_smul, pow_succ']; congr 1; ring
    let L : Matrix V V ℂ →+ (V → ℂ) :=
      { toFun := fun N ↦ N *ᵥ w, map_zero' := Matrix.zero_mulVec w,
        map_add' := fun A B ↦ Matrix.add_mulVec A B w }
    have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ •
        ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k) *ᵥ w) (M.quantumWalk t *ᵥ w) := by
      rw [quantumWalk_def]
      exact (exp_rat_hasSum_matrix _).map L (continuous_id.matrix_mulVec continuous_const)
    have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (Complex.I * (t : ℂ) * θ) ^ k)
        (Complex.exp (Complex.I * (t : ℂ) * θ)) := by
      simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
        NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t : ℂ) * θ)
    refine hsum.unique ((hexp.smul_const w).congr_fun fun k ↦ ?_)
    rw [Matrix.smul_mulVec, hpow]; ext i; simp [Rat.smul_def, mul_assoc]
end QuantumWalk

section Reindex
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Reindexing `M.quantumWalk t` along `e : V ≃ W` yields `(M.reindex e e).quantumWalk t`. -/
theorem reindex_quantumWalk (M : Matrix V V ℝ) (e : V ≃ W) (t : ℝ) :
    (M.quantumWalk t).reindex e e = (M.reindex e e).quantumWalk t := by
  have he : ((Complex.I * (t : ℂ)) • (M.reindex e e).map Complex.ofRealHom) =
      ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom).reindex e e := by
    ext a b; simp [Matrix.reindex_apply]
  rw [quantumWalk_def, quantumWalk_def, he]
  let φ : Matrix V V ℂ →+ Matrix W W ℂ :=
    { toFun := Matrix.reindex e e, map_zero' := by ext a b; simp,
      map_add' := fun A B ↦ by ext a b; simp }
  have hmap := (exp_rat_hasSum_matrix ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom)).map φ
    (continuous_id.matrix_reindex _ _)
  refine hmap.unique ((exp_rat_hasSum_matrix _).congr_fun fun k ↦ ?_); dsimp [φ]
  have hpow (A : Matrix V V ℂ) : (A.reindex e e) ^ k = (A ^ k).reindex e e := by
    induction k with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; simp only [Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (A ^ k) A e.symm e.symm e.symm
  change ((k.factorial : ℚ)⁻¹ • ((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom) ^ k).reindex e e =
    (k.factorial : ℚ)⁻¹ • (((Complex.I * (t : ℂ)) • M.map Complex.ofRealHom).reindex e e) ^ k
  rw [hpow]; ext a b; simp [Matrix.reindex_apply, Rat.smul_def]

theorem quantumWalk_reindex_apply (M : Matrix V V ℝ) (e : V ≃ W) (t : ℝ) (u v : V) :
    (M.reindex e e).quantumWalk t (e u) (e v) = M.quantumWalk t u v := by
  rw [← reindex_quantumWalk]; simp [Matrix.reindex_apply]

@[simp, grind =] theorem quantumWalk_submatrix_equiv (M : Matrix V V ℝ) (f : W ≃ V) (t : ℝ)
    (x y : W) : (M.submatrix f f).quantumWalk t x y = M.quantumWalk t (f x) (f y) := by
  simpa [Matrix.reindex_apply] using quantumWalk_reindex_apply M f.symm t (f x) (f y)
end Reindex

section MixingMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **mixing matrix** `U_M(t) ∘ U_M(-t)` of `M : Matrix V V ℝ` at time `t : ℝ`. -/
noncomputable def mixingMatrix (M : Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ‖M.quantumWalk t u v‖ ^ 2

theorem mixingMatrix_def (M : Matrix V V ℝ) (t : ℝ) :
    M.mixingMatrix t = Matrix.of fun u v ↦ ‖M.quantumWalk t u v‖ ^ 2 := rfl

@[simp, grind =] theorem mixingMatrix_apply (M : Matrix V V ℝ) (t : ℝ) (u v : V) :
    M.mixingMatrix t u v = ‖M.quantumWalk t u v‖ ^ 2 := rfl

@[simp, grind =] theorem mixingMatrix_zero (M : Matrix V V ℝ) : M.mixingMatrix 0 = 1 := by
  ext u v; by_cases h : u = v <;> [subst h; skip] <;> simp [Matrix.one_apply_ne, *]

/-- Every entry of `M.mixingMatrix t` is nonnegative. -/
theorem mixingMatrix_nonneg (M : Matrix V V ℝ) (t : ℝ) (u v : V) :
    0 ≤ M.mixingMatrix t u v := sq_nonneg _

/-- For real Hermitian `M`, `M.mixingMatrix t` is symmetric. -/
theorem mixingMatrix_isSymm {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (M.mixingMatrix t).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, mixingMatrix_apply, quantumWalk_apply_comm hM t v u]

@[grind =] theorem mixingMatrix_transpose {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (M.mixingMatrix t)ᵀ = M.mixingMatrix t := mixingMatrix_isSymm hM t

/-- Every row of `M.mixingMatrix t` sums to `1` when `M` is Hermitian. -/
theorem sum_mixingMatrix_row_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) (u : V) :
    ∑ v : V, M.mixingMatrix t u v = 1 := sum_norm_sq_quantumWalk_eq_one hM t u

/-- Every column of `M.mixingMatrix t` sums to `1` when `M` is Hermitian. -/
theorem sum_mixingMatrix_col_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (t : ℝ) (v : V) :
    ∑ u : V, M.mixingMatrix t u v = 1 := by
  simp_rw [mixingMatrix_apply, quantumWalk_apply_comm hM t _ v]
  exact sum_norm_sq_quantumWalk_eq_one hM t v

theorem mixingMatrix_reindex_apply {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix V V ℝ) (e : V ≃ W) (t : ℝ) (u v : V) :
    (M.reindex e e).mixingMatrix t (e u) (e v) = M.mixingMatrix t u v := by
  simp only [mixingMatrix_apply, quantumWalk_reindex_apply]

@[grind =] theorem mixingMatrix_submatrix_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix V V ℝ) (f : W ≃ V) (t : ℝ) (x y : W) :
    (M.submatrix f f).mixingMatrix t x y = M.mixingMatrix t (f x) (f y) := by simp
end MixingMatrix

/-! ### 2. Walk Concepts: Periodicity, PST, PGST, Fractional Revival, and Uniform Mixing -/

section WalkConceptDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)

/-- `M` is **periodic at `u` with period `τ > 0`** if `U_M(τ) e_u = γ e_u` for a unit `γ`. -/
def IsPeriodicAt (u : V) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1

theorem isPeriodicAt_def (u : V) (τ : ℝ) : M.IsPeriodicAt u τ ↔
    0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1 := Iff.rfl

/-- Vertex `u` is **periodic** with respect to `M` if it is periodic at some `τ > 0`. -/
def IsPeriodic (u : V) : Prop := ∃ τ : ℝ, M.IsPeriodicAt u τ

theorem isPeriodic_def (u : V) : M.IsPeriodic u ↔ ∃ τ : ℝ, M.IsPeriodicAt u τ := Iff.rfl

/-- The **minimum period** `ρ_M(u)` of `u` (totalized to `0` when the period set is empty). -/
noncomputable def minPeriod (u : V) : ℝ := sInf {τ : ℝ | M.IsPeriodicAt u τ}

theorem minPeriod_def (u : V) : M.minPeriod u = sInf {τ : ℝ | M.IsPeriodicAt u τ} := rfl

/-- `M` exhibits **perfect state transfer (PST)** from `u` to `v` at `τ > 0`. -/
def HasPerfectStateTransferAt (u v : V) (τ : ℝ) : Prop :=
  u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1

theorem hasPerfectStateTransferAt_def (u v : V) (τ : ℝ) : M.HasPerfectStateTransferAt u v τ ↔
    u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1 :=
  Iff.rfl

/-- `M` exhibits **perfect state transfer (PST)** between `u` and `v` at some `τ > 0`. -/
def HasPerfectStateTransfer (u v : V) : Prop := ∃ τ : ℝ, M.HasPerfectStateTransferAt u v τ

theorem hasPerfectStateTransfer_def (u v : V) :
    M.HasPerfectStateTransfer u v ↔ ∃ τ : ℝ, M.HasPerfectStateTransferAt u v τ := Iff.rfl

/-- The **minimum PST time** `τ_M(u, v)` between `u` and `v` (totalized to `0` if absent). -/
noncomputable def minPSTTime (u v : V) : ℝ := sInf {τ : ℝ | M.HasPerfectStateTransferAt u v τ}

theorem minPSTTime_def (u v : V) :
    M.minPSTTime u v = sInf {τ : ℝ | M.HasPerfectStateTransferAt u v τ} := rfl

/-- `M` exhibits **pretty good state transfer (PGST)** between `u` and `v` with phase `γ` along
sequence `t : ℕ → ℝ`. -/
def HasPGSTWith (u v : V) (γ : ℂ) (t : ℕ → ℝ) : Prop :=
  u ≠ v ∧ ‖γ‖ = 1 ∧ Filter.Tendsto (fun n ↦ M.quantumWalk (t n) u v) Filter.atTop (𝓝 γ)

theorem hasPGSTWith_def (u v : V) (γ : ℂ) (t : ℕ → ℝ) : M.HasPGSTWith u v γ t ↔
    u ≠ v ∧ ‖γ‖ = 1 ∧ Filter.Tendsto (fun n ↦ M.quantumWalk (t n) u v) Filter.atTop (𝓝 γ) :=
  Iff.rfl

/-- `M` exhibits **pretty good state transfer (PGST)** between `u` and `v`. -/
def HasPrettyGoodStateTransfer (u v : V) : Prop := ∃ γ : ℂ, ∃ t : ℕ → ℝ, M.HasPGSTWith u v γ t

theorem hasPrettyGoodStateTransfer_def (u v : V) :
    M.HasPrettyGoodStateTransfer u v ↔ ∃ γ : ℂ, ∃ t : ℕ → ℝ, M.HasPGSTWith u v γ t := Iff.rfl

/-- `M` exhibits **proper PGST** between `u` and `v` if PGST occurs and `u` is not periodic. -/
def HasProperPGST (u v : V) : Prop := M.HasPrettyGoodStateTransfer u v ∧ ¬ M.IsPeriodic u

theorem hasProperPGST_def (u v : V) :
    M.HasProperPGST u v ↔ M.HasPrettyGoodStateTransfer u v ∧ ¬ M.IsPeriodic u := Iff.rfl

/-- `M` exhibits **`(α, β)`-fractional revival (FR)** from `u` to `v` at `τ > 0`. -/
def HasFractionalRevivalWithAt (u v : V) (α β : ℂ) (τ : ℝ) : Prop :=
  u ≠ v ∧ 0 < τ ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
    M.quantumWalk τ *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1

theorem hasFractionalRevivalWithAt_def (u v : V) (α β : ℂ) (τ : ℝ) :
    M.HasFractionalRevivalWithAt u v α β τ ↔ u ≠ v ∧ 0 < τ ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      M.quantumWalk τ *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1 := Iff.rfl

/-- `M` exhibits **fractional revival** from `u` to `v` at `τ > 0` for some `(α, β)`. -/
def HasFractionalRevivalAt (u v : V) (τ : ℝ) : Prop :=
  ∃ α β : ℂ, M.HasFractionalRevivalWithAt u v α β τ

theorem hasFractionalRevivalAt_def (u v : V) (τ : ℝ) :
    M.HasFractionalRevivalAt u v τ ↔ ∃ α β : ℂ, M.HasFractionalRevivalWithAt u v α β τ := Iff.rfl

/-- `M` exhibits **fractional revival** from `u` to `v` at some `τ > 0`. -/
def HasFractionalRevival (u v : V) : Prop := ∃ τ : ℝ, M.HasFractionalRevivalAt u v τ

theorem hasFractionalRevival_def (u v : V) :
    M.HasFractionalRevival u v ↔ ∃ τ : ℝ, M.HasFractionalRevivalAt u v τ := Iff.rfl

/-- Proper `(α, β)`-fractional revival from `u` to `v` at `τ > 0` (`β ≠ 0`). -/
def HasProperFractionalRevivalWithAt (u v : V) (α β : ℂ) (τ : ℝ) : Prop :=
  M.HasFractionalRevivalWithAt u v α β τ ∧ β ≠ 0

theorem hasProperFractionalRevivalWithAt_def (u v : V) (α β : ℂ) (τ : ℝ) :
    M.HasProperFractionalRevivalWithAt u v α β τ ↔
      M.HasFractionalRevivalWithAt u v α β τ ∧ β ≠ 0 := Iff.rfl

/-- Proper fractional revival from `u` to `v` at `τ > 0`. -/
def HasProperFractionalRevivalAt (u v : V) (τ : ℝ) : Prop :=
  ∃ α β : ℂ, M.HasProperFractionalRevivalWithAt u v α β τ

theorem hasProperFractionalRevivalAt_def (u v : V) (τ : ℝ) :
    M.HasProperFractionalRevivalAt u v τ ↔
      ∃ α β : ℂ, M.HasProperFractionalRevivalWithAt u v α β τ := Iff.rfl

/-- Proper fractional revival from `u` to `v` at some `τ > 0`. -/
def HasProperFractionalRevival (u v : V) : Prop := ∃ τ : ℝ, M.HasProperFractionalRevivalAt u v τ

theorem hasProperFractionalRevival_def (u v : V) :
    M.HasProperFractionalRevival u v ↔ ∃ τ : ℝ, M.HasProperFractionalRevivalAt u v τ := Iff.rfl

/-- Balanced `(α, β)`-fractional revival from `u` to `v` at `τ > 0` (`‖α‖ = ‖β‖`). -/
def HasBalancedFractionalRevivalWithAt (u v : V) (α β : ℂ) (τ : ℝ) : Prop :=
  M.HasFractionalRevivalWithAt u v α β τ ∧ ‖α‖ = ‖β‖

theorem hasBalancedFractionalRevivalWithAt_def (u v : V) (α β : ℂ) (τ : ℝ) :
    M.HasBalancedFractionalRevivalWithAt u v α β τ ↔
      M.HasFractionalRevivalWithAt u v α β τ ∧ ‖α‖ = ‖β‖ := Iff.rfl

/-- Balanced fractional revival from `u` to `v` at `τ > 0`. -/
def HasBalancedFractionalRevivalAt (u v : V) (τ : ℝ) : Prop :=
  ∃ α β : ℂ, M.HasBalancedFractionalRevivalWithAt u v α β τ

theorem hasBalancedFractionalRevivalAt_def (u v : V) (τ : ℝ) :
    M.HasBalancedFractionalRevivalAt u v τ ↔
      ∃ α β : ℂ, M.HasBalancedFractionalRevivalWithAt u v α β τ := Iff.rfl

/-- Balanced fractional revival from `u` to `v` at some `τ > 0`. -/
def HasBalancedFractionalRevival (u v : V) : Prop :=
  ∃ τ : ℝ, M.HasBalancedFractionalRevivalAt u v τ

theorem hasBalancedFractionalRevival_def (u v : V) :
    M.HasBalancedFractionalRevival u v ↔ ∃ τ : ℝ, M.HasBalancedFractionalRevivalAt u v τ :=
  Iff.rfl

/-- **Local uniform mixing** occurs at `u` at `τ > 0` if `‖U_M(τ)_{w, u}‖ = |V|^{-1/2}`. -/
def HasLocalUniformMixingAt (u : V) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ w : V, ‖M.quantumWalk τ w u‖ = 1 / Real.sqrt (Fintype.card V)

theorem hasLocalUniformMixingAt_def (u : V) (τ : ℝ) : M.HasLocalUniformMixingAt u τ ↔
    0 < τ ∧ ∀ w : V, ‖M.quantumWalk τ w u‖ = 1 / Real.sqrt (Fintype.card V) := Iff.rfl

/-- Local uniform mixing occurs at `u` if it occurs at some `τ > 0`. -/
def HasLocalUniformMixing (u : V) : Prop := ∃ τ : ℝ, M.HasLocalUniformMixingAt u τ

theorem hasLocalUniformMixing_def (u : V) :
    M.HasLocalUniformMixing u ↔ ∃ τ : ℝ, M.HasLocalUniformMixingAt u τ := Iff.rfl

/-- **Generalized fractional revival** on `∅ ≠ S ⊂neq V` at `τ > 0`. -/
def HasGeneralizedFractionalRevivalAt (S : Finset V) (τ : ℝ) : Prop :=
  0 < τ ∧ S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ x ∈ S, ∀ y ∉ S, M.quantumWalk τ x y = 0

theorem hasGeneralizedFractionalRevivalAt_def (S : Finset V) (τ : ℝ) :
    M.HasGeneralizedFractionalRevivalAt S τ ↔
      0 < τ ∧ S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ x ∈ S, ∀ y ∉ S, M.quantumWalk τ x y = 0 := Iff.rfl

/-- **Proper generalized fractional revival** on `S` at `τ > 0`. -/
def HasProperGeneralizedFractionalRevivalAt (S : Finset V) (τ : ℝ) : Prop :=
  M.HasGeneralizedFractionalRevivalAt S τ ∧ ∀ x ∈ S, ∀ y ∈ S, M.quantumWalk τ x y ≠ 0

theorem hasProperGeneralizedFractionalRevivalAt_def (S : Finset V) (τ : ℝ) :
    M.HasProperGeneralizedFractionalRevivalAt S τ ↔
      M.HasGeneralizedFractionalRevivalAt S τ ∧ ∀ x ∈ S, ∀ y ∈ S, M.quantumWalk τ x y ≠ 0 :=
  Iff.rfl
end WalkConceptDefs

section WalkConceptProperties
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M.minPeriod u` is always nonnegative. -/
theorem minPeriod_nonneg (M : Matrix V V ℝ) (u : V) : 0 ≤ M.minPeriod u :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- `M.minPeriod u` is at most any period `τ` of `u`. -/
theorem minPeriod_le_of_isPeriodicAt {M : Matrix V V ℝ} {u : V} {τ : ℝ}
    (h : M.IsPeriodicAt u τ) : M.minPeriod u ≤ τ := csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ h

/-- When `u` is not periodic, `M.minPeriod u = 0`. -/
theorem minPeriod_eq_zero_of_not_isPeriodic {M : Matrix V V ℝ} {u : V} (h : ¬ M.IsPeriodic u) :
    M.minPeriod u = 0 := by
  rw [minPeriod_def]
  have he : {τ : ℝ | M.IsPeriodicAt u τ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun τ hτ ↦ h ⟨τ, hτ⟩
  rw [he, Real.sInf_empty]

theorem isPeriodicAt_iff_norm_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) (τ : ℝ) :
    M.IsPeriodicAt u τ ↔ 0 < τ ∧ ‖M.quantumWalk τ u u‖ = 1 := by
  rw [isPeriodicAt_def]; refine and_congr_right fun _ ↦ ⟨?_, fun hnorm ↦ ?_⟩
  · rintro ⟨γ, hγ, hmul⟩; rw [((quantumWalk_mulVec_single_eq_smul_iff hM τ u u γ).mp hmul).1, hγ]
  · exact ⟨M.quantumWalk τ u u, hnorm,
      (quantumWalk_mulVec_single_eq_smul_iff hM τ u u _).mpr ⟨rfl, hnorm⟩⟩

theorem isPeriodicAt_iff_exists_mulVec {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) (τ : ℝ) :
    M.IsPeriodicAt u τ ↔
      0 < τ ∧ ∃ γ : ℂ, M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single u 1 := by
  rw [isPeriodicAt_def]; refine and_congr_right fun _ ↦ ⟨fun ⟨γ, _, hmul⟩ ↦ ⟨γ, hmul⟩,
    fun ⟨γ, hmul⟩ ↦ ⟨γ, ((quantumWalk_mulVec_single_eq_smul_iff hM τ u u γ).mp hmul).2, hmul⟩⟩

/-- Minimum period expressed via `‖U_M(τ)_{u, u}‖ = 1` for Hermitian `M`. -/
theorem minPeriod_eq_sInf_norm {M : Matrix V V ℝ} (hM : M.IsHermitian) (u : V) :
    M.minPeriod u = sInf {τ : ℝ | 0 < τ ∧ ‖M.quantumWalk τ u u‖ = 1} := by
  rw [minPeriod_def]; exact congrArg sInf (Set.ext fun τ ↦ isPeriodicAt_iff_norm_eq_one hM u τ)

/-- `M.minPSTTime u v` is always nonnegative. -/
theorem minPSTTime_nonneg (M : Matrix V V ℝ) (u v : V) : 0 ≤ M.minPSTTime u v :=
  Real.sInf_nonneg fun _ h ↦ h.2.1.le

/-- `M.minPSTTime u v` is at most any PST time `τ` between `u` and `v`. -/
theorem minPSTTime_le_of_hasPerfectStateTransferAt {M : Matrix V V ℝ} {u v : V} {τ : ℝ}
    (h : M.HasPerfectStateTransferAt u v τ) : M.minPSTTime u v ≤ τ :=
  csInf_le ⟨0, fun _ hx ↦ hx.2.1.le⟩ h

/-- When PST does not occur, `M.minPSTTime u v = 0`. -/
theorem minPSTTime_eq_zero_of_not_hasPerfectStateTransfer {M : Matrix V V ℝ} {u v : V}
    (h : ¬ M.HasPerfectStateTransfer u v) : M.minPSTTime u v = 0 := by
  rw [minPSTTime_def]
  have he : {τ : ℝ | M.HasPerfectStateTransferAt u v τ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun τ hτ ↦ h ⟨τ, hτ⟩
  rw [he, Real.sInf_empty]

theorem hasPerfectStateTransferAt_iff_norm_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V) (τ : ℝ) :
    M.HasPerfectStateTransferAt u v τ ↔ u ≠ v ∧ 0 < τ ∧ ‖M.quantumWalk τ u v‖ = 1 := by
  rw [hasPerfectStateTransferAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun hnorm ↦ ?_⟩
  · rintro ⟨γ, hγ, hmul⟩; rw [((quantumWalk_mulVec_single_eq_smul_iff hM τ u v γ).mp hmul).1, hγ]
  · exact ⟨M.quantumWalk τ u v, hnorm,
      (quantumWalk_mulVec_single_eq_smul_iff hM τ u v _).mpr ⟨rfl, hnorm⟩⟩

theorem hasPerfectStateTransferAt_iff_exists_mulVec {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V) (τ : ℝ) :
    M.HasPerfectStateTransferAt u v τ ↔
      u ≠ v ∧ 0 < τ ∧ ∃ γ : ℂ, M.quantumWalk τ *ᵥ Pi.single u 1 = γ • Pi.single v 1 := by
  rw [hasPerfectStateTransferAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨γ, _, hmul⟩ ↦ ⟨γ, hmul⟩, fun ⟨γ, hmul⟩ ↦
      ⟨γ, ((quantumWalk_mulVec_single_eq_smul_iff hM τ u v γ).mp hmul).2, hmul⟩⟩

/-- Minimum PST time expressed via `‖U_M(τ)_{u, v}‖ = 1` when `u ≠ v` and `M` is Hermitian. -/
theorem minPSTTime_eq_sInf_norm {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V} (huv : u ≠ v) :
    M.minPSTTime u v = sInf {τ : ℝ | 0 < τ ∧ ‖M.quantumWalk τ u v‖ = 1} := by
  rw [minPSTTime_def]; refine congrArg sInf (Set.ext fun τ ↦ ?_)
  change M.HasPerfectStateTransferAt u v τ ↔ 0 < τ ∧ ‖M.quantumWalk τ u v‖ = 1
  rw [hasPerfectStateTransferAt_iff_norm_eq_one hM, and_iff_right huv]

/-- PST at time `τ` is symmetric in `u` and `v` for real Hermitian `M`. -/
theorem HasPerfectStateTransferAt.symm {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V} {τ : ℝ}
    (h : M.HasPerfectStateTransferAt u v τ) : M.HasPerfectStateTransferAt v u τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one hM] at h ⊢
  exact ⟨h.1.symm, h.2.1, by rw [quantumWalk_apply_comm hM τ v u]; exact h.2.2⟩

/-- PST is symmetric in `u` and `v` for real Hermitian `M`. -/
theorem HasPerfectStateTransfer.symm {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (h : M.HasPerfectStateTransfer u v) : M.HasPerfectStateTransfer v u :=
  h.imp fun _ hτ ↦ hτ.symm hM

/-- Minimum PST time is symmetric in `u` and `v` for real Hermitian `M`. -/
theorem minPSTTime_comm {M : Matrix V V ℝ} (hM : M.IsHermitian) (u v : V) :
    M.minPSTTime u v = M.minPSTTime v u := by
  rw [minPSTTime_def, minPSTTime_def]
  exact congrArg sInf (Set.ext fun τ ↦ ⟨fun h ↦ h.symm hM, fun h ↦ h.symm hM⟩)

/-- PST between `u` and `v` at time `τ` implies periodicity at `u` with period `2 * τ`. -/
theorem HasPerfectStateTransferAt.isPeriodicAt_two_mul {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} {τ : ℝ} (h : M.HasPerfectStateTransferAt u v τ) : M.IsPeriodicAt u (2 * τ) := by
  obtain ⟨_, hτ, γ, hγ, hmul_u⟩ := h
  have hmul_v : M.quantumWalk τ *ᵥ Pi.single v 1 = γ • Pi.single u 1 :=
    (quantumWalk_mulVec_single_eq_smul_iff hM τ v u γ).mpr
      ⟨by rw [quantumWalk_apply_comm hM τ v u]; exact
        ((quantumWalk_mulVec_single_eq_smul_iff hM τ u v γ).mp hmul_u).1, hγ⟩
  refine ⟨by linarith, γ ^ 2, by rw [norm_pow, hγ, one_pow], ?_⟩
  rw [two_mul, M.quantumWalk_add, ← Matrix.mulVec_mulVec, hmul_u, Matrix.mulVec_smul, hmul_v,
    smul_smul, sq]

theorem HasPGSTWith.symm {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V} {γ : ℂ}
    {t : ℕ → ℝ} (h : M.HasPGSTWith u v γ t) : M.HasPGSTWith v u γ t :=
  ⟨h.1.symm, h.2.1, by simpa only [quantumWalk_apply_comm hM _ v u] using h.2.2⟩

/-- `HasPrettyGoodStateTransfer` is symmetric in `u` and `v` for real Hermitian `M`. -/
theorem HasPrettyGoodStateTransfer.symm {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    (h : M.HasPrettyGoodStateTransfer u v) : M.HasPrettyGoodStateTransfer v u :=
  let ⟨γ, t, hpgst⟩ := h; ⟨γ, t, hpgst.symm hM⟩

theorem HasPerfectStateTransferAt.hasPGSTWith {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V}
    {τ : ℝ} (h : M.HasPerfectStateTransferAt u v τ) :
    ∃ γ : ℂ, M.HasPGSTWith u v γ (fun _ ↦ τ) := by
  obtain ⟨hne, _, γ, hγ, hmul⟩ := h
  exact ⟨γ, hne, hγ, by simp [((quantumWalk_mulVec_single_eq_smul_iff hM τ u v γ).mp hmul).1]⟩

/-- PST implies PGST for real Hermitian `M`. -/
theorem HasPerfectStateTransfer.hasPrettyGoodStateTransfer {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {u v : V} (h : M.HasPerfectStateTransfer u v) : M.HasPrettyGoodStateTransfer u v :=
  let ⟨τ, hτ⟩ := h; let ⟨γ, hγ⟩ := hτ.hasPGSTWith hM; ⟨γ, fun _ ↦ τ, hγ⟩

/-- Epsilon-fidelity characterization of PGST for real Hermitian `M`. -/
theorem hasPrettyGoodStateTransfer_iff_forall_lt_norm {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V) :
    M.HasPrettyGoodStateTransfer u v ↔
      u ≠ v ∧ ∀ ε > 0, ∃ t : ℝ, 1 - ε < ‖M.quantumWalk t u v‖ := by
  constructor
  · rintro ⟨γ, t, hne, hγ, htend⟩; refine ⟨hne, fun ε hε ↦ ?_⟩
    have hnorm : Filter.Tendsto (fun n ↦ ‖M.quantumWalk (t n) u v‖) Filter.atTop (𝓝 1) := by
      simpa [hγ] using htend.norm
    obtain ⟨n, hn⟩ := (hnorm.eventually (Ioi_mem_nhds (by linarith : (1 - ε : ℝ) < 1))).exists
    exact ⟨t n, hn⟩
  · rintro ⟨hne, hε⟩; choose t ht using fun n : ℕ ↦ hε (1 / ((n : ℝ) + 1)) (by positivity)
    have hmem : ∀ n : ℕ, M.quantumWalk (t n) u v ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_quantumWalk_apply_le_one hM (t n) u v
    obtain ⟨γ, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
    have hle : Filter.Tendsto (fun n ↦ 1 - 1 / ((φ n : ℝ) + 1)) Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    exact ⟨γ, t ∘ φ, hne, le_antisymm
      (le_of_tendsto' hφ_tend.norm fun n ↦ norm_quantumWalk_apply_le_one hM (t (φ n)) u v)
      (le_of_tendsto_of_tendsto' hle hφ_tend.norm fun n ↦ le_of_lt (ht (φ n))), hφ_tend⟩

/-- Phase-explicit epsilon characterization of PGST. -/
theorem hasPrettyGoodStateTransfer_iff_exists_phase_forall (M : Matrix V V ℝ) (u v : V) :
    M.HasPrettyGoodStateTransfer u v ↔
      u ≠ v ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ ε > 0, ∃ t : ℝ, ‖M.quantumWalk t u v - γ‖ < ε := by
  constructor
  · rintro ⟨γ, t, hne, hγ, htend⟩; refine ⟨hne, γ, hγ, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    exact ⟨t N, by simpa [Complex.dist_eq] using hN N le_rfl⟩
  · rintro ⟨hne, γ, hγ, hε⟩
    choose t ht using fun n : ℕ ↦ hε (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨γ, t, hne, hγ, Metric.tendsto_atTop.mpr fun ε hε_pos ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos; refine ⟨N, fun n hn ↦ ?_⟩
    have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    rw [Complex.dist_eq]; exact ((ht n).trans_le hstep).trans hN

/-- Entrywise characterization of `(α, β)`-fractional revival for real Hermitian `M`. -/
theorem hasFractionalRevivalWithAt_iff_entries {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V) (α β : ℂ) (τ : ℝ) :
    M.HasFractionalRevivalWithAt u v α β τ ↔
      u ≠ v ∧ 0 < τ ∧ M.quantumWalk τ u u = α ∧ M.quantumWalk τ u v = β ∧
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  rw [hasFractionalRevivalWithAt_def]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hnorm, hvec⟩
    exact ⟨by simpa [Matrix.mulVec_single_one, huv] using congrFun hvec u,
      by simpa [Matrix.mulVec_single_one, huv.symm, quantumWalk_apply_comm hM τ v u] using
        congrFun hvec v, hnorm⟩
  · rintro ⟨hu, hv, hnorm⟩; refine ⟨hnorm, funext fun w ↦ ?_⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, quantumWalk_apply_comm hM τ w u]
    by_cases hwu : w = u
    · subst hwu; simp [hu, huv]
    · by_cases hwv : w = v
      · subst hwv; simp [hv, huv.symm]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hwu,
          Pi.single_eq_of_ne hwv, smul_zero, add_zero]
        have hsum := sum_norm_sq_quantumWalk_eq_one hM τ u
        have hsub : ∑ x ∈ ({u, v} : Finset V), ‖M.quantumWalk τ u x‖ ^ 2 = 1 := by
          rw [Finset.sum_pair huv, hu, hv, hnorm]
        have hrest : ∑ x ∈ Finset.univ \ ({u, v} : Finset V), ‖M.quantumWalk τ u x‖ ^ 2 = 0 := by
          linarith [Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset V))
            (f := fun x ↦ ‖M.quantumWalk τ u x‖ ^ 2)]
        have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest w
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu, hwv]⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)

/-- Squared-modulus characterization of fractional revival at `τ` for real Hermitian `M`. -/
theorem hasFractionalRevivalAt_iff_norm_sq_add {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (u v : V) (τ : ℝ) :
    M.HasFractionalRevivalAt u v τ ↔
      u ≠ v ∧ 0 < τ ∧ ‖M.quantumWalk τ u u‖ ^ 2 + ‖M.quantumWalk τ u v‖ ^ 2 = 1 := by
  rw [hasFractionalRevivalAt_def]; constructor
  · rintro ⟨α, β, h⟩
    obtain ⟨huv, hτ, hu, hv, hnorm⟩ := (hasFractionalRevivalWithAt_iff_entries hM u v α β τ).mp h
    exact ⟨huv, hτ, by rw [hu, hv, hnorm]⟩
  · rintro ⟨huv, hτ, hnorm⟩
    exact ⟨M.quantumWalk τ u u, M.quantumWalk τ u v,
      (hasFractionalRevivalWithAt_iff_entries hM u v _ _ τ).mpr ⟨huv, hτ, rfl, rfl, hnorm⟩⟩

/-- Balanced `(α, β)`-fractional revival implies `‖α‖ = 1 / √2` and `‖β‖ = 1 / √2`. -/
theorem HasBalancedFractionalRevivalWithAt.norm_eq {M : Matrix V V ℝ} {u v : V} {α β : ℂ} {τ : ℝ}
    (h : M.HasBalancedFractionalRevivalWithAt u v α β τ) :
    ‖α‖ = 1 / Real.sqrt 2 ∧ ‖β‖ = 1 / Real.sqrt 2 := by
  have hsq : ‖α‖ ^ 2 = 1 / 2 := by have hsum := h.1.2.2.1; rw [← h.2] at hsum; linarith
  have ha : ‖α‖ = 1 / Real.sqrt 2 := by
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg α), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  exact ⟨ha, h.2.symm.trans ha⟩

/-- Balanced `(α, β)`-fractional revival is proper (`β ≠ 0`). -/
theorem HasBalancedFractionalRevivalWithAt.hasProperFractionalRevivalWithAt {M : Matrix V V ℝ}
    {u v : V} {α β : ℂ} {τ : ℝ} (h : M.HasBalancedFractionalRevivalWithAt u v α β τ) :
    M.HasProperFractionalRevivalWithAt u v α β τ := by
  refine ⟨h.1, fun hβ ↦ ?_⟩
  have hnorm := h.norm_eq.2; rw [hβ, norm_zero] at hnorm
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

/-- Balanced fractional revival at `τ` is proper. -/
theorem HasBalancedFractionalRevivalAt.hasProperFractionalRevivalAt {M : Matrix V V ℝ}
    {u v : V} {τ : ℝ} (h : M.HasBalancedFractionalRevivalAt u v τ) :
    M.HasProperFractionalRevivalAt u v τ :=
  let ⟨α, β, hαβ⟩ := h; ⟨α, β, hαβ.hasProperFractionalRevivalWithAt⟩

/-- Balanced fractional revival is proper. -/
theorem HasBalancedFractionalRevival.hasProperFractionalRevival {M : Matrix V V ℝ} {u v : V}
    (h : M.HasBalancedFractionalRevival u v) : M.HasProperFractionalRevival u v :=
  let ⟨τ, hτ⟩ := h; ⟨τ, hτ.hasProperFractionalRevivalAt⟩

theorem hasLocalUniformMixingAt_iff_mixingMatrix (M : Matrix V V ℝ) (u : V) (τ : ℝ) :
    M.HasLocalUniformMixingAt u τ ↔
      0 < τ ∧ ∀ w : V, M.mixingMatrix τ w u = 1 / (Fintype.card V : ℝ) := by
  rw [hasLocalUniformMixingAt_def]; refine and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  rw [mixingMatrix_apply]; have hne : Nonempty V := ⟨u⟩
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h; rw [h, div_pow, one_pow, Real.sq_sqrt hcard.le]
  · intro h
    have hsq : ‖M.quantumWalk τ w u‖ ^ 2 = (1 / Real.sqrt (Fintype.card V)) ^ 2 := by
      rw [h, div_pow, one_pow, Real.sq_sqrt hcard.le]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

theorem hasGeneralizedFractionalRevivalAt_compl_iff {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (S : Finset V) (τ : ℝ) :
    M.HasGeneralizedFractionalRevivalAt Sᶜ τ ↔ M.HasGeneralizedFractionalRevivalAt S τ := by
  have hS : Sᶜ.Nonempty ↔ S ≠ Finset.univ := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.compl_eq_empty_iff]
  have hU : Sᶜ ≠ Finset.univ ↔ S.Nonempty := Finset.compl_ne_univ_iff_nonempty S
  rw [hasGeneralizedFractionalRevivalAt_def, hasGeneralizedFractionalRevivalAt_def, hS, hU]
  simp only [Finset.mem_compl, not_not]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun x hx y hy ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, fun y hy x hx ↦ ?_⟩⟩
  · rw [quantumWalk_apply_comm hM τ x y]; exact h3 y hy x hx
  · rw [quantumWalk_apply_comm hM τ y x]; exact h3 x hx y hy
end WalkConceptProperties

end Matrix

/-! ### 3. Bridges to `SimpleGraph` and `RealWeightedGraph`, and Canonical Walk Formulas -/

namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp]
theorem adjMatrix_quantumWalk (t : ℝ) : (G.adjMatrix ℝ).quantumWalk t = G.quantumWalk t := by
  rw [Matrix.quantumWalk_def, G.quantumWalk_def]; congr 2; ext u v; simp [adjMatrix_apply]

@[simp] theorem adjMatrix_areStronglyCospectral_iff (u v : V) :
    (G.adjMatrix ℝ).AreStronglyCospectral u v ↔ G.AreStronglyCospectral u v := by
  rw [Matrix.areStronglyCospectral_def, SimpleGraph.areStronglyCospectral_def]
  simp_rw [G.adjMatrix_realSpectralProj]

@[simp] theorem adjMatrix_isPeriodicAt_iff (u : V) (τ : ℝ) :
    (G.adjMatrix ℝ).IsPeriodicAt u τ ↔ G.IsPeriodicAt u τ := by
  rw [Matrix.isPeriodicAt_def, SimpleGraph.isPeriodicAt_def, G.adjMatrix_quantumWalk]

@[simp] theorem adjMatrix_hasPerfectStateTransferAt_iff (u v : V) (τ : ℝ) :
    (G.adjMatrix ℝ).HasPerfectStateTransferAt u v τ ↔ G.HasPerfectStateTransferAt u v τ := by
  rw [Matrix.hasPerfectStateTransferAt_def, SimpleGraph.hasPerfectStateTransferAt_def,
    G.adjMatrix_quantumWalk]

@[simp] theorem adjMatrix_hasPerfectStateTransfer_iff (u v : V) :
    (G.adjMatrix ℝ).HasPerfectStateTransfer u v ↔ G.HasPerfectStateTransfer u v := by
  simp [Matrix.hasPerfectStateTransfer_def, SimpleGraph.hasPerfectStateTransfer_def]

@[simp] theorem adjMatrix_hasPGSTWith_iff (u v : V) (γ : ℂ) (t : ℕ → ℝ) :
    (G.adjMatrix ℝ).HasPGSTWith u v γ t ↔ G.HasPGSTWith u v γ t := by
  rw [Matrix.hasPGSTWith_def, SimpleGraph.hasPGSTWith_def]; simp [G.adjMatrix_quantumWalk]

@[simp] theorem adjMatrix_hasPrettyGoodStateTransfer_iff (u v : V) :
    (G.adjMatrix ℝ).HasPrettyGoodStateTransfer u v ↔ G.HasPrettyGoodStateTransfer u v := by
  simp [Matrix.hasPrettyGoodStateTransfer_def, SimpleGraph.hasPrettyGoodStateTransfer_def]
end SimpleGraph

namespace RealWeightedGraph

open scoped RealWeightedGraph

section IsoWalk
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : RealWeightedGraph V} {Y : RealWeightedGraph W} (f : X ≃rwg Y)

theorem Iso.quantumWalk_adjMatrix_apply (t : ℝ) (u v : V) :
    Y.adjMatrix.quantumWalk t (f u) (f v) = X.adjMatrix.quantumWalk t u v := by
  rw [← f.reindex_adjMatrix]; exact X.adjMatrix.quantumWalk_reindex_apply f.toEquiv t u v

theorem Iso.quantumWalk_laplacianMatrix_apply (t : ℝ) (u v : V) :
    Y.laplacianMatrix.quantumWalk t (f u) (f v) = X.laplacianMatrix.quantumWalk t u v := by
  rw [← f.reindex_laplacianMatrix]
  exact X.laplacianMatrix.quantumWalk_reindex_apply f.toEquiv t u v

theorem Iso.mixingMatrix_adjMatrix_apply (t : ℝ) (u v : V) :
    Y.adjMatrix.mixingMatrix t (f u) (f v) = X.adjMatrix.mixingMatrix t u v := by
  simp [f.quantumWalk_adjMatrix_apply]

theorem Iso.mixingMatrix_laplacianMatrix_apply (t : ℝ) (u v : V) :
    Y.laplacianMatrix.mixingMatrix t (f u) (f v) = X.laplacianMatrix.mixingMatrix t u v := by
  simp [f.quantumWalk_laplacianMatrix_apply]
end IsoWalk

section WalkEquivalence
variable {V : Type*} [Fintype V] [DecidableEq V] (X : RealWeightedGraph V)

/-- Quantum walks on `X` are **equivalent** with respect to adjacency and Laplacian matrices if
their mixing matrices coincide for all `t : ℝ`. -/
def AreWalkEquivalent : Prop :=
  ∀ t : ℝ, X.adjMatrix.mixingMatrix t = X.laplacianMatrix.mixingMatrix t

theorem areWalkEquivalent_def : X.AreWalkEquivalent ↔
    ∀ t : ℝ, X.adjMatrix.mixingMatrix t = X.laplacianMatrix.mixingMatrix t := Iff.rfl

/-- Quantum walks on `X` starting at `u` are **equivalent** with respect to adjacency and
Laplacian matrices if the `u`-columns of their mixing matrices coincide for all `t : ℝ`. -/
def AreWalkEquivalentAt (u : V) : Prop :=
  ∀ t : ℝ, X.adjMatrix.mixingMatrix t *ᵥ Pi.single u 1 =
    X.laplacianMatrix.mixingMatrix t *ᵥ Pi.single u 1

theorem areWalkEquivalentAt_def (u : V) : X.AreWalkEquivalentAt u ↔
    ∀ t : ℝ, X.adjMatrix.mixingMatrix t *ᵥ Pi.single u 1 =
      X.laplacianMatrix.mixingMatrix t *ᵥ Pi.single u 1 := Iff.rfl

theorem areWalkEquivalentAt_iff_entries (u : V) : X.AreWalkEquivalentAt u ↔
    ∀ t : ℝ, ∀ w : V, X.adjMatrix.mixingMatrix t w u = X.laplacianMatrix.mixingMatrix t w u := by
  simp only [areWalkEquivalentAt_def, funext_iff, Matrix.mulVec_single_one, Matrix.col_apply]

theorem areWalkEquivalent_iff_forall_areWalkEquivalentAt :
    X.AreWalkEquivalent ↔ ∀ u : V, X.AreWalkEquivalentAt u := by
  simp only [areWalkEquivalent_def, areWalkEquivalentAt_iff_entries]
  exact ⟨fun h u t w ↦ congrArg (fun M : Matrix V V ℝ ↦ M w u) (h t),
    fun h t ↦ Matrix.ext fun w u ↦ h u t w⟩

/-- Global walk equivalence implies walk equivalence starting at `u`. -/
theorem AreWalkEquivalent.areWalkEquivalentAt {X : RealWeightedGraph V}
    (h : X.AreWalkEquivalent) (u : V) : X.AreWalkEquivalentAt u :=
  (X.areWalkEquivalent_iff_forall_areWalkEquivalentAt.mp h) u

theorem Iso.areWalkEquivalent_iff {W : Type*} [Fintype W] [DecidableEq W]
    {X : RealWeightedGraph V} {Y : RealWeightedGraph W} (f : X ≃rwg Y) :
    Y.AreWalkEquivalent ↔ X.AreWalkEquivalent := by
  simp only [areWalkEquivalent_def]; constructor
  · intro h t; ext u v
    have htv := congrArg (fun M : Matrix W W ℝ ↦ M (f u) (f v)) (h t)
    rwa [Matrix.mixingMatrix_apply, Matrix.mixingMatrix_apply, f.quantumWalk_adjMatrix_apply,
      f.quantumWalk_laplacianMatrix_apply] at htv
  · intro h t; ext a b
    have ha := congrArg (fun M : Matrix V V ℝ ↦ M (f.toEquiv.symm a) (f.toEquiv.symm b)) (h t)
    have hadj := f.mixingMatrix_adjMatrix_apply t (f.toEquiv.symm a) (f.toEquiv.symm b)
    have hlap := f.mixingMatrix_laplacianMatrix_apply t (f.toEquiv.symm a) (f.toEquiv.symm b)
    have hfa : f (f.toEquiv.symm a) = a := f.toEquiv.apply_symm_apply a
    have hfb : f (f.toEquiv.symm b) = b := f.toEquiv.apply_symm_apply b
    rw [hfa, hfb] at hadj hlap; rw [hadj, hlap, ha]

theorem Iso.areWalkEquivalentAt_iff {W : Type*} [Fintype W] [DecidableEq W]
    {X : RealWeightedGraph V} {Y : RealWeightedGraph W} (f : X ≃rwg Y) (u : V) :
    Y.AreWalkEquivalentAt (f u) ↔ X.AreWalkEquivalentAt u := by
  simp only [areWalkEquivalentAt_iff_entries]; constructor
  · intro h t w; have htw := h t (f w)
    rwa [f.mixingMatrix_adjMatrix_apply, f.mixingMatrix_laplacianMatrix_apply] at htw
  · intro h t y
    have ha := f.mixingMatrix_adjMatrix_apply t (f.toEquiv.symm y) u
    have hl := f.mixingMatrix_laplacianMatrix_apply t (f.toEquiv.symm y) u
    have hfy : f (f.toEquiv.symm y) = y := f.toEquiv.apply_symm_apply y
    rw [hfy] at ha hl; rw [ha, hl, h t]

/-- Regular weighted graphs have equivalent adjacency and Laplacian quantum walks. -/
theorem areWalkEquivalent_of_degree_eq_const {X : RealWeightedGraph V} (d : ℝ)
    (hreg : ∀ u : V, X.degree u = d) : X.AreWalkEquivalent := by
  intro t
  have hL : X.laplacianMatrix = d • (1 : Matrix V V ℝ) - X.adjMatrix := by
    ext u v; by_cases huv : u = v <;> simp [huv, hreg]
  have hLwalk : X.laplacianMatrix.quantumWalk t =
      Complex.exp (Complex.I * (t : ℂ) * (d : ℂ)) • (X.adjMatrix.quantumWalk t)ᴴ := by
    rw [Matrix.quantumWalk_conjTranspose X.adjMatrix_isHermitian,
      Matrix.quantumWalk_def, Matrix.quantumWalk_def, hL]
    have hsplit : (Complex.I * (t : ℂ)) • (d • (1 : Matrix V V ℝ) - X.adjMatrix).map
        Complex.ofRealHom = (Complex.I * (t : ℂ) * (d : ℂ)) • (1 : Matrix V V ℂ) +
          (Complex.I * ((-t : ℝ) : ℂ)) • X.adjMatrix.map Complex.ofRealHom := by
      ext u v; by_cases huv : u = v; · simp [huv]; ring
      · simp [huv]
    rw [hsplit, Matrix.exp_add_of_commute _ _ (Commute.smul_left (Commute.one_left _) _)]
    have hexp1 : NormedSpace.exp ((Complex.I * (t : ℂ) * (d : ℂ)) • (1 : Matrix V V ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (d : ℂ)) • (1 : Matrix V V ℂ) := by
      have hdiag : (Complex.I * (t : ℂ) * (d : ℂ)) • (1 : Matrix V V ℂ) =
          Matrix.diagonal (fun _ ↦ Complex.I * (t : ℂ) * (d : ℂ)) := by
        ext u v; by_cases huv : u = v <;> simp [huv]
      rw [hdiag, Matrix.exp_diagonal]
      ext u v; by_cases huv : u = v <;> simp [huv, Complex.exp_eq_exp_ℂ]
    rw [hexp1, Matrix.smul_mul, Matrix.one_mul]
  ext u v
  rw [Matrix.mixingMatrix_apply, Matrix.mixingMatrix_apply, hLwalk, Matrix.smul_apply, smul_eq_mul,
    norm_mul, show Complex.I * (t : ℂ) * (d : ℂ) = ((t * d : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.norm_conj, Matrix.quantumWalk_apply_comm X.adjMatrix_isHermitian]
end WalkEquivalence

section CanonicalWalkFormulas

private lemma exp_smul_of_isIdempotent {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  have hPpow : ∀ k : ℕ, P ^ (k + 1) = P := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ, ih, hP]
  have hscalar : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • c ^ k) (Complex.exp c) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp c
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • c ^ k) 1).2 hscalar
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at hshift
  have hfull : HasSum
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (c • P) ^ k) (1 + (Complex.exp c - 1) • P) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul, add_sub_cancel_left]
    refine (hshift.smul_const P).congr_fun fun k ↦ ?_
    rw [smul_pow, hPpow k]; ext u v; simp [Rat.smul_def, mul_assoc]
  exact (exp_rat_hasSum_matrix (c • P)).unique hfull

private lemma exp_three_idempotents {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ P₂ P₃ : Matrix V V ℂ} (h1 : P₁ * P₁ = P₁) (h2 : P₂ * P₂ = P₂) (h3 : P₃ * P₃ = P₃)
    (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0) (h13 : P₁ * P₃ = 0) (h31 : P₃ * P₁ = 0)
    (h23 : P₂ * P₃ = 0) (h32 : P₃ * P₂ = 0) (hsum : P₁ + P₂ + P₃ = 1) (c₁ c₂ c₃ : ℂ) :
    NormedSpace.exp (c₁ • P₁ + c₂ • P₂ + c₃ • P₃) =
      Complex.exp c₁ • P₁ + Complex.exp c₂ • P₂ + Complex.exp c₃ • P₃ := by
  have hcomm12 : Commute (c₁ • P₁) (c₂ • P₂) := by simp [Commute, SemiconjBy, h12, h21]
  have hcomm123 : Commute (c₁ • P₁ + c₂ • P₂) (c₃ • P₃) := by
    simp [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, h13, h31, h23, h32]
  rw [Matrix.exp_add_of_commute _ _ hcomm123, Matrix.exp_add_of_commute _ _ hcomm12,
    exp_smul_of_isIdempotent h1, exp_smul_of_isIdempotent h2, exp_smul_of_isIdempotent h3]
  have h12_eq : (1 + (Complex.exp c₁ - 1) • P₁) * (1 + (Complex.exp c₂ - 1) • P₂) =
      1 + (Complex.exp c₁ - 1) • P₁ + (Complex.exp c₂ - 1) • P₂ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, h12, smul_zero, add_zero]
  rw [h12_eq]
  calc (1 + (Complex.exp c₁ - 1) • P₁ + (Complex.exp c₂ - 1) • P₂) *
          (1 + (Complex.exp c₃ - 1) • P₃)
      = 1 + (Complex.exp c₁ - 1) • P₁ + (Complex.exp c₂ - 1) • P₂ +
          (Complex.exp c₃ - 1) • P₃ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, h13, h23, smul_zero, add_zero]
    _ = (P₁ + P₂ + P₃) + (Complex.exp c₁ - 1) • P₁ + (Complex.exp c₂ - 1) • P₂ +
          (Complex.exp c₃ - 1) • P₃ := by rw [hsum]
    _ = Complex.exp c₁ • P₁ + Complex.exp c₂ • P₂ + Complex.exp c₃ • P₃ := by
          ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma exp_two_idempotents {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Matrix V V ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hsum : P + Q = 1) (c d : ℂ) :
    NormedSpace.exp (c • P + d • Q) = Complex.exp c • P + Complex.exp d • Q := by
  simpa using exp_three_idempotents hP hQ (Matrix.zero_mul 0) hPQ hQP (Matrix.mul_zero P)
    (Matrix.zero_mul P) (Matrix.mul_zero Q) (Matrix.zero_mul Q) (by simp [hsum]) c d 0

private lemma allOnesProj_idempotent (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    let P : Matrix V V ℂ := ((Fintype.card V : ℂ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℂ)
    P * P = P ∧ (1 - P) * (1 - P) = 1 - P ∧ P * (1 - P) = 0 ∧ (1 - P) * P = 0 := by
  intro P
  have hc : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJJ : (Matrix.of fun _ _ : V ↦ (1 : ℂ)) * (Matrix.of fun _ _ : V ↦ (1 : ℂ)) =
      (Fintype.card V : ℂ) • Matrix.of fun _ _ : V ↦ (1 : ℂ) := by
    ext u v; simp [Matrix.mul_apply]
  have hP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
    rw [inv_mul_cancel₀ hc, mul_one]
  refine ⟨hP, ?_, ?_, ?_⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]; abel
  · simp only [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  · simp only [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]

/-- Transition matrix of the weighted complete graph `K_m(ω, η)` (`1 ≤ m`) with respect to its
adjacency matrix:
`U_A(t) = e^{i t (ω - η)} I_m + (1/m)(e^{i t (ω + (m - 1)η)} - e^{i t (ω - η)}) J_m`. -/
theorem weightedComplete_adjMatrix_quantumWalk {m : ℕ} (hm : 1 ≤ m) (ω η t : ℝ) :
    (weightedComplete m ω η).adjMatrix.quantumWalk t =
      Complex.exp (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ)) •
          (1 : Matrix (Fin m) (Fin m) ℂ) +
        ((Complex.exp (Complex.I * (t : ℂ) * ((ω + ((m : ℝ) - 1) * η : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ))) / (m : ℂ)) •
          Matrix.of (fun _ _ : Fin m ↦ (1 : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let P : Matrix (Fin m) (Fin m) ℂ := ((m : ℂ)⁻¹) • Matrix.of fun _ _ ↦ 1
  let Q : Matrix (Fin m) (Fin m) ℂ := 1 - P
  obtain ⟨hP, hQ, hPQ, hQP⟩ := allOnesProj_idempotent (Fin m)
  rw [Fintype.card_fin] at hP hQ hPQ hQP
  have hA : (Complex.I * (t : ℂ)) • (weightedComplete m ω η).adjMatrix.map Complex.ofRealHom =
      (Complex.I * (t : ℂ) * ((ω + ((m : ℝ) - 1) * η : ℝ) : ℂ)) • P +
        (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ)) • Q := by
    ext u v; by_cases huv : u = v <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        adjMatrix_apply, weightedComplete_weight, Matrix.sub_apply, Matrix.one_apply, huv,
        ↓reduceIte, Matrix.of_apply, smul_eq_mul, P, Q]
    all_goals push_cast; field_simp [hm_ne]; ring
  rw [Matrix.quantumWalk_def, hA, exp_two_idempotents hP hQ hPQ hQP (by simp)]
  ext u v; by_cases huv : u = v <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, huv, ↓reduceIte, smul_eq_mul]
  all_goals push_cast; field_simp [hm_ne]; ring

/-- Squared transition amplitude between distinct vertices `u ≠ v` in `K_m(ω, η)`:
`|U_A(t)_{u, v}|^2 = (2 / m^2)(1 - cos(m η t))`. -/
theorem norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne {m : ℕ} (ω η t : ℝ)
    {u v : Fin m} (huv : u ≠ v) :
    ‖(weightedComplete m ω η).adjMatrix.quantumWalk t u v‖ ^ 2 =
      2 / (m : ℝ) ^ 2 * (1 - Real.cos ((m : ℝ) * η * t)) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
  rw [weightedComplete_adjMatrix_quantumWalk hm ω η t]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, Matrix.of_apply,
    smul_eq_mul, mul_zero, zero_add, mul_one, norm_div, Complex.norm_natCast]
  have hdiff : Complex.exp (Complex.I * (t : ℂ) * ((ω + ((m : ℝ) - 1) * η : ℝ) : ℂ)) -
      Complex.exp (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ)) *
        (Complex.exp ((((m : ℝ) * η * t : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  have hnorm_phase : ‖Complex.exp (Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * (t : ℂ) * ((ω - η : ℝ) : ℂ) =
        ((t * (ω - η) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hdiff, norm_mul, hnorm_phase, one_mul, div_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]
  linear_combination (Real.sin_sq_add_cos_sq ((m : ℝ) * η * t)) / (m : ℝ) ^ 2

/-- Mixing-matrix entry between distinct vertices `u ≠ v` in `K_m(ω, η)`. -/
theorem weightedComplete_adjMatrix_mixingMatrix_of_ne {m : ℕ} (ω η t : ℝ)
    {u v : Fin m} (huv : u ≠ v) :
    (weightedComplete m ω η).adjMatrix.mixingMatrix t u v =
      2 / (m : ℝ) ^ 2 * (1 - Real.cos ((m : ℝ) * η * t)) :=
  norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne ω η t huv

private lemma top_bool_quantumWalk (t : ℝ) :
    (⊤ : SimpleGraph Bool).quantumWalk t =
      Complex.exp (Complex.I * (t : ℂ)) • ((2 : ℂ)⁻¹ • Matrix.of fun _ _ : Bool ↦ (1 : ℂ)) +
        Complex.exp (-Complex.I * (t : ℂ)) •
          ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • Matrix.of fun _ _ : Bool ↦ (1 : ℂ)) := by
  let Q₁ : Matrix Bool Bool ℂ := (2 : ℂ)⁻¹ • Matrix.of fun _ _ ↦ 1
  let Q₂ : Matrix Bool Bool ℂ := 1 - Q₁
  obtain ⟨hQ₁, hQ₂, h12, h21⟩ := allOnesProj_idempotent Bool
  have hcard : (Fintype.card Bool : ℂ) = 2 := by norm_num
  rw [hcard] at hQ₁ hQ₂ h12 h21
  have hA : (Complex.I * (t : ℂ)) • (⊤ : SimpleGraph Bool).adjMatrix ℂ =
      (Complex.I * (t : ℂ)) • Q₁ + (-Complex.I * (t : ℂ)) • Q₂ := by
    ext a b; by_cases hab : a = b <;> simp [hab, Q₁, Q₂] <;> ring
  rw [SimpleGraph.quantumWalk_def, hA, exp_two_idempotents hQ₁ hQ₂ h12 h21 (by simp)]

/-- Transition matrix of the cocktail party graph `cocktailPartyGraph m` (`1 ≤ m`) with respect to
its adjacency matrix:
`U(t) = e^{-i t} (I_m ⊗ U_{K_2}(-t)) + (1/(2m))(e^{i t (2m - 2)} - e^{-2 i t})(J_m ⊗ J_2)`. -/
theorem cocktailPartyGraph_adjMatrix_quantumWalk {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ((SimpleGraph.cocktailPartyGraph m).adjMatrix ℝ).quantumWalk t =
      Complex.exp (-Complex.I * (t : ℂ)) •
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (⊤ : SimpleGraph Bool).quantumWalk (-t)) +
        ((Complex.exp (Complex.I * (t : ℂ) * (2 * (m : ℂ) - 2)) -
            Complex.exp (-2 * Complex.I * (t : ℂ))) / (2 * (m : ℂ))) •
          (Matrix.of (fun _ _ : Fin m ↦ (1 : ℂ)) ⊗ₖ
            Matrix.of (fun _ _ : Bool ↦ (1 : ℂ))) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let Jm : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun _ _ ↦ 1
  let J2 : Matrix Bool Bool ℂ := Matrix.of fun _ _ ↦ 1
  let Q₁ : Matrix Bool Bool ℂ := (2 : ℂ)⁻¹ • J2
  let Q₂ : Matrix Bool Bool ℂ := 1 - Q₁
  let R₁ : Matrix (Fin m) (Fin m) ℂ := (m : ℂ)⁻¹ • Jm
  let R₂ : Matrix (Fin m) (Fin m) ℂ := 1 - R₁
  let P₁ : Matrix (Fin m × Bool) (Fin m × Bool) ℂ := R₁ ⊗ₖ Q₁
  let P₂ : Matrix (Fin m × Bool) (Fin m × Bool) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Q₂
  let P₃ : Matrix (Fin m × Bool) (Fin m × Bool) ℂ := R₂ ⊗ₖ Q₁
  obtain ⟨hR₁, hR₂, hR₁₂, hR₂₁⟩ := allOnesProj_idempotent (Fin m)
  rw [Fintype.card_fin] at hR₁ hR₂ hR₁₂ hR₂₁
  obtain ⟨hQ₁, hQ₂, hQ₁₂, hQ₂₁⟩ := allOnesProj_idempotent Bool
  have hcard : (Fintype.card Bool : ℂ) = 2 := by norm_num
  rw [hcard] at hQ₁ hQ₂ hQ₁₂ hQ₂₁
  have hP₁ : P₁ * P₁ = P₁ := by rw [← Matrix.mul_kronecker_mul, hR₁, hQ₁]
  have hP₂ : P₂ * P₂ = P₂ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ₂]
  have hP₃ : P₃ * P₃ = P₃ := by rw [← Matrix.mul_kronecker_mul, hR₂, hQ₁]
  have h12 : P₁ * P₂ = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ₁₂, Matrix.kronecker_zero]
  have h21 : P₂ * P₁ = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ₂₁, Matrix.kronecker_zero]
  have h13 : P₁ * P₃ = 0 := by rw [← Matrix.mul_kronecker_mul, hR₁₂, Matrix.zero_kronecker]
  have h31 : P₃ * P₁ = 0 := by rw [← Matrix.mul_kronecker_mul, hR₂₁, Matrix.zero_kronecker]
  have h23 : P₂ * P₃ = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ₂₁, Matrix.kronecker_zero]
  have h32 : P₃ * P₂ = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hQ₁₂, Matrix.kronecker_zero]
  have hsum : P₁ + P₂ + P₃ = 1 := by
    have h13_sum : P₁ + P₃ = (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Q₁ := by
      dsimp [P₁, P₃]; rw [← Matrix.add_kronecker]; simp [R₂]
    rw [add_right_comm, h13_sum, ← Matrix.kronecker_add]
    dsimp [Q₂]; rw [add_sub_cancel, Matrix.one_kronecker_one]
  have hA : (Complex.I * (t : ℂ)) •
      ((SimpleGraph.cocktailPartyGraph m).adjMatrix ℝ).map Complex.ofRealHom =
      (Complex.I * (t : ℂ) * (2 * (m : ℂ) - 2)) • P₁ + (0 : ℂ) • P₂ +
        (-2 * Complex.I * (t : ℂ)) • P₃ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        SimpleGraph.adjMatrix_apply, SimpleGraph.cocktailPartyGraph_adj, hij, hab, ne_eq,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, Matrix.kronecker_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, zero_smul, Matrix.zero_apply,
        P₁, P₂, P₃, R₁, R₂, Q₁, Q₂, Jm, J2]
    all_goals push_cast; field_simp [hm_ne]; ring
  rw [Matrix.quantumWalk_def, hA,
    exp_three_idempotents hP₁ hP₂ hP₃ h12 h21 h13 h31 h23 h32 hsum, Complex.exp_zero, one_smul,
    top_bool_quantumWalk (-t)]
  simp only [Matrix.kronecker_add, Matrix.kronecker_smul, smul_add, smul_smul]
  have hexp_neg : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) =
      Complex.exp (-2 * Complex.I * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_zero : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * ((-t : ℝ) : ℂ)) =
      1 := by
    rw [← Complex.exp_add, show -Complex.I * (t : ℂ) + -Complex.I * ((-t : ℝ) : ℂ) = 0 by
      push_cast; ring, Complex.exp_zero]
  have h1J2 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ J2 = (2 : ℂ) • (P₁ + P₃) := by
    have h1Q1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Q₁ = P₁ + P₃ := by
      dsimp [P₁, P₃]; rw [← Matrix.add_kronecker]; simp [R₂]
    rw [← h1Q1]; dsimp [Q₁]; rw [Matrix.kronecker_smul, smul_smul]; norm_num
  have h1Q2 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Q₂ = P₂ := rfl
  have hJmJ2 : Jm ⊗ₖ J2 = (2 * (m : ℂ)) • P₁ := by
    dsimp [P₁, R₁, Q₁]; rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    field_simp [hm_ne]; simp
  rw [← mul_assoc, hexp_neg, hexp_zero, one_smul, h1J2, h1Q2, hJmJ2, smul_smul, smul_smul,
    show Complex.exp (-2 * Complex.I * (t : ℂ)) * (2 : ℂ)⁻¹ * (2 : ℂ) =
      Complex.exp (-2 * Complex.I * (t : ℂ)) by ring,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hm_ne)]
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

end CanonicalWalkFormulas

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

private lemma real_mul_abs_div_arg (m : ℝ) (hm : m ≠ 0) (c : ℝ) {η : ℝ} (hη : η ≠ 0) :
    m * η * (c / (m * |η|)) = c ∨ m * η * (c / (m * |η|)) = -c := by
  rcases abs_choice η with h | h <;> [left; right] <;> (rw [h]; field_simp [hm, hη])

/-- Positive witness: `weightedComplete 2 ω η` (`η ≠ 0`) exhibits PST between `0` and `1` at
`π / (2 * |η|)`. -/
theorem hasPerfectStateTransferAt_weightedComplete_two (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedComplete 2 ω η).adjMatrix.HasPerfectStateTransferAt 0 1 (Real.pi / (2 * |η|)) := by
  rw [Matrix.hasPerfectStateTransferAt_iff_norm_eq_one
    (weightedComplete 2 ω η).adjMatrix_isHermitian]
  have hη_abs : 0 < |η| := abs_pos.mpr hη
  refine ⟨by decide, by positivity, ?_⟩
  have hsq :
      ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (2 * |η|)) 0 1‖ ^ 2 = 1 := by
    rw [norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne ω η _ (by decide)]; push_cast
    rcases real_mul_abs_div_arg 2 two_ne_zero Real.pi hη with harg | harg <;>
      · rw [harg]; norm_num
  nlinarith [norm_nonneg
    ((weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (2 * |η|)) 0 1)]

/-- Positive witness: every vertex of `weightedComplete 3 ω η` (`η ≠ 0`) is periodic with period
`2 * π / (3 * |η|)`. -/
theorem isPeriodicAt_weightedComplete_three (ω : ℝ) {η : ℝ} (hη : η ≠ 0) (u : Fin 3) :
    (weightedComplete 3 ω η).adjMatrix.IsPeriodicAt u (2 * Real.pi / (3 * |η|)) := by
  rw [Matrix.isPeriodicAt_iff_norm_eq_one (weightedComplete 3 ω η).adjMatrix_isHermitian]
  have hη_abs : 0 < |η| := abs_pos.mpr hη
  refine ⟨by positivity, ?_⟩
  have hoff : ∀ v : Fin 3, v ≠ u →
      ‖(weightedComplete 3 ω η).adjMatrix.quantumWalk (2 * Real.pi / (3 * |η|)) u v‖ ^ 2 =
        0 := fun v hvu ↦ by
    rw [norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne ω η _ hvu.symm]; push_cast
    rcases real_mul_abs_div_arg 3 (by norm_num) (2 * Real.pi) hη with harg | harg <;>
      · rw [harg]; norm_num
  have hsum := Matrix.sum_norm_sq_quantumWalk_eq_one (weightedComplete 3 ω η).adjMatrix_isHermitian
    (2 * Real.pi / (3 * |η|)) u
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    Finset.sum_eq_zero (fun v hv ↦ hoff v (Finset.ne_of_mem_erase hv)), add_zero] at hsum
  nlinarith [norm_nonneg
    ((weightedComplete 3 ω η).adjMatrix.quantumWalk (2 * Real.pi / (3 * |η|)) u u)]

/-- Negative witness: `weightedComplete 3 ω η` never exhibits PST between any pair of vertices. -/
theorem not_hasPerfectStateTransfer_weightedComplete_three (ω η : ℝ) (u v : Fin 3) :
    ¬ (weightedComplete 3 ω η).adjMatrix.HasPerfectStateTransfer u v := by
  rintro ⟨τ, hτ⟩
  rw [Matrix.hasPerfectStateTransferAt_iff_norm_eq_one
    (weightedComplete 3 ω η).adjMatrix_isHermitian] at hτ
  have hsq : ‖(weightedComplete 3 ω η).adjMatrix.quantumWalk τ u v‖ ^ 2 = 1 := by
    rw [hτ.2.2, one_pow]
  rw [norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne ω η τ hτ.1] at hsq
  have hcos := Real.neg_one_le_cos (((3 : ℕ) : ℝ) * η * τ)
  norm_num at hsq hcos; linarith

/-- Positive witness: `weightedComplete 2 ω η` (`η ≠ 0`) exhibits balanced fractional revival
between `0` and `1` at `π / (4 * |η|)`. -/
theorem hasBalancedFractionalRevivalAt_weightedComplete_two (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedComplete 2 ω η).adjMatrix.HasBalancedFractionalRevivalAt
      0 1 (Real.pi / (4 * |η|)) := by
  have hη_abs : 0 < |η| := abs_pos.mpr hη
  have hoff : ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 1‖ ^ 2 =
      1 / 2 := by
    rw [norm_sq_weightedComplete_adjMatrix_quantumWalk_of_ne ω η _ (by decide),
      show Real.pi / (4 * |η|) = Real.pi / 2 / (2 * |η|) by ring]; push_cast
    rcases real_mul_abs_div_arg 2 two_ne_zero (Real.pi / 2) hη with harg | harg <;>
      · rw [harg]; norm_num
  have hsum := Matrix.sum_norm_sq_quantumWalk_eq_one (weightedComplete 2 ω η).adjMatrix_isHermitian
    (Real.pi / (4 * |η|)) 0
  rw [Fin.sum_univ_two, hoff] at hsum
  have hdiag : ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 0‖ ^ 2 =
      1 / 2 := by linarith
  have hnorm_eq : ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 0‖ =
      ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 1‖ := by
    have hsq_eq : ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 0‖ ^ 2 =
        ‖(weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 1‖ ^ 2 := by
      rw [hdiag, hoff]
    nlinarith [
      norm_nonneg ((weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 0),
      norm_nonneg ((weightedComplete 2 ω η).adjMatrix.quantumWalk (Real.pi / (4 * |η|)) 0 1)]
  refine ⟨_, _, ?_, hnorm_eq⟩
  exact (Matrix.hasFractionalRevivalWithAt_iff_entries
    (weightedComplete 2 ω η).adjMatrix_isHermitian 0 1 _ _ _).2
    ⟨by decide, by positivity, rfl, rfl, by linarith⟩

/-- Positive witness: `weightedComplete 2 ω η` (`η ≠ 0`) exhibits local uniform mixing at `0` at
`π / (4 * |η|)`. -/
theorem hasLocalUniformMixingAt_weightedComplete_two (ω : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (weightedComplete 2 ω η).adjMatrix.HasLocalUniformMixingAt 0 (Real.pi / (4 * |η|)) := by
  obtain ⟨α, β, hfr⟩ := hasBalancedFractionalRevivalAt_weightedComplete_two ω hη
  have hnorm := hfr.norm_eq
  obtain ⟨_, hτ, h00, h01, _⟩ := (Matrix.hasFractionalRevivalWithAt_iff_entries
    (weightedComplete 2 ω η).adjMatrix_isHermitian 0 1 α β _).1 hfr.1
  refine ⟨hτ, fun w ↦ ?_⟩
  rw [Matrix.quantumWalk_apply_comm (weightedComplete 2 ω η).adjMatrix_isHermitian]
  fin_cases w
  · simpa [Fintype.card_fin, h00] using hnorm.1
  · simpa [Fintype.card_fin, h01] using hnorm.2

/-- Positive witness: `cocktailPartyGraph 2` (`C₄`) exhibits PST between opposite vertices
`(0, false)` and `(0, true)` at `π / 2`. -/
theorem hasPerfectStateTransferAt_cocktailPartyGraph_two :
    ((SimpleGraph.cocktailPartyGraph 2).adjMatrix ℝ).HasPerfectStateTransferAt
      (0, false) (0, true) (Real.pi / 2) := by
  have hHerm : ((SimpleGraph.cocktailPartyGraph 2).adjMatrix ℝ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; exact SimpleGraph.isSymm_adjMatrix _
  rw [Matrix.hasPerfectStateTransferAt_iff_norm_eq_one hHerm]
  refine ⟨by decide, by positivity, ?_⟩
  rw [cocktailPartyGraph_adjMatrix_quantumWalk (by omega) (Real.pi / 2), top_bool_quantumWalk]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (false : Bool) ≠ true), Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, one_mul, mul_one]
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 * ((2 : ℕ) : ℂ) - 2)) = -1 := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 * ((2 : ℕ) : ℂ) - 2) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have h2 : Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    rw [show -2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h3 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h4 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h5 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
    rw [show -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hval : -Complex.I * (-Complex.I * 2⁻¹ + Complex.I * (0 - 2⁻¹)) +
      (-1 - -1) / (2 * ((2 : ℕ) : ℂ)) = -1 := by ring_nf; simp [Complex.I_sq]
  simp only [h1, h2, h3, h4, h5, hval, norm_neg, norm_one]

end ConcreteWitnesses

end RealWeightedGraph
