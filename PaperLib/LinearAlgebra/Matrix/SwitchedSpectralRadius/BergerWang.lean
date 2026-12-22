module

public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.Basic
public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.CocycleSplitting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Irreducibility, Recurrent Realization, and the Berger--Wang Formula

This module establishes common-invariant-subspace block-triangular reductions, Barabanov--Elsner
extremal norms for irreducible matrix families, recurrent realization of absolute switched
stability, and the Berger--Wang equality $\hat{\rho}(\mathcal{S}) = \rho(\mathcal{S})$:
1. Common invariant subspaces (`Matrix.IsCommonInvariantSubmodule`), irreducible matrix families
   (`Matrix.IsIrreducibleFamily`), similarity/reindexing invariance, and upper block-triangular
   decomposition (`Matrix.exists_blockTriangular_of_isCommonInvariantSubmodule`).
2. Barabanov--Elsner extremal vector norms and uniform product boundedness for irreducible families
   (`Matrix.exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily`,
   `Matrix.IsIrreducibleFamily.isProductBounded_of_switchedJointSpectralRadius_eq_one`).
3. Recurrent realization of absolute stability (`Matrix.isAbsolutelyStable_of_forall_isRecurrentPt`,
   `Matrix.isAbsolutelyStable_iff_forall_isRecurrentPt`,
   `Matrix.isAbsolutelyStable_iff_forall_prefix_repeat`).
4. The Berger--Wang formula (`Matrix.switchedJointSpectralRadius_eq_generalizedSpectralRadius`) and
   `Matrix.isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one`.

## Main declarations

* `Matrix.IsCommonInvariantSubmodule`, `Matrix.IsIrreducibleFamily`,
  `Matrix.isIrreducibleFamily_of_card_le_one`,
  `Matrix.isIrreducibleFamily_finTwoNilpotentSwitchPair`.
* `Matrix.isSwitchedStableAt_conj_units`, `Matrix.isAbsolutelyStable_conj_units`,
  `Matrix.generalizedSpectralRadius_conj_units`, `Matrix.switchedJointSpectralRadius_conj_units`,
  `Matrix.isSwitchedStableAt_reindex`, `Matrix.isAbsolutelyStable_reindex`,
  `Matrix.generalizedSpectralRadius_reindex`, `Matrix.switchedJointSpectralRadius_reindex`.
* `Matrix.IsSwitchedStableAt.of_fromBlocks_zero₂₁`,
  `Matrix.isAbsolutelyStable_fromBlocks_zero₂₁_iff`,
  `Matrix.generalizedSpectralRadius_fromBlocks_zero₂₁`,
  `Matrix.switchedJointSpectralRadius_fromBlocks_zero₂₁`,
  `Matrix.exists_conj_units_fromBlocks_of_isCommonInvariantSubmodule`,
  `Matrix.exists_blockTriangular_of_isCommonInvariantSubmodule`.
* `Matrix.isProductBounded_of_exists_seminorm_matrixOpNorm_le_one`,
  `Matrix.exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily`,
  `Matrix.IsIrreducibleFamily.isProductBounded_of_switchedJointSpectralRadius_eq_one`.
* `Matrix.switchedProd_eq_matrixCocycle`, `Matrix.isAbsolutelyStable_of_forall_isRecurrentPt`,
  `Matrix.isAbsolutelyStable_iff_forall_isRecurrentPt`,
  `Matrix.isAbsolutelyStable_of_forall_prefix_repeat`,
  `Matrix.isAbsolutelyStable_iff_forall_prefix_repeat`.
* `Matrix.switchedJointSpectralRadius_eq_generalizedSpectralRadius`,
  `Matrix.isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one`.

## References

* Xiongping Dai, Yu Huang, Mingqing Xiao, *Stability Criteria via Common Non-strict Lyapunov
  Matrix for Discrete-time Linear Switched Systems*, arXiv:1108.0239 (2011) (source licensed
  under CC BY 3.0).
-/

public section

open Filter Polynomial
open scoped BoundedContinuousFunction Matrix Topology NNReal ENNReal

namespace Matrix

/-! ### 1. Common invariant subspaces and irreducible matrix families -/

section Irreducibility

variable {κ ι : Type*} [Fintype ι]

/-- A submodule `V : Submodule ℝ (ι → ℝ)` is a common invariant subspace for an indexed matrix
family `S : κ → Matrix ι ι ℝ` if `S k *ᵥ x ∈ V` for every mode `k : κ` and vector `x ∈ V`. -/
def IsCommonInvariantSubmodule (S : κ → Matrix ι ι ℝ) (V : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ k : κ, ∀ x ∈ V, S k *ᵥ x ∈ V

/-- Definitional unfolding of `Matrix.IsCommonInvariantSubmodule`. -/
theorem isCommonInvariantSubmodule_def (S : κ → Matrix ι ι ℝ) (V : Submodule ℝ (ι → ℝ)) :
    IsCommonInvariantSubmodule S V = ∀ k : κ, ∀ x ∈ V, S k *ᵥ x ∈ V := by rfl

@[simp, grind =]
theorem isCommonInvariantSubmodule_iff {S : κ → Matrix ι ι ℝ} {V : Submodule ℝ (ι → ℝ)} :
    IsCommonInvariantSubmodule S V ↔ ∀ k : κ, ∀ x ∈ V, S k *ᵥ x ∈ V := Iff.rfl

/-- The zero submodule `⊥` is invariant under every matrix family `S`. -/
theorem isCommonInvariantSubmodule_bot (S : κ → Matrix ι ι ℝ) :
    IsCommonInvariantSubmodule S ⊥ := by
  intro k x hx; rw [Submodule.mem_bot] at hx ⊢; rw [hx, mulVec_zero]

/-- The full coordinate space `⊤` is invariant under every matrix family `S`. -/
theorem isCommonInvariantSubmodule_top (S : κ → Matrix ι ι ℝ) :
    IsCommonInvariantSubmodule S ⊤ :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Nonzero scalar rescaling preserves `Matrix.IsCommonInvariantSubmodule`. -/
theorem isCommonInvariantSubmodule_smul_iff {c : ℝ} (hc : c ≠ 0) {S : κ → Matrix ι ι ℝ}
    {V : Submodule ℝ (ι → ℝ)} :
    IsCommonInvariantSubmodule (c • S) V ↔ IsCommonInvariantSubmodule S V := by
  simp only [isCommonInvariantSubmodule_iff, Pi.smul_apply, smul_mulVec]
  refine ⟨fun h k x hx ↦ ?_, fun h k x hx ↦ V.smul_mem c (h k x hx)⟩
  simpa [inv_smul_smul₀ hc] using V.smul_mem c⁻¹ (h k x hx)

/-- A matrix family `S : κ → Matrix ι ι ℝ` is irreducible if its only common invariant submodules
in `ι → ℝ` are `⊥` and `⊤`. -/
def IsIrreducibleFamily (S : κ → Matrix ι ι ℝ) : Prop :=
  ∀ V : Submodule ℝ (ι → ℝ), IsCommonInvariantSubmodule S V → V = ⊥ ∨ V = ⊤

/-- Definitional unfolding of `Matrix.IsIrreducibleFamily`. -/
theorem isIrreducibleFamily_def (S : κ → Matrix ι ι ℝ) :
    IsIrreducibleFamily S =
      ∀ V : Submodule ℝ (ι → ℝ), IsCommonInvariantSubmodule S V → V = ⊥ ∨ V = ⊤ := by rfl

@[simp, grind =]
theorem isIrreducibleFamily_iff {S : κ → Matrix ι ι ℝ} :
    IsIrreducibleFamily S ↔
      ∀ V : Submodule ℝ (ι → ℝ), IsCommonInvariantSubmodule S V → V = ⊥ ∨ V = ⊤ := Iff.rfl

/-- Every matrix family on a coordinate space of dimension `Fintype.card ι ≤ 1` is irreducible. -/
theorem isIrreducibleFamily_of_card_le_one (hcard : Fintype.card ι ≤ 1)
    (S : κ → Matrix ι ι ℝ) : IsIrreducibleFamily S := by
  intro V _
  have hsub := Submodule.finrank_le V
  rw [Module.finrank_pi] at hsub
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega))

/-- Nonzero scalar rescaling preserves `Matrix.IsIrreducibleFamily`. -/
theorem isIrreducibleFamily_smul_iff {c : ℝ} (hc : c ≠ 0) {S : κ → Matrix ι ι ℝ} :
    IsIrreducibleFamily (c • S) ↔ IsIrreducibleFamily S := by
  simp only [isIrreducibleFamily_iff, isCommonInvariantSubmodule_smul_iff hc]

end Irreducibility

/-! ### 2. Similarity invariance, reindexing invariance, and block-triangular decomposition -/

section SimilarityAndReindex

private lemma perronRoot_eq_of_charpoly_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hchar : (M₁.map Complex.ofReal).charpoly = (M₂.map Complex.ofReal).charpoly) :
    perronRoot M₁ = perronRoot M₂ := by
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  have hspec : spectrum ℂ (M₁.map Complex.ofReal) = spectrum ℂ (M₂.map Complex.ofReal) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  rw [hspec]

private lemma perronRoot_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (M : Matrix ι ι ℝ) : perronRoot M = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, Subsingleton.elim (M.map Complex.ofReal) 0, gelfandRadius_zero]

private lemma image_Ici_eq_singleton_zero {g : ℕ → ℝ} (hg : ∀ n ≥ 1, g n = 0) :
    (g '' Set.Ici 1) = {0} :=
  le_antisymm (fun _ ⟨n, hn, hy⟩ ↦ hy ▸ hg n hn)
    (Set.singleton_subset_iff.mpr ⟨1, Set.mem_Ici.mpr le_rfl, hg 1 le_rfl⟩)

private lemma switchedJointSpectralRadius_eq_zero_of_isEmpty {κ ι : Type*} [Nonempty κ] [Fintype ι]
    [DecidableEq ι] [IsEmpty ι] (S : κ → Matrix ι ι ℝ) : switchedJointSpectralRadius S = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [switchedJointSpectralRadius_def, image_Ici_eq_singleton_zero fun n hn ↦ ?_, csInf_singleton]
  have h0 : ∀ w : Fin n → κ, ‖finWordProd S w‖ = 0 := fun w ↦ by
    rw [Subsingleton.elim (finWordProd S w) 0, norm_zero]
  simp_rw [maxWordOpNorm_def, h0]
  rw [Set.range_const, csSup_singleton, Real.zero_rpow (by positivity)]

private lemma generalizedSpectralRadius_eq_zero_of_isEmpty {κ ι : Type*} [Nonempty κ] [Fintype ι]
    [DecidableEq ι] [IsEmpty ι] (S : κ → Matrix ι ι ℝ) : generalizedSpectralRadius S = 0 := by
  rw [generalizedSpectralRadius_def, image_Ici_eq_singleton_zero fun n hn ↦ ?_, csSup_singleton]
  have h0 : ∀ w : Fin n → κ, perronRoot (finWordProd S w) = 0 :=
    fun w ↦ perronRoot_eq_zero_of_isEmpty _
  simp_rw [maxWordPerronRoot_def, h0]
  rw [Set.range_const, csSup_singleton, Real.zero_rpow (by positivity)]

private lemma eq_of_nonneg_of_forall_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ r > 0, x < r ↔ y < r) : x = y :=
  le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ (h (y + ε) (by linarith)).mpr (by linarith))
    (le_of_forall_pos_lt_add fun ε hε ↦ (h (x + ε) (by linarith)).mp (by linarith))

private lemma switchedJointSpectralRadius_lt_iff_inv_smul {κ ι : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : κ → Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    switchedJointSpectralRadius T < r ↔ IsAbsolutelyStable (r⁻¹ • T) := by
  rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one, switchedJointSpectralRadius_smul,
    abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]

section ConjUnits

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-word switched products commute with similarity conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem finWordProd_conj_units (U : (Matrix ι ι ℝ)ˣ) (S : κ → Matrix ι ι ℝ) {l : ℕ}
    (w : Fin l → κ) :
    finWordProd (fun k ↦ U⁻¹.val * S k * U.val) w = U⁻¹.val * finWordProd S w * U.val := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [finWordProd_succ, finWordProd_succ, ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U⁻¹.val, U.mul_inv, Matrix.one_mul]

/-- Infinite-signal switched products commute with conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem switchedProd_conj_units (U : (Matrix ι ι ℝ)ˣ) (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) (n : ℕ) :
    switchedProd (fun k ↦ U⁻¹.val * S k * U.val) σ n = U⁻¹.val * switchedProd S σ n * U.val := by
  rw [switchedProd_eq_finWordProd, switchedProd_eq_finWordProd, finWordProd_conj_units]

private lemma isSwitchedStableAt_conj_units_imp (U : (Matrix ι ι ℝ)ˣ) {S : κ → Matrix ι ι ℝ}
    {σ : ℕ → κ} (h : IsSwitchedStableAt S σ) :
    IsSwitchedStableAt (fun k ↦ U⁻¹.val * S k * U.val) σ := by
  open scoped Matrix.Norms.L2Operator in
  rw [isSwitchedStableAt_iff] at h ⊢
  have hmul : Tendsto (fun n ↦ U⁻¹.val * switchedProd S σ n * U.val) atTop
      (𝓝 (U⁻¹.val * 0 * U.val)) := (h.const_mul _).mul_const _
  rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
  exact hmul.congr fun n ↦ (switchedProd_conj_units U S σ n).symm

/-- Pointwise switched stability is invariant under conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem isSwitchedStableAt_conj_units (U : (Matrix ι ι ℝ)ˣ) (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    IsSwitchedStableAt (fun k ↦ U⁻¹.val * S k * U.val) σ ↔ IsSwitchedStableAt S σ := by
  refine ⟨fun h ↦ ?_, isSwitchedStableAt_conj_units_imp U⟩
  convert isSwitchedStableAt_conj_units_imp U⁻¹ h using 1; ext k : 1; simp [Matrix.mul_assoc]

/-- Absolute switched stability is invariant under conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem isAbsolutelyStable_conj_units (U : (Matrix ι ι ℝ)ˣ) (S : κ → Matrix ι ι ℝ) :
    IsAbsolutelyStable (fun k ↦ U⁻¹.val * S k * U.val) ↔ IsAbsolutelyStable S := by
  simp only [isAbsolutelyStable_iff, isSwitchedStableAt_conj_units]

private lemma perronRoot_conj_units (U : (Matrix ι ι ℝ)ˣ) (M : Matrix ι ι ℝ) :
    perronRoot (U⁻¹.val * M * U.val) = perronRoot M := by
  refine perronRoot_eq_of_charpoly_eq ?_
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  change (φ (U⁻¹.val * M * U.val)).charpoly = (φ M).charpoly
  rw [map_mul, map_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← map_mul, U.mul_inv,
    map_one, Matrix.one_mul]

/-- The generalized spectral radius is invariant under conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem generalizedSpectralRadius_conj_units (U : (Matrix ι ι ℝ)ˣ) (S : κ → Matrix ι ι ℝ) :
    generalizedSpectralRadius (fun k ↦ U⁻¹.val * S k * U.val) = generalizedSpectralRadius S := by
  have hmax : ∀ n : ℕ,
      maxWordPerronRoot (fun k ↦ U⁻¹.val * S k * U.val) n = maxWordPerronRoot S n := fun n ↦ by
    rw [maxWordPerronRoot_def, maxWordPerronRoot_def]; congr 1; ext y
    exact exists_congr fun w ↦ by dsimp only; rw [finWordProd_conj_units, perronRoot_conj_units]
  rw [generalizedSpectralRadius_def, generalizedSpectralRadius_def]; simp_rw [hmax]

/-- The joint spectral radius is invariant under conjugation by `U : (Matrix ι ι ℝ)ˣ`. -/
theorem switchedJointSpectralRadius_conj_units [Finite κ] [Nonempty κ] (U : (Matrix ι ι ℝ)ˣ)
    (S : κ → Matrix ι ι ℝ) :
    switchedJointSpectralRadius (fun k ↦ U⁻¹.val * S k * U.val) =
      switchedJointSpectralRadius S := by
  let S' : κ → Matrix ι ι ℝ := fun k ↦ U⁻¹.val * S k * U.val
  change switchedJointSpectralRadius S' = switchedJointSpectralRadius S
  rcases isEmpty_or_nonempty ι with hempty | hne
  · rw [switchedJointSpectralRadius_eq_zero_of_isEmpty S',
      switchedJointSpectralRadius_eq_zero_of_isEmpty S]
  · refine eq_of_nonneg_of_forall_lt_iff (switchedJointSpectralRadius_nonneg S')
      (switchedJointSpectralRadius_nonneg S) fun r hr ↦ ?_
    have hsmul : r⁻¹ • S' = fun k ↦ U⁻¹.val * (r⁻¹ • S) k * U.val := by ext k i j; simp [S']
    rw [switchedJointSpectralRadius_lt_iff_inv_smul S' hr,
      switchedJointSpectralRadius_lt_iff_inv_smul S hr, hsmul, isAbsolutelyStable_conj_units]

end ConjUnits

private lemma perronRoot_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (M : Matrix ι₁ ι₁ ℝ) : perronRoot (Matrix.reindex e e M) = perronRoot M := by
  classical
  refine perronRoot_eq_of_charpoly_eq ?_
  rw [show (Matrix.reindex e e M).map Complex.ofReal =
    Matrix.reindex e e (M.map Complex.ofReal) by ext i j; simp, Matrix.charpoly_reindex]

section Reindex

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Finite-word switched products commute with index equivalence `Matrix.reindex e e`. -/
theorem finWordProd_reindex (e : ι₁ ≃ ι₂) (S : κ → Matrix ι₁ ι₁ ℝ) {l : ℕ} (w : Fin l → κ) :
    finWordProd (fun k ↦ Matrix.reindex e e (S k)) w = Matrix.reindex e e (finWordProd S w) := by
  induction l with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ l ih =>
    rw [finWordProd_succ, finWordProd_succ, ih]
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Infinite-signal switched products commute with index equivalence `Matrix.reindex e e`. -/
theorem switchedProd_reindex (e : ι₁ ≃ ι₂) (S : κ → Matrix ι₁ ι₁ ℝ) (σ : ℕ → κ) (n : ℕ) :
    switchedProd (fun k ↦ Matrix.reindex e e (S k)) σ n = Matrix.reindex e e (switchedProd S σ n) :=
  by rw [switchedProd_eq_finWordProd, switchedProd_eq_finWordProd, finWordProd_reindex]

/-- Pointwise switched stability is invariant under `Matrix.reindex e e`. -/
theorem isSwitchedStableAt_reindex (e : ι₁ ≃ ι₂) (S : κ → Matrix ι₁ ι₁ ℝ) (σ : ℕ → κ) :
    IsSwitchedStableAt (fun k ↦ Matrix.reindex e e (S k)) σ ↔ IsSwitchedStableAt S σ := by
  rw [isSwitchedStableAt_iff, isSwitchedStableAt_iff]
  refine ⟨fun h ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_,
    fun h ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (e i)) (e j)).congr fun n ↦ by
      rw [switchedProd_reindex]; simp
  · exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (e.symm i)) (e.symm j)).congr fun n ↦ by
      rw [switchedProd_reindex]; simp

/-- Absolute switched stability is invariant under `Matrix.reindex e e`. -/
theorem isAbsolutelyStable_reindex (e : ι₁ ≃ ι₂) (S : κ → Matrix ι₁ ι₁ ℝ) :
    IsAbsolutelyStable (fun k ↦ Matrix.reindex e e (S k)) ↔ IsAbsolutelyStable S := by
  simp only [isAbsolutelyStable_iff, isSwitchedStableAt_reindex]

/-- The generalized spectral radius is invariant under `Matrix.reindex e e`. -/
theorem generalizedSpectralRadius_reindex (e : ι₁ ≃ ι₂) (S : κ → Matrix ι₁ ι₁ ℝ) :
    generalizedSpectralRadius (fun k ↦ Matrix.reindex e e (S k)) = generalizedSpectralRadius S := by
  have hmax : ∀ n : ℕ,
      maxWordPerronRoot (fun k ↦ Matrix.reindex e e (S k)) n = maxWordPerronRoot S n := fun n ↦ by
    rw [maxWordPerronRoot_def, maxWordPerronRoot_def]; congr 1; ext y
    exact exists_congr fun w ↦ by dsimp only; rw [finWordProd_reindex, perronRoot_reindex]
  rw [generalizedSpectralRadius_def, generalizedSpectralRadius_def]; simp_rw [hmax]

/-- The joint spectral radius is invariant under `Matrix.reindex e e`. -/
theorem switchedJointSpectralRadius_reindex [Finite κ] [Nonempty κ] (e : ι₁ ≃ ι₂)
    (S : κ → Matrix ι₁ ι₁ ℝ) :
    switchedJointSpectralRadius (fun k ↦ Matrix.reindex e e (S k)) =
      switchedJointSpectralRadius S := by
  let S' : κ → Matrix ι₂ ι₂ ℝ := fun k ↦ Matrix.reindex e e (S k)
  change switchedJointSpectralRadius S' = switchedJointSpectralRadius S
  rcases isEmpty_or_nonempty ι₁ with hempty | hne₁
  · have _ : IsEmpty ι₂ := e.symm.isEmpty
    rw [switchedJointSpectralRadius_eq_zero_of_isEmpty S',
      switchedJointSpectralRadius_eq_zero_of_isEmpty S]
  · have _ : Nonempty ι₂ := ⟨e hne₁.some⟩
    refine eq_of_nonneg_of_forall_lt_iff (switchedJointSpectralRadius_nonneg S')
      (switchedJointSpectralRadius_nonneg S) fun r hr ↦ ?_
    have hsmul : r⁻¹ • S' = fun k ↦ Matrix.reindex e e ((r⁻¹ • S) k) := by ext k i j; simp [S']
    rw [switchedJointSpectralRadius_lt_iff_inv_smul S' hr,
      switchedJointSpectralRadius_lt_iff_inv_smul S hr, hsmul, isAbsolutelyStable_reindex]

end Reindex

end SimilarityAndReindex

section BlockTriangular

private def matrixEntrySum {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, |X i j|

private lemma matrixEntrySum_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : 0 ≤ matrixEntrySum X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma matrixEntrySum_add_le {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : matrixEntrySum (X + Y) ≤ matrixEntrySum X + matrixEntrySum Y := by
  dsimp only [matrixEntrySum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦ abs_add_le (X i j) (Y i j)

private lemma matrixEntrySum_mul_le {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (X : Matrix m p ℝ) (Y : Matrix p n ℝ) :
    matrixEntrySum (X * Y) ≤ matrixEntrySum X * matrixEntrySum Y := by
  calc
    matrixEntrySum (X * Y) = ∑ i : m, ∑ k : n, |∑ j : p, X i j * Y j k| := by rfl
    _ ≤ ∑ i : m, ∑ k : n, ∑ j : p, |X i j| * |Y j k| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ = ∑ i : m, ∑ j : p, |X i j| * (∑ k : n, |Y j k|) :=
        Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ i : m, ∑ j : p, |X i j| * matrixEntrySum Y :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (Y j' k))
            (Finset.mem_univ j)) (abs_nonneg _)
    _ = matrixEntrySum X * matrixEntrySum Y := by simp_rw [← Finset.sum_mul]; rfl

private lemma tendsto_zero_of_matrixEntrySum_tendsto_zero {m n α : Type*} [Fintype m] [Fintype n]
    {l : Filter α} {F : α → Matrix m n ℝ}
    (h : Tendsto (fun a ↦ matrixEntrySum (F a)) l (𝓝 0)) : Tendsto F l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  change Tendsto (fun a ↦ F a i j) l (𝓝 (0 : ℝ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) h
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (F a i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (F a i' j'))
      (Finset.mem_univ i))

open scoped Matrix.Norms.L2Operator in
private lemma matrixEntrySum_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : matrixEntrySum M ≤ ((Fintype.card ι : ℝ) ^ 2 + 1) * ‖M‖ := by
  have hcoord_le : ∀ (x : ι → ℝ) (i : ι), |x i| ≤ ‖WithLp.toLp 2 x‖ := fun x i ↦ by
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x),
      show |x i| ^ 2 = ‖(WithLp.toLp 2 x).ofLp i‖ ^ 2 by simp [Real.norm_eq_abs]]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(WithLp.toLp 2 x).ofLp k‖) (Finset.mem_univ i)
  have hij : ∀ i j : ι, |M i j| ≤ ‖M‖ := fun i j ↦ by
    let ej : ι → ℝ := Pi.single j 1
    have hej_sq : ‖WithLp.toLp 2 ej‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ej), Finset.sum_eq_single j]
      · simp [ej]
      · intro k _ hkj; simp [ej, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 ej)]
    have hmv : ‖WithLp.toLp 2 (M *ᵥ ej)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 ej‖ := by
      rw [← toEuclideanCLM_toLp, cstar_norm_def]
      exact (toEuclideanCLM (n := ι) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 ej)
    rw [hej_norm, mul_one] at hmv
    exact ((show M i j = (M *ᵥ ej) i by simp [ej]) ▸ hcoord_le (M *ᵥ ej) i).trans hmv
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j).trans
    ((by simp [sq, mul_assoc] : ∑ _i : ι, ∑ _j : ι, ‖M‖ = (Fintype.card ι : ℝ) ^ 2 * ‖M‖).trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg M)))

private lemma exists_matrixEntrySum_exp_decay_of_isAbsolutelyStable {κ ι : Type*} [Finite κ]
    [Nonempty κ] [Fintype ι] [DecidableEq ι] {A : κ → Matrix ι ι ℝ} (hA : IsAbsolutelyStable A) :
    ∃ K > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (σ : ℕ → κ) (n : ℕ), matrixEntrySum (switchedProd A σ n) ≤ K * q ^ n := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun σ n ↦ by
      rw [show matrixEntrySum (switchedProd A σ n) = 0 by simp [matrixEntrySum]]; positivity⟩
  · open scoped Matrix.Norms.L2Operator in
    obtain ⟨C, hC_pos, q, hq, hbound⟩ := ((isAbsolutelyStable_tfae A).out 1 3).mp hA
    refine ⟨((Fintype.card ι : ℝ) ^ 2 + 1) * C, by positivity, q, hq, fun σ n ↦ ?_⟩
    exact (matrixEntrySum_le_l2_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hbound σ n) (by positivity)).trans_eq (by ring))

private def upperCornerProd {κ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ) (B : κ → Matrix ι₁ ι₂ ℝ)
    (C : κ → Matrix ι₂ ι₂ ℝ) (σ : ℕ → κ) : ℕ → Matrix ι₁ ι₂ ℝ
  | 0 => 0
  | n + 1 => A (σ n) * upperCornerProd A B C σ n + B (σ n) * switchedProd C σ n

private lemma switchedProd_fromBlocks_zero₂₁ {κ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ) (B : κ → Matrix ι₁ ι₂ ℝ)
    (C : κ → Matrix ι₂ ι₂ ℝ) (σ : ℕ → κ) (n : ℕ) :
    switchedProd (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) σ n =
      Matrix.fromBlocks (switchedProd A σ n) (upperCornerProd A B C σ n) 0
        (switchedProd C σ n) := by
  induction n with
  | zero => simp [upperCornerProd, Matrix.fromBlocks_one]
  | succ n ih => rw [switchedProd_succ, ih, Matrix.fromBlocks_multiply]; simp [upperCornerProd]

private lemma finWordProd_fromBlocks_zero₂₁_exists {κ ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ)
    (B : κ → Matrix ι₁ ι₂ ℝ) (C : κ → Matrix ι₂ ι₂ ℝ) {l : ℕ} (w : Fin l → κ) :
    ∃ D : Matrix ι₁ ι₂ ℝ,
      finWordProd (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) w =
        Matrix.fromBlocks (finWordProd A w) D 0 (finWordProd C w) := by
  induction l with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (Fin.init w)
    exact ⟨A (w (Fin.last l)) * D + B (w (Fin.last l)) * finWordProd C (Fin.init w),
      by rw [finWordProd_succ, hD, Matrix.fromBlocks_multiply]; simp⟩

private lemma matrix_mul_finset_sum {α m p n : Type*} [Fintype p] (M : Matrix m p ℝ)
    (s : Finset α) (F : α → Matrix p n ℝ) :
    M * (∑ a ∈ s, F a) = ∑ a ∈ s, M * F a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mul_add, ih]

private lemma upperCornerProd_eq_sum {κ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ) (B : κ → Matrix ι₁ ι₂ ℝ)
    (C : κ → Matrix ι₂ ι₂ ℝ) (σ : ℕ → κ) (n : ℕ) :
    upperCornerProd A B C σ n =
      ∑ j ∈ Finset.range n,
        switchedProd A (SymbolicDynamics.FullShift.shift (j + 1) σ) (n - 1 - j) * B (σ j) *
          switchedProd C σ j := by
  induction n with
  | zero => simp [upperCornerProd]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, switchedProd_zero, Matrix.one_mul]
    have hsum : (∑ j ∈ Finset.range n,
        switchedProd A (SymbolicDynamics.FullShift.shift (j + 1) σ) (n - j) * B (σ j) *
          switchedProd C σ j) = A (σ n) * upperCornerProd A B C σ n := by
      rw [ih, matrix_mul_finset_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : n - j = (n - 1 - j) + 1 := by omega
      have hidx : SymbolicDynamics.FullShift.shift (j + 1) σ (n - 1 - j) = σ n :=
        (SymbolicDynamics.FullShift.shift_apply (j + 1) σ (n - 1 - j)).trans (congrArg σ (by omega))
      rw [hsub, switchedProd_succ, hidx]; simp only [Matrix.mul_assoc]
    rw [hsum]; rfl

/-- If an upper block-triangular family `fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)` is
switched-stable at `σ`, then both diagonal block families `A` and `C` are switched-stable at
`σ`. -/
theorem IsSwitchedStableAt.of_fromBlocks_zero₂₁ {κ ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : κ → Matrix ι₁ ι₁ ℝ} {B : κ → Matrix ι₁ ι₂ ℝ}
    {C : κ → Matrix ι₂ ι₂ ℝ} {σ : ℕ → κ}
    (h : IsSwitchedStableAt (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) σ) :
    IsSwitchedStableAt A σ ∧ IsSwitchedStableAt C σ := by
  rw [isSwitchedStableAt_iff] at h
  refine ⟨isSwitchedStableAt_iff.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_),
    isSwitchedStableAt_iff.mpr (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)⟩
  · simpa [switchedProd_fromBlocks_zero₂₁] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (Sum.inl i)) (Sum.inl j)
  · simpa [switchedProd_fromBlocks_zero₂₁] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (Sum.inr i)) (Sum.inr j)

/-- An upper block-triangular family `fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)` over a
finite switching alphabet `κ` is absolutely stable if and only if both diagonal block families `A`
and `C` are absolutely stable. -/
theorem isAbsolutelyStable_fromBlocks_zero₂₁_iff {κ ι₁ ι₂ : Type*} [Finite κ] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ)
    (B : κ → Matrix ι₁ ι₂ ℝ) (C : κ → Matrix ι₂ ι₂ ℝ) :
    IsAbsolutelyStable (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) ↔
      IsAbsolutelyStable A ∧ IsAbsolutelyStable C := by
  refine ⟨fun h ↦ ⟨isAbsolutelyStable_iff.mpr fun σ ↦
      ((isAbsolutelyStable_iff.mp h) σ).of_fromBlocks_zero₂₁.1,
    isAbsolutelyStable_iff.mpr fun σ ↦
      ((isAbsolutelyStable_iff.mp h) σ).of_fromBlocks_zero₂₁.2⟩, fun ⟨hA, hC⟩ ↦ ?_⟩
  rw [isAbsolutelyStable_iff]
  rcases isEmpty_or_nonempty κ with hempty | hne_κ
  · intro σ; exact IsEmpty.elim hempty (σ 0)
  · obtain ⟨K₁, hK₁_pos, q₁, ⟨hq₁0, hq₁1⟩, hbA⟩ :=
      exists_matrixEntrySum_exp_decay_of_isAbsolutelyStable hA
    obtain ⟨K₂, hK₂_pos, q₂, ⟨hq₂0, hq₂1⟩, hbC⟩ :=
      exists_matrixEntrySum_exp_decay_of_isAbsolutelyStable hC
    let q : ℝ := max q₁ q₂
    have hq0 : 0 < q := lt_of_lt_of_le hq₁0 (le_max_left _ _)
    have hq1 : q < 1 := max_lt hq₁1 hq₂1
    cases nonempty_fintype κ
    let Bmax : ℝ := ∑ k : κ, matrixEntrySum (B k) + 1
    have hBmax_pos : 0 < Bmax :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ matrixEntrySum_nonneg (B k)) zero_lt_one
    have hB_le : ∀ k : κ, matrixEntrySum (B k) ≤ Bmax := fun k ↦
      (Finset.single_le_sum (fun k' _ ↦ matrixEntrySum_nonneg (B k')) (Finset.mem_univ k)).trans
        (by dsimp [Bmax]; linarith)
    intro σ; rw [isSwitchedStableAt_iff]
    have hD_succ : Tendsto (fun n : ℕ ↦ upperCornerProd A B C σ (n + 1)) atTop (𝓝 0) := by
      refine tendsto_zero_of_matrixEntrySum_tendsto_zero ?_
      have hsum_le : ∀ n : ℕ, matrixEntrySum (upperCornerProd A B C σ (n + 1)) ≤
          (K₁ * Bmax * K₂) * (((n : ℝ) + 1) * q ^ n) := fun n ↦ by
        rw [upperCornerProd_eq_sum]
        have hfin_sum : ∀ s : Finset ℕ, ∀ F : ℕ → Matrix ι₁ ι₂ ℝ,
            matrixEntrySum (∑ j ∈ s, F j) ≤ ∑ j ∈ s, matrixEntrySum (F j) := fun s F ↦ by
          induction s using Finset.induction with
          | empty => simp [matrixEntrySum]
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            linarith [matrixEntrySum_add_le (F a) (∑ x ∈ s, F x)]
        refine (hfin_sum _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range (n + 1),
            matrixEntrySum (switchedProd A (SymbolicDynamics.FullShift.shift (j + 1) σ)
              (n + 1 - 1 - j) * B (σ j) * switchedProd C σ j) ≤
              (K₁ * Bmax * K₂) * q ^ n := fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [show n + 1 - 1 - j = n - j by omega]
          have h1 := (hbA (SymbolicDynamics.FullShift.shift (j + 1) σ) (n - j)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₁0.le (le_max_left q₁ q₂) _) hK₁_pos.le)
          have h3 := (hbC σ j).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₂0.le (le_max_right q₁ q₂) _) hK₂_pos.le)
          exact ((matrixEntrySum_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (matrixEntrySum_mul_le _ _) (matrixEntrySum_nonneg _))).trans
            ((mul_le_mul (mul_le_mul h1 (hB_le (σ j)) (matrixEntrySum_nonneg _) (by positivity))
              h3 (matrixEntrySum_nonneg _) (by positivity)).trans_eq
              (by rw [show ((K₁ * q ^ (n - j)) * Bmax) * (K₂ * q ^ j) =
                (K₁ * Bmax * K₂) * (q ^ (n - j) * q ^ j) by ring, ← pow_add,
                Nat.sub_add_cancel (by omega)]))
        exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
      have hnq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (𝓝 0) :=
        (tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_inv₀ hq0).mpr hq1)).congr fun n ↦ by
          rw [pow_one, inv_pow, div_inv_eq_mul]
      have hsum_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n + q ^ n) atTop (𝓝 (0 + 0)) :=
        hnq_lim.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
      rw [add_zero] at hsum_lim
      have hrhs_lim := hsum_lim.const_mul (K₁ * Bmax * K₂); rw [mul_zero] at hrhs_lim
      exact squeeze_zero (fun _ ↦ matrixEntrySum_nonneg _) hsum_le (hrhs_lim.congr fun n ↦ by ring)
    have hD := (tendsto_add_atTop_iff_nat 1).mp hD_succ
    have hA_lim := isSwitchedStableAt_iff.mp (isAbsolutelyStable_iff.mp hA σ)
    have hC_lim := isSwitchedStableAt_iff.mp (isAbsolutelyStable_iff.mp hC σ)
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
    · simpa [switchedProd_fromBlocks_zero₂₁] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA_lim r₁) c₁
    · simpa [switchedProd_fromBlocks_zero₂₁] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hD r₁) c₂
    · simp [switchedProd_fromBlocks_zero₂₁]
    · simpa [switchedProd_fromBlocks_zero₂₁] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC_lim r₂) c₂

private lemma perronRoot_fromBlocks_zero₂₁ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁₁ : Matrix ι₁ ι₁ ℝ) (M₁₂ : Matrix ι₁ ι₂ ℝ) (M₂₂ : Matrix ι₂ ι₂ ℝ) :
    perronRoot (Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) = max (perronRoot M₁₁) (perronRoot M₂₂) := by
  classical
  have hmap : (Matrix.fromBlocks M₁₁ M₁₂ (0 : Matrix ι₂ ι₁ ℝ) M₂₂).map Complex.ofReal =
      Matrix.fromBlocks (M₁₁.map Complex.ofReal) (M₁₂.map Complex.ofReal) 0
        (M₂₂.map Complex.ofReal) := by
    ext r c; rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;> simp
  have hspec : spectrum ℂ ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofReal) =
      spectrum ℂ (M₁₁.map Complex.ofReal) ∪ spectrum ℂ (M₂₂.map Complex.ofReal) := by
    ext z
    rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fromBlocks_zero₂₁,
      Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  have hsup_max : ∀ x y : ℝ≥0∞, x ⊔ y = max x y := fun x y ↦
    le_antisymm (sup_le (le_max_left x y) (le_max_right x y)) (max_le le_sup_left le_sup_right)
  have hrad : spectralRadius ℂ ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofReal) =
      max (spectralRadius ℂ (M₁₁.map Complex.ofReal))
        (spectralRadius ℂ (M₂₂.map Complex.ofReal)) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      hspec, iSup_union, hsup_max]
  simp_rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
  rw [← ENNReal.ofReal_mono.map_max] at hrad
  have htoReal := congrArg ENNReal.toReal hrad
  rwa [ENNReal.toReal_ofReal (perronRoot_nonneg _),
    ENNReal.toReal_ofReal ((perronRoot_nonneg M₁₁).trans (le_max_left _ _))] at htoReal

private lemma maxWordPerronRoot_rpow_le_generalizedSpectralRadius {κ ι : Type*} [Finite κ]
    [Nonempty κ] [Fintype ι] [DecidableEq ι] (T : κ → Matrix ι ι ℝ) {n : ℕ} (hn : 1 ≤ n) :
    maxWordPerronRoot T n ^ (1 / (n : ℝ)) ≤ generalizedSpectralRadius T := by
  obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot T n
  rw [← hw]; exact perronRoot_finWordProd_rpow_le_generalizedSpectralRadius T hn w

/-- For an upper block-triangular family `fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)` over a
finite nonempty switching alphabet `κ`, the generalized spectral radius equals the maximum of the
generalized spectral radii of `A` and `C`. -/
theorem generalizedSpectralRadius_fromBlocks_zero₂₁ {κ ι₁ ι₂ : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (A : κ → Matrix ι₁ ι₁ ℝ)
    (B : κ → Matrix ι₁ ι₂ ℝ) (C : κ → Matrix ι₂ ι₂ ℝ) :
    generalizedSpectralRadius (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) =
      max (generalizedSpectralRadius A) (generalizedSpectralRadius C) := by
  let M : κ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)
  change generalizedSpectralRadius M =
    max (generalizedSpectralRadius A) (generalizedSpectralRadius C)
  have hword : ∀ {n : ℕ} (w : Fin n → κ), perronRoot (finWordProd M w) =
      max (perronRoot (finWordProd A w)) (perronRoot (finWordProd C w)) := fun w ↦ by
    obtain ⟨D, hD⟩ := finWordProd_fromBlocks_zero₂₁_exists A B C w
    rw [hD, perronRoot_fromBlocks_zero₂₁]
  have hmax_n : ∀ n : ℕ, maxWordPerronRoot M n =
      max (maxWordPerronRoot A n) (maxWordPerronRoot C n) := fun n ↦ by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot M n
      rw [← hw, hword w]; exact max_le_max (perronRoot_finWordProd_le_maxWordPerronRoot A w)
        (perronRoot_finWordProd_le_maxWordPerronRoot C w)
    · obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot A n
      exact hw ▸ (le_max_left _ _).trans ((hword w).symm.trans_le
        (perronRoot_finWordProd_le_maxWordPerronRoot M w))
    · obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot C n
      exact hw ▸ (le_max_right _ _).trans ((hword w).symm.trans_le
        (perronRoot_finWordProd_le_maxWordPerronRoot M w))
  have hrpow_max : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ∀ {p : ℝ}, 0 ≤ p →
      (max x y) ^ p = max (x ^ p) (y ^ p) := fun {x y} hx hy {p} hp ↦ (le_total x y).elim
    (fun h ↦ by rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow hx h hp)])
    (fun h ↦ by rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow hy h hp)])
  have hsup_le_M : ∀ {f : ℕ → ℝ},
      (∀ n : ℕ, f n ^ (1 / (n : ℝ)) ≤ max (maxWordPerronRoot A n ^ (1 / (n : ℝ)))
        (maxWordPerronRoot C n ^ (1 / (n : ℝ)))) →
      sSup ((fun n : ℕ ↦ f n ^ (1 / (n : ℝ))) '' Set.Ici 1) ≤ generalizedSpectralRadius M := by
    intro f hf
    refine csSup_le (Set.nonempty_Ici.image _) fun _ ⟨n, hn, hEq⟩ ↦ ?_
    dsimp only at hEq; rw [← hEq]
    exact (hf n).trans ((hrpow_max (maxWordPerronRoot_nonneg A n) (maxWordPerronRoot_nonneg C n)
      (by positivity)).symm.trans_le
      ((hmax_n n) ▸ maxWordPerronRoot_rpow_le_generalizedSpectralRadius M hn))
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [generalizedSpectralRadius_def]
    refine csSup_le (Set.nonempty_Ici.image _) fun _ ⟨n, hn, hEq⟩ ↦ ?_
    dsimp only at hEq; rw [← hEq, hmax_n n, hrpow_max (maxWordPerronRoot_nonneg A n)
      (maxWordPerronRoot_nonneg C n) (by positivity)]
    exact max_le_max (maxWordPerronRoot_rpow_le_generalizedSpectralRadius A hn)
      (maxWordPerronRoot_rpow_le_generalizedSpectralRadius C hn)
  · rw [generalizedSpectralRadius_def]; exact hsup_le_M fun _ ↦ le_max_left _ _
  · rw [generalizedSpectralRadius_def]; exact hsup_le_M fun _ ↦ le_max_right _ _

/-- For an upper block-triangular family `fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)` over a
finite nonempty switching alphabet `κ` and nonempty block indices `ι₁, ι₂`, the joint spectral
radius equals the maximum of the joint spectral radii of `A` and `C`. -/
theorem switchedJointSpectralRadius_fromBlocks_zero₂₁ {κ ι₁ ι₂ : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (A : κ → Matrix ι₁ ι₁ ℝ) (B : κ → Matrix ι₁ ι₂ ℝ) (C : κ → Matrix ι₂ ι₂ ℝ) :
    switchedJointSpectralRadius (fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)) =
      max (switchedJointSpectralRadius A) (switchedJointSpectralRadius C) := by
  let M : κ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := fun k ↦ Matrix.fromBlocks (A k) (B k) 0 (C k)
  change switchedJointSpectralRadius M =
    max (switchedJointSpectralRadius A) (switchedJointSpectralRadius C)
  have _ : Nonempty (ι₁ ⊕ ι₂) := ⟨Sum.inl ‹Nonempty ι₁›.some⟩
  refine eq_of_nonneg_of_forall_lt_iff (switchedJointSpectralRadius_nonneg M)
    ((switchedJointSpectralRadius_nonneg A).trans (le_max_left _ _)) fun r hr ↦ ?_
  have hsmul : (r⁻¹ • M) = fun k ↦ Matrix.fromBlocks ((r⁻¹ • A) k) ((r⁻¹ • B) k) 0
      ((r⁻¹ • C) k) := by
    ext k a b; rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;> simp [M]
  rw [switchedJointSpectralRadius_lt_iff_inv_smul M hr, max_lt_iff,
    switchedJointSpectralRadius_lt_iff_inv_smul A hr,
    switchedJointSpectralRadius_lt_iff_inv_smul C hr,
    hsmul, isAbsolutelyStable_fromBlocks_zero₂₁_iff]

/-- Algebraic block-triangularization of `S : κ → Matrix (Fin d) (Fin d) ℝ` under any common
invariant submodule `V : Submodule ℝ (Fin d → ℝ)`: setting `d₁ = Module.finrank ℝ V` and
`d₂ = d - d₁`, there exists `U : (Matrix (Fin d) (Fin d) ℝ)ˣ` whose first `d₁` columns span `V`
such that `U⁻¹.val * S k * U.val` is upper block-triangular with diagonal blocks `A k` and `C k`. -/
theorem exists_conj_units_fromBlocks_of_isCommonInvariantSubmodule {κ : Type*} {d : ℕ}
    (S : κ → Matrix (Fin d) (Fin d) ℝ) {V : Submodule ℝ (Fin d → ℝ)}
    (hV : IsCommonInvariantSubmodule S V) :
    let d₁ := Module.finrank ℝ V
    let e : Fin d₁ ⊕ Fin (d - d₁) ≃ Fin d := finSumFinEquiv.trans
      (finCongr (Nat.add_sub_of_le ((Submodule.finrank_le V).trans_eq (Module.finrank_fin_fun ℝ))))
    ∃ (U : (Matrix (Fin d) (Fin d) ℝ)ˣ)
      (A : κ → Matrix (Fin d₁) (Fin d₁) ℝ)
      (B : κ → Matrix (Fin d₁) (Fin (d - d₁)) ℝ)
      (C : κ → Matrix (Fin (d - d₁)) (Fin (d - d₁)) ℝ),
      Submodule.span ℝ
        (Set.range fun i : Fin d₁ ↦ fun r : Fin d ↦ U.val r (e (Sum.inl i))) = V ∧
      (∀ k : κ, U⁻¹.val * S k * U.val =
        Matrix.reindex e e (Matrix.fromBlocks (A k) (B k) 0 (C k))) ∧
      (∀ σ : ℕ → κ, IsSwitchedStableAt S σ → IsSwitchedStableAt A σ ∧ IsSwitchedStableAt C σ) := by
  intro d₁ e
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hadd : d₁ + Module.finrank ℝ W = d :=
    (Submodule.finrank_add_eq_of_isCompl hVW).trans (Module.finrank_fin_fun ℝ)
  let b₁ : Module.Basis (Fin d₁) ℝ V := Module.finBasis ℝ V
  let b₂ : Module.Basis (Fin (d - d₁)) ℝ W :=
    (Module.finBasis ℝ W).reindex (finCongr (by omega : Module.finrank ℝ W = d - d₁))
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    ((b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V W hVW)).reindex e
  let φ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).equiv b (Equiv.refl (Fin d))
  let U : (Matrix (Fin d) (Fin d) ℝ)ˣ :=
    ⟨LinearMap.toMatrix' φ.toLinearMap, LinearMap.toMatrix' φ.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, φ.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, φ.symm_comp, LinearMap.toMatrix'_id]⟩
  have hU_mv : ∀ x : Fin d → ℝ, U.val *ᵥ x = φ x := LinearMap.toMatrix'_mulVec φ.toLinearMap
  have hUinv_mv : ∀ x : Fin d → ℝ, U⁻¹.val *ᵥ x = φ.symm x :=
    LinearMap.toMatrix'_mulVec φ.symm.toLinearMap
  have hφ_single : ∀ i : Fin d₁, φ (Pi.single (e (Sum.inl i)) 1) = (b₁ i : Fin d → ℝ) := fun i ↦ by
    have hbasis : Pi.single (e (Sum.inl i)) (1 : ℝ) = Pi.basisFun ℝ (Fin d) (e (Sum.inl i)) :=
      (Pi.basisFun_apply ℝ (Fin d) (e (Sum.inl i))).symm
    rw [hbasis, Module.Basis.equiv_apply, Equiv.refl_apply]; simp [b]
  have hcol_eq : (fun i : Fin d₁ ↦ fun r : Fin d ↦ U.val r (e (Sum.inl i))) =
      fun i ↦ (b₁ i : Fin d → ℝ) := by
    ext i r
    have hmv := congrFun (hU_mv (Pi.single (e (Sum.inl i)) 1)) r
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hmv
    exact hmv.trans (congrFun (hφ_single i) r)
  have hspan : Submodule.span ℝ
      (Set.range fun i : Fin d₁ ↦ fun r : Fin d ↦ U.val r (e (Sum.inl i))) = V := by
    rw [hcol_eq]
    have hrng : (Set.range fun i : Fin d₁ ↦ (b₁ i : Fin d → ℝ)) = V.subtype '' Set.range b₁ := by
      ext x; simp
    rw [hrng, ← Submodule.map_span, b₁.span_eq, Submodule.map_top, Submodule.range_subtype]
  let M : κ → Matrix (Fin d₁ ⊕ Fin (d - d₁)) (Fin d₁ ⊕ Fin (d - d₁)) ℝ :=
    fun k ↦ Matrix.reindex e.symm e.symm (U⁻¹.val * S k * U.val)
  have hM₂₁ : ∀ k : κ, (M k).toBlocks₂₁ = 0 := fun k ↦ by
    ext j i
    change (U⁻¹.val * S k * U.val) (e (Sum.inr j)) (e (Sum.inl i)) = 0
    have hentry : (U⁻¹.val * S k * U.val) (e (Sum.inr j)) (e (Sum.inl i)) =
        φ.symm (S k *ᵥ (b₁ i : Fin d → ℝ)) (e (Sum.inr j)) := by
      have hmv : ((U⁻¹.val * S k * U.val) *ᵥ Pi.single (e (Sum.inl i)) 1) (e (Sum.inr j)) =
          (U⁻¹.val * S k * U.val) (e (Sum.inr j)) (e (Sum.inl i)) := by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
      rw [← hmv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mv,
        hφ_single i, hUinv_mv]
    rw [hentry]
    let y : V := ⟨S k *ᵥ (b₁ i : Fin d → ℝ), hV k _ (b₁ i).property⟩
    have hy_sum : (y : Fin d → ℝ) =
        ∑ t : Fin d₁, b₁.repr y t • φ (Pi.single (e (Sum.inl t)) 1) := by
      have hrep := congrArg (V.subtype : V →ₗ[ℝ] (Fin d → ℝ)) (b₁.sum_repr y).symm
      rw [map_sum] at hrep
      exact hrep.trans (Finset.sum_congr rfl fun t _ ↦ by
        rw [LinearMap.map_smul, Submodule.coe_subtype, hφ_single t])
    change φ.symm (y : Fin d → ℝ) (e (Sum.inr j)) = 0
    rw [hy_sum, map_sum]
    simp only [Finset.sum_apply, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Pi.single_eq_of_ne (fun h ↦ by simpa using e.injective h), mul_zero]
  let A : κ → Matrix (Fin d₁) (Fin d₁) ℝ := fun k ↦ (M k).toBlocks₁₁
  let B : κ → Matrix (Fin d₁) (Fin (d - d₁)) ℝ := fun k ↦ (M k).toBlocks₁₂
  let C : κ → Matrix (Fin (d - d₁)) (Fin (d - d₁)) ℝ := fun k ↦ (M k).toBlocks₂₂
  have hconj : ∀ k : κ,
      U⁻¹.val * S k * U.val = Matrix.reindex e e (Matrix.fromBlocks (A k) (B k) 0 (C k)) := by
    intro k
    have hfb := (Matrix.fromBlocks_toBlocks (M k)).symm; rw [hM₂₁ k] at hfb
    rw [← hfb]; ext r c; simp [M]
  refine ⟨U, A, B, C, hspan, hconj, fun σ hσ ↦ ?_⟩
  have hconj_σ := (isSwitchedStableAt_conj_units U S σ).mpr hσ
  rw [funext hconj, isSwitchedStableAt_reindex] at hconj_σ
  exact hconj_σ.of_fromBlocks_zero₂₁

/-- **Block-Triangular Decomposition Under Common Invariant Subspaces**: if a finite nonempty
matrix family `S : κ → Matrix (Fin d) (Fin d) ℝ` admits a proper nonzero common invariant submodule
`V` (`0 < d₁` and `d₁ < d` where `d₁ = Module.finrank ℝ V`), then choosing an invertible basis
matrix `U : (Matrix (Fin d) (Fin d) ℝ)ˣ` whose first `d₁` columns span `V` puts
`U⁻¹.val * S k * U.val` in upper block-triangular form with diagonal blocks `A` on `Fin d₁` and `C`
on `Fin (d - d₁)` satisfying:
1. `IsSwitchedStableAt S σ → IsSwitchedStableAt A σ ∧ IsSwitchedStableAt C σ`, and
   `IsAbsolutelyStable S ↔ IsAbsolutelyStable A ∧ IsAbsolutelyStable C`;
2. `generalizedSpectralRadius S = max (generalizedSpectralRadius A) (generalizedSpectralRadius C)`
   and `switchedJointSpectralRadius S =`
   `max (switchedJointSpectralRadius A) (switchedJointSpectralRadius C)`. -/
theorem exists_blockTriangular_of_isCommonInvariantSubmodule {κ : Type*} [Finite κ] [Nonempty κ]
    {d : ℕ} (S : κ → Matrix (Fin d) (Fin d) ℝ) {V : Submodule ℝ (Fin d → ℝ)}
    (hV : IsCommonInvariantSubmodule S V) (hd₁_pos : 0 < Module.finrank ℝ V)
    (hd₁_lt : Module.finrank ℝ V < d) :
    let d₁ := Module.finrank ℝ V
    let e : Fin d₁ ⊕ Fin (d - d₁) ≃ Fin d :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd₁_lt.le))
    ∃ (U : (Matrix (Fin d) (Fin d) ℝ)ˣ)
      (A : κ → Matrix (Fin d₁) (Fin d₁) ℝ)
      (B : κ → Matrix (Fin d₁) (Fin (d - d₁)) ℝ)
      (C : κ → Matrix (Fin (d - d₁)) (Fin (d - d₁)) ℝ),
      Submodule.span ℝ
        (Set.range fun i : Fin d₁ ↦ fun r : Fin d ↦ U.val r (e (Sum.inl i))) = V ∧
      (∀ k : κ, U⁻¹.val * S k * U.val =
        Matrix.reindex e e (Matrix.fromBlocks (A k) (B k) 0 (C k))) ∧
      (∀ σ : ℕ → κ, IsSwitchedStableAt S σ → IsSwitchedStableAt A σ ∧ IsSwitchedStableAt C σ) ∧
      (IsAbsolutelyStable S ↔ IsAbsolutelyStable A ∧ IsAbsolutelyStable C) ∧
      generalizedSpectralRadius S =
        max (generalizedSpectralRadius A) (generalizedSpectralRadius C) ∧
      switchedJointSpectralRadius S =
        max (switchedJointSpectralRadius A) (switchedJointSpectralRadius C) := by
  intro d₁ e
  obtain ⟨U, A, B, C, hspan, hconj, hstab_at⟩ :=
    exists_conj_units_fromBlocks_of_isCommonInvariantSubmodule S hV
  have _ : Nonempty (Fin d₁) := Fin.pos_iff_nonempty.mp hd₁_pos
  have _ : Nonempty (Fin (d - d₁)) := Fin.pos_iff_nonempty.mp (Nat.sub_pos_of_lt hd₁_lt)
  have hfun : (fun k ↦ U⁻¹.val * S k * U.val) =
      fun k ↦ Matrix.reindex e e (Matrix.fromBlocks (A k) (B k) 0 (C k)) := funext hconj
  refine ⟨U, A, B, C, hspan, hconj, hstab_at, ?_, ?_, ?_⟩
  · rw [← isAbsolutelyStable_conj_units U S, hfun, isAbsolutelyStable_reindex,
      isAbsolutelyStable_fromBlocks_zero₂₁_iff]
  · rw [← generalizedSpectralRadius_conj_units U S, hfun, generalizedSpectralRadius_reindex,
      generalizedSpectralRadius_fromBlocks_zero₂₁]
  · rw [← switchedJointSpectralRadius_conj_units U S, hfun, switchedJointSpectralRadius_reindex,
      switchedJointSpectralRadius_fromBlocks_zero₂₁]

private lemma exists_proper_finrank_of_not_isIrreducibleFamily {κ : Type*} {d : ℕ}
    {S : κ → Matrix (Fin d) (Fin d) ℝ} (hnot : ¬ IsIrreducibleFamily S) :
    ∃ V : Submodule ℝ (Fin d → ℝ),
      IsCommonInvariantSubmodule S V ∧ 0 < Module.finrank ℝ V ∧ Module.finrank ℝ V < d := by
  rw [isIrreducibleFamily_iff] at hnot; push Not at hnot
  obtain ⟨V, hV_inv, hV_bot, hV_top⟩ := hnot
  have hd_pos : 0 < Module.finrank ℝ V :=
    Nat.pos_of_ne_zero fun h0 ↦ hV_bot (Submodule.finrank_eq_zero.mp h0)
  have hd_le : Module.finrank ℝ V ≤ d :=
    (Submodule.finrank_le V).trans_eq (Module.finrank_fin_fun ℝ)
  exact ⟨V, hV_inv, hd_pos, lt_of_le_of_ne hd_le fun heq ↦
    hV_top (Submodule.eq_top_of_finrank_eq (heq.trans (Module.finrank_fin_fun ℝ).symm))⟩

end BlockTriangular

/-! ### 3. Barabanov--Elsner extremal norm and boundedness of irreducible families -/

section ElsnerNorm

private lemma matrixOpNorm_switchedProd_le_one {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : κ → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) (σ : ℕ → κ) (n : ℕ) :
    v.matrixOpNorm (switchedProd S σ n) ≤ 1 := by
  induction n with
  | zero => rw [switchedProd_zero, v.matrixOpNorm_le_iff hv0 zero_le_one]; intro x; simp
  | succ n ih =>
    rw [switchedProd_succ]
    exact (v.matrixOpNorm_mul_le hv0 _ _).trans
      ((mul_le_mul (hS (σ n)) ih (v.matrixOpNorm_nonneg hv0 _) zero_le_one).trans_eq (mul_one 1))

private lemma matrixOpNorm_finWordProd_le_one {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : κ → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) {l : ℕ} (w : Fin l → κ) :
    v.matrixOpNorm (finWordProd S w) ≤ 1 := by
  induction l with
  | zero => rw [finWordProd_zero, v.matrixOpNorm_le_iff hv0 zero_le_one]; intro x; simp
  | succ l ih =>
    rw [finWordProd_succ]
    exact (v.matrixOpNorm_mul_le hv0 _ _).trans
      ((mul_le_mul (hS _) (ih (Fin.init w)) (v.matrixOpNorm_nonneg hv0 _) zero_le_one).trans_eq
        (mul_one 1))

/-- If there exists a vector norm `v` on `ι → ℝ` under which every mode `S k` has induced operator
norm at most `1`, then `S` is uniformly product-bounded. -/
theorem isProductBounded_of_exists_seminorm_matrixOpNorm_le_one {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : κ → Matrix ι ι ℝ}
    (hv : ∃ v : Seminorm ℝ (ι → ℝ), (∀ x, v x = 0 → x = 0) ∧ ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) :
    IsProductBounded S := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨v, hv0, hS⟩ := hv
  obtain ⟨C, hC⟩ := ((v.isCompact_setOf_matrixOpNorm_le_one hv0).image continuous_norm).bddAbove
  rw [isProductBounded_iff_exists_bound]
  exact ⟨C, fun σ n ↦ hC ⟨switchedProd S σ n, matrixOpNorm_switchedProd_le_one hv0 hS σ n, rfl⟩⟩

private lemma exists_convergent_normalized_seminorm_seq {ι : Type*} [Fintype ι]
    (f : ℕ → Seminorm ℝ (ι → ℝ)) (u : ℕ → ι → ℝ)
    (hu_sph : ∀ m : ℕ, u m ∈ Metric.sphere (0 : ι → ℝ) 1)
    (hf_um : ∀ m : ℕ, f m (u m) = 1) (hf_le : ∀ (m : ℕ) (x : ι → ℝ), f m x ≤ ‖x‖) :
    ∃ (v : Seminorm ℝ (ι → ℝ)) (uStar : ι → ℝ) (sub : ℕ → ℕ),
      StrictMono sub ∧ v uStar = 1 ∧
      ∀ x : ι → ℝ, Tendsto (fun k ↦ f (sub k) x) atTop (𝓝 (v x)) := by
  have hf_lip : ∀ (m : ℕ) (x y : ι → ℝ), |f m x - f m y| ≤ ‖x - y‖ :=
    fun m x y ↦ (abs_sub_map_le_sub (f m) x y).trans (hf_le m (x - y))
  let B : Type _ := Metric.closedBall (0 : ι → ℝ) 1
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ι → ℝ) 1)
  let F : ℕ → B →ᵇ ℝ := fun m ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : B ↦ f m x.val, (f m).continuous_of_fintype.comp continuous_subtypeVal⟩
  have hF_in : ∀ (g : B →ᵇ ℝ) (x : B), g ∈ Set.range F → g x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ x ⟨m, rfl⟩
    have hx1 : ‖x.val‖ ≤ 1 := by
        have hx := Metric.mem_closedBall.mp x.property; rwa [dist_zero_right] at hx
    exact ⟨apply_nonneg (f m) x.val, (hf_le m x.val).trans hx1⟩
  have hF_equi : Equicontinuous ((↑) : Set.range F → B → ℝ) := fun x₀ ↦
    Metric.equicontinuousAt_iff_pair.mpr fun ε hε ↦
      ⟨Metric.ball x₀ (ε / 2), Metric.ball_mem_nhds x₀ (half_pos hε), by
        rintro y hy z hz ⟨_, m, rfl⟩; rw [Real.dist_eq]
        exact (hf_lip m y.val z.val).trans_lt ((Subtype.dist_eq y z).symm.trans_lt
          ((dist_triangle y x₀ z).trans_lt ((add_lt_add (Metric.mem_ball.mp hy)
            (Metric.mem_ball'.mp hz)).trans_eq (add_halves ε))))⟩
  have hcpt_cl := BoundedContinuousFunction.arzela_ascoli (Set.Icc (0 : ℝ) 1) isCompact_Icc
    (Set.range F) hF_in hF_equi
  obtain ⟨G, _, φ, hφ_mono, hφ_lim⟩ :=
    hcpt_cl.isSeqCompact fun m ↦ subset_closure (Set.mem_range_self m)
  obtain ⟨uStar, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).isSeqCompact fun j ↦ hu_sph (φ j)
  let sub : ℕ → ℕ := φ ∘ ψ
  have hF_sub : Tendsto (F ∘ sub) atTop (𝓝 G) := hφ_lim.comp hψ_mono.tendsto_atTop
  let scale : (ι → ℝ) → ℝ := fun x ↦ max ‖x‖ 1
  have hscale_pos : ∀ x : ι → ℝ, 0 < scale x :=
    fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let unitPt : (ι → ℝ) → B := fun x ↦ ⟨(scale x)⁻¹ • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hscale_pos x).le)]
    exact (inv_mul_le_iff₀ (hscale_pos x)).mpr (by simp [scale])⟩
  let vFun : (ι → ℝ) → ℝ := fun x ↦ scale x * G (unitPt x)
  have hpt_lim : ∀ x : ι → ℝ, Tendsto (fun k ↦ f (sub k) x) atTop (𝓝 (vFun x)) := fun x ↦ by
    have heval : Tendsto (fun k ↦ F (sub k) (unitPt x)) atTop (𝓝 (G (unitPt x))) := by
      rw [Metric.tendsto_nhds] at hF_sub ⊢
      exact fun ε hε ↦ (hF_sub ε hε).mono fun _ hk ↦
        (BoundedContinuousFunction.dist_coe_le_dist (unitPt x)).trans_lt hk
    refine (heval.const_mul (scale x)).congr fun k ↦ ?_
    change scale x * f (sub k) ((scale x)⁻¹ • x) = f (sub k) x
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hscale_pos x).le), ← mul_assoc,
      mul_inv_cancel₀ (hscale_pos x).ne', one_mul]
  let v : Seminorm ℝ (ι → ℝ) := Seminorm.ofSMulLE vFun
    (tendsto_nhds_unique (hpt_lim 0) (by simp only [map_zero]; exact tendsto_const_nhds))
    (fun x y ↦ le_of_tendsto_of_tendsto (hpt_lim (x + y)) ((hpt_lim x).add (hpt_lim y))
      (Eventually.of_forall fun k ↦ map_add_le_add (f (sub k)) x y))
    (fun c x ↦ le_of_tendsto_of_tendsto (hpt_lim (c • x)) ((hpt_lim x).const_mul ‖c‖)
      (Eventually.of_forall fun k ↦ (map_smul_eq_mul (f (sub k)) c x).le))
  have hv_eq : ∀ x : ι → ℝ, v x = vFun x := fun _ ↦ rfl
  have hv_uStar : v uStar = 1 := by
    have h1 : Tendsto (fun k ↦ ‖u (sub k) - uStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
    have h2 : Tendsto (fun k ↦ |f (sub k) uStar - v uStar|) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, ← hv_eq] using
        tendsto_iff_norm_sub_tendsto_zero.mp (hpt_lim uStar)
    have hdiff : Tendsto (fun _ : ℕ ↦ |1 - v uStar|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun k ↦ (by rw [← hf_um (sub k)]; ring_nf :
          |1 - v uStar| = |(f (sub k) (u (sub k)) - f (sub k) uStar) +
            (f (sub k) uStar - v uStar)|).trans_le
          ((abs_add_le _ _).trans (add_le_add (hf_lip (sub k) _ _) le_rfl)))
        (by simpa using h1.add h2)
    linarith [abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff)]
  exact ⟨v, uStar, sub, hφ_mono.comp hψ_mono, hv_uStar, hpt_lim⟩

/-- **Barabanov--Elsner Extremal Norm Lemma**: if `S : κ → Matrix ι ι ℝ` over a finite nonempty
switching alphabet `κ` and nonempty finite index type `ι` is irreducible and satisfies
`switchedJointSpectralRadius S = 1`, then there exists a vector norm `v` on `ι → ℝ`
(`v x = 0 → x = 0`) such that `v.matrixOpNorm (S k) ≤ 1` for every `k : κ`. -/
theorem exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily {κ ι : Type*} [Finite κ]
    [Nonempty κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : κ → Matrix ι ι ℝ}
    (hS : IsIrreducibleFamily S) (hρ : switchedJointSpectralRadius S = 1) :
    ∃ v : Seminorm ℝ (ι → ℝ), (∀ x, v x = 0 → x = 0) ∧ ∀ k : κ, v.matrixOpNorm (S k) ≤ 1 := by
  let r : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 1)
  have hr_gt : ∀ m : ℕ, 1 < r m := fun m ↦ lt_add_of_pos_right 1 (by positivity)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ zero_lt_one.trans (hr_gt m)
  have hpb : ∀ m : ℕ, IsProductBounded ((r m)⁻¹ • S) := fun m ↦
    IsAbsolutelyStable.isProductBounded <| by
      rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one,
        switchedJointSpectralRadius_smul, hρ, mul_one, abs_of_pos (inv_pos.mpr (hr_pos m))]
      exact inv_lt_one_of_one_lt₀ (hr_gt m)
  let ν : ℕ → Seminorm ℝ (ι → ℝ) := fun m ↦ (hpb m).extremalSeminorm
  have hν_step : ∀ (m : ℕ) (k : κ) (x : ι → ℝ), ν m (S k *ᵥ x) ≤ r m * ν m x := fun m k x ↦ by
    have hle := (hpb m).extremalSeminorm_mulVec_le k x
    change ν m (((r m)⁻¹ • S) k *ᵥ x) ≤ ν m x at hle
    rw [Pi.smul_apply, smul_mulVec, map_smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos m).le)] at hle
    exact (inv_mul_le_iff₀ (hr_pos m)).mp hle
  let sph : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he₀_norm : ‖(Pi.single i₀ (1 : ℝ) : ι → ℝ)‖ = 1 := by
    refine le_antisymm ?_ (by simpa using norm_le_pi_norm (Pi.single i₀ (1 : ℝ) : ι → ℝ) i₀)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; rcases eq_or_ne j i₀ with rfl | hj <;> simp [*]
  have hex_max : ∀ m : ℕ, ∃ u ∈ sph, IsMaxOn (ν m) sph u := fun m ↦
    (isCompact_sphere (0 : ι → ℝ) 1).exists_isMaxOn ⟨Pi.single i₀ 1, by simp [he₀_norm]⟩
      (ν m).continuous_of_fintype.continuousOn
  choose u hu_sph hu_max using hex_max
  have hμ_pos : ∀ m : ℕ, 0 < ν m (u m) := fun m ↦ by
    have hum_ne : u m ≠ 0 := fun h0 ↦ by
      have hn : ‖u m‖ = 1 := by simpa [sph] using hu_sph m
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    exact lt_of_le_of_ne (apply_nonneg (ν m) (u m)) fun h0 ↦
      hum_ne (((hpb m).extremalSeminorm_eq_zero_iff).mp h0.symm)
  let f : ℕ → Seminorm ℝ (ι → ℝ) := fun m ↦ Seminorm.ofSMulLE (fun x ↦ (ν m (u m))⁻¹ * ν m x)
    (by simp) (fun x y ↦ (mul_le_mul_of_nonneg_left (map_add_le_add (ν m) x y)
      (inv_nonneg.mpr (hμ_pos m).le)).trans_eq (mul_add _ _ _))
    (fun c x ↦ by rw [map_smul_eq_mul]; exact le_of_eq (by ring))
  have hf_apply : ∀ (m : ℕ) (x : ι → ℝ), f m x = (ν m (u m))⁻¹ * ν m x := fun _ _ ↦ rfl
  have hf_um : ∀ m : ℕ, f m (u m) = 1 := fun m ↦ by rw [hf_apply, inv_mul_cancel₀ (hμ_pos m).ne']
  have hf_le : ∀ (m : ℕ) (x : ι → ℝ), f m x ≤ ‖x‖ := fun m x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmax : ν m (‖x‖⁻¹ • x) ≤ ν m (u m) :=
        hu_max m (by simp [sph, norm_smul, inv_mul_cancel₀ hnx.ne'])
      have h1 : f m (‖x‖⁻¹ • x) ≤ 1 := by
        rw [hf_apply]; exact (inv_mul_le_iff₀ (hμ_pos m)).mpr (by rw [mul_one]; exact hmax)
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)] at h1
      have h2 := (inv_mul_le_iff₀ hnx).mp h1; rwa [mul_one] at h2
  obtain ⟨v, uStar, sub, hsub_mono, hv_uStar, hpt_lim⟩ :=
    exists_convergent_normalized_seminorm_seq f u hu_sph hf_um hf_le
  have hv_step : ∀ (k : κ) (x : ι → ℝ), v (S k *ᵥ x) ≤ v x := fun k x ↦ by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have hr_lim : Tendsto (fun j ↦ r (sub j)) atTop (𝓝 1) := h1.comp hsub_mono.tendsto_atTop
    have hrhs := hr_lim.mul (hpt_lim x); rw [one_mul] at hrhs
    refine le_of_tendsto_of_tendsto (hpt_lim (S k *ᵥ x)) hrhs (Eventually.of_forall fun j ↦ ?_)
    dsimp only; rw [hf_apply, hf_apply]
    exact (mul_le_mul_of_nonneg_left (hν_step (sub j) k x)
      (inv_nonneg.mpr (hμ_pos (sub j)).le)).trans_eq (by ring)
  let Z : Submodule ℝ (ι → ℝ) :=
    { carrier := {x | v x = 0}
      zero_mem' := map_zero v
      add_mem' := fun {x y} hx hy ↦ le_antisymm
        ((map_add_le_add v x y).trans_eq (by change v x + v y = 0; rw [hx, hy, add_zero]))
        (apply_nonneg v _)
      smul_mem' := fun c {x} hx ↦ by change v (c • x) = 0; rw [map_smul_eq_mul, hx, mul_zero] }
  have hZ_inv : IsCommonInvariantSubmodule S Z := fun k x hx ↦
    le_antisymm ((hv_step k x).trans_eq hx) (apply_nonneg v _)
  have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ by
    have hu0 : v uStar = 0 := show uStar ∈ Z by rw [htop]; exact Submodule.mem_top
    linarith [hv_uStar]
  have hZ_bot : Z = ⊥ := (hS Z hZ_inv).resolve_right hZ_ne_top
  have hv0 : ∀ x : ι → ℝ, v x = 0 → x = 0 := fun x hx ↦ by
    have hmem : x ∈ Z := hx; rwa [hZ_bot, Submodule.mem_bot] at hmem
  exact ⟨v, hv0, fun k ↦ (v.matrixOpNorm_le_iff hv0 zero_le_one).mpr fun x ↦
    by rw [one_mul]; exact hv_step k x⟩

/-- Every irreducible finite nonempty matrix family on a nonempty finite-dimensional space with
`switchedJointSpectralRadius S = 1` is uniformly product-bounded. -/
theorem IsIrreducibleFamily.isProductBounded_of_switchedJointSpectralRadius_eq_one {κ ι : Type*}
    [Finite κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : κ → Matrix ι ι ℝ}
    (hS : IsIrreducibleFamily S) (hρ : switchedJointSpectralRadius S = 1) :
    IsProductBounded S :=
  isProductBounded_of_exists_seminorm_matrixOpNorm_le_one
    (exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily hS hρ)

private lemma isAbsolutelyStable_of_forall_perronRoot_zero_card_one {κ : Type*} {m : ℕ}
    (hm : m = 1) {T : κ → Matrix (Fin m) (Fin m) ℝ} (hT : ∀ k : κ, perronRoot (T k) = 0) :
    IsAbsolutelyStable T := by
  subst hm
  have hT0 : ∀ k : κ, T k = 0 := fun k ↦ by
    have hspec : ((T k 0 0 : ℝ) : ℂ) ∈ spectrum ℂ ((T k).map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    have hle : (‖((T k 0 0 : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (perronRoot (T k)) := by
      rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le _ hspec le_rfl
    rw [hT k, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero,
      Complex.ofReal_eq_zero] at hle
    ext i j; fin_cases i; fin_cases j; exact hle
  rw [isAbsolutelyStable_iff]; intro σ
  rw [isSwitchedStableAt_iff, ← tendsto_add_atTop_iff_nat 1]
  exact tendsto_const_nhds.congr fun n ↦ by rw [switchedProd_succ, hT0 (σ n), Matrix.zero_mul]

/-- Non-vacuity benchmark: the alternating matrix-unit pair `finTwoNilpotentSwitchPair` on `ℝ²`
(which satisfies `switchedJointSpectralRadius finTwoNilpotentSwitchPair = 1`) is irreducible. -/
theorem isIrreducibleFamily_finTwoNilpotentSwitchPair :
    IsIrreducibleFamily finTwoNilpotentSwitchPair := by
  by_contra hnot
  obtain ⟨V, hV_inv, hd₁_pos, hd₁_lt⟩ := exists_proper_finrank_of_not_isIrreducibleFamily hnot
  obtain ⟨U, A, B, C, -, hconj, -, habs_iff, -, -⟩ :=
    exists_blockTriangular_of_isCommonInvariantSubmodule finTwoNilpotentSwitchPair hV_inv
      hd₁_pos hd₁_lt
  have hpr0 : ∀ k : Fin 2, max (perronRoot (A k)) (perronRoot (C k)) = 0 := fun k ↦ by
    have hc := congrArg perronRoot (hconj k)
    rw [perronRoot_conj_units, perronRoot_reindex, perronRoot_fromBlocks_zero₂₁] at hc
    rw [← hc]; fin_cases k
    · exact perronRoot_finTwoNilpotentSwitchPair_modes.1
    · exact perronRoot_finTwoNilpotentSwitchPair_modes.2
  have hA0 : ∀ k : Fin 2, perronRoot (A k) = 0 := fun k ↦
    le_antisymm ((le_max_left _ _).trans_eq (hpr0 k)) (perronRoot_nonneg _)
  have hC0 : ∀ k : Fin 2, perronRoot (C k) = 0 := fun k ↦
    le_antisymm ((le_max_right _ _).trans_eq (hpr0 k)) (perronRoot_nonneg _)
  exact not_isAbsolutelyStable_finTwoNilpotentSwitchPair (habs_iff.mpr
    ⟨isAbsolutelyStable_of_forall_perronRoot_zero_card_one (by omega) hA0,
      isAbsolutelyStable_of_forall_perronRoot_zero_card_one (by omega) hC0⟩)

end ElsnerNorm

/-! ### 4. Recurrent realization of absolute stability -/

section RecurrentRealization

/-- Agreement between `Matrix.switchedProd` and `Dynamics.matrixCocycle` over the symbolic shift
`SymbolicDynamics.FullShift.shift 1` with zero-coordinate generator `ξ ↦ S (ξ 0)`. -/
theorem switchedProd_eq_matrixCocycle {κ ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (S : κ → Matrix ι ι R) (σ : ℕ → κ) (n : ℕ) :
    switchedProd S σ n =
      Dynamics.matrixCocycle (SymbolicDynamics.FullShift.shift (1 : ℕ)) (fun ξ ↦ S (ξ 0)) n σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [switchedProd_succ, Dynamics.matrixCocycle_succ,
      SymbolicDynamics.FullShift.shift_one_iterate, SymbolicDynamics.FullShift.shift_apply,
      Nat.add_zero, ih]

private lemma exists_finWordProd_matrixOpNorm_eq_one_of_jsr_eq_one {κ ι : Type*} [Finite κ]
    [Nonempty κ] [Fintype ι] [DecidableEq ι] [Nonempty ι] {T : κ → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hT_le : ∀ k : κ, v.matrixOpNorm (T k) ≤ 1) (hρ : switchedJointSpectralRadius T = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : Fin m → κ, v.matrixOpNorm (finWordProd T w) = 1 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
  cases nonempty_fintype κ
  obtain ⟨w₀, _, hw₀_max⟩ := Finset.univ.exists_max_image
    (fun w : Fin m → κ ↦ v.matrixOpNorm (finWordProd T w)) Finset.univ_nonempty
  refine ⟨w₀, le_antisymm (matrixOpNorm_finWordProd_le_one hv0 hT_le w₀) ?_⟩
  by_contra! hlt
  let γ : ℝ := v.matrixOpNorm (finWordProd T w₀)
  have hγ0 : 0 ≤ γ := v.matrixOpNorm_nonneg hv0 _
  have hpow_le : ∀ (q : ℕ) (ξ : ℕ → κ), v.matrixOpNorm (switchedProd T ξ (q * m)) ≤ γ ^ q := by
    intro q; induction q with
    | zero => intro ξ; simpa using matrixOpNorm_switchedProd_le_one hv0 hT_le ξ 0
    | succ q ih =>
      intro ξ; rw [Nat.succ_mul, add_comm, switchedProd_add]
      have hhead : v.matrixOpNorm
          (switchedProd T (SymbolicDynamics.FullShift.shift (q * m) ξ) m) ≤ γ := by
        rw [switchedProd_eq_finWordProd]; exact hw₀_max _ (Finset.mem_univ _)
      exact (v.matrixOpNorm_mul_le hv0 _ _).trans
        ((mul_le_mul hhead (ih ξ) (v.matrixOpNorm_nonneg hv0 _) hγ0).trans_eq (pow_succ' γ q).symm)
  have habs : IsAbsolutelyStable T := isAbsolutelyStable_iff.mpr fun σ ↦ by
    rw [isSwitchedStableAt_iff, v.tendsto_zero_iff_matrixOpNorm_tendsto_zero hv0]
    have hdiv : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
      tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
        ⟨B * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm_pos).mpr hn⟩
    refine squeeze_zero (fun _ ↦ v.matrixOpNorm_nonneg hv0 _) (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hlt).comp hdiv)
    conv_lhs => rw [← Nat.mod_add_div n m, mul_comm m (n / m)]
    rw [switchedProd_add]
    exact (v.matrixOpNorm_mul_le hv0 _ _).trans
      ((mul_le_mul (matrixOpNorm_switchedProd_le_one hv0 hT_le _ _) (hpow_le (n / m) σ)
        (v.matrixOpNorm_nonneg hv0 _) zero_le_one).trans_eq (one_mul _))
  linarith [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one.mp habs]

private lemma isSwitchedStableAt_smul_of_pos {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : IsSwitchedStableAt S σ) : IsSwitchedStableAt (c • S) σ := by
  open scoped Matrix.Norms.L2Operator in
  have hsp : ∀ n : ℕ, switchedProd (c • S) σ n = (c ^ n) • switchedProd S σ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [switchedProd_succ, switchedProd_succ, Pi.smul_apply, ih, smul_mul_smul_comm, ← pow_succ']
  rw [isSwitchedStableAt_iff_l2_opNorm] at h ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
  rw [hsp, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0 n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1)

private lemma exists_isRecurrentPt_matrixOpNorm_eq_one {κ ι : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] [Finite κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : κ → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hT_le : ∀ k : κ, v.matrixOpNorm (T k) ≤ 1) (hT_jsr : switchedJointSpectralRadius T = 1) :
    ∃ σStar : ℕ → κ, Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σStar ∧
      ∀ n ≥ 1, v.matrixOpNorm (switchedProd T σStar n) = 1 := by
  choose w hw using fun m : ℕ ↦
    exists_finWordProd_matrixOpNorm_eq_one_of_jsr_eq_one hv0 hT_le hT_jsr (Nat.succ_pos m)
  let τSeq : ℕ → ℕ → κ := fun m idx ↦
    if hlt : idx < m + 1 then w m ⟨idx, hlt⟩ else Classical.arbitrary κ
  have hτ_full : ∀ m : ℕ, v.matrixOpNorm (switchedProd T (τSeq m) (m + 1)) = 1 := fun m ↦ by
    rw [switchedProd_eq_finWordProd]
    have hweq : (fun i : Fin (m + 1) ↦ τSeq m i.val) = w m := by
      ext ⟨idx, hidx⟩; dsimp only [τSeq]; rw [dite_eq_left_of_eq_true (eq_true hidx)]
    rw [hweq, hw m]
  have hτ_block : ∀ (m i n : ℕ), 1 ≤ n → i + n ≤ m + 1 →
      v.matrixOpNorm (switchedProd T (SymbolicDynamics.FullShift.shift i (τSeq m)) n) = 1 := by
    intro m i n _ hin
    let P₁ := switchedProd T (SymbolicDynamics.FullShift.shift (n + i) (τSeq m)) (m + 1 - (n + i))
    let P₂ := switchedProd T (SymbolicDynamics.FullShift.shift i (τSeq m)) n
    let P₃ := switchedProd T (τSeq m) i
    refine le_antisymm (matrixOpNorm_switchedProd_le_one hv0 hT_le _ _) ?_
    have h1 := hτ_full m
    conv_lhs at h1 =>
      rw [show m + 1 = (m + 1 - (n + i)) + (n + i) by omega, switchedProd_add, switchedProd_add]
    have hmul1 : v.matrixOpNorm (P₁ * (P₂ * P₃)) ≤ v.matrixOpNorm (P₂ * P₃) :=
      (v.matrixOpNorm_mul_le hv0 P₁ (P₂ * P₃)).trans ((mul_le_mul_of_nonneg_right
        (matrixOpNorm_switchedProd_le_one hv0 hT_le _ _) (v.matrixOpNorm_nonneg hv0 _)).trans_eq
        (one_mul _))
    have hmul2 : v.matrixOpNorm (P₂ * P₃) ≤ v.matrixOpNorm P₂ :=
      (v.matrixOpNorm_mul_le hv0 P₂ P₃).trans ((mul_le_mul_of_nonneg_left
        (matrixOpNorm_switchedProd_le_one hv0 hT_le _ _) (v.matrixOpNorm_nonneg hv0 _)).trans_eq
        (mul_one _))
    linarith
  have _ : CompactSpace κ := ⟨Set.finite_univ.isCompact⟩
  have _ : FirstCountableTopology κ :=
    ⟨fun a ↦ ⟨{{a}}, Set.countable_singleton _, by simp [nhds_discrete]⟩⟩
  obtain ⟨τ, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ℕ → κ))).isSeqCompact fun m ↦ Set.mem_univ (τSeq m)
  let θ : (ℕ → κ) → (ℕ → κ) := SymbolicDynamics.FullShift.shift (1 : ℕ)
  have hcont_shift : ∀ i : ℕ, Continuous (SymbolicDynamics.FullShift.shift i : (ℕ → κ) → _) :=
    fun i ↦ continuous_pi fun j ↦ continuous_apply (i + j)
  have hτ_orb : ∀ (i n : ℕ), 1 ≤ n → v.matrixOpNorm (switchedProd T (θ^[i] τ) n) = 1 := by
    intro i n hn; rw [SymbolicDynamics.FullShift.shift_one_iterate]
    let g : (ℕ → κ) → ℝ :=
      fun ξ ↦ v.matrixOpNorm (switchedProd T (SymbolicDynamics.FullShift.shift i ξ) n)
    have hg_cont : Continuous g :=
      (v.continuous_matrixOpNorm hv0).comp ((continuous_switchedProd T n).comp (hcont_shift i))
    have hg_ev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop] fun j ↦ g (τSeq (φ j)) := by
      filter_upwards [eventually_ge_atTop (i + n)] with j hj
      exact (hτ_block (φ j) i n hn (hj.trans (Nat.le_succ_of_le (hφ_mono.id_le j)))).symm
    exact tendsto_nhds_unique ((hg_cont.tendsto τ).comp hφ_lim) (tendsto_const_nhds.congr' hg_ev)
  let K : Set (ℕ → κ) := closure (Set.range fun i : ℕ ↦ θ^[i] τ)
  have hK_inv : Set.MapsTo θ K K := Set.MapsTo.closure
    (by rintro _ ⟨i, rfl⟩; exact ⟨i + 1, Function.iterate_succ_apply' θ i τ⟩) (hcont_shift 1)
  obtain ⟨σStar, hσStar_K, hσStar_ur⟩ :=
    Dynamics.exists_isUniformlyRecurrentPt_of_isCompact_isClosed (hcont_shift 1)
      isClosed_closure.isCompact isClosed_closure (⟨τ, subset_closure ⟨0, rfl⟩⟩ : K.Nonempty) hK_inv
  exact ⟨σStar, hσStar_ur.isRecurrentPt, fun n hn ↦ closure_minimal
    (by rintro _ ⟨i, rfl⟩; exact hτ_orb i n hn)
    (isClosed_eq ((v.continuous_matrixOpNorm hv0).comp (continuous_switchedProd T n))
      continuous_const) hσStar_K⟩

private lemma isAbsolutelyStable_fin_of_forall_isRecurrentPt {κ : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] [Finite κ] [Nonempty κ] (d : ℕ) (S : κ → Matrix (Fin d) (Fin d) ℝ)
    (hrec : ∀ σ : ℕ → κ,
      Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ →
        IsSwitchedStableAt S σ) :
    IsAbsolutelyStable S := by
  revert S; refine Nat.strongRecOn d fun d ih S hrec ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [isAbsolutelyStable_iff]; intro σ; rw [isSwitchedStableAt_iff]
    exact tendsto_const_nhds.congr fun n ↦ (Subsingleton.elim _ 0).symm
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    by_cases hirr : IsIrreducibleFamily S
    · by_contra hnot_abs
      have hr_ge : 1 ≤ switchedJointSpectralRadius S := by
        by_contra! hlt
        exact hnot_abs (isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one.mpr hlt)
      let r : ℝ := switchedJointSpectralRadius S
      have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
      let T : κ → Matrix (Fin d) (Fin d) ℝ := r⁻¹ • S
      have hT_jsr : switchedJointSpectralRadius T = 1 := by
        rw [switchedJointSpectralRadius_smul, abs_of_pos (inv_pos.mpr hr_pos),
          inv_mul_cancel₀ hr_pos.ne']
      obtain ⟨v, hv0, hT_le⟩ := exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily
        ((isIrreducibleFamily_smul_iff (inv_ne_zero hr_pos.ne')).mpr hirr) hT_jsr
      obtain ⟨σStar, hσStar_rec, hσStar_norm1⟩ :=
        exists_isRecurrentPt_matrixOpNorm_eq_one hv0 hT_le hT_jsr
      have hnorm_zero : Tendsto (fun n ↦ v.matrixOpNorm (switchedProd T σStar n)) atTop (𝓝 0) :=
        (v.tendsto_zero_iff_matrixOpNorm_tendsto_zero hv0).mp (isSwitchedStableAt_iff.mp
          (isSwitchedStableAt_smul_of_pos (inv_nonneg.mpr hr_pos.le)
            (inv_le_one_of_one_le₀ hr_ge) (hrec σStar hσStar_rec)))
      have hev1 :
          (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop] fun n ↦ v.matrixOpNorm (switchedProd T σStar n) := by
        filter_upwards [eventually_ge_atTop 1] with n hn; exact (hσStar_norm1 n hn).symm
      linarith [tendsto_nhds_unique (tendsto_const_nhds.congr' hev1) hnorm_zero]
    · obtain ⟨V, hV_inv, hd₁_pos, hd₁_lt⟩ := exists_proper_finrank_of_not_isIrreducibleFamily hirr
      obtain ⟨_, A, _, C, -, -, hstab_at, habs_iff, -, -⟩ :=
        exists_blockTriangular_of_isCommonInvariantSubmodule S hV_inv hd₁_pos hd₁_lt
      exact habs_iff.mpr
        ⟨ih (Module.finrank ℝ V) hd₁_lt A fun σ hσ ↦ (hstab_at σ (hrec σ hσ)).1,
          ih (d - Module.finrank ℝ V) (by omega) C fun σ hσ ↦ (hstab_at σ (hrec σ hσ)).2⟩

/-- **Recurrent Realization of Absolute Stability** (sufficiency): over a finite discrete
switching alphabet `κ`, if every recurrent switching signal `σ : ℕ → κ` under
`SymbolicDynamics.FullShift.shift 1` is switched-stable for `S`, then `S` is absolutely stable. -/
theorem isAbsolutelyStable_of_forall_isRecurrentPt {κ ι : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] [Finite κ] [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ}
    (h : ∀ σ : ℕ → κ,
      Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ →
        IsSwitchedStableAt S σ) :
    IsAbsolutelyStable S := by
  rcases isEmpty_or_nonempty κ with hempty_κ | hne_κ
  · rw [isAbsolutelyStable_iff]; intro σ; exact IsEmpty.elim hempty_κ (σ 0)
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine (isAbsolutelyStable_reindex e S).mp ?_
    exact isAbsolutelyStable_fin_of_forall_isRecurrentPt (Fintype.card ι) _ fun σ hσ ↦
      (isSwitchedStableAt_reindex e S σ).mpr (h σ hσ)

/-- **Recurrent Realization of Absolute Stability**: over a finite discrete switching alphabet `κ`,
`S : κ → Matrix ι ι ℝ` is absolutely stable if and only if every recurrent switching signal under
`SymbolicDynamics.FullShift.shift 1` is switched-stable for `S`. -/
theorem isAbsolutelyStable_iff_forall_isRecurrentPt {κ ι : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] [Finite κ] [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ} :
    IsAbsolutelyStable S ↔
      ∀ σ : ℕ → κ,
        Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ →
          IsSwitchedStableAt S σ :=
  ⟨fun h σ _ ↦ isAbsolutelyStable_iff.mp h σ, isAbsolutelyStable_of_forall_isRecurrentPt⟩

/-- Topology-free cylinder-repetition version of `Matrix.isAbsolutelyStable_of_forall_isRecurrentPt`
over any finite switching alphabet `κ`. -/
theorem isAbsolutelyStable_of_forall_prefix_repeat {κ ι : Type*} [Finite κ] [Fintype ι]
    [DecidableEq ι] {S : κ → Matrix ι ι ℝ}
    (h : ∀ σ : ℕ → κ, (∀ l : ℕ, ∃ m ≥ 1, ∀ i < l, σ (m + i) = σ i) → IsSwitchedStableAt S σ) :
    IsAbsolutelyStable S := by
  let _ : TopologicalSpace κ := ⊥
  have _ : DiscreteTopology κ := ⟨rfl⟩
  exact isAbsolutelyStable_of_forall_isRecurrentPt fun σ hσ ↦
    h σ (SymbolicDynamics.FullShift.isRecurrentPt_shift_one_iff.mp hσ)

/-- Topology-free cylinder-repetition characterization of absolute stability over any finite
switching alphabet `κ`. -/
theorem isAbsolutelyStable_iff_forall_prefix_repeat {κ ι : Type*} [Finite κ] [Fintype ι]
    [DecidableEq ι] {S : κ → Matrix ι ι ℝ} :
    IsAbsolutelyStable S ↔
      ∀ σ : ℕ → κ, (∀ l : ℕ, ∃ m ≥ 1, ∀ i < l, σ (m + i) = σ i) → IsSwitchedStableAt S σ :=
  ⟨fun h σ _ ↦ isAbsolutelyStable_iff.mp h σ, isAbsolutelyStable_of_forall_prefix_repeat⟩

end RecurrentRealization

/-! ### 5. The Berger--Wang formula -/

section BergerWang

private lemma multiset_pow_card_le_norm_prod {c : ℝ} (hc : 0 ≤ c) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, c ≤ ‖z‖) : c ^ s.card ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)) (pow_nonneg hc _) (norm_nonneg a)

private lemma half_pow_card_le_abs_det_one_sub_of_perronRoot_le_half {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : perronRoot M ≤ 1 / 2) :
    ((1 / 2 : ℝ) ^ Fintype.card ι) ≤ |(1 - M).det| := by
  let Mℂ : Matrix ι ι ℂ := M.map Complex.ofReal
  let p : ℂ[X] := Mℂ.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic Mℂ
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = Fintype.card ι :=
    hp_splits.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim Mℂ)
  have heval_det : p.eval 1 = (((1 - M).det : ℝ) : ℂ) := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar ι (1 : ℂ) - Mℂ = Complex.ofRealHom.mapMatrix (1 - M) := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [Mℂ, *]
    rw [hmat, ← RingHom.map_det]; rfl
  have hroot_norm : ∀ a ∈ p.roots, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - a‖ := fun a ha ↦ by
    have hmem_spec : a ∈ spectrum ℂ Mℂ :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots hp_monic.ne_zero).mp ha)
    have hle : (‖a‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (perronRoot M) := by
      rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le a hmem_spec le_rfl
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_ofReal (perronRoot_nonneg M)] at htr
    have htri : ‖(1 : ℂ)‖ - ‖a‖ ≤ ‖(1 : ℂ) - a‖ := norm_sub_norm_le 1 a
    rw [norm_one] at htri; linarith
  have hnorm_det : |(1 - M).det| = ‖(p.roots.map fun a : ℂ ↦ 1 - a).prod‖ := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖)
      (heval_det.symm.trans (hp_splits.eval_eq_prod_roots_of_monic hp_monic 1))
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  rw [hnorm_det, show Fintype.card ι = (p.roots.map fun a : ℂ ↦ 1 - a).card by simp [hcard]]
  refine multiset_pow_card_le_norm_prod (by norm_num) _ fun z hz ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz; exact hroot_norm a ha

private lemma one_le_gsr_of_isIrreducibleFamily_of_jsr_eq_one {κ ι : Type*} [Finite κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {T : κ → Matrix ι ι ℝ}
    (hT_irr : IsIrreducibleFamily T) (hT_jsr : switchedJointSpectralRadius T = 1) :
    1 ≤ generalizedSpectralRadius T := by
  by_contra! hT_gsr_lt
  let _ : TopologicalSpace κ := ⊥; have _ : DiscreteTopology κ := ⟨rfl⟩
  have _ : FirstCountableTopology κ :=
    ⟨fun a ↦ ⟨{{a}}, Set.countable_singleton _, by simp [nhds_discrete]⟩⟩
  have hnot_abs : ¬ IsAbsolutelyStable T := by
    rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one, hT_jsr]; exact lt_irrefl 1
  rw [isAbsolutelyStable_iff_forall_isRecurrentPt] at hnot_abs; push Not at hnot_abs
  obtain ⟨σ, hσ_rec, hσ_not_stab⟩ := hnot_abs
  obtain ⟨v, hv0, hT_le⟩ := exists_seminorm_matrixOpNorm_le_one_of_isIrreducibleFamily hT_irr hT_jsr
  let θ : (ℕ → κ) → (ℕ → κ) := SymbolicDynamics.FullShift.shift (1 : ℕ)
  let gen : (ℕ → κ) → Matrix ι ι ℝ := fun ξ ↦ T (ξ 0)
  have hcont_θ : Continuous θ := continuous_pi fun j ↦ continuous_apply (1 + j)
  have hcont_gen : Continuous gen := continuous_of_discreteTopology.comp (continuous_apply 0)
  have hbdd_coc : ∀ n ≥ 1, ∀ u : ℕ → κ,
      v.matrixOpNorm (Dynamics.matrixCocycle θ gen n u) ≤ 1 := fun n _ u ↦ by
    rw [← switchedProd_eq_matrixCocycle]; exact matrixOpNorm_switchedProd_le_one hv0 hT_le u n
  obtain ⟨E, hE_mem, hE_idem, -, -, hker_vec, -, -⟩ :=
    Dynamics.exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt
      hcont_θ hcont_gen hv0 hbdd_coc hσ_rec
  have hE_ne_zero : E ≠ 0 := fun hE0 ↦ hσ_not_stab <|
    isSwitchedStableAt_iff_forall_mulVec.mpr fun x ↦
      ((hker_vec x).mp (by simp [hE0])).congr fun n ↦ by rw [switchedProd_eq_matrixCocycle]
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι, E *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra! hall; apply hE_ne_zero; ext i j; simpa using congrFun (hall j) i
  have hdet_E_zero : (1 - E).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨E *ᵥ Pi.single j₀ 1, hj₀, by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hE_idem.eq, sub_self]⟩
  obtain ⟨m, hm_mono, -, hm_coc⟩ := Dynamics.mem_returnMatrixSemigroup_iff.mp hE_mem
  have hm_lim : Tendsto (fun k ↦ switchedProd T σ (m k)) atTop (𝓝 E) :=
    hm_coc.congr fun k ↦ (switchedProd_eq_matrixCocycle T σ (m k)).symm
  have hdet_lim : Tendsto (fun k ↦ |(1 - switchedProd T σ (m k)).det|) atTop (𝓝 0) := by
    have hc : Tendsto (fun k ↦ |(1 - switchedProd T σ (m k)).det|) atTop (𝓝 |(1 - E).det|) :=
      (((continuous_const (y := (1 : Matrix ι ι ℝ))).sub
        continuous_id).matrix_det.abs.tendsto E).comp hm_lim
    rwa [hdet_E_zero, abs_zero] at hc
  have hpow_lim : Tendsto (fun k ↦ generalizedSpectralRadius T ^ (m k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (generalizedSpectralRadius_nonneg T)
      hT_gsr_lt).comp hm_mono.tendsto_atTop
  have hev_half : ∀ᶠ k in atTop,
      ((1 / 2 : ℝ) ^ Fintype.card ι) ≤ |(1 - switchedProd T σ (m k)).det| := by
    filter_upwards [eventually_ge_atTop 1,
        hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk1 hk_lt
    refine half_pow_card_le_abs_det_one_sub_of_perronRoot_le_half ?_
    rw [switchedProd_eq_finWordProd]
    exact (perronRoot_finWordProd_le_generalizedSpectralRadius_pow T
      (hk1.trans (hm_mono.id_le k)) _).trans hk_lt.le
  obtain ⟨k, hk_ge, hk_lt⟩ := (hev_half.and (hdet_lim.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ Fintype.card ι)))).exists
  linarith

private lemma switchedJointSpectralRadius_eq_generalizedSpectralRadius_fin {κ : Type*} [Finite κ]
    [Nonempty κ] (d : ℕ) (S : κ → Matrix (Fin d) (Fin d) ℝ) :
    switchedJointSpectralRadius S = generalizedSpectralRadius S := by
  revert S; refine Nat.strongRecOn d fun d ih S ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [switchedJointSpectralRadius_eq_zero_of_isEmpty S,
      generalizedSpectralRadius_eq_zero_of_isEmpty S]
  · have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    refine le_antisymm ?_ (generalizedSpectralRadius_le_switchedJointSpectralRadius S)
    by_cases hirr : IsIrreducibleFamily S
    · rcases eq_or_lt_of_le (switchedJointSpectralRadius_nonneg S) with h0 | hpos
      · rw [← h0]; exact generalizedSpectralRadius_nonneg S
      · let r : ℝ := switchedJointSpectralRadius S
        have hT_jsr : switchedJointSpectralRadius (r⁻¹ • S) = 1 := by
          rw [switchedJointSpectralRadius_smul, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne']
        have hT_gsr := one_le_gsr_of_isIrreducibleFamily_of_jsr_eq_one
          ((isIrreducibleFamily_smul_iff (inv_ne_zero hpos.ne')).mpr hirr) hT_jsr
        rw [generalizedSpectralRadius_smul, abs_of_pos (inv_pos.mpr hpos)] at hT_gsr
        exact (one_le_inv_mul₀ hpos).mp hT_gsr
    · obtain ⟨V, hV_inv, hd₁_pos, hd₁_lt⟩ := exists_proper_finrank_of_not_isIrreducibleFamily hirr
      obtain ⟨_, A, _, C, -, -, -, -, hgsr, hjsr⟩ :=
        exists_blockTriangular_of_isCommonInvariantSubmodule S hV_inv hd₁_pos hd₁_lt
      rw [hjsr, hgsr, ih (Module.finrank ℝ V) hd₁_lt A, ih (d - Module.finrank ℝ V) (by omega) C]

/-- **Berger--Wang Formula**: for every finite nonempty family `S : κ → Matrix ι ι ℝ` of real
square matrices, the Rota--Strang joint spectral radius equals the Daubechies--Lagarias
generalized spectral radius: `switchedJointSpectralRadius S = generalizedSpectralRadius S`. -/
theorem switchedJointSpectralRadius_eq_generalizedSpectralRadius {κ ι : Type*}
    [Finite κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] (S : κ → Matrix ι ι ℝ) :
    switchedJointSpectralRadius S = generalizedSpectralRadius S := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← switchedJointSpectralRadius_reindex e S, ← generalizedSpectralRadius_reindex e S]
  exact switchedJointSpectralRadius_eq_generalizedSpectralRadius_fin (Fintype.card ι) _

/-- **Spectral Characterization of Absolute Switched Stability**: for every finite nonempty family
`S : κ → Matrix ι ι ℝ`, `S` is absolutely stable if and only if
`generalizedSpectralRadius S < 1`. -/
theorem isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one {κ ι : Type*} [Finite κ]
    [Nonempty κ] [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ} :
    IsAbsolutelyStable S ↔ generalizedSpectralRadius S < 1 := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · refine ⟨fun _ ↦ by rw [generalizedSpectralRadius_eq_zero_of_isEmpty S]; norm_num,
      fun _ ↦ isAbsolutelyStable_iff.mpr fun σ ↦ isSwitchedStableAt_iff.mpr
        (tendsto_const_nhds.congr fun _ ↦ (Subsingleton.elim _ 0).symm)⟩
  · rw [isAbsolutelyStable_iff_switchedJointSpectralRadius_lt_one,
      switchedJointSpectralRadius_eq_generalizedSpectralRadius]

end BergerWang

end Matrix
