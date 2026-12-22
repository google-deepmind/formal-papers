module

public import PaperLib.LinearAlgebra.Matrix.JointSpectralBlock

import PaperLib.LinearAlgebra.Matrix.JointSpectralConvergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Continuity of the Perron Root, Berger–Wang Identity, and Finite-Family JSR Continuity

This module proves continuity of `Matrix.perronRoot`, establishes the Berger–Wang theorem
equating `Matrix.jointSpectralRadius` of any bounded real matrix family with the supremum of
normalized Perron roots of finite word products, and deduces continuity of the joint spectral
radius for continuously varying finite families of matrices.

## References

* Donghwan Lee, *Spectral Analysis of Heavy-Ball Q-value Iteration*, arXiv:2607.22627 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix NNReal ENNReal Pointwise Topology Matrix.Norms.Operator RealInnerProductSpace

namespace Matrix

open PaperLib.Matrix (backwardProd backwardProd_shift backwardProd_mul_backwardProd)

/-! ### 1. Continuity of the Perron root and complex spectral radius -/

private lemma exists_mem_roots_norm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    (∀ μ ∈ (A.map Complex.ofReal).charpoly.roots, ‖μ‖ ≤ perronRoot A) ∧
      ∃ μ ∈ (A.map Complex.ofReal).charpoly.roots, ‖μ‖ = perronRoot A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let M : Matrix ι ι ℂ := A.map Complex.ofReal
  have hiff : ∀ μ : ℂ, μ ∈ M.charpoly.roots ↔ μ ∈ spectrum ℂ M := fun μ ↦ by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero (by
    rw [← Multiset.card_pos, ← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos)
  refine ⟨fun μ hμ ↦ (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp ?_, ?_⟩
  · rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal, spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ ((hiff μ).mp hμ)
  · obtain ⟨μ, hμs, heq⟩ :=
      exists_eNorm_spectrum_eq_spectralRadius_of_nonempty ⟨μ₀, (hiff μ₀).mp hμ₀⟩
    refine ⟨μ, (hiff μ).mpr hμs, ?_⟩
    simpa [ENNReal.toReal_ofReal (perronRoot_nonneg A)] using
      congrArg ENNReal.toReal (heq.trans (spectralRadius_map_ofReal_eq_ofReal_perronRoot A).symm)

/-- The real Perron root `Matrix.perronRoot` is continuous on `Matrix ι ι ℝ` for every finite
index type `ι`. -/
theorem continuous_perronRoot {ι : Type*} [Fintype ι] :
    Continuous (fun A : Matrix ι ι ℝ ↦ perronRoot A) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun A : Matrix ι ι ℝ ↦ perronRoot A) = fun _ ↦ 0 from funext fun A ↦ by
      let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
      rw [perronRoot_eq_gelfandRadius, Subsingleton.elim A 0,
        show (0 : Matrix ι ι ℝ).map Complex.ofReal = 0 by ext i j; simp, gelfandRadius_zero]]
    exact continuous_const
  | inr _ =>
    have hmap : Continuous (fun A : Matrix ι ι ℝ ↦ A.map Complex.ofReal) :=
      continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
    refine continuous_iff_continuousAt.mpr fun A₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hrel := Polynomial.eventually_rel_roots_norm_sub_lt (B := Matrix ι ι ℝ) (K := ℂ)
      (F := fun A ↦ (A.map Complex.ofReal).charpoly) (x₀ := A₀) (d := Fintype.card ι)
      (fun i _ ↦ ((Matrix.continuous_charpoly_coeff i).comp hmap).continuousAt)
      (Eventually.of_forall fun A ↦ by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
          Matrix.charpoly_natDegree_eq_dim]) hε
    filter_upwards [hrel] with A hA_rel
    obtain ⟨hA₀_le, μ₀, hμ₀_mem, hμ₀_norm⟩ := exists_mem_roots_norm_eq_perronRoot A₀
    obtain ⟨hA_le, μ, hμ_mem, hμ_norm⟩ := exists_mem_roots_norm_eq_perronRoot A
    obtain ⟨μ', hμ'_mem, hdiff₁⟩ := Multiset.exists_mem_of_rel_of_mem hA_rel hμ₀_mem
    obtain ⟨μ₀', hμ₀'_mem, hdiff₂⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hA_rel) hμ_mem
    have htri₁ : ‖μ₀‖ ≤ ‖μ₀ - μ'‖ + ‖μ'‖ := by simpa using norm_add_le (μ₀ - μ') μ'
    have htri₂ : ‖μ‖ ≤ ‖μ₀'‖ + ‖μ₀' - μ‖ := by simpa using norm_sub_le μ₀' (μ₀' - μ)
    change ‖μ₀' - μ‖ < ε at hdiff₂; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hμ₀_norm, htri₁, hdiff₁, hA_le μ' hμ'_mem],
      by linarith [hμ_norm, htri₂, hA₀_le μ₀' hμ₀'_mem, hdiff₂]⟩

/-- The complex spectral radius `A ↦ spectralRadius ℂ (A.map Complex.ofReal)` is continuous on
`Matrix ι ι ℝ` for every finite index type `ι`. -/
theorem continuous_spectralRadius_complex {ι : Type*} [Fintype ι] :
    Continuous (fun A : Matrix ι ι ℝ ↦ spectralRadius ℂ (A.map Complex.ofReal)) :=
  (ENNReal.continuous_ofReal.comp continuous_perronRoot).congr
    fun A ↦ spectralRadius_map_ofReal_eq_ofReal_perronRoot A

/-! ### 2. Conjugation, block-triangular Perron root, and closure invariance -/

/-- Conjugation by a rectangular isometry `(P, Q)` satisfying `P * Q = 1` and `Q * P = 1`
preserves `Matrix.perronRoot`. -/
theorem perronRoot_conj_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (A : Matrix ι ι ℝ) :
    perronRoot (Q * A * P) = perronRoot A := by
  rw [← jointSpectralRadius_singleton, ← jointSpectralRadius_singleton,
    ← Set.image_singleton (f := fun M ↦ Q * M * P)]
  exact jointSpectralRadius_conj_isometry {A} hPQ hQP

/-- Conjugation by an invertible square matrix preserves `Matrix.perronRoot`. -/
private theorem perronRoot_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) (A : Matrix ι ι ℝ) :
    perronRoot (P⁻¹ * A * P) = perronRoot A := by
  rw [← jointSpectralRadius_singleton, ← jointSpectralRadius_singleton,
    ← Set.image_singleton (f := fun M ↦ P⁻¹ * M * P)]; exact jointSpectralRadius_conj {A} hP

/-- The Perron root of a `2 × 2` block upper-triangular matrix equals the maximum of the Perron
roots of its two diagonal blocks. -/
theorem perronRoot_fromBlocks_upper {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hlow : M.toBlocks₂₁ = 0) :
    perronRoot M = max (perronRoot M.toBlocks₁₁) (perronRoot M.toBlocks₂₂) := by
  classical
  rw [← jointSpectralRadius_singleton M, jointSpectralRadius_fromBlocks_upper
    (Set.finite_singleton M).isBounded (by simpa using hlow), Set.image_singleton,
    Set.image_singleton, jointSpectralRadius_singleton, jointSpectralRadius_singleton]

private lemma perronRoot_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℝ) : perronRoot (A.submatrix e e) = perronRoot A := by
  classical
  rw [← jointSpectralRadius_singleton, ← jointSpectralRadius_singleton,
    ← Set.image_singleton (f := fun M : Matrix ι ι ℝ ↦ M.submatrix e e)]
  exact jointSpectralRadius_submatrix_equiv e {A}

private lemma continuous_list_ofFn_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (fun g : Fin k → Matrix ι ι ℝ ↦ (List.ofFn g).prod) := by
  induction k with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ k ih =>
    simp_rw [List.ofFn_succ, List.prod_cons]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun r ↦ continuous_apply r.succ))

/-- Taking the topological closure of a matrix family preserves `Matrix.jointSpectralRadius`. -/
theorem jointSpectralRadius_closure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (Matrix ι ι ℝ)) : jointSpectralRadius (closure S) = jointSpectralRadius S := by
  by_cases hι : Nonempty ι
  · by_cases hSne : S.Nonempty
    · by_cases hS : Bornology.IsBounded S
      · have hC : Bornology.IsBounded (closure S) := hS.closure
        have hsup : ∀ k : ℕ, jointProductOpNormSup (closure S) k = jointProductOpNormSup S k :=
          fun k ↦ le_antisymm (by
            have ⟨A₀, hA₀⟩ := hSne; rw [jointProductOpNormSup_def]
            refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖, hι, hSne.mono subset_closure,
              hC, fun _ ↦ A₀, fun _ ↦ subset_closure hA₀, rfl⟩ ?_
            rintro _ ⟨_, _, _, f, hf, rfl⟩
            by_cases hk : 0 < k
            · exact ((isClosed_le (continuous_norm.comp (continuous_list_ofFn_prod k))
                continuous_const).closure_subset_iff (s := Set.univ.pi fun _ : Fin k ↦ S)).mpr
                (fun g hg ↦ norm_list_prod_le_jointProductOpNormSup hS hk
                  fun r ↦ hg r (Set.mem_univ r)) (by rw [closure_pi_set]; exact fun r _ ↦ hf r)
            · obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk
              simp [jointProductOpNormSup_zero hSne hS])
            (jointProductOpNormSup_mono subset_closure hC k)
        exact tendsto_nhds_unique (tendsto_jointSpectralRadius_opNorm (closure S))
          ((tendsto_jointSpectralRadius_opNorm S).congr fun k ↦ by rw [← hsup k])
      · rw [jointSpectralRadius_of_not_isBounded (fun hC ↦ hS (hC.subset subset_closure)),
          jointSpectralRadius_of_not_isBounded hS]
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, closure_empty]
  · have := not_nonempty_iff.mp hι; simp [jointSpectralRadius_of_isEmpty]

/-! ### 3. The Berger–Wang spectral identity -/

private lemma isCompact_closure_of_isBounded_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) : IsCompact (closure S) := by
  obtain ⟨C, hC⟩ := (isBounded_iff_bddAbove_linfty_opNorm S).mp hS
  have hB : IsCompact (Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : ι ↦
      Set.Icc (-max C 0) (max C 0)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset isClosed_closure (hB.isClosed.closure_subset_iff.mpr ?_)
  intro M hM i _ j _
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using
    (Matrix.norm_apply_le_linfty_opNorm M i j).trans ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0)))

private lemma isBounded_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) : Bornology.IsBounded (c • S) := by
  rw [isBounded_iff_bddAbove_linfty_opNorm] at hS ⊢; obtain ⟨C, hC⟩ := hS
  refine ⟨|c| * max C 0, ?_⟩; rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  simpa [norm_smul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left ((hC ⟨M, hM, rfl⟩).trans (le_max_left C 0)) (abs_nonneg _)

private lemma list_ofFn_smul_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (c : ℝ) (g : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ c • g r).prod = c ^ k • (List.ofFn g).prod := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons,
      pow_succ', smul_mul_smul_comm]

private lemma list_ofFn_conj_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι κ ℝ} {Q : Matrix κ ι ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {k : ℕ} (g : Fin k → Matrix ι ι ℝ) :
    (List.ofFn fun r : Fin k ↦ Q * g r * P).prod = Q * (List.ofFn g).prod * P := by
  induction k with
  | zero => simp [hQP]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun r ↦ g r.succ), List.ofFn_succ, List.prod_cons]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Q _, hPQ, Matrix.one_mul]

private lemma list_ofFn_fromBlocks_upper_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : ℕ} (g : Fin k → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hg : ∀ r, (g r).toBlocks₂₁ = 0) :
    (List.ofFn g).prod.toBlocks₂₁ = 0 ∧
      (List.ofFn g).prod.toBlocks₁₁ = (List.ofFn fun r ↦ (g r).toBlocks₁₁).prod ∧
      (List.ofFn g).prod.toBlocks₂₂ = (List.ofFn fun r ↦ (g r).toBlocks₂₂).prod := by
  induction k with
  | zero => simp [List.ofFn_zero, List.prod_nil, ← Matrix.fromBlocks_one]
  | succ k ih =>
    have ih' := ih (fun r ↦ g r.succ) (fun r ↦ hg r.succ)
    set P := (List.ofFn fun r : Fin k ↦ g r.succ).prod
    have hmul : g 0 * P = fromBlocks ((g 0).toBlocks₁₁ * P.toBlocks₁₁)
        ((g 0).toBlocks₁₁ * P.toBlocks₁₂ + (g 0).toBlocks₁₂ * P.toBlocks₂₂)
        0 ((g 0).toBlocks₂₂ * P.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (g 0), ← Matrix.fromBlocks_toBlocks P]
      rw [hg 0, ih'.1, Matrix.fromBlocks_multiply]; simp
    rw [List.ofFn_succ, List.prod_cons]; change (g 0 * P).toBlocks₂₁ = 0 ∧ _; rw [hmul]
    exact ⟨rfl, by simp [ih'.2.1, List.ofFn_succ, List.prod_cons],
      by simp [ih'.2.2, List.ofFn_succ, List.prod_cons]⟩

private lemma reducible_block_decomposition {n : ℕ}
    (T : Set (Matrix (Fin n) (Fin n) ℝ)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_bot : ⊥ < W) (hW_top : W < ⊤)
    (hW_inv : ∀ M ∈ T, ∀ x ∈ W, M.toEuclideanLin x ∈ W) :
    ∃ (p q : ℕ), p < n ∧ q < n ∧ ∃ Q : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ,
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ ∀ M ∈ T, (Qᵀ * M * Q).toBlocks₂₁ = 0 := by
  let p := Module.finrank ℝ W; let q := Module.finrank ℝ Wᗮ
  have hpq : p + q = n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  have hp_pos : 0 < p := let ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot.ne'
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hwW⟩, by simpa using hw0⟩
  have hq_pos : 0 < q := let ⟨w', hwW', hw0'⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.mp hW_top.ne)
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w', hwW'⟩, by simpa using hw0'⟩
  let b₁ := stdOrthonormalBasis ℝ W; let b₂ := stdOrthonormalBasis ℝ Wᗮ
  let v : Fin p ⊕ Fin q → EuclideanSpace ℝ (Fin n) := Sum.elim (fun i ↦ (b₁ i : _)) (b₂ ·)
  have hv_ortho : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun a b ↦ by
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · simpa [v, Submodule.coe_inner] using (orthonormal_iff_ite.mp b₁.orthonormal) i₁ i₂
    · simpa [v] using Submodule.inner_right_of_mem_orthogonal (b₁ i₁).property (b₂ j₂).property
    · rw [real_inner_comm]
      simpa [v] using Submodule.inner_right_of_mem_orthogonal (b₁ i₂).property (b₂ j₁).property
    · simpa [v, Submodule.coe_inner] using (orthonormal_iff_ite.mp b₂.orthonormal) j₁ j₂
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, finrank_euclideanSpace_fin, hpq])).ge
  let b := OrthonormalBasis.mk hv_ortho hv_span
  let Q : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hQ_apply (r k) : Q r k = (v k).ofLp r := by
    simp [Q, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_mk hv_ortho hv_span, b]
  refine ⟨p, q, by omega, by omega, Q, by simpa [Q] using
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b,
    by simpa [Q] using
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    fun M hM ↦ ?_⟩
  ext j i; change (Qᵀ * M * Q) (Sum.inr j) (Sum.inl i) = 0
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, hQ_apply, v, Sum.elim_inr, Sum.elim_inl]
  rw [show (∑ s : Fin n, (b₂ j : EuclideanSpace ℝ (Fin n)).ofLp s *
      ∑ r : Fin n, M s r * (b₁ i : EuclideanSpace ℝ (Fin n)).ofLp r) =
      ⟪M.toEuclideanLin (b₁ i : EuclideanSpace ℝ (Fin n)), (b₂ j : _)⟫ from by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]]
  exact Submodule.inner_right_of_mem_orthogonal (hW_inv M hM _ (b₁ i).property) (b₂ j).property

private noncomputable def eucNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin n → ℝ)).symm x‖

private lemma eucNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  simpa [eucNorm, Real.norm_eq_abs] using norm_smul c ((WithLp.equiv 2 (Fin n → ℝ)).symm x)

private lemma abs_apply_le_eucNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ eucNorm x := by
  simpa [eucNorm, Real.norm_eq_abs] using
    PiLp.norm_apply_le ((WithLp.equiv 2 (Fin n → ℝ)).symm x) i

private lemma eucNorm_single_one {n : ℕ} (i : Fin n) : eucNorm (Pi.single i (1 : ℝ)) = 1 := by
  simp [eucNorm]

private noncomputable def barabanovPhi {n : ℕ} (T : Set (Matrix (Fin n) (Fin n) ℝ))
    (ϵ : ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup {y : ℝ | ∃ (k : ℕ) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
    (∀ r, f r ∈ T) ∧ y = (1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ x)}

private lemma barabanovPhi_bddAbove {n : ℕ} {T : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hK : IsCompact T) (h1 : jointSpectralRadius T = 1) {ϵ : ℝ} (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (x : Fin n → ℝ) :
    BddAbove {y : ℝ | ∃ (k : ℕ) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ r, f r ∈ T) ∧ y = (1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ x)} := by
  have hTne : T.Nonempty := not_not.mp fun hem ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp hem, jointSpectralRadius_empty] at h1; norm_num at h1
  obtain ⟨M₀, hM₀⟩ := hTne; have hr_pos : 0 < 1 - ϵ := sub_pos.mpr hϵ1
  have hjsr_lt : jointSpectralRadius ((1 - ϵ) • T) < 1 := by
    rw [jointSpectralRadius_smul, h1, mul_one, abs_of_pos hr_pos]; linarith
  obtain ⟨C, _, hbound⟩ := exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt
    (isBounded_smul_matrix (1 - ϵ) hK.isBounded) hjsr_lt zero_lt_one
  refine ⟨Real.sqrt n * C * eucNorm x, ?_⟩; rintro _ ⟨k, f, hf, rfl⟩
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    if ht : t < k then (1 - ϵ) • f ⟨k - 1 - t, by omega⟩ else (1 - ϵ) • M₀
  have hA_mem (t) : A t ∈ (1 - ϵ) • T := by
    dsimp only [A]; split_ifs <;> [exact ⟨f _, hf _, rfl⟩; exact ⟨M₀, hM₀, rfl⟩]
  have hprod : backwardProd A k 0 = (1 - ϵ) ^ k • (List.ofFn f).prod := by
    rw [backwardProd_eq_list_ofFn_prod, show (fun r : Fin k ↦ A (k - 1 - r.val)) =
      fun r : Fin k ↦ (1 - ϵ) • f r from funext fun r ↦ by
        simp only [A, show k - 1 - r.val < k by omega, ↓reduceDIte,
          show (⟨k - 1 - (k - 1 - r.val), by omega⟩ : Fin k) = r by ext; dsimp; omega],
      list_ofFn_smul_mat]
  rw [show (1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ x) =
      eucNorm (((1 - ϵ) ^ k • (List.ofFn f).prod) *ᵥ x) by
    rw [Matrix.smul_mulVec, eucNorm_smul, abs_of_nonneg (pow_nonneg hr_pos.le k)]]
  exact (l2OpNorm_mulVec_le _ ((WithLp.equiv 2 (Fin n → ℝ)).symm x)).trans
    (mul_le_mul_of_nonneg_right ((l2OpNorm_le_sqrt_card_mul_linftyOpNorm _).trans (by
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (by simpa [hprod] using hbound A hA_mem k)
        (Real.sqrt_nonneg _))) (norm_nonneg _))

private lemma barabanovPhi_props {n : ℕ} {T : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hK : IsCompact T) (h1 : jointSpectralRadius T = 1) {ϵ : ℝ} (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    (∀ x, eucNorm x ≤ barabanovPhi T ϵ x) ∧
      (∀ x y, barabanovPhi T ϵ (x + y) ≤ barabanovPhi T ϵ x + barabanovPhi T ϵ y) ∧
      (∀ c x, barabanovPhi T ϵ (c • x) = |c| * barabanovPhi T ϵ x) ∧
      (∀ M ∈ T, ∀ x, (1 - ϵ) * barabanovPhi T ϵ (M *ᵥ x) ≤ barabanovPhi T ϵ x) := by
  have hne : ∀ x : Fin n → ℝ, {y : ℝ | ∃ (k : ℕ) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ r, f r ∈ T) ∧ y = (1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ x)}.Nonempty :=
    fun x ↦ ⟨eucNorm x, 0, Fin.elim0, fun r ↦ r.elim0, by simp⟩
  have hbdd : ∀ x, BddAbove _ := fun x ↦ barabanovPhi_bddAbove hK h1 hϵ0 hϵ1 x
  have hle : ∀ x, eucNorm x ≤ barabanovPhi T ϵ x :=
    fun x ↦ le_csSup (hbdd x) ⟨0, Fin.elim0, fun r ↦ r.elim0, by simp⟩
  refine ⟨hle, fun x y ↦ ?_, fun c x ↦ ?_, fun M hM x ↦ ?_⟩
  · refine csSup_le (hne (x + y)) ?_; rintro _ ⟨k, f, hf, rfl⟩; rw [Matrix.mulVec_add]
    have htri : eucNorm ((List.ofFn f).prod *ᵥ x + (List.ofFn f).prod *ᵥ y) ≤
        eucNorm ((List.ofFn f).prod *ᵥ x) + eucNorm ((List.ofFn f).prod *ᵥ y) := by
      simpa [eucNorm] using norm_add_le
        ((WithLp.equiv 2 (Fin n → ℝ)).symm ((List.ofFn f).prod *ᵥ x))
        ((WithLp.equiv 2 (Fin n → ℝ)).symm ((List.ofFn f).prod *ᵥ y))
    have hsum := add_le_add (le_csSup (hbdd x) ⟨k, f, hf, rfl⟩)
      (le_csSup (hbdd y) ⟨k, f, hf, rfl⟩)
    exact (mul_le_mul_of_nonneg_left htri (pow_nonneg (sub_pos.mpr hϵ1).le k)).trans
      (by rw [mul_add]; exact hsum)
  · by_cases hc : c = 0
    · subst hc; have h0 : barabanovPhi T ϵ 0 = 0 := le_antisymm
        (csSup_le (hne 0) fun _ ⟨_, _, _, hy⟩ ↦ by simpa [eucNorm] using hy.le)
        ((norm_nonneg _).trans (hle 0))
      simp [h0]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      refine le_antisymm (csSup_le (hne (c • x)) ?_) ?_
      · rintro _ ⟨k, f, hf, rfl⟩; rw [Matrix.mulVec_smul, eucNorm_smul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_csSup (hbdd x) ⟨k, f, hf, rfl⟩) hcpos.le
      · rw [← le_div_iff₀' hcpos]; refine csSup_le (hne x) ?_; rintro _ ⟨k, f, hf, rfl⟩
        rw [le_div_iff₀' hcpos, show |c| * ((1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ x)) =
            (1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ (c • x)) by
          rw [Matrix.mulVec_smul, eucNorm_smul]; ring]
        exact le_csSup (hbdd (c • x)) ⟨k, f, hf, rfl⟩
  · have hr_pos : 0 < 1 - ϵ := sub_pos.mpr hϵ1
    rw [← le_div_iff₀' hr_pos]; refine csSup_le (hne (M *ᵥ x)) ?_
    rintro _ ⟨k, f, hf, rfl⟩; rw [le_div_iff₀' hr_pos]
    let g : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ :=
      fun r ↦ if hr : r.val < k then f ⟨r.val, hr⟩ else M
    have hprod : (List.ofFn g).prod = (List.ofFn f).prod * M := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        show (List.ofFn fun r : Fin k ↦ g r.castSucc) = List.ofFn f by
          congr 1; funext r; simp [g], show g (Fin.last k) = M by simp [g]]
    rw [show (1 - ϵ) * ((1 - ϵ) ^ k * eucNorm ((List.ofFn f).prod *ᵥ (M *ᵥ x))) =
        (1 - ϵ) ^ (k + 1) * eucNorm ((List.ofFn g).prod *ᵥ x) by
      rw [hprod, Matrix.mulVec_mulVec, pow_succ']; ring]
    exact le_csSup (hbdd x)
      ⟨k + 1, g, fun r ↦ by dsimp only [g]; split_ifs <;> [exact hf _; exact hM], rfl⟩

private noncomputable def barabanovPsi {n : ℕ} (T : Set (Matrix (Fin n) (Fin n) ℝ))
    (ϵ : ℝ) (x : Fin n → ℝ) : ℝ :=
  barabanovPhi T ϵ x / ∑ i : Fin n, barabanovPhi T ϵ (Pi.single i 1)

private noncomputable def wordProdSet {n : ℕ} (T : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {w | ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
    (∀ r, f r ∈ T) ∧ w = (List.ofFn f).prod}

private lemma barabanovPsi_norm_props {n : ℕ} (hn : 0 < n)
    {T : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsCompact T) (h1 : jointSpectralRadius T = 1)
    {ϵ : ℝ} (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    (∀ x, 0 ≤ barabanovPsi T ϵ x) ∧
      (∀ x y, barabanovPsi T ϵ (x + y) ≤ barabanovPsi T ϵ x + barabanovPsi T ϵ y) ∧
      (∀ c x, barabanovPsi T ϵ (c • x) = |c| * barabanovPsi T ϵ x) ∧
      (∑ i : Fin n, barabanovPsi T ϵ (Pi.single i 1) = 1) ∧
      (∀ x, barabanovPsi T ϵ x ≤ ∑ i : Fin n, |x i|) ∧
      (∀ M ∈ T, ∀ x, (1 - ϵ) * barabanovPsi T ϵ (M *ᵥ x) ≤ barabanovPsi T ϵ x) := by
  obtain ⟨hle_φ, hadd_φ, hsmul_φ, hmul_φ⟩ := barabanovPhi_props hK h1 hϵ0 hϵ1
  have h1_le : 1 ≤ barabanovPhi T ϵ (Pi.single ⟨0, hn⟩ 1) := by
    simpa [eucNorm_single_one] using hle_φ (Pi.single ⟨0, hn⟩ 1)
  have hN0 : 0 < ∑ i : Fin n, barabanovPhi T ϵ (Pi.single i 1) := (zero_lt_one.trans_le
    h1_le).trans_le (Finset.single_le_sum (fun i _ ↦ (norm_nonneg _).trans
      (hle_φ (Pi.single i 1))) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hnn (x) : 0 ≤ barabanovPsi T ϵ x := div_nonneg ((norm_nonneg _).trans (hle_φ x)) hN0.le
  have hadd (x y) : barabanovPsi T ϵ (x + y) ≤ barabanovPsi T ϵ x + barabanovPsi T ϵ y := by
    dsimp only [barabanovPsi]; rw [← add_div]
    exact div_le_div_of_nonneg_right (hadd_φ x y) hN0.le
  have hsmul (c x) : barabanovPsi T ϵ (c • x) = |c| * barabanovPsi T ϵ x := by
    dsimp only [barabanovPsi]; rw [hsmul_φ c x, mul_div_assoc]
  have hsum : ∑ i : Fin n, barabanovPsi T ϵ (Pi.single i 1) = 1 := by
    simp only [barabanovPsi, ← Finset.sum_div]; exact div_self hN0.ne'
  refine ⟨hnn, hadd, hsmul, hsum, fun x ↦ ?_, fun M hM x ↦ ?_⟩
  · have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum_le : barabanovPsi T ϵ (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) ≤
        ∑ i : Fin n, barabanovPsi T ϵ (x i • Pi.single i (1 : ℝ)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using (by simpa using hsmul 0 0 : barabanovPsi T ϵ 0 = 0).le
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hadd _ _).trans (add_le_add le_rfl ih)
    conv_lhs => rw [hx]
    refine hsum_le.trans ((Finset.sum_congr rfl fun i _ ↦ hsmul (x i) (Pi.single i 1)).le.trans
      ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((Finset.single_le_sum
        (fun j _ ↦ hnn (Pi.single j 1)) (Finset.mem_univ i)).trans hsum.le)
        (abs_nonneg _)).trans_eq (by simp)))
  · dsimp only [barabanovPsi]; rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hmul_φ M hM x) hN0.le

private lemma exists_barabanov_limit_norm {n : ℕ} (hn : 0 < n)
    {T : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsCompact T) (h1 : jointSpectralRadius T = 1) :
    ∃ Ψ : (Fin n → ℝ) → ℝ,
      (∀ x, 0 ≤ Ψ x) ∧ (∀ x, Ψ x ≤ ∑ i : Fin n, |x i|) ∧
      (∀ x y, Ψ (x + y) ≤ Ψ x + Ψ y) ∧ (∀ c x, Ψ (c • x) = |c| * Ψ x) ∧
      (∑ i : Fin n, Ψ (Pi.single i 1) = 1) ∧ (∀ M ∈ T, ∀ x, Ψ (M *ᵥ x) ≤ Ψ x) := by
  have hK_cpt : IsCompact (Set.univ.pi fun x : Fin n → ℝ ↦ Set.Icc (0 : ℝ) (∑ i, |x i|)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  let eps : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 2)
  let u : ℕ → ((Fin n → ℝ) → ℝ) := fun m ↦ barabanovPsi T (eps m)
  have hprops (m : ℕ) := barabanovPsi_norm_props hn hK h1 (ϵ := eps m)
    (by dsimp [eps]; positivity) (by
      dsimp [eps]; rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ m from by positivity])
  obtain ⟨Ψ, hΨ_mem, hclust⟩ := hK_cpt.exists_clusterPt (f := Filter.map u atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun m x _ ↦
      ⟨(hprops m).1 x, (hprops m).2.2.2.2.1 x⟩)))
  have hmem_closed : ∀ {s : Set ((Fin n → ℝ) → ℝ)}, IsClosed s →
      (∀ᶠ m in atTop, u m ∈ s) → Ψ ∈ s := fun hs hev ↦
    hs.mem_of_nhdsWithin_neBot (hclust.mono (le_principal_iff.mpr (eventually_map.mpr hev)))
  have hsum_cont : Continuous (fun f : (Fin n → ℝ) → ℝ ↦ ∑ i : Fin n, f (Pi.single i 1)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_apply _).add ih
  refine ⟨Ψ, fun x ↦ (hΨ_mem x (Set.mem_univ x)).1, fun x ↦ (hΨ_mem x (Set.mem_univ x)).2,
    fun x y ↦ hmem_closed (isClosed_le (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y)))
      (Eventually.of_forall fun m ↦ (hprops m).2.1 x y),
    fun c x ↦ hmem_closed (isClosed_eq (continuous_apply (c • x))
      (continuous_const.mul (continuous_apply x)))
      (Eventually.of_forall fun m ↦ (hprops m).2.2.1 c x),
    hmem_closed (isClosed_eq hsum_cont continuous_const)
      (Eventually.of_forall fun m ↦ (hprops m).2.2.2.1), fun M hM x ↦ ?_⟩
  have hstep : ∀ k₀ : ℕ, (1 - eps k₀) * Ψ (M *ᵥ x) ≤ Ψ x := fun k₀ ↦
    hmem_closed (isClosed_le (continuous_const.mul (continuous_apply (M *ᵥ x)))
      (continuous_apply x)) ((eventually_ge_atTop k₀).mono fun m hm ↦ by
      have heps_le : eps m ≤ eps k₀ := by dsimp [eps]; gcongr
      exact (mul_le_mul_of_nonneg_right (by linarith) ((hprops m).1 _)).trans
        ((hprops m).2.2.2.2.2 M hM x))
  have heps0 : Tendsto eps atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      dsimp only [eps, Function.comp_def]; push_cast; ring
  have htend : Tendsto (fun k₀ : ℕ ↦ (1 - eps k₀) * Ψ (M *ᵥ x)) atTop (𝓝 (Ψ (M *ᵥ x))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub heps0).mul
      (tendsto_const_nhds (x := Ψ (M *ᵥ x)))
  exact le_of_tendsto htend (Eventually.of_forall hstep)

private lemma irreducible_barabanov_bound {n : ℕ} (hn : 0 < n)
    {T : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsCompact T) (h1 : jointSpectralRadius T = 1)
    (hirr : ¬ ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      ⊥ < W ∧ W < ⊤ ∧ ∀ M ∈ T, ∀ x ∈ W, M.toEuclideanLin x ∈ W) :
    Bornology.IsBounded (wordProdSet T) := by
  obtain ⟨Ψ, hΨ_nn, hΨ_ub, hΨ_add, hΨ_smul, hΨ_sum, hΨ_mul⟩ :=
    exists_barabanov_limit_norm hn hK h1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | Ψ x.ofLp = 0}, zero_mem' := by simpa using hΨ_smul 0 0
      add_mem' := fun {x y} hx hy ↦
        le_antisymm ((hΨ_add x.ofLp y.ofLp).trans (by rw [hx, hy, add_zero])) (hΨ_nn _)
      smul_mem' := fun c {x} hx ↦ by change Ψ (c • x.ofLp) = 0; rw [hΨ_smul, hx, mul_zero] }
  have hW_top : W < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h0 (i : Fin n) : Ψ (Pi.single i 1) = 0 :=
      show (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i 1) ∈ W by rw [htop]; trivial
    simp [h0] at hΨ_sum
  have hW_bot : W = ⊥ := by
    by_contra hnb; exact hirr ⟨W, bot_lt_iff_ne_bot.mpr hnb, hW_top, fun M hM x hx ↦
      le_antisymm ((hΨ_mul M hM x.ofLp).trans_eq hx) (hΨ_nn _)⟩
  have hΨ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ Ψ x.ofLp) := by
    rw [Metric.continuous_iff]; refine fun x₀ ε hε ↦ ⟨ε / (n + 1), div_pos hε (by positivity),
      fun x hx ↦ ?_⟩
    have hbd (a b : Fin n → ℝ) : Ψ a - Ψ b ≤ (n : ℝ) * eucNorm (a - b) := by
      have ha := hΨ_add (a - b) b; rw [sub_add_cancel] at ha
      exact (sub_le_iff_le_add.mpr ha).trans ((hΨ_ub _).trans
        ((Finset.sum_le_sum fun i _ ↦ abs_apply_le_eucNorm (a - b) i).trans (by simp)))
    have hneg := hbd x₀.ofLp x.ofLp
    have hub := hbd x.ofLp x₀.ofLp
    rw [show eucNorm (x₀.ofLp - x.ofLp) = ‖x - x₀‖ from norm_sub_rev x₀ x] at hneg
    rw [show eucNorm (x.ofLp - x₀.ofLp) = ‖x - x₀‖ from rfl] at hub
    rw [dist_eq_norm] at hx; rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hneg], hub⟩).trans_lt
      ((mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg n)).trans_lt
        (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single ⟨0, hn⟩ 1),
        by rw [Metric.mem_sphere, dist_zero_right]; exact eucNorm_single_one _⟩
      hΨ_cont.continuousOn
  have hc₁_pos : 0 < Ψ u₀.ofLp := lt_of_le_of_ne (hΨ_nn _) (Ne.symm (by
    change u₀ ∉ W; rw [hW_bot, Submodule.mem_bot]
    intro h0; rw [h0, Metric.mem_sphere, dist_self] at hu₀_mem; norm_num at hu₀_mem))
  have hc₁_le (x : Fin n → ℝ) : Ψ u₀.ofLp * eucNorm x ≤ Ψ x := by
    by_cases hx : x = 0
    · subst hx; simpa [eucNorm] using hΨ_nn 0
    · let vx : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
      have hvx : 0 < ‖vx‖ := norm_pos_iff.mpr (by simpa [vx] using hx)
      have hmin : Ψ u₀.ofLp ≤ Ψ (‖vx‖⁻¹ • vx).ofLp := hu₀_min <| by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hvx, inv_mul_cancel₀ hvx.ne']
      rw [WithLp.ofLp_smul, show vx.ofLp = x from rfl, hΨ_smul, abs_inv, abs_of_pos hvx,
        mul_comm, le_mul_inv_iff₀' hvx] at hmin
      simpa [eucNorm, vx, mul_comm] using hmin
  have hprod_mul : ∀ {k : ℕ} (f : Fin k → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ r, f r ∈ T) → Ψ ((List.ofFn f).prod *ᵥ x) ≤ Ψ x := fun {k} f x hf ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact (hΨ_mul (f 0) (hf 0) _).trans (ih (fun r ↦ f r.succ) (fun r ↦ hf r.succ))
  refine (isBounded_iff_bddAbove_l2OpNorm (wordProdSet T)).mpr ⟨(n : ℝ) / Ψ u₀.ofLp, ?_⟩
  rintro _ ⟨w, ⟨k, _, f, hf, rfl⟩, rfl⟩; rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (Nat.cast_nonneg n) hc₁_pos.le)
    fun x ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hc₁_pos]
  exact (hc₁_le ((List.ofFn f).prod *ᵥ x.ofLp)).trans ((hprod_mul f x.ofLp hf).trans
    ((hΨ_ub x.ofLp).trans ((Finset.sum_le_sum fun i _ ↦
      abs_apply_le_eucNorm x.ofLp i).trans_eq (by simp [eucNorm]))))

private lemma exists_cluster_fixed_point {n : ℕ}
    {T : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsCompact T) (h1 : jointSpectralRadius T = 1)
    (hBdd : Bornology.IsBounded (wordProdSet T)) :
    ∃ E ∈ closure (wordProdSet T), 1 ≤ perronRoot E := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := closure (wordProdSet T)
  have hK_cpt : IsCompact K := isCompact_closure_of_isBounded_matrix hBdd
  obtain ⟨A, hA, hnot⟩ :=
    exists_not_tendsto_backwardProd_zero_of_one_le_jointSpectralRadius hK (le_of_eq h1.symm)
  have hnot_norm : ¬ Tendsto (fun t ↦ ‖backwardProd A t 0‖) atTop (𝓝 0) :=
    mt tendsto_zero_iff_norm_tendsto_zero.mpr hnot
  rw [Metric.tendsto_atTop] at hnot_norm; push Not at hnot_norm
  obtain ⟨δ, _, hfreq⟩ := hnot_norm
  have hfreq' (N : ℕ) : ∃ m ≥ N, δ ≤ ‖backwardProd A m 0‖ := let ⟨m, hm, hd⟩ := hfreq N
    ⟨m, hm, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd⟩
  let t : ℕ → ℕ := Nat.rec (hfreq' 1).choose fun _ prev ↦ (hfreq' (prev + 1)).choose
  have ht0 : 1 ≤ t 0 := (hfreq' 1).choose_spec.1
  have ht_strict : StrictMono t :=
    strictMono_nat_of_lt_succ fun m ↦ (hfreq' (t m + 1)).choose_spec.1
  have ht_norm (m : ℕ) : δ ≤ ‖backwardProd A (t m) 0‖ := Nat.rec (hfreq' 1).choose_spec.2
    (fun m _ ↦ (hfreq' (t m + 1)).choose_spec.2) m
  have hword_mem : ∀ {a b : ℕ}, a < b → backwardProd A b a ∈ K := fun {a b} hab ↦ subset_closure
    ⟨b - a, Nat.sub_pos_of_lt hab, fun r ↦ A (b - a - 1 - r.val + a), fun r ↦ hA _, by
      rw [← backwardProd_eq_list_ofFn_prod (fun s ↦ A (s + a)) (b - a),
        backwardProd_shift A a (b - a) 0, zero_add, Nat.sub_add_cancel hab.le]⟩
  obtain ⟨B, _, φ, hφ_strict, hφ_lim⟩ :=
    hK_cpt.isSeqCompact fun m ↦ hword_mem (ht0.trans (ht_strict.monotone (Nat.zero_le m)))
  have hB_norm : δ ≤ ‖B‖ := ge_of_tendsto hφ_lim.norm (Eventually.of_forall fun m ↦ ht_norm (φ m))
  have hB_ne : B ≠ 0 := fun hB0 ↦ by rw [hB0, norm_zero] at hB_norm; linarith
  have hEm (m : ℕ) : ∃ E ∈ K, E * backwardProd A (t (φ m)) 0 = B := by
    obtain ⟨Em, hEmK, ψ, hψ_strict, hψ_lim⟩ := hK_cpt.isSeqCompact fun l ↦
      hword_mem (ht_strict (hφ_strict (by omega : m < m + 1 + l)))
    have hidx : Tendsto (fun l ↦ m + 1 + ψ l) atTop atTop := tendsto_atTop_atTop.mpr
      fun N ↦ ⟨N, fun l hl ↦ by have hle : l ≤ ψ l := hψ_strict.id_le l; omega⟩
    refine ⟨Em, hEmK, tendsto_nhds_unique (hψ_lim.mul tendsto_const_nhds)
      ((hφ_lim.comp hidx).congr fun l ↦ (backwardProd_mul_backwardProd (Q := A)
        (Nat.zero_le (t (φ m)))
        (ht_strict (hφ_strict (by omega : m < m + 1 + ψ l))).le).symm)⟩
  choose Em hEmK hEm_eq using hEm
  obtain ⟨E, hEK, χ, hχ_strict, hχ_lim⟩ := hK_cpt.isSeqCompact hEmK
  have hEB : E * B = B := tendsto_nhds_unique
    ((hχ_lim.mul (hφ_lim.comp hχ_strict.tendsto_atTop)).congr fun m ↦ hEm_eq (χ m))
    tendsto_const_nhds
  refine ⟨E, hEK, ?_⟩
  obtain ⟨i₀, j₀, hBij⟩ : ∃ i j : Fin n, B i j ≠ 0 := by
    by_contra h0; push Not at h0; exact hB_ne (Matrix.ext h0)
  let v : Fin n → ℂ := fun r ↦ (B r j₀ : ℂ)
  have hEv : (1 - E.map Complex.ofReal) *ᵥ v = 0 := by
    ext r; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero]
    rw [show (E.map Complex.ofReal *ᵥ v) r = ((E * B) r j₀ : ℂ) by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, v, Complex.ofReal_sum],
      congrFun (congrFun hEB r) j₀]
  have hspec : (1 : ℂ) ∈ spectrum ℂ (E.map Complex.ofReal) := by
    rw [spectrum.mem_iff]; rintro ⟨U, hU⟩
    have hUeq : (U : Matrix (Fin n) (Fin n) ℂ) = 1 - E.map Complex.ofReal := by
      simpa [Algebra.algebraMap_eq_smul_one] using hU
    exact hBij (Complex.ofReal_eq_zero.mp (congrFun (by
      rw [← Matrix.one_mulVec v, ← Units.inv_mul U, hUeq, ← Matrix.mulVec_mulVec, hEv,
        Matrix.mulVec_zero] : v = 0) i₀))
  refine (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg E)).mp ?_
  rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot E, ENNReal.ofReal_one,
    spectralRadius_eq_of_unital]
  simpa using le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (E.map Complex.ofReal)) ↦
    ‖k‖ₑ) (1 : ℂ) hspec

private lemma bergerWang_block_step {n p q d : ℕ} {T : Set (Matrix (Fin n) (Fin n) ℝ)}
    (Q : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (hQQt : Q * Qᵀ = 1) (hQtQ : Qᵀ * Q = 1)
    (hlow : ∀ M ∈ T, (Qᵀ * M * Q).toBlocks₂₁ = 0)
    (proj : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hprod : ∀ {k : ℕ} (M' : Fin k → Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ),
      (∀ r, (M' r).toBlocks₂₁ = 0) →
      (List.ofFn fun r ↦ proj (M' r)).prod = proj (List.ofFn M').prod)
    (hroot_le : ∀ N : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ,
      N.toBlocks₂₁ = 0 → perronRoot (proj N) ≤ perronRoot N) {ε : ℝ}
    (hih : ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix (Fin d) (Fin d) ℝ),
      (∀ r, f r ∈ proj '' ((fun M ↦ Qᵀ * M * Q) '' T)) ∧
      1 - ε < perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹) :
    ∃ (k : ℕ) (_ : 0 < k) (g : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ r, g r ∈ T) ∧ 1 - ε < perronRoot (List.ofFn g).prod ^ (k : ℝ)⁻¹ := by
  obtain ⟨k, hk, f, hf, hper⟩ := hih
  choose M' hM'T' hM'p using fun r ↦ hf r; choose g hgT hgM using fun r ↦ hM'T' r
  have hM'_low (r) : (M' r).toBlocks₂₁ = 0 := by rw [← hgM r]; exact hlow (g r) (hgT r)
  have hroot : perronRoot (List.ofFn f).prod ≤ perronRoot (List.ofFn g).prod := by
    rw [show (List.ofFn f).prod = proj (List.ofFn M').prod by
      rw [← hprod M' hM'_low]; congr 1; exact List.ofFn_inj.mpr (funext fun r ↦ (hM'p r).symm)]
    calc perronRoot (proj (List.ofFn M').prod) ≤ perronRoot (List.ofFn M').prod :=
          hroot_le _ (list_ofFn_fromBlocks_upper_blocks M' hM'_low).1
      _ = perronRoot (Qᵀ * (List.ofFn g).prod * Q) := by rw [show M' = fun r ↦ Qᵀ * g r * Q from
          funext fun r ↦ (hgM r).symm, list_ofFn_conj_isometry hQQt hQtQ g]
      _ = perronRoot (List.ofFn g).prod := perronRoot_conj_isometry hQQt hQtQ _
  exact ⟨k, hk, g, hgT,
    hper.trans_le (Real.rpow_le_rpow (perronRoot_nonneg _) hroot (by positivity))⟩

private lemma bergerWang_fin_compact :
    ∀ n : ℕ, ∀ T : Set (Matrix (Fin n) (Fin n) ℝ), IsCompact T → jointSpectralRadius T = 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
        (∀ r, f r ∈ T) ∧ 1 - ε < perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro T hK h1 ε hε0 hε1
  have hn_pos : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    rw [jointSpectralRadius_of_isEmpty] at h1; norm_num at h1
  by_cases hred : ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      ⊥ < W ∧ W < ⊤ ∧ ∀ M ∈ T, ∀ x ∈ W, M.toEuclideanLin x ∈ W
  · obtain ⟨W, hW_bot, hW_top, hW_inv⟩ := hred
    obtain ⟨p, q, hp_lt, hq_lt, Q, hQQt, hQtQ, hlow⟩ :=
      reducible_block_decomposition T W hW_bot hW_top hW_inv
    let T' : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := (fun M ↦ Qᵀ * M * Q) '' T
    have hT'_cpt : IsCompact T' :=
      hK.image ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    have hT'_low : ∀ N ∈ T', N.toBlocks₂₁ = 0 := by rintro _ ⟨M, hM, rfl⟩; exact hlow M hM
    have hmax : max (jointSpectralRadius (Matrix.toBlocks₁₁ '' T'))
        (jointSpectralRadius (Matrix.toBlocks₂₂ '' T')) = 1 := by
      rw [← jointSpectralRadius_fromBlocks_upper hT'_cpt.isBounded hT'_low, ← h1]
      exact jointSpectralRadius_conj_isometry T hQQt hQtQ
    rcases le_total (jointSpectralRadius (Matrix.toBlocks₁₁ '' T'))
        (jointSpectralRadius (Matrix.toBlocks₂₂ '' T')) with hle | hle
    · exact bergerWang_block_step Q hQQt hQtQ hlow Matrix.toBlocks₂₂
        (fun M' hM' ↦ (list_ofFn_fromBlocks_upper_blocks M' hM').2.2.symm)
        (fun N hN ↦ by rw [perronRoot_fromBlocks_upper hN]; exact le_max_right _ _)
        (ih q hq_lt (Matrix.toBlocks₂₂ '' T') (hT'_cpt.image (continuous_matrix fun i j ↦
          continuous_apply_apply (Sum.inr i) (Sum.inr j)))
          (by rwa [max_eq_right hle] at hmax) ε hε0 hε1)
    · exact bergerWang_block_step Q hQQt hQtQ hlow Matrix.toBlocks₁₁
        (fun M' hM' ↦ (list_ofFn_fromBlocks_upper_blocks M' hM').2.1.symm)
        (fun N hN ↦ by rw [perronRoot_fromBlocks_upper hN]; exact le_max_left _ _)
        (ih p hp_lt (Matrix.toBlocks₁₁ '' T') (hT'_cpt.image (continuous_matrix fun i j ↦
          continuous_apply_apply (Sum.inl i) (Sum.inl j)))
          (by rwa [max_eq_left hle] at hmax) ε hε0 hε1)
  · obtain ⟨E, hEK, hE1⟩ :=
      exists_cluster_fixed_point hK h1 (irreducible_barabanov_bound hn_pos hK h1 hred)
    obtain ⟨w, hw_per, k, hk, f, hf, rfl⟩ := (mem_closure_iff.mp hEK) _
      (isOpen_Ioi.preimage continuous_perronRoot) (show 1 - ε < perronRoot E by linarith)
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have hpow1 : 1 - ε ≤ (1 - ε) ^ (k : ℝ)⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge h1e (by linarith)
        ((inv_le_one₀ (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast hk))
    exact ⟨k, hk, f, hf,
      hpow1.trans_lt (Real.rpow_lt_rpow h1e.le hw_per (inv_pos.mpr (Nat.cast_pos.mpr hk)))⟩

private lemma list_ofFn_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {k : ℕ} (f : Fin k → Matrix ι ι ℝ) :
    (List.ofFn f).prod.submatrix e e = (List.ofFn fun r ↦ (f r).submatrix e e).prod := by
  induction k with
  | zero => simp [List.ofFn_zero, List.prod_nil]
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← ih,
      Matrix.submatrix_mul (f 0) (List.ofFn fun r ↦ f r.succ).prod e e e e.bijective]

/-- **Berger–Wang spectral theorem**: for any bounded set `S` of finite real square matrices,
the Rota–Strang joint spectral radius equals the supremum of
`(perronRoot (List.ofFn f).prod) ^ (1 / k)` over all nonempty finite words `f` in `S`. -/
theorem jointSpectralRadius_eq_iSup_perronRoot_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) :
    jointSpectralRadius S =
      sSup {x : ℝ | ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix ι ι ℝ),
        (∀ r, f r ∈ S) ∧ x = perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹} := by
  let W : Set ℝ := {x : ℝ | ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → Matrix ι ι ℝ),
    (∀ r, f r ∈ S) ∧ x = perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹}
  change jointSpectralRadius S = sSup W
  have hW_nn : ∀ x ∈ W, 0 ≤ x := fun _ ⟨_, _, _, _, h⟩ ↦
    h ▸ Real.rpow_nonneg (perronRoot_nonneg _) _
  have hW_ub : ∀ x ∈ W, x ≤ jointSpectralRadius S := fun _ ⟨_, hk, _, hf, h⟩ ↦
    h ▸ perronRoot_prod_rpow_le_jointSpectralRadius hS hk hf
  refine le_antisymm ?_ (Real.sSup_le hW_ub (jointSpectralRadius_nonneg S))
  by_cases hpos : 0 < jointSpectralRadius S
  · by_contra hlt; push Not at hlt
    have hsSup_nn : 0 ≤ sSup W := Real.sSup_nonneg hW_nn
    set r := jointSpectralRadius S; let ε : ℝ := (r - sSup W) / (2 * r)
    have hε0 : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
    have hε1 : ε < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; linarith
    let U : Set (Matrix ι ι ℝ) := r⁻¹ • S; let T : Set (Matrix ι ι ℝ) := closure U
    have hT_cpt : IsCompact T :=
      isCompact_closure_of_isBounded_matrix (isBounded_smul_matrix r⁻¹ hS)
    have hT_jsr : jointSpectralRadius T = 1 := by
      rw [jointSpectralRadius_closure, jointSpectralRadius_smul,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    obtain ⟨k, hk, f_fin, hf_fin, hper_fin⟩ := bergerWang_fin_compact (Fintype.card ι)
      ((fun M ↦ M.submatrix e e) '' T)
      (hT_cpt.image (continuous_matrix fun i j ↦ continuous_apply_apply (e i) (e j)))
      (by rw [← hT_jsr]; exact jointSpectralRadius_submatrix_equiv e T) ε hε0 hε1
    choose f hf_T hf_sub using fun s ↦ hf_fin s
    have hf_per : 1 - ε < perronRoot (List.ofFn f).prod ^ (k : ℝ)⁻¹ := by
      have hsub : (List.ofFn f).prod.submatrix e e = (List.ofFn f_fin).prod := by
        rw [list_ofFn_submatrix_equiv]; congr 1; exact List.ofFn_inj.mpr (funext hf_sub)
      rwa [← perronRoot_submatrix_equiv e (List.ofFn f).prod, hsub]
    have hf_clos : f ∈ closure (Set.univ.pi fun _ : Fin k ↦ U) := by
      rw [closure_pi_set]; exact fun s _ ↦ hf_T s
    obtain ⟨g, hg_per, hg_mem⟩ := (mem_closure_iff.mp hf_clos) _
      (isOpen_Ioi.preimage ((continuous_perronRoot.comp (continuous_list_ofFn_prod k)).rpow_const
        fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg k)))) hf_per
    choose h hh_S hg_eq using fun i ↦ hg_mem i (Set.mem_univ i)
    have hr_nn : 0 ≤ r⁻¹ := (inv_pos.mpr hpos).le
    have hper_g : perronRoot (List.ofFn g).prod ^ (k : ℝ)⁻¹ =
        r⁻¹ * perronRoot (List.ofFn h).prod ^ (k : ℝ)⁻¹ := by
      rw [show (List.ofFn g).prod = (r⁻¹) ^ k • (List.ofFn h).prod by
        rw [show g = fun i ↦ r⁻¹ • h i from funext fun i ↦ (hg_eq i).symm, list_ofFn_smul_mat],
        perronRoot_smul, abs_of_nonneg (pow_nonneg hr_nn k), Real.mul_rpow (pow_nonneg hr_nn k)
        (perronRoot_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hr_nn,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    change 1 - ε < perronRoot (List.ofFn g).prod ^ (k : ℝ)⁻¹ at hg_per; rw [hper_g] at hg_per
    have hmul := mul_lt_mul_of_pos_left hg_per hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hper_h_le := le_csSup ⟨r, hW_ub⟩ ⟨k, hk, h, hh_S, rfl⟩
    linarith [show r * (1 - ε) = (r + sSup W) / 2 by dsimp only [ε]; field_simp [hpos.ne']; ring]
  · rw [le_antisymm (not_lt.mp hpos) (jointSpectralRadius_nonneg S)]
    exact Real.sSup_nonneg hW_nn

/-! ### 4. Continuity of finite-family JSR and concrete witness -/

private lemma continuous_finset_sup' {X β : Type*} [TopologicalSpace X] {s : Finset β}
    (hs : s.Nonempty) (f : β → X → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  refine Finset.Nonempty.cons_induction
    (motive := fun t ht ↦ (∀ b ∈ t, Continuous (f b)) → Continuous (fun x ↦ t.sup' ht (f · x)))
    (fun a hf' ↦ by simpa using hf' a (Finset.mem_singleton_self a)) (fun a s ha hs' ih hf' ↦ by
      rw [show (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (f · x)) =
          fun x ↦ max (f a x) (s.sup' hs' (f · x)) from funext fun _ ↦ Finset.sup'_cons ..]
      exact (hf' a (Finset.mem_cons_self a s)).max
        (ih fun b hb ↦ hf' b (Finset.mem_cons_of_mem hb))) hs hf

/-- **Continuity of finite-family joint spectral radius**: for any finite index type `α`,
if `A : X → α → Matrix ι ι ℝ` has continuous matrix entries `x ↦ A x i`, then
`x ↦ jointSpectralRadius (Set.range (A x))` is continuous on `X`. -/
theorem continuous_jointSpectralRadius_family {ι X α : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] [Finite α] (A : X → α → Matrix ι ι ℝ)
    (hA : ∀ i, Continuous (fun x ↦ A x i)) :
    Continuous (fun x ↦ jointSpectralRadius (Set.range (A x))) := by
  by_cases hι : Nonempty ι
  · by_cases hα : Nonempty α
    · have : Nonempty α := hα; let i₀ := hα.some; let _ : Fintype α := Fintype.ofFinite α
      have hS : ∀ x, Bornology.IsBounded (Set.range (A x)) :=
        fun x ↦ (Set.finite_range _).isBounded
      let supG (k : {k : ℕ // 0 < k}) (x : X) : ℝ := Finset.univ.sup' Finset.univ_nonempty
        fun g : Fin k.val → α ↦ ‖(List.ofFn fun r ↦ A x (g r)).prod‖
      have hUpper : UpperSemicontinuous (fun x ↦ jointSpectralRadius (Set.range (A x))) := by
        rw [show (fun x ↦ jointSpectralRadius (Set.range (A x))) =
            fun x ↦ ⨅ k : {k : ℕ // 0 < k}, supG k x ^ (k.val : ℝ)⁻¹ by
          funext x; rw [jointSpectralRadius_eq_iInf_opNorm]
          refine congrArg iInf (funext fun k ↦ congrArg (· ^ (k.val : ℝ)⁻¹) (le_antisymm ?_
            (Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦
              norm_list_prod_le_jointProductOpNormSup (hS x) k.property fun r ↦ ⟨g r, rfl⟩)))
          rw [jointProductOpNormSup_def]
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k.val ↦ A x i₀).prod‖, hι, Set.range_nonempty _,
            hS x, fun _ ↦ A x i₀, fun _ ↦ ⟨i₀, rfl⟩, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩; choose g hg using fun r ↦ hf r
          rw [show f = fun r ↦ A x (g r) from funext fun r ↦ (hg r).symm]
          exact Finset.le_sup' (f := fun g : Fin k.val → α ↦ ‖(List.ofFn fun r ↦ A x (g r)).prod‖)
            (Finset.mem_univ g)]
        refine upperSemicontinuous_ciInf (fun x ↦ ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ Real.rpow_nonneg
          ((norm_nonneg _).trans (Finset.le_sup'
            (f := fun g : Fin k.val → α ↦ ‖(List.ofFn fun r ↦ A x (g r)).prod‖)
            (Finset.mem_univ fun _ ↦ i₀))) _⟩)
          fun k ↦ ((continuous_finset_sup' Finset.univ_nonempty _ fun g _ ↦ continuous_norm.comp
            ((continuous_list_ofFn_prod k.val).comp (continuous_pi fun r ↦ hA (g r)))).rpow_const
            fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg k.val))).upperSemicontinuous
      have hLower : LowerSemicontinuous (fun x ↦ jointSpectralRadius (Set.range (A x))) := by
        let I := Σ k : {k : ℕ // 0 < k}, (Fin k.val → α)
        let G : I → X → ℝ := fun ⟨k, g⟩ x ↦
          perronRoot (List.ofFn fun r ↦ A x (g r)).prod ^ (k.val : ℝ)⁻¹
        have : Nonempty I := ⟨⟨⟨1, Nat.one_pos⟩, fun _ ↦ i₀⟩⟩
        have hBdd : ∀ x, BddAbove (Set.range fun p : I ↦ G p x) := fun x ↦
          ⟨jointSpectralRadius (Set.range (A x)), by
            rintro _ ⟨⟨k, g⟩, rfl⟩
            exact perronRoot_prod_rpow_le_jointSpectralRadius (hS x) k.property fun r ↦ ⟨g r, rfl⟩⟩
        rw [show (fun x ↦ jointSpectralRadius (Set.range (A x))) =
            fun x ↦ ⨆ p : I, G p x from funext fun x ↦ by
          rw [jointSpectralRadius_eq_iSup_perronRoot_prod (hS x)]
          refine le_antisymm (csSup_le ⟨_, 1, Nat.one_pos, fun _ ↦ A x i₀, fun _ ↦ ⟨i₀, rfl⟩, rfl⟩
            (by rintro _ ⟨k, hk, f, hf, rfl⟩; choose g hg using fun r ↦ hf r
                rw [show f = fun r ↦ A x (g r) from funext fun r ↦ (hg r).symm]
                exact le_ciSup (hBdd x) ⟨⟨k, hk⟩, g⟩))
            (ciSup_le fun ⟨k, g⟩ ↦ le_csSup ⟨_, fun _ ⟨_, hk', _, hf, e⟩ ↦
              e ▸ perronRoot_prod_rpow_le_jointSpectralRadius (hS x) hk' hf⟩
              ⟨k.val, k.property, fun r ↦ A x (g r), fun r ↦ ⟨g r, rfl⟩, rfl⟩)]
        exact lowerSemicontinuous_ciSup hBdd fun ⟨k, g⟩ ↦ ((continuous_perronRoot.comp
          ((continuous_list_ofFn_prod k.val).comp (continuous_pi fun r ↦ hA (g r)))).rpow_const
          fun _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg k.val))).lowerSemicontinuous
      exact continuous_iff_lower_upperSemicontinuous.mpr ⟨hLower, hUpper⟩
    · have := not_nonempty_iff.mp hα
      simpa [Set.range_eq_empty] using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  · have := not_nonempty_iff.mp hι
    simpa [jointSpectralRadius_of_isEmpty] using
      (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))

private lemma perronRoot_eq_zero_of_sq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsq : A ^ 2 = 0) : perronRoot A = 0 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]; refine le_antisymm ?_ (gelfandRadius_nonneg _)
  have hpow := gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) (n := 2) (by norm_num)
  rw [show (A.map Complex.ofReal) ^ 2 = (A ^ 2).map Complex.ofReal by
      ext i j; simp [sq, Matrix.mul_apply], hsq,
    show (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 0 by ext i j; simp,
    norm_zero] at hpow
  nlinarith [sq_nonneg (gelfandRadius (A.map Complex.ofReal))]

private lemma linfty_opNorm_fin2_le {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h0 : |M 0 0| + |M 0 1| ≤ s) (h1 : |M 1 0| + |M 1 1| ≤ s) : ‖M‖ ≤ s := by
  rw [Matrix.linfty_opNorm_def]; let c : ℝ≥0 := ⟨s, hs⟩
  change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (c : ℝ)
  rw [NNReal.coe_le_coe]; refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simp only [Fin.sum_univ_two, coe_nnNorm, Real.norm_eq_abs]; fin_cases i <;> assumption

/-- Concrete `Fin 2` continuity and Berger–Wang witness: for the parameterized family
`A₀ := !![0, 1; 0, 0]` and `A₁ t := !![0, 0; t, 0]`, the map `t ↦ jointSpectralRadius {A₀, A₁ t}`
is continuous on `ℝ`, `perronRoot A₀ = 0`, `perronRoot (A₁ 1) = 0`, and yet
`jointSpectralRadius {A₀, A₁ t} = √|t|` for every `t : ℝ`. -/
theorem exists_fin_two_jsr_family_continuous_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 0, 0]
    let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ !![(0 : ℝ), 0; t, 0]
    Continuous (fun t : ℝ ↦ jointSpectralRadius ({A₀, A₁ t} : Set (Matrix (Fin 2) (Fin 2) ℝ))) ∧
      perronRoot A₀ = 0 ∧ perronRoot (A₁ 1) = 0 ∧
      ∀ t : ℝ, jointSpectralRadius ({A₀, A₁ t} : Set (Matrix (Fin 2) (Fin 2) ℝ)) = √|t| := by
  intro A₀ A₁
  have hrange (t : ℝ) : Set.range ![A₀, A₁ t] =
      ({A₀, A₁ t} : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext M; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hcont : Continuous (fun t : ℝ ↦
      jointSpectralRadius ({A₀, A₁ t} : Set (Matrix (Fin 2) (Fin 2) ℝ))) :=
    (continuous_jointSpectralRadius_family (fun t ↦ ![A₀, A₁ t]) fun i ↦ by
      fin_cases i <;> [exact continuous_const; exact continuous_matrix fun r c ↦ by
        fin_cases r <;> fin_cases c <;> simp [A₁] <;> continuity]).congr fun t ↦ by rw [hrange t]
  have hnil0 : A₀ ^ 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, sq]
  have hnil1 : A₁ 1 ^ 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, sq]
  refine ⟨hcont, perronRoot_eq_zero_of_sq_zero hnil0, perronRoot_eq_zero_of_sq_zero hnil1,
    fun t ↦ ?_⟩
  by_cases ht : t = 0
  · subst ht; have hA1z : A₁ 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
    have hsup2 : jointProductOpNormSup ({A₀, A₁ 0} : Set (Matrix (Fin 2) (Fin 2) ℝ)) 2 ≤ 0 := by
      rw [jointProductOpNormSup_def]
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin 2 ↦ A₀).prod‖, inferInstance, ⟨A₀, Or.inl rfl⟩,
        (Set.toFinite _).isBounded, fun _ ↦ A₀, fun _ ↦ Or.inl rfl, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_zero,
        List.prod_nil, mul_one]
      rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> simp [h0, h1, ← sq, hnil0, hA1z]
    have hle := jointSpectralRadius_le_jointProductOpNormSup_rpow
      ({A₀, A₁ 0} : Set (Matrix (Fin 2) (Fin 2) ℝ)) (k := 2) (by norm_num)
    rw [le_antisymm hsup2 (jointProductOpNormSup_nonneg _ 2), Real.zero_rpow (by norm_num)] at hle
    simpa [abs_zero, Real.sqrt_zero] using le_antisymm hle (jointSpectralRadius_nonneg _)
  · let s : ℝ := √|t|; have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr ht)
    have hs_sq : s * s = |t| := Real.mul_self_sqrt (abs_nonneg t)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, s]
    have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
      (by simp [P, Matrix.det_diagonal, hs_pos.ne'])
    have hP_inv : P⁻¹ = Matrix.diagonal ![1, s⁻¹] := Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, hs_pos.ne']
    have hconj_ub : jointSpectralRadius ({A₀, A₁ t} : Set (Matrix (Fin 2) (Fin 2) ℝ)) ≤ s := by
      rw [← jointSpectralRadius_conj ({A₀, A₁ t} : Set _) hP_unit]
      refine jointSpectralRadius_le_of_norm_le hs_pos.le ?_; rintro _ ⟨M, (rfl | rfl), rfl⟩
      · have hC0 : P⁻¹ * A₀ * P = !![(0 : ℝ), s; 0, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [P, hP_inv, A₀]
        exact linfty_opNorm_fin2_le hs_pos.le
          (by simp [hC0, abs_of_pos hs_pos]) (by simp [hC0, hs_pos.le])
      · have hC1 : P⁻¹ * A₁ t * P = !![(0 : ℝ), 0; t / s, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [P, hP_inv, A₁, div_eq_inv_mul]
        exact linfty_opNorm_fin2_le hs_pos.le (by simp [hC1, hs_pos.le])
          (by simp [hC1, abs_div, abs_of_pos hs_pos, ← hs_sq, mul_div_cancel_right₀ _ hs_pos.ne'])
    have hprod_per : |t| ≤ perronRoot (A₀ * A₁ t) := by
      let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
      have hM : A₀ * A₁ t = !![t, 0; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁]
      have hspec : (t : ℂ) ∈ spectrum ℂ ((A₀ * A₁ t).map Complex.ofReal) := by
        rw [hM, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
        simp [Algebra.algebraMap_eq_smul_one]
      refine (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg _)).mp ?_
      rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot _, ← Real.norm_eq_abs,
        ← Complex.norm_real, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ℝ≥0∞)) (t : ℂ) hspec
    have hbw := perronRoot_prod_rpow_le_jointSpectralRadius
      ((Set.toFinite ({A₀, A₁ t} : Set _)).isBounded) (k := 2) (by norm_num)
      (f := ![A₀, A₁ t]) fun r ↦ by fin_cases r <;> simp
    rw [show (List.ofFn ![A₀, A₁ t]).prod = A₀ * A₁ t by simp [List.ofFn_succ]] at hbw
    have hpow : s ≤ perronRoot (A₀ * A₁ t) ^ ((2 : ℕ) : ℝ)⁻¹ := by
      simpa [s, Real.sqrt_eq_rpow, one_div] using
        Real.rpow_le_rpow (abs_nonneg t) hprod_per (z := ((2 : ℕ) : ℝ)⁻¹) (by positivity)
    exact le_antisymm hconj_ub (hpow.trans hbw)

end Matrix
