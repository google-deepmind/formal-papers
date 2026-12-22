module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# Hermitian von Neumann Trace Bounds, Thin Polar Decomposition, and Wielandt Minimax

For finite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops three foundational tools
of Hermitian spectral theory:

1. **Complex and real Hermitian von Neumann trace bounds**: realness of `(A * B).trace` and sharp
   upper and lower eigenvalue-pairing trace inequalities via Schur–Horn majorization
   (`Matrix.IsHermitian.trace_mul_eq_ofReal`,
   `Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀`,
   `Matrix.IsHermitian.sum_eigenvalues₀_rev_mul_le_re_trace_mul`).
2. **Thin polar decomposition**: for tall or square matrices `Y : Matrix (Fin d) (Fin k) 𝕜`
   (`k ≤ d`), existence of an isometric matrix `U : Matrix (Fin d) (Fin k) 𝕜` (`Uᴴ * U = 1`)
   factoring `Y = U * CFC.sqrt (Yᴴ * Y)`
   (`Matrix.exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le`).
3. **Wielandt subspace selection and minimax trace inequalities**: inductive construction of an
   orthonormal family compatible with both an increasing head flag `U` and a decreasing tail flag
   `W` (`Matrix.wielandt_subspace_exists_of_finrank`, `Matrix.wielandt_subspace_exists`), yielding
   the lower and upper Wielandt minimax trace-selection inequalities
   (`Matrix.IsHermitian.exists_isometry_sum_eigenvalues₀_le_re_trace`,
   `Matrix.IsHermitian.exists_isometry_re_trace_le_sum_eigenvalues₀`).

## Main declarations

- `Matrix.IsHermitian.trace_mul_eq_ofReal`,
  `Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues₀`,
  `Matrix.IsHermitian.sum_eigenvalues₀_rev_mul_le_re_trace_mul`.
- `Matrix.exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le`.
- `Matrix.wielandt_subspace_exists_of_finrank`, `Matrix.wielandt_subspace_exists`,
  `Matrix.IsHermitian.exists_isometry_sum_eigenvalues₀_le_re_trace`,
  `Matrix.IsHermitian.exists_isometry_re_trace_le_sum_eigenvalues₀`.

## References

* Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller, *New
  bounds on the condition number of the Hessian of the preconditioned variational data
  assimilation problem*, arXiv:2010.08416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Hermitian von Neumann Trace Bounds -/

section HermitianTraceBounds

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The trace of the product of two Hermitian matrices over `ℝ` or `ℂ` equals the coercion of its
real part. -/
theorem IsHermitian.trace_mul_eq_ofReal {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace = ((RCLike.re (A * B).trace : ℝ) : 𝕜) := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hconj)).symm

variable [DecidableEq n]

private lemma sum_eigenvalues₀_eq_re_trace_local {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i = RCLike.re A.trace := by
  have htr : RCLike.re A.trace = ∑ i : n, hA.eigenvalues i := by
    rw [hA.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re (hA.eigenvalues i)
  rw [htr, ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [IsHermitian.eigenvalues]

/-- **Hermitian von Neumann upper trace inequality**: for Hermitian `A, B : Matrix n n 𝕜`,
`RCLike.re (A * B).trace ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i`. -/
theorem IsHermitian.re_trace_mul_le_sum_eigenvalues₀ {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤
      ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * hB.eigenvalues₀ i := by
  have hTA := isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
  let e := hTA.eigenvectorBasis finrank_euclideanSpace
  have hschur := hTB.sum_mul_re_inner_apply_self_le_sum_mul_eigenvalues
    finrank_euclideanSpace e hA.eigenvalues₀_antitone
  have htr : RCLike.re (A * B).trace = ∑ k : Fin (Fintype.card n),
      hA.eigenvalues₀ k * RCLike.re ⟪B.toEuclideanLin (e k), e k⟫_𝕜 := by
    have hmat : (A * B).trace = ((A * B).toEuclideanLin).trace 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun n 𝕜).toBasis,
        toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    rw [hmat, LinearMap.trace_eq_sum_inner _ e, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heig : A.toEuclideanLin (e k) = (hA.eigenvalues₀ k : 𝕜) • e k :=
      hTA.apply_eigenvectorBasis finrank_euclideanSpace k
    have hcomp : (A * B).toEuclideanLin (e k) = A.toEuclideanLin (B.toEuclideanLin (e k)) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, ← hTA (e k) (B.toEuclideanLin (e k)), heig, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_re_symm]
  exact htr ▸ hschur

/-- **Hermitian von Neumann lower trace inequality**: for Hermitian `A, B : Matrix n n 𝕜`,
`∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev ≤ RCLike.re (A * B).trace`. -/
theorem IsHermitian.sum_eigenvalues₀_rev_mul_le_re_trace_mul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * hB.eigenvalues₀ i.rev ≤
      RCLike.re (A * B).trace := by
  have hneg := hA.re_trace_mul_le_sum_eigenvalues₀ hB.neg
  have heig : ∀ i : Fin (Fintype.card n), hB.neg.eigenvalues₀ i = -hB.eigenvalues₀ i.rev :=
    fun i ↦ by
      rw [← hB.neg.eigenvaluesInc_rev_eq_eigenvalues₀, hB.eigenvaluesInc_neg, Fin.rev_rev,
        hB.eigenvaluesInc_def]
  simp_rw [Matrix.mul_neg, trace_neg, map_neg, heig, mul_neg, Finset.sum_neg_distrib] at hneg
  linarith

end HermitianTraceBounds

/-! ### 2. Thin Polar Decomposition for Tall and Square Matrices -/

section ThinPolar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Thin polar decomposition**: every matrix `Y : Matrix (Fin d) (Fin k) 𝕜` with `k ≤ d` factors
as `Y = U * CFC.sqrt (Yᴴ * Y)` for an isometric matrix `U : Matrix (Fin d) (Fin k) 𝕜` with
`Uᴴ * U = 1`. -/
theorem exists_isometry_mul_sqrt_conjTranspose_mul_self_of_le {d k : ℕ} (hkd : k ≤ d)
    (Y : Matrix (Fin d) (Fin k) 𝕜) :
    ∃ U : Matrix (Fin d) (Fin k) 𝕜, Uᴴ * U = 1 ∧ Y = U * CFC.sqrt (Yᴴ * Y) := by
  let G : Matrix (Fin k) (Fin k) 𝕜 := Yᴴ * Y
  let S : Matrix (Fin k) (Fin k) 𝕜 := CFC.sqrt G
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self Y
  have hS_psd : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  let b := hS_herm.eigenvectorBasis
  let μ := hS_herm.eigenvalues
  have hY_inner : ∀ i j : Fin k,
      ⟪Y.toEuclideanLin (b i), Y.toEuclideanLin (b j)⟫_𝕜 =
        if i = j then ((μ i : ℝ) : 𝕜) ^ 2 else 0 := fun i j ↦ by
    have hadj : ⟪Y.toEuclideanLin (b i), Y.toEuclideanLin (b j)⟫_𝕜 =
        ⟪b i, G.toEuclideanLin (b j)⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      simp only [G, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hSS : G.toEuclideanLin (b j) = S.toEuclideanLin (S.toEuclideanLin (b j)) := by
      rw [← hS_sq]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    have hSb : ∀ r : Fin k, S.toEuclideanLin (b r) = (μ r : 𝕜) • b r := fun r ↦ by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
        hS_herm.mulVec_eigenvectorBasis r
    rw [hadj, hSS, hSb j, map_smul, hSb j, smul_smul, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with hij
    · subst hij; rw [mul_one, sq]
    · rw [mul_zero]
  let w₀ : Fin d → EuclideanSpace 𝕜 (Fin d) := fun a ↦
    if ha : a.val < k then ((μ ⟨a.val, ha⟩ : ℝ) : 𝕜)⁻¹ • Y.toEuclideanLin (b ⟨a.val, ha⟩) else 0
  let s : Set (Fin d) := {a : Fin d | ∃ ha : a.val < k, μ ⟨a.val, ha⟩ ≠ 0}
  have hw₀_ortho : Orthonormal 𝕜 (s.domRestrict w₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a₁, ha₁, hμ₁⟩ ⟨a₂, ha₂, hμ₂⟩
    have hj₂ : ((μ ⟨a₂.val, ha₂⟩ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hμ₂
    simp only [Set.domRestrict_apply, w₀, ha₁, ha₂, ↓reduceDIte, inner_smul_left,
      inner_smul_right, RCLike.conj_inv, RCLike.conj_ofReal, hY_inner]
    by_cases h12 : (⟨a₁.val, ha₁⟩ : Fin k) = ⟨a₂.val, ha₂⟩
    · have haeq : (⟨a₁, ha₁, hμ₁⟩ : s) = ⟨a₂, ha₂, hμ₂⟩ := by
        ext1; exact Fin.ext (by simpa using congrArg Fin.val h12)
      simp only [h12, haeq, ↓reduceIte]; field_simp [hj₂]
    · have hane : (⟨a₁, ha₁, hμ₁⟩ : s) ≠ ⟨a₂, ha₂, hμ₂⟩ := fun h ↦
        h12 (Fin.ext (congrArg (fun p : s ↦ p.val.val) h))
      simp only [h12, hane, ↓reduceIte, mul_zero]
  obtain ⟨w, hw⟩ := hw₀_ortho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U₀ : Matrix (Fin d) (Fin k) 𝕜 := Matrix.of fun i j ↦ w (Fin.castLE hkd j) i
  let Q : Matrix (Fin k) (Fin k) 𝕜 := (hS_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) 𝕜)
  let U : Matrix (Fin d) (Fin k) 𝕜 := U₀ * Qᴴ
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext i j
    have hinner : (U₀ᴴ * U₀) i j = ⟪w (Fin.castLE hkd i), w (Fin.castLE hkd j)⟫_𝕜 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, U₀, of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp w.orthonormal]
    simp only [Matrix.one_apply, Fin.castLE_inj]
  have hQr : Q * Qᴴ = 1 := by
    simpa [Q, star_eq_conjTranspose] using Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
  refine ⟨U, ?_, ?_⟩
  · calc Uᴴ * U = Q * (U₀ᴴ * U₀) * Qᴴ := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀, Matrix.mul_one, hQr]
  · have hYQ : Y * Q = (U * S) * Q := by
      ext i j
      have hLHS : (Y * Q) i j = (Y.toEuclideanLin (b j)).ofLp i := by
        change (Y * Q).col j i = _
        rw [col_mul_eq_mulVec_col, hS_herm.eigenvectorUnitary_col_eq j]; rfl
      have hRHS : ((U * S) * Q) i j = ((μ j : 𝕜) • (w (Fin.castLE hkd j)).ofLp) i := by
        have hcol2 : S *ᵥ Q.col j = (μ j : 𝕜) • (b j).ofLp := by
          rw [hS_herm.eigenvectorUnitary_col_eq j]
          simpa only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
            hS_herm.mulVec_eigenvectorBasis j
        have hcol3 : Qᴴ *ᵥ (b j).ofLp = Pi.single j 1 := by
          simpa [Q, star_eq_conjTranspose] using hS_herm.star_eigenvectorUnitary_mulVec j
        change ((U * S) * Q).col j i = _
        rw [col_mul_eq_mulVec_col, ← mulVec_mulVec, hcol2, mulVec_smul]
        change ((μ j : 𝕜) • ((U₀ * Qᴴ) *ᵥ (b j).ofLp)) i = _
        rw [← mulVec_mulVec, hcol3, mulVec_single]
        simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.op_one, one_smul, U₀, col_apply,
          of_apply]
      rw [hLHS, hRHS]
      by_cases hμj : μ j = 0
      · have hnorm0 : ‖Y.toEuclideanLin (b j)‖ ^ 2 = 0 := by
          have hin := congrArg RCLike.re (hY_inner j j)
          simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
            hμj, zero_pow two_ne_zero] at hin
          exact hin
        have hY0 : Y.toEuclideanLin (b j) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        simp [hY0, hμj]
      · have hwj : w (Fin.castLE hkd j) = ((μ j : ℝ) : 𝕜)⁻¹ • Y.toEuclideanLin (b j) := by
          rw [hw (Fin.castLE hkd j) ⟨j.isLt, hμj⟩]; simp [w₀, j.isLt]
        rw [hwj, WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hμj),
          one_smul]
    calc Y = Y * (Q * Qᴴ) := by rw [hQr, Matrix.mul_one]
      _ = (Y * Q) * Qᴴ := by rw [Matrix.mul_assoc]
      _ = ((U * S) * Q) * Qᴴ := by rw [hYQ]
      _ = U * S := by rw [Matrix.mul_assoc, hQr, Matrix.mul_one]

end ThinPolar

/-! ### 3. Wielandt Subspace Construction and Minimax Inequalities -/

section Wielandt

private def projOrth (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u : E) (hu : ‖u‖ = 1) : E →ₗ[𝕜] ↥((𝕜 ∙ u)ᗮ) where
  toFun v := ⟨v - ⟪u, v⟫_𝕜 • u, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one, sub_self]⟩
  map_add' _ _ := by ext1; simp only [inner_add_right, add_smul, Submodule.coe_add]; abel
  map_smul' _ _ := by
    ext1; simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul,
      Submodule.coe_smul_of_tower]

private lemma projOrth_coe (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u : E) (hu : ‖u‖ = 1) (v : E) :
    (projOrth 𝕜 u hu v : E) = v - ⟪u, v⟫_𝕜 • u := rfl

private lemma ker_projOrth (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u : E) (hu : ‖u‖ = 1) :
    LinearMap.ker (projOrth 𝕜 u hu) = 𝕜 ∙ u := by
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨⟪u, v⟫_𝕜, (sub_eq_zero.mp (congrArg Subtype.val hv)).symm⟩, ?_⟩
  rintro ⟨c, rfl⟩; ext1
  rw [projOrth_coe, Submodule.coe_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, hu,
    RCLike.ofReal_one, one_pow, mul_one, sub_self]

private lemma finrank_comap_orthogonal_span_singleton {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {u : E} (hu : ‖u‖ = 1) {V : Submodule 𝕜 E} (hV : 𝕜 ∙ u ≤ V) :
    Module.finrank 𝕜 ↥(V.comap (𝕜 ∙ u)ᗮ.subtype) + 1 = Module.finrank 𝕜 V := by
  let H := (𝕜 ∙ u)ᗮ
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hsup : (𝕜 ∙ u) ⊔ (V ⊓ H) = V := by
    refine le_antisymm (sup_le hV inf_le_left) fun v hv ↦ ?_
    have hv1 : ⟪u, v⟫_𝕜 • u ∈ 𝕜 ∙ u := Submodule.mem_span_singleton.mpr ⟨⟪u, v⟫_𝕜, rfl⟩
    have hv2 : v - ⟪u, v⟫_𝕜 • u ∈ V ⊓ H := ⟨V.sub_mem hv (hV hv1), (projOrth 𝕜 u hu v).property⟩
    exact (show v = ⟪u, v⟫_𝕜 • u + (v - ⟪u, v⟫_𝕜 • u) by abel) ▸ Submodule.add_mem_sup hv1 hv2
  have hdisj : (𝕜 ∙ u) ⊓ (V ⊓ H) = ⊥ := eq_bot_iff.mpr fun _ ⟨hx1, _, hx2⟩ ↦
    (𝕜 ∙ u).orthogonal_disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hx1, hx2⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (𝕜 ∙ u) (V ⊓ H)
  rw [hsup, hdisj, finrank_bot, add_zero, finrank_span_singleton hu_ne, add_comm] at hmod
  rw [← Submodule.finrank_map_subtype_eq H (V.comap H.subtype), Submodule.map_comap_eq,
    Submodule.range_subtype, inf_comm, hmod]

private lemma sum_skip_eq {M : Type*} [AddCommMonoid M] {k : ℕ} (m : Fin (k + 1))
    (g : Fin (k + 1) → M) :
    ∑ t : Fin (k + 1), g t =
      g m + ∑ s : Fin k, g (if s.val < m.val then s.castSucc else s.succ) := by
  let f : Fin k → Fin (k + 1) := fun s ↦ if s.val < m.val then s.castSucc else s.succ
  have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦ by
    dsimp only [f] at heq; split_ifs at heq with h1 h2 h2
    · exact Fin.castSucc_injective _ heq
    · have := congrArg Fin.val heq; simp at this; omega
    · have := congrArg Fin.val heq; simp at this; omega
    · exact Fin.succ_injective _ heq
  have hf_ne : ∀ s : Fin k, f s ≠ m := fun s h ↦ by
    dsimp only [f] at h; split_ifs at h with hs
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; simp at this; omega
  have hnotm : (Finset.univ : Finset (Fin (k + 1))).erase m = Finset.univ.image f := by
    ext t; simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_image,
      true_and]
    refine ⟨fun htm ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ hf_ne s⟩
    by_cases hlt : t.val < m.val
    · exact ⟨⟨t.val, by omega⟩, Fin.ext (by simp [f, hlt])⟩
    · have hne : t.val ≠ m.val := fun h ↦ htm (Fin.ext h)
      exact ⟨⟨t.val - 1, by omega⟩, Fin.ext (by simp [f, show ¬ t.val - 1 < m.val by omega]; omega)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hnotm,
    Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]

private def shiftOrderEmb {k d : ℕ} (idx : Fin (k + 1) ↪o Fin d) : Fin k ↪o Fin (d - 1) where
  toFun s := ⟨(idx s.succ : ℕ) - 1, by
    have := idx.strictMono (Fin.succ_pos s); have := (idx s.succ).isLt; omega⟩
  inj' s₁ s₂ h := by
    have h1 := idx.strictMono (Fin.succ_pos s₁)
    have h2 := idx.strictMono (Fin.succ_pos s₂)
    have hv : (idx s₁.succ : ℕ) = (idx s₂.succ : ℕ) := by
      have := congrArg Fin.val h; dsimp at this; omega
    exact Fin.succ_inj.mp (idx.injective (Fin.ext hv))
  map_rel_iff' {s₁ s₂} := by
    have h1 := Fin.lt_def.mp (idx.strictMono (Fin.succ_pos s₁))
    have h2 := Fin.lt_def.mp (idx.strictMono (Fin.succ_pos s₂))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hvle : (idx s₁.succ : ℕ) - 1 ≤ (idx s₂.succ : ℕ) - 1 := h
      have hle : idx s₁.succ ≤ idx s₂.succ := Fin.le_def.mpr (by omega)
      exact Fin.succ_le_succ_iff.mp (idx.le_iff_le.mp hle)
    · have hvle : (idx s₁.succ : ℕ) ≤ (idx s₂.succ : ℕ) :=
        Fin.le_def.mp (idx.le_iff_le.mpr (Fin.succ_le_succ_iff.mpr h))
      change (idx s₁.succ : ℕ) - 1 ≤ (idx s₂.succ : ℕ) - 1
      omega

/-- **Wielandt subspace existence on an arbitrary `d`-dimensional inner product space**: given
`idx : Fin k ↪o Fin d`, a monotone flag `U` with `finrank 𝕜 (U t) = (idx t : ℕ) + 1`, and an
antitone flag `W` with `d - (idx t : ℕ) ≤ finrank 𝕜 (W t)`, there exist a subspace `S` and an
orthonormal family `x : Fin k → E` spanning `S` with `∀ t, x t ∈ W t` and
`∀ t, (t : ℕ) + 1 ≤ finrank 𝕜 (S ⊓ U t)`. -/
theorem wielandt_subspace_exists_of_finrank {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
      {d : ℕ} (_hd : Module.finrank 𝕜 E = d) (idx : Fin k ↪o Fin d)
      (U W : Fin k → Submodule 𝕜 E)
      (_hU_mono : Monotone U) (_hU_dim : ∀ t : Fin k, Module.finrank 𝕜 (U t) = (idx t : ℕ) + 1)
      (_hW_anti : Antitone W) (_hW_dim : ∀ t : Fin k, d - (idx t : ℕ) ≤ Module.finrank 𝕜 (W t)),
      ∃ (S : Submodule 𝕜 E) (x : Fin k → E),
        Orthonormal 𝕜 x ∧ Submodule.span 𝕜 (Set.range x) = S ∧
        (∀ t : Fin k, x t ∈ W t) ∧
        (∀ t : Fin k, (t : ℕ) + 1 ≤ Module.finrank 𝕜 ↥(S ⊓ U t)) := by
  induction k with
  | zero =>
    intro E _ _ _ d _ _ _ _ _ _ _ _
    exact ⟨⊥, Fin.elim0, orthonormal_iff_ite.mpr fun i ↦ i.elim0,
      by simp [Set.range_eq_empty], fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    classical
    intro E _ _ _ d hd idx U W hU_mono hU_dim hW_anti hW_dim
    have hWU0 : W 0 ⊓ U 0 ≠ ⊥ := by
      intro hbot
      have hdisj : Disjoint (W 0) (U 0) := disjoint_iff.mpr hbot
      have hsum := Submodule.finrank_add_finrank_le_of_disjoint hdisj
      have hU0 := hU_dim 0; have hW0 := hW_dim 0; have hidx0 := (idx 0).isLt
      rw [hd] at hsum; omega
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWU0
    let P : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun t : Fin (k + 1) ↦ ∃ v ∈ W t ⊓ U 0, v ≠ 0
    have hP_ne : P.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, hv₀_mem, hv₀_ne⟩⟩
    let m : Fin (k + 1) := P.max' hP_ne
    have hm_mem : m ∈ P := P.max'_mem hP_ne
    obtain ⟨w_raw, hw_raw_mem, hw_raw_ne⟩ := (Finset.mem_filter.mp hm_mem).2
    let u : E := (‖w_raw‖ : 𝕜)⁻¹ • w_raw
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hw_raw_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_raw_ne)]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have huW : u ∈ W m := (W m).smul_mem _ (Submodule.mem_inf.mp hw_raw_mem).1
    have huU : u ∈ U 0 := (U 0).smul_mem _ (Submodule.mem_inf.mp hw_raw_mem).2
    have hm_max : ∀ t : Fin (k + 1), m < t → W t ⊓ U 0 = ⊥ := by
      intro t hmt; rw [eq_bot_iff]; intro v hv
      by_contra hv_ne
      have htP : t ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hv_ne⟩
      exact not_lt_of_ge (P.le_max' t htP) hmt
    let H : Submodule 𝕜 E := (𝕜 ∙ u)ᗮ
    have hd_pos : 1 ≤ d := by have := (idx 0).isLt; omega
    have hH_dim : Module.finrank 𝕜 H = d - 1 := by
      have h1 : Module.finrank 𝕜 ↥(𝕜 ∙ u) + Module.finrank 𝕜 ↥H = Module.finrank 𝕜 E :=
        Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ u)
      rw [finrank_span_singleton hu_ne, hd] at h1; omega
    let p : E →ₗ[𝕜] H := projOrth 𝕜 u hu_norm
    let U' : Fin k → Submodule 𝕜 H := fun s ↦ (U s.succ).comap H.subtype
    let W' : Fin k → Submodule 𝕜 H := fun s ↦
      if s.val < m.val then (W s.castSucc).comap H.subtype else (W s.succ).map p
    have hU'_mono : Monotone U' := fun _ _ h ↦
      Submodule.comap_mono (hU_mono (Fin.succ_le_succ_iff.mpr h))
    have hU'_dim : ∀ s : Fin k, Module.finrank 𝕜 (U' s) = (shiftOrderEmb idx s : ℕ) + 1 := by
      intro s
      have hshift : (shiftOrderEmb idx s : ℕ) = (idx s.succ : ℕ) - 1 := rfl
      have h1 := finrank_comap_orthogonal_span_singleton hu_norm
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hU_mono (Fin.zero_le s.succ) huU))
      have hUs := hU_dim s.succ
      have hidx_s : (idx 0 : ℕ) < (idx s.succ : ℕ) :=
        Fin.lt_def.mp (idx.strictMono (Fin.succ_pos s))
      change Module.finrank 𝕜 (U' s) + 1 = Module.finrank 𝕜 (U s.succ) at h1
      rw [hshift]
      omega
    have hW'_anti : Antitone W' := by
      intro s₁ s₂ hle; have hsle : s₁.val ≤ s₂.val := Fin.le_def.mp hle
      dsimp only [W']; split_ifs with h1 h2 h2
      · exact Submodule.comap_mono (hW_anti (Fin.castSucc_le_castSucc_iff.mpr hle))
      · omega
      · intro x hx
        rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
        have hwm : w ∈ W m := hW_anti (Fin.le_def.mpr (by dsimp; omega)) hw
        have hws1 : w ∈ W s₁.castSucc := hW_anti (Fin.le_def.mpr (by dsimp; omega)) hwm
        have hu_s1 : u ∈ W s₁.castSucc := hW_anti (Fin.le_def.mpr (by dsimp; omega)) huW
        rw [Submodule.mem_comap, Submodule.coe_subtype, projOrth_coe]
        exact (W s₁.castSucc).sub_mem hws1 ((W s₁.castSucc).smul_mem _ hu_s1)
      · exact Submodule.map_mono (hW_anti (Fin.succ_le_succ_iff.mpr hle))
    have hW'_dim : ∀ s : Fin k, d - 1 - (shiftOrderEmb idx s : ℕ) ≤ Module.finrank 𝕜 (W' s) := by
      intro s
      have hshift : (shiftOrderEmb idx s : ℕ) = (idx s.succ : ℕ) - 1 := rfl
      rw [hshift]
      by_cases hs : s.val < m.val
      · have hW's : W' s = (W s.castSucc).comap H.subtype := by
          simp only [W', hs, ↓reduceIte]
        rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hW's)]
        have hm_le : s.castSucc ≤ m := Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega)
        have h1 := finrank_comap_orthogonal_span_singleton hu_norm
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (hW_anti hm_le huW))
        have hWs := hW_dim s.castSucc
        have hidx_s : (idx 0 : ℕ) < (idx s.succ : ℕ) :=
          Fin.lt_def.mp (idx.strictMono (Fin.succ_pos s))
        have hmono_idx : (idx s.castSucc : ℕ) < (idx s.succ : ℕ) :=
          Fin.lt_def.mp (idx.strictMono Fin.castSucc_lt_succ)
        have hWs' : d - (idx s.castSucc : ℕ) ≤
            Module.finrank 𝕜 ((W s.castSucc).comap H.subtype) + 1 := h1 ▸ hWs
        omega
      · have hW's : W' s = (W s.succ).map p := by
          simp only [W', hs, ↓reduceIte]
        rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hW's)]
        have hker_disj : Disjoint (W s.succ) (LinearMap.ker p) := by
          rw [ker_projOrth, disjoint_iff, eq_bot_iff]; intro v hv
          obtain ⟨hvW, hvK⟩ := Submodule.mem_inf.mp hv
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvK
          have hcU : c • u ∈ U 0 := (U 0).smul_mem c huU
          have hbot := hm_max s.succ (Fin.lt_def.mpr (by dsimp; omega))
          exact hbot ▸ Submodule.mem_inf.mpr ⟨hvW, hcU⟩
        have h1 := LinearMap.finrank_range_add_finrank_ker (p.domRestrict (W s.succ))
        have hker0 : Module.finrank 𝕜 (LinearMap.ker (p.domRestrict (W s.succ))) = 0 := by
          rw [Submodule.finrank_eq_zero, eq_bot_iff]; rintro ⟨v, hvW⟩ hv
          have hvker : v ∈ LinearMap.ker p := LinearMap.mem_ker.mpr hv
          have hbot : v ∈ (⊥ : Submodule 𝕜 E) :=
            hker_disj.eq_bot ▸ Submodule.mem_inf.mpr ⟨hvW, hvker⟩
          exact Subtype.ext ((Submodule.mem_bot 𝕜).mp hbot)
        have hrg : LinearMap.range (p.domRestrict (W s.succ)) = (W s.succ).map p := by
          ext y; simp [Submodule.mem_map]
        rw [hrg, hker0, add_zero] at h1
        have hWs := hW_dim s.succ
        have hidx_s : (idx 0 : ℕ) < (idx s.succ : ℕ) :=
          Fin.lt_def.mp (idx.strictMono (Fin.succ_pos s))
        omega
    obtain ⟨S', x', hx'_ortho, hx'_span, hx'_W', hx'_dim⟩ :=
      ih hH_dim (shiftOrderEmb idx) U' W' hU'_mono hU'_dim hW'_anti hW'_dim
    have hw_lift : ∀ (t : Fin (k + 1)) (ht : m.val < t.val),
        ∃ w ∈ W t, p w = x' ⟨t.val - 1, by omega⟩ := by
      intro t ht
      have hmem := hx'_W' ⟨t.val - 1, by omega⟩
      dsimp only [W'] at hmem
      split_ifs at hmem with h_lt
      · omega
      obtain ⟨w, hw, hpw⟩ := Submodule.mem_map.mp hmem
      have hsucc : (⟨t.val - 1, by omega⟩ : Fin k).succ = t := Fin.ext (by dsimp; omega)
      exact ⟨w, hsucc ▸ hw, hpw⟩
    let y : Fin (k + 1) → E := fun t ↦
      if hlt : t.val < m.val then (x' ⟨t.val, by omega⟩ : E)
      else if heq : t.val = m.val then u
      else (hw_lift t (by omega)).choose
    have hy_lt : ∀ s : Fin k, s.val < m.val → y s.castSucc = (x' s : E) := by
      intro s hs
      dsimp only [y]
      split_ifs with h1 h2
      · rfl
      all_goals (exfalso; rw [Fin.val_castSucc] at h1; exact h1 hs)
    have hy_eq_m : y m = u := by
      dsimp only [y]
      split_ifs with h1 h2
      · exfalso; exact lt_irrefl m.val h1
      · rfl
      · exfalso; exact h2 rfl
    have hy_gt : ∀ (t : Fin (k + 1)) (ht : m.val < t.val), y t = (hw_lift t ht).choose := by
      intro t ht
      dsimp only [y]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hy_W : ∀ t : Fin (k + 1), y t ∈ W t := by
      intro t
      rcases lt_trichotomy t.val m.val with hlt | heq | hgt
      · let s : Fin k := ⟨t.val, by omega⟩
        have hst : s.castSucc = t := Fin.ext rfl
        rw [← hst, hy_lt s hlt]
        have hmem := hx'_W' s
        dsimp only [W'] at hmem
        split_ifs at hmem with h_lt
        · exact Submodule.mem_comap.mp hmem
        · exact False.elim (h_lt hlt)
      · rw [Fin.ext heq, hy_eq_m]; exact huW
      · rw [hy_gt t hgt]; exact (hw_lift t hgt).choose_spec.1
    have hy_proj : ∀ s : Fin k,
        p (y (if s.val < m.val then s.castSucc else s.succ)) = x' s := by
      intro s; split_ifs with hs
      · rw [hy_lt s hs]; ext1
        have horth : ⟪u, (x' s : E)⟫_𝕜 = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (x' s).property)
        rw [projOrth_coe, horth, zero_smul, sub_zero]
      · have hgt : m.val < (s.succ : Fin (k + 1)).val := by dsimp; omega
        rw [hy_gt s.succ hgt]
        exact (hw_lift s.succ hgt).choose_spec.2.trans (congrArg x' (Fin.ext rfl))
    have hy_lin : LinearIndependent 𝕜 y := by
      rw [Fintype.linearIndependent_iff]; intro g hg t
      have hpg : p (∑ i : Fin (k + 1), g i • y i) = 0 := by rw [hg, map_zero]
      rw [sum_skip_eq m, map_add, map_smul, map_sum] at hpg
      have hym : p (y m) = 0 := by
        rw [hy_eq_m, ← LinearMap.mem_ker, ker_projOrth]
        exact Submodule.mem_span_singleton_self u
      simp_rw [map_smul, hy_proj] at hpg
      rw [hym, smul_zero, zero_add] at hpg
      have hg_skip : ∀ s : Fin k, g (if s.val < m.val then s.castSucc else s.succ) = 0 :=
        Fintype.linearIndependent_iff.mp hx'_ortho.linearIndependent _ hpg
      by_cases htm : t = m
      · subst htm
        have hsum0 : ∑ i : Fin (k + 1), g i • y i = g m • y m := by
          rw [sum_skip_eq m]; simp [hg_skip]
        rw [hsum0] at hg
        have hym_ne : y m ≠ 0 := by rwa [hy_eq_m]
        exact (smul_eq_zero.mp hg).resolve_right hym_ne
      · have hne : t.val ≠ m.val := fun h ↦ htm (Fin.ext h)
        by_cases hlt : t.val < m.val
        · have h := hg_skip ⟨t.val, by omega⟩
          split_ifs at h with h_lt
          · exact h
          · exact False.elim (h_lt hlt)
        · have h := hg_skip ⟨t.val - 1, by omega⟩
          split_ifs at h with h_lt
          · change t.val - 1 < m.val at h_lt; omega
          have hs_eq : (⟨t.val - 1, by omega⟩ : Fin k).succ = t := Fin.ext (by dsimp; omega)
          rwa [hs_eq] at h
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range y)
    let yRev : Fin (k + 1) → E := fun j ↦ y j.rev
    have hyRev_lin : LinearIndependent 𝕜 yRev := hy_lin.comp _ Fin.rev_injective
    let xRev : Fin (k + 1) → E := InnerProductSpace.gramSchmidtNormed 𝕜 yRev
    let x : Fin (k + 1) → E := fun t ↦ xRev t.rev
    have hxRev_ortho : Orthonormal 𝕜 xRev :=
      InnerProductSpace.gramSchmidtNormed_orthonormal hyRev_lin
    refine ⟨S, x, hxRev_ortho.comp _ Fin.rev_injective, ?_, ?_, ?_⟩
    · have hrange_rev : Set.range yRev = Set.range y := by
        ext z; simp only [Set.mem_range, yRev]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩
      have hrange_x : Set.range x = Set.range xRev := by
        ext z; simp only [Set.mem_range, x]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩
      rw [hrange_x, InnerProductSpace.span_gramSchmidtNormed_range,
        InnerProductSpace.span_gramSchmidt, hrange_rev]
    · intro t
      have hx_mem : xRev t.rev ∈ Submodule.span 𝕜 (yRev '' Set.Iic t.rev) := by
        have hgs := InnerProductSpace.gramSchmidt_mem_span 𝕜 yRev (le_refl t.rev)
        exact (Submodule.span 𝕜 (yRev '' Set.Iic t.rev)).smul_mem _ hgs
      have hspan_le : Submodule.span 𝕜 (yRev '' Set.Iic t.rev) ≤ W t := by
        rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
        have hle : t ≤ j.rev := Fin.le_rev_iff.mp hj
        exact hW_anti hle (hy_W j.rev)
      exact hspan_le hx_mem
    · have hu_S : u ∈ S := by
        rw [← hy_eq_m]; exact Submodule.subset_span ⟨m, rfl⟩
      have hS'_le_S : S'.map H.subtype ≤ S := by
        rw [← hx'_span, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        change (x' s : E) ∈ S
        by_cases hs : s.val < m.val
        · rw [← hy_lt s hs]
          exact Submodule.subset_span ⟨s.castSucc, rfl⟩
        · have hgt : m.val < (s.succ : Fin (k + 1)).val := by dsimp; omega
          have hweq : (x' s : E) =
              (hw_lift s.succ hgt).choose - ⟪u, (hw_lift s.succ hgt).choose⟫_𝕜 • u := by
            have hspec := (hw_lift s.succ hgt).choose_spec.2
            exact (congrArg Subtype.val (hspec.trans (congrArg x' (Fin.ext rfl)))).symm
          have hw_S : (hw_lift s.succ hgt).choose ∈ S := by
            rw [← hy_gt s.succ hgt]
            exact Submodule.subset_span ⟨s.succ, rfl⟩
          rw [hweq]; exact S.sub_mem hw_S (S.smul_mem _ hu_S)
      intro t
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨s, rfl⟩
      · simpa only [Fin.val_zero, zero_add, finrank_span_singleton hu_ne] using
          Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
            (Submodule.mem_inf.mpr ⟨hu_S, huU⟩))
      · have hKu_le : 𝕜 ∙ u ≤ S ⊓ U s.succ := (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_inf.mpr ⟨hu_S, hU_mono (Fin.zero_le _) huU⟩)
        have hS'U_le : (S' ⊓ U' s).map H.subtype ≤ S ⊓ U s.succ :=
          le_inf ((Submodule.map_mono inf_le_left).trans hS'_le_S)
            ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _))
        have hdisj : Disjoint (𝕜 ∙ u) ((S' ⊓ U' s).map H.subtype) :=
          Disjoint.mono_right ((Submodule.map_mono inf_le_left).trans
            (by rw [Submodule.map_le_iff_le_comap, Submodule.comap_subtype_self]; exact le_top))
            (𝕜 ∙ u).orthogonal_disjoint
        have hsum_le := Submodule.finrank_add_finrank_le_of_disjoint_of_le hdisj hKu_le hS'U_le
        rw [finrank_span_singleton hu_ne, Submodule.finrank_map_subtype_eq] at hsum_le
        have := hx'_dim s; simp only [Fin.val_succ]; omega

/-- **Wielandt subspace existence theorem**: given `idx : Fin k ↪o Fin d`, a monotone flag
`U` with `finrank 𝕜 (U t) = (idx t : ℕ) + 1`, and an antitone flag `W` with
`d - (idx t : ℕ) ≤ finrank 𝕜 (W t)`, there exist a subspace `S` and an orthonormal family
`x : Fin k → EuclideanSpace 𝕜 (Fin d)` spanning `S` with `∀ t, x t ∈ W t` and
`∀ t, (t : ℕ) + 1 ≤ finrank 𝕜 (S ⊓ U t)`. -/
theorem wielandt_subspace_exists {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (idx : Fin k ↪o Fin d)
    (U W : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (hU_mono : Monotone U) (hU_dim : ∀ t : Fin k, Module.finrank 𝕜 (U t) = (idx t : ℕ) + 1)
    (hW_anti : Antitone W) (hW_dim : ∀ t : Fin k, d - (idx t : ℕ) ≤ Module.finrank 𝕜 (W t)) :
    ∃ (S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d))) (x : Fin k → EuclideanSpace 𝕜 (Fin d)),
      Orthonormal 𝕜 x ∧ Submodule.span 𝕜 (Set.range x) = S ∧
      (∀ t : Fin k, x t ∈ W t) ∧
      (∀ t : Fin k, (t : ℕ) + 1 ≤ Module.finrank 𝕜 ↥(S ⊓ U t)) :=
  wielandt_subspace_exists_of_finrank k finrank_euclideanSpace_fin idx U W
    hU_mono hU_dim hW_anti hW_dim

private noncomputable def headEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Iic (Fin.cast (Fintype.card_fin d).symm j))

private lemma headEigenSubspace_mono {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Monotone (headEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Iic, Set.Iic_subset_Iic, Fin.le_def, Fin.val_cast]; exact hij)

private lemma headEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (headEigenSubspace hA j) = (j : ℕ) + 1 := by
  rw [headEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Iic, Fin.val_cast]

private noncomputable def tailEigenSubspace {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).spanIndices
    ↑(Finset.Ici (Fin.cast (Fintype.card_fin d).symm j))

private lemma tailEigenSubspace_anti {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) :
    Antitone (tailEigenSubspace hA) := fun _ _ hij ↦
  OrthonormalBasis.spanIndices_mono _ (by
    simp only [Finset.coe_Ici, Set.Ici_subset_Ici, Fin.le_def, Fin.val_cast]; exact hij)

private lemma tailEigenSubspace_finrank {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (j : Fin d) :
    Module.finrank 𝕜 (tailEigenSubspace hA j) = d - (j : ℕ) := by
  rw [tailEigenSubspace, OrthonormalBasis.finrank_spanIndices, Fin.card_Ici, Fin.val_cast,
    Fintype.card_fin]

private noncomputable def isometryOfGramEqOne {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) 𝕜} (hV : Vᴴ * V = 1) :
    EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearMap.isometryOfInner V.toEuclideanLin fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply]
    change ⟪x, (toEuclideanLin Vᴴ ∘ₗ toEuclideanLin V) y⟫_𝕜 = ⟪x, y⟫_𝕜
    rw [← toLpLin_mul_same, hV, toLpLin_one, LinearMap.id_apply]

private lemma isometry_eigenvalues₀_le_of_finrank_inf {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) {V : Matrix (Fin d) (Fin k) 𝕜}
    (hV : Vᴴ * V = 1) {j : Fin d} {t : Fin k}
    (hdim : (t : ℕ) + 1 ≤ Module.finrank 𝕜
      ↥(LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j)) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm t) := by
  let ι := isometryOfGramEqOne hV
  let T' := (LinearMap.range V.toEuclideanLin ⊓ headEigenSubspace hA j).comap ι.toLinearMap
  have hT'_dim : (t : ℕ) + 1 ≤ Module.finrank 𝕜 T' := by
    have hrg : LinearMap.range ι.toLinearMap = LinearMap.range V.toEuclideanLin := rfl
    rw [(Submodule.equivMapOfInjective _ ι.injective T').finrank_eq, Submodule.map_comap_eq,
      hrg, ← inf_assoc, inf_idem]; exact hdim
  let hBV := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul V hA)
  obtain ⟨z, hzT', hz1, hzle⟩ := hBV.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin k).symm t) T' (by simpa using hT'_dim)
  have hlow := (isSymmetric_toEuclideanLin_iff.mpr hA).le_re_inner_apply_self_of_mem_spanIndices
    finrank_euclideanSpace (fun _ hik ↦ hA.eigenvalues₀_antitone (by simpa using hik))
    (Submodule.mem_inf.mp hzT').2
  have hquad : RCLike.re ⟪A.toEuclideanLin (ι z), ι z⟫_𝕜 =
      RCLike.re ⟪(Vᴴ * A * V).toEuclideanLin z, z⟫_𝕜 := by
    rw [inner_re_symm, inner_re_symm (x := (Vᴴ * A * V).toEuclideanLin z)]
    change RCLike.re ⟪V.toEuclideanLin z, A.toEuclideanLin (V.toEuclideanLin z)⟫_𝕜 = _
    rw [inner_toEuclideanLin_toEuclideanLin]
  change hA.eigenvalues₀ _ * ‖ι z‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin (ι z), ι z⟫_𝕜 at hlow
  rw [ι.norm_map, hz1, one_pow, mul_one, hquad] at hlow
  exact hlow.trans hzle

private noncomputable def isometryMatrixOfOrthonormal {𝕜 : Type*} {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin k) 𝕜 :=
  Matrix.of fun i t ↦ x t i

private lemma isometryMatrixOfOrthonormal_gram {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {x : Fin k → EuclideanSpace 𝕜 (Fin d)} (hx : Orthonormal 𝕜 x) :
    (isometryMatrixOfOrthonormal x)ᴴ * isometryMatrixOfOrthonormal x = 1 := by
  ext i j
  have hinner : ((isometryMatrixOfOrthonormal x)ᴴ * isometryMatrixOfOrthonormal x) i j =
      ⟪x i, x j⟫_𝕜 := by
    simp only [Matrix.mul_apply, conjTranspose_apply, isometryMatrixOfOrthonormal, of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp hx i j, Matrix.one_apply]

private lemma range_isometryMatrixOfOrthonormal {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    (x : Fin k → EuclideanSpace 𝕜 (Fin d)) :
    LinearMap.range (isometryMatrixOfOrthonormal x).toEuclideanLin =
      Submodule.span 𝕜 (Set.range x) := by
  have hcol : ∀ t : Fin k, (isometryMatrixOfOrthonormal x).toEuclideanLin
      (EuclideanSpace.single t (1 : 𝕜)) = x t := fun t ↦ by
    apply WithLp.ofLp_injective 2; ext i
    simp [toLpLin_apply, EuclideanSpace.single, mulVec_single, isometryMatrixOfOrthonormal]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv : v = ∑ t : Fin k, v t • EuclideanSpace.single t (1 : 𝕜) := by
      apply WithLp.ofLp_injective 2; ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    exact Submodule.sum_mem _ fun t _ ↦ by
      rw [map_smul, hcol t]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact ⟨EuclideanSpace.single t 1, hcol t⟩

/-- **Wielandt lower minimax trace inequality**: given a Hermitian matrix `A`,
`idx : Fin k ↪o Fin d`, and an antitone flag `W` with `d - (idx t : ℕ) ≤ finrank 𝕜 (W t)`,
there exists an isometry `V : Matrix (Fin d) (Fin k) 𝕜` (`Vᴴ * V = 1`) whose columns lie in
`W t` such that `∑ t, hA.eigenvalues₀ (idx t) ≤ RCLike.re (Vᴴ * A * V).trace`. -/
theorem IsHermitian.exists_isometry_sum_eigenvalues₀_le_re_trace {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (idx : Fin k ↪o Fin d)
    (W : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (hW_anti : Antitone W) (hW_dim : ∀ t : Fin k, d - (idx t : ℕ) ≤ Module.finrank 𝕜 (W t)) :
    ∃ V : Matrix (Fin d) (Fin k) 𝕜,
      Vᴴ * V = 1 ∧
      (∀ t : Fin k, WithLp.toLp 2 (V.col t) ∈ W t) ∧
      ∑ t : Fin k, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
        RCLike.re (Vᴴ * A * V).trace := by
  obtain ⟨S, x, hx_ortho, hx_span, hx_W, hx_dim⟩ := wielandt_subspace_exists idx
    (fun t ↦ headEigenSubspace hA (idx t)) W
    (fun _ _ h ↦ headEigenSubspace_mono hA (idx.monotone h))
    (fun t ↦ headEigenSubspace_finrank hA (idx t)) hW_anti hW_dim
  let V := isometryMatrixOfOrthonormal x
  have hV : Vᴴ * V = 1 := isometryMatrixOfOrthonormal_gram hx_ortho
  have hrange : LinearMap.range V.toEuclideanLin = S :=
    (range_isometryMatrixOfOrthonormal x).trans hx_span
  refine ⟨V, hV, fun t ↦ (WithLp.ofLp_injective 2 rfl : WithLp.toLp 2 (V.col t) = x t).symm ▸
    hx_W t, ?_⟩
  calc ∑ t : Fin k, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t))
      ≤ ∑ t : Fin k, (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm t) := Finset.sum_le_sum fun t _ ↦
        isometry_eigenvalues₀_le_of_finrank_inf hA hV (hrange ▸ hx_dim t)
    _ = ∑ i : Fin (Fintype.card (Fin k)),
          (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ i :=
        (finCongr (Fintype.card_fin k).symm).sum_comp _
    _ = RCLike.re (Vᴴ * A * V).trace :=
        sum_eigenvalues₀_eq_re_trace_local (isHermitian_conjTranspose_mul_mul V hA)

/-- **Wielandt upper minimax trace inequality**: given a Hermitian matrix `A`,
`idx : Fin k ↪o Fin d`, and a monotone flag `U` with `finrank 𝕜 (U t) = (idx t : ℕ) + 1`,
there exists an isometry `V : Matrix (Fin d) (Fin k) 𝕜` (`Vᴴ * V = 1`) satisfying
`(t : ℕ) + 1 ≤ finrank 𝕜 (range V ⊓ U t)` such that
`RCLike.re (Vᴴ * A * V).trace ≤ ∑ t, hA.eigenvalues₀ (idx t)`. -/
theorem IsHermitian.exists_isometry_re_trace_le_sum_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (idx : Fin k ↪o Fin d)
    (U : Fin k → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (hU_mono : Monotone U) (hU_dim : ∀ t : Fin k, Module.finrank 𝕜 (U t) = (idx t : ℕ) + 1) :
    ∃ V : Matrix (Fin d) (Fin k) 𝕜,
      Vᴴ * V = 1 ∧
      (∀ t : Fin k, (t : ℕ) + 1 ≤ Module.finrank 𝕜 ↥(LinearMap.range V.toEuclideanLin ⊓ U t)) ∧
      RCLike.re (Vᴴ * A * V).trace ≤
        ∑ t : Fin k, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) := by
  obtain ⟨S, x, hx_ortho, hx_span, hx_W, hx_dim⟩ := wielandt_subspace_exists idx
    U (fun t ↦ tailEigenSubspace hA (idx t)) hU_mono hU_dim
    (fun _ _ h ↦ tailEigenSubspace_anti hA (idx.monotone h))
    (fun t ↦ (tailEigenSubspace_finrank hA (idx t)).ge)
  let V := isometryMatrixOfOrthonormal x
  have hV : Vᴴ * V = 1 := isometryMatrixOfOrthonormal_gram hx_ortho
  have hrange : LinearMap.range V.toEuclideanLin = S :=
    (range_isometryMatrixOfOrthonormal x).trans hx_span
  refine ⟨V, hV, fun t ↦ hrange ▸ hx_dim t, ?_⟩
  have hTA := isSymmetric_toEuclideanLin_iff.mpr hA
  have htr : RCLike.re (Vᴴ * A * V).trace =
      ∑ t : Fin k, RCLike.re ⟪x t, A.toEuclideanLin (x t)⟫_𝕜 := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg RCLike.re ?_
    have hxV : ∀ i, (x t).ofLp i = V i t := fun _ ↦ rfl
    calc (Vᴴ * A * V) t t = ∑ j : Fin d, (Vᴴ * A) t j * V j t := by rw [Matrix.mul_apply]
      _ = ∑ j : Fin d, (∑ i : Fin d, Vᴴ t i * A i j) * V j t := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_apply]
      _ = ∑ i : Fin d, ∑ j : Fin d, star ((x t).ofLp i) * (A i j * (x t).ofLp j) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [conjTranspose_apply, hxV, mul_assoc]
      _ = ⟪x t, A.toEuclideanLin (x t)⟫_𝕜 := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            toLpLin_apply, mulVec, mul_comm _ (star _), Finset.mul_sum]
  rw [htr]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hup := hTA.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
    (fun _ hik ↦ hA.eigenvalues₀_antitone (by simpa using hik)) (hx_W t)
  rw [hx_ortho.norm_eq_one t, one_pow, mul_one, inner_re_symm] at hup
  exact hup

end Wielandt

end Matrix
