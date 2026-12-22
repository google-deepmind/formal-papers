module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.Normed.Operator.Restrict

import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Internal Orthogonal Hilbert Sums and Multi-Block Subspace Decompositions

Binary, ternary, and indexed internal orthogonal Hilbert direct sums, `2 × 2` and `3 × 3`
subspace block operator calculus, reducing-family diagonalization, and the compact normal
nonzero-eigenspace Hilbert-sum decomposition.

## Main declarations

* `Submodule.orthogonalDecomposition_apply_of_mem`,
  `Submodule.orthogonalDecomposition_apply_of_mem_orthogonal`: evaluation of Mathlib's
  `Submodule.orthogonalDecomposition : H ≃ₗᵢ[𝕜] WithLp 2 (↥M × ↥Mᗮ)` on summand vectors.
* `ContinuousLinearMap.subspaceBlock11`--`ContinuousLinearMap.subspaceBlock22`,
  `ContinuousLinearMap.conj_orthogonalDecomposition_eq_blockOp`,
  `ContinuousLinearMap.subspaceBlock21_eq_zero_iff`,
  `ContinuousLinearMap.isReducing_iff_subspaceBlock_eq_zero`: `2 × 2` subspace block operators
  and characterizations of invariant and reducing subspaces.
* `Submodule.isClosed_sup_of_isOrtho`, `Submodule.starProjection_sup_of_isOrtho`: closedness and
  projection additivity for the supremum of two orthogonal closed subspaces.
* `ContinuousLinearMap.blockOp3`, `ContinuousLinearMap.blockOp3_comp_blockOp3`,
  `ContinuousLinearMap.adjoint_blockOp3`, `ContinuousLinearMap.isSelfAdjoint_blockOp3_iff`:
  `3 × 3` block operators on `WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))`.
* `Submodule.orthogonalSumThreeEquiv`,
  `ContinuousLinearMap.conj_orthogonalSumThreeEquiv_eq_blockOp3`,
  `ContinuousLinearMap.subspaceBlock_eq_zero_iff_mapsTo_orthogonal`: ternary pairwise-orthogonal
  Hilbert direct-sum unitary equivalence and `3 × 3` subspace block decomposition.
* `Submodule.hilbertSumEquiv`, `OrthogonalFamily.isReducing_of_mapsTo`,
  `ContinuousLinearMap.conj_hilbertSumEquiv_eq_mapCLM`: indexed internal Hilbert direct-sum
  unitary equivalence and block-diagonalization of operators preserving each summand.
* `ContinuousLinearMap.NonzeroEigenvalue`, `ContinuousLinearMap.countable_nonzeroEigenvalue`,
  `ContinuousLinearMap.finiteDimensional_eigenspace_nonzeroEigenvalue`,
  `ContinuousLinearMap.nontrivial_eigenspace_nonzeroEigenvalue`,
  `ContinuousLinearMap.compactNormalNonzeroEigenspaceEquiv`,
  `ContinuousLinearMap.conj_compactNormalNonzeroEigenspaceEquiv`,
  `ContinuousLinearMap.tendsto_nonzeroEigenvalue_cofinite`: compact normal nonzero-eigenspace
  Hilbert-sum decomposition and scalar-block diagonalization on `(ker K)ᗮ`.
* `ContinuousLinearMap.exists_orthogonalSumThreeEquiv_blockOp3_witness`,
  `ContinuousLinearMap.exists_hilbertSumEquiv_l2_witness`: concrete non-vacuity witnesses on
  `EuclideanSpace ℂ (Fin 3)` and `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* G. Ramesh, Shanola S. Sequeira, *Representation and normality of Hyponormal operators in the
  closure of $\mathcal{AN}$-operators*, arXiv:2208.06574 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace Topology

/-! ### Section 1: Binary Orthogonal Complement Unitary Equivalence and `2 × 2` Subspace Blocks -/

namespace Submodule

section BinaryOrthogonalSum
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Elements of `M` map under `M.orthogonalDecomposition` to `(u, 0)`. -/
@[grind =]
theorem orthogonalDecomposition_apply_of_mem (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (u : M) : M.orthogonalDecomposition (u : H) = WithLp.toLp 2 (u, 0) := by
  apply WithLp.ofLp_injective 2; ext
  · simp
  · simp [starProjection_orthogonal_apply_eq_zero u.property]

/-- Elements of `Mᗮ` map under `M.orthogonalDecomposition` to `(0, v)`. -/
@[grind =]
theorem orthogonalDecomposition_apply_of_mem_orthogonal (M : Submodule 𝕜 H)
    [M.HasOrthogonalProjection] (v : Mᗮ) :
    M.orthogonalDecomposition (v : H) = WithLp.toLp 2 (0, v) := by
  apply WithLp.ofLp_injective 2; ext
  · simp [orthogonalProjectionOnto_apply_of_mem_orthogonal v.property]
  · simp

end BinaryOrthogonalSum

end Submodule

namespace ContinuousLinearMap

section NormRestrict
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The operator norm of the restriction of `T` to an invariant submodule is at most `‖T‖`. -/
theorem norm_restrict_le {M : Submodule 𝕜 H} (T : H →L[𝕜] H) (hT : ∀ x ∈ M, T x ∈ M) :
    ‖T.restrict hT‖ ≤ ‖T‖ :=
  T.opNorm_restrict_le hT

end NormRestrict

section BinarySubspaceBlocks
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Upper-left `(1, 1)` subspace block `M.subtypeL† ∘L T ∘L M.subtypeL : ↥M →L[𝕜] ↥M`. -/
def subspaceBlock11 (T : H →L[𝕜] H) (M : Submodule 𝕜 H) [CompleteSpace M] : ↥M →L[𝕜] ↥M :=
  M.subtypeL.adjoint ∘L T ∘L M.subtypeL

/-- Upper-right `(1, 2)` subspace block `M.subtypeL† ∘L T ∘L Mᗮ.subtypeL : ↥Mᗮ →L[𝕜] ↥M`. -/
def subspaceBlock12 (T : H →L[𝕜] H) (M : Submodule 𝕜 H) [CompleteSpace M] : ↥Mᗮ →L[𝕜] ↥M :=
  M.subtypeL.adjoint ∘L T ∘L Mᗮ.subtypeL

/-- Lower-left `(2, 1)` subspace block `Mᗮ.subtypeL† ∘L T ∘L M.subtypeL : ↥M →L[𝕜] ↥Mᗮ`. -/
def subspaceBlock21 (T : H →L[𝕜] H) (M : Submodule 𝕜 H) : ↥M →L[𝕜] ↥Mᗮ :=
  Mᗮ.subtypeL.adjoint ∘L T ∘L M.subtypeL

/-- Lower-right `(2, 2)` subspace block `Mᗮ.subtypeL† ∘L T ∘L Mᗮ.subtypeL : ↥Mᗮ →L[𝕜] ↥Mᗮ`. -/
def subspaceBlock22 (T : H →L[𝕜] H) (M : Submodule 𝕜 H) : ↥Mᗮ →L[𝕜] ↥Mᗮ :=
  Mᗮ.subtypeL.adjoint ∘L T ∘L Mᗮ.subtypeL

/-- Unfolds `ContinuousLinearMap.subspaceBlock21`. -/
theorem subspaceBlock21_def (T : H →L[𝕜] H) (M : Submodule 𝕜 H) :
    T.subspaceBlock21 M = Mᗮ.subtypeL.adjoint ∘L T ∘L M.subtypeL := rfl

/-- Unfolds `ContinuousLinearMap.subspaceBlock22`. -/
theorem subspaceBlock22_def (T : H →L[𝕜] H) (M : Submodule 𝕜 H) :
    T.subspaceBlock22 M = Mᗮ.subtypeL.adjoint ∘L T ∘L Mᗮ.subtypeL := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.subspaceBlock21`. -/
@[simp, grind =]
theorem subspaceBlock21_apply (T : H →L[𝕜] H) (M : Submodule 𝕜 H) (u : M) :
    T.subspaceBlock21 M u = Mᗮ.orthogonalProjectionOnto (T u) := by
  simp [subspaceBlock21, Submodule.adjoint_subtypeL]

/-- Pointwise evaluation of `ContinuousLinearMap.subspaceBlock22`. -/
@[simp, grind =]
theorem subspaceBlock22_apply (T : H →L[𝕜] H) (M : Submodule 𝕜 H) (v : Mᗮ) :
    T.subspaceBlock22 M v = Mᗮ.orthogonalProjectionOnto (T v) := by
  simp [subspaceBlock22, Submodule.adjoint_subtypeL]

section SubspaceBlockAPI
variable (T : H →L[𝕜] H) (M : Submodule 𝕜 H) [CompleteSpace M]

/-- Unfolds `ContinuousLinearMap.subspaceBlock11`. -/
theorem subspaceBlock11_def : T.subspaceBlock11 M = M.subtypeL.adjoint ∘L T ∘L M.subtypeL := rfl

/-- Unfolds `ContinuousLinearMap.subspaceBlock12`. -/
theorem subspaceBlock12_def : T.subspaceBlock12 M = M.subtypeL.adjoint ∘L T ∘L Mᗮ.subtypeL := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.subspaceBlock11`. -/
@[simp, grind =]
theorem subspaceBlock11_apply (u : M) :
    T.subspaceBlock11 M u = M.orthogonalProjectionOnto (T u) := by
  simp [subspaceBlock11, Submodule.adjoint_subtypeL]

/-- Pointwise evaluation of `ContinuousLinearMap.subspaceBlock12`. -/
@[simp, grind =]
theorem subspaceBlock12_apply (v : Mᗮ) :
    T.subspaceBlock12 M v = M.orthogonalProjectionOnto (T v) := by
  simp [subspaceBlock12, Submodule.adjoint_subtypeL]

/-- Conjugating `T` by `M.orthogonalDecomposition` produces the `2 × 2` block operator whose entries
are the four subspace blocks of `T` relative to `M ⊕ Mᗮ`. -/
theorem conj_orthogonalDecomposition_eq_blockOp :
    (M.orthogonalDecomposition : H →L[𝕜] WithLp 2 (↥M × ↥Mᗮ)) ∘L T ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[𝕜] H) =
      blockOp (T.subspaceBlock11 M) (T.subspaceBlock12 M)
        (T.subspaceBlock21 M) (T.subspaceBlock22 M) := by
  ext p; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> simp [map_add]

/-- The lower-left block `T.subspaceBlock21 M` vanishes if and only if `M` is `T`-invariant. -/
theorem subspaceBlock21_eq_zero_iff :
    T.subspaceBlock21 M = 0 ↔ ∀ x ∈ M, T x ∈ M := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 : Mᗮ.orthogonalProjectionOnto (T x) = 0 := by
      simpa using DFunLike.congr_fun h ⟨x, hx⟩
    rwa [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
  · ext u
    rw [subspaceBlock21_apply, zero_apply,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (h u u.property)]

/-- The upper-right block `T.subspaceBlock12 M` vanishes if and only if `Mᗮ` is `T`-invariant. -/
theorem subspaceBlock12_eq_zero_iff :
    T.subspaceBlock12 M = 0 ↔ ∀ x ∈ Mᗮ, T x ∈ Mᗮ := by
  refine ⟨fun h x hx ↦ Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_, fun h ↦ ?_⟩
  · simpa using DFunLike.congr_fun h ⟨x, hx⟩
  · ext v
    rw [subspaceBlock12_apply, zero_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h v v.property)]

/-- When `M` is `T`-invariant, the `(1, 1)` subspace block equals `T.restrict hM`. -/
theorem subspaceBlock11_eq_restrict_of_mapsTo (hM : ∀ x ∈ M, T x ∈ M) :
    T.subspaceBlock11 M = T.restrict hM := by
  ext u; simp [Submodule.starProjection_eq_self_iff.mpr (hM u u.property)]

/-- When `Mᗮ` is `T`-invariant, the `(2, 2)` subspace block equals `T.restrict hM`. -/
theorem subspaceBlock22_eq_restrict_of_mapsTo (hM : ∀ x ∈ Mᗮ, T x ∈ Mᗮ) :
    T.subspaceBlock22 M = T.restrict hM := by
  ext v; simp [Submodule.starProjection_eq_self_iff.mpr (hM v v.property)]

/-- A complete subspace `M` reduces `T` if and only if both off-diagonal subspace blocks
`T.subspaceBlock12 M` and `T.subspaceBlock21 M` vanish. -/
theorem isReducing_iff_subspaceBlock_eq_zero :
    M.IsReducing (T : Module.End 𝕜 H) ↔
      T.subspaceBlock12 M = 0 ∧ T.subspaceBlock21 M = 0 := by
  rw [Submodule.isReducing_iff, subspaceBlock12_eq_zero_iff, subspaceBlock21_eq_zero_iff,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, and_comm]
  rfl

/-- If `M` reduces `T`, then `M.orthogonalDecomposition` conjugates `T` to the block-diagonal
operator `blockOp (T.restrict hM₁) 0 0 (T.restrict hM₂)`. -/
theorem conj_orthogonalDecomposition_of_isReducing (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    (M.orthogonalDecomposition : H →L[𝕜] WithLp 2 (↥M × ↥Mᗮ)) ∘L T ∘L
        (M.orthogonalDecomposition.symm : WithLp 2 (↥M × ↥Mᗮ) →L[𝕜] H) =
      blockOp
        (T.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hM.mem_invtSubmodule))
        0 0
        (T.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hM.orthogonal_mem_invtSubmodule)) := by
  have h1 := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hM.mem_invtSubmodule
  have h2 :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hM.orthogonal_mem_invtSubmodule
  rw [conj_orthogonalDecomposition_eq_blockOp, subspaceBlock11_eq_restrict_of_mapsTo T M h1,
    subspaceBlock22_eq_restrict_of_mapsTo T M h2, (subspaceBlock12_eq_zero_iff T M).mpr h2,
    (subspaceBlock21_eq_zero_iff T M).mpr h1]

end SubspaceBlockAPI
end BinarySubspaceBlocks
end ContinuousLinearMap

/-! ### Section 2: Closed Orthogonal Sums, `3 × 3` Block Operators, and Ternary Decompositions -/

namespace Submodule

section OrthogonalSup
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `M` and `N` are pairwise orthogonal submodules admitting orthogonal projections, then
`M ⊔ N` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_sup_of_isOrtho {M N : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (hMN : M.IsOrtho N) :
    (M ⊔ N).HasOrthogonalProjection :=
  hMN.hasOrthogonalProjection_sup

/-- If `M` and `N` are closed pairwise orthogonal submodules of a Hilbert space, then `M ⊔ N` is
closed. -/
theorem isClosed_sup_of_isOrtho [CompleteSpace H] {M N : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H)) (hMN : M.IsOrtho N) :
    IsClosed ((M ⊔ N : Submodule 𝕜 H) : Set H) := by
  have : M.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hM
  have : N.HasOrthogonalProjection := Submodule.hasOrthogonalProjection_iff_isClosed.mpr hN
  exact hMN.isClosed_sup

/-- If `M` and `N` are complete pairwise orthogonal submodules, then `M ⊔ N` is complete. -/
theorem completeSpace_sup_of_isOrtho [CompleteSpace H] {M N : Submodule 𝕜 H}
    [CompleteSpace M] [CompleteSpace N] (hMN : M.IsOrtho N) :
    CompleteSpace ↥(M ⊔ N) := by
  have : (M ⊔ N).HasOrthogonalProjection := hMN.hasOrthogonalProjection_sup
  exact Submodule.completeSpace_coe_of_hasOrthogonalProjection (M ⊔ N)

/-- The orthogonal projection onto the supremum of two orthogonal subspaces is the sum of their
individual orthogonal projections. -/
theorem starProjection_sup_of_isOrtho {M N : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] [(M ⊔ N).HasOrthogonalProjection]
    (hMN : M.IsOrtho N) :
    (M ⊔ N).starProjection = M.starProjection + N.starProjection :=
  hMN.starProjection_sup

/-- For three complete pairwise orthogonal subspaces `H₀, H₁, H₂`, their supremum is `⊤` if and
only if its orthogonal complement is `⊥`. -/
theorem orthogonal_sup_three_eq_bot_iff [CompleteSpace H] {H₀ H₁ H₂ : Submodule 𝕜 H}
    [CompleteSpace H₀] [CompleteSpace H₁] [CompleteSpace H₂]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂) :
    (H₀ ⊔ H₁ ⊔ H₂)ᗮ = ⊥ ↔ H₀ ⊔ H₁ ⊔ H₂ = ⊤ := by
  have : CompleteSpace ↥(H₀ ⊔ H₁) := completeSpace_sup_of_isOrtho h01
  have h012 : (H₀ ⊔ H₁).IsOrtho H₂ :=
    Submodule.isOrtho_iff_le.mpr
      (sup_le (Submodule.isOrtho_iff_le.mp h02) (Submodule.isOrtho_iff_le.mp h12))
  have : CompleteSpace ↥(H₀ ⊔ H₁ ⊔ H₂) := completeSpace_sup_of_isOrtho h012
  exact Submodule.orthogonal_eq_bot_iff

end OrthogonalSup
end Submodule

namespace ContinuousLinearMap

section BlockOp3Semiring
variable {𝕜 E₀ E₁ E₂ F₀ F₁ F₂ G₀ G₁ G₂ : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E₀] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [SeminormedAddCommGroup G₀] [SeminormedAddCommGroup G₁] [SeminormedAddCommGroup G₂]
  [Module 𝕜 E₀] [Module 𝕜 E₁] [Module 𝕜 E₂]
  [Module 𝕜 F₀] [Module 𝕜 F₁] [Module 𝕜 F₂]
  [Module 𝕜 G₀] [Module 𝕜 G₁] [Module 𝕜 G₂]

/-- The `3 × 3` block operator on `WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))` with entries `Aᵢⱼ`. -/
def blockOp3
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂) :
    WithLp 2 (E₀ × WithLp 2 (E₁ × E₂)) →L[𝕜] WithLp 2 (F₀ × WithLp 2 (F₁ × F₂)) :=
  blockOp A₀₀
    (A₀₁ ∘L WithLp.fstL 2 𝕜 E₁ E₂ + A₀₂ ∘L WithLp.sndL 2 𝕜 E₁ E₂)
    (WithLp.inlL 2 𝕜 F₁ F₂ ∘L A₁₀ + WithLp.inrL 2 𝕜 F₁ F₂ ∘L A₂₀)
    (blockOp A₁₁ A₁₂ A₂₁ A₂₂)

/-- Unfolds `ContinuousLinearMap.blockOp3` in terms of `ContinuousLinearMap.blockOp`. -/
theorem blockOp3_def
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂) :
    blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ =
      blockOp A₀₀
        (A₀₁ ∘L WithLp.fstL 2 𝕜 E₁ E₂ + A₀₂ ∘L WithLp.sndL 2 𝕜 E₁ E₂)
        (WithLp.inlL 2 𝕜 F₁ F₂ ∘L A₁₀ + WithLp.inrL 2 𝕜 F₁ F₂ ∘L A₂₀)
        (blockOp A₁₁ A₁₂ A₂₁ A₂₂) := rfl

/-- First coordinate of `blockOp3` applied to a ternary `WithLp 2` vector. -/
@[simp, grind =]
theorem blockOp3_apply_fst
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂)
    (x : WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))) :
    (blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ x).fst =
      A₀₀ x.fst + A₀₁ x.snd.fst + A₀₂ x.snd.snd := by
  simp [blockOp3, add_assoc]

/-- Second coordinate (`.snd.fst`) of `blockOp3` applied to a ternary `WithLp 2` vector. -/
@[simp, grind =]
theorem blockOp3_apply_snd_fst
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂)
    (x : WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))) :
    (blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ x).snd.fst =
      A₁₀ x.fst + A₁₁ x.snd.fst + A₁₂ x.snd.snd := by
  simp [blockOp3, add_assoc]

/-- Third coordinate (`.snd.snd`) of `blockOp3` applied to a ternary `WithLp 2` vector. -/
@[simp, grind =]
theorem blockOp3_apply_snd_snd
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂)
    (x : WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))) :
    (blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ x).snd.snd =
      A₂₀ x.fst + A₂₁ x.snd.fst + A₂₂ x.snd.snd := by
  simp [blockOp3, add_assoc]

private lemma withLp_three_ext {X₀ X₁ X₂ : Type*} {p q : WithLp 2 (X₀ × WithLp 2 (X₁ × X₂))}
    (h0 : p.fst = q.fst) (h1 : p.snd.fst = q.snd.fst) (h2 : p.snd.snd = q.snd.snd) : p = q :=
  WithLp.ofLp_injective 2 <| Prod.ext h0 <| WithLp.ofLp_injective 2 <| Prod.ext h1 h2

/-- Two `3 × 3` block operators are equal if and only if all nine blocks agree. -/
@[grind =]
theorem blockOp3_eq_iff
    {A₀₀ B₀₀ : E₀ →L[𝕜] F₀} {A₀₁ B₀₁ : E₁ →L[𝕜] F₀} {A₀₂ B₀₂ : E₂ →L[𝕜] F₀}
    {A₁₀ B₁₀ : E₀ →L[𝕜] F₁} {A₁₁ B₁₁ : E₁ →L[𝕜] F₁} {A₁₂ B₁₂ : E₂ →L[𝕜] F₁}
    {A₂₀ B₂₀ : E₀ →L[𝕜] F₂} {A₂₁ B₂₁ : E₁ →L[𝕜] F₂} {A₂₂ B₂₂ : E₂ →L[𝕜] F₂} :
    blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ =
      blockOp3 B₀₀ B₀₁ B₀₂ B₁₀ B₁₁ B₁₂ B₂₀ B₂₁ B₂₂ ↔
      A₀₀ = B₀₀ ∧ A₀₁ = B₀₁ ∧ A₀₂ = B₀₂ ∧
      A₁₀ = B₁₀ ∧ A₁₁ = B₁₁ ∧ A₁₂ = B₁₂ ∧
      A₂₀ = B₂₀ ∧ A₂₁ = B₂₁ ∧ A₂₂ = B₂₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x₀; simpa using congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (x₀, 0)))
  · ext x₁
    simpa using congrArg WithLp.fst
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (x₁, 0))))
  · ext x₂
    simpa using congrArg WithLp.fst
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (0, x₂))))
  · ext x₀
    simpa using congrArg (fun p ↦ p.snd.fst) (DFunLike.congr_fun h (WithLp.toLp 2 (x₀, 0)))
  · ext x₁
    simpa using congrArg (fun p ↦ p.snd.fst)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (x₁, 0))))
  · ext x₂
    simpa using congrArg (fun p ↦ p.snd.fst)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (0, x₂))))
  · ext x₀
    simpa using congrArg (fun p ↦ p.snd.snd) (DFunLike.congr_fun h (WithLp.toLp 2 (x₀, 0)))
  · ext x₁
    simpa using congrArg (fun p ↦ p.snd.snd)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (x₁, 0))))
  · ext x₂
    simpa using congrArg (fun p ↦ p.snd.snd)
      (DFunLike.congr_fun h (WithLp.toLp 2 (0, WithLp.toLp 2 (0, x₂))))
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- The `3 × 3` block operator with all zero blocks is `0`. -/
@[simp, grind =]
theorem blockOp3_zero :
    blockOp3 (0 : E₀ →L[𝕜] F₀) (0 : E₁ →L[𝕜] F₀) (0 : E₂ →L[𝕜] F₀)
      (0 : E₀ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁)
      (0 : E₀ →L[𝕜] F₂) (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) = 0 := by
  ext x; exact withLp_three_ext (by simp) (by simp) (by simp)

/-- The `3 × 3` block operator with identity diagonal blocks and zero off-diagonal blocks is the
identity. -/
@[simp, grind =]
theorem blockOp3_id :
    blockOp3 (.id 𝕜 E₀) (0 : E₁ →L[𝕜] E₀) (0 : E₂ →L[𝕜] E₀)
      (0 : E₀ →L[𝕜] E₁) (.id 𝕜 E₁) (0 : E₂ →L[𝕜] E₁)
      (0 : E₀ →L[𝕜] E₂) (0 : E₁ →L[𝕜] E₂) (.id 𝕜 E₂) =
      .id 𝕜 (WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))) := by
  ext x; exact withLp_three_ext (by simp) (by simp) (by simp)

/-- `3 × 3` block construction preserves entrywise addition. -/
theorem blockOp3_add
    (A₀₀ B₀₀ : E₀ →L[𝕜] F₀) (A₀₁ B₀₁ : E₁ →L[𝕜] F₀) (A₀₂ B₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ B₁₀ : E₀ →L[𝕜] F₁) (A₁₁ B₁₁ : E₁ →L[𝕜] F₁) (A₁₂ B₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ B₂₀ : E₀ →L[𝕜] F₂) (A₂₁ B₂₁ : E₁ →L[𝕜] F₂) (A₂₂ B₂₂ : E₂ →L[𝕜] F₂) :
    blockOp3 (A₀₀ + B₀₀) (A₀₁ + B₀₁) (A₀₂ + B₀₂)
      (A₁₀ + B₁₀) (A₁₁ + B₁₁) (A₁₂ + B₁₂)
      (A₂₀ + B₂₀) (A₂₁ + B₂₁) (A₂₂ + B₂₂) =
      blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ +
        blockOp3 B₀₀ B₀₁ B₀₂ B₁₀ B₁₁ B₁₂ B₂₀ B₂₁ B₂₂ := by
  ext x; refine withLp_three_ext ?_ ?_ ?_
  · simp only [blockOp3_apply_fst, add_apply, WithLp.add_fst]; abel
  · simp only [blockOp3_apply_snd_fst, add_apply, WithLp.add_snd, WithLp.add_fst]; abel
  · simp only [blockOp3_apply_snd_snd, add_apply, WithLp.add_snd]; abel

/-- Composition of composable `3 × 3` block operators follows `3 × 3` matrix multiplication. -/
@[simp, grind =]
theorem blockOp3_comp_blockOp3
    (A₀₀ : F₀ →L[𝕜] G₀) (A₀₁ : F₁ →L[𝕜] G₀) (A₀₂ : F₂ →L[𝕜] G₀)
    (A₁₀ : F₀ →L[𝕜] G₁) (A₁₁ : F₁ →L[𝕜] G₁) (A₁₂ : F₂ →L[𝕜] G₁)
    (A₂₀ : F₀ →L[𝕜] G₂) (A₂₁ : F₁ →L[𝕜] G₂) (A₂₂ : F₂ →L[𝕜] G₂)
    (B₀₀ : E₀ →L[𝕜] F₀) (B₀₁ : E₁ →L[𝕜] F₀) (B₀₂ : E₂ →L[𝕜] F₀)
    (B₁₀ : E₀ →L[𝕜] F₁) (B₁₁ : E₁ →L[𝕜] F₁) (B₁₂ : E₂ →L[𝕜] F₁)
    (B₂₀ : E₀ →L[𝕜] F₂) (B₂₁ : E₁ →L[𝕜] F₂) (B₂₂ : E₂ →L[𝕜] F₂) :
    blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ ∘L
        blockOp3 B₀₀ B₀₁ B₀₂ B₁₀ B₁₁ B₁₂ B₂₀ B₂₁ B₂₂ =
      blockOp3
        (A₀₀ ∘L B₀₀ + A₀₁ ∘L B₁₀ + A₀₂ ∘L B₂₀)
        (A₀₀ ∘L B₀₁ + A₀₁ ∘L B₁₁ + A₀₂ ∘L B₂₁)
        (A₀₀ ∘L B₀₂ + A₀₁ ∘L B₁₂ + A₀₂ ∘L B₂₂)
        (A₁₀ ∘L B₀₀ + A₁₁ ∘L B₁₀ + A₁₂ ∘L B₂₀)
        (A₁₀ ∘L B₀₁ + A₁₁ ∘L B₁₁ + A₁₂ ∘L B₂₁)
        (A₁₀ ∘L B₀₂ + A₁₁ ∘L B₁₂ + A₁₂ ∘L B₂₂)
        (A₂₀ ∘L B₀₀ + A₂₁ ∘L B₁₀ + A₂₂ ∘L B₂₀)
        (A₂₀ ∘L B₀₁ + A₂₁ ∘L B₁₁ + A₂₂ ∘L B₂₁)
        (A₂₀ ∘L B₀₂ + A₂₁ ∘L B₁₂ + A₂₂ ∘L B₂₂) := by
  ext x; refine withLp_three_ext ?_ ?_ ?_ <;>
    (simp only [comp_apply, blockOp3_apply_fst, blockOp3_apply_snd_fst, blockOp3_apply_snd_snd,
      add_apply, map_add]; abel)

end BlockOp3Semiring

section BlockOp3SMul
variable {𝕜 E₀ E₁ E₂ F₀ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₀] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₀] [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  [NormedSpace 𝕜 F₀] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂]

/-- `3 × 3` block construction commutes with scalar multiplication. -/
theorem blockOp3_smul (c : 𝕜)
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂) :
    blockOp3 (c • A₀₀) (c • A₀₁) (c • A₀₂)
      (c • A₁₀) (c • A₁₁) (c • A₁₂)
      (c • A₂₀) (c • A₂₁) (c • A₂₂) =
      c • blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ := by
  ext x; exact withLp_three_ext (by simp [smul_add]) (by simp [smul_add]) (by simp [smul_add])

end BlockOp3SMul

section BlockOp3Adjoint
variable {𝕜 E₀ E₁ E₂ F₀ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₀] [InnerProductSpace 𝕜 F₀] [CompleteSpace F₀]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [CompleteSpace F₂]

/-- On complete Hilbert spaces, the adjoint of a `3 × 3` block operator is its block conjugate
transpose. -/
@[simp, grind =]
theorem adjoint_blockOp3
    (A₀₀ : E₀ →L[𝕜] F₀) (A₀₁ : E₁ →L[𝕜] F₀) (A₀₂ : E₂ →L[𝕜] F₀)
    (A₁₀ : E₀ →L[𝕜] F₁) (A₁₁ : E₁ →L[𝕜] F₁) (A₁₂ : E₂ →L[𝕜] F₁)
    (A₂₀ : E₀ →L[𝕜] F₂) (A₂₁ : E₁ →L[𝕜] F₂) (A₂₂ : E₂ →L[𝕜] F₂) :
    (blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂).adjoint =
      blockOp3
        A₀₀.adjoint A₁₀.adjoint A₂₀.adjoint
        A₀₁.adjoint A₁₁.adjoint A₂₁.adjoint
        A₀₂.adjoint A₁₂.adjoint A₂₂.adjoint := by
  rw [blockOp3_def, blockOp3_def, adjoint_blockOp, adjoint_blockOp, map_add, map_add,
    adjoint_comp, adjoint_comp, adjoint_comp, adjoint_comp,
    WithLp.adjoint_inlL, WithLp.adjoint_inrL, WithLp.adjoint_fstL, WithLp.adjoint_sndL,
    ← WithLp.inlL_two_eq_inlL2, ← WithLp.inrL_two_eq_inrL2]

/-- Self-adjointness characterization of a `3 × 3` block operator on
`WithLp 2 (E₀ × WithLp 2 (E₁ × E₂))`. -/
theorem isSelfAdjoint_blockOp3_iff
    {A₀₀ : E₀ →L[𝕜] E₀} {A₀₁ : E₁ →L[𝕜] E₀} {A₀₂ : E₂ →L[𝕜] E₀}
    {A₁₀ : E₀ →L[𝕜] E₁} {A₁₁ : E₁ →L[𝕜] E₁} {A₁₂ : E₂ →L[𝕜] E₁}
    {A₂₀ : E₀ →L[𝕜] E₂} {A₂₁ : E₁ →L[𝕜] E₂} {A₂₂ : E₂ →L[𝕜] E₂} :
    IsSelfAdjoint (blockOp3 A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂) ↔
      IsSelfAdjoint A₀₀ ∧ IsSelfAdjoint A₁₁ ∧ IsSelfAdjoint A₂₂ ∧
      A₀₁ = A₁₀.adjoint ∧ A₀₂ = A₂₀.adjoint ∧ A₁₂ = A₂₁.adjoint := by
  rw [isSelfAdjoint_iff', adjoint_blockOp3, blockOp3_eq_iff,
    isSelfAdjoint_iff', isSelfAdjoint_iff', isSelfAdjoint_iff']
  refine ⟨fun ⟨h00, h01, h02, _, h11, h12, _, _, h22⟩ ↦
    ⟨h00, h11, h22, h01.symm, h02.symm, h12.symm⟩, fun ⟨h00, h11, h22, h01, h02, h12⟩ ↦
    ⟨h00, h01.symm, h02.symm, by rw [h01, adjoint_adjoint], h11, h12.symm,
      by rw [h02, adjoint_adjoint], by rw [h12, adjoint_adjoint], h22⟩⟩

end BlockOp3Adjoint
end ContinuousLinearMap

namespace Submodule

section TernaryOrthogonalSum
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical linear isometric equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂))`
associated to three pairwise orthogonal subspaces with `H₀ ⊔ H₁ ⊔ H₂ = ⊤`. -/
def orthogonalSumThreeEquiv (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) :
    H ≃ₗᵢ[𝕜] WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂)) where
  toFun x := WithLp.toLp 2
    (H₀.orthogonalProjectionOnto x,
      WithLp.toLp 2 (H₁.orthogonalProjectionOnto x, H₂.orthogonalProjectionOnto x))
  invFun p := (p.fst : H) + (p.snd.fst : H) + (p.snd.snd : H)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp) (WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp)))
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp) (WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp)))
  left_inv x := by
    have : (H₀ ⊔ H₁).HasOrthogonalProjection := h01.hasOrthogonalProjection_sup
    have h012 : (H₀ ⊔ H₁).IsOrtho H₂ :=
      Submodule.isOrtho_iff_le.mpr
        (sup_le (Submodule.isOrtho_iff_le.mp h02) (Submodule.isOrtho_iff_le.mp h12))
    have : (H₀ ⊔ H₁ ⊔ H₂).HasOrthogonalProjection := h012.hasOrthogonalProjection_sup
    have hsum : (H₀ ⊔ H₁ ⊔ H₂).starProjection x =
        H₀.starProjection x + H₁.starProjection x + H₂.starProjection x := by
      rw [h012.starProjection_sup, add_apply, h01.starProjection_sup, add_apply]
    have hself : (H₀ ⊔ H₁ ⊔ H₂).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (htop.symm ▸ trivial)
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using hsum.symm.trans hself
  right_inv p := by
    have h01' (v : H₁) : H₀.orthogonalProjectionOnto (v : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h01.symm v.property)
    have h02' (w : H₂) : H₀.orthogonalProjectionOnto (w : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h02.symm w.property)
    have h10' (u : H₀) : H₁.orthogonalProjectionOnto (u : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h01 u.property)
    have h12' (w : H₂) : H₁.orthogonalProjectionOnto (w : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h12.symm w.property)
    have h20' (u : H₀) : H₂.orthogonalProjectionOnto (u : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h02 u.property)
    have h21' (v : H₁) : H₂.orthogonalProjectionOnto (v : H) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h12 v.property)
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [map_add, h01', h02'])
      (WithLp.ofLp_injective 2 (Prod.ext (by simp [map_add, h10', h12'])
        (by simp [map_add, h20', h21'])))
  norm_map' x := by
    have : (H₀ ⊔ H₁).HasOrthogonalProjection := h01.hasOrthogonalProjection_sup
    have h012 : (H₀ ⊔ H₁).IsOrtho H₂ :=
      Submodule.isOrtho_iff_le.mpr
        (sup_le (Submodule.isOrtho_iff_le.mp h02) (Submodule.isOrtho_iff_le.mp h12))
    have : (H₀ ⊔ H₁ ⊔ H₂).HasOrthogonalProjection := h012.hasOrthogonalProjection_sup
    have hx : x = H₀.starProjection x + H₁.starProjection x + H₂.starProjection x := by
      have hsum : (H₀ ⊔ H₁ ⊔ H₂).starProjection x =
          H₀.starProjection x + H₁.starProjection x + H₂.starProjection x := by
        rw [h012.starProjection_sup, add_apply, h01.starProjection_sup, add_apply]
      exact (Submodule.starProjection_eq_self_iff.mpr (htop.symm ▸ trivial)).symm.trans hsum
    have ho01 : ⟪H₀.starProjection x, H₁.starProjection x⟫_𝕜 = 0 :=
      h01.inner_eq (H₀.starProjection_apply_mem x) (H₁.starProjection_apply_mem x)
    have ho012 : ⟪H₀.starProjection x + H₁.starProjection x, H₂.starProjection x⟫_𝕜 = 0 :=
      h012.inner_eq
        (Submodule.add_mem_sup (H₀.starProjection_apply_mem x) (H₁.starProjection_apply_mem x))
        (H₂.starProjection_apply_mem x)
    have hpy1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho012
    have hpy2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho01
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖H₀.orthogonalProjectionOnto x‖ ^ 2 +
        (‖H₁.orthogonalProjectionOnto x‖ ^ 2 + ‖H₂.orthogonalProjectionOnto x‖ ^ 2) = ‖x‖ ^ 2
    simp only [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    conv_rhs => rw [hx]
    nlinarith [hpy1, hpy2]

/-- Unfolds `Submodule.orthogonalSumThreeEquiv` in terms of `orthogonalProjectionOnto`. -/
theorem orthogonalSumThreeEquiv_def (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) (x : H) :
    orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop x = WithLp.toLp 2
      (H₀.orthogonalProjectionOnto x,
        WithLp.toLp 2 (H₁.orthogonalProjectionOnto x, H₂.orthogonalProjectionOnto x)) := rfl

/-- First coordinate of `orthogonalSumThreeEquiv` applied to `x`. -/
@[simp, grind =]
theorem orthogonalSumThreeEquiv_apply_fst (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) (x : H) :
    (orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop x).fst =
      H₀.orthogonalProjectionOnto x := rfl

/-- Second coordinate (`.snd.fst`) of `orthogonalSumThreeEquiv` applied to `x`. -/
@[simp, grind =]
theorem orthogonalSumThreeEquiv_apply_snd_fst (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) (x : H) :
    (orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop x).snd.fst =
      H₁.orthogonalProjectionOnto x := rfl

/-- Third coordinate (`.snd.snd`) of `orthogonalSumThreeEquiv` applied to `x`. -/
@[simp, grind =]
theorem orthogonalSumThreeEquiv_apply_snd_snd (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) (x : H) :
    (orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop x).snd.snd =
      H₂.orthogonalProjectionOnto x := rfl

/-- Inverse of `orthogonalSumThreeEquiv`, summing the three orthogonal components in `H`. -/
@[simp, grind =]
theorem orthogonalSumThreeEquiv_symm_apply (H₀ H₁ H₂ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [H₁.HasOrthogonalProjection] [H₂.HasOrthogonalProjection]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) (p : WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂))) :
    (orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop).symm p =
      (p.fst : H) + (p.snd.fst : H) + (p.snd.snd : H) := rfl

end TernaryOrthogonalSum
end Submodule

namespace ContinuousLinearMap

section TernarySubspaceBlocks
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Conjugating `T : H →L[𝕜] H` by `Submodule.orthogonalSumThreeEquiv` gives the `3 × 3` block
operator with blocks `Hᵢ.subtypeL† ∘L T ∘L Hⱼ.subtypeL`. -/
theorem conj_orthogonalSumThreeEquiv_eq_blockOp3 (T : H →L[𝕜] H)
    (H₀ H₁ H₂ : Submodule 𝕜 H) [CompleteSpace H₀] [CompleteSpace H₁] [CompleteSpace H₂]
    (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
    (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤) :
    (Submodule.orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop :
        H →L[𝕜] WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂))) ∘L T ∘L
        ((Submodule.orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop).symm :
          WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂)) →L[𝕜] H) =
      blockOp3
        (H₀.subtypeL.adjoint ∘L T ∘L H₀.subtypeL)
        (H₀.subtypeL.adjoint ∘L T ∘L H₁.subtypeL)
        (H₀.subtypeL.adjoint ∘L T ∘L H₂.subtypeL)
        (H₁.subtypeL.adjoint ∘L T ∘L H₀.subtypeL)
        (H₁.subtypeL.adjoint ∘L T ∘L H₁.subtypeL)
        (H₁.subtypeL.adjoint ∘L T ∘L H₂.subtypeL)
        (H₂.subtypeL.adjoint ∘L T ∘L H₀.subtypeL)
        (H₂.subtypeL.adjoint ∘L T ∘L H₁.subtypeL)
        (H₂.subtypeL.adjoint ∘L T ∘L H₂.subtypeL) := by
  ext p; refine withLp_three_ext ?_ ?_ ?_ <;> simp [Submodule.adjoint_subtypeL, map_add]

/-- A subspace block `U.subtypeL† ∘L T ∘L V.subtypeL` vanishes if and only if `T` maps `V` into
`Uᗮ`. -/
theorem subspaceBlock_eq_zero_iff_mapsTo_orthogonal (T : H →L[𝕜] H)
    (U V : Submodule 𝕜 H) [CompleteSpace U] :
    U.subtypeL.adjoint ∘L T ∘L V.subtypeL = 0 ↔ ∀ x ∈ V, T x ∈ Uᗮ := by
  refine ⟨fun h x hx ↦ Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_, fun h ↦ ?_⟩
  · simpa [Submodule.adjoint_subtypeL] using DFunLike.congr_fun h ⟨x, hx⟩
  · ext v
    simp only [comp_apply, Submodule.subtypeL_apply, Submodule.adjoint_subtypeL, zero_apply]
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h v v.property)]

/-- If `T` maps `V` into `W` and `U` is orthogonal to `W`, then the block
`U.subtypeL† ∘L T ∘L V.subtypeL` vanishes. -/
theorem subspaceBlock_eq_zero_of_mapsTo_of_isOrtho (T : H →L[𝕜] H)
    {U V W : Submodule 𝕜 H} [CompleteSpace U]
    (hUW : U.IsOrtho W) (hVW : ∀ x ∈ V, T x ∈ W) :
    U.subtypeL.adjoint ∘L T ∘L V.subtypeL = 0 :=
  (subspaceBlock_eq_zero_iff_mapsTo_orthogonal T U V).mpr fun x hx ↦
    Submodule.isOrtho_iff_le.mp hUW.symm (hVW x hx)

end TernarySubspaceBlocks
end ContinuousLinearMap

/-! ### Section 3: Indexed Internal Hilbert Direct Sums and Reducing-Family Diagonalization -/

namespace Submodule

section IndexedHilbertSum
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Canonical linear isometric equivalence `H ≃ₗᵢ[𝕜] lp (fun i ↦ ↥(M i)) 2` for an orthogonal
family of complete subspaces with `(⨆ i, M i)ᗮ = ⊥`. -/
def hilbertSumEquiv (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) :
    H ≃ₗᵢ[𝕜] lp (fun i ↦ ↥(M i)) 2 :=
  (IsHilbertSum.mkInternal M hM
    (by rw [Submodule.topologicalClosure_eq_top_iff.mpr htot])).linearIsometryEquiv

/-- Unfolds `Submodule.hilbertSumEquiv` in terms of `IsHilbertSum.mkInternal`. -/
theorem hilbertSumEquiv_def (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) :
    hilbertSumEquiv M hM htot =
      (IsHilbertSum.mkInternal M hM
        (by rw [Submodule.topologicalClosure_eq_top_iff.mpr htot])).linearIsometryEquiv := rfl

/-- The `i`-th coordinate of `hilbertSumEquiv M hM htot x` is the orthogonal projection of `x` onto
`M i`. -/
@[simp, grind =]
theorem hilbertSumEquiv_apply_coord (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (x : H) (i : ι) :
    hilbertSumEquiv M hM htot x i = (M i).orthogonalProjectionOnto x := by
  classical
  refine ext_inner_left 𝕜 fun u ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  calc ⟪u, hilbertSumEquiv M hM htot x i⟫_𝕜
      = ⟪lp.single 2 i u, hilbertSumEquiv M hM htot x⟫_𝕜 :=
        (lp.inner_single_left i u (hilbertSumEquiv M hM htot x)).symm
    _ = ⟪(hilbertSumEquiv M hM htot).symm (lp.single 2 i u), x⟫_𝕜 := by
        rw [← (hilbertSumEquiv M hM htot).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪(u : H), x⟫_𝕜 := by
        rw [hilbertSumEquiv_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single]; rfl

/-- Coerced to `H`, the `i`-th coordinate of `hilbertSumEquiv M hM htot x` is
`(M i).starProjection x`. -/
@[grind =]
theorem coe_hilbertSumEquiv_apply (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (x : H) (i : ι) :
    ((hilbertSumEquiv M hM htot x) i : H) = (M i).starProjection x := by
  rw [hilbertSumEquiv_apply_coord, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Applying `(hilbertSumEquiv M hM htot).symm` to an elementary `lp.single 2 i u` returns
`(u : H)`. -/
@[simp, grind =]
theorem hilbertSumEquiv_symm_single [DecidableEq ι] (M : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (i : ι) (u : M i) :
    (hilbertSumEquiv M hM htot).symm (lp.single 2 i u) = (u : H) := by
  rw [hilbertSumEquiv_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single]; rfl

/-- The inverse of `hilbertSumEquiv` sums the coordinates in `H`. -/
theorem hilbertSumEquiv_symm_apply (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (w : lp (fun i ↦ ↥(M i)) 2) :
    (hilbertSumEquiv M hM htot).symm w = ∑' i, (w i : H) :=
  IsHilbertSum.linearIsometryEquiv_symm_apply _ w

/-- The coordinates `((hilbertSumEquiv M hM htot x) i : H)` have unconditional sum `x`. -/
theorem hasSum_coe_hilbertSumEquiv (M : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (x : H) :
    HasSum (fun i ↦ ((hilbertSumEquiv M hM htot x) i : H)) x := by
  have h := IsHilbertSum.hasSum_linearIsometryEquiv_symm
    (IsHilbertSum.mkInternal M hM
      (by rw [Submodule.topologicalClosure_eq_top_iff.mpr htot]))
    (hilbertSumEquiv M hM htot x)
  change HasSum (fun i ↦ ((hilbertSumEquiv M hM htot x) i : H))
    ((hilbertSumEquiv M hM htot).symm (hilbertSumEquiv M hM htot x)) at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

end IndexedHilbertSum
end Submodule

namespace OrthogonalFamily

section ReducingFamily
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `M` is a total orthogonal family of complete subspaces and a bounded operator `T` leaves
every `M i` invariant, then every `M i` automatically reduces `T`. -/
theorem isReducing_of_mapsTo {M : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) {T : H →L[𝕜] H} (hT : ∀ i, ∀ x ∈ M i, T x ∈ M i) (i : ι) :
    (M i).IsReducing (T : Module.End 𝕜 H) := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨hT i, fun x hx ↦ ?_⟩
  have hTsum := (Submodule.hasSum_coe_hilbertSumEquiv M hM htot x).map T.toLinearMap T.continuous
  refine (M i).isClosed_orthogonal.mem_of_tendsto hTsum (Filter.Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  change T ((Submodule.hilbertSumEquiv M hM htot x) j : H) ∈ (M i)ᗮ
  by_cases hji : j = i
  · subst hji
    rw [Submodule.coe_hilbertSumEquiv_apply, (M j).starProjection_apply_eq_zero_iff.mpr hx,
      map_zero]
    exact zero_mem _
  · exact Submodule.isOrtho_iff_le.mp (hM.isOrtho hji)
      (hT j _ ((Submodule.hilbertSumEquiv M hM htot x) j).property)

end ReducingFamily
end OrthogonalFamily

namespace ContinuousLinearMap

section IndexedDiagonalization
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `T : H →L[𝕜] H` leaves each summand `M i` of a total orthogonal family invariant, then
`Submodule.hilbertSumEquiv` conjugates `T` to the direct-sum operator `lp.mapCLM` of its
restrictions `T.restrict (hT i)`. -/
theorem conj_hilbertSumEquiv_eq_mapCLM {M : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (M i)]
    (hM : OrthogonalFamily 𝕜 (fun i ↦ ↥(M i)) (fun i ↦ (M i).subtypeₗᵢ))
    (htot : (⨆ i, M i)ᗮ = ⊥) (T : H →L[𝕜] H) (hT : ∀ i, ∀ x ∈ M i, T x ∈ M i) :
    (Submodule.hilbertSumEquiv M hM htot : H →L[𝕜] lp (fun i ↦ ↥(M i)) 2) ∘L T ∘L
        ((Submodule.hilbertSumEquiv M hM htot).symm : lp (fun i ↦ ↥(M i)) 2 →L[𝕜] H) =
      lp.mapCLM 2 (fun i ↦ T.restrict (hT i)) (norm_nonneg T)
        (fun i ↦ T.opNorm_restrict_le (hT i)) := by
  ext w i
  change ((Submodule.hilbertSumEquiv M hM htot (T ((Submodule.hilbertSumEquiv M hM htot).symm w))) i
      : H) = (T.restrict (hT i) (w i) : H)
  rw [Submodule.coe_hilbertSumEquiv_apply, coe_restrict_apply]
  have hcomm : Commute (M i).starProjection T :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp (hM.isReducing_of_mapsTo htot hT i)
  have hcomm_apply := DFunLike.congr_fun hcomm.eq ((Submodule.hilbertSumEquiv M hM htot).symm w)
  change (M i).starProjection (T ((Submodule.hilbertSumEquiv M hM htot).symm w)) =
    T ((M i).starProjection ((Submodule.hilbertSumEquiv M hM htot).symm w)) at hcomm_apply
  rw [hcomm_apply, ← Submodule.coe_hilbertSumEquiv_apply M hM htot,
    LinearIsometryEquiv.apply_symm_apply]

end IndexedDiagonalization

/-! ### Section 4: Compact Normal Nonzero-Eigenspace Hilbert-Sum Decomposition -/

section CompactNormalEigenspace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The subtype of nonzero eigenvalues of a bounded complex operator `K : H →L[ℂ] H`. -/
abbrev NonzeroEigenvalue (K : H →L[ℂ] H) : Type :=
  {μ : ℂ // μ ≠ 0 ∧ Module.End.HasEigenvalue (K : Module.End ℂ H) μ}

/-- A compact operator on a complex inner product space has countably many nonzero eigenvalues. -/
theorem countable_nonzeroEigenvalue {K : H →L[ℂ] H} (hKc : IsCompactOperator K) :
    Countable (NonzeroEigenvalue K) := by
  have hsub :
      {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue (K : Module.End ℂ H) μ} ⊆
        {μ : ℂ | Module.End.HasEigenvalue (K : Module.End ℂ H) μ} := fun _ h ↦ h.2
  exact (hKc.countable_eigenvalues.mono hsub).to_subtype

/-- Every nonzero eigenspace of a compact operator on a complex inner product space is
finite-dimensional. -/
theorem finiteDimensional_eigenspace_nonzeroEigenvalue {K : H →L[ℂ] H} (hKc : IsCompactOperator K)
    (μ : NonzeroEigenvalue K) :
    FiniteDimensional ℂ (Module.End.eigenspace (K : Module.End ℂ H) μ.val) :=
  hKc.finiteDimensional_eigenspace μ.property.1

/-- Every eigenspace indexed by `NonzeroEigenvalue K` is nontrivial. -/
theorem nontrivial_eigenspace_nonzeroEigenvalue (K : H →L[ℂ] H) (μ : NonzeroEigenvalue K) :
    Nontrivial (Module.End.eigenspace (K : Module.End ℂ H) μ.val) := by
  obtain ⟨v, hv⟩ := μ.property.2.exists_hasEigenvector
  exact ⟨⟨⟨v, hv.1⟩, 0, fun h ↦ hv.2 (congrArg Subtype.val h)⟩⟩

/-- Every nonzero eigenvalue of `K` satisfies `‖μ.1‖ ≤ ‖K‖`. -/
theorem norm_nonzeroEigenvalue_le (K : H →L[ℂ] H) (μ : NonzeroEigenvalue K) :
    ‖μ.val‖ ≤ ‖K‖ := by
  obtain ⟨v, hv⟩ := μ.property.2.exists_hasEigenvector
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have h1 : ‖μ.val‖ * ‖v‖ ≤ ‖K‖ * ‖v‖ := by
      rw [← norm_smul, ← hv.apply_eq_smul]; exact K.le_opNorm v
  exact le_of_mul_le_mul_right h1 hv0

variable [CompleteSpace H]

/-- For a normal operator `K`, every nonzero eigenspace is contained in `(ker K)ᗮ`. -/
theorem eigenspace_le_ker_orthogonal {K : H →L[ℂ] H} (hKn : IsStarNormal K)
    {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.eigenspace (K : Module.End ℂ H) μ ≤ (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ := by
  rw [← Module.End.eigenspace_zero]
  exact Submodule.isOrtho_iff_le.mp (hKn.orthogonalFamily_eigenspaces.isOrtho hμ)

/-- For a normal operator `K`, `(ker K)ᗮ` is `K`-invariant. -/
theorem ker_orthogonal_invariant {K : H →L[ℂ] H} (hKn : IsStarNormal K) :
    ∀ x ∈ (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ, K x ∈ (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ := by
  intro x _
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy0 : K y = 0 := LinearMap.mem_ker.mp hy
  have hadj0 : K.adjoint y = 0 := by
    simpa using (hKn.adjoint_apply_eq_smul_iff 0 y).mpr (by simpa using hy0)
  rw [← adjoint_inner_left, hadj0, inner_zero_left]

/-- The eigenspaces of a normal operator `K` indexed by `NonzeroEigenvalue K` form an orthogonal
family in `H`. -/
theorem orthogonalFamily_eigenspace_nonzeroEigenvalue {K : H →L[ℂ] H} (hKn : IsStarNormal K) :
    OrthogonalFamily ℂ
      (fun μ : NonzeroEigenvalue K ↦ ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val))
      (fun μ ↦ (Module.End.eigenspace (K : Module.End ℂ H) μ.val).subtypeₗᵢ) :=
  fun _ _ hne x₁ x₂ ↦ hKn.orthogonalFamily_eigenspaces (fun h ↦ hne (Subtype.ext h)) x₁ x₂

/-- For a compact normal operator `K`, the closed supremum of the eigenspaces indexed by
`NonzeroEigenvalue K` equals `(ker K)ᗮ`. -/
theorem topologicalClosure_iSup_eigenspace_nonzeroEigenvalue {K : H →L[ℂ] H}
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    (⨆ μ : NonzeroEigenvalue K,
      Module.End.eigenspace (K : Module.End ℂ H) μ.val).topologicalClosure =
      (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ := by
  have hiSup :
      (⨆ μ : NonzeroEigenvalue K, Module.End.eigenspace (K : Module.End ℂ H) μ.val) =
        ⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (K : Module.End ℂ H) μ := by
    refine le_antisymm (iSup_le fun μ ↦ le_iSup₂_of_le μ.val μ.property.1 le_rfl)
      (iSup₂_le fun μ hμ ↦ ?_)
    by_cases hev : Module.End.HasEigenvalue (K : Module.End ℂ H) μ
    · exact le_iSup_of_le ⟨μ, hμ, hev⟩ le_rfl
    · have hbot : Module.End.eigenspace (K : Module.End ℂ H) μ = ⊥ :=
        not_ne_iff.mp (by simpa [Module.End.hasEigenvalue_iff] using hev)
      rw [hbot]; exact bot_le
  rw [hiSup, hKn.topologicalClosure_iSup_eigenspaces_ne_zero hKc]

/-- Coordinatewise linear isometric equivalence between `lp E 2` and `lp F 2` induced by a family
of linear isometric equivalences `e i : E i ≃ₗᵢ[𝕜] F i`. -/
def lpCongr {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) :
    lp E 2 ≃ₗᵢ[𝕜] lp F 2 := by
  let fwd : lp E 2 →L[𝕜] lp F 2 :=
    lp.mapCLM 2 (fun i ↦ (e i).toLinearIsometry.toContinuousLinearMap) zero_le_one
      fun i ↦ (e i).toLinearIsometry.norm_toContinuousLinearMap_le
  let bwd : lp F 2 →L[𝕜] lp E 2 :=
    lp.mapCLM 2 (fun i ↦ (e i).symm.toLinearIsometry.toContinuousLinearMap) zero_le_one
      fun i ↦ (e i).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  exact
    { toLinearMap := fwd.toLinearMap
      invFun := bwd
      left_inv f := by ext i; simp [fwd, bwd]
      right_inv g := by ext i; simp [fwd, bwd]
      norm_map' f := le_antisymm
        ((fwd.le_of_opNorm_le (lp.norm_mapCLM_le 2 _ zero_le_one _) f).trans_eq (one_mul ‖f‖))
        (by
          have h1 := (bwd.le_of_opNorm_le (lp.norm_mapCLM_le 2 _ zero_le_one _) (fwd f)).trans_eq
            (one_mul ‖fwd f‖)
          have hbf : bwd (fwd f) = f := by ext i; simp [fwd, bwd]
          rwa [hbf] at h1) }

/-- Coordinatewise evaluation of `ContinuousLinearMap.lpCongr`. -/
@[simp, grind =]
theorem lpCongr_apply {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (f : lp E 2) (i : ι) :
    lpCongr e f i = e i (f i) := rfl

/-- Coordinatewise evaluation of `(ContinuousLinearMap.lpCongr e).symm`. -/
@[simp, grind =]
theorem lpCongr_symm_apply {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (g : lp F 2) (i : ι) :
    (lpCongr e).symm g i = (e i).symm (g i) := rfl

/-- Pullback of a nonzero eigenspace of `K` into `(ker K)ᗮ`. -/
def nonzeroEigenspaceInKerOrth (K : H →L[ℂ] H)
    (μ : NonzeroEigenvalue K) : Submodule ℂ ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ :=
  (Module.End.eigenspace (K : Module.End ℂ H) μ.val).comap
    (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ.subtype

/-- Every pullback eigenspace `nonzeroEigenspaceInKerOrth K μ` is complete. -/
instance completeSpace_nonzeroEigenspaceInKerOrth (K : H →L[ℂ] H)
    (μ : NonzeroEigenvalue K) :
    CompleteSpace (nonzeroEigenspaceInKerOrth K μ) :=
  ((ContinuousLinearMap.isClosed_eigenspace K μ.val).preimage
    continuous_subtypeVal).completeSpace_coe

/-- Linear isometric equivalence identifying `nonzeroEigenspaceInKerOrth K μ` with the ambient
eigenspace `Module.End.eigenspace K μ.1`. -/
def nonzeroEigenspaceInKerOrthEquiv (K : H →L[ℂ] H) (hKn : IsStarNormal K)
    (μ : NonzeroEigenvalue K) :
    ↥(nonzeroEigenspaceInKerOrth K μ) ≃ₗᵢ[ℂ]
      ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val) where
  toFun x := ⟨(x.val : H), x.property⟩
  invFun y := ⟨⟨(y : H), eigenspace_le_ker_orthogonal hKn μ.property.1 y.property⟩, y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- The pullback eigenspaces `nonzeroEigenspaceInKerOrth K μ` form an orthogonal family in
`(ker K)ᗮ`. -/
theorem orthogonalFamily_nonzeroEigenspaceInKerOrth {K : H →L[ℂ] H}
    (hKn : IsStarNormal K) :
    OrthogonalFamily ℂ (fun μ : NonzeroEigenvalue K ↦ ↥(nonzeroEigenspaceInKerOrth K μ))
      (fun μ ↦ (nonzeroEigenspaceInKerOrth K μ).subtypeₗᵢ) := by
  intro μ₁ μ₂ hne x₁ x₂
  exact hKn.orthogonalFamily_eigenspaces (fun h ↦ hne (Subtype.ext h))
    ⟨(x₁.val : H), x₁.property⟩ ⟨(x₂.val : H), x₂.property⟩

/-- For a compact normal operator `K`, the supremum of `nonzeroEigenspaceInKerOrth K μ` has trivial
orthogonal complement inside `(ker K)ᗮ`. -/
theorem orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot {K : H →L[ℂ] H}
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    (⨆ μ : NonzeroEigenvalue K, nonzeroEigenspaceInKerOrth K μ)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hxker : (x : H) ∈ LinearMap.ker (K : H →ₗ[ℂ] H) := by
    have hmem : (x : H) ∈
        (⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (K : Module.End ℂ H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hle : (⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace (K : Module.End ℂ H) μ) ≤
          ((⨆ μ : NonzeroEigenvalue K, nonzeroEigenspaceInKerOrth K μ).map
            (LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ.subtype) := by
        refine iSup₂_le fun μ hμ ↦ ?_
        by_cases hev : Module.End.HasEigenvalue (K : Module.End ℂ H) μ
        · intro v hv
          exact ⟨⟨v, eigenspace_le_ker_orthogonal hKn hμ hv⟩,
            Submodule.mem_iSup_of_mem ⟨μ, hμ, hev⟩ hv, rfl⟩
        · have hbot : Module.End.eigenspace (K : Module.End ℂ H) μ = ⊥ :=
            not_ne_iff.mp (by simpa [Module.End.hasEigenvalue_iff] using hev)
          rw [hbot]; exact bot_le
      obtain ⟨u, hu, rfl⟩ := hle hy
      exact (Submodule.mem_orthogonal _ _).mp hx u hu
    rwa [hKn.orthogonalComplement_iSup_eigenspaces_ne_zero_eq_ker hKc] at hmem
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp x.property _ hxker))

/-- Canonical linear isometric equivalence decomposing `(ker K)ᗮ` as the Hilbert direct sum of the
nonzero eigenspaces of a compact normal operator `K : H →L[ℂ] H`. -/
def compactNormalNonzeroEigenspaceEquiv (K : H →L[ℂ] H)
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ ≃ₗᵢ[ℂ]
      lp (fun μ : NonzeroEigenvalue K ↦ ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val)) 2 :=
  (Submodule.hilbertSumEquiv (nonzeroEigenspaceInKerOrth K)
    (orthogonalFamily_nonzeroEigenspaceInKerOrth hKn)
    (orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot hKn hKc)).trans
    (lpCongr (nonzeroEigenspaceInKerOrthEquiv K hKn))

/-- Unfolds `ContinuousLinearMap.compactNormalNonzeroEigenspaceEquiv`. -/
theorem compactNormalNonzeroEigenspaceEquiv_def (K : H →L[ℂ] H)
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    compactNormalNonzeroEigenspaceEquiv K hKn hKc =
      (Submodule.hilbertSumEquiv (nonzeroEigenspaceInKerOrth K)
        (orthogonalFamily_nonzeroEigenspaceInKerOrth hKn)
        (orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot hKn hKc)).trans
        (lpCongr (nonzeroEigenspaceInKerOrthEquiv K hKn)) := rfl

/-- Applying `compactNormalNonzeroEigenspaceEquiv` evaluates at each nonzero eigenvalue `μ` to the
orthogonal projection onto the `μ`-eigenspace. -/
theorem coe_compactNormalNonzeroEigenspaceEquiv_apply (K : H →L[ℂ] H)
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K)
    (x : ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) (μ : NonzeroEigenvalue K)
    [(Module.End.eigenspace (K : Module.End ℂ H) μ.val).HasOrthogonalProjection] :
    ((compactNormalNonzeroEigenspaceEquiv K hKn hKc x μ :
      Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H) =
      (Module.End.eigenspace (K : Module.End ℂ H) μ.val).starProjection (x : H) := by
  have h1 : ((compactNormalNonzeroEigenspaceEquiv K hKn hKc x μ :
      Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H) =
      (((Submodule.hilbertSumEquiv (nonzeroEigenspaceInKerOrth K)
        (orthogonalFamily_nonzeroEigenspaceInKerOrth hKn)
        (orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot hKn hKc) x μ :
          nonzeroEigenspaceInKerOrth K μ).val : ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) := rfl
  rw [h1, Submodule.hilbertSumEquiv_apply_coord]
  set p := (nonzeroEigenspaceInKerOrth K μ).orthogonalProjectionOnto x
  have hp_mem : ((p : ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) ∈
      Module.End.eigenspace (K : Module.End ℂ H) μ.val := p.property
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K :=
    Module.End.eigenspace (K : Module.End ℂ H) μ.val) hp_mem fun w hw ↦ ?_).symm
  have hw' : ⟨w, eigenspace_le_ker_orthogonal hKn μ.property.1 hw⟩ ∈ nonzeroEigenspaceInKerOrth K
      μ := hw
  exact (nonzeroEigenspaceInKerOrth K μ).starProjection_inner_eq_zero x
    ⟨w, eigenspace_le_ker_orthogonal hKn μ.property.1 hw⟩ hw'

/-- `compactNormalNonzeroEigenspaceEquiv` conjugates `K.restrict` on `(ker K)ᗮ` to the
scalar-block diagonal operator `lp.mapCLM 2 (fun μ ↦ μ.1 • id)` on the `ℓ²` direct sum of the
nonzero eigenspaces. -/
theorem conj_compactNormalNonzeroEigenspaceEquiv (K : H →L[ℂ] H)
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    (compactNormalNonzeroEigenspaceEquiv K hKn hKc :
        ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ →L[ℂ]
          lp (fun μ : NonzeroEigenvalue K ↦
            ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val)) 2) ∘L
      K.restrict (ker_orthogonal_invariant hKn) ∘L
      ((compactNormalNonzeroEigenspaceEquiv K hKn hKc).symm :
        lp (fun μ : NonzeroEigenvalue K ↦
          ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val)) 2 →L[ℂ]
            ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) =
      lp.mapCLM 2
        (fun μ : NonzeroEigenvalue K ↦
          μ.val • ContinuousLinearMap.id ℂ ↥(Module.End.eigenspace (K : Module.End ℂ H) μ.val))
        (norm_nonneg K)
        (fun μ ↦ (opNorm_smul_le μ.val _).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) (norm_id_le)).trans
            (norm_nonzeroEigenvalue_le K μ)) := by
  have hinv : ∀ μ : NonzeroEigenvalue K,
      ∀ x ∈ nonzeroEigenspaceInKerOrth K μ,
        K.restrict (ker_orthogonal_invariant hKn) x ∈ nonzeroEigenspaceInKerOrth K μ := by
    intro μ x hx
    have hkx : K (x : H) = μ.val • (x : H) := Module.End.mem_eigenspace_iff.mp hx
    change K (x : H) ∈ Module.End.eigenspace (K : Module.End ℂ H) μ.val
    rw [hkx]; exact Submodule.smul_mem _ μ.val hx
  have hdiag := conj_hilbertSumEquiv_eq_mapCLM
    (orthogonalFamily_nonzeroEigenspaceInKerOrth hKn)
    (orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot hKn hKc)
    (K.restrict (ker_orthogonal_invariant hKn)) hinv
  ext w μ
  let U := Submodule.hilbertSumEquiv (nonzeroEigenspaceInKerOrth K)
    (orthogonalFamily_nonzeroEigenspaceInKerOrth hKn)
    (orthogonal_iSup_nonzeroEigenspaceInKerOrth_eq_bot hKn hKc)
  let V := lpCongr (nonzeroEigenspaceInKerOrthEquiv K hKn)
  have hcoord :
      (((U (K.restrict (ker_orthogonal_invariant hKn) (U.symm (V.symm w))) μ).val :
        ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) =
      K (((V.symm w μ).val : ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) := by
    have hstep := congrArg (fun f ↦ f μ) (DFunLike.congr_fun hdiag (V.symm w))
    exact congrArg (fun z : nonzeroEigenspaceInKerOrth K μ ↦ (z.val : H)) hstep
  have hleft :
      (((compactNormalNonzeroEigenspaceEquiv K hKn hKc
        (K.restrict (ker_orthogonal_invariant hKn)
          ((compactNormalNonzeroEigenspaceEquiv K hKn hKc).symm w))) μ :
            Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H) =
      (((U (K.restrict (ker_orthogonal_invariant hKn) (U.symm (V.symm w))) μ).val :
        ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) := rfl
  change (((compactNormalNonzeroEigenspaceEquiv K hKn hKc
    (K.restrict (ker_orthogonal_invariant hKn)
      ((compactNormalNonzeroEigenspaceEquiv K hKn hKc).symm w))) μ :
        Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H) =
      μ.val • ((w μ : Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H)
  rw [hleft, hcoord]
  have hV : (((V.symm w μ).val : ↥(LinearMap.ker (K : H →ₗ[ℂ] H))ᗮ) : H) =
      ((w μ : Module.End.eigenspace (K : Module.End ℂ H) μ.val) : H) := rfl
  rw [hV]
  exact Module.End.mem_eigenspace_iff.mp (w μ).property

/-- The nonzero eigenvalues of a compact normal operator on a complex Hilbert space tend to `0`
along the cofinite filter. -/
theorem tendsto_nonzeroEigenvalue_cofinite (K : H →L[ℂ] H)
    (hKn : IsStarNormal K) (hKc : IsCompactOperator K) :
    Filter.Tendsto (fun μ : NonzeroEigenvalue K ↦ μ.val) Filter.cofinite (𝓝 0) := by
  have hex : ∀ μ : NonzeroEigenvalue K, ∃ u : H, ‖u‖ = 1 ∧ K u = μ.val • u := by
    intro μ
    obtain ⟨v, hv⟩ := μ.property.2.exists_hasEigenvector
    have hKv : K v = μ.val • v := hv.apply_eq_smul
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, by rw [map_smul, hKv, smul_comm]⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.2)]
  choose u hu_norm hu_eig using hex
  have horth : Orthonormal ℂ u := ⟨hu_norm, fun μ₁ μ₂ hne ↦
    hKn.orthogonalFamily_eigenspaces (fun h ↦ hne (Subtype.ext h))
      ⟨u μ₁, Module.End.mem_eigenspace_iff.mpr (hu_eig μ₁)⟩
      ⟨u μ₂, Module.End.mem_eigenspace_iff.mpr (hu_eig μ₂)⟩⟩
  exact hKc.tendsto_cofinite_of_orthonormal horth hu_eig

end CompactNormalEigenspace

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 3)` exercising `Submodule.orthogonalSumThreeEquiv`
and `ContinuousLinearMap.blockOp3` for a diagonal operator with distinct eigenvalues `1, 2, 3`. -/
theorem exists_orthogonalSumThreeEquiv_blockOp3_witness :
    ∃ (H₀ H₁ H₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (_ : CompleteSpace H₀) (_ : CompleteSpace H₁) (_ : CompleteSpace H₂)
      (h01 : H₀.IsOrtho H₁) (h02 : H₀.IsOrtho H₂) (h12 : H₁.IsOrtho H₂)
      (htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤)
      (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      T ≠ 0 ∧
      (Submodule.orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop :
          EuclideanSpace ℂ (Fin 3) →L[ℂ] WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂))) ∘L T ∘L
        ((Submodule.orthogonalSumThreeEquiv H₀ H₁ H₂ h01 h02 h12 htop).symm :
          WithLp 2 (↥H₀ × WithLp 2 (↥H₁ × ↥H₂)) →L[ℂ] EuclideanSpace ℂ (Fin 3)) =
        blockOp3
          (ContinuousLinearMap.id ℂ ↥H₀) 0 0
          0 ((2 : ℂ) • ContinuousLinearMap.id ℂ ↥H₁) 0
          0 0 ((3 : ℂ) • ContinuousLinearMap.id ℂ ↥H₂) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ℂ ∙ b 0
  let H₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ℂ ∙ b 1
  let H₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ℂ ∙ b 2
  have horth {i j : Fin 3} (hij : i ≠ j) : (ℂ ∙ b i).IsOrtho (ℂ ∙ b j) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    exact b.orthonormal.2 hij
  have h01 : H₀.IsOrtho H₁ := horth (by decide)
  have h02 : H₀.IsOrtho H₂ := horth (by decide)
  have h12 : H₁.IsOrtho H₂ := horth (by decide)
  have htop : H₀ ⊔ H₁ ⊔ H₂ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x.ofLp 0 • b 0 + x.ofLp 1 • b 1 + x.ofLp 2 • b 2 := by
      ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    H₀.starProjection + (2 : ℂ) • H₁.starProjection + (3 : ℂ) • H₂.starProjection
  have hT0 : ∀ x ∈ H₀, T x = x := fun x hx ↦ by
    simp [T, Submodule.starProjection_eq_self_iff.mpr hx,
      (H₁.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h01 hx),
      (H₂.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h02 hx)]
  have hT1 : ∀ x ∈ H₁, T x = (2 : ℂ) • x := fun x hx ↦ by
    simp [T, Submodule.starProjection_eq_self_iff.mpr hx,
      (H₀.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h01.symm hx),
      (H₂.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h12 hx)]
  have hT2 : ∀ x ∈ H₂, T x = (3 : ℂ) • x := fun x hx ↦ by
    simp [T, Submodule.starProjection_eq_self_iff.mpr hx,
      (H₀.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h02.symm hx),
      (H₁.starProjection_apply_eq_zero_iff).mpr (Submodule.isOrtho_iff_le.mp h12.symm hx)]
  have hTne : T ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero 0 <| by
    simpa [hT0 (b 0) (Submodule.mem_span_singleton_self _)] using DFunLike.congr_fun h0 (b 0)
  refine ⟨H₀, H₁, H₂, inferInstance, inferInstance, inferInstance,
    h01, h02, h12, htop, T, hTne, ?_⟩
  rw [conj_orthogonalSumThreeEquiv_eq_blockOp3 T H₀ H₁ H₂ h01 h02 h12 htop, blockOp3_eq_iff]
  refine ⟨by ext u; simp [Submodule.adjoint_subtypeL, hT0 u u.property],
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h01
      fun x hx ↦ by rw [hT1 x hx]; exact Submodule.smul_mem _ _ hx,
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h02
      fun x hx ↦ by rw [hT2 x hx]; exact Submodule.smul_mem _ _ hx,
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h01.symm
      fun x hx ↦ by rw [hT0 x hx]; exact hx,
    by ext u; simp [Submodule.adjoint_subtypeL, hT1 u u.property],
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h12
      fun x hx ↦ by rw [hT2 x hx]; exact Submodule.smul_mem _ _ hx,
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h02.symm
      fun x hx ↦ by rw [hT0 x hx]; exact hx,
    subspaceBlock_eq_zero_of_mapsTo_of_isOrtho T h12.symm
      fun x hx ↦ by rw [hT1 x hx]; exact Submodule.smul_mem _ _ hx,
    by ext u; simp [Submodule.adjoint_subtypeL, hT2 u u.property]⟩

/-- Concrete infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2` exercising
`Submodule.hilbertSumEquiv` and `ContinuousLinearMap.conj_hilbertSumEquiv_eq_mapCLM` on the
coordinate-line decomposition. -/
theorem exists_hilbertSumEquiv_l2_witness :
    ∃ (M : ℕ → Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (_ : ∀ n, CompleteSpace (M n))
      (hM : OrthogonalFamily ℂ (fun n ↦ ↥(M n)) (fun n ↦ (M n).subtypeₗᵢ))
      (htot : (⨆ n, M n)ᗮ = ⊥)
      (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (hT : ∀ n, ∀ x ∈ M n, T x ∈ M n),
      T ≠ 0 ∧
      (Submodule.hilbertSumEquiv M hM htot :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun n ↦ ↥(M n)) 2) ∘L T ∘L
        ((Submodule.hilbertSumEquiv M hM htot).symm :
          lp (fun n ↦ ↥(M n)) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        lp.mapCLM 2 (fun n ↦ T.restrict (hT n)) (norm_nonneg T)
          (fun n ↦ T.opNorm_restrict_le (hT n)) := by
  let e (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  let M (n : ℕ) : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := ℂ ∙ e n
  have hM : OrthogonalFamily ℂ (fun n ↦ ↥(M n)) (fun n ↦ (M n).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    change (ℂ ∙ e i).IsOrtho (ℂ ∙ e j)
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    rw [lp.inner_single_left]
    simp [e, lp.single_apply, hij.symm]
  have htot : (⨆ n, M n)ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext n
    have h0 : ⟪e n, x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx (e n)
        (Submodule.mem_iSup_of_mem n (Submodule.mem_span_singleton_self _))
    simpa [e, lp.inner_single_left] using h0
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ContinuousLinearMap.id ℂ _
  have hT : ∀ n, ∀ x ∈ M n, T x ∈ M n := fun _ _ hx ↦ hx
  have hTne : T ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) (DFunLike.congr_fun h0 (e 0))
    simp [T, e] at h1
  exact ⟨M, fun _ ↦ inferInstance, hM, htot, T, hT, hTne,
    conj_hilbertSumEquiv_eq_mapCLM hM htot T hT⟩

end Witnesses

end ContinuousLinearMap
