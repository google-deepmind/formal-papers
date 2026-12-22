module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Composition

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Block-Partitioned Schatten Norms and Finite-Dimensional Riesz–Thorin Interpolation

Direct-sum singular value identities, finite-dimensional Riesz–Thorin complex interpolation
`(S^2, op) → S^p` (`2 ≤ p`), and Bhatia–Kittaneh norm-partition inequalities for Schatten `p`-norms
(`1 ≤ p < ∞`) on block matrices over `ℂ`.

## Main declarations

- **Block-diagonal singular values**: `Matrix.toEuclideanLin_fromBlocks_diag`,
  `Matrix.singularValues_toEuclideanLin_fromBlocks_{diag,offDiag,diag_conjTranspose,diag_comm}`,
  `TauCeti.UnitarilyInvariantSeminorm.map_fromBlocks_{diag_conjTranspose,offDiag,diag_comm}`,
  `TauCeti.UnitarilyInvariantSeminorm.map_fromBlocks_diag_le_of_kyFanSum_le`,
  `Matrix.schattenNorm_rpow_fromBlocks_diag`, `Matrix.schattenNorm_fromBlocks_{diag,diag_self}`,
  `Matrix.schattenNorm_fromBlocks_{diag_conjTranspose,offDiag}`,
  `Matrix.schattenNorm_rpow_blockDiagonal`, `Matrix.schattenNorm_two_sq_eq_sum_norm_sq`,
  `Matrix.l2_opNorm_blockDiagonal_le`.
- **Riesz–Thorin interpolation (`(S^2, op) → S^p`, `2 ≤ p`)**:
  `Matrix.schattenNorm_linearMap_le_interp_two_l2_opNorm`.
- **Bhatia–Kittaneh partitioned Schatten inequalities (Theorem 1.1)**:
  `Matrix.exists_dual_schattenNorm_one_trace_eq`,
  `Matrix.schattenNorm_rpow_block_{two_le,le_two,fin_two_le,fin_le_two}`,
  `Matrix.schattenNorm_rpow_fromBlocks_{two_le,le_two}`.
- **Sharpness and equality witnesses**:
  `Matrix.schattenNorm_rpow_fromBlocks_{diag_witness,allOnes_witness}`.

## References

* Jana Hamza, Hassan Issa, *Generalized Numerical Radius Inequalities for Schatten p-Norms*,
  arXiv:2204.02469 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Complex.HadamardThreeLines Filter InnerProductSpace
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Block-Diagonal Singular Value Identities -/

namespace Matrix

section BlockDiagonalSV

variable {𝕜 m₁ m₂ n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]

/-- Under `PiLp.sumPiLpEquivProdLpPiLp`, a block-diagonal matrix `fromBlocks A 0 0 B` induces the
`L²` orthogonal direct sum `(A.toEuclideanLin.prodMap B.toEuclideanLin).withLpMap 2`. -/
theorem toEuclideanLin_fromBlocks_diag [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A 0 0 B).toEuclideanLin =
      ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : m₁ ⊕ m₂ ↦ 𝕜)).symm :
          WithLp 2 (EuclideanSpace 𝕜 m₁ × EuclideanSpace 𝕜 m₂) →ₗ[𝕜]
            EuclideanSpace 𝕜 (m₁ ⊕ m₂)) ∘ₗ
        ((A.toEuclideanLin.prodMap B.toEuclideanLin).withLpMap 2) ∘ₗ
        ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : n₁ ⊕ n₂ ↦ 𝕜)) :
          EuclideanSpace 𝕜 (n₁ ⊕ n₂) →ₗ[𝕜]
            WithLp 2 (EuclideanSpace 𝕜 n₁ × EuclideanSpace 𝕜 n₂)) := by
  ext x i; cases i <;> simp [toLpLin_apply, fromBlocks_mulVec, WithLp.map, Function.comp_def]

/-- The singular values of `fromBlocks A 0 0 B` agree with those of the orthogonal direct sum
of the linear maps induced by `A` and `B`. -/
theorem singularValues_toEuclideanLin_fromBlocks_diag [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A 0 0 B).toEuclideanLin.singularValues =
      ((A.toEuclideanLin.prodMap B.toEuclideanLin).withLpMap 2).singularValues := by
  rw [toEuclideanLin_fromBlocks_diag, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Swapping off-diagonal blocks preserves singular values: `fromBlocks 0 A B 0` and
`fromBlocks A 0 0 B` have identical singular values for arbitrary rectangular blocks. -/
theorem singularValues_toEuclideanLin_fromBlocks_offDiag [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks 0 A B 0).toEuclideanLin.singularValues =
      (fromBlocks A 0 0 B).toEuclideanLin.singularValues := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.sumComm n₁ n₂)
  rw [← show (fromBlocks 0 A B 0).toEuclideanLin ∘ₗ (e : _ →ₗ[𝕜] _) =
      (fromBlocks A 0 0 B).toEuclideanLin from by
    ext x i; cases i <;> simp [e, toLpLin_apply, fromBlocks_mulVec, Function.comp_def],
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma singularValues_eq_of_ncard_pos_eq {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (S : E₁ →ₗ[𝕜] F₁) (T : E₂ →ₗ[𝕜] F₂)
    (h : ∀ s : ℝ, 0 < s → {i | S.singularValues i = s}.ncard = {i | T.singularValues i = s}.ncard) :
    S.singularValues = T.singularValues :=
  Finsupp.eq_of_antitone_of_ncard_eq S.singularValues_antitone T.singularValues_antitone h

/-- Replacing the second diagonal block by its conjugate transpose preserves all singular values:
`fromBlocks A 0 0 Aᴴ` and `fromBlocks A 0 0 A` have identical singular values. -/
theorem singularValues_toEuclideanLin_fromBlocks_diag_conjTranspose
    [DecidableEq m₁] [DecidableEq n₁] (A : Matrix m₁ n₁ 𝕜) :
    (fromBlocks A 0 0 Aᴴ).toEuclideanLin.singularValues =
      (fromBlocks A 0 0 A).toEuclideanLin.singularValues := by
  rw [singularValues_toEuclideanLin_fromBlocks_diag, singularValues_toEuclideanLin_fromBlocks_diag]
  refine singularValues_eq_of_ncard_pos_eq _ _ fun s _ ↦ ?_
  rw [LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap _ _,
    LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap _ _,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Commuting the two diagonal blocks of `fromBlocks A 0 0 B` preserves all singular values. -/
theorem singularValues_toEuclideanLin_fromBlocks_diag_comm [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (fromBlocks A 0 0 B).toEuclideanLin.singularValues =
      (fromBlocks B 0 0 A).toEuclideanLin.singularValues := by
  rw [singularValues_toEuclideanLin_fromBlocks_diag, singularValues_toEuclideanLin_fromBlocks_diag]
  refine singularValues_eq_of_ncard_pos_eq _ _ fun s _ ↦ ?_
  rw [LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap _ _,
    LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap _ _, add_comm]

end BlockDiagonalSV

end Matrix

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 m₁ m₂ n : Type*} [RCLike 𝕜] [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]

/-- Every unitarily invariant seminorm takes the same value at `fromBlocks A 0 0 Aᴴ` and at
`fromBlocks A 0 0 A` for a square matrix `A`. -/
theorem map_fromBlocks_diag_conjTranspose
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (n ⊕ n)) (EuclideanSpace 𝕜 (n ⊕ n)))
    (A : Matrix n n 𝕜) :
    N (Matrix.fromBlocks A 0 0 Aᴴ).toEuclideanLin = N (Matrix.fromBlocks A 0 0 A).toEuclideanLin :=
  N.map_eq_of_singularValues_eq
    (Matrix.singularValues_toEuclideanLin_fromBlocks_diag_conjTranspose A)

/-- Every unitarily invariant seminorm takes the same value at `fromBlocks 0 A B 0` and at
`fromBlocks A 0 0 B` for blocks with common column index type `n`. -/
theorem map_fromBlocks_offDiag
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (n ⊕ n)) (EuclideanSpace 𝕜 (m₁ ⊕ m₂)))
    (A : Matrix m₁ n 𝕜) (B : Matrix m₂ n 𝕜) :
    N (Matrix.fromBlocks 0 A B 0).toEuclideanLin = N (Matrix.fromBlocks A 0 0 B).toEuclideanLin :=
  N.map_eq_of_singularValues_eq (Matrix.singularValues_toEuclideanLin_fromBlocks_offDiag A B)

/-- Every unitarily invariant seminorm is symmetric under swapping the two diagonal blocks of
`fromBlocks A 0 0 B`. -/
theorem map_fromBlocks_diag_comm
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (n ⊕ n)) (EuclideanSpace 𝕜 (m₁ ⊕ m₁)))
    (A B : Matrix m₁ n 𝕜) :
    N (Matrix.fromBlocks A 0 0 B).toEuclideanLin = N (Matrix.fromBlocks B 0 0 A).toEuclideanLin :=
  N.map_eq_of_singularValues_eq (Matrix.singularValues_toEuclideanLin_fromBlocks_diag_comm A B)

/-- Blockwise Ky Fan domination implies comparison for any unitarily invariant seminorm on
`fromBlocks · 0 0 ·`. -/
theorem map_fromBlocks_diag_le_of_kyFanSum_le {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 (n₁ ⊕ n₂)) (EuclideanSpace 𝕜 (m₁ ⊕ m₂)))
    {A C : Matrix m₁ n₁ 𝕜} {B D : Matrix m₂ n₂ 𝕜}
    (hA : ∀ k, A.toEuclideanLin.kyFanSum k ≤ C.toEuclideanLin.kyFanSum k)
    (hB : ∀ k, B.toEuclideanLin.kyFanSum k ≤ D.toEuclideanLin.kyFanSum k) :
    N (Matrix.fromBlocks A 0 0 B).toEuclideanLin ≤
      N (Matrix.fromBlocks C 0 0 D).toEuclideanLin := by
  let N' := arrowCongr (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : n₁ ⊕ n₂ ↦ 𝕜))
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : m₁ ⊕ m₂ ↦ 𝕜)) N
  simpa only [N', arrowCongr_apply, ← Matrix.toEuclideanLin_fromBlocks_diag] using
    N'.map_prodMap_withLpMap_le hA hB

end TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

section BlockSchattenIdentities

variable {𝕜 m n o : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma schattenNorm_rpow_eq_sum_singularValues {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] {p : ℝ} (hp : 0 < p) (X : Matrix a b 𝕜) :
    schattenNorm p X ^ p =
      ∑ i : Fin (Fintype.card b), (X.toEuclideanLin.singularValues i) ^ p := by
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card b), (X.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (X.toEuclideanLin.singularValues_nonneg i) p
  rw [schattenNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma sum_fin_rpow_singularValues_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {p : ℝ} (hp : 0 < p) (X : Matrix a b 𝕜) :
    ∑ k : Fin (Fintype.card b), (X.toEuclideanLin.singularValues k) ^ p =
      X.toEuclideanLin.singularValues.sum fun _ s ↦ s ^ p := by
  rw [← X.toEuclideanLin.sum_fin_singularValues (fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun _ ↦ by simp

private lemma pos_of_mem_sv_image {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {A : Matrix a b 𝕜} {s : ℝ}
    (hs : s ∈ A.toEuclideanLin.singularValues.support.image A.toEuclideanLin.singularValues) :
    0 < s :=
  let ⟨i, hi, eq⟩ := Finset.mem_image.mp hs
  eq ▸ lt_of_le_of_ne (A.toEuclideanLin.singularValues_nonneg i)
    (Ne.symm (Finsupp.mem_support_iff.mp hi))

private lemma schattenNorm_rpow_eq_sum_ncard {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {p : ℝ} (hp : 0 < p) (A : Matrix a b 𝕜) (V : Finset ℝ)
    (hsub : A.toEuclideanLin.singularValues.support.image A.toEuclideanLin.singularValues ⊆ V) :
    schattenNorm p A ^ p =
      ∑ s ∈ V, ({i | A.toEuclideanLin.singularValues i = s}.ncard : ℝ) * s ^ p := by
  let sv := A.toEuclideanLin.singularValues
  rw [schattenNorm_rpow_eq_sum_singularValues hp, sum_fin_rpow_singularValues_eq hp, Finsupp.sum,
    ← Finset.sum_fiberwise_of_maps_to fun i hi ↦ hsub (Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul, show ({i ∈ sv.support | sv i = s} : Finset ℕ).card = {i | sv i = s}.ncard from by
    by_cases hs0 : s = 0
    · subst hs0; rw [show {i ∈ sv.support | sv i = 0} = ∅ by ext i; simp [Finsupp.mem_support_iff],
        Finset.card_empty]
      exact (Set.infinite_iff_exists_gt.mpr fun N ↦ ⟨max N (Fintype.card b) + 1,
        A.toEuclideanLin.singularValues_of_finrank_le (by rw [finrank_euclideanSpace]; omega),
        by omega⟩).ncard.symm
    · rw [← Set.ncard_coe_finset]; congr 1; ext i
      simp only [Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs0, h⟩⟩]

/-- For `p > 0`, the `p`-th power of the Schatten `p`-quasinorm splits additively on
block-diagonal matrices `fromBlocks A 0 0 B`. -/
theorem schattenNorm_rpow_fromBlocks_diag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    schattenNorm p (fromBlocks A 0 0 B) ^ p = schattenNorm p A ^ p + schattenNorm p B ^ p := by
  let M := fromBlocks A 0 0 B; let svM := M.toEuclideanLin.singularValues
  let svA := A.toEuclideanLin.singularValues; let svB := B.toEuclideanLin.singularValues
  let V := svM.support.image svM ∪ svA.support.image svA ∪ svB.support.image svB
  rw [schattenNorm_rpow_eq_sum_ncard hp M V (Finset.subset_union_left.trans
      Finset.subset_union_left), schattenNorm_rpow_eq_sum_ncard hp A V
      (Finset.subset_union_right.trans Finset.subset_union_left),
    schattenNorm_rpow_eq_sum_ncard hp B V Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hnc := LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap (s := s)
    A.toEuclideanLin B.toEuclideanLin
  rw [← singularValues_toEuclideanLin_fromBlocks_diag A B] at hnc
  change ({i | svM i = s}.ncard : ℝ) * s ^ p =
    ({i | svA i = s}.ncard : ℝ) * s ^ p + ({i | svB i = s}.ncard : ℝ) * s ^ p
  rw [hnc, Nat.cast_add, add_mul]

/-- Exact Schatten `p`-quasinorm formula for `fromBlocks A 0 0 B` (`p > 0`). -/
theorem schattenNorm_fromBlocks_diag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    schattenNorm p (fromBlocks A 0 0 B) =
      (schattenNorm p A ^ p + schattenNorm p B ^ p) ^ (1 / p) := by
  rw [← schattenNorm_rpow_fromBlocks_diag hp A B, ← Real.rpow_mul (schattenNorm_nonneg p _),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Exact Schatten `p`-quasinorm of a doubled diagonal block `fromBlocks A 0 0 A` (`p > 0`). -/
theorem schattenNorm_fromBlocks_diag_self {m₁ n₁ : Type*} [Fintype m₁] [Fintype n₁]
    [DecidableEq n₁] {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ 𝕜) :
    schattenNorm p (fromBlocks A 0 0 A) = (2 : ℝ) ^ (1 / p) * schattenNorm p A := by
  rw [schattenNorm_fromBlocks_diag hp A A, ← two_mul,
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg (schattenNorm_nonneg p A) p),
    ← Real.rpow_mul (schattenNorm_nonneg p A), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Schatten `p`-quasinorm invariance under conjugate-transposing the second block of
`fromBlocks A 0 0 A` (`p > 0`). -/
theorem schattenNorm_fromBlocks_diag_conjTranspose {m₁ n₁ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ 𝕜) :
    schattenNorm p (fromBlocks A 0 0 Aᴴ) = schattenNorm p (fromBlocks A 0 0 A) := by
  rw [schattenNorm_fromBlocks_diag hp A Aᴴ, schattenNorm_fromBlocks_diag hp A A,
    schattenNorm_conjTranspose hp A]

/-- Schatten `p`-quasinorm invariance under moving blocks to off-diagonal positions. -/
theorem schattenNorm_fromBlocks_offDiag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (p : ℝ) (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    schattenNorm p (fromBlocks 0 A B 0) = schattenNorm p (fromBlocks A 0 0 B) := by
  rw [schattenNorm_def, schattenNorm_def]; congr 1
  refine Fintype.sum_equiv (finCongr (by simp [Fintype.card_sum, add_comm])) _ _ fun _ ↦ ?_
  rw [singularValues_toEuclideanLin_fromBlocks_offDiag]; simp

private lemma ncard_singularValues_blockDiagonal [Fintype o] [DecidableEq o]
    (B : o → Matrix m n 𝕜) {s : ℝ} (hs : 0 < s) :
    {i | (blockDiagonal B).toEuclideanLin.singularValues i = s}.ncard =
      ∑ k : o, {i | (B k).toEuclideanLin.singularValues i = s}.ncard := by
  classical
  let T := (blockDiagonal B).toEuclideanLin; let μ : 𝕜 := ((s ^ 2 : ℝ) : 𝕜)
  rw [LinearMap.ncard_ofPred_singularValues_eq T hs]
  have hmul : LinearMap.adjoint T ∘ₗ T = (blockDiagonal fun k ↦ (B k)ᴴ * B k).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; ext x i
    simp [T, toLpLin_apply, blockDiagonal_conjTranspose, blockDiagonal_mul]
  have hmem (x : EuclideanSpace 𝕜 (n × o)) :
      x ∈ Module.End.eigenspace (LinearMap.adjoint T ∘ₗ T) μ ↔
        ∀ k : o, WithLp.toLp 2 (fun b ↦ x (b, k)) ∈
          Module.End.eigenspace (LinearMap.adjoint (B k).toEuclideanLin ∘ₗ (B k).toEuclideanLin)
            μ := by
    simp only [Module.End.mem_eigenspace_iff, hmul]
    simp_rw [show ∀ k : o, LinearMap.adjoint (B k).toEuclideanLin ∘ₗ (B k).toEuclideanLin =
        ((B k)ᴴ * B k).toEuclideanLin from fun k ↦ by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]; simp only [toEuclideanLin, toLpLin_mul_same]]
    constructor
    · intro hx k; ext b
      simpa [toLpLin_apply, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type,
        ← blockDiagonal_mul] using congrArg (fun v : EuclideanSpace 𝕜 (n × o) ↦ v (b, k)) hx
    · intro hk; ext ⟨b, k⟩
      simpa [toLpLin_apply, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type,
        ← blockDiagonal_mul] using congrArg (fun v : EuclideanSpace 𝕜 n ↦ v b) (hk k)
  let e : Module.End.eigenspace (LinearMap.adjoint T ∘ₗ T) μ ≃ₗ[𝕜]
      Π k : o, Module.End.eigenspace
        (LinearMap.adjoint (B k).toEuclideanLin ∘ₗ (B k).toEuclideanLin) μ :=
    { toFun := fun x k ↦ ⟨WithLp.toLp 2 (fun b ↦ x.val (b, k)), (hmem x.val).mp x.property k⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 (fun bk ↦ (y bk.2).val bk.1), (hmem _).mpr fun k ↦
          (y k).property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (PiLp.ext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext (PiLp.ext fun _ ↦ rfl) }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ (LinearMap.ncard_ofPred_singularValues_eq _ hs).symm

/-- For `p > 0`, the `p`-th power of the Schatten `p`-quasinorm of a general block-diagonal matrix
`Matrix.blockDiagonal B` equals the sum of the `p`-th powers of the blocks `B k`. -/
theorem schattenNorm_rpow_blockDiagonal [Fintype o] [DecidableEq o] {p : ℝ} (hp : 0 < p)
    (B : o → Matrix m n 𝕜) :
    schattenNorm p (blockDiagonal B) ^ p = ∑ k : o, schattenNorm p (B k) ^ p := by
  let M := blockDiagonal B; let svM := M.toEuclideanLin.singularValues
  let V : Finset ℝ := svM.support.image svM ∪ Finset.biUnion Finset.univ fun k : o ↦
    (B k).toEuclideanLin.singularValues.support.image (B k).toEuclideanLin.singularValues
  have hsubB (k : o) : (B k).toEuclideanLin.singularValues.support.image
      (B k).toEuclideanLin.singularValues ⊆ V := Finset.subset_union_right.trans'
    (Finset.subset_biUnion_of_mem (fun j : o ↦ (B j).toEuclideanLin.singularValues.support.image
      (B j).toEuclideanLin.singularValues) (Finset.mem_univ k))
  rw [schattenNorm_rpow_eq_sum_ncard hp M V Finset.subset_union_left]
  simp_rw [fun k ↦ schattenNorm_rpow_eq_sum_ncard hp (B k) V (hsubB k)]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs ↦ ?_; have hspos : 0 < s := by
    rcases Finset.mem_union.mp hs with hsM | hsB
    · exact pos_of_mem_sv_image hsM
    · obtain ⟨_, _, hsk⟩ := Finset.mem_biUnion.mp hsB; exact pos_of_mem_sv_image hsk
  rw [ncard_singularValues_blockDiagonal B hspos, Nat.cast_sum, Finset.sum_mul]

/-- The squared Hilbert–Schmidt (`Schatten 2`) norm equals the sum of squared entry norms. -/
theorem schattenNorm_two_sq_eq_sum_norm_sq (A : Matrix m n 𝕜) :
    schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum, ← starRingEnd_apply]
  simp_rw [fun (j : n) (i : m) ↦ show RCLike.re (starRingEnd 𝕜 (A i j) * A i j) = ‖A i j‖ ^ 2 by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]]
  exact Finset.sum_comm

/-- Uniform operator-norm bound for a block-diagonal matrix: if `‖B k‖ ≤ C` for all `k` with
`0 ≤ C`, then `‖blockDiagonal B‖ ≤ C`. -/
theorem l2_opNorm_blockDiagonal_le [Fintype o] [DecidableEq o] (B : o → Matrix m n 𝕜) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) : ‖blockDiagonal B‖ ≤ C := by
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let xk : o → EuclideanSpace 𝕜 n := fun k ↦ WithLp.toLp 2 fun b ↦ x (b, k)
  calc ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap) (blockDiagonal B)) x‖ ^ 2
      = ∑ k : o, ‖(B k).toEuclideanLin (xk k)‖ ^ 2 := by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.trans_apply,
          PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          simp only [toLpLin_apply, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type,
            xk]
          rw [Finset.sum_comm, Finset.sum_eq_single (M := 𝕜) k
            (fun k' _ hk' ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hk'.symm])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
    _ ≤ ∑ k : o, C ^ 2 * ‖xk k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (((B k).l2_opNorm_mulVec (xk k)).trans
          (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))) 2).trans_eq (mul_pow C _ 2)
    _ = (C * ‖x‖) ^ 2 := by
        rw [← Finset.mul_sum, show ∑ k : o, ‖xk k‖ ^ 2 = ‖x‖ ^ 2 by
          simp only [xk, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; exact Finset.sum_comm,
          mul_pow]

end BlockSchattenIdentities

/-! ### 2. Finite-Dimensional Riesz–Thorin Interpolation `(S^2, op) → S^p` (`2 ≤ p`) -/

section RieszThorin

private def rankOneMat {a b : Type*} (u : EuclideanSpace ℂ a) (v : EuclideanSpace ℂ b) :
    Matrix a b ℂ := Matrix.of fun i j ↦ u i * star (v j)

private lemma toEuclideanLin_rankOneMat {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (u : EuclideanSpace ℂ a) (v : EuclideanSpace ℂ b) :
    (rankOneMat u v).toEuclideanLin = (InnerProductSpace.rankOne ℂ u v).toLinearMap := by
  ext x i; simp only [rankOneMat, toLpLin_apply, mulVec, dotProduct, Matrix.of_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma conjTranspose_rankOneMat {a b : Type*} (u : EuclideanSpace ℂ a)
    (v : EuclideanSpace ℂ b) : (rankOneMat u v)ᴴ = rankOneMat v u := by
  ext i j; simp [rankOneMat, mul_comm]

private lemma rankOneMat_mul_rankOneMat {a b c : Type*} [Fintype b]
    (x : EuclideanSpace ℂ a) (y z : EuclideanSpace ℂ b) (w : EuclideanSpace ℂ c) :
    rankOneMat x y * rankOneMat z w = ⟪y, z⟫_ℂ • rankOneMat x w := by
  ext i j; simp only [rankOneMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def]; ring

private lemma trace_rankOneMat_mul {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (v : EuclideanSpace ℂ b) (w : EuclideanSpace ℂ a) (M : Matrix a b ℂ) :
    (rankOneMat v w * M).trace = ⟪w, M.toEuclideanLin v⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMat, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def]; ring

private lemma trace_rankOneMat_mul_svd {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {w : Fin r → EuclideanSpace ℂ m} {v : Fin r → EuclideanSpace ℂ n}
    (hw : Orthonormal ℂ w) (hv : Orthonormal ℂ v) (c : Fin r → ℂ) (l : Fin r) :
    (rankOneMat (v l) (w l) * ∑ j : Fin r, c j • rankOneMat (w j) (v j)).trace = c l := by
  classical
  rw [trace_rankOneMat_mul, map_sum, LinearMap.sum_apply, inner_sum]
  exact (Finset.sum_eq_single l (fun j _ hj ↦ by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneMat, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.mp hv, orthonormal_iff_ite.mp hw]; simp [hj]) (by simp)).trans <| by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_rankOneMat, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
      orthonormal_iff_ite.mp hv, orthonormal_iff_ite.mp hw]; simp

private lemma schattenNorm_two_sq_sum_rankOneMat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {r : ℕ} {w : Fin r → EuclideanSpace ℂ m} {v : Fin r → EuclideanSpace ℂ n}
    (hw : Orthonormal ℂ w) (hv : Orthonormal ℂ v) (s : Finset (Fin r)) (c : Fin r → ℂ) :
    schattenNorm 2 (∑ k ∈ s, c k • rankOneMat (w k) (v k)) ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let A : Matrix m n ℂ := ∑ k ∈ s, c k • rankOneMat (w k) (v k)
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have hprod : Aᴴ * A = ∑ k ∈ s, ∑ l ∈ s,
      (star (c k) * c l * ⟪w k, w l⟫_ℂ) • rankOneMat (v k) (v l) := by
    rw [show Aᴴ = ∑ k ∈ s, star (c k) • rankOneMat (v k) (w k) by
        simp [A, conjTranspose_sum, conjTranspose_smul, conjTranspose_rankOneMat],
      Matrix.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, rankOneMat_mul_rankOneMat, smul_smul, smul_smul,
      mul_assoc]
  rw [show (Aᴴ * A).trace = ∑ k ∈ s, ((‖c k‖ ^ 2 : ℝ) : ℂ) from by
    rw [hprod, trace_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [trace_sum, Finset.sum_eq_single k (fun l _ hlk ↦ by
      simp [orthonormal_iff_ite.mp hw k l, Ne.symm hlk]) (fun hk' ↦ absurd hk hk'),
      trace_smul, smul_eq_mul, orthonormal_iff_ite.mp hw k k, ite_eq_left rfl, mul_one,
      show (rankOneMat (v k) (v k)).trace = ⟪v k, v k⟫_ℂ by
        simp only [Matrix.trace, Matrix.diag_apply, rankOneMat, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, Complex.star_def],
      orthonormal_iff_ite.mp hv k k, ite_eq_left rfl, mul_one, Complex.star_def, Complex.conj_mul']
    norm_cast, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

private lemma l2_opNorm_sum_rankOneMat_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {r : ℕ} {w : Fin r → EuclideanSpace ℂ m} {v : Fin r → EuclideanSpace ℂ n}
    (hw : Orthonormal ℂ w) (hv : Orthonormal ℂ v) (s : Finset (Fin r)) {c : Fin r → ℂ}
    (hc : ∀ k ∈ s, ‖c k‖ ≤ 1) : ‖∑ k ∈ s, c k • rankOneMat (w k) (v k)‖ ≤ 1 := by
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let A : Matrix m n ℂ := ∑ k ∈ s, c k • rankOneMat (w k) (v k)
  have hnorm_sq : ‖A.toEuclideanLin x‖ ^ 2 = ∑ k ∈ s, ‖c k * ⟪v k, x⟫_ℂ‖ ^ 2 := by
    have hc_eq : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℂ =
        ∑ k ∈ s, ((‖c k * ⟪v k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [show A.toEuclideanLin x = ∑ k ∈ s, (c k * ⟪v k, x⟫_ℂ) • w k by
        simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          toEuclideanLin_rankOneMat, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
          smul_smul]]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hw, mul_ite, mul_one, mul_zero, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_eq_single k (fun _ _ hl ↦ ite_eq_right (Ne.symm hl)) (fun hk' ↦ absurd hk hk'),
        ite_eq_left rfl, mul_comm, Complex.conj_mul']; push_cast; rfl
    rw [inner_self_eq_norm_sq_to_K] at hc_eq; exact Complex.ofReal_injective
      (by simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hc_eq)
  calc ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2
      = ∑ k ∈ s, ‖c k‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 := by simpa [norm_mul, mul_pow] using hnorm_sq
    _ ≤ ∑ k ∈ s, 1 * ‖⟪v k, x⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hc k hk) 2)
          (sq_nonneg _)
    _ ≤ (1 * ‖x‖) ^ 2 := by simpa only [one_mul] using hv.sum_inner_products_le x (s := s)

private lemma schattenNorm_one_rankOneMat_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {u : EuclideanSpace ℂ m} {v : EuclideanSpace ℂ n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    schattenNorm 1 (rankOneMat u v) ≤ 1 := by
  let R := rankOneMat u v
  have hrank : Module.finrank ℂ (LinearMap.range R.toEuclideanLin) ≤ 1 :=
    (Submodule.finrank_mono (show LinearMap.range R.toEuclideanLin ≤ Submodule.span ℂ {u} from by
      rintro y ⟨x, rfl⟩
      rw [toEuclideanLin_rankOneMat, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))).trans
      ((finrank_span_le_card ({u} : Set _)).trans (by simp))
  rw [schattenNorm_one]; rcases isEmpty_or_nonempty n with hn | hn; · simp
  rw [Finset.sum_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)) (fun i _ hi ↦
    R.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr
      (hrank.trans (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)))) (by simp)]
  exact R.toEuclideanLin.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ by
    rw [toEuclideanLin_rankOneMat, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      norm_smul, one_mul]
    exact (mul_le_mul (norm_inner_le_norm v x) hu (norm_nonneg u) (by positivity)).trans
      (by nlinarith [norm_nonneg x])) 0

private lemma schattenNorm_one_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    schattenNorm 1 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, schattenNorm 1 (f k) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (schattenNorm_add_le le_rfl _ _).trans (add_le_add le_rfl ih)

private lemma exists_svd_rankOne_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (X : Matrix m n ℂ) :
    ∃ (r : ℕ) (v : Fin r → EuclideanSpace ℂ n) (w : Fin r → EuclideanSpace ℂ m) (s : Fin r → ℝ),
      Orthonormal ℂ v ∧ Orthonormal ℂ w ∧ (∀ k, 0 ≤ s k) ∧
        X = ∑ k : Fin r, (s k : ℂ) • rankOneMat (w k) (v k) ∧
        ∑ k : Fin r, s k ^ p = schattenNorm p X ^ p := by
  obtain ⟨v, w, hv, hw, hX_svd⟩ :=
    X.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let r := min (Fintype.card n) (Fintype.card m)
  let e : Fin r ≃ Fin (min (Module.finrank ℂ (EuclideanSpace ℂ n))
      (Module.finrank ℂ (EuclideanSpace ℂ m))) := finCongr (by simp [r])
  refine ⟨r, v ∘ e, w ∘ e, fun k ↦ X.toEuclideanLin.singularValues k,
    hv.comp e e.injective, hw.comp e e.injective,
    fun _ ↦ X.toEuclideanLin.singularValues_nonneg _, ?_, ?_⟩
  · apply toEuclideanLin.injective; nth_rw 1 [hX_svd]; rw [map_sum]
    simp_rw [map_smul, toEuclideanLin_rankOneMat]
    exact (Fintype.sum_equiv e _ _ fun k ↦ by simp [e]).symm
  · rw [schattenNorm_rpow_eq_sum_singularValues hp X]
    have hr : Module.finrank ℂ (LinearMap.range X.toEuclideanLin) ≤ r := le_min
      ((finrank_euclideanSpace (𝕜 := ℂ) (ι := n)) ▸ X.toEuclideanLin.finrank_range_le)
      ((finrank_euclideanSpace (𝕜 := ℂ) (ι := m)) ▸ Submodule.finrank_le _)
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (X.toEuclideanLin.singularValues i) ^ p) r,
      ← Finsupp.sum_of_support_subset X.toEuclideanLin.singularValues
        (X.toEuclideanLin.support_singularValues ▸ Finset.range_subset_range.mpr hr)
        (fun _ s ↦ s ^ p) fun _ _ ↦ Real.zero_rpow hp.ne', ← sum_fin_rpow_singularValues_eq hp X]

private lemma filter_pos_div_rpow_sum_eq_one {r : ℕ} {s : Fin r → ℝ} {S p : ℝ} (hp : 0 < p)
    (hS : 0 < S) (hs : ∀ k, 0 ≤ s k) (hsum : ∑ k : Fin r, s k ^ p = S ^ p) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < s k), (s k / S) ^ p = 1 := by
  rw [← show ∑ k : Fin r, (s k / S) ^ p = 1 by
    simp_rw [fun k ↦ Real.div_rpow (hs k) hS.le p, ← Finset.sum_div, hsum]
    exact div_self (Real.rpow_pos_of_pos hS p).ne']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp [le_antisymm (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hs k),
    Real.zero_rpow hp.ne']

private def rieszCoeff (a r : ℝ) (w : ℂ) : ℂ := Complex.exp ((Real.log a : ℂ) * (r : ℂ) * w / 2)

private lemma norm_rieszCoeff {a r : ℝ} (ha : 0 < a) (w : ℂ) :
    ‖rieszCoeff a r w‖ = a ^ (r * w.re / 2) := by
  rw [rieszCoeff, Complex.norm_exp,
    show ((Real.log a : ℂ) * (r : ℂ) * w / 2).re = Real.log a * (r * w.re / 2) by
      simp [mul_assoc, Complex.mul_re]; ring, Real.rpow_def_of_pos ha]

private lemma rpow_le_max_one_of_nonneg_le {a u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (huv : u ≤ v) :
    a ^ u ≤ max 1 (a ^ v) := by
  rcases le_or_gt 1 a with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 huv).trans (le_max_right _ _)
  · exact (Real.rpow_le_one ha.le h1.le hu).trans (le_max_left _ _)

private lemma rieszThorin_bounds {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (Φ : Matrix m₁ n₁ ℂ →ₗ[ℂ] Matrix m₂ n₂ ℂ) {M₂ M_inf S_X S_Z p : ℝ} (hM_inf : 0 ≤ M_inf)
    (h₂ : ∀ X : Matrix m₁ n₁ ℂ, schattenNorm 2 (Φ X) ≤ M₂ * schattenNorm 2 X)
    (h_inf : ∀ X : Matrix m₁ n₁ ℂ, ‖Φ X‖ ≤ M_inf * ‖X‖) (hS_X : 0 < S_X) (hS_Z : 0 < S_Z)
    {r₁ r₂ : ℕ} {w₁ : Fin r₁ → EuclideanSpace ℂ m₁} {v₁ : Fin r₁ → EuclideanSpace ℂ n₁}
    {w₂ : Fin r₂ → EuclideanSpace ℂ m₂} {v₂ : Fin r₂ → EuclideanSpace ℂ n₂}
    (hw₁ : Orthonormal ℂ w₁) (hv₁ : Orthonormal ℂ v₁)
    (hw₂ : Orthonormal ℂ w₂) (hv₂ : Orthonormal ℂ v₂) {s : Fin r₁ → ℝ} {t : Fin r₂ → ℝ}
    {Kpos : Finset (Fin r₁)} {Lpos : Finset (Fin r₂)}
    (hK : ∀ k ∈ Kpos, 0 < s k) (hL : ∀ l ∈ Lpos, 0 < t l)
    (hs_sum : ∑ k ∈ Kpos, (s k / S_X) ^ p = 1) (ht_sum : ∑ l ∈ Lpos, (t l / S_Z) ^ p = 1) :
    (∀ z : ℂ, z.re = 0 →
      ‖((∑ l ∈ Lpos, rieszCoeff (t l / S_Z) p (1 + z) • rankOneMat (v₂ l) (w₂ l)) *
          Φ (∑ k ∈ Kpos, rieszCoeff (s k / S_X) p (1 - z) •
            rankOneMat (w₁ k) (v₁ k))).trace‖ ≤ M₂) ∧
    (∀ z : ℂ, z.re = 1 →
      ‖((∑ l ∈ Lpos, rieszCoeff (t l / S_Z) p (1 + z) • rankOneMat (v₂ l) (w₂ l)) *
          Φ (∑ k ∈ Kpos, rieszCoeff (s k / S_X) p (1 - z) •
            rankOneMat (w₁ k) (v₁ k))).trace‖ ≤ M_inf) := by
  classical
  let Xz (z : ℂ) := ∑ k ∈ Kpos, rieszCoeff (s k / S_X) p (1 - z) • rankOneMat (w₁ k) (v₁ k)
  let Wz (z : ℂ) := ∑ l ∈ Lpos, rieszCoeff (t l / S_Z) p (1 + z) • rankOneMat (v₂ l) (w₂ l)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hX2 : schattenNorm 2 (Xz z) = 1 :=
      (sq_eq_sq₀ (schattenNorm_nonneg 2 _) zero_le_one).mp <| by
        rw [schattenNorm_two_sq_sum_rankOneMat hw₁ hv₁ Kpos _, one_pow, ← hs_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hspos := div_pos (hK k hk) hS_X
          rw [norm_rieszCoeff hspos (1 - z), Complex.sub_re, Complex.one_re, hz, sub_zero,
            mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hspos.le]; norm_num
    have hW2 : schattenNorm 2 (Wz z) = 1 :=
      (sq_eq_sq₀ (schattenNorm_nonneg 2 _) zero_le_one).mp <| by
        rw [schattenNorm_two_sq_sum_rankOneMat hv₂ hw₂ Lpos _, one_pow, ← ht_sum]
        exact Finset.sum_congr rfl fun l hl ↦ by
          have htpos := div_pos (hL l hl) hS_Z
          rw [norm_rieszCoeff htpos (1 + z), Complex.add_re, Complex.one_re, hz, add_zero,
            mul_one, ← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
    exact (norm_trace_le_schattenNorm_one _).trans <|
      (schattenNorm_mul_le (p := 2) (q := 2) (r := 1) (by norm_num) (by norm_num)
        zero_lt_one (by norm_num) (Wz z) (Φ (Xz z))).trans <|
        by rw [hW2, one_mul]; exact (h₂ (Xz z)).trans_eq (by rw [hX2, mul_one])
  · have hXinf : ‖Xz z‖ ≤ 1 := l2_opNorm_sum_rankOneMat_le hw₁ hv₁ Kpos fun k hk ↦ by
      rw [norm_rieszCoeff (div_pos (hK k hk) hS_X) (1 - z), Complex.sub_re, Complex.one_re,
        hz, sub_self, mul_zero, zero_div, Real.rpow_zero]
    have hW1 : schattenNorm 1 (Wz z) ≤ 1 := (schattenNorm_one_sum_le Lpos _).trans <| by
      refine le_trans (Finset.sum_le_sum fun l hl ↦ ?_) ht_sum.le
      rw [schattenNorm_smul zero_lt_one, norm_rieszCoeff (div_pos (hL l hl) hS_Z) (1 + z),
        Complex.add_re, Complex.one_re, hz, show p * (1 + 1) / 2 = p by ring]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (div_pos (hL l hl) hS_Z).le p)
        (schattenNorm_one_rankOneMat_le (hv₂.1 l).le (hw₂.1 l).le)
    exact (norm_trace_le_schattenNorm_one _).trans <| (schattenNorm_mul_le_mul_l2_opNorm zero_lt_one
      _ _).trans <| (mul_le_mul hW1 ((h_inf (Xz z)).trans (mul_le_of_le_one_right hM_inf hXinf))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul M_inf)

/-- **Finite-dimensional Riesz–Thorin complex interpolation `(S^2, op) → S^p` (`2 ≤ p`).**
If a `ℂ`-linear map `Φ : Matrix m₁ n₁ ℂ →ₗ[ℂ] Matrix m₂ n₂ ℂ` satisfies `‖Φ X‖_2 ≤ M₂ * ‖X‖_2`
and `‖Φ X‖ ≤ M_inf * ‖X‖`, then for every `p ≥ 2`,
`‖Φ X‖_p ≤ M₂ ^ (2 / p) * M_inf ^ (1 - 2 / p) * ‖X‖_p`. -/
theorem schattenNorm_linearMap_le_interp_two_l2_opNorm
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (Φ : Matrix m₁ n₁ ℂ →ₗ[ℂ] Matrix m₂ n₂ ℂ)
    {M₂ M_inf : ℝ} (hM₂ : 0 ≤ M₂) (hM_inf : 0 ≤ M_inf)
    (h₂ : ∀ X : Matrix m₁ n₁ ℂ, schattenNorm 2 (Φ X) ≤ M₂ * schattenNorm 2 X)
    (h_inf : ∀ X : Matrix m₁ n₁ ℂ, ‖Φ X‖ ≤ M_inf * ‖X‖) {p : ℝ} (hp : 2 ≤ p) (X : Matrix m₁ n₁ ℂ) :
    schattenNorm p (Φ X) ≤ M₂ ^ (2 / p) * M_inf ^ (1 - 2 / p) * schattenNorm p X := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt; · simpa using h₂ X
  rcases eq_or_ne X 0 with rfl | hX; · simp [hp0]
  set Z := Φ X; rcases eq_or_ne Z 0 with hZ | hZ
  · rw [hZ, schattenNorm_zero hp0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂ _) (Real.rpow_nonneg hM_inf _))
      (schattenNorm_nonneg p X)
  set S_X := schattenNorm p X; set S_Z := schattenNorm p Z; have hS_X : 0 < S_X :=
    lt_of_le_of_ne (schattenNorm_nonneg p X) (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hX))
  have hS_Z : 0 < S_Z :=
    lt_of_le_of_ne (schattenNorm_nonneg p Z) (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hZ))
  obtain ⟨r₁, v₁', w₁', s, hv₁', hw₁', hs_nn, hX_mat, hX_sum⟩ := exists_svd_rankOne_sum hp0 X
  obtain ⟨r₂, v₂', w₂', t, hv₂', hw₂', ht_nn, hZ_mat, hZ_sum⟩ := exists_svd_rankOne_sum hp0 Z
  let Kpos := Finset.univ.filter fun k : Fin r₁ ↦ 0 < s k
  let Lpos := Finset.univ.filter fun l : Fin r₂ ↦ 0 < t l
  have hK : ∀ k ∈ Kpos, 0 < s k := fun _ hk ↦ (Finset.mem_filter.mp hk).2
  have hL : ∀ l ∈ Lpos, 0 < t l := fun _ hl ↦ (Finset.mem_filter.mp hl).2
  have hs_sum := filter_pos_div_rpow_sum_eq_one hp0 hS_X hs_nn hX_sum
  have ht_sum := filter_pos_div_rpow_sum_eq_one hp0 hS_Z ht_nn hZ_sum
  let Xfam (z : ℂ) := ∑ k ∈ Kpos, rieszCoeff (s k / S_X) p (1 - z) • rankOneMat (w₁' k) (v₁' k)
  let Wfam (z : ℂ) := ∑ l ∈ Lpos, rieszCoeff (t l / S_Z) p (1 + z) • rankOneMat (v₂' l) (w₂' l)
  let f (z : ℂ) : ℂ := (Wfam z * Φ (Xfam z)).trace
  have hf_expand (z : ℂ) : f z = ∑ l ∈ Lpos, ∑ k ∈ Kpos,
      (rieszCoeff (t l / S_Z) p (1 + z) * rieszCoeff (s k / S_X) p (1 - z)) *
        (rankOneMat (v₂' l) (w₂' l) * Φ (rankOneMat (w₁' k) (v₁' k))).trace := by
    simp only [f, Wfam, Xfam, map_sum, map_smul]; rw [Matrix.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Matrix.mul_sum, trace_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc]
  let θ : ℝ := 1 - 2 / p; have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hXθ : Xfam (θ : ℂ) = (S_X⁻¹ : ℂ) • X := by
    rw [show Xfam (θ : ℂ) = ∑ k ∈ Kpos, (s k / S_X : ℂ) • rankOneMat (w₁' k) (v₁' k) from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [rieszCoeff, show (Real.log (s k / S_X) : ℂ) * (p : ℂ) * (1 - (θ : ℂ)) / 2 =
            (Real.log (s k / S_X) : ℂ) * 1 by
          simp only [θ, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
            Complex.ofReal_ofNat]; field_simp [hpne]; ring,
          mul_one, ← Complex.ofReal_exp, Real.exp_log (div_pos (hK k hk) hS_X), Complex.ofReal_div],
      Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
        simp [le_antisymm (not_lt.mp fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (hs_nn k)], hX_mat, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, div_eq_inv_mul]
  have hfθ : f (θ : ℂ) = (S_Z / S_X : ℂ) := by
    have hterm (l : Fin r₂) (hl : l ∈ Lpos) : rieszCoeff (t l / S_Z) p (1 + (θ : ℂ)) *
        (rankOneMat (v₂' l) (w₂' l) * Z).trace = ((S_Z * (t l / S_Z) ^ p : ℝ) : ℂ) := by
      have htpos := div_pos (hL l hl) hS_Z
      rw [rieszCoeff, show (Real.log (t l / S_Z) : ℂ) * (p : ℂ) * (1 + (θ : ℂ)) / 2 =
          (Real.log (t l / S_Z) : ℂ) * ((p - 1 : ℝ) : ℂ) by
        simp only [θ, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_ofNat]; field_simp [hpne]; ring,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos htpos,
        hZ_mat, trace_rankOneMat_mul_svd hw₂' hv₂', ← Complex.ofReal_mul]; congr 1
      calc (t l / S_Z) ^ (p - 1) * t l
          = S_Z * ((t l / S_Z) ^ (p - 1) * (t l / S_Z) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; field_simp [hS_Z.ne']
        _ = S_Z * (t l / S_Z) ^ p := by rw [← Real.rpow_add htpos, sub_add_cancel]
    have hsum : ∑ l ∈ Lpos, rieszCoeff (t l / S_Z) p (1 + (θ : ℂ)) *
        (rankOneMat (v₂' l) (w₂' l) * Z).trace = (S_Z : ℂ) := by
      rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, ht_sum, mul_one]
    dsimp only [f, Wfam]; rw [hXθ, map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Matrix.sum_mul, trace_sum]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]; rw [hsum, div_eq_inv_mul]
  have hbds :=
    rieszThorin_bounds Φ hM_inf h₂ h_inf hS_X hS_Z hw₁' hv₁' hw₂' hv₂' hK hL hs_sum ht_sum
  have hinterp := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := θ)
      (by rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff, Complex.ofReal_re]
          have h2p : 2 / p < 1 := (div_lt_one hp0).mpr hp_gt; have h2p0 : 0 ≤ 2 / p := by positivity
          exact ⟨by linarith, by linarith⟩)
      (Differentiable.diffContOnCl <| by
        rw [show f = _ from funext hf_expand]
        exact Differentiable.fun_sum fun _ _ ↦ Differentiable.fun_sum fun _ _ ↦
          (Differentiable.mul (by unfold rieszCoeff; fun_prop)
            (by unfold rieszCoeff; fun_prop)).mul_const _)
      ⟨∑ l ∈ Lpos, ∑ k ∈ Kpos, max 1 ((t l / S_Z) ^ p) * max 1 ((s k / S_X) ^ (p / 2)) *
          ‖(rankOneMat (v₂' l) (w₂' l) * Φ (rankOneMat (w₁' k) (v₁' k))).trace‖, by
        rintro _ ⟨z, hz, rfl⟩
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz
        have hz0 := hz.1; have hz1 := hz.2; rw [Function.comp_apply, hf_expand z]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
        have htpos := div_pos (hL l hl) hS_Z; have hspos := div_pos (hK k hk) hS_X
        rw [norm_mul, norm_mul, norm_rieszCoeff htpos (1 + z), norm_rieszCoeff hspos (1 - z),
          Complex.add_re, Complex.one_re, Complex.sub_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (rpow_le_max_one_of_nonneg_le htpos (by positivity) (by nlinarith))
          (rpow_le_max_one_of_nonneg_le hspos (by nlinarith) (by nlinarith))
          (by positivity) (by positivity)) (norm_nonneg _)⟩
      (fun z hz ↦ hbds.1 z (by simpa using hz)) (fun z hz ↦ hbds.2 z (by simpa using hz))
  rw [hfθ, ← Complex.ofReal_div, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hS_Z hS_X), show (1 - θ : ℝ) = 2 / p by simp [θ]] at hinterp
  exact (div_le_iff₀ hS_X).mp hinterp

end RieszThorin

/-! ### 3. Bhatia–Kittaneh Schatten-Norm Partition Inequalities -/

section DualWitness

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma exists_l2_opNorm_le_one_trace_eq [DecidableEq m] (A : Matrix m n ℂ) :
    ∃ V : Matrix n m ℂ, ‖V‖ ≤ 1 ∧ (V * A).trace = (schattenNorm 1 A : ℂ) := by
  obtain ⟨r, v, w, s, hv, hw, _, hA, hsum⟩ := exists_svd_rankOne_sum zero_lt_one A
  refine ⟨∑ k : Fin r, rankOneMat (v k) (w k), ?_, ?_⟩
  · simpa using l2_opNorm_sum_rankOneMat_le hv hw Finset.univ (c := fun _ ↦ (1 : ℂ)) (by simp)
  rw [Matrix.sum_mul, trace_sum]; simp_rw [show ∀ k : Fin r, (rankOneMat (v k) (w k) * A).trace =
    (s k : ℂ) from fun k ↦ by rw [hA]; exact trace_rankOneMat_mul_svd hw hv _ k,
    ← Complex.ofReal_sum]
  simpa only [Real.rpow_one] using congrArg ((↑) : ℝ → ℂ) hsum

private lemma adjoint_rankOne_toLinearMap {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (x : E) (y : F) :
    LinearMap.adjoint (InnerProductSpace.rankOne 𝕜 x y).toLinearMap =
      (InnerProductSpace.rankOne 𝕜 y x).toLinearMap := by
  refine ((LinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, inner_conj_symm]; ring

/-- **Dual Schatten-norm witness**: for every `1 < p` with Hölder conjugate `q` and every
matrix `A : Matrix m n ℂ`, there exists `W : Matrix n m ℂ` satisfying `schattenNorm q W ≤ 1` and
`(W * A).trace = schattenNorm p A`. -/
theorem exists_dual_schattenNorm_one_trace_eq [DecidableEq m] {p q : ℝ}
    (hpq : p.HolderConjugate q) (A : Matrix m n ℂ) :
    ∃ W : Matrix n m ℂ, schattenNorm q W ≤ 1 ∧ (W * A).trace = (schattenNorm p A : ℂ) := by
  have hp0 := hpq.pos; have hq0 := hpq.symm.pos; have hp1 := hpq.lt
  rcases eq_or_ne A 0 with rfl | hA; · exact ⟨0, by simp [hq0], by simp [hp0]⟩
  set S_A := schattenNorm p A; have hS_A : 0 < S_A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hA))
  let dE := Module.finrank ℂ (EuclideanSpace ℂ n); let dF := Module.finrank ℂ (EuclideanSpace ℂ m)
  let T := A.toEuclideanLin; let v := T.rightSingularBasis
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let c : Fin dF → ℝ := fun k ↦ if (k : ℕ) < dE then (T.singularValues k / S_A) ^ (p - 1) else 0
  have hc_nonneg (k : Fin dF) : 0 ≤ c k := by
    dsimp [c]; split_ifs
    exacts [Real.rpow_nonneg (div_nonneg (T.singularValues_nonneg _) hS_A.le) _, le_rfl]
  have hc_anti : Antitone c := fun i j hij ↦ by
    dsimp [c]; split_ifs with hj hi
    · exact Real.rpow_le_rpow (div_nonneg (T.singularValues_nonneg _) hS_A.le)
        (div_le_div_of_nonneg_right (T.singularValues_antitone hij) hS_A.le) (sub_nonneg.mpr hp1.le)
    · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
    · exact Real.rpow_nonneg (div_nonneg (T.singularValues_nonneg _) hS_A.le) _
    · exact le_rfl
  let B : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := ∑ k : Fin dF, (c k : ℂ) •
    if hk : (k : ℕ) < dE then (InnerProductSpace.rankOne ℂ (v ⟨k, hk⟩) (w k)).toLinearMap else 0
  have hB_apply (k : Fin dF) :
      B (w k) = (c k : ℂ) • if hk : (k : ℕ) < dE then v ⟨k, hk⟩ else 0 := by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply]
    exact (Finset.sum_eq_single k (fun _ _ hj ↦ by split_ifs <;>
        simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp w.orthonormal, hj])
      (by simp)).trans (by split_ifs <;> simp)
  have hB_adj : LinearMap.adjoint B = ∑ j : Fin dF, (c j : ℂ) •
      if hj : (j : ℕ) < dE then (InnerProductSpace.rankOne ℂ (w j) (v ⟨j, hj⟩)).toLinearMap
      else 0 := by
    simp only [B, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, Complex.conj_ofReal]; congr 1
    split_ifs; exacts [adjoint_rankOne_toLinearMap _ _, map_zero _]
  have hB_eigen (k : Fin dF) : (LinearMap.adjoint B ∘ₗ B) (w k) = ((c k ^ 2 : ℝ) : ℂ) • w k := by
    rw [LinearMap.comp_apply, hB_apply]; split_ifs with hk
    · rw [map_smul, hB_adj, show (∑ j : Fin dF, (c j : ℂ) • if hj : (j : ℕ) < dE then
            (InnerProductSpace.rankOne ℂ (w j) (v ⟨j, hj⟩)).toLinearMap else 0) (v ⟨k, hk⟩) =
          (c k : ℂ) • w k from by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)).trans
          (by rw [dite_eq_left hk]; simp [InnerProductSpace.rankOne_apply])
        split_ifs with hjE
        · have hne : (⟨j, hjE⟩ : Fin dE) ≠ ⟨k, hk⟩ := fun h ↦ hj (Fin.ext (by simpa using h))
          simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp v.orthonormal, hne]
        · simp, smul_smul]; push_cast; rw [← sq]
    · simp [c, hk]
  have hB_sv (k : Fin dF) : B.singularValues k = c k :=
    (sq_eq_sq₀ (B.singularValues_nonneg _) (hc_nonneg k)).mp <|
      B.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w
        (fun _ _ hij ↦ pow_le_pow_left₀ (hc_nonneg _) (hc_anti hij) 2) hB_eigen k
  let W : Matrix n m ℂ := toEuclideanLin.symm B
  have hW : W.toEuclideanLin = B := toEuclideanLin.apply_symm_apply B
  have hnum : ∑ i : Fin dE, (T.singularValues i) ^ p = S_A ^ p :=
    (Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun _ ↦ by simp [T]).symm.trans
      (schattenNorm_rpow_eq_sum_singularValues hp0 A).symm; refine ⟨W, ?_, ?_⟩
  · have hq_pow : schattenNorm q W ^ q ≤ 1 := by
      rw [schattenNorm_rpow_eq_sum_singularValues hq0 W, hW,
        Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ (fun k : Fin dF ↦ (c k) ^ q)
          (fun j ↦ by rw [← hB_sv (finCongr finrank_euclideanSpace.symm j)]; simp)]
      simp_rw [show ∀ k : Fin dF, (c k) ^ q =
          if (k : ℕ) < dE then (T.singularValues k / S_A) ^ p else 0 from fun k ↦ by
        dsimp [c]; split_ifs
        · rw [← Real.rpow_mul (div_nonneg (T.singularValues_nonneg _) hS_A.le),
            hpq.sub_one_mul_conj]
        · exact Real.zero_rpow hq0.ne']
      have hsum_le : ∑ k : Fin dF, (if (k : ℕ) < dE then (T.singularValues k / S_A) ^ p else 0) ≤
          ∑ i : Fin dE, (T.singularValues i / S_A) ^ p := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < dE then (T.singularValues j / S_A) ^ p else 0)
            dF, Fin.sum_univ_eq_sum_range (fun j ↦ (T.singularValues j / S_A) ^ p) dE]
        rcases le_or_gt dF dE with hle | hgt
        · exact (Finset.sum_congr rfl fun _ hj ↦
            ite_eq_left ((Finset.mem_range.mp hj).trans_le hle)).trans_le <|
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hle)
              fun _ _ _ ↦ Real.rpow_nonneg (div_nonneg (T.singularValues_nonneg _) hS_A.le) _
        · rw [← Finset.sum_filter, show Finset.filter (· < dE) (Finset.range dF) = Finset.range dE
            by ext; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      refine hsum_le.trans_eq ?_
      simp_rw [Real.div_rpow (T.singularValues_nonneg _) hS_A.le, ← Finset.sum_div, hnum]
      exact div_self (Real.rpow_pos_of_pos hS_A p).ne'
    have hq1 := Real.rpow_le_rpow (Real.rpow_nonneg (schattenNorm_nonneg q W) q) hq_pow
      (one_div_pos.mpr hq0).le
    rwa [← Real.rpow_mul (schattenNorm_nonneg q W), mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.one_rpow] at hq1
  · have hWA : (W * A).toEuclideanLin = B ∘ₗ T := by
      rw [← hW]; simp only [T, toEuclideanLin, toLpLin_mul_same]
    rw [show (W * A).trace = ∑ i : Fin dE, ⟪v i, B (T (v i))⟫_ℂ from by
      rw [← Matrix.trace_toLin_eq (W * A) (EuclideanSpace.basisFun n ℂ).toBasis,
        ← toEuclideanLin_eq_toLin_orthonormal, hWA,
        LinearMap.trace_eq_matrix_trace ℂ v.toBasis (B ∘ₗ T), Matrix.trace]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]]
    simp_rw [show ∀ i : Fin dE, ⟪v i, B (T (v i))⟫_ℂ =
        ((T.singularValues i ^ p / S_A ^ (p - 1) : ℝ) : ℂ) from fun i ↦ by
      by_cases hσ : T.singularValues i = 0
      · simp [show T (v i) = 0 by rw [T.apply_rightSingularBasis i, hσ]; simp, hσ,
          Real.zero_rpow hp0.ne']
      · have hiF : (i : ℕ) < dF := lt_of_not_ge fun h ↦ hσ (T.singularValues_of_finrank_le_right h)
        rw [show T (v i) = (T.singularValues i : ℂ) • w ⟨i, hiF⟩ from by
            rw [T.apply_rightSingularBasis i, ← hw i ⟨i, hiF⟩ rfl hσ]; rfl,
          map_smul, hB_apply ⟨i, hiF⟩, dite_eq_left i.isLt, smul_smul, inner_smul_right,
          orthonormal_iff_ite.mp v.orthonormal i i, ite_eq_left rfl, mul_one]
        dsimp [c]; rw [ite_eq_left i.isLt, ← Complex.ofReal_mul]; congr 1
        have hσpos := lt_of_le_of_ne (T.singularValues_nonneg _) (Ne.symm hσ)
        rw [Real.div_rpow hσpos.le hS_A.le, ← mul_div_assoc,
          mul_comm (T.singularValues i) _, ← Real.rpow_add_one hσpos.ne' (p - 1)]; ring_nf,
      ← Complex.ofReal_sum, ← Finset.sum_div, hnum]
    congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg hS_A.le, ← Real.rpow_add hS_A]
    ring_nf; exact Real.rpow_one S_A

end DualWitness

section PartitionedInequalities

private lemma l2_opNorm_le_sqrt_card_mul_block_bound {κ₁ κ₂ a b : Type*}
    [Fintype κ₁] [Fintype κ₂] [Fintype a] [Fintype b] [DecidableEq κ₂] [DecidableEq b]
    (K : Matrix (κ₁ × a) (κ₂ × b) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ i j, ‖(comp κ₁ κ₂ a b ℂ).symm K i j‖ ≤ C) :
    ‖K‖ ≤ Real.sqrt (Fintype.card κ₁ * Fintype.card κ₂) * C := by
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let xj : κ₂ → EuclideanSpace ℂ b := fun j ↦ WithLp.toLp 2 fun r ↦ x (j, r)
  let Kb := (comp κ₁ κ₂ a b ℂ).symm K
  have hsq : ‖K.toEuclideanLin x‖ ^ 2 ≤ (Fintype.card κ₁ * Fintype.card κ₂ : ℝ) *
      (C * ‖x‖) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    calc ∑ i : κ₁, ∑ r : a, ‖(K.toEuclideanLin x) (i, r)‖ ^ 2
        = ∑ i : κ₁, ∑ r : a, ‖∑ j : κ₂, ((Kb i j).toEuclideanLin (xj j)) r‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [Kb, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, xj]
      _ ≤ ∑ i : κ₁, ∑ r : a, (Fintype.card κ₂ : ℝ) *
            ∑ j : κ₂, ‖((Kb i j).toEuclideanLin (xj j)) r‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
            (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans <| by
              simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ₂))
                (f := fun j ↦ ‖((Kb i j).toEuclideanLin (xj j)) r‖)
      _ = (Fintype.card κ₂ : ℝ) *
            ∑ i : κ₁, ∑ j : κ₂, ‖(Kb i j).toEuclideanLin (xj j)‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; simp [PiLp.norm_sq_eq_of_L2]
      _ ≤ (Fintype.card κ₂ : ℝ) * ∑ i : κ₁, ∑ j : κ₂, (C * ‖xj j‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (((Kb i j).l2_opNorm_mulVec (xj j)).trans
              (mul_le_mul_of_nonneg_right (hK i j) (norm_nonneg _))) 2) (Nat.cast_nonneg _)
      _ = (Fintype.card κ₁ * Fintype.card κ₂ : ℝ) * (C * ‖x‖) ^ 2 := by
          simp only [mul_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            show ∑ j : κ₂, ‖xj j‖ ^ 2 = ‖x‖ ^ 2 by
              simp [xj, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]]; ring
  exact hsq.trans_eq (by simp_rw [mul_pow]; rw [Real.sq_sqrt (by positivity)]; ring)

private def blockLiftLM (ι₁ ι₂ m n : Type*) [DecidableEq ι₁] [DecidableEq ι₂] :
    Matrix (ι₁ × m) (ι₂ × n) ℂ →ₗ[ℂ] Matrix (m × (ι₁ × ι₂)) (n × (ι₁ × ι₂)) ℂ where
  toFun T := blockDiagonal fun p : ι₁ × ι₂ ↦ (comp ι₁ ι₂ m n ℂ).symm T p.1 p.2
  map_add' _ _ := by
    ext ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩; simp [blockDiagonal_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩; simp [blockDiagonal_apply]

private def blockCollapseLM (ι₁ ι₂ m n : Type*) :
    Matrix (m × (ι₁ × ι₂)) (n × (ι₁ × ι₂)) ℂ →ₗ[ℂ] Matrix (ι₁ × m) (ι₂ × n) ℂ where
  toFun M := Matrix.of fun ia jb ↦ M (ia.2, (ia.1, jb.1)) (jb.2, (ia.1, jb.1))
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma blockCollapseLM_blockLiftLM {ι₁ ι₂ m n : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (T : Matrix (ι₁ × m) (ι₂ × n) ℂ) :
    blockCollapseLM ι₁ ι₂ m n (blockLiftLM ι₁ ι₂ m n T) = T := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (blockDiagonal fun p : ι₁ × ι₂ ↦ (comp ι₁ ι₂ m n ℂ).symm T p.1 p.2) (a, (i, j))
      (b, (i, j)) = _
  simp

private lemma schattenNorm_reindex {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ ℂ) :
    schattenNorm p (Matrix.reindex e₁ e₂ A) = schattenNorm p A := by
  let L₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁
  let L₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂
  have hsv : (Matrix.reindex e₁ e₂ A).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
    rw [show (Matrix.reindex e₁ e₂ A).toEuclideanLin =
        (L₁ : _ →ₗ[ℂ] _) ∘ₗ A.toEuclideanLin ∘ₗ (L₂.symm : _ →ₗ[ℂ] _) from by
      ext x i; simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.piLpCongrLeft_symm, toLpLin_apply, mulVec, dotProduct, reindex_apply,
        submatrix_apply]
      change (∑ j, A (e₁.symm i) (e₂.symm j) * x.ofLp j) = ∑ j, A (e₁.symm i) j * x.ofLp (e₂ j)
      simpa using Equiv.sum_comp e₂.symm fun j ↦ A (e₁.symm i) j * x.ofLp (e₂ j),
      LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  refine Real.rpow_left_injOn hp.ne' (schattenNorm_nonneg p _) (schattenNorm_nonneg p _) ?_
  dsimp only; rw [schattenNorm_rpow_eq_sum_singularValues hp,
    schattenNorm_rpow_eq_sum_singularValues hp, sum_fin_rpow_singularValues_eq hp,
    sum_fin_rpow_singularValues_eq hp, hsv]

private def blockEmbedMat {ι₁ ι₂ m n : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (i : ι₁) (j : ι₂) (A : Matrix m n ℂ) : Matrix (ι₁ × m) (ι₂ × n) ℂ :=
  Matrix.of fun ia jb ↦ if ia.1 = i ∧ jb.1 = j then A ia.2 jb.2 else 0

private def sliceProdEquiv {ι a : Type*} [DecidableEq ι] (i : ι) :
    a ⊕ ({i' : ι // i' ≠ i} × a) ≃ ι × a where
  toFun := Sum.elim (fun x ↦ (i, x)) (fun p ↦ (p.1.val, p.2))
  invFun p := if h : p.1 = i then .inl p.2 else .inr (⟨p.1, h⟩, p.2)
  left_inv x := by rcases x with x | ⟨⟨_, hi'⟩, x⟩ <;> simp [*]
  right_inv x := by rcases x with ⟨_, _⟩; dsimp; split_ifs with h <;> simp [h]

private lemma schattenNorm_blockEmbedMat {ι₁ ι₂ m n : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype m] [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (i : ι₁) (j : ι₂) (A : Matrix m n ℂ) :
    schattenNorm p (blockEmbedMat i j A) = schattenNorm p A := by
  rw [show blockEmbedMat i j A = Matrix.reindex (sliceProdEquiv i) (sliceProdEquiv j)
      (fromBlocks A 0 0 (0 : Matrix ({i' : ι₁ // i' ≠ i} × m) ({j' : ι₂ // j' ≠ j} × n) ℂ)) from by
    ext ⟨_, _⟩ ⟨_, _⟩; simp only [blockEmbedMat, Matrix.of_apply, reindex_apply, submatrix_apply,
      sliceProdEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> simp_all,
    schattenNorm_reindex (sliceProdEquiv i) (sliceProdEquiv j) hp, schattenNorm_fromBlocks_diag hp,
    schattenNorm_zero hp, Real.zero_rpow hp.ne', add_zero,
    ← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma trace_blockTransposeMul {ι₁ ι₂ m n : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype m] [Fintype n] (W : Matrix (ι₂ × n) (ι₁ × m) ℂ) (T : Matrix (ι₁ × m) (ι₂ × n) ℂ) :
    (W * T).trace = ∑ i : ι₁, ∑ j : ι₂,
      ((comp ι₂ ι₁ n m ℂ).symm W j i * (comp ι₁ ι₂ m n ℂ).symm T i j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; rfl

private lemma rpow_sq_mul_one_sub_half {x p : ℝ} (hx : 0 < x) :
    (x * x) ^ (1 - p / 2) = x ^ (2 - p) := by
  rw [← sq, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; congr 1; ring

/-- **Bhatia–Kittaneh norm-partition inequalities for `2 ≤ p` (Theorem 1.1, eq. 3).**
For any partitioned matrix `T : Matrix (ι₁ × m) (ι₂ × n) ℂ` over finite index sets with
`r = Fintype.card ι₁`, `s = Fintype.card ι₂`, and any `p ≥ 2`,
`(r * s) ^ (1 - p / 2) * ‖T‖_p ^ p ≤ ∑ i, ∑ j, ‖T_{ij}‖_p ^ p ≤ ‖T‖_p ^ p`. -/
theorem schattenNorm_rpow_block_two_le {ι₁ ι₂ m n : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 2 ≤ p) (T : Matrix (ι₁ × m) (ι₂ × n) ℂ) :
    (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 - p / 2) * schattenNorm p T ^ p ≤
        ∑ i : ι₁, ∑ j : ι₂, schattenNorm p ((comp ι₁ ι₂ m n ℂ).symm T i j) ^ p ∧
      ∑ i : ι₁, ∑ j : ι₂, schattenNorm p ((comp ι₁ ι₂ m n ℂ).symm T i j) ^ p ≤
        schattenNorm p T ^ p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  let Ψ := blockLiftLM ι₁ ι₂ m n; let Θ := blockCollapseLM ι₁ ι₂ m n
  have hΨ_2 (X : Matrix (ι₁ × m) (ι₂ × n) ℂ) : schattenNorm 2 (Ψ X) ≤ 1 * schattenNorm 2 X := by
    rw [one_mul]; refine (sq_le_sq₀ (schattenNorm_nonneg 2 _) (schattenNorm_nonneg 2 _)).mp ?_
    have hsq (r : ℝ) : r ^ (2 : ℕ) = r ^ (2 : ℝ) := (Real.rpow_natCast r 2).symm
    change schattenNorm 2
      (blockDiagonal fun p : ι₁ × ι₂ ↦ (comp ι₁ ι₂ m n ℂ).symm X p.1 p.2) ^ (2 : ℕ) ≤ _
    rw [hsq, schattenNorm_rpow_blockDiagonal (by norm_num), schattenNorm_two_sq_eq_sum_norm_sq]
    simp_rw [← hsq, schattenNorm_two_sq_eq_sum_norm_sq, comp_symm_apply, Fintype.sum_prod_type]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have hΨ_inf (X : Matrix (ι₁ × m) (ι₂ × n) ℂ) : ‖Ψ X‖ ≤ 1 * ‖X‖ := by
    rw [one_mul]; exact l2_opNorm_blockDiagonal_le _ (norm_nonneg X) fun ij ↦
      l2_opNorm_submatrix_le X (e := fun a ↦ (ij.1, a)) (f := fun b ↦ (ij.2, b))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).2) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hΘ_2 (M : Matrix (m × (ι₁ × ι₂)) (n × (ι₁ × ι₂)) ℂ) :
      schattenNorm 2 (Θ M) ≤ 1 * schattenNorm 2 M := by
    rw [one_mul]; refine (sq_le_sq₀ (schattenNorm_nonneg 2 _) (schattenNorm_nonneg 2 _)).mp ?_
    rw [schattenNorm_two_sq_eq_sum_norm_sq, schattenNorm_two_sq_eq_sum_norm_sq]
    dsimp only [Θ, blockCollapseLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun b _ ↦ le_trans
        (Finset.single_le_sum (f := fun j' : ι₂ ↦ ‖M (a, (i, j)) (b, (i, j'))‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i' : ι₁ ↦ ∑ j' : ι₂, ‖M (a, (i, j)) (b, (i', j'))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hΘ_inf (M : Matrix (m × (ι₁ × ι₂)) (n × (ι₁ × ι₂)) ℂ) :
      ‖Θ M‖ ≤ Real.sqrt (Fintype.card ι₁ * Fintype.card ι₂) * ‖M‖ :=
    l2_opNorm_le_sqrt_card_mul_block_bound (Θ M) (norm_nonneg M) fun i j ↦
      l2_opNorm_submatrix_le M (e := fun a ↦ (a, (i, j))) (f := fun b ↦ (b, (i, j)))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card ι₁ * Fintype.card ι₂) with hzero | hpos
    · have hT0 : T = 0 := by rcases Nat.mul_eq_zero.mp hzero with h1 | h2 <;>
        [have := Fintype.card_eq_zero_iff.mp h1; have := Fintype.card_eq_zero_iff.mp h2] <;>
        exact Subsingleton.elim T 0
      subst hT0; simp [hp0, Real.zero_rpow hp0.ne', show ∀ i j, (comp ι₁ ι₂ m n ℂ).symm
        (0 : Matrix (ι₁ × m) (ι₂ × n) ℂ) i j = 0 from fun _ _ ↦ rfl]
    · have hcard : 0 < (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) := by exact_mod_cast hpos
      have hrt := schattenNorm_linearMap_le_interp_two_l2_opNorm Θ zero_le_one
        (Real.sqrt_nonneg _) hΘ_2 hΘ_inf hp (Ψ T)
      rw [Real.one_rpow, one_mul, blockCollapseLM_blockLiftLM] at hrt
      have hrpow := Real.rpow_le_rpow (schattenNorm_nonneg p _) hrt hp0.le
      rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (schattenNorm_nonneg p _),
        ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hcard.le,
        show Ψ T = blockDiagonal fun ij : ι₁ × ι₂ ↦ (comp ι₁ ι₂ m n ℂ).symm T ij.1 ij.2 from rfl,
        schattenNorm_rpow_blockDiagonal hp0, Fintype.sum_prod_type,
        show (1 / 2 : ℝ) * ((1 - 2 / p) * p) = p / 2 - 1 by field_simp [hp0.ne']] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hcard.le (1 - p / 2))
      rwa [← mul_assoc, ← Real.rpow_add hcard, show (1 - p / 2) + (p / 2 - 1) = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
  · have hrt := schattenNorm_linearMap_le_interp_two_l2_opNorm Ψ zero_le_one zero_le_one
      hΨ_2 hΨ_inf hp T
    simp only [Real.one_rpow, one_mul] at hrt
    have hrpow := Real.rpow_le_rpow (schattenNorm_nonneg p _) hrt hp0.le
    change schattenNorm p
      (blockDiagonal fun ij : ι₁ × ι₂ ↦ (comp ι₁ ι₂ m n ℂ).symm T ij.1 ij.2) ^ p ≤ _ at hrpow
    rwa [schattenNorm_rpow_blockDiagonal hp0, Fintype.sum_prod_type] at hrpow

/-- **Bhatia–Kittaneh norm-partition inequalities for `1 ≤ p ≤ 2` (Theorem 1.1, eq. 4).**
For any partitioned matrix `T : Matrix (ι₁ × m) (ι₂ × n) ℂ` over finite index sets with
`r = Fintype.card ι₁`, `s = Fintype.card ι₂`, and any `1 ≤ p ≤ 2`,
`‖T‖_p ^ p ≤ ∑ i, ∑ j, ‖T_{ij}‖_p ^ p ≤ (r * s) ^ (1 - p / 2) * ‖T‖_p ^ p`. -/
theorem schattenNorm_rpow_block_le_two {ι₁ ι₂ m n : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (T : Matrix (ι₁ × m) (ι₂ × n) ℂ) :
    schattenNorm p T ^ p ≤
        ∑ i : ι₁, ∑ j : ι₂, schattenNorm p ((comp ι₁ ι₂ m n ℂ).symm T i j) ^ p ∧
      ∑ i : ι₁, ∑ j : ι₂, schattenNorm p ((comp ι₁ ι₂ m n ℂ).symm T i j) ^ p ≤
        (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 - p / 2) * schattenNorm p T ^ p := by
  let Tb := (comp ι₁ ι₂ m n ℂ).symm T
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · simp_rw [Real.rpow_two, schattenNorm_two_sq_eq_sum_norm_sq, comp_symm_apply,
      Fintype.sum_prod_type]
    have hcomm : ∑ x : ι₁, ∑ x_1 : ι₂, ∑ a : m, ∑ b : n, ‖T (x, a) (x_1, b)‖ ^ 2 =
        ∑ x : ι₁, ∑ a : m, ∑ x_1 : ι₂, ∑ b : n, ‖T (x, a) (x_1, b)‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm]; norm_num
  classical
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · have hlower : schattenNorm 1 T ≤ ∑ i : ι₁, ∑ j : ι₂, schattenNorm 1 (Tb i j) := by
      nth_rw 1 [show T = ∑ i : ι₁, ∑ j : ι₂, blockEmbedMat i j (Tb i j) from by
        ext ⟨i', _⟩ ⟨j', _⟩; simp only [Matrix.sum_apply, blockEmbedMat, Matrix.of_apply, Tb,
          comp_symm_apply]
        rw [Finset.sum_eq_single i' (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
          (by simp), Finset.sum_eq_single j' (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp]
      exact (schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (schattenNorm_one_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (schattenNorm_blockEmbedMat zero_lt_one _ _ _).le))
    choose U hU_norm hU_tr using fun i : ι₁ ↦ fun j : ι₂ ↦
      exists_l2_opNorm_le_one_trace_eq (Tb i j)
    let V : Matrix (ι₂ × n) (ι₁ × m) ℂ := comp ι₂ ι₁ n m ℂ fun j i ↦ U i j
    have hV_blk (j : ι₂) (i : ι₁) : (comp ι₂ ι₁ n m ℂ).symm V j i = U i j := by ext; rfl
    have hupper : ∑ i : ι₁, ∑ j : ι₂, schattenNorm 1 (Tb i j) ≤
        (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 - (1 : ℝ) / 2) * schattenNorm 1 T := calc
      ∑ i : ι₁, ∑ j : ι₂, schattenNorm 1 (Tb i j) = ‖(V * T).trace‖ := by
        rw [trace_blockTransposeMul, show (∑ i : ι₁, ∑ j : ι₂, ((comp ι₂ ι₁ n m ℂ).symm V j i *
            Tb i j).trace) = (∑ i : ι₁, ∑ j : ι₂, schattenNorm 1 (Tb i j) : ℂ) from by
          simp only [hV_blk, hU_tr]]
        simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ schattenNorm_nonneg 1 _)).symm
      _ ≤ schattenNorm 1 (V * T) := norm_trace_le_schattenNorm_one _
      _ ≤ ‖V‖ * schattenNorm 1 T := schattenNorm_mul_le_l2_opNorm_mul zero_lt_one _ _
      _ ≤ (Real.sqrt (Fintype.card ι₂ * Fintype.card ι₁) * 1) * schattenNorm 1 T :=
          mul_le_mul_of_nonneg_right (l2_opNorm_le_sqrt_card_mul_block_bound V zero_le_one
            fun j i ↦ by rw [hV_blk]; exact hU_norm i j) (schattenNorm_nonneg 1 T)
      _ = (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 - (1 : ℝ) / 2) * schattenNorm 1 T := by
          rw [mul_one, mul_comm (Fintype.card ι₂ : ℝ), Real.sqrt_eq_rpow]; norm_num
    simpa only [Real.rpow_one] using ⟨hlower, hupper⟩
  have hp0 : 0 < p := zero_lt_one.trans hp_gt; let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt, by
    dsimp only [q]; have hp1' : p - 1 ≠ 0 := by linarith
    rw [inv_div]; field_simp [hp0.ne', hp1']; ring⟩
  have hq2 : 2 ≤ q := by dsimp only [q]; rw [le_div_iff₀ (by linarith)]; linarith
  have hq0 := hpq.symm.pos; set S := ∑ i : ι₁, ∑ j : ι₂, schattenNorm p (Tb i j) ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (schattenNorm_nonneg p _) _
  have hlower : schattenNorm p T ^ p ≤ S := by
    obtain ⟨W, hW_norm, hW_tr⟩ := exists_dual_schattenNorm_one_trace_eq hpq T
    let Wb := (comp ι₂ ι₁ n m ℂ).symm W
    have hnorm_T : schattenNorm p T ≤ (∑ i : ι₁, ∑ j : ι₂,
        schattenNorm q (Wb j i) ^ q) ^ (1 / q) * S ^ (1 / p) := calc
      schattenNorm p T = ‖(W * T).trace‖ := by
        rw [hW_tr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (schattenNorm_nonneg p T)]
      _ ≤ ∑ ij : ι₁ × ι₂, ‖(Wb ij.2 ij.1 * Tb ij.1 ij.2).trace‖ := by
          rw [trace_blockTransposeMul, ← Fintype.sum_prod_type (f := fun ij : ι₁ × ι₂ ↦
            (Wb ij.2 ij.1 * Tb ij.1 ij.2).trace)]; exact norm_sum_le _ _
      _ ≤ ∑ ij : ι₁ × ι₂, schattenNorm 1 (Wb ij.2 ij.1 * Tb ij.1 ij.2) :=
          Finset.sum_le_sum fun _ _ ↦ norm_trace_le_schattenNorm_one _
      _ ≤ ∑ ij : ι₁ × ι₂, schattenNorm q (Wb ij.2 ij.1) * schattenNorm p (Tb ij.1 ij.2) :=
          Finset.sum_le_sum fun _ _ ↦ schattenNorm_mul_le hq0 hp0 zero_lt_one
            (by simpa using hpq.symm.inv_add_inv_eq_one.symm) _ _
      _ ≤ (∑ ij : ι₁ × ι₂, schattenNorm q (Wb ij.2 ij.1) ^ q) ^ (1 / q) *
            (∑ ij : ι₁ × ι₂, schattenNorm p (Tb ij.1 ij.2) ^ p) ^ (1 / p) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm
            (fun _ _ ↦ schattenNorm_nonneg q _) (fun _ _ ↦ schattenNorm_nonneg p _)
      _ = _ := by simp_rw [Fintype.sum_prod_type]; rfl
    have hW_sum : ∑ i : ι₁, ∑ j : ι₂, schattenNorm q (Wb j i) ^ q ≤ 1 := by
      have hW_bk := (schattenNorm_rpow_block_two_le hq2 W).2; rw [Finset.sum_comm] at hW_bk
      exact hW_bk.trans (Real.rpow_le_one (schattenNorm_nonneg q W) hW_norm hq0.le)
    have hp_rpow := Real.rpow_le_rpow (schattenNorm_nonneg p T) (hnorm_T.trans
      (mul_le_of_le_one_left (Real.rpow_nonneg hS_nn _) (Real.rpow_le_one (Finset.sum_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (schattenNorm_nonneg q _) _)
        hW_sum (one_div_pos.mpr hq0).le))) hp0.le
    rwa [← Real.rpow_mul hS_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hp_rpow
  refine ⟨hlower, ?_⟩; rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (schattenNorm_nonneg p T) _)
  rcases Nat.eq_zero_or_pos (Fintype.card ι₁ * Fintype.card ι₂) with hzero | hpos
  · exfalso; rcases Nat.mul_eq_zero.mp hzero with h1 | h2 <;>
      [have := Fintype.card_eq_zero_iff.mp h1; have := Fintype.card_eq_zero_iff.mp h2] <;>
      simp [S] at hS_pos
  have hcard : 0 < (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) := by exact_mod_cast hpos
  choose U hU_norm hU_tr using fun i : ι₁ ↦ fun j : ι₂ ↦
    exists_dual_schattenNorm_one_trace_eq hpq (Tb i j)
  let W_blk (i : ι₁) (j : ι₂) : Matrix n m ℂ :=
    ((schattenNorm p (Tb i j) ^ (p - 1) : ℝ) : ℂ) • U i j
  let W : Matrix (ι₂ × n) (ι₁ × m) ℂ := comp ι₂ ι₁ n m ℂ fun j i ↦ W_blk i j
  have hW_blk (j : ι₂) (i : ι₁) : (comp ι₂ ι₁ n m ℂ).symm W j i = W_blk i j := by ext; rfl
  have hW_tr : (W * T).trace = (S : ℂ) := by
    rw [trace_blockTransposeMul]; simp only [S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW_blk, Matrix.smul_mul, trace_smul, smul_eq_mul, hU_tr i j, ← Complex.ofReal_mul]; congr 1
    by_cases h0 : schattenNorm p (Tb i j) = 0
    · simp [h0, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_add_one (lt_of_le_of_ne (schattenNorm_nonneg p _) (Ne.symm h0)).ne'
        (p - 1)]; ring_nf
  have hW_norm : schattenNorm q W ≤
      (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 / 2 - 1 / q) * S ^ (1 / q) := by
    have hlow := (schattenNorm_rpow_block_two_le hq2 W).1
    rw [mul_comm (Fintype.card ι₂ : ℝ), Finset.sum_comm] at hlow
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ show schattenNorm q ((comp ι₂ ι₁ n m ℂ).symm W j i) ^ q ≤
          schattenNorm p (Tb i j) ^ p from by
        rw [hW_blk, schattenNorm_smul hq0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (schattenNorm_nonneg p _) _),
          Real.mul_rpow (Real.rpow_nonneg (schattenNorm_nonneg p _) _) (schattenNorm_nonneg q _),
          ← Real.rpow_mul (schattenNorm_nonneg p _), hpq.sub_one_mul_conj]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (schattenNorm_nonneg p _) _)
          (Real.rpow_le_one (schattenNorm_nonneg q _) (hU_norm i j) hq0.le)))
      (Real.rpow_nonneg hcard.le (q / 2 - 1))
    rw [← mul_assoc, ← Real.rpow_add hcard, show (q / 2 - 1) + (1 - q / 2) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (schattenNorm_nonneg q W) q) hmul
      (one_div_pos.mpr hq0).le
    rw [← Real.rpow_mul (schattenNorm_nonneg q W), mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hcard.le _) hS_nn, ← Real.rpow_mul hcard.le] at h1
    exact h1.trans_eq (by congr 2; field_simp [hq0.ne'])
  have hS_le : S ≤ (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 / 2 - 1 / q) * S ^ (1 / q) *
      schattenNorm p T := calc
    S = ‖(W * T).trace‖ := by rw [hW_tr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    _ ≤ schattenNorm 1 (W * T) := norm_trace_le_schattenNorm_one _
    _ ≤ schattenNorm q W * schattenNorm p T := schattenNorm_mul_le hq0 hp0 zero_lt_one
        (by simpa using hpq.symm.inv_add_inv_eq_one.symm) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hW_norm (schattenNorm_nonneg p T)
  have hS_p : S ^ (1 / p) ≤
      (Fintype.card ι₁ * Fintype.card ι₂ : ℝ) ^ (1 / 2 - 1 / q) * schattenNorm p T := by
    rw [show (1 / p : ℝ) = 1 - 1 / q from
        by simpa [one_div] using eq_sub_of_add_eq hpq.inv_add_inv_eq_one,
      Real.rpow_sub hS_pos, Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos (1 / q))).mpr (by linarith [hS_le])
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hS_p hp0.le
  rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hcard.le _) (schattenNorm_nonneg p T),
    ← Real.rpow_mul hcard.le] at hrpow; refine hrpow.trans_eq ?_; congr 2
  rw [show (1 / 2 - 1 / q) * p = 1 - p / 2 by
    rw [show 1 / q = 1 - 1 / p from
      by simpa [one_div] using eq_sub_of_add_eq' hpq.inv_add_inv_eq_one]
    field_simp [hp0.ne']; ring]

/-- Square `r × r` block-matrix specialization of `schattenNorm_rpow_block_two_le` (`2 ≤ p`):
`r ^ (2 - p) * ‖T‖_p ^ p ≤ ∑ i, ∑ j, ‖T_{ij}‖_p ^ p ≤ ‖T‖_p ^ p`. -/
theorem schattenNorm_rpow_block_fin_two_le {r : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {p : ℝ} (hp : 2 ≤ p) (T : Matrix (Fin r × m) (Fin r × m) ℂ) :
    (r : ℝ) ^ (2 - p) * schattenNorm p T ^ p ≤
        ∑ i : Fin r, ∑ j : Fin r, schattenNorm p ((comp (Fin r) (Fin r) m m ℂ).symm T i j) ^ p ∧
      ∑ i : Fin r, ∑ j : Fin r, schattenNorm p ((comp (Fin r) (Fin r) m m ℂ).symm T i j) ^ p ≤
        schattenNorm p T ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp; rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Subsingleton.elim T 0, schattenNorm_zero hp0, Real.zero_rpow hp0.ne']; simp
  · have h := schattenNorm_rpow_block_two_le hp T
    rw [Fintype.card_fin, rpow_sq_mul_one_sub_half (by exact_mod_cast hr)] at h; exact h

/-- Square `r × r` block-matrix specialization of `schattenNorm_rpow_block_le_two` (`1 ≤ p ≤ 2`):
`‖T‖_p ^ p ≤ ∑ i, ∑ j, ‖T_{ij}‖_p ^ p ≤ r ^ (2 - p) * ‖T‖_p ^ p`. -/
theorem schattenNorm_rpow_block_fin_le_two {r : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (T : Matrix (Fin r × m) (Fin r × m) ℂ) :
    schattenNorm p T ^ p ≤
        ∑ i : Fin r, ∑ j : Fin r, schattenNorm p ((comp (Fin r) (Fin r) m m ℂ).symm T i j) ^ p ∧
      ∑ i : Fin r, ∑ j : Fin r, schattenNorm p ((comp (Fin r) (Fin r) m m ℂ).symm T i j) ^ p ≤
        (r : ℝ) ^ (2 - p) * schattenNorm p T ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1; rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Subsingleton.elim T 0, schattenNorm_zero hp0, Real.zero_rpow hp0.ne']; simp
  · have h := schattenNorm_rpow_block_le_two hp1 hp2 T
    rw [Fintype.card_fin, rpow_sq_mul_one_sub_half (by exact_mod_cast hr)] at h; exact h

private def twoByTwoEmbed {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₁ n₂ ℂ) (C : Matrix m₂ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    Matrix (Fin 2 × (m₁ ⊕ m₂)) (Fin 2 × (n₁ ⊕ n₂)) ℂ :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ match i, j, r, c with
    | 0, 0, .inl a, .inl b => A a b | 0, 1, .inl a, .inr b => B a b
    | 1, 0, .inr a, .inl b => C a b | 1, 1, .inr a, .inr b => D a b | _, _, _, _ => 0

private def twoByTwoSumEquiv (α β : Type*) : (α ⊕ β) ⊕ (β ⊕ α) ≃ Fin 2 × (α ⊕ β) where
  toFun | .inl (.inl a) => (0, .inl a) | .inl (.inr b) => (1, .inr b)
        | .inr (.inl b) => (0, .inr b) | .inr (.inr a) => (1, .inl a)
  invFun p := if p.1 = 0 then (match p.2 with | .inl a => .inl (.inl a) | .inr b => .inr (.inl b))
    else (match p.2 with | .inr b => .inl (.inr b) | .inl a => .inr (.inr a))
  left_inv x := by rcases x with (a | b) | (b | a) <;> rfl
  right_inv x := by rcases x with ⟨i, a | b⟩ <;> (fin_cases i <;> rfl)

private lemma schattenNorm_twoByTwoEmbed {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ n₁ ℂ) (B : Matrix m₁ n₂ ℂ)
    (C : Matrix m₂ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    schattenNorm p (twoByTwoEmbed A B C D) = schattenNorm p (fromBlocks A B C D) ∧
      ∑ i : Fin 2, ∑ j : Fin 2,
          schattenNorm p ((comp (Fin 2) (Fin 2) (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℂ).symm
            (twoByTwoEmbed A B C D) i j) ^ p =
        schattenNorm p A ^ p + schattenNorm p B ^ p + schattenNorm p C ^ p +
          schattenNorm p D ^ p := by
  let T := twoByTwoEmbed A B C D; refine ⟨?_, ?_⟩
  · rw [← schattenNorm_reindex (twoByTwoSumEquiv m₁ m₂).symm (twoByTwoSumEquiv n₁ n₂).symm hp T,
      show Matrix.reindex (twoByTwoSumEquiv m₁ m₂).symm (twoByTwoSumEquiv n₁ n₂).symm T =
        fromBlocks (fromBlocks A B C D) 0 0 (0 : Matrix (m₂ ⊕ m₁) (n₂ ⊕ n₁) ℂ) from by
        ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> rfl,
      schattenNorm_fromBlocks_diag hp, schattenNorm_zero hp, Real.zero_rpow hp.ne', add_zero,
      ← Real.rpow_mul (schattenNorm_nonneg p _), mul_one_div_cancel hp.ne', Real.rpow_one]
  · simp only [Fin.sum_univ_two]
    rw [show (comp (Fin 2) (Fin 2) (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℂ).symm T 0 0 =
          fromBlocks A 0 0 0 by ext (i | i) (j | j) <;> rfl,
      show (comp (Fin 2) (Fin 2) (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℂ).symm T 0 1 =
          fromBlocks 0 B 0 0 by ext (i | i) (j | j) <;> rfl,
      show (comp (Fin 2) (Fin 2) (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℂ).symm T 1 0 =
          fromBlocks 0 0 C 0 by ext (i | i) (j | j) <;> rfl,
      show (comp (Fin 2) (Fin 2) (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℂ).symm T 1 1 =
          fromBlocks 0 0 0 D by ext (i | i) (j | j) <;> rfl,
      schattenNorm_rpow_fromBlocks_diag hp, schattenNorm_fromBlocks_offDiag,
      schattenNorm_rpow_fromBlocks_diag hp, schattenNorm_fromBlocks_offDiag,
      schattenNorm_rpow_fromBlocks_diag hp, schattenNorm_rpow_fromBlocks_diag hp]
    simp only [schattenNorm_zero hp, Real.zero_rpow hp.ne', add_zero, zero_add]; ring

/-- **Two-by-two block Schatten partition inequality for `2 ≤ p` (arbitrary block sizes).**
For blocks `A`, `B`, `C`, `D` and `p ≥ 2`,
`2^(2 - p) * ‖fromBlocks A B C D‖_p^p ≤ ∑ ‖block‖_p^p ≤ ‖fromBlocks A B C D‖_p^p`. -/
theorem schattenNorm_rpow_fromBlocks_two_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {p : ℝ} (hp : 2 ≤ p)
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₁ n₂ ℂ) (C : Matrix m₂ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    (2 : ℝ) ^ (2 - p) * schattenNorm p (fromBlocks A B C D) ^ p ≤
        schattenNorm p A ^ p + schattenNorm p B ^ p + schattenNorm p C ^ p + schattenNorm p D ^ p ∧
      schattenNorm p A ^ p + schattenNorm p B ^ p + schattenNorm p C ^ p + schattenNorm p D ^ p ≤
        schattenNorm p (fromBlocks A B C D) ^ p := by
  obtain ⟨hT, hsum⟩ := schattenNorm_twoByTwoEmbed (lt_of_lt_of_le (by norm_num) hp) A B C D
  have h := schattenNorm_rpow_block_two_le hp (twoByTwoEmbed A B C D)
  rw [hT, hsum, Fintype.card_fin, Nat.cast_ofNat,
    rpow_sq_mul_one_sub_half (by norm_num : (0 : ℝ) < 2)] at h; exact h

/-- **Two-by-two block Schatten partition inequality for `1 ≤ p ≤ 2` (arbitrary block sizes).**
For blocks `A`, `B`, `C`, `D` and `1 ≤ p ≤ 2`,
`‖fromBlocks A B C D‖_p^p ≤ ∑ ‖block‖_p^p ≤ 2^(2 - p) * ‖fromBlocks A B C D‖_p^p`. -/
theorem schattenNorm_rpow_fromBlocks_le_two {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₁ n₂ ℂ) (C : Matrix m₂ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    schattenNorm p (fromBlocks A B C D) ^ p ≤
        schattenNorm p A ^ p + schattenNorm p B ^ p + schattenNorm p C ^ p + schattenNorm p D ^ p ∧
      schattenNorm p A ^ p + schattenNorm p B ^ p + schattenNorm p C ^ p + schattenNorm p D ^ p ≤
        (2 : ℝ) ^ (2 - p) * schattenNorm p (fromBlocks A B C D) ^ p := by
  obtain ⟨hT, hsum⟩ := schattenNorm_twoByTwoEmbed (lt_of_lt_of_le zero_lt_one hp1) A B C D
  have h := schattenNorm_rpow_block_le_two hp1 hp2 (twoByTwoEmbed A B C D)
  rw [hT, hsum, Fintype.card_fin, Nat.cast_ofNat,
    rpow_sq_mul_one_sub_half (by norm_num : (0 : ℝ) < 2)] at h; exact h

end PartitionedInequalities

/-! ### 4. Sharpness and Equality Witnesses -/

section Witnesses

private lemma schattenNorm_one_finOne (p : ℝ) :
    schattenNorm p (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  have h2 : schattenNorm 2 (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2 = 1 := by
    rw [schattenNorm_two_sq_eq_sum_norm_sq]; simp
  have hsum (f : Fin (Fintype.card (Fin 1)) → ℝ) : (∑ i, f i) = f 0 :=
    Finset.sum_eq_single 0 (fun i _ hi ↦ absurd (Fin.ext (Fin.val_eq_zero i)) hi) (by simp)
  have hsv0 : (1 : Matrix (Fin 1) (Fin 1) ℂ).toEuclideanLin.singularValues 0 = 1 := by
    rw [schattenNorm_two_sq, hsum] at h2; simp only [Fin.val_zero] at h2
    nlinarith [(1 : Matrix (Fin 1) (Fin 1) ℂ).toEuclideanLin.singularValues_nonneg 0]
  rw [schattenNorm_def, hsum]; simp only [Fin.val_zero, hsv0, Real.one_rpow]

/-- **Diagonal block witness**: for `M₁ = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 1` and
every `p > 0`, `‖M₁‖_p^p = 2` equals the block-power sum `1 + 0 + 0 + 1 = 2`, attaining exact
equality on the `1`-side of the two-by-two partition inequalities and strict separation from
`2 ^ (2 - p) * ‖M₁‖_p^p` whenever `p ≠ 2`. -/
theorem schattenNorm_rpow_fromBlocks_diag_witness {p : ℝ} (hp : 0 < p) :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1; let M₁ := fromBlocks A 0 0 A
    schattenNorm p M₁ ^ p = 2 ∧
      schattenNorm p A ^ p + schattenNorm p (0 : Matrix (Fin 1) (Fin 1) ℂ) ^ p +
        schattenNorm p (0 : Matrix (Fin 1) (Fin 1) ℂ) ^ p + schattenNorm p A ^ p = 2 ∧
      (2 < p → (2 : ℝ) ^ (2 - p) * schattenNorm p M₁ ^ p < 2) ∧
      (p < 2 → 2 < (2 : ℝ) ^ (2 - p) * schattenNorm p M₁ ^ p) := by
  intro A M₁; have hA := schattenNorm_one_finOne p; have hM : schattenNorm p M₁ ^ p = 2 := by
    rw [show M₁ = fromBlocks A 0 0 A from rfl, schattenNorm_rpow_fromBlocks_diag hp A A, hA]
    norm_num
  refine ⟨hM, by rw [hA, schattenNorm_zero hp, Real.one_rpow, Real.zero_rpow hp.ne']; norm_num,
    fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · rw [hM]; linarith [Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num : (1 : ℝ) < 2) (by linarith : 2 - p < 0)]
  · rw [hM]; linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 2 - p)]

/-- **All-ones rank-one witness**: for `M₂ = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 1` and
every `p > 0`, `‖M₂‖_p^p = 2^p`, the block-power sum equals `4`, and `2^(2 - p) * ‖M₂‖_p^p = 4`,
attaining exact equality on the `2^(2 - p)`-side and strict separation from `‖M₂‖_p^p` whenever
`p ≠ 2`. -/
theorem schattenNorm_rpow_fromBlocks_allOnes_witness {p : ℝ} (hp : 0 < p) :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1; let M₂ := fromBlocks A A A A
    schattenNorm p M₂ ^ p = (2 : ℝ) ^ p ∧
      schattenNorm p A ^ p + schattenNorm p A ^ p + schattenNorm p A ^ p +
        schattenNorm p A ^ p = 4 ∧ (2 : ℝ) ^ (2 - p) * schattenNorm p M₂ ^ p = 4 ∧
      (2 < p → 4 < schattenNorm p M₂ ^ p) ∧ (p < 2 → schattenNorm p M₂ ^ p < 4) := by
  intro A M₂; have hA := schattenNorm_one_finOne p
  let ones : EuclideanSpace ℂ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hrank : Module.finrank ℂ (LinearMap.range M₂.toEuclideanLin) ≤ 1 := (Submodule.finrank_mono
    (by rintro y ⟨x, rfl⟩; refine Submodule.mem_span_singleton.mpr ⟨x (.inl 0) + x (.inr 0), ?_⟩
        ext (i | i) <;> fin_cases i <;>
          simp [M₂, A, ones, toLpLin_apply, mulVec, dotProduct])).trans
    ((finrank_span_le_card ({ones} : Set _)).trans (by simp))
  have hsv1 : M₂.toEuclideanLin.singularValues 1 = 0 :=
    M₂.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr (hrank.trans le_rfl)
  have h2 : schattenNorm 2 M₂ ^ 2 = 4 := by
    rw [schattenNorm_two_sq_eq_sum_norm_sq]; simp [M₂, A]; norm_num
  have hsum2 (f : Fin (Fintype.card (Fin 1 ⊕ Fin 1)) → ℝ) :
      (∑ i, f i) = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ :=
    (Fintype.sum_equiv (finCongr (by simp)) f _ fun _ ↦ rfl).trans (Fin.sum_univ_two _)
  have hsv0 : M₂.toEuclideanLin.singularValues 0 = 2 := by
    rw [schattenNorm_two_sq, hsum2] at h2; rw [hsv1, zero_pow two_ne_zero, add_zero] at h2
    nlinarith [M₂.toEuclideanLin.singularValues_nonneg 0]
  have hM : schattenNorm p M₂ ^ p = (2 : ℝ) ^ p := by
    rw [schattenNorm_rpow_eq_sum_singularValues hp, hsum2]; simp [hsv0, hsv1, Real.zero_rpow hp.ne']
  refine ⟨hM, by rw [hA, Real.one_rpow]; norm_num, by
      rw [hM, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 - p) + p = 2 by ring]; norm_num,
    fun hp2 ↦ by rw [hM]; exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)) ▸
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp2,
    fun hp2 ↦ by rw [hM]; exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)) ▸
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp2⟩

end Witnesses

end Matrix
