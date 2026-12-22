module

public import PaperLib.LinearAlgebra.TensorProduct.Rank

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Sequential Heterogeneous Tensor-Train SVD and Quasi-Optimality

Sequential heterogeneous Tensor-Train singular value decomposition (TT-SVD) of Oseledets (2011) on
real multiway coordinate tensors `A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ` with arbitrary mode
dimensions `n : Fin (d + 1) → ℕ` and bond-rank profile `r : Fin d → ℕ` inside `namespace Matrix`.

## Main declarations

* `Matrix.HasTTRankAtMost`, `Matrix.hasTTRankAtMost_iff`: prefix bipartition unfolding rank bound.
* `Matrix.ttSvdApprox`, `Matrix.ttSvdStepTailSq`: sequential left-to-right TT-SVD approximation and
  per-step squared Frobenius SVD truncation residuals.
* `Matrix.hasTTRankAtMost_ttSvdApprox`, `Matrix.ttSvdStepTailSq_nonneg`,
  `Matrix.sq_frobeniusNorm_sub_ttSvdApprox_eq_sum`,
  `Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_sum`,
  `Matrix.ttSvdStepTailSq_le_sq_frobeniusNorm_sub`,
  `Matrix.sq_frobeniusNorm_sub_ttSvdApprox_le_mul`,
  `Matrix.frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul`,
  `Matrix.exists_best_hasTTRankAtMost`: feasibility, Pythagorean step-wise error sum, step-wise
  Mirsky–Eckart–Young lower bounds, `√d` quasi-optimality, and best-approximant existence.
* `Matrix.ttSvdApprox_eq_self_of_hasTTRankAtMost`, `Matrix.ghzTensor222`,
  `Matrix.frobeniusNorm_sub_ttSvdApprox_ghzTensor222_pos`: exactness and `2 × 2 × 2` strict-error
  witness.

## References

* Alexander V. Mamonov, Maxim A. Olshanskii, *Interpolatory tensorial reduced order models for
  parametric dynamical systems*, arXiv:2111.00649 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped InnerProductSpace Kronecker Topology

/-! ### 1. Prefix bipartition unfolding and TT-rank bounds -/

section HasTTRankAtMost
variable {d : ℕ} {n : Fin (d + 1) → ℕ}

/-- An order-`(d + 1)` real coordinate tensor `B` has *Tensor-Train (TT) rank at most `r`*
(`r : Fin d → ℕ`) if for every bond index `m : Fin d`, the prefix bipartition unfolding grouping
modes `{0, …, m}` as rows and `{m + 1, …, d}` as columns has matrix rank at most `r m`. -/
def HasTTRankAtMost (B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) : Prop :=
  ∀ m : Fin d, (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B).rank ≤ r m

/-- Definitional expansion of `Matrix.HasTTRankAtMost`. -/
theorem hasTTRankAtMost_def (B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    HasTTRankAtMost B r ↔
      ∀ m : Fin d, (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B).rank ≤ r m :=
  Iff.rfl

@[simp, grind =] theorem hasTTRankAtMost_iff
    {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} :
    HasTTRankAtMost B r ↔
      ∀ m : Fin d, (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B).rank ≤ r m :=
  Iff.rfl

/-- At `d = 0` (order-`1` tensors with zero internal bonds), `HasTTRankAtMost` holds vacuously. -/
theorem hasTTRankAtMost_fin_zero {n₀ : Fin 1 → ℕ}
    (B : ((k : Fin 1) → Fin (n₀ k)) → ℝ) (r : Fin 0 → ℕ) : HasTTRankAtMost B r := fun m ↦ m.elim0

/-- The zero tensor has TT-rank at most `r` for every bond-rank profile `r`. -/
theorem hasTTRankAtMost_zero (r : Fin d → ℕ) :
    HasTTRankAtMost (0 : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) r := fun m ↦ by
  have hz : bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val)
      (0 : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) = 0 := by ext; simp
  rw [hz, rank_zero]; exact Nat.zero_le _

/-- Componentwise monotonicity of `Matrix.HasTTRankAtMost` in the bond-rank profile `r`. -/
theorem HasTTRankAtMost.mono {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r₁ r₂ : Fin d → ℕ}
    (hB : HasTTRankAtMost B r₁) (hr : ∀ m : Fin d, r₁ m ≤ r₂ m) : HasTTRankAtMost B r₂ :=
  fun m ↦ (hB m).trans (hr m)

/-- Real scalar multiplication preserves `Matrix.HasTTRankAtMost`. -/
theorem HasTTRankAtMost.smul {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} (c : ℝ)
    (hB : HasTTRankAtMost B r) : HasTTRankAtMost (c • B) r := fun m ↦ by
  have hsmul : bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) (c • B) =
      c • bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B := by ext; simp
  rw [hsmul, show c • bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B =
      (c • (1 : Matrix _ _ ℝ)) * bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val) B by
    classical simp]
  exact (rank_mul_le_right _ _).trans (hB m)

/-- Negation preserves `Matrix.HasTTRankAtMost`. -/
theorem HasTTRankAtMost.neg {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ}
    (hB : HasTTRankAtMost B r) : HasTTRankAtMost (-B) r := by simpa using hB.smul (-1 : ℝ)

end HasTTRankAtMost

/-! ### 2. Private singular-subspace, mode-compression, and unfolding bridges -/

section PrivateStepEngine

section TopLeftBasis
open scoped Matrix.Norms.Frobenius
variable {m : ℕ} {β : Type*} [Fintype β]

private theorem frobenius_norm_sq_eq_sum {α : Type*} [Fintype α] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private theorem frobenius_norm_transpose_sq {α : Type*} [Fintype α] (M : Matrix α β ℝ) :
    ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]; rfl

private def topLeftIdx (m k : ℕ) (j : Fin (min k m)) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (by rw [finrank_euclideanSpace_fin]; exact min_le_right k m)⟩

private noncomputable def topLeftBasis (M : Matrix (Fin m) β ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin (min k m)) ℝ :=
  Matrix.of fun i j ↦ (Mᵀ.toEuclideanLin.rightSingularBasis (topLeftIdx m k j)).ofLp i

private theorem isOrthonormalCols_topLeftBasis (M : Matrix (Fin m) β ℝ) (k : ℕ) :
    (topLeftBasis M k).IsOrthonormalCols := by
  let b := Mᵀ.toEuclideanLin.rightSingularBasis
  rw [isOrthonormalCols_iff]; ext j₁ j₂
  have hinner : ((topLeftBasis M k)ᵀ * topLeftBasis M k) j₁ j₂ =
      ⟪b (topLeftIdx m k j₁), b (topLeftIdx m k j₂)⟫_ℝ := by
    simp only [topLeftBasis, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  simp [topLeftIdx, Fin.ext_iff]

private theorem starProjection_congr_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} [CompleteSpace S₁] [CompleteSpace S₂] (h : S₁ = S₂) :
    S₁.starProjection = S₂.starProjection := by subst h; rfl

private theorem topLeftBasis_proj_mul (M : Matrix (Fin m) β ℝ) (k : ℕ) :
    topLeftBasis M k * (topLeftBasis M k)ᵀ * M = (Mᵀ.truncatedSVD k)ᵀ := by
  let U := topLeftBasis M k; let b := Mᵀ.toEuclideanLin.rightSingularBasis
  have hUcol : ∀ j, U.toEuclideanLin (EuclideanSpace.single j 1) = b (topLeftIdx m k j) :=
    fun j ↦ by ext i; simp [U, topLeftBasis, b, toLpLin_apply]
  have hS : {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) | (i : ℕ) < min k m} =
      {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) | (i : ℕ) < k} := by
    ext i; have hi : (i : ℕ) < m := by simpa [finrank_euclideanSpace_fin] using i.isLt
    simp [hi]
  have hrange : LinearMap.range U.toEuclideanLin = b.spanIndices {i | (i : ℕ) < k} := by
    rw [← hS]; refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [show y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
        ext t; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul, hUcol j]; exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem j.isLt)
    · rw [b.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩; exact ⟨EuclideanSpace.single ⟨i.val, hi⟩ 1, hUcol ⟨i.val, hi⟩⟩
  apply transpose_injective; rw [transpose_transpose, transpose_mul, transpose_mul,
    transpose_transpose]
  apply Matrix.toEuclideanLin.injective
  rw [truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]; ext x p
  have hproj : (U * Uᵀ).toEuclideanLin x = (b.spanIndices {i | (i : ℕ) < k}).starProjection x :=
    (ContinuousLinearMap.ext_iff.mp
      (isOrthonormalCols_topLeftBasis M k).toEuclideanLin_mul_transpose_eq_starProjection x).trans
      (ContinuousLinearMap.ext_iff.mp (starProjection_congr_eq hrange) x)
  have hmul : (Mᵀ * (U * Uᵀ)).toEuclideanLin x = Mᵀ.toEuclideanLin ((U * Uᵀ).toEuclideanLin x) := by
    ext q; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Mᵀ (U * Uᵀ)) q).symm
  rw [hmul, hproj]; rfl

private theorem frobenius_sub_topLeftBasis_proj_sq_le (M X : Matrix (Fin m) β ℝ) {k : ℕ}
    (hX : X.rank ≤ k) : ‖(1 - topLeftBasis M k * (topLeftBasis M k)ᵀ) * M‖ ^ 2 ≤ ‖M - X‖ ^ 2 := by
  have hXt : Xᵀ.rank ≤ k := by rwa [rank_transpose]
  rw [Matrix.sub_mul, Matrix.one_mul, topLeftBasis_proj_mul,
    ← frobenius_norm_transpose_sq (M - (Mᵀ.truncatedSVD k)ᵀ), transpose_sub, transpose_transpose,
    frobenius_norm_sub_truncatedSVD_sq Mᵀ k, ← frobenius_norm_transpose_sq (M - X), transpose_sub]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le Mᵀ hXt

end TopLeftBasis

section ModeZeroCompression
open scoped Matrix.Norms.Frobenius
variable {d : ℕ} {n : Fin (d + 2) → ℕ} {q : ℕ}

private def mergedDim (n : Fin (d + 2) → ℕ) (q : ℕ) : Fin (d + 1) → ℕ :=
  Fin.cons (q * n (Fin.succ 0)) (Fin.tail (Fin.tail n))

private def mergedIdxEquiv (n : Fin (d + 2) → ℕ) (q : ℕ) :
    (Fin q × Fin (n (Fin.succ 0))) × ((k : Fin d) → Fin (n k.succ.succ)) ≃
      ((k : Fin (d + 1)) → Fin (mergedDim n q k)) where
  toFun p := Fin.cons (finProdFinEquiv p.1) p.2
  invFun J := (finProdFinEquiv.symm (J 0), Fin.tail J)
  left_inv := fun ⟨⟨α, i₁⟩, _⟩ ↦ Prod.ext (finProdFinEquiv.symm_apply_apply (α, i₁)) rfl
  right_inv J := funext fun k ↦ by
    cases k using Fin.cases with
    | zero => exact finProdFinEquiv.apply_symm_apply (J 0) | succ _ => rfl

private def compressMode0 (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (A : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ := fun J ↦
  let p := (mergedIdxEquiv n q).symm J
  ∑ i₀ : Fin (n 0), U i₀ p.1.1 * A (Fin.cons i₀ (Fin.cons p.1.2 p.2))

private def liftMode0 (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ) :
    ((k : Fin (d + 2)) → Fin (n k)) → ℝ := fun I ↦
  ∑ α : Fin q, U (I 0) α * C (mergedIdxEquiv n q ((α, I (Fin.succ 0)), Fin.tail (Fin.tail I)))

private theorem compressMode0_sub (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (A B : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    compressMode0 U (A - B) = compressMode0 U A - compressMode0 U B := by
  ext J; simp [compressMode0, mul_sub, Finset.sum_sub_distrib]

private theorem compressMode0_liftMode0 {U : Matrix (Fin (n 0)) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ) :
    compressMode0 U (liftMode0 U C) = C := by
  ext J; let p := (mergedIdxEquiv n q).symm J
  have hexp : compressMode0 U (liftMode0 U C) J =
      ∑ α : Fin q, (Uᵀ * U) p.1.1 α * C (mergedIdxEquiv n q ((α, p.1.2), p.2)) := by
    dsimp only [compressMode0, liftMode0, p]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Finset.mul_sum, Finset.sum_mul,
      Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, isOrthonormalCols_iff.mp hU]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  exact congrArg C ((mergedIdxEquiv n q).apply_symm_apply J)

private theorem liftMode0_compressMode0 (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (A : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    liftMode0 U (compressMode0 U A) = modeEndo 0 (U * Uᵀ) A := by
  ext I; rw [modeEndo_apply]; dsimp only [liftMode0, compressMode0]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply,
    transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hupd : Fin.cons s (Fin.cons (I (Fin.succ 0)) (Fin.tail (Fin.tail I))) =
      Function.update I 0 s := funext fun k ↦ by
    cases k using Fin.cases with
    | zero => exact (Function.update_self 0 s I).symm
    | succ k' => cases k' using Fin.cases with
      | zero => exact (Function.update_of_ne (Fin.succ_ne_zero 0) s I).symm
      | succ t => exact (Function.update_of_ne (Fin.succ_ne_zero t.succ) s I).symm
  rw [hupd]; ring

private theorem frobeniusInner_liftMode0_left (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ)
    (B : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    frobeniusInner (liftMode0 U C) B = frobeniusInner C (compressMode0 U B) := by
  have hsum2 : (∑ I : (k : Fin (d + 2)) → Fin (n k), liftMode0 U C I * B I) =
      ∑ i₀ : Fin (n 0), ∑ i₁ : Fin (n (Fin.succ 0)), ∑ rest : (k : Fin d) → Fin (n k.succ.succ),
        liftMode0 U C (Fin.cons i₀ (Fin.cons i₁ rest)) * B (Fin.cons i₀ (Fin.cons i₁ rest)) := by
    rw [← (Fin.consEquiv (fun k : Fin (d + 2) ↦ Fin (n k))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [← (Fin.consEquiv (fun k : Fin (d + 1) ↦ Fin (n k.succ))).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [frobeniusInner_def, frobeniusInner_def, hsum2,
    ← (mergedIdxEquiv n q).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only [liftMode0, compressMode0]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Equiv.symm_apply_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
    Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)))

private theorem sq_frobeniusNorm_compressMode0_le {U : Matrix (Fin (n 0)) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (X : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    frobeniusNorm (compressMode0 U X) ^ 2 ≤ frobeniusNorm X ^ 2 := by
  have hnorm : frobeniusNorm (liftMode0 U (compressMode0 U X)) =
      frobeniusNorm (compressMode0 U X) := by
    rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_liftMode0_left,
      compressMode0_liftMode0 hU]
  rw [← hnorm, liftMode0_compressMode0]; exact sq_frobeniusNorm_modeEndo_le 0 hU X

private theorem sq_frobeniusNorm_eq_frobenius_modeUnfold_zero
    (X : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    frobeniusNorm X ^ 2 = ‖modeUnfold 0 X‖ ^ 2 := by
  rw [sq_frobeniusNorm, frobeniusInner_def, frobenius_norm_sq_eq_sum,
    ← (Equiv.piSplitAt (0 : Fin (d + 2)) (fun j ↦ Fin (n j))).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun rest _ ↦ ?_
  have heq : (Equiv.piSplitAt (0 : Fin (d + 2)) (fun j ↦ Fin (n j))).symm (i₀, rest) =
      fun j ↦ if h : j = 0 then h ▸ i₀ else rest ⟨j, h⟩ := funext fun j ↦ by
    by_cases hj : j = 0; · { subst hj; simp }; · simp [Equiv.piSplitAt, hj]
  rw [heq, modeUnfold_apply, sq]

private theorem sq_frobeniusNorm_sub_liftMode0 {U : Matrix (Fin (n 0)) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (A : ((k : Fin (d + 2)) → Fin (n k)) → ℝ)
    (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ) :
    frobeniusNorm (A - liftMode0 U C) ^ 2 =
      ‖(1 - U * Uᵀ) * modeUnfold 0 A‖ ^ 2 + frobeniusNorm (compressMode0 U A - C) ^ 2 := by
  let R₀ := A - liftMode0 U (compressMode0 U A); let R₁ := liftMode0 U (compressMode0 U A - C)
  have hsplit : A - liftMode0 U C = R₀ + R₁ := by
    ext I; dsimp only [R₀, R₁, Pi.add_apply, Pi.sub_apply, liftMode0]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have horth : frobeniusInner R₁ R₀ = 0 := by
    dsimp only [R₀, R₁]
    rw [frobeniusInner_liftMode0_left, compressMode0_sub, compressMode0_liftMode0 hU, sub_self,
      frobeniusInner_zero_right]
  have hunf : modeUnfold 0 (A - modeEndo 0 (U * Uᵀ) A) = (1 - U * Uᵀ) * modeUnfold 0 A := by
    ext i₀ rest
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, modeUnfold_apply, Pi.sub_apply,
      modeEndo_apply, modeUnfold_apply, Matrix.mul_apply]
    exact congrArg (A _ - ·) (Finset.sum_congr rfl fun s _ ↦ congrArg (_ * A ·) (funext fun j ↦
      by by_cases hj : j = 0; · { subst hj; simp }; · simp [hj]))
  have hR₁ : frobeniusNorm R₁ = frobeniusNorm (compressMode0 U A - C) := by
    dsimp only [R₁]; rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_liftMode0_left,
      compressMode0_liftMode0 hU]
  calc frobeniusNorm (A - liftMode0 U C) ^ 2
      = frobeniusInner (R₀ + R₁) (R₀ + R₁) := by rw [hsplit, sq_frobeniusNorm]
    _ = frobeniusInner R₀ R₀ + 2 * frobeniusInner R₁ R₀ + frobeniusInner R₁ R₁ := by
        rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right,
          frobeniusInner_comm R₀ R₁]; ring
    _ = frobeniusNorm R₀ ^ 2 + frobeniusNorm R₁ ^ 2 := by
        rw [horth, ← sq_frobeniusNorm, ← sq_frobeniusNorm]; ring
    _ = ‖(1 - U * Uᵀ) * modeUnfold 0 A‖ ^ 2 + frobeniusNorm (compressMode0 U A - C) ^ 2 := by
        dsimp only [R₀]; rw [liftMode0_compressMode0, sq_frobeniusNorm_eq_frobenius_modeUnfold_zero,
          hunf, hR₁]

private theorem rank_bipartitionUnfold_zero_eq_modeUnfold {z : ℕ} (hz : z = 0)
    (X : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) :
    (bipartitionUnfold (fun k : Fin (d + 2) ↦ k.val ≤ z) X).rank = (modeUnfold 0 X).rank := by
  subst hz
  let er : ((j : {j : Fin (d + 2) // j.val ≤ 0}) → Fin (n j)) ≃ Fin (n 0) :=
    { toFun := fun f ↦ f ⟨0, le_rfl⟩
      invFun := fun x ⟨j, hj⟩ ↦ Fin.cases (motive := fun j : Fin (d + 2) ↦ j.val ≤ 0 → Fin (n j))
        (fun _ ↦ x) (fun k hk ↦ absurd hk (Nat.not_succ_le_zero k.val)) j hj
      left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
        cases j using Fin.cases with
        | zero => rfl | succ k => exact absurd hj (Nat.not_succ_le_zero k.val)
      right_inv := fun _ ↦ rfl }
  let ec : ((j : {j : Fin (d + 2) // ¬ j.val ≤ 0}) → Fin (n j)) ≃
      ((j : {j : Fin (d + 2) // j ≠ 0}) → Fin (n j)) :=
    { toFun := fun g ⟨j, hj⟩ ↦ g ⟨j, fun hle ↦ hj (Fin.ext (Nat.eq_zero_of_le_zero hle))⟩
      invFun := fun h ⟨j, hj⟩ ↦ h ⟨j, fun heq ↦ hj (by simp [heq])⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsub : bipartitionUnfold (fun k : Fin (d + 2) ↦ k.val ≤ 0) X =
      (modeUnfold 0 X).submatrix er ec := by
    ext i₁ i₂; rw [bipartitionUnfold_apply, submatrix_apply, modeUnfold_apply]
    congr 1; funext j; cases j using Fin.cases with
    | zero => rfl | succ k => simp [Fin.succ_ne_zero k, ec]
  rw [hsub, rank_submatrix]

private theorem rank_modeUnfold_zero_liftMode0_le (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ) :
    (modeUnfold 0 (liftMode0 U C)).rank ≤ q := by
  let Rmat : Matrix (Fin q) ((j : {j : Fin (d + 2) // j ≠ 0}) → Fin (n j)) ℝ :=
    Matrix.of fun α rest ↦ C (mergedIdxEquiv n q ((α, rest ⟨Fin.succ 0, Fin.succ_ne_zero 0⟩),
      fun t ↦ rest ⟨t.succ.succ, Fin.succ_ne_zero _⟩))
  have hfac : modeUnfold 0 (liftMode0 U C) = U * Rmat := by
    ext i₀ rest; rw [modeUnfold_apply, liftMode0, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [Rmat, of_apply, ↓reduceDIte]; congr 2
  rw [hfac]
  exact (rank_mul_le_left U Rmat).trans ((U.rank_le_card_width).trans_eq (Fintype.card_fin q))

private abbrev RestRow (n : Fin (d + 2) → ℕ) (m' : Fin d) : Type :=
  Fin (n (Fin.succ 0)) × ((t : {t : Fin d // t.succ.val ≤ m'.val}) → Fin (n t.val.succ.succ))

private abbrev RestCol (n : Fin (d + 2) → ℕ) (m' : Fin d) : Type :=
  (t : {t : Fin d // ¬ t.succ.val ≤ m'.val}) → Fin (n t.val.succ.succ)

private def rowEquivSucc (n : Fin (d + 2) → ℕ) (m' : Fin d) :
    (Fin (n 0) × RestRow n m') ≃ ((j : {j : Fin (d + 2) // j.val ≤ m'.succ.val}) → Fin (n j)) where
  toFun p := fun ⟨j, hj⟩ ↦
    Fin.cases (motive := fun j : Fin (d + 2) ↦ j.val ≤ m'.succ.val → Fin (n j)) (fun _ ↦ p.1)
      (fun k ↦ Fin.cases (motive := fun k : Fin (d + 1) ↦ k.succ.val ≤ m'.succ.val → Fin (n k.succ))
        (fun _ ↦ p.2.1) (fun t ht ↦ p.2.2 ⟨t, Nat.le_of_succ_le_succ ht⟩) k) j hj
  invFun g := (g ⟨0, Nat.zero_le _⟩, (g ⟨Fin.succ 0, Nat.succ_le_succ (Nat.zero_le _)⟩,
    fun ⟨t, ht⟩ ↦ g ⟨t.succ.succ, Nat.succ_le_succ ht⟩))
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv g := funext fun ⟨j, _⟩ ↦ by
    cases j using Fin.cases with | zero => rfl | succ k => cases k using Fin.cases <;> rfl

private def rowEquivMerged (n : Fin (d + 2) → ℕ) (q : ℕ) (m' : Fin d) :
    (Fin q × RestRow n m') ≃
      ((j : {j : Fin (d + 1) // j.val ≤ m'.val}) → Fin (mergedDim n q j)) where
  toFun p := fun ⟨j, hj⟩ ↦
    Fin.cases (motive := fun j : Fin (d + 1) ↦ j.val ≤ m'.val → Fin (mergedDim n q j))
      (fun _ ↦ finProdFinEquiv (p.1, p.2.1)) (fun t ht ↦ p.2.2 ⟨t, ht⟩) j hj
  invFun g := let p₀ := finProdFinEquiv.symm (g ⟨0, Nat.zero_le _⟩)
    (p₀.1, (p₀.2, fun ⟨t, ht⟩ ↦ g ⟨t.succ, ht⟩))
  left_inv := fun ⟨α, i₁, _⟩ ↦ by
    have h := finProdFinEquiv.symm_apply_apply (α, i₁)
    exact Prod.ext (congrArg (Prod.fst (α := Fin q) (β := Fin (n (Fin.succ 0)))) h)
      (Prod.ext (congrArg (Prod.snd (α := Fin q) (β := Fin (n (Fin.succ 0)))) h) rfl)
  right_inv g := funext fun ⟨j, hj⟩ ↦ by
    cases j using Fin.cases with
    | zero => exact finProdFinEquiv.apply_symm_apply (g ⟨0, hj⟩) | succ _ => rfl

private def colEquivSucc (n : Fin (d + 2) → ℕ) (m' : Fin d) :
    RestCol n m' ≃ ((j : {j : Fin (d + 2) // ¬ j.val ≤ m'.succ.val}) → Fin (n j)) where
  toFun c := fun ⟨j, hj⟩ ↦
    Fin.cases (motive := fun j : Fin (d + 2) ↦ ¬ j.val ≤ m'.succ.val → Fin (n j))
      (fun h0 ↦ absurd (Nat.zero_le _) h0)
      (fun k ↦
        Fin.cases (motive := fun k : Fin (d + 1) ↦ ¬ k.succ.val ≤ m'.succ.val → Fin (n k.succ))
          (fun h1 ↦ absurd (Nat.succ_le_succ (Nat.zero_le _)) h1)
          (fun t ht ↦ c ⟨t, fun hle ↦ ht (Nat.succ_le_succ hle)⟩) k) j hj
  invFun g := fun ⟨t, ht⟩ ↦ g ⟨t.succ.succ, fun hle ↦ ht (Nat.le_of_succ_le_succ hle)⟩
  left_inv _ := rfl
  right_inv g := funext fun ⟨j, hj⟩ ↦ by
    cases j using Fin.cases with
    | zero => exact absurd (Nat.zero_le _) hj
    | succ k => cases k using Fin.cases with
      | zero => exact absurd (Nat.succ_le_succ (Nat.zero_le _)) hj | succ _ => rfl

private def colEquivMerged (n : Fin (d + 2) → ℕ) (q : ℕ) (m' : Fin d) :
    RestCol n m' ≃ ((j : {j : Fin (d + 1) // ¬ j.val ≤ m'.val}) → Fin (mergedDim n q j)) where
  toFun c := fun ⟨j, hj⟩ ↦
    Fin.cases (motive := fun j : Fin (d + 1) ↦ ¬ j.val ≤ m'.val → Fin (mergedDim n q j))
      (fun h0 ↦ absurd (Nat.zero_le _) h0) (fun t ht ↦ c ⟨t, ht⟩) j hj
  invFun g := fun ⟨t, ht⟩ ↦ g ⟨t.succ, ht⟩
  left_inv _ := rfl
  right_inv g := funext fun ⟨j, hj⟩ ↦ by
    cases j using Fin.cases with | zero => exact absurd (Nat.zero_le _) hj | succ _ => rfl

private theorem submatrix_bipartitionUnfold_liftMode0 (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (C : ((k : Fin (d + 1)) → Fin (mergedDim n q k)) → ℝ) (m' : Fin d) :
    (bipartitionUnfold (fun k : Fin (d + 2) ↦ k.val ≤ m'.succ.val) (liftMode0 U C)).submatrix
      (rowEquivSucc n m') (colEquivSucc n m') =
    (U ⊗ₖ (1 : Matrix (RestRow n m') (RestRow n m') ℝ)) *
      (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m'.val) C).submatrix
        (rowEquivMerged n q m') (colEquivMerged n q m') := by
  ext ⟨i₀, rRow⟩ rCol
  rw [submatrix_apply, bipartitionUnfold_apply, liftMode0, Matrix.mul_apply, Fintype.sum_prod_type]
  let Ifn : (j : Fin (d + 2)) → Fin (n j) := fun j ↦
    if h : j.val ≤ m'.succ.val then rowEquivSucc n m' (i₀, rRow) ⟨j, h⟩
    else colEquivSucc n m' rCol ⟨j, h⟩
  have hI0 : Ifn 0 = i₀ := by
    have h0 : (0 : Fin (d + 2)).val ≤ m'.succ.val := Nat.zero_le _
    dsimp only [Ifn]; simp only [h0, ↓reduceDIte]; rfl
  have hI1 : Ifn (Fin.succ 0) = rRow.1 := by
    have h1 : (Fin.succ 0 : Fin (d + 2)).val ≤ m'.succ.val := Nat.succ_le_succ (Nat.zero_le _)
    dsimp only [Ifn]; simp only [h1, ↓reduceDIte]; rfl
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_eq_single rRow]
  · simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one, submatrix_apply,
      bipartitionUnfold_apply]
    change U (Ifn 0) α * C (mergedIdxEquiv n q ((α, Ifn (Fin.succ 0)), Fin.tail (Fin.tail Ifn))) = _
    rw [hI0, hI1]; congr 2; funext k; cases k using Fin.cases with
    | zero =>
      have hm0 : (0 : Fin (d + 1)).val ≤ m'.val := Nat.zero_le _
      simp only [hm0, ↓reduceDIte]; rfl
    | succ t =>
      change Ifn t.succ.succ = _
      by_cases ht : t.succ.val ≤ m'.val
      · have hts : t.succ.succ.val ≤ m'.succ.val := Nat.succ_le_succ ht
        dsimp only [Ifn]; simp only [hts, ht, ↓reduceDIte]; rfl
      · have hts : ¬ t.succ.succ.val ≤ m'.succ.val := fun hle ↦ ht (Nat.le_of_succ_le_succ hle)
        dsimp only [Ifn]; simp only [hts, ht, ↓reduceDIte]; rfl
  · intro r' _ hne; simp [Matrix.one_apply_ne hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem submatrix_bipartitionUnfold_compressMode0 (U : Matrix (Fin (n 0)) (Fin q) ℝ)
    (B : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) (m' : Fin d) :
    (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m'.val) (compressMode0 U B)).submatrix
      (rowEquivMerged n q m') (colEquivMerged n q m') =
    (Uᵀ ⊗ₖ (1 : Matrix (RestRow n m') (RestRow n m') ℝ)) *
      (bipartitionUnfold (fun k : Fin (d + 2) ↦ k.val ≤ m'.succ.val) B).submatrix
        (rowEquivSucc n m') (colEquivSucc n m') := by
  ext ⟨α, rRow⟩ rCol
  rw [submatrix_apply, bipartitionUnfold_apply, compressMode0, Matrix.mul_apply,
    Fintype.sum_prod_type]
  let Jfn : (j : Fin (d + 1)) → Fin (mergedDim n q j) := fun j ↦
    if h : j.val ≤ m'.val then rowEquivMerged n q m' (α, rRow) ⟨j, h⟩
    else colEquivMerged n q m' rCol ⟨j, h⟩
  have hJ0 : ((mergedIdxEquiv n q).symm Jfn).1 = (α, rRow.1) := by
    have hm0 : (0 : Fin (d + 1)).val ≤ m'.val := Nat.zero_le _
    have h0eq : Jfn 0 = finProdFinEquiv (α, rRow.1) := by
      dsimp only [Jfn]; simp only [hm0, ↓reduceDIte]; rfl
    exact (congrArg finProdFinEquiv.symm h0eq).trans (finProdFinEquiv.symm_apply_apply (α, rRow.1))
  change (∑ i₀ : Fin (n 0), U i₀ ((mergedIdxEquiv n q).symm Jfn).1.1 *
      B (Fin.cons i₀ (Fin.cons ((mergedIdxEquiv n q).symm Jfn).1.2
        ((mergedIdxEquiv n q).symm Jfn).2))) = _
  rw [hJ0]; refine Finset.sum_congr rfl fun i₀ _ ↦ ?_; rw [Finset.sum_eq_single rRow]
  · simp only [kroneckerMap_apply, transpose_apply, Matrix.one_apply_eq, mul_one, submatrix_apply,
      bipartitionUnfold_apply]
    congr 2; funext k; cases k using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (d + 2)).val ≤ m'.succ.val := Nat.zero_le _
      simp only [Fin.cons_zero, h0, ↓reduceDIte]; rfl
    | succ k' =>
      rw [Fin.cons_succ]; cases k' using Fin.cases with
      | zero =>
        have h1 : (Fin.succ 0 : Fin (d + 2)).val ≤ m'.succ.val := Nat.succ_le_succ (Nat.zero_le _)
        simp only [h1, ↓reduceDIte]; rfl
      | succ t =>
        change Jfn t.succ = _
        by_cases ht : t.succ.val ≤ m'.val
        · have hts : t.succ.succ.val ≤ m'.succ.val := Nat.succ_le_succ ht
          dsimp only [Jfn]; simp only [ht, hts, ↓reduceDIte]; rfl
        · have hts : ¬ t.succ.succ.val ≤ m'.succ.val := fun hle ↦ ht (Nat.le_of_succ_le_succ hle)
          dsimp only [Jfn]; simp only [ht, hts, ↓reduceDIte]; rfl
  · intro r' _ hne; simp [Matrix.one_apply_ne hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem hasTTRankAtMost_liftMode0 {r : Fin (d + 1) → ℕ}
    (U : Matrix (Fin (n 0)) (Fin (min (r 0) (n 0))) ℝ)
    {C : ((k : Fin (d + 1)) → Fin (mergedDim n (min (r 0) (n 0)) k)) → ℝ}
    (hC : HasTTRankAtMost C (Fin.tail r)) :
    HasTTRankAtMost (liftMode0 U C) r := fun m ↦ by
  classical
  cases m using Fin.cases with
  | zero =>
    rw [rank_bipartitionUnfold_zero_eq_modeUnfold (Fin.val_zero (d + 1))]
    exact (rank_modeUnfold_zero_liftMode0_le U C).trans (min_le_left _ _)
  | succ m' =>
    rw [← rank_submatrix (bipartitionUnfold _ (liftMode0 U C)) (rowEquivSucc n m')
        (colEquivSucc n m'), submatrix_bipartitionUnfold_liftMode0]
    exact (rank_mul_le_right _ _).trans ((rank_submatrix _ _ _).le.trans (hC m'))

private theorem hasTTRankAtMost_compressMode0 {r : Fin (d + 1) → ℕ}
    (U : Matrix (Fin (n 0)) (Fin q) ℝ) {B : ((k : Fin (d + 2)) → Fin (n k)) → ℝ}
    (hB : HasTTRankAtMost B r) : HasTTRankAtMost (compressMode0 U B) (Fin.tail r) := fun m' ↦ by
  classical
  rw [← rank_submatrix (bipartitionUnfold _ (compressMode0 U B)) (rowEquivMerged n q m')
      (colEquivMerged n q m'), submatrix_bipartitionUnfold_compressMode0]
  exact (rank_mul_le_right _ _).trans ((rank_submatrix _ _ _).le.trans (hB m'.succ))

end ModeZeroCompression
end PrivateStepEngine

/-! ### 3. Sequential heterogeneous TT-SVD construction -/

section TtSvdConstruction

/-- Sequential heterogeneous Tensor-Train SVD (TT-SVD) approximation of an order-`(d + 1)` real
coordinate tensor `A` with target bond-rank profile `r : Fin d → ℕ`, unfolding mode `0`, projecting
onto the canonical top-`min (r 0) (n 0)` left singular basis, merging with mode `1`, recursing on
`Fin.tail r`, and lifting mode `0` back. -/
noncomputable def ttSvdApprox :
    {d : ℕ} → {n : Fin (d + 1) → ℕ} → (((k : Fin (d + 1)) → Fin (n k)) → ℝ) → (Fin d → ℕ) →
      ((k : Fin (d + 1)) → Fin (n k)) → ℝ
  | 0, _, A, _ => A
  | _ + 1, _, A, r =>
      let U₀ := topLeftBasis (modeUnfold 0 A) (r 0)
      liftMode0 U₀ (ttSvdApprox (compressMode0 U₀ A) (Fin.tail r))

/-- At `d = 0` (order-`1` tensors with zero bonds), `Matrix.ttSvdApprox` returns `A` unchanged. -/
@[simp, grind =] theorem ttSvdApprox_zero {n : Fin 1 → ℕ}
    (A : ((k : Fin 1) → Fin (n k)) → ℝ) (r : Fin 0 → ℕ) : ttSvdApprox A r = A := by rfl

private theorem ttSvdApprox_succ {d : ℕ} {n : Fin (d + 2) → ℕ}
    (A : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) (r : Fin (d + 1) → ℕ) :
    ttSvdApprox A r = let U₀ := topLeftBasis (modeUnfold 0 A) (r 0)
      liftMode0 U₀ (ttSvdApprox (compressMode0 U₀ A) (Fin.tail r)) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Per-step squared Frobenius SVD truncation residual at bond `m : Fin d` in the sequential
heterogeneous TT-SVD of `A` with target bond-rank profile `r : Fin d → ℕ`. -/
noncomputable def ttSvdStepTailSq :
    {d : ℕ} → {n : Fin (d + 1) → ℕ} → (((k : Fin (d + 1)) → Fin (n k)) → ℝ) → (Fin d → ℕ) →
      Fin d → ℝ
  | 0, _, _, _ => Fin.elim0
  | _ + 1, _, A, r =>
      let M₀ := modeUnfold 0 A; let U₀ := topLeftBasis M₀ (r 0)
      Fin.cons (‖(1 - U₀ * U₀ᵀ) * M₀‖ ^ 2) (ttSvdStepTailSq (compressMode0 U₀ A) (Fin.tail r))

/-- At `d = 0`, `Matrix.ttSvdStepTailSq A r` is the empty function `Fin.elim0`. -/
@[simp, grind =] theorem ttSvdStepTailSq_zero {n : Fin 1 → ℕ}
    (A : ((k : Fin 1) → Fin (n k)) → ℝ) (r : Fin 0 → ℕ) : ttSvdStepTailSq A r = Fin.elim0 := by rfl

open scoped Matrix.Norms.Frobenius in
private theorem ttSvdStepTailSq_succ {d : ℕ} {n : Fin (d + 2) → ℕ}
    (A : ((k : Fin (d + 2)) → Fin (n k)) → ℝ) (r : Fin (d + 1) → ℕ) :
    ttSvdStepTailSq A r = let M₀ := modeUnfold 0 A; let U₀ := topLeftBasis M₀ (r 0)
      Fin.cons (‖(1 - U₀ * U₀ᵀ) * M₀‖ ^ 2) (ttSvdStepTailSq (compressMode0 U₀ A) (Fin.tail r)) := by
  rfl

end TtSvdConstruction

/-! ### 4. Quasi-optimality, step-wise error identities, and best-approximation existence -/

section QuasiOptimality

/-- Feasibility of sequential TT-SVD: `Matrix.ttSvdApprox A r` has TT-rank at most `r`. -/
theorem hasTTRankAtMost_ttSvdApprox {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    HasTTRankAtMost (ttSvdApprox A r) r := by
  induction d with
  | zero => exact hasTTRankAtMost_fin_zero A r
  | succ d ih =>
    rw [ttSvdApprox_succ]; let U₀ := topLeftBasis (modeUnfold 0 A) (r 0)
    exact hasTTRankAtMost_liftMode0 U₀ (ih (compressMode0 U₀ A) (Fin.tail r))

/-- Every step-wise squared truncation residual `Matrix.ttSvdStepTailSq A r m` is nonnegative. -/
theorem ttSvdStepTailSq_nonneg {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∀ m : Fin d, 0 ≤ ttSvdStepTailSq A r m := by
  induction d with
  | zero => intro m; exact m.elim0
  | succ d ih =>
    intro m; rw [ttSvdStepTailSq_succ]; cases m using Fin.cases with
    | zero => exact sq_nonneg _
    | succ m' => exact ih (compressMode0 (topLeftBasis (modeUnfold 0 A) (r 0)) A) (Fin.tail r) m'

/-- **Exact Pythagorean error identity for TT-SVD**: the squared Frobenius residual
`frobeniusNorm (A - ttSvdApprox A r) ^ 2` equals the sum of the `d` step-wise squared SVD
truncation residuals `∑ m : Fin d, ttSvdStepTailSq A r m`. -/
theorem sq_frobeniusNorm_sub_ttSvdApprox_eq_sum {d : ℕ} {n : Fin (d + 1) → ℕ}
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    frobeniusNorm (A - ttSvdApprox A r) ^ 2 = ∑ m : Fin d, ttSvdStepTailSq A r m := by
  induction d with
  | zero => simp
  | succ d ih =>
    open scoped Matrix.Norms.Frobenius in
    rw [ttSvdApprox_succ, ttSvdStepTailSq_succ]
    let M₀ := modeUnfold 0 A; let U₀ := topLeftBasis M₀ (r 0)
    rw [sq_frobeniusNorm_sub_liftMode0 (isOrthonormalCols_topLeftBasis M₀ (r 0)),
      ih (compressMode0 U₀ A) (Fin.tail r), Fin.sum_univ_succ, Fin.cons_zero]; rfl

/-- **Universal step-wise Mirsky–Eckart–Young lower bound**: for every tensor `B` satisfying
`HasTTRankAtMost B r` and every bond index `m : Fin d`,
`ttSvdStepTailSq A r m ≤ frobeniusNorm (A - B) ^ 2`. -/
theorem ttSvdStepTailSq_le_sq_frobeniusNorm_sub {d : ℕ} {n : Fin (d + 1) → ℕ}
    {A B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} (hB : HasTTRankAtMost B r) :
    ∀ m : Fin d, ttSvdStepTailSq A r m ≤ frobeniusNorm (A - B) ^ 2 := by
  induction d with
  | zero => intro m; exact m.elim0
  | succ d ih =>
    open scoped Matrix.Norms.Frobenius in
    let M₀ := modeUnfold 0 A; let U₀ := topLeftBasis M₀ (r 0)
    have hU₀ : U₀.IsOrthonormalCols := isOrthonormalCols_topLeftBasis M₀ (r 0)
    intro m; rw [ttSvdStepTailSq_succ]
    cases m using Fin.cases with
    | zero =>
      have hBrank : (modeUnfold 0 B).rank ≤ r 0 := by
        rw [← rank_bipartitionUnfold_zero_eq_modeUnfold (Fin.val_zero (d + 1))]; exact hB 0
      have hsub : modeUnfold 0 A - modeUnfold 0 B = modeUnfold 0 (A - B) := by ext; simp
      exact (frobenius_sub_topLeftBasis_proj_sq_le M₀ (modeUnfold 0 B) hBrank).trans_eq
        (by rw [hsub, sq_frobeniusNorm_eq_frobenius_modeUnfold_zero])
    | succ m' =>
      exact (ih (hasTTRankAtMost_compressMode0 U₀ hB) m').trans <| by
        rw [← compressMode0_sub]; exact sq_frobeniusNorm_compressMode0_le hU₀ (A - B)

section DerivedQuasiOptimality
variable {d : ℕ} {n : Fin (d + 1) → ℕ}

/-- Exact square-root Frobenius error formula for `Matrix.ttSvdApprox`. -/
theorem frobeniusNorm_sub_ttSvdApprox_eq_sqrt_sum
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    frobeniusNorm (A - ttSvdApprox A r) = Real.sqrt (∑ m : Fin d, ttSvdStepTailSq A r m) := by
  rw [← sq_frobeniusNorm_sub_ttSvdApprox_eq_sum,
    Real.sqrt_sq (frobeniusNorm_nonneg (A - ttSvdApprox A r))]

/-- Square-root Frobenius error bound for `Matrix.ttSvdApprox` in terms of the step-wise squared
SVD truncation residuals. -/
theorem frobeniusNorm_sub_ttSvdApprox_le_sqrt_sum
    (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    frobeniusNorm (A - ttSvdApprox A r) ≤ Real.sqrt (∑ m : Fin d, ttSvdStepTailSq A r m) :=
  (frobeniusNorm_sub_ttSvdApprox_eq_sqrt_sum A r).le

/-- **Squared Frobenius quasi-optimality of TT-SVD**: for every tensor `B` with TT-rank at most `r`,
`frobeniusNorm (A - ttSvdApprox A r) ^ 2 ≤ d * frobeniusNorm (A - B) ^ 2`. -/
theorem sq_frobeniusNorm_sub_ttSvdApprox_le_mul {A B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ}
    {r : Fin d → ℕ} (hB : HasTTRankAtMost B r) :
    frobeniusNorm (A - ttSvdApprox A r) ^ 2 ≤ (d : ℝ) * frobeniusNorm (A - B) ^ 2 := by
  rw [sq_frobeniusNorm_sub_ttSvdApprox_eq_sum]
  calc ∑ m : Fin d, ttSvdStepTailSq A r m
      ≤ ∑ _m : Fin d, frobeniusNorm (A - B) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ ttSvdStepTailSq_le_sq_frobeniusNorm_sub hB m
    _ = (d : ℝ) * frobeniusNorm (A - B) ^ 2 := by simp

/-- **`√d` Frobenius quasi-optimality of TT-SVD**: for every tensor `B` with TT-rank at most `r`,
`frobeniusNorm (A - ttSvdApprox A r) ≤ √d * frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_ttSvdApprox_le_sqrt_mul {A B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ}
    {r : Fin d → ℕ} (hB : HasTTRankAtMost B r) :
    frobeniusNorm (A - ttSvdApprox A r) ≤ Real.sqrt d * frobeniusNorm (A - B) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact sq_frobeniusNorm_sub_ttSvdApprox_le_mul hB

private theorem isClosed_hasTTRankAtMost (r : Fin d → ℕ) :
    IsClosed {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ | HasTTRankAtMost B r} := by
  have hEq : {B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ | HasTTRankAtMost B r} =
      ⋂ m : Fin d, (bipartitionUnfold (fun k : Fin (d + 1) ↦ k.val ≤ m.val)) ⁻¹'
        {M | M.rank ≤ r m} := by ext B; simp [HasTTRankAtMost]
  rw [hEq]
  refine isClosed_iInter fun m ↦ (isClosed_setOfPred_rank_le (r m)).preimage ?_
  refine continuous_pi fun i₁ ↦ continuous_pi fun i₂ ↦ ?_
  let idx : (j : Fin (d + 1)) → Fin (n j) :=
    fun j ↦ if h : j.val ≤ m.val then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩
  exact (continuous_apply idx : Continuous fun B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ ↦ B idx)

/-- **Existence of a global best TT-rank-`r` Frobenius approximation**: because fixed-bond-rank
prefix unfolding sets are closed in Euclidean tensor space, every tensor `A` admits a minimizer
`B_opt` of `frobeniusNorm (A - ·)` over `{B | HasTTRankAtMost B r}`. -/
theorem exists_best_hasTTRankAtMost (A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    ∃ B_opt : ((k : Fin (d + 1)) → Fin (n k)) → ℝ, HasTTRankAtMost B_opt r ∧
      ∀ B : ((k : Fin (d + 1)) → Fin (n k)) → ℝ,
        HasTTRankAtMost B r → frobeniusNorm (A - B_opt) ≤ frobeniusNorm (A - B) := by
  let e := tensorEuclideanEquiv (ι := Fin (d + 1)) (Θ := fun k ↦ Fin (n k))
  let S : Set (EuclideanSpace ℝ ((k : Fin (d + 1)) → Fin (n k))) :=
    e.symm.toLinearMap ⁻¹' {B | HasTTRankAtMost B r}
  have hS_closed : IsClosed S :=
    (isClosed_hasTTRankAtMost r).preimage e.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨y, hyS, hdist⟩ := hS_closed.exists_infDist_eq_dist
    ⟨0, by simpa [S] using hasTTRankAtMost_zero r⟩ (e A)
  refine ⟨e.symm y, hyS, fun B hB ↦ ?_⟩
  have hle := Metric.infDist_le_dist_of_mem (by simpa [S] using hB : e B ∈ S) (x := e A)
  rw [hdist, dist_eq_norm, dist_eq_norm] at hle
  have h1 : ‖e A - y‖ = frobeniusNorm (A - e.symm y) := by
    rw [← e.apply_symm_apply y, e.symm_apply_apply, ← map_sub, norm_tensorEuclideanEquiv]
  rwa [h1, ← map_sub, norm_tensorEuclideanEquiv] at hle

end DerivedQuasiOptimality
end QuasiOptimality

/-! ### 5. Exactness and concrete `2 × 2 × 2` strict-truncation witnesses -/

section Witnesses
variable {d : ℕ} {n : Fin (d + 1) → ℕ}

/-- Exact recovery: if `A` already has TT-rank at most `r`, then `ttSvdApprox A r = A`. -/
theorem ttSvdApprox_eq_self_of_hasTTRankAtMost
    {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} (hA : HasTTRankAtMost A r) :
    ttSvdApprox A r = A := by
  have hle := sq_frobeniusNorm_sub_ttSvdApprox_le_mul (A := A) hA
  simp only [sub_self, frobeniusNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hle
  exact (sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp
    (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))).symm

/-- The Frobenius residual `frobeniusNorm (A - ttSvdApprox A r)` vanishes if and only if
`HasTTRankAtMost A r`. -/
theorem frobeniusNorm_sub_ttSvdApprox_eq_zero_iff
    {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} :
    frobeniusNorm (A - ttSvdApprox A r) = 0 ↔ HasTTRankAtMost A r :=
  ⟨fun h ↦ by rw [sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp h)]; exact
    hasTTRankAtMost_ttSvdApprox A r,
   fun h ↦ by rw [ttSvdApprox_eq_self_of_hasTTRankAtMost h, sub_self, frobeniusNorm_zero]⟩

/-- The Frobenius truncation error `frobeniusNorm (A - ttSvdApprox A r)` is strictly positive if
and only if `A` does not have TT-rank at most `r`. -/
theorem frobeniusNorm_sub_ttSvdApprox_pos_iff
    {A : ((k : Fin (d + 1)) → Fin (n k)) → ℝ} {r : Fin d → ℕ} :
    0 < frobeniusNorm (A - ttSvdApprox A r) ↔ ¬ HasTTRankAtMost A r := by
  rw [← frobeniusNorm_sub_ttSvdApprox_eq_zero_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (frobeniusNorm_nonneg _) (Ne.symm hne)⟩

/-- Concrete `2 × 2 × 2` (`d = 2`) GHZ diagonal tensor `e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁`, taking
value `1` on constant multi-indices `(0, 0, 0)` and `(1, 1, 1)` and `0` elsewhere. -/
def ghzTensor222 : (Fin 3 → Fin 2) → ℝ := fun I ↦ if I 0 = I 1 ∧ I 1 = I 2 then 1 else 0

/-- Definitional expansion of `Matrix.ghzTensor222`. -/
theorem ghzTensor222_def :
    ghzTensor222 = fun I : Fin 3 → Fin 2 ↦ if I 0 = I 1 ∧ I 1 = I 2 then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem ghzTensor222_apply (I : Fin 3 → Fin 2) :
    ghzTensor222 I = if I 0 = I 1 ∧ I 1 = I 2 then 1 else 0 := by rfl

/-- The first prefix bipartition unfolding (`k ≤ 0`) of `Matrix.ghzTensor222` has exact rank `2`. -/
theorem rank_bipartitionUnfold_zero_ghzTensor222 :
    (bipartitionUnfold (fun k : Fin 3 ↦ k.val ≤ 0) ghzTensor222).rank = 2 := by
  let M := bipartitionUnfold (fun k : Fin 3 ↦ k.val ≤ 0) ghzTensor222
  refine le_antisymm ?_ ?_
  · rw [rank_bipartitionUnfold_zero_eq_modeUnfold rfl]
    exact (modeUnfold 0 ghzTensor222).rank_le_card_height.trans_eq (Fintype.card_fin 2)
  · have hsub : M.submatrix (fun i _ ↦ i) (fun j _ ↦ j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, bipartitionUnfold_apply]
    have hle := M.rank_submatrix_le (fun i _ ↦ i) (fun j _ ↦ j)
    rwa [hsub, rank_one, Fintype.card_fin] at hle

/-- Second prefix bipartition unfolding (`k ≤ 1`) of `Matrix.ghzTensor222` has exact rank `2`. -/
theorem rank_bipartitionUnfold_one_ghzTensor222 :
    (bipartitionUnfold (fun k : Fin 3 ↦ k.val ≤ 1) ghzTensor222).rank = 2 := by
  let M := bipartitionUnfold (fun k : Fin 3 ↦ k.val ≤ 1) ghzTensor222
  refine le_antisymm (M.rank_le_card_width.trans ?_) ?_
  · let ec : ((j : {j : Fin 3 // ¬ j.val ≤ 1}) → Fin 2) ≃ Fin 2 :=
      { toFun := fun g ↦ g ⟨2, by decide⟩, invFun := fun x _ ↦ x
        left_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj ⊢
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ec, Fintype.card_fin]
  · have hsub : M.submatrix (fun i _ ↦ i) (fun j _ ↦ j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, bipartitionUnfold_apply]
    have hle := M.rank_submatrix_le (fun i _ ↦ i) (fun j _ ↦ j)
    rwa [hsub, rank_one, Fintype.card_fin] at hle

/-- `Matrix.ghzTensor222` has TT-rank at most `![2, 2]` (with equality at both bonds). -/
theorem hasTTRankAtMost_ghzTensor222 : HasTTRankAtMost ghzTensor222 ![2, 2] := fun m ↦ by
  fin_cases m <;>
    [exact rank_bipartitionUnfold_zero_ghzTensor222.le;
     exact rank_bipartitionUnfold_one_ghzTensor222.le]

/-- `Matrix.ghzTensor222` does not have TT-rank at most `![1, 1]`. -/
theorem not_hasTTRankAtMost_ghzTensor222_one : ¬ HasTTRankAtMost ghzTensor222 ![1, 1] := fun h ↦ by
  have h0 := h 0
  rw [rank_bipartitionUnfold_zero_eq_modeUnfold (Fin.val_zero 2),
    ← rank_bipartitionUnfold_zero_eq_modeUnfold rfl,
    rank_bipartitionUnfold_zero_ghzTensor222, Matrix.cons_val_zero] at h0; omega

/-- Truncating `Matrix.ghzTensor222` (TT-rank `(2, 2)`) to bond ranks `![1, 1]` via
`Matrix.ttSvdApprox` incurs strictly positive Frobenius error. -/
theorem frobeniusNorm_sub_ttSvdApprox_ghzTensor222_pos :
    0 < frobeniusNorm (ghzTensor222 - ttSvdApprox ghzTensor222 ![1, 1]) :=
  frobeniusNorm_sub_ttSvdApprox_pos_iff.mpr not_hasTTRankAtMost_ghzTensor222_one

/-- Combined non-vacuity and strict-truncation witness on `(Fin 3 → Fin 2) → ℝ`: there exists a
`2 × 2 × 2` real tensor of exact prefix unfolding ranks `(2, 2)` that is recovered with zero error
at bond ranks `![2, 2]` and has strictly positive `ttSvdApprox` Frobenius error at `![1, 1]`. -/
theorem exists_ttRank_two_frobeniusNorm_sub_ttSvdApprox_pos :
    ∃ A : (Fin 3 → Fin 2) → ℝ, HasTTRankAtMost A ![2, 2] ∧
      (∀ m : Fin 2, (bipartitionUnfold (fun k : Fin 3 ↦ k.val ≤ m.val) A).rank = 2) ∧
      ttSvdApprox A ![2, 2] = A ∧ 0 < frobeniusNorm (A - ttSvdApprox A ![1, 1]) :=
  ⟨ghzTensor222, hasTTRankAtMost_ghzTensor222,
    fun m ↦ by fin_cases m <;>
      [exact rank_bipartitionUnfold_zero_ghzTensor222;
       exact rank_bipartitionUnfold_one_ghzTensor222],
    ttSvdApprox_eq_self_of_hasTTRankAtMost hasTTRankAtMost_ghzTensor222,
    frobeniusNorm_sub_ttSvdApprox_ghzTensor222_pos⟩

end Witnesses
end Matrix
