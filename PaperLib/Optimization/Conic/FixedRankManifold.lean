module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Optimization.Conic.SymmetricBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# Fixed-Rank Positive Semidefinite Manifolds, Partial Smoothness, and Rank Identification

This module develops the variational and differential geometry of the fixed-rank strata
`ProperCone.fixedRankPsdSet n r` of the positive semidefinite proper cone `ProperCone.psdCone n`
in `Matrix.SymmFrobenius n`:

1. **Fixed-rank strata**: `ProperCone.fixedRankPsdSet n r`, membership and cone-inclusion API,
   rank-zero singleton `{0}`, and empty strata above `Fintype.card n`.
2. **Normal cone, linear span, relative interior, and strict complementarity**: explicit formula
   for `Optimization.normalCone (psdCone n) X`, linear span `{S | S.toMatrix * X.toMatrix = 0}`,
   relative interior (`intrinsicInterior ℝ`) via `(X - S).toMatrix.PosDef`, and the rank identity
   `X.toMatrix.rank + S.toMatrix.rank = Fintype.card n`.
3. **Analytic Schur-complement slice charts and normal space**: real-analytic (`⊤ : ℕ∞ω`) embedded
   submanifold structure of dimension `r * (r + 1) / 2 + r * (Fintype.card n - r)` on
   `fixedRankPsdSet n r` (`r ≤ Fintype.card n`), and identification of the orthogonal complement
   of `Manifold.submanifoldTangentSubspace` with `{S | S.toMatrix * X.toMatrix = 0}`.
4. **Partial smoothness and rank identification**: inner semicontinuity of the normal cone
   along `fixedRankPsdSet n X.toMatrix.rank`, Lewis convex partial smoothness of
   `Optimization.erealIndicator (psdCone n)`, local rank lower semicontinuity, and eventual rank
   identification under strict complementarity.
5. **Sharpness and non-vacuity witnesses on `Fin 2`**: rank-one partial smoothness and strict
   complementarity at `diag(1, 0)`, paired with the boundary sequence `diag(1, 1/(k+1))` showing
   failure of rank identification when `S ∉ intrinsicInterior ℝ (normalCone (psdCone (Fin 2)) X)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProperCone.fixedRankPsdSet`, `ProperCone.fixedRankPsdSet_def`,
  `ProperCone.mem_fixedRankPsdSet_iff`, `ProperCone.fixedRankPsdSet_subset_psdCone`,
  `ProperCone.fixedRankPsdSet_zero`, `ProperCone.fixedRankPsdSet_eq_empty_of_card_lt`.
- `ProperCone.normalCone_psdCone`, `ProperCone.span_normalCone_psdCone`,
  `ProperCone.mem_intrinsicInterior_normalCone_psdCone_iff`,
  `ProperCone.posDef_sub_iff_rank_add_rank_eq_card_of_mem_normalCone_psdCone`,
  `ProperCone.rank_add_rank_eq_card_of_mem_intrinsicInterior_normalCone_psdCone`.
- `ProperCone.isEmbeddedSubmanifold_fixedRankPsdSet`,
  `ProperCone.orthogonal_submanifoldTangentSubspace_fixedRankPsdSet`.
- `ProperCone.isInnerSemicontinuousWithinAt_normalCone_psdCone`,
  `ProperCone.isPartlySmoothAt_erealIndicator_psdCone`,
  `ProperCone.eventually_rank_ge_of_mem_psdCone`,
  `ProperCone.eventually_rank_eq_of_tendsto_intrinsicInterior_normalCone_psdCone`.
- `ProperCone.exists_rank_one_partlySmooth_and_strict_complementarity_fin_two`,
  `ProperCone.exists_tendsto_normalCone_not_mem_intrinsicInterior_rank_ne_fin_two`.

## References

* Di Hou, Tianyun Tang, Kim-Chuan Toh, *A Low-rank Augmented Lagrangian Method for
  Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization*, arXiv:2512.06359 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal Pointwise Topology

namespace ProperCone

/-! ### 1. Fixed-rank positive semidefinite strata -/

/-- The fixed-rank stratum $\mathcal{M}_r^n = \{Y \in \mathbb{S}_+^n \mid \mathrm{rank}(Y) = r\}$
of symmetric positive semidefinite `n × n` real matrices of rank `r`. -/
def fixedRankPsdSet (n : Type*) [Fintype n] (r : ℕ) : Set (Matrix.SymmFrobenius n) :=
  {Y ∈ psdCone n | Y.toMatrix.rank = r}

/-- Definitional characterization of `ProperCone.fixedRankPsdSet`. -/
theorem fixedRankPsdSet_def (n : Type*) [Fintype n] (r : ℕ) :
    fixedRankPsdSet n r = {Y ∈ psdCone n | Y.toMatrix.rank = r} := by ext Y; rfl

/-- Membership in `ProperCone.fixedRankPsdSet n r` holds iff `Y ∈ psdCone n` and
`Y.toMatrix.rank = r`. -/
@[simp, grind =]
theorem mem_fixedRankPsdSet_iff {n : Type*} [Fintype n] {r : ℕ} {Y : Matrix.SymmFrobenius n} :
    Y ∈ fixedRankPsdSet n r ↔ Y ∈ psdCone n ∧ Y.toMatrix.rank = r := by
  change (Y ∈ psdCone n ∧ Y.toMatrix.rank = r) ↔ _; rfl

/-- Every fixed-rank stratum `ProperCone.fixedRankPsdSet n r` is contained in
`ProperCone.psdCone n`. -/
theorem fixedRankPsdSet_subset_psdCone (n : Type*) [Fintype n] (r : ℕ) :
    fixedRankPsdSet n r ⊆ (psdCone n : Set (Matrix.SymmFrobenius n)) := fun _ hY ↦ hY.1

/-- The rank-zero positive semidefinite stratum `fixedRankPsdSet n 0` is `{0}`. -/
theorem fixedRankPsdSet_zero (n : Type*) [Fintype n] :
    fixedRankPsdSet n 0 = ({0} : Set (Matrix.SymmFrobenius n)) := by
  ext Y
  rw [mem_fixedRankPsdSet_iff, mem_singleton_iff, Matrix.rank_eq_zero_iff,
    Matrix.SymmFrobenius.toMatrix_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (psdCone n).zero_mem, h⟩⟩

/-- When `Fintype.card n < r`, the fixed-rank stratum `fixedRankPsdSet n r` is empty. -/
theorem fixedRankPsdSet_eq_empty_of_card_lt (n : Type*) [Fintype n] {r : ℕ}
    (hr : Fintype.card n < r) : fixedRankPsdSet n r = ∅ := by
  ext Y
  simp only [mem_fixedRankPsdSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hrank
  have hle : Y.toMatrix.rank ≤ Fintype.card n := Matrix.rank_le_card_width Y.toMatrix
  omega

/-! ### 2. Orthogonal range-kernel block coordinates -/

private abbrev BlockTang (r q : ℕ) := Matrix.SymmFrobenius (Fin r) × (Fin r → Fin q → ℝ)

private abbrev BlockSpace (r q : ℕ) := BlockTang r q × Matrix.SymmFrobenius (Fin q)

private lemma trace_fromBlocks {r q : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin q) ℝ) (C : Matrix (Fin q) (Fin r) ℝ)
    (D : Matrix (Fin q) (Fin q) ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma finrank_symmFrobenius (n : Type*) [Fintype n] :
    Module.finrank ℝ (Matrix.SymmFrobenius n) = Fintype.card n * (Fintype.card n + 1) / 2 := by
  classical
  let e : Matrix.SymmFrobenius n ≃ₗ[ℝ] (Sym2 n → ℝ) :=
    { toFun := fun X ↦ Sym2.lift ⟨fun i j ↦ X.toMatrix i j, fun i j ↦ X.isSymm_toMatrix.apply j i⟩
      map_add' := fun _ _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
      map_smul' := fun _ _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z
      invFun := fun v ↦ Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ v s(i, j))
        (by ext i j; simp [Sym2.eq_swap])
      left_inv := fun _ ↦ Matrix.SymmFrobenius.toMatrix_injective (by ext i j; rfl)
      right_inv := fun _ ↦ funext fun z ↦ Sym2.ind (fun _ _ ↦ rfl) z }
  rw [e.finrank_eq, Module.finrank_pi, Sym2.card, Nat.choose_two_right]
  simp [Nat.mul_comm]

private lemma finrank_symmFrobenius_fin (m : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin m)) = m * (m + 1) / 2 := by
  simpa using finrank_symmFrobenius (Fin m)

private lemma symm_dim_split {m r : ℕ} (hr : r ≤ m) :
    (r * (r + 1) / 2 + r * (m - r)) + (m - r) * (m - r + 1) / 2 = m * (m + 1) / 2 := by
  set q := m - r
  have hmq : m = r + q := by omega
  rw [hmq]
  have h2 (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  apply Nat.mul_left_cancel zero_lt_two
  calc 2 * (r * (r + 1) / 2 + r * q + q * (q + 1) / 2)
    _ = 2 * (r * (r + 1) / 2) + 2 * (r * q) + 2 * (q * (q + 1) / 2) := by ring
    _ = r * (r + 1) + 2 * (r * q) + q * (q + 1) := by rw [h2 r, h2 q]
    _ = (r + q) * (r + q + 1) := by ring
    _ = 2 * ((r + q) * (r + q + 1) / 2) := (h2 (r + q)).symm

private noncomputable def euclidEnd {n : Type*} [Fintype n] (X : Matrix.SymmFrobenius n) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun u := WithLp.toLp 2 (X.toMatrix *ᵥ u.ofLp)
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]

private lemma inner_euclidEnd_left {n : Type*} [Fintype n] (X : Matrix.SymmFrobenius n)
    (u v : EuclideanSpace ℝ n) : ⟪euclidEnd X u, v⟫_ℝ = ⟪u, euclidEnd X v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change v.ofLp ⬝ᵥ (X.toMatrix *ᵥ u.ofLp) = (X.toMatrix *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, ← X.transpose_toMatrix, Matrix.vecMul_transpose,
    X.transpose_toMatrix]

private lemma orthogonal_range_euclidEnd {n : Type*} [Fintype n] (X : Matrix.SymmFrobenius n) :
    (LinearMap.range (euclidEnd X))ᗮ = LinearMap.ker (euclidEnd X) := by
  ext v; rw [Submodule.mem_orthogonal]
  refine ⟨fun hv ↦ ?_, fun hv w hw ↦ ?_⟩
  · rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℝ)]
    have h0 := hv (euclidEnd X (euclidEnd X v)) ⟨euclidEnd X v, rfl⟩
    rwa [inner_euclidEnd_left] at h0
  · obtain ⟨u, rfl⟩ := hw
    rw [inner_euclidEnd_left, LinearMap.mem_ker.mp hv, inner_zero_right]

private lemma exists_ortho_block_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    ∃ (Q : Matrix n (Fin X.toMatrix.rank ⊕ Fin (Fintype.card n - X.toMatrix.rank)) ℝ)
      (A₀ : Matrix.SymmFrobenius (Fin X.toMatrix.rank)),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A₀.toMatrix.PosDef ∧
      Qᵀ * X.toMatrix * Q = Matrix.fromBlocks A₀.toMatrix 0 0 0 := by
  let eRange : LinearMap.range (euclidEnd X) ≃ₗ[ℝ] LinearMap.range X.toMatrix.mulVecLin :=
    { toFun := fun w ↦ ⟨w.val.ofLp, by
        obtain ⟨u, hu⟩ := w.property; exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.val, by
        obtain ⟨v, hv⟩ := y.property; exact ⟨WithLp.toLp 2 v, congrArg (WithLp.toLp 2) hv⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hr_eq : Module.finrank ℝ (LinearMap.range (euclidEnd X)) = X.toMatrix.rank :=
    eRange.finrank_eq.trans X.toMatrix.finrank_range_mulVecLin
  have hk_eq : Module.finrank ℝ (LinearMap.ker (euclidEnd X)) =
      Fintype.card n - X.toMatrix.rank := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range (euclidEnd X))
    rw [orthogonal_range_euclidEnd, hr_eq, finrank_euclideanSpace] at hsum; omega
  obtain ⟨bR, -⟩ : ∃ b : OrthonormalBasis (Fin X.toMatrix.rank) ℝ
      (LinearMap.range (euclidEnd X)), True :=
    ⟨(stdOrthonormalBasis ℝ _).reindex (finCongr hr_eq), trivial⟩
  obtain ⟨bK, -⟩ : ∃ b : OrthonormalBasis (Fin (Fintype.card n - X.toMatrix.rank)) ℝ
      (LinearMap.ker (euclidEnd X)), True :=
    ⟨(stdOrthonormalBasis ℝ _).reindex (finCongr hk_eq), trivial⟩
  let b : (Fin X.toMatrix.rank ⊕ Fin (Fintype.card n - X.toMatrix.rank)) → EuclideanSpace ℝ n :=
    Sum.elim (fun i ↦ (bR i : EuclideanSpace ℝ n)) (fun j ↦ (bK j : EuclideanSpace ℝ n))
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro α β
    have horth (i) (j) : ⟪(bR i : EuclideanSpace ℝ n), (bK j : EuclideanSpace ℝ n)⟫_ℝ = 0 := by
      have hj : (bK j : EuclideanSpace ℝ n) ∈ (LinearMap.range (euclidEnd X))ᗮ := by
        rw [orthogonal_range_euclidEnd]; exact (bK j).property
      exact (Submodule.mem_orthogonal _ _).mp hj _ (bR i).property
    cases α with
    | inl i₁ => cases β with
      | inl i₂ => simpa [b] using (orthonormal_iff_ite.mp bR.orthonormal) i₁ i₂
      | inr j₂ => simpa [b] using horth i₁ j₂
    | inr j₁ => cases β with
      | inl i₂ => simpa [b, real_inner_comm] using horth i₂ j₁
      | inr j₂ => simpa [b] using (orthonormal_iff_ite.mp bK.orthonormal) j₁ j₂
  let Q : Matrix n (Fin X.toMatrix.rank ⊕ Fin (Fintype.card n - X.toMatrix.rank)) ℝ :=
    Matrix.of fun k α ↦ (b α).ofLp k
  have hQtQ : Qᵀ * Q = 1 := by
    ext α β
    have h := (orthonormal_iff_ite.mp hon) α β
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hle : X.toMatrix.rank ≤ Fintype.card n := Matrix.rank_le_card_width X.toMatrix
  have hcard : Fintype.card (Fin X.toMatrix.rank ⊕ Fin (Fintype.card n - X.toMatrix.rank)) =
      Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hQQt : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ hcard).mp hQtQ
  have hQXQ_symm : (Qᵀ * X.toMatrix * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc]
  let A₀ : Matrix.SymmFrobenius (Fin X.toMatrix.rank) :=
    Matrix.SymmFrobenius.ofIsSymm (Qᵀ * X.toMatrix * Q).toBlocks₁₁ <| by
      ext i j; exact congrFun (congrFun hQXQ_symm (Sum.inl i)) (Sum.inl j)
  have hker_col (α) (j : Fin (Fintype.card n - X.toMatrix.rank)) :
      (Qᵀ * X.toMatrix * Q) α (Sum.inr j) = 0 := by
    have hj : X.toMatrix *ᵥ (bK j : EuclideanSpace ℝ n).ofLp = 0 :=
      congrArg WithLp.ofLp (LinearMap.mem_ker.mp (bK j).property)
    have hmul : X.toMatrix * Q = Matrix.of fun k β ↦ (X.toMatrix *ᵥ (b β).ofLp) k := by
      ext k β; simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.mul_assoc, hmul]; simp [Matrix.mul_apply, b, hj]
  have hQXQ : Qᵀ * X.toMatrix * Q = Matrix.fromBlocks A₀.toMatrix 0 0 0 := by
    ext α β; cases α with
    | inl i => cases β with
      | inl _ => rfl
      | inr j => simpa using hker_col (Sum.inl i) j
    | inr j => cases β with
      | inl i' =>
        rw [hQXQ_symm.apply (Sum.inl i') (Sum.inr j), hker_col (Sum.inl i') j]; rfl
      | inr j' => simpa using hker_col (Sum.inr j) j'
  have hA₀_pd : A₀.toMatrix.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos A₀.isHermitian_toMatrix fun u hu ↦ ?_
    let vR : LinearMap.range (euclidEnd X) := ∑ i, u i • bR i
    let v : EuclideanSpace ℝ n := (vR : EuclideanSpace ℝ n)
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hli := Fintype.linearIndependent_iff.mp bR.toBasis.linearIndependent u
      rw [OrthonormalBasis.coe_toBasis] at hli
      exact hu (funext (hli (Subtype.ext hv0)))
    have hQv : Q *ᵥ Sum.elim u 0 = v.ofLp := by
      ext k
      simp only [Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.of_apply, b, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, v, vR,
        Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hquad : star u ⬝ᵥ (A₀.toMatrix *ᵥ u) = v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
      rw [star_trivial]
      have hfb : Sum.elim u 0 ⬝ᵥ ((Qᵀ * X.toMatrix * Q) *ᵥ Sum.elim u 0) =
          u ⬝ᵥ (A₀.toMatrix *ᵥ u) := by
        rw [hQXQ, Matrix.fromBlocks_mulVec]; simp [dotProduct, Fintype.sum_sum_type]
      rw [← hfb, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hQv]
    rw [hquad]
    have hpsd : X.toMatrix.PosSemidef := mem_psdCone_iff.mp hX
    have hnn : 0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v.ofLp
    refine lt_of_le_of_ne hnn fun heq ↦ hv_ne ?_
    have hzero : X.toMatrix *ᵥ v.ofLp = 0 :=
      (hpsd.dotProduct_mulVec_zero_iff (x := v.ofLp)).mp
        (by simpa only [star_trivial] using heq.symm)
    have hv_ker : v ∈ LinearMap.ker (euclidEnd X) := by
      rw [LinearMap.mem_ker]; ext k; exact congrFun hzero k
    rw [← orthogonal_range_euclidEnd] at hv_ker
    exact inner_self_eq_zero (𝕜 := ℝ).mp ((Submodule.mem_orthogonal _ _).mp hv_ker v vR.property)
  exact ⟨Q, A₀, hQtQ, hQQt, hA₀_pd, hQXQ⟩

private def conjMat {n : Type*} [Fintype n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (M : Matrix n n ℝ) :
    Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ := Qᵀ * M * Q

private def unjMat {n : Type*} {r q : ℕ} (Q : Matrix n (Fin r ⊕ Fin q) ℝ)
    (N : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) : Matrix n n ℝ := Q * N * Qᵀ

private lemma unjMat_conjMat {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQQt : Q * Qᵀ = 1) (M : Matrix n n ℝ) :
    unjMat Q (conjMat Q M) = M := by
  dsimp only [unjMat, conjMat]
  calc Q * (Qᵀ * M * Q) * Qᵀ = (Q * Qᵀ) * M * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]

private lemma conjMat_unjMat {n : Type*} [Fintype n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1)
    (N : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ) : conjMat Q (unjMat Q N) = N := by
  dsimp only [unjMat, conjMat]
  calc Qᵀ * (Q * N * Qᵀ) * Q = (Qᵀ * Q) * N * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = N := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]

private lemma conjMat_mul {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQQt : Q * Qᵀ = 1) (M₁ M₂ : Matrix n n ℝ) :
    conjMat Q (M₁ * M₂) = conjMat Q M₁ * conjMat Q M₂ := by
  dsimp only [conjMat]
  calc Qᵀ * (M₁ * M₂) * Q = Qᵀ * (M₁ * (Q * Qᵀ) * M₂) * Q := by rw [hQQt, Matrix.mul_one]
    _ = (Qᵀ * M₁ * Q) * (Qᵀ * M₂ * Q) := by simp only [Matrix.mul_assoc]

private lemma trace_conjMat {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQQt : Q * Qᵀ = 1) (M : Matrix n n ℝ) :
    (conjMat Q M).trace = M.trace := by
  dsimp only [conjMat]; rw [Matrix.trace_mul_cycle Qᵀ M Q, hQQt, Matrix.one_mul]

private lemma isSymm_conjMat {n : Type*} [Fintype n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (conjMat Q M).IsSymm := by
  rw [Matrix.IsSymm, conjMat, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma isSymm_unjMat {n : Type*} {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) {N : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ}
    (hN : N.IsSymm) : (unjMat Q N).IsSymm := by
  rw [Matrix.IsSymm, unjMat, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hN.eq, Matrix.mul_assoc]

private lemma posSemidef_conjMat_iff {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQQt : Q * Qᵀ = 1) {M : Matrix n n ℝ} :
    (conjMat Q M).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := h.mul_mul_conjTranspose_same Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    change (unjMat Q (conjMat Q M)).PosSemidef at hu; rwa [unjMat_conjMat hQQt M] at hu
  · have hc := h.conjTranspose_mul_mul_same Q
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hc

private lemma posDef_conjMat_iff {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {M : Matrix n n ℝ} : (conjMat Q M).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinj : Function.Injective Q.vecMul := fun u v huv ↦ by
      simpa only [Matrix.vecMul_vecMul, hQQt, Matrix.vecMul_one] using congrArg (· ᵥ* Qᵀ) huv
    have hu := h.mul_mul_conjTranspose_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    change (unjMat Q (conjMat Q M)).PosDef at hu; rwa [unjMat_conjMat hQQt M] at hu
  · have hinj : Function.Injective Q.mulVec := fun u v huv ↦ by
      simpa only [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] using congrArg (Qᵀ *ᵥ ·) huv
    have hc := h.conjTranspose_mul_mul_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hc

private lemma rank_conjMat {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (M : Matrix n n ℝ) : (conjMat Q M).rank = M.rank := by
  let eDom : (Fin r ⊕ Fin q → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := Q.mulVecLin, map_add' := map_add _, map_smul' := map_smul _
      invFun := Qᵀ.mulVecLin
      left_inv := fun v ↦ by
        change Qᵀ *ᵥ (Q *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        change Q *ᵥ (Qᵀ *ᵥ w) = w; rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec] }
  have hcomp : (conjMat Q M).mulVecLin =
      eDom.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ eDom.toLinearMap :=
    LinearMap.ext fun v ↦ funext fun α ↦ by
      change ((Qᵀ * M * Q) *ᵥ v) α = (Qᵀ *ᵥ (M *ᵥ (Q *ᵥ v))) α
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

private lemma isSymm_toBlocks₁₁ {r q : ℕ} {N : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ}
    (hN : N.IsSymm) : N.toBlocks₁₁.IsSymm := by
  ext i i'; exact hN.apply (Sum.inl i) (Sum.inl i')

private lemma isSymm_toBlocks₂₂ {r q : ℕ} {N : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ}
    (hN : N.IsSymm) : N.toBlocks₂₂.IsSymm := by
  ext j j'; exact hN.apply (Sum.inr j) (Sum.inr j')

private lemma isSymm_fromBlocks_symm {r q : ℕ} (A : Matrix.SymmFrobenius (Fin r))
    (B : Fin r → Fin q → ℝ) (D : Matrix.SymmFrobenius (Fin q)) :
    (Matrix.fromBlocks A.toMatrix (Matrix.of B) (Matrix.of B)ᵀ D.toMatrix).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, A.transpose_toMatrix, D.transpose_toMatrix,
    Matrix.transpose_transpose]

private noncomputable def blockFwd {n : Type*} [Fintype n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (Y : Matrix.SymmFrobenius n) : BlockSpace r q :=
  ((Matrix.SymmFrobenius.ofIsSymm (conjMat Q Y.toMatrix).toBlocks₁₁
      (isSymm_toBlocks₁₁ (isSymm_conjMat Q Y.isSymm_toMatrix)),
    fun i j ↦ (conjMat Q Y.toMatrix).toBlocks₁₂ i j),
   Matrix.SymmFrobenius.ofIsSymm (conjMat Q Y.toMatrix).toBlocks₂₂
      (isSymm_toBlocks₂₂ (isSymm_conjMat Q Y.isSymm_toMatrix)))

private noncomputable def blockInv {n : Type*} {r q : ℕ} (Q : Matrix n (Fin r ⊕ Fin q) ℝ)
    (p : BlockSpace r q) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm
    (unjMat Q (Matrix.fromBlocks p.1.1.toMatrix (Matrix.of p.1.2)
      (Matrix.of p.1.2)ᵀ p.2.toMatrix))
    (isSymm_unjMat Q (isSymm_fromBlocks_symm p.1.1 p.1.2 p.2))

private lemma toMatrix_blockInv {n : Type*} {r q : ℕ} (Q : Matrix n (Fin r ⊕ Fin q) ℝ)
    (p : BlockSpace r q) : (blockInv Q p).toMatrix =
      unjMat Q (Matrix.fromBlocks p.1.1.toMatrix (Matrix.of p.1.2)
        (Matrix.of p.1.2)ᵀ p.2.toMatrix) := rfl

private noncomputable def blockLE {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Matrix.SymmFrobenius n ≃ₗ[ℝ] BlockSpace r q where
  toFun := blockFwd Q
  map_add' Y₁ Y₂ := Prod.ext
    (Prod.ext
      (by ext i i'; simp [blockFwd, conjMat, Matrix.mul_add, Matrix.add_mul, Matrix.toBlocks₁₁])
      (by ext i j; simp [blockFwd, conjMat, Matrix.mul_add, Matrix.add_mul, Matrix.toBlocks₁₂]))
    (by ext j j'; simp [blockFwd, conjMat, Matrix.mul_add, Matrix.add_mul, Matrix.toBlocks₂₂])
  map_smul' c Y := Prod.ext
    (Prod.ext (by ext i i'; simp [blockFwd, conjMat, Matrix.toBlocks₁₁])
      (by ext i j; simp [blockFwd, conjMat, Matrix.toBlocks₁₂]))
    (by ext j j'; simp [blockFwd, conjMat, Matrix.toBlocks₂₂])
  invFun := blockInv Q
  left_inv Y := Matrix.SymmFrobenius.toMatrix_injective <| by
    rw [toMatrix_blockInv]; dsimp only [blockFwd]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    have h21 : (conjMat Q Y.toMatrix).toBlocks₂₁ = (conjMat Q Y.toMatrix).toBlocks₁₂ᵀ := by
      ext j i; exact (isSymm_conjMat Q Y.isSymm_toMatrix).apply (Sum.inl i) (Sum.inr j)
    have hof : Matrix.of (fun i j ↦ (conjMat Q Y.toMatrix).toBlocks₁₂ i j) =
        (conjMat Q Y.toMatrix).toBlocks₁₂ := rfl
    rw [hof, ← h21, Matrix.fromBlocks_toBlocks, unjMat_conjMat hQQt]
  right_inv p := by
    have hconj : conjMat Q (blockInv Q p).toMatrix =
        Matrix.fromBlocks p.1.1.toMatrix (Matrix.of p.1.2) (Matrix.of p.1.2)ᵀ p.2.toMatrix := by
      rw [toMatrix_blockInv, conjMat_unjMat hQtQ]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · apply Matrix.SymmFrobenius.toMatrix_injective
      change (conjMat Q (blockInv Q p).toMatrix).toBlocks₁₁ = p.1.1.toMatrix; rw [hconj]; rfl
    · ext i j; change (conjMat Q (blockInv Q p).toMatrix).toBlocks₁₂ i j = p.1.2 i j
      rw [hconj]; rfl
    · apply Matrix.SymmFrobenius.toMatrix_injective
      change (conjMat Q (blockInv Q p).toMatrix).toBlocks₂₂ = p.2.toMatrix; rw [hconj]; rfl

private noncomputable def blockCLE {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Matrix.SymmFrobenius n ≃L[ℝ] BlockSpace r q :=
  (blockLE Q hQtQ hQQt).toContinuousLinearEquiv

private lemma conjMat_eq_fromBlocks_blockCLE {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (Y : Matrix.SymmFrobenius n) : conjMat Q Y.toMatrix =
      Matrix.fromBlocks (blockCLE Q hQtQ hQQt Y).1.1.toMatrix
        (Matrix.of (blockCLE Q hQtQ hQQt Y).1.2) (Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)ᵀ
        (blockCLE Q hQtQ hQQt Y).2.toMatrix := by
  have hY : Y = blockInv Q (blockCLE Q hQtQ hQQt Y) :=
    ((blockCLE Q hQtQ hQQt).symm_apply_apply Y).symm
  conv_lhs => rw [hY]
  rw [toMatrix_blockInv, conjMat_unjMat hQtQ]

private lemma blockCLE_of_conjMat {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {X : Matrix.SymmFrobenius n} {A₀ : Matrix.SymmFrobenius (Fin r)}
    (hQXQ : conjMat Q X.toMatrix = Matrix.fromBlocks A₀.toMatrix 0 0 0) :
    blockCLE Q hQtQ hQQt X = ((A₀, 0), 0) := by
  apply (blockCLE Q hQtQ hQQt).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; apply Matrix.SymmFrobenius.toMatrix_injective
  have hrhs : ((blockCLE Q hQtQ hQQt).symm ((A₀, 0), 0)).toMatrix =
      unjMat Q (Matrix.fromBlocks A₀.toMatrix 0 0 0) := by
    change (blockInv Q ((A₀, 0), 0)).toMatrix = _; rw [toMatrix_blockInv]
    have h0 : Matrix.of (0 : Fin r → Fin q → ℝ) = 0 := rfl
    rw [h0, Matrix.transpose_zero, map_zero]
  rw [hrhs, ← hQXQ, unjMat_conjMat hQQt]

private noncomputable def kerEmbed {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    Matrix.SymmFrobenius (Fin q) →ₗᵢ[ℝ] Matrix.SymmFrobenius n :=
  { (blockLE Q hQtQ hQQt).symm.toLinearMap.comp
      (LinearMap.inr ℝ (BlockTang r q) (Matrix.SymmFrobenius (Fin q))) with
    norm_map' := fun D ↦ by
      have hc : conjMat Q (blockInv Q ((0, 0), D)).toMatrix =
          Matrix.fromBlocks 0 0 0 D.toMatrix := by
        rw [toMatrix_blockInv, conjMat_unjMat hQtQ]
        have h0 : Matrix.of (0 : Fin r → Fin q → ℝ) = 0 := rfl
        rw [h0, Matrix.transpose_zero, map_zero]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.norm_sq_eq_trace_sq,
        ← trace_conjMat hQQt, conjMat_mul hQQt]
      change (conjMat Q (blockInv Q ((0, 0), D)).toMatrix *
        conjMat Q (blockInv Q ((0, 0), D)).toMatrix).trace = _
      rw [hc, Matrix.fromBlocks_multiply, trace_fromBlocks]; simp }

private lemma conjMat_kerEmbed {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (D : Matrix.SymmFrobenius (Fin q)) :
    conjMat Q (kerEmbed Q hQtQ hQQt D).toMatrix = Matrix.fromBlocks 0 0 0 D.toMatrix := by
  change conjMat Q (blockInv Q ((0, 0), D)).toMatrix = _
  rw [toMatrix_blockInv, conjMat_unjMat hQtQ]
  have h0 : Matrix.of (0 : Fin r → Fin q → ℝ) = 0 := rfl
  rw [h0, Matrix.transpose_zero, map_zero]

private lemma blockCLE_kerEmbed {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (D : Matrix.SymmFrobenius (Fin q)) :
    blockCLE Q hQtQ hQQt (kerEmbed Q hQtQ hQQt D) = ((0, 0), D) :=
  (blockCLE Q hQtQ hQQt).apply_symm_apply ((0, 0), D)

private lemma mul_eq_zero_iff_mem_range_kerEmbed {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {X S : Matrix.SymmFrobenius n} {A₀ : Matrix.SymmFrobenius (Fin r)}
    (hA₀ : A₀.toMatrix.PosDef)
    (hQXQ : conjMat Q X.toMatrix = Matrix.fromBlocks A₀.toMatrix 0 0 0) :
    S.toMatrix * X.toMatrix = 0 ↔ S ∈ Set.range (kerEmbed Q hQtQ hQQt) := by
  have hAdet : IsUnit A₀.toMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₀.isUnit
  refine ⟨fun hSX ↦ ?_, ?_⟩
  · have hprod : conjMat Q S.toMatrix * conjMat Q X.toMatrix = 0 := by
      rw [← conjMat_mul hQQt, hSX]; simp [conjMat]
    rw [conjMat_eq_fromBlocks_blockCLE hQtQ hQQt S, hQXQ, Matrix.fromBlocks_multiply] at hprod
    simp only [Matrix.mul_zero, add_zero] at hprod
    have h11 : (blockCLE Q hQtQ hQQt S).1.1 = 0 := Matrix.SymmFrobenius.toMatrix_injective <| by
      have h : (blockCLE Q hQtQ hQQt S).1.1.toMatrix * A₀.toMatrix = 0 :=
        congrArg Matrix.toBlocks₁₁ hprod
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one,
        Matrix.zero_mul, map_zero] using congrArg (· * A₀.toMatrix⁻¹) h
    have h21 : (Matrix.of (blockCLE Q hQtQ hQQt S).1.2)ᵀ = 0 := by
      have h : (Matrix.of (blockCLE Q hQtQ hQQt S).1.2)ᵀ * A₀.toMatrix = 0 :=
        congrArg Matrix.toBlocks₂₁ hprod
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one,
        Matrix.zero_mul] using congrArg (· * A₀.toMatrix⁻¹) h
    have h12 : (blockCLE Q hQtQ hQQt S).1.2 = 0 := by
      ext i j; simpa using congrFun (congrFun h21 j) i
    refine ⟨(blockCLE Q hQtQ hQQt S).2, (blockCLE Q hQtQ hQQt).injective ?_⟩
    rw [blockCLE_kerEmbed hQtQ hQQt]
    exact Prod.ext (Prod.ext h11.symm h12.symm) rfl
  · rintro ⟨D, rfl⟩
    rw [← unjMat_conjMat hQQt ((kerEmbed Q hQtQ hQQt D).toMatrix * X.toMatrix),
      conjMat_mul hQQt, conjMat_kerEmbed hQtQ hQQt, hQXQ, Matrix.fromBlocks_multiply]
    simp [unjMat]

/-! ### 3. Normal cone of `psdCone n`, relative interior, and strict complementarity -/

/-- At any `X ∈ psdCone n`, the convex normal cone `Optimization.normalCone (psdCone n) X`
consists of symmetric matrices `S` with `-S ∈ psdCone n` and `S.toMatrix * X.toMatrix = 0`. -/
theorem normalCone_psdCone {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n}
    (hX : X ∈ psdCone n) :
    Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X =
      {S : Matrix.SymmFrobenius n | -S ∈ psdCone n ∧ S.toMatrix * X.toMatrix = 0} := by
  ext S; rw [Optimization.mem_normalCone_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨hnegS, hmul⟩ ↦ ⟨hX, fun Y hY ↦ ?_⟩⟩
  · have h0 : 0 ≤ ⟪S, X⟫_ℝ := by simpa using hle 0 (psdCone n).zero_mem
    have h2 : ⟪S, X⟫_ℝ ≤ 0 := by
      have h := hle ((2 : ℝ) • X) ((psdCone n).smul_mem hX (by positivity))
      rwa [two_smul, add_sub_cancel_right] at h
    have hSX : ⟪S, X⟫_ℝ = 0 := le_antisymm h2 h0
    have hnegS : -S ∈ psdCone n := by
      rw [mem_psdCone_iff_forall_inner_nonneg]; intro Y hY
      have h := hle (Y + X) ((psdCone n).add_mem hY hX)
      rw [add_sub_cancel_right] at h; rw [inner_neg_left]; linarith
    have hmul : (-S).toMatrix * X.toMatrix = 0 :=
      (inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone hX hnegS).mp
        (by rw [inner_neg_right, real_inner_comm, hSX, neg_zero])
    rw [map_neg, Matrix.neg_mul, neg_eq_zero] at hmul
    exact ⟨hnegS, hmul⟩
  · have hSX : ⟪S, X⟫_ℝ = 0 := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, hmul, Matrix.trace_zero]
    have hSY : ⟪S, Y⟫_ℝ ≤ 0 := by
      have := inner_nonneg_of_mem_psdCone hnegS hY; rw [inner_neg_left] at this; linarith
    rw [inner_sub_right, hSX, sub_zero]; exact hSY

private lemma normalCone_eq_image_kerEmbed {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n)
    {A₀ : Matrix.SymmFrobenius (Fin r)} (hA₀ : A₀.toMatrix.PosDef)
    (hQXQ : conjMat Q X.toMatrix = Matrix.fromBlocks A₀.toMatrix 0 0 0) :
    Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X =
      kerEmbed Q hQtQ hQQt '' (-(psdCone (Fin q) : Set (Matrix.SymmFrobenius (Fin q)))) := by
  rw [normalCone_psdCone hX]; ext S
  refine ⟨fun ⟨hnegS, hSX⟩ ↦ ?_, ?_⟩
  · obtain ⟨D, rfl⟩ := (mul_eq_zero_iff_mem_range_kerEmbed hQtQ hQQt hA₀ hQXQ).mp hSX
    refine ⟨D, ?_, rfl⟩
    rw [Set.mem_neg, SetLike.mem_coe, mem_psdCone_iff]
    have hpsd := (posSemidef_conjMat_iff hQQt).mpr (mem_psdCone_iff.mp hnegS)
    rw [← map_neg (kerEmbed Q hQtQ hQQt), conjMat_kerEmbed hQtQ hQQt] at hpsd
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (-D).isHermitian_toMatrix fun v ↦ by
      simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
        hpsd.dotProduct_mulVec_nonneg (Sum.elim 0 v)
  · rintro ⟨D, hD, rfl⟩
    refine ⟨?_, (mul_eq_zero_iff_mem_range_kerEmbed hQtQ hQQt hA₀ hQXQ).mpr ⟨D, rfl⟩⟩
    rw [mem_psdCone_iff, ← posSemidef_conjMat_iff hQQt, ← map_neg (kerEmbed Q hQtQ hQQt),
      conjMat_kerEmbed hQtQ hQQt]
    have hDpsd : (-D).toMatrix.PosSemidef := mem_psdCone_iff.mp (Set.mem_neg.mp hD)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, (-D).conjTranspose_toMatrix]; simp
    · simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
        hDpsd.dotProduct_mulVec_nonneg (w ∘ Sum.inr)

/-- For `X ∈ psdCone n`, the linear span of `Optimization.normalCone (psdCone n) X` in
`Matrix.SymmFrobenius n` equals `{S | S.toMatrix * X.toMatrix = 0}`. -/
theorem span_normalCone_psdCone {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n}
    (hX : X ∈ psdCone n) :
    (Submodule.span ℝ (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X) :
      Set (Matrix.SymmFrobenius n)) =
      {S : Matrix.SymmFrobenius n | S.toMatrix * X.toMatrix = 0} := by
  classical
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hX
  have hspan : Submodule.span ℝ
      ((kerEmbed Q hQtQ hQQt).toLinearMap ''
        (-(psdCone (Fin (Fintype.card n - X.toMatrix.rank)) : Set _))) =
      LinearMap.range (kerEmbed Q hQtQ hQQt).toLinearMap := by
    rw [← Submodule.map_span, Submodule.span_neg, (isSolid_psdCone _).span_eq_top,
      Submodule.map_top]
  rw [normalCone_eq_image_kerEmbed hQtQ hQQt hX hA₀ hQXQ, ← LinearIsometry.coe_toLinearMap, hspan]
  ext S; simp [mul_eq_zero_iff_mem_range_kerEmbed hQtQ hQQt hA₀ hQXQ]

private lemma posDef_sub_kerEmbed_iff {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {X : Matrix.SymmFrobenius n} {A₀ : Matrix.SymmFrobenius (Fin r)}
    (hA₀ : A₀.toMatrix.PosDef)
    (hQXQ : conjMat Q X.toMatrix = Matrix.fromBlocks A₀.toMatrix 0 0 0)
    (D : Matrix.SymmFrobenius (Fin q)) :
    (X - kerEmbed Q hQtQ hQQt D).toMatrix.PosDef ↔ (-D).toMatrix.PosDef := by
  have hsub : conjMat Q (X - kerEmbed Q hQtQ hQQt D).toMatrix =
      Matrix.fromBlocks A₀.toMatrix 0 0 (-D).toMatrix := by
    rw [map_sub]; dsimp only [conjMat]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← conjMat, ← conjMat, hQXQ, conjMat_kerEmbed hQtQ hQQt]
    ext α β; cases α <;> cases β <;> simp
  rw [← posDef_conjMat_iff hQtQ hQQt, hsub]
  refine ⟨fun h ↦ ?_, fun hD_pd ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (-D).isHermitian_toMatrix fun v hv ↦ ?_
    have hne : Sum.elim (0 : Fin r → ℝ) v ≠ 0 :=
      fun h0 ↦ hv (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j))
    simpa [Matrix.fromBlocks_mulVec, star_trivial, dotProduct, Fintype.sum_sum_type] using
      h.dotProduct_mulVec_pos hne
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, A₀.conjTranspose_toMatrix,
        (-D).conjTranspose_toMatrix]; simp
    · have hsplit : star w ⬝ᵥ (Matrix.fromBlocks A₀.toMatrix 0 0 (-D).toMatrix *ᵥ w) =
          star (w ∘ Sum.inl) ⬝ᵥ (A₀.toMatrix *ᵥ (w ∘ Sum.inl)) +
            star (w ∘ Sum.inr) ⬝ᵥ ((-D).toMatrix *ᵥ (w ∘ Sum.inr)) := by
        simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hsplit]
      by_cases h1 : w ∘ Sum.inl = 0
      · have h2 : w ∘ Sum.inr ≠ 0 :=
          fun h2 ↦ hw (by rw [← Sum.elim_comp_inl_inr w, h1, h2]; simp)
        exact add_pos_of_nonneg_of_pos
          (hA₀.posSemidef.dotProduct_mulVec_nonneg _) (hD_pd.dotProduct_mulVec_pos h2)
      · exact add_pos_of_pos_of_nonneg
          (hA₀.dotProduct_mulVec_pos h1) (hD_pd.posSemidef.dotProduct_mulVec_nonneg _)

/-- Relative-interior characterization of `Optimization.normalCone (psdCone n) X` via positive
definiteness: for `X ∈ psdCone n`, `S` lies in `intrinsicInterior ℝ (normalCone (psdCone n) X)`
if and only if `S ∈ normalCone (psdCone n) X` and `(X - S).toMatrix.PosDef`. -/
theorem mem_intrinsicInterior_normalCone_psdCone_iff {n : Type*} [Fintype n]
    {X S : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    S ∈ intrinsicInterior ℝ
        (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X) ↔
      S ∈ Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X ∧
        (X - S).toMatrix.PosDef := by
  classical
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hX
  let q := Fintype.card n - X.toMatrix.rank
  let Kq : Set (Matrix.SymmFrobenius (Fin q)) := psdCone (Fin q)
  have hneg_int : interior (-Kq) = -interior Kq := by
    have hneg_eq : -Kq = ⇑(Homeomorph.neg (Matrix.SymmFrobenius (Fin q))) '' Kq := by ext D; simp
    rw [hneg_eq, ← Homeomorph.image_interior]; ext D; simp
  have hri_neg : intrinsicInterior ℝ (-Kq) = -interior Kq := by
    rw [Set.intrinsicInterior_eq_interior_of_nonempty_interior
      (hneg_int ▸ (isSolid_psdCone (Fin q)).interior_nonempty.neg), hneg_int]
  have himg : intrinsicInterior ℝ
      (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X) =
      kerEmbed Q hQtQ hQQt '' (-interior Kq) := by
    rw [normalCone_eq_image_kerEmbed hQtQ hQQt hX hA₀ hQXQ]
    change intrinsicInterior ℝ ((kerEmbed Q hQtQ hQQt).toAffineIsometry '' (-Kq)) = _
    rw [AffineIsometry.intrinsicInterior_image, hri_neg]; rfl
  rw [himg]
  refine ⟨?_, fun ⟨hS_mem, hXS_pd⟩ ↦ ?_⟩
  · rintro ⟨D, hD, rfl⟩
    have hD_pd : (-D).toMatrix.PosDef := mem_interior_psdCone_iff.mp (Set.mem_neg.mp hD)
    refine ⟨?_, (posDef_sub_kerEmbed_iff hQtQ hQQt hA₀ hQXQ D).mpr hD_pd⟩
    rw [normalCone_eq_image_kerEmbed hQtQ hQQt hX hA₀ hQXQ]
    exact ⟨D, Set.mem_neg.mpr (interior_subset (Set.mem_neg.mp hD)), rfl⟩
  · rw [normalCone_eq_image_kerEmbed hQtQ hQQt hX hA₀ hQXQ] at hS_mem
    obtain ⟨D, _, rfl⟩ := hS_mem
    exact ⟨D, Set.mem_neg.mpr (mem_interior_psdCone_iff.mpr
      ((posDef_sub_kerEmbed_iff hQtQ hQQt hA₀ hQXQ D).mp hXS_pd)), rfl⟩

/-- **Rank characterization of strict complementarity**: for any
`S ∈ Optimization.normalCone (psdCone n) X`, `(X - S).toMatrix.PosDef` holds if and only if
`X.toMatrix.rank + S.toMatrix.rank = Fintype.card n`. -/
theorem posDef_sub_iff_rank_add_rank_eq_card_of_mem_normalCone_psdCone
    {n : Type*} [Fintype n] {X S : Matrix.SymmFrobenius n}
    (hS : S ∈ Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X) :
    (X - S).toMatrix.PosDef ↔ X.toMatrix.rank + S.toMatrix.rank = Fintype.card n := by
  classical
  have hle : X.toMatrix.rank ≤ Fintype.card n := Matrix.rank_le_card_width X.toMatrix
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hS.1
  rw [normalCone_eq_image_kerEmbed hQtQ hQQt hS.1 hA₀ hQXQ] at hS
  obtain ⟨D, hD, rfl⟩ := hS
  have hD_psd : (-D).toMatrix.PosSemidef := mem_psdCone_iff.mp (Set.mem_neg.mp hD)
  have hS_rank : (kerEmbed Q hQtQ hQQt D).toMatrix.rank = (-D).toMatrix.rank := by
    rw [← rank_conjMat hQtQ hQQt, conjMat_kerEmbed hQtQ hQQt,
      Matrix.rank_fromBlocks_zero₁₂_zero₂₁, Matrix.rank_zero, zero_add, map_neg, Matrix.rank_neg]
  rw [posDef_sub_kerEmbed_iff hQtQ hQQt hA₀ hQXQ D, hS_rank, hD_psd.posDef_iff_isUnit,
    ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.rank_eq_card_iff_mulVec_injective,
    Fintype.card_fin]; omega

/-- **Strict complementarity rank identity**: for `X ∈ psdCone n` and
`S ∈ intrinsicInterior ℝ (Optimization.normalCone (psdCone n) X)`,
`X.toMatrix.rank + S.toMatrix.rank = Fintype.card n`. -/
theorem rank_add_rank_eq_card_of_mem_intrinsicInterior_normalCone_psdCone
    {n : Type*} [Fintype n] {X S : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n)
    (hS : S ∈ intrinsicInterior ℝ
      (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X)) :
    X.toMatrix.rank + S.toMatrix.rank = Fintype.card n := by
  obtain ⟨hS_mem, hpd⟩ := (mem_intrinsicInterior_normalCone_psdCone_iff hX).mp hS
  exact (posDef_sub_iff_rank_add_rank_eq_card_of_mem_normalCone_psdCone hS_mem).mp hpd

/-! ### 4. Analytic Schur-complement slice chart, submanifold structure, and normal space -/

private noncomputable def symmPartCLM (q : ℕ) :
    (Fin q → Fin q → ℝ) →L[ℝ] Matrix.SymmFrobenius (Fin q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.SymmFrobenius.ofIsSymm
        ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ))
        (by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
              Matrix.transpose_transpose, add_comm])
      map_add' := fun _ _ ↦ Matrix.SymmFrobenius.toMatrix_injective
        (by ext i j; simp [Function.swap]; ring)
      map_smul' := fun _ _ ↦ Matrix.SymmFrobenius.toMatrix_injective
        (by ext i j; simp [Function.swap]; ring) }

private lemma symmPartCLM_of_isSymm {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.IsSymm) :
    symmPartCLM q (fun i j ↦ M i j) = Matrix.SymmFrobenius.ofIsSymm M hM := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext i j
  change ((1 / 2 : ℝ) • (Matrix.of (fun a b ↦ M a b) + (Matrix.of (fun a b ↦ M a b))ᵀ)) i j =
    M i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have hij : M i j = M j i := hM.apply j i; linarith

private noncomputable def rawSchurMap (r q : ℕ) (p : BlockTang r q) : Fin q → Fin q → ℝ :=
  fun j₁ j₂ ↦ ∑ i₁ : Fin r, ∑ i₂ : Fin r, (p.2 i₁ j₁ * p.1.toMatrix⁻¹ i₁ i₂) * p.2 i₂ j₂

private noncomputable def schurMap (r q : ℕ) (p : BlockTang r q) : Matrix.SymmFrobenius (Fin q) :=
  symmPartCLM q (rawSchurMap r q p)

private lemma toMatrix_schurMap {r q : ℕ} (p : BlockTang r q) :
    (schurMap r q p).toMatrix = (Matrix.of p.2)ᵀ * p.1.toMatrix⁻¹ * Matrix.of p.2 := by
  have hinv_symm : p.1.toMatrix⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, p.1.transpose_toMatrix]
  have hM : ((Matrix.of p.2)ᵀ * p.1.toMatrix⁻¹ * Matrix.of p.2).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hinv_symm.eq, Matrix.mul_assoc]
  have hraw : rawSchurMap r q p =
      fun j₁ j₂ ↦ ((Matrix.of p.2)ᵀ * p.1.toMatrix⁻¹ * Matrix.of p.2) j₁ j₂ := by
    ext j₁ j₂; simp only [rawSchurMap, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul]; rw [Finset.sum_comm]
  rw [schurMap, hraw, symmPartCLM_of_isSymm hM, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

private noncomputable def symmCoordCLM {r : ℕ} (i₁ i₂ : Fin r) :
    Matrix.SymmFrobenius (Fin r) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun A ↦ A.toMatrix i₁ i₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private noncomputable def rectCoordCLM {r q : ℕ} (i : Fin r) (j : Fin q) :
    (Fin r → Fin q → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun B ↦ B i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma contDiff_det_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {M : E → Matrix (Fin r) (Fin r) ℝ}
    (hM : ∀ i₁ i₂, ContDiff ℝ (⊤ : ℕ∞ω) (fun x ↦ M x i₁ i₂)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x ↦ (M x).det) := by
  have hfun : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M x (σ i) i := by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]; exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hM (σ i) i)

private lemma contDiffOn_inv_entry {r q : ℕ} (i₁ i₂ : Fin r) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (fun p : BlockTang r q ↦ p.1.toMatrix⁻¹ i₁ i₂)
      {p | p.1 ∈ interior (psdCone (Fin r) : Set _)} := by
  let U : Set (BlockTang r q) := {p | p.1 ∈ interior (psdCone (Fin r) : Set _)}
  have hcoord (a b : Fin r) : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : BlockTang r q ↦ p.1.toMatrix a b) :=
    (symmCoordCLM a b).contDiff.comp contDiff_fst
  have hdet : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : BlockTang r q ↦ p.1.toMatrix.det) :=
    contDiff_det_matrix hcoord
  have hadj : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : BlockTang r q ↦ p.1.toMatrix.adjugate i₁ i₂) := by
    have hfun : (fun p : BlockTang r q ↦ p.1.toMatrix.adjugate i₁ i₂) =
        fun p ↦ (p.1.toMatrix.updateRow i₂ (Pi.single i₁ 1)).det :=
      funext fun p ↦ Matrix.adjugate_apply p.1.toMatrix i₁ i₂
    rw [hfun]; refine contDiff_det_matrix fun a b ↦ ?_
    by_cases ha : a = i₂
    · subst ha; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne ha]; exact hcoord a b
  have hdet_ne : ∀ p ∈ U, p.1.toMatrix.det ≠ 0 := fun p hp ↦ by
    have hpd : p.1.toMatrix.PosDef := mem_interior_psdCone_iff.mp hp
    exact hpd.posSemidef.posDef_iff_det_ne_zero.mp hpd
  exact ((hdet.contDiffOn.inv hdet_ne).mul hadj.contDiffOn).congr fun p _ ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Pi.inv_apply]

private lemma contDiffOn_schurMap (r q : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (schurMap r q) {p | p.1 ∈ interior (psdCone (Fin r) : Set _)} := by
  have hB (i : Fin r) (j : Fin q) : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : BlockTang r q ↦ p.2 i j) :=
    (rectCoordCLM i j).contDiff.comp contDiff_snd
  refine (symmPartCLM q).contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]; intro j₁; rw [contDiffOn_pi]; intro j₂
  exact ContDiffOn.sum fun i₁ _ ↦ ContDiffOn.sum fun i₂ _ ↦
    ((hB i₁ j₁).contDiffOn.mul (contDiffOn_inv_entry i₁ i₂)).mul (hB i₂ j₂).contDiffOn

private lemma hasFDerivAt_schurMap_zero {r q : ℕ} {A₀ : Matrix.SymmFrobenius (Fin r)}
    (hA₀ : A₀ ∈ interior (psdCone (Fin r) : Set _)) :
    HasFDerivAt (schurMap r q)
      (0 : BlockTang r q →L[ℝ] Matrix.SymmFrobenius (Fin q)) (A₀, 0) := by
  have hU_open : IsOpen {p : BlockTang r q | p.1 ∈ interior (psdCone (Fin r) : Set _)} :=
    isOpen_interior.preimage continuous_fst
  have hB (i : Fin r) (j : Fin q) :
      DifferentiableAt ℝ (fun p : BlockTang r q ↦ p.2 i j) (A₀, 0) :=
    ((rectCoordCLM i j).comp
      (ContinuousLinearMap.snd ℝ (Matrix.SymmFrobenius (Fin r))
        (Fin r → Fin q → ℝ))).differentiableAt
  have hentry (j₁ j₂ : Fin q) :
      HasFDerivAt (fun p : BlockTang r q ↦ rawSchurMap r q p j₁ j₂)
        (0 : BlockTang r q →L[ℝ] ℝ) (A₀, 0) := by
    have hp₀ : (A₀, (0 : Fin r → Fin q → ℝ)).1 ∈ interior (psdCone (Fin r) : Set _) := hA₀
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin r))) fun i₁ _ ↦
      HasFDerivAt.sum (u := (Finset.univ : Finset (Fin r))) fun i₂ _ ↦ by
        have hinv_diff : DifferentiableAt ℝ
            (fun p : BlockTang r q ↦ p.1.toMatrix⁻¹ i₁ i₂) (A₀, 0) :=
          ((contDiffOn_inv_entry i₁ i₂).contDiffAt
            (hU_open.mem_nhds hp₀)).differentiableAt (by simp)
        simpa using ((hB i₁ j₁).mul hinv_diff).hasFDerivAt.mul (hB i₂ j₂).hasFDerivAt
    have hfn : (∑ i₁ : Fin r, ∑ i₂ : Fin r,
        ((fun p : BlockTang r q ↦ p.2 i₁ j₁) * fun p ↦ p.1.toMatrix⁻¹ i₁ i₂) *
          fun p ↦ p.2 i₂ j₂) = (fun p ↦ rawSchurMap r q p j₁ j₂) := by
      ext p; simp [rawSchurMap]
    rw [hfn, Finset.sum_const_zero, Finset.sum_const_zero] at hsum; exact hsum
  have hj₁ (j₁ : Fin q) : HasFDerivAt (fun p : BlockTang r q ↦ rawSchurMap r q p j₁)
      (0 : BlockTang r q →L[ℝ] (Fin q → ℝ)) (A₀, 0) := by
    simpa using hasFDerivAt_pi.mpr (hentry j₁)
  have hraw : HasFDerivAt (rawSchurMap r q)
      (0 : BlockTang r q →L[ℝ] (Fin q → Fin q → ℝ)) (A₀, 0) := by
    simpa using hasFDerivAt_pi.mpr hj₁
  have hcomp := (symmPartCLM q).hasFDerivAt.comp (A₀, 0) hraw
  rw [ContinuousLinearMap.comp_zero] at hcomp; exact hcomp

private noncomputable def schurDiffeo (r q : ℕ) :
    OpenPartialHomeomorph (BlockSpace r q) (BlockSpace r q) :=
  have hschur_cont : ContinuousOn (fun w : BlockSpace r q ↦ schurMap r q w.1)
      {w | w.1.1 ∈ interior (psdCone (Fin r) : Set _)} :=
    (contDiffOn_schurMap r q).continuousOn.comp continuous_fst.continuousOn fun _ hw ↦ hw
  { toFun := fun w ↦ (w.1, w.2 - schurMap r q w.1)
    invFun := fun w ↦ (w.1, w.2 + schurMap r q w.1)
    source := {w | w.1.1 ∈ interior (psdCone (Fin r) : Set _)}
    target := {w | w.1.1 ∈ interior (psdCone (Fin r) : Set _)}
    map_source' := fun _ hw ↦ hw, map_target' := fun _ hw ↦ hw
    left_inv' := fun w _ ↦ Prod.ext rfl (sub_add_cancel w.2 _)
    right_inv' := fun w _ ↦ Prod.ext rfl (add_sub_cancel_right w.2 _)
    open_source := isOpen_interior.preimage (continuous_fst.comp continuous_fst)
    open_target := isOpen_interior.preimage (continuous_fst.comp continuous_fst)
    continuousOn_toFun :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.sub hschur_cont)
    continuousOn_invFun :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add hschur_cont) }

private lemma contDiffOn_schurDiffeo (r q : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (schurDiffeo r q) (schurDiffeo r q).source ∧
      ContDiffOn ℝ (⊤ : ℕ∞ω) (schurDiffeo r q).symm (schurDiffeo r q).target := by
  have hschur : ContDiffOn ℝ (⊤ : ℕ∞ω)
      (fun w : BlockSpace r q ↦ schurMap r q w.1) (schurDiffeo r q).source :=
    (contDiffOn_schurMap r q).comp contDiff_fst.contDiffOn fun _ hw ↦ hw
  exact ⟨contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub hschur),
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add hschur)⟩

private noncomputable def fixedRankSliceChart {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    OpenPartialHomeomorph (Matrix.SymmFrobenius n) (BlockSpace r q) :=
  (blockCLE Q hQtQ hQQt).toHomeomorph.toOpenPartialHomeomorph.trans (schurDiffeo r q)

private lemma fixedRankSliceChart_source_iff {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (Y : Matrix.SymmFrobenius n) :
    Y ∈ (fixedRankSliceChart Q hQtQ hQQt).source ↔
      (blockCLE Q hQtQ hQQt Y).1.1 ∈ interior (psdCone (Fin r) : Set _) := by
  simp [fixedRankSliceChart, schurDiffeo]

private lemma rank_eq_add_schur_on_sliceChart_source {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {Y : Matrix.SymmFrobenius n} (hY : Y ∈ (fixedRankSliceChart Q hQtQ hQQt).source) :
    Y.toMatrix.rank = r + ((fixedRankSliceChart Q hQtQ hQQt Y).2).toMatrix.rank := by
  have hA_unit : IsUnit (blockCLE Q hQtQ hQQt Y).1.1.toMatrix :=
    (mem_interior_psdCone_iff.mp ((fixedRankSliceChart_source_iff hQtQ hQQt Y).mp hY)).isUnit
  rw [← rank_conjMat hQtQ hQQt Y.toMatrix, conjMat_eq_fromBlocks_blockCLE hQtQ hQQt Y,
    Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hA_unit, Fintype.card_fin]
  congr 2; change (blockCLE Q hQtQ hQQt Y).2.toMatrix - _ =
    ((blockCLE Q hQtQ hQQt Y).2 - schurMap r q (blockCLE Q hQtQ hQQt Y).1).toMatrix
  rw [map_sub, toMatrix_schurMap]

private lemma isSliceChart_fixedRankSliceChart {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    TauCeti.IsSliceChart (fixedRankSliceChart Q hQtQ hQQt)
      (Set.univ ×ˢ ({0} : Set (Matrix.SymmFrobenius (Fin q)))) (fixedRankPsdSet n r) := by
  refine TauCeti.isSliceChart_iff.mpr fun Y hY ↦ ?_
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, mem_fixedRankPsdSet_iff]
  have hA_pd : (blockCLE Q hQtQ hQQt Y).1.1.toMatrix.PosDef :=
    mem_interior_psdCone_iff.mp ((fixedRankSliceChart_source_iff hQtQ hQQt Y).mp hY)
  let _ : Invertible (blockCLE Q hQtQ hQQt Y).1.1.toMatrix := hA_pd.isUnit.invertible
  have hpsd_iff : Y ∈ psdCone n ↔ (fixedRankSliceChart Q hQtQ hQQt Y).2 ∈ psdCone (Fin q) := by
    rw [mem_psdCone_iff, ← posSemidef_conjMat_iff hQQt,
      conjMat_eq_fromBlocks_blockCLE hQtQ hQQt Y]
    have htr : (Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)ᵀ =
        (Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)ᴴ :=
      (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
    rw [htr, hA_pd.fromBlocks₁₁, ← htr, mem_psdCone_iff]; change _ ↔
      ((blockCLE Q hQtQ hQQt Y).2 - schurMap r q (blockCLE Q hQtQ hQQt Y).1).toMatrix.PosSemidef
    rw [map_sub, toMatrix_schurMap]
  have hrank := rank_eq_add_schur_on_sliceChart_source hQtQ hQQt hY
  refine ⟨fun ⟨_, hrY⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hrY] at hrank
    exact Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp (Matrix.rank_eq_zero_iff.mp (by omega))
  · exact ⟨hpsd_iff.mpr (h0 ▸ (psdCone _).zero_mem),
      by rw [hrank, h0, map_zero, Matrix.rank_zero, add_zero]⟩

private lemma contMDiffOn_fixedRankSliceChart {n : Type*} [Fintype n] [DecidableEq n]
    {r q : ℕ} {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    ContMDiffOn 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, BlockSpace r q) (⊤ : ℕ∞ω)
      (fixedRankSliceChart Q hQtQ hQQt) (fixedRankSliceChart Q hQtQ hQQt).source ∧
    ContMDiffOn 𝓘(ℝ, BlockSpace r q) 𝓘(ℝ, Matrix.SymmFrobenius n) (⊤ : ℕ∞ω)
      (fixedRankSliceChart Q hQtQ hQQt).symm (fixedRankSliceChart Q hQtQ hQQt).target := by
  obtain ⟨hf, hg⟩ := contDiffOn_schurDiffeo r q
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞ω) (fixedRankSliceChart Q hQtQ hQQt)
      (fixedRankSliceChart Q hQtQ hQQt).source := by
    change ContDiffOn ℝ (⊤ : ℕ∞ω) (schurDiffeo r q ∘ blockCLE Q hQtQ hQQt) _
    exact hf.comp (blockCLE Q hQtQ hQQt).contDiff.contDiffOn fun _ hy ↦
      (fixedRankSliceChart_source_iff hQtQ hQQt _).mp hy
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞ω) (fixedRankSliceChart Q hQtQ hQQt).symm
      (fixedRankSliceChart Q hQtQ hQQt).target := by
    change ContDiffOn ℝ (⊤ : ℕ∞ω) ((blockCLE Q hQtQ hQQt).symm ∘ (schurDiffeo r q).symm) _
    exact (blockCLE Q hQtQ hQQt).symm.contDiff.contDiffOn.comp
      (hg.mono fun _ hw ↦ hw.1) fun _ _ ↦ mem_univ _
  exact ⟨h1.contMDiffOn, h2.contMDiffOn⟩

/-- For every `r ≤ Fintype.card n`, the fixed-rank positive semidefinite stratum
`fixedRankPsdSet n r` is a real-analytic (`⊤ : ℕ∞ω`) embedded submanifold of
`Matrix.SymmFrobenius n` of dimension `r * (r + 1) / 2 + r * (Fintype.card n - r)`. -/
theorem isEmbeddedSubmanifold_fixedRankPsdSet (n : Type*) [Fintype n] {r : ℕ}
    (hr : r ≤ Fintype.card n) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix.SymmFrobenius n) ⊤
      (r * (r + 1) / 2 + r * (Fintype.card n - r)) (fixedRankPsdSet n r) := by
  classical
  let q := Fintype.card n - r
  have hd : Module.finrank ℝ (BlockTang r q) = r * (r + 1) / 2 + r * q := by
    rw [Module.finrank_prod, finrank_symmFrobenius_fin]; simp [Module.finrank_pi_fintype]
  have hdim : Module.finrank ℝ (BlockTang r q) + Module.finrank ℝ (Matrix.SymmFrobenius (Fin q)) =
      Module.finrank ℝ (Matrix.SymmFrobenius n) := by
    rw [hd, finrank_symmFrobenius_fin q, finrank_symmFrobenius n]; exact symm_dim_split hr
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := BlockTang r q)
    (G := Matrix.SymmFrobenius (Fin q)) hd hdim fun Y hY ↦ ?_
  obtain ⟨hY_psd, hrY⟩ := mem_fixedRankPsdSet_iff.mp hY; subst hrY
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQYQ⟩ := exists_ortho_block_decomp hY_psd
  obtain ⟨he, hesymm⟩ := contMDiffOn_fixedRankSliceChart hQtQ hQQt
  refine ⟨fixedRankSliceChart Q hQtQ hQQt, ?_, isSliceChart_fixedRankSliceChart hQtQ hQQt,
    he, hesymm⟩
  rw [fixedRankSliceChart_source_iff, blockCLE_of_conjMat hQtQ hQQt hQYQ]
  exact mem_interior_psdCone_iff.mpr hA₀

/-- At any `X ∈ psdCone n`, the orthogonal complement of the intrinsic tangent subspace of
`fixedRankPsdSet n X.toMatrix.rank` at `X` in `Matrix.SymmFrobenius n` equals
`{S | S.toMatrix * X.toMatrix = 0}`. -/
theorem orthogonal_submanifoldTangentSubspace_fixedRankPsdSet {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    ((Submodule.orthogonal (E := Matrix.SymmFrobenius n)
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius n)
          (fixedRankPsdSet n X.toMatrix.rank) X)) : Set (Matrix.SymmFrobenius n)) =
      {S : Matrix.SymmFrobenius n | S.toMatrix * X.toMatrix = 0} := by
  classical
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hX
  let r := X.toMatrix.rank; let q := Fintype.card n - r
  let F := BlockTang r q; let G := Matrix.SymmFrobenius (Fin q)
  have hX_src : X ∈ (fixedRankSliceChart Q hQtQ hQQt).source := by
    rw [fixedRankSliceChart_source_iff, blockCLE_of_conjMat hQtQ hQQt hQXQ]
    exact mem_interior_psdCone_iff.mpr hA₀
  have hX_mem : X ∈ fixedRankPsdSet n r := mem_fixedRankPsdSet_iff.mpr ⟨hX, rfl⟩
  obtain ⟨he, hesymm⟩ := contMDiffOn_fixedRankSliceChart hQtQ hQQt
  have htan := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv
    (I := 𝓘(ℝ, Matrix.SymmFrobenius n)) (F := F) (G := G) (r := (⊤ : ℕ∞ω))
    le_top hX_src hX_mem (isSliceChart_fixedRankSliceChart hQtQ hQQt) he hesymm
  let L₁ : Matrix.SymmFrobenius n →L[ℝ] F :=
    (ContinuousLinearMap.fst ℝ F G).comp (blockCLE Q hQtQ hQQt).toContinuousLinearMap
  let L₂ : Matrix.SymmFrobenius n →L[ℝ] G :=
    (ContinuousLinearMap.snd ℝ F G).comp (blockCLE Q hQtQ hQQt).toContinuousLinearMap
  have h0 : HasFDerivAt (schurMap r q) (0 : F →L[ℝ] G) (L₁ X) := by
    change HasFDerivAt (schurMap r q) (0 : F →L[ℝ] G) (blockCLE Q hQtQ hQQt X).1
    rw [congrArg Prod.fst (blockCLE_of_conjMat hQtQ hQQt hQXQ)]
    exact hasFDerivAt_schurMap_zero (mem_interior_psdCone_iff.mpr hA₀)
  have hschur_deriv := h0.comp X L₁.hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hschur_deriv
  have hsnd_deriv : HasFDerivAt
      (fun Y : Matrix.SymmFrobenius n ↦ (fixedRankSliceChart Q hQtQ hQQt Y).2) L₂ X := by
    have hs := L₂.hasFDerivAt (x := X).sub hschur_deriv; rw [sub_zero] at hs; exact hs
  have he_mdiff : MDifferentiableAt 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, F × G)
      (fixedRankSliceChart Q hQtQ hQQt) X :=
    (he.contMDiffAt ((fixedRankSliceChart Q hQtQ hQQt).open_source.mem_nhds
      hX_src)).mdifferentiableAt (by simp)
  have hg_mf : mfderiv 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, G)
      (fun Y ↦ (fixedRankSliceChart Q hQtQ hQQt Y).2) X =
      (ContinuousLinearMap.snd ℝ F G).comp
        (mfderiv 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, F × G) (fixedRankSliceChart Q hQtQ hQQt) X) :=
    ((ContinuousLinearMap.snd ℝ F G).hasMFDerivAt.comp X he_mdiff.hasMFDerivAt).mfderiv
  let T : Submodule ℝ (Matrix.SymmFrobenius n) :=
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius n) (fixedRankPsdSet n r) X
  have hmem_tan (H : Matrix.SymmFrobenius n) : H ∈ T ↔ (blockCLE Q hQtQ hQQt H).2 = 0 := by
    change H ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius n)
      (fixedRankPsdSet n r) X ↔ _; rw [htan]
    have happ : ((ContinuousLinearMap.snd ℝ F G).comp
        (mfderiv 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, F × G)
          (fixedRankSliceChart Q hQtQ hQQt) X)) H = L₂ H :=
      (DFunLike.congr_fun hg_mf H).symm.trans
        (DFunLike.congr_fun hsnd_deriv.hasMFDerivAt.mfderiv H)
    change ((ContinuousLinearMap.snd ℝ F G).comp
      (mfderiv 𝓘(ℝ, Matrix.SymmFrobenius n) 𝓘(ℝ, F × G)
        (fixedRankSliceChart Q hQtQ hQQt) X)) H = 0 ↔ _; rw [happ]; rfl
  change (Tᗮ : Set (Matrix.SymmFrobenius n)) = _; ext S
  rw [SetLike.mem_coe, Submodule.mem_orthogonal, Set.mem_ofPred_eq,
    mul_eq_zero_iff_mem_range_kerEmbed hQtQ hQQt hA₀ hQXQ]
  refine ⟨fun hS ↦ ?_, ?_⟩
  · let H : Matrix.SymmFrobenius n :=
      (blockCLE Q hQtQ hQQt).symm ((blockCLE Q hQtQ hQQt S).1, 0)
    have h0' : ⟪H, S⟫_ℝ = 0 := hS H ((hmem_tan H).mpr (by simp [H]))
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, ← trace_conjMat hQQt, conjMat_mul hQQt,
      conjMat_eq_fromBlocks_blockCLE hQtQ hQQt H, conjMat_eq_fromBlocks_blockCLE hQtQ hQQt S,
      ContinuousLinearEquiv.apply_symm_apply] at h0'
    rw [map_zero, Matrix.fromBlocks_multiply, trace_fromBlocks, Matrix.trace_add] at h0'
    simp only [Matrix.zero_mul, add_zero] at h0'
    let A₁ := (blockCLE Q hQtQ hQQt S).1.1; let B₁ := (blockCLE Q hQtQ hQQt S).1.2
    change (A₁.toMatrix * A₁.toMatrix).trace + (Matrix.of B₁ * (Matrix.of B₁)ᵀ).trace +
      ((Matrix.of B₁)ᵀ * Matrix.of B₁).trace = 0 at h0'
    have htrB : (Matrix.of B₁ * (Matrix.of B₁)ᵀ).trace = ∑ i, ∑ j, (B₁ i j) ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [← A₁.norm_sq_eq_trace_sq, Matrix.trace_mul_comm (Matrix.of B₁)ᵀ, htrB] at h0'
    have hsum_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin q, (B₁ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_nn : 0 ≤ ‖A₁‖ ^ 2 := sq_nonneg _
    have hA1_zero : A₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hB1_zero : B₁ = 0 := by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith : ∑ i, ∑ j, (B₁ i j) ^ 2 = 0)
      ext i j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sq_nonneg _).mp (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j))
    refine ⟨(blockCLE Q hQtQ hQQt S).2, (blockCLE Q hQtQ hQQt).injective ?_⟩
    rw [blockCLE_kerEmbed hQtQ hQQt]; exact Prod.ext (Prod.ext hA1_zero.symm hB1_zero.symm) rfl
  · rintro ⟨D, rfl⟩ H hH
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, ← trace_conjMat hQQt, conjMat_mul hQQt,
      conjMat_eq_fromBlocks_blockCLE hQtQ hQQt H, conjMat_kerEmbed hQtQ hQQt, (hmem_tan H).mp hH,
      map_zero, Matrix.fromBlocks_multiply, trace_fromBlocks]; simp

/-! ### 5. Lewis partial smoothness and finite-step rank identification -/

private lemma continuousAt_sum_fin {E : Type*} [TopologicalSpace E] :
    ∀ {m : ℕ} {f : Fin m → E → ℝ} {x : E}, (∀ k, ContinuousAt (f k) x) →
      ContinuousAt (fun y ↦ ∑ k : Fin m, f k y) x
  | 0, _, _, _ => by simp [continuousAt_const]
  | m + 1, f, _, hf => by
      simp only [Fin.sum_univ_castSucc]
      exact (continuousAt_sum_fin fun k ↦ hf k.castSucc).add (hf (Fin.last m))

private noncomputable def normalLift {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    (Q : Matrix n (Fin r ⊕ Fin q) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (DStar : Matrix.SymmFrobenius (Fin q)) (Y : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n :=
  let C : Matrix (Fin r) (Fin q) ℝ :=
    -((blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)
  (blockCLE Q hQtQ hQQt).symm
    ((symmPartCLM r (fun i₁ i₂ ↦ (C * DStar.toMatrix * Cᵀ) i₁ i₂),
      fun i j ↦ (C * DStar.toMatrix) i j), DStar)

private lemma conjMat_normalLift {n : Type*} [Fintype n] [DecidableEq n] {r q : ℕ}
    {Q : Matrix n (Fin r ⊕ Fin q) ℝ} (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (DStar : Matrix.SymmFrobenius (Fin q)) (Y : Matrix.SymmFrobenius n) :
    let C := -((blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)
    let M : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ := Matrix.fromBlocks 0 C 0 1
    conjMat Q (normalLift Q hQtQ hQQt DStar Y).toMatrix =
      M * Matrix.fromBlocks 0 0 0 DStar.toMatrix * Mᵀ := by
  intro C M
  have hp : blockCLE Q hQtQ hQQt (normalLift Q hQtQ hQQt DStar Y) =
      ((symmPartCLM r (fun i₁ i₂ ↦ (C * DStar.toMatrix * Cᵀ) i₁ i₂),
        fun i j ↦ (C * DStar.toMatrix) i j), DStar) :=
    (blockCLE Q hQtQ hQQt).apply_symm_apply _
  rw [conjMat_eq_fromBlocks_blockCLE hQtQ hQQt, hp]
  have hC_symm : (C * DStar.toMatrix * Cᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      DStar.transpose_toMatrix, Matrix.mul_assoc]
  have h11 : (symmPartCLM r (fun i₁ i₂ ↦ (C * DStar.toMatrix * Cᵀ) i₁ i₂)).toMatrix =
      C * DStar.toMatrix * Cᵀ := by
    rw [symmPartCLM_of_isSymm hC_symm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have h12 : Matrix.of (fun i j ↦ (C * DStar.toMatrix) i j) = C * DStar.toMatrix := rfl
  have hM_tr : Mᵀ = Matrix.fromBlocks 0 0 Cᵀ 1 := by
    dsimp only [M]; rw [Matrix.fromBlocks_transpose]; simp
  rw [h11, h12, hM_tr]; dsimp only [M]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_mul, DStar.transpose_toMatrix, Matrix.mul_assoc]

/-- For every `X ∈ psdCone n`, the normal cone mapping `Optimization.normalCone (psdCone n)` is
inner semicontinuous within `fixedRankPsdSet n X.toMatrix.rank` at `X`. -/
theorem isInnerSemicontinuousWithinAt_normalCone_psdCone {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    Optimization.IsInnerSemicontinuousWithinAt
      (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)))
      (fixedRankPsdSet n X.toMatrix.rank) X := by
  classical
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hX
  rw [Optimization.isInnerSemicontinuousWithinAt_iff]
  intro SStar hSStar V hV
  rw [normalCone_eq_image_kerEmbed hQtQ hQQt hX hA₀ hQXQ] at hSStar
  obtain ⟨DStar, hDStar, rfl⟩ := hSStar
  have hD_psd : (-DStar).toMatrix.PosSemidef := mem_psdCone_iff.mp (Set.mem_neg.mp hDStar)
  let r := X.toMatrix.rank; let q := Fintype.card n - r
  have hX_src : X ∈ (fixedRankSliceChart Q hQtQ hQQt).source := by
    rw [fixedRankSliceChart_source_iff, blockCLE_of_conjMat hQtQ hQQt hQXQ]
    exact mem_interior_psdCone_iff.mpr hA₀
  have hsrc_open : IsOpen (fixedRankSliceChart Q hQtQ hQQt).source :=
    (fixedRankSliceChart Q hQtQ hQQt).open_source
  let cEntry : Fin r → Fin q → Matrix.SymmFrobenius n → ℝ := fun i j Y ↦
    -(((blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2) i j)
  have hcCont (i : Fin r) (j : Fin q) : ContinuousAt (cEntry i j) X := by
    have hfun : cEntry i j = fun Y ↦ -∑ k : Fin r,
        (blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ i k * (blockCLE Q hQtQ hQQt Y).1.2 k j := by
      ext Y; dsimp only [cEntry]; rw [Matrix.mul_apply]; rfl
    rw [hfun]
    have hU_open : IsOpen {p : BlockTang r q | p.1 ∈ interior (psdCone (Fin r) : Set _)} :=
      isOpen_interior.preimage continuous_fst
    have hpX : (blockCLE Q hQtQ hQQt X).1 ∈
        {p : BlockTang r q | p.1 ∈ interior (psdCone (Fin r) : Set _)} :=
      (fixedRankSliceChart_source_iff hQtQ hQQt X).mp hX_src
    have h1_cont : ContinuousAt (fun Y ↦ (blockCLE Q hQtQ hQQt Y).1) X :=
      (continuous_fst.comp (blockCLE Q hQtQ hQQt).continuous).continuousAt
    refine ContinuousAt.neg (continuousAt_sum_fin fun k ↦ ?_)
    exact (ContinuousAt.comp (f := fun Y ↦ (blockCLE Q hQtQ hQQt Y).1)
        (((contDiffOn_inv_entry (q := q) i k).contDiffAt (hU_open.mem_nhds hpX)).continuousAt)
        h1_cont).mul
      (((rectCoordCLM k j).continuous.comp (continuous_snd.comp
        (continuous_fst.comp (blockCLE Q hQtQ hQQt).continuous))).continuousAt)
  have hcontAt : ContinuousAt (normalLift Q hQtQ hQQt DStar) X := by
    let CMat : Matrix.SymmFrobenius n → Matrix (Fin r) (Fin q) ℝ := fun Y ↦
      -((blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)
    have h11 : ContinuousAt (fun Y : Matrix.SymmFrobenius n ↦
        symmPartCLM r (fun i₁ i₂ ↦ (CMat Y * DStar.toMatrix * (CMat Y)ᵀ) i₁ i₂)) X := by
      refine (symmPartCLM r).continuous.continuousAt.comp (continuousAt_pi.mpr fun i₁ ↦
        continuousAt_pi.mpr fun i₂ ↦ ?_)
      have hfn : (fun Y ↦ (CMat Y * DStar.toMatrix * (CMat Y)ᵀ) i₁ i₂) =
          fun Y ↦ ∑ j₂ : Fin q, (∑ j₁ : Fin q, cEntry i₁ j₁ Y * DStar.toMatrix j₁ j₂) *
            cEntry i₂ j₂ Y := by
        ext Y; simp only [CMat, cEntry, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply]; rfl
      rw [hfn]
      exact continuousAt_sum_fin fun j₂ ↦
        (continuousAt_sum_fin fun j₁ ↦ (hcCont i₁ j₁).mul continuousAt_const).mul (hcCont i₂ j₂)
    have h12 : ContinuousAt (fun Y : Matrix.SymmFrobenius n ↦
        fun i j ↦ (CMat Y * DStar.toMatrix) i j) X := by
      refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
      have hfn : (fun Y ↦ (CMat Y * DStar.toMatrix) i j) =
          fun Y ↦ ∑ j₁ : Fin q, cEntry i j₁ Y * DStar.toMatrix j₁ j := by
        ext Y; simp only [CMat, cEntry, Matrix.neg_apply, Matrix.mul_apply]; rfl
      rw [hfn]
      exact continuousAt_sum_fin fun j₁ ↦ (hcCont i j₁).mul continuousAt_const
    exact (blockCLE Q hQtQ hQQt).symm.continuous.continuousAt.comp
      ((h11.prodMk h12).prodMk continuousAt_const)
  have hvalX : normalLift Q hQtQ hQQt DStar X = kerEmbed Q hQtQ hQQt DStar := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [← unjMat_conjMat hQQt (normalLift Q hQtQ hQQt DStar X).toMatrix,
      ← unjMat_conjMat hQQt (kerEmbed Q hQtQ hQQt DStar).toMatrix,
      conjMat_normalLift hQtQ hQQt, conjMat_kerEmbed hQtQ hQQt,
      blockCLE_of_conjMat hQtQ hQQt hQXQ]
    have h0 : Matrix.of (0 : Fin r → Fin q → ℝ) = 0 := rfl
    have htr : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0
        (1 : Matrix (Fin q) (Fin q) ℝ))ᵀ = Matrix.fromBlocks 0 0 0 1 := by
      rw [Matrix.fromBlocks_transpose]; simp
    rw [h0, Matrix.mul_zero, neg_zero, htr, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]; simp
  have hmem_lift (Y : Matrix.SymmFrobenius n)
      (hY : Y ∈ fixedRankPsdSet n r ∩ (fixedRankSliceChart Q hQtQ hQQt).source) :
      normalLift Q hQtQ hQQt DStar Y ∈
        Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) Y := by
    rcases hY with ⟨hY_mem, hY_src⟩; rw [normalCone_psdCone hY_mem.1]
    let C := -((blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)
    let M : Matrix (Fin r ⊕ Fin q) (Fin r ⊕ Fin q) ℝ := Matrix.fromBlocks 0 C 0 1
    refine ⟨?_, ?_⟩
    · rw [mem_psdCone_iff, ← posSemidef_conjMat_iff hQQt, map_neg]
      have hneg : conjMat Q (-(normalLift Q hQtQ hQQt DStar Y).toMatrix) =
          M * Matrix.fromBlocks 0 0 0 (-DStar).toMatrix * Mᴴ := by
        dsimp only [conjMat]; rw [Matrix.mul_neg, Matrix.neg_mul, ← conjMat,
          conjMat_normalLift hQtQ hQQt, Matrix.conjTranspose_eq_transpose_of_trivial]
        have hfb_neg : Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 (-DStar).toMatrix =
            -Matrix.fromBlocks 0 0 0 DStar.toMatrix := by ext α β; cases α <;> cases β <;> simp
        rw [hfb_neg, Matrix.mul_neg, Matrix.neg_mul]
      rw [hneg]
      have hfb_psd : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0
          (-DStar).toMatrix).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
        · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
            (-DStar).conjTranspose_toMatrix]; simp
        · simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
            hD_psd.dotProduct_mulVec_nonneg (w ∘ Sum.inr)
      exact hfb_psd.mul_mul_conjTranspose_same M
    · have hslice0 : (fixedRankSliceChart Q hQtQ hQQt Y).2 = 0 := by
        simpa using (isSliceChart_fixedRankSliceChart hQtQ hQQt).mem_iff hY_src |>.mp hY_mem
      have hsub0 : (blockCLE Q hQtQ hQQt Y).2 - schurMap r q (blockCLE Q hQtQ hQQt Y).1 = 0 :=
        hslice0
      have hD_eq : (blockCLE Q hQtQ hQQt Y).2.toMatrix =
          (Matrix.of (blockCLE Q hQtQ hQQt Y).1.2)ᵀ *
            (blockCLE Q hQtQ hQQt Y).1.1.toMatrix⁻¹ * Matrix.of (blockCLE Q hQtQ hQQt Y).1.2 := by
        rw [sub_eq_zero.mp hsub0, toMatrix_schurMap]
      have hA_det : IsUnit (blockCLE Q hQtQ hQQt Y).1.1.toMatrix.det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (mem_interior_psdCone_iff.mp
            ((fixedRankSliceChart_source_iff hQtQ hQQt Y).mp hY_src)).isUnit
      have hYM : conjMat Q Y.toMatrix * M = 0 := by
        dsimp only [M, C]
        rw [conjMat_eq_fromBlocks_blockCLE hQtQ hQQt Y, hD_eq, Matrix.fromBlocks_multiply]
        simp [Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hA_det]
      have hMY : Mᵀ * conjMat Q Y.toMatrix = 0 := by
        have htr := congrArg Matrix.transpose hYM
        rwa [Matrix.transpose_mul, (isSymm_conjMat Q Y.isSymm_toMatrix).eq,
          Matrix.transpose_zero] at htr
      rw [← unjMat_conjMat hQQt ((normalLift Q hQtQ hQQt DStar Y).toMatrix * Y.toMatrix),
        conjMat_mul hQQt, conjMat_normalLift hQtQ hQQt, Matrix.mul_assoc, hMY, Matrix.mul_zero]
      simp [unjMat]
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hsrc_open.mem_nhds hX_src, hcontAt.eventually (hvalX.symm ▸ hV)] with Y hY_src
    hY_V hY_M
  exact ⟨normalLift Q hQtQ hQQt DStar Y, hmem_lift Y ⟨hY_M, hY_src⟩, hY_V⟩

/-- **Lewis partial smoothness of the positive semidefinite cone**: at every `X ∈ psdCone n`, the
extended-real indicator `Optimization.erealIndicator (psdCone n)` is partly smooth relative to
the fixed-rank stratum `fixedRankPsdSet n X.toMatrix.rank`. -/
theorem isPartlySmoothAt_erealIndicator_psdCone {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    Optimization.IsPartlySmoothAt
      (Optimization.erealIndicator (psdCone n : Set (Matrix.SymmFrobenius n)))
      (fixedRankPsdSet n X.toMatrix.rank) X := by
  let r := X.toMatrix.rank; have hxM : X ∈ fixedRankPsdSet n r := ⟨hX, rfl⟩
  rw [Optimization.isPartlySmoothAt_erealIndicator_iff (psdCone n).convex
    (fixedRankPsdSet_subset_psdCone n r) hxM]
  have hr : r ≤ Fintype.card n := Matrix.rank_le_card_width X.toMatrix
  refine ⟨⟨Set.univ, r * (r + 1) / 2 + r * (Fintype.card n - r), isOpen_univ, mem_univ X, ?_⟩, ?_,
    isInnerSemicontinuousWithinAt_normalCone_psdCone hX⟩
  · rw [inter_univ]; exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top
      (isEmbeddedSubmanifold_fixedRankPsdSet n hr)
  · exact SetLike.ext' ((span_normalCone_psdCone hX).trans
      (orthogonal_submanifoldTangentSubspace_fixedRankPsdSet hX).symm)

/-- **Rank lower semicontinuity** at `X ∈ psdCone n`: every `Y` sufficiently close to `X` in
`Matrix.SymmFrobenius n` satisfies `X.toMatrix.rank ≤ Y.toMatrix.rank`. -/
theorem eventually_rank_ge_of_mem_psdCone {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n) :
    ∀ᶠ Y in 𝓝 X, X.toMatrix.rank ≤ Y.toMatrix.rank := by
  classical
  obtain ⟨Q, A₀, hQtQ, hQQt, hA₀, hQXQ⟩ := exists_ortho_block_decomp hX
  have hX_src : X ∈ (fixedRankSliceChart Q hQtQ hQQt).source := by
    rw [fixedRankSliceChart_source_iff, blockCLE_of_conjMat hQtQ hQQt hQXQ]
    exact mem_interior_psdCone_iff.mpr hA₀
  filter_upwards [(fixedRankSliceChart Q hQtQ hQQt).open_source.mem_nhds hX_src] with Y hY
  rw [rank_eq_add_schur_on_sliceChart_source hQtQ hQQt hY]; exact Nat.le_add_right _ _

/-- **Finite-step rank identification under strict complementarity**: if `X ∈ psdCone n`,
`S ∈ intrinsicInterior ℝ (Optimization.normalCone (psdCone n) X)`, `Y → X`, and `V → S` along a
filter `l` with `Y k ∈ psdCone n` and `V k ∈ Optimization.normalCone (psdCone n) (Y k)`
eventually, then `(Y k).toMatrix.rank = X.toMatrix.rank` eventually along `l`. -/
theorem eventually_rank_eq_of_tendsto_intrinsicInterior_normalCone_psdCone
    {ι : Type*} {l : Filter ι} {n : Type*} [Fintype n]
    {X S : Matrix.SymmFrobenius n} (hX : X ∈ psdCone n)
    (hS : S ∈ intrinsicInterior ℝ
      (Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X))
    {Y V : ι → Matrix.SymmFrobenius n} (hY_mem : ∀ᶠ k in l, Y k ∈ psdCone n)
    (hY : Filter.Tendsto Y l (𝓝 X))
    (hV_mem : ∀ᶠ k in l,
      V k ∈ Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) (Y k))
    (hV : Filter.Tendsto V l (𝓝 S)) : ∀ᶠ k in l, (Y k).toMatrix.rank = X.toMatrix.rank := by
  have hcard_eq : X.toMatrix.rank + S.toMatrix.rank = Fintype.card n :=
    rank_add_rank_eq_card_of_mem_intrinsicInterior_normalCone_psdCone hX hS
  have hS_mem : S ∈ Optimization.normalCone (psdCone n : Set (Matrix.SymmFrobenius n)) X :=
    intrinsicInterior_subset hS
  have hnegS_psd : -S ∈ psdCone n := by rw [normalCone_psdCone hX] at hS_mem; exact hS_mem.1
  have hY_rk : ∀ᶠ k in l, X.toMatrix.rank ≤ (Y k).toMatrix.rank :=
    hY.eventually (eventually_rank_ge_of_mem_psdCone hX)
  have hV_rk : ∀ᶠ k in l, S.toMatrix.rank ≤ (V k).toMatrix.rank := by
    have hneg := hV.neg.eventually (eventually_rank_ge_of_mem_psdCone hnegS_psd)
    filter_upwards [hneg] with k hk; simpa only [map_neg, Matrix.rank_neg] using hk
  filter_upwards [hY_mem, hV_mem, hY_rk, hV_rk] with k hy hv hy_ge hv_ge
  rw [normalCone_psdCone hy] at hv
  have hsum_le : (V k).toMatrix.rank + (Y k).toMatrix.rank ≤ Fintype.card n :=
    Matrix.rank_add_rank_le_card_of_mul_eq_zero hv.2
  omega

/-! ### 6. Concrete witnesses on `Fin 2` -/

private lemma rank_symmSingle_fin_two (i : Fin 2) :
    (Matrix.SymmFrobenius.symmSingle i i).toMatrix.rank = 1 := by
  let e_i : Fin 2 → ℝ := Pi.single i 1
  have hne_single : e_i ≠ 0 := fun h ↦ by have hi := congrFun h i; simp [e_i] at hi
  have hle : (Matrix.SymmFrobenius.symmSingle i i).toMatrix.rank ≤ 1 := by
    have hsub : LinearMap.range (Matrix.SymmFrobenius.symmSingle i i).toMatrix.mulVecLin ≤
        Submodule.span ℝ {e_i} := by
      rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]; refine ⟨v i, funext fun j ↦ ?_⟩
      change (v i • e_i) j = ((Matrix.SymmFrobenius.symmSingle i i).toMatrix *ᵥ v) j
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_self]
      fin_cases i <;> fin_cases j <;> simp [e_i, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton hne_single).le
  have hne0 : (Matrix.SymmFrobenius.symmSingle i i).toMatrix.rank ≠ 0 := by
    rw [ne_eq, Matrix.rank_eq_zero_iff, Matrix.SymmFrobenius.toMatrix_eq_zero_iff]
    exact Matrix.SymmFrobenius.symmSingle_ne_zero i i
  omega

/-- **Positive strict-complementarity witness on `Fin 2`**: at the rank-one matrix
`X = symmSingle 0 0` (`diag(1, 0)`), `X ∈ fixedRankPsdSet (Fin 2) 1`, the indicator of
`psdCone (Fin 2)` is partly smooth relative to `fixedRankPsdSet (Fin 2) 1`, and
`S = -symmSingle 1 1` (`diag(0, -1)`) lies in
`intrinsicInterior ℝ (normalCone (psdCone (Fin 2)) X)` with
`X.toMatrix.rank + S.toMatrix.rank = 2`. -/
theorem exists_rank_one_partlySmooth_and_strict_complementarity_fin_two :
    ∃ X S : Matrix.SymmFrobenius (Fin 2), X ∈ fixedRankPsdSet (Fin 2) 1 ∧
      Optimization.IsPartlySmoothAt
        (Optimization.erealIndicator (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))))
        (fixedRankPsdSet (Fin 2) 1) X ∧
      S ∈ intrinsicInterior ℝ
        (Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X) ∧
      X.toMatrix.rank + S.toMatrix.rank = 2 := by
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let S : Matrix.SymmFrobenius (Fin 2) := -Matrix.SymmFrobenius.symmSingle 1 1
  have hX_psd : X ∈ psdCone (Fin 2) := symmSingle_self_mem_psdCone 0
  have hX_rk : X.toMatrix.rank = 1 := rank_symmSingle_fin_two 0
  have hps : Optimization.IsPartlySmoothAt
      (Optimization.erealIndicator (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))))
      (fixedRankPsdSet (Fin 2) 1) X := hX_rk ▸ isPartlySmoothAt_erealIndicator_psdCone hX_psd
  have hS_nc : S ∈ Optimization.normalCone
      (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X := by
    rw [normalCone_psdCone hX_psd]
    refine ⟨by dsimp only [S]; rw [neg_neg]; exact symmSingle_self_mem_psdCone 1, ?_⟩
    ext i j
    simp [X, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  have hXS_pd : (X - S).toMatrix.PosDef := by
    have hXS_eq : (X - S).toMatrix = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, S, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    exact hXS_eq ▸ Matrix.PosDef.one
  have hS_ri : S ∈ intrinsicInterior ℝ
      (Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X) :=
    (mem_intrinsicInterior_normalCone_psdCone_iff hX_psd).mpr ⟨hS_nc, hXS_pd⟩
  exact ⟨X, S, ⟨hX_psd, hX_rk⟩, hps, hS_ri,
    rank_add_rank_eq_card_of_mem_intrinsicInterior_normalCone_psdCone hX_psd hS_ri⟩

/-- **Negative sharpness witness on `Fin 2`**: at the rank-one matrix `X = diag(1, 0)` with
degenerate normal multiplier `S = 0 ∈ normalCone (psdCone (Fin 2)) X \ intrinsicInterior ℝ ...`,
the positive definite sequence `Y k = diag(1, 1/(k + 1))` converges to `X` with
`0 ∈ normalCone (psdCone (Fin 2)) (Y k)` while `(Y k).toMatrix.rank = 2 ≠ X.toMatrix.rank` for
every `k : ℕ`. -/
theorem exists_tendsto_normalCone_not_mem_intrinsicInterior_rank_ne_fin_two :
    ∃ (X S : Matrix.SymmFrobenius (Fin 2)) (Y : ℕ → Matrix.SymmFrobenius (Fin 2)),
      X ∈ fixedRankPsdSet (Fin 2) 1 ∧
      S ∈ Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X ∧
      S ∉ intrinsicInterior ℝ
        (Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X) ∧
      (∀ k, Y k ∈ psdCone (Fin 2)) ∧ Filter.Tendsto Y Filter.atTop (𝓝 X) ∧
      (∀ k, S ∈ Optimization.normalCone
        (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) (Y k)) ∧
      ∀ k, (Y k).toMatrix.rank = 2 ∧ (Y k).toMatrix.rank ≠ X.toMatrix.rank := by
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let Y : ℕ → Matrix.SymmFrobenius (Fin 2) := fun k ↦ X + (1 / ((k : ℝ) + 1)) • E₁
  have hX_psd : X ∈ psdCone (Fin 2) := symmSingle_self_mem_psdCone 0
  have hX_rk : X.toMatrix.rank = 1 := rank_symmSingle_fin_two 0
  have h0_nc : (0 : Matrix.SymmFrobenius (Fin 2)) ∈
      Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X :=
    Optimization.zero_mem_normalCone hX_psd
  have h0_not_ri : (0 : Matrix.SymmFrobenius (Fin 2)) ∉ intrinsicInterior ℝ
      (Optimization.normalCone (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) X) := by
    intro hri
    have hsum := rank_add_rank_eq_card_of_mem_intrinsicInterior_normalCone_psdCone hX_psd hri
    rw [hX_rk, map_zero, Matrix.rank_zero, Fintype.card_fin] at hsum; omega
  have hY_psd : ∀ k, Y k ∈ psdCone (Fin 2) := fun k ↦
    (psdCone (Fin 2)).add_mem hX_psd
      ((psdCone (Fin 2)).smul_mem (symmSingle_self_mem_psdCone 1) (by positivity))
  have hY_lim : Filter.Tendsto Y Filter.atTop (𝓝 X) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Y] using tendsto_const_nhds.add (hinv.smul_const E₁)
  have hY_rk (k : ℕ) : (Y k).toMatrix.rank = 2 ∧ (Y k).toMatrix.rank ≠ X.toMatrix.rank := by
    have hdet : (Y k).toMatrix.det = 1 / ((k : ℝ) + 1) := by
      rw [Matrix.det_fin_two]; simp [Y, X, E₁, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    have hunit : IsUnit (Y k).toMatrix := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]; positivity
    have hrk2 : (Y k).toMatrix.rank = 2 := by simpa using Matrix.rank_of_isUnit _ hunit
    exact ⟨hrk2, by rw [hrk2, hX_rk]; decide⟩
  exact ⟨X, 0, Y, ⟨hX_psd, hX_rk⟩, h0_nc, h0_not_ri, hY_psd, hY_lim,
    fun k ↦ Optimization.zero_mem_normalCone (hY_psd k), hY_rk⟩

end ProperCone
