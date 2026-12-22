module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Matrix Nuclear Norm, Trace Duality, Semidefinite Representations, and Subdifferential

Real matrix nuclear norm (`Matrix.nuclearNorm`) bridged directly to
`TauCeti.UnitarilyInvariantSeminorm.nuclear`, together with the Frobenius bilinear pairing
(`Matrix.frobeniusBilin`), Hölder nuclear–spectral trace duality, semidefinite Schur-complement and
Burer–Monteiro characterizations, and the Watson–Borwein–Lewis–Bach subdifferential theorem.

## Main declarations

- **Frobenius pairing**: `frobeniusBilin` (`_def`, `_apply`, `_symm`, `_eq_trace_transpose_mul`,
  `_eq_trace_mul_transpose`, `_self_eq_norm_sq`).
- **Nuclear norm & invariants**: `nuclearNorm` (`_def`, `_eq_sum_singularValues`, `_nonneg`,
  `_zero`, `_eq_zero_iff`, `_neg`, `_smul`, `_add_le`, `abs_nuclearNorm_sub_nuclearNorm_le`,
  `_transpose`, `convexOn_`, `continuous_`, `l2_opNorm_le_`, `frobenius_norm_le_`,
  `_le_sqrt_rank_mul_frobenius`, `_mul_left_of_transpose_mul_self`,
  `_mul_transpose_of_transpose_mul_self`, `_diagonal`, `_of_svd`,
  `CompactSVD.IsCompactSVD.nuclearNorm_eq`, `exists_compactSVD_pos`).
- **Trace duality**: `l2_opNorm_mul_transpose_le_one_of_transpose_mul_self`,
  `trace_transpose_mul_of_svd`, `exists_polar_factor_trace_eq`,
  `abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm`, `isGreatest_trace_unitBall_nuclearNorm`,
  `nuclearNorm_eq_sSup_trace`, `nuclearNorm_vecMulVec`.
- **SDP & Burer–Monteiro**: `posSemidef_fromBlocks_one_iff_opNorm_le_one`,
  `nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks`,
  `exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm`, `nuclearNorm_eq_sInf_half_trace_sdp`,
  `nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose`,
  `exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm`.
- **Subdifferential & witnesses**: `nuclearNormSubdiff` (`_def`, `mem_nuclearNormSubdiff_iff`,
  `convex_`, `isClosed_`, `_nonempty`, `mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq`,
  `mem_nuclearNormSubdiff_zero_iff`), `IsNuclearSubgradWitness` (`_def`, `_iff`),
  `mem_nuclearNormSubdiff_iff_exists_witness`, `opNorm_le_one_of_mem_nuclearNormSubdiff`,
  `opNorm_eq_one_of_mem_nuclearNormSubdiff_ne_zero`,
  `opNorm_add_eq_one_of_isNuclearSubgradWitness`, `rankOneWitness_nuclearNormSubdiff_fin_two`,
  `zero_mem_nuclearNormSubdiff_zero_fin_two`, `not_exists_witness_zero_sigma_fin_two`.
-/

@[expose] public section

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### Private Helpers -/

section Helpers

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_le_one_of_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (h : ∀ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x‖ ≤ ‖x‖) : ‖A‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; exact h x

private lemma sq_norm_toLp_eq_dot {p : Type*} [Fintype p] (w : p → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

private lemma mul_diagonal_mul_transpose_apply {p q r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix p r ℝ) (σ : r → ℝ) (B : Matrix q r ℝ) (i : p) (j : q) :
    (A * Matrix.diagonal σ * Bᵀ) i j = ∑ k : r, A i k * σ k * B j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma sum_fin_castLE {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hf : ∀ k : Fin b, a ≤ k.val → f k = 0) :
    ∑ k : Fin b, f k = ∑ l : Fin a, f (Fin.castLE hab l) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hab h
  · exact fun k _ hk ↦ hf k (by by_contra hlt; exact hk (Finset.mem_image.mpr
      ⟨⟨k.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a t), Finset.sum_nonneg ht, ih ht]

private lemma norm_col_eq_one_of_transpose_mul_self
    {p r : Type*} [Fintype p] [DecidableEq r] {U : Matrix p r ℝ} (hU : Uᵀ * U = 1) (k : r) :
    ‖WithLp.toLp 2 (fun i : p ↦ U i k)‖ = 1 := by
  have hkk := congrFun (congrFun hU k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [sq_norm_toLp_eq_dot, one_pow]; exact hkk)

open scoped Matrix.Norms.L2Operator in
private lemma mul_eq_of_opNorm_le_one_of_inner_eq_one
    {p q r : Type*} [Fintype p] [Fintype q] [DecidableEq q] [DecidableEq r]
    {A : Matrix p q ℝ} {U : Matrix p r ℝ} {V : Matrix q r ℝ}
    (hA : ‖A‖ ≤ 1) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hinner : ∀ k : r, ⟪WithLp.toLp 2 (fun i ↦ U i k),
      A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ V j k))⟫_ℝ = 1) : A * V = U := by
  ext i k
  let u := WithLp.toLp 2 (fun a : p ↦ U a k); let v := WithLp.toLp 2 (fun b : q ↦ V b k)
  have hAv_le : ‖A.toEuclideanLin v‖ ≤ 1 := by
    have := (norm_toEuclideanLin_le A v).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
    rwa [norm_col_eq_one_of_transpose_mul_self hV k] at this
  have hsq : ‖A.toEuclideanLin v - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm, hinner k, norm_col_eq_one_of_transpose_mul_self hU k]
    nlinarith [norm_nonneg (A.toEuclideanLin v)]
  have heq := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (A.toEuclideanLin v - u)]))
  simpa only [u, v, Matrix.toEuclideanLin, Matrix.toLpLin_toLp,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, WithLp.ofLp_toLp] using
    congrFun (congrArg WithLp.ofLp heq) i

private lemma reindex_orthonormalCols {p : Type*} [Fintype p] {a b : ℕ} (hab : a ≤ b)
    (ep : p ≃ Fin (Fintype.card p)) (Q : Matrix (Fin (Fintype.card p)) (Fin b) ℝ)
    (hQ : Qᵀ * Q = 1) :
    let U : Matrix p (Fin a) ℝ := Matrix.of fun i k ↦ Q (ep i) (Fin.castLE hab k)
    Uᵀ * U = 1 := by
  intro U; ext x y
  have hxy := congrFun (congrFun hQ (Fin.castLE hab x)) (Fin.castLE hab y)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply]
    at hxy ⊢
  rw [Fintype.sum_equiv ep _ (fun i ↦ Q i (Fin.castLE hab x) * Q i (Fin.castLE hab y)) fun _ ↦ rfl]
  simpa only [Fin.castLE_inj] using hxy

private lemma posSemidef_fromBlocks_gram {m n r : Type*} [Fintype r]
    (L : Matrix m r ℝ) (R : Matrix n r ℝ) :
    (Matrix.fromBlocks (L * Lᵀ) (L * Rᵀ) (L * Rᵀ)ᵀ (R * Rᵀ)).PosSemidef := by
  let B : Matrix (m ⊕ n) r ℝ := Matrix.of fun p k ↦ match p with
    | Sum.inl i => L i k | Sum.inr j => R j k
  have hBB : B * Bᵀ = Matrix.fromBlocks (L * Lᵀ) (L * Rᵀ) (L * Rᵀ)ᵀ (R * Rᵀ) := by
    ext (i | j) (i' | j') <;>
      simp [B, Matrix.mul_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← hBB, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose B

end Helpers

/-! ### 1. Frobenius Bilinear Pairing -/

section FrobeniusBilin

/-- The real Frobenius trace bilinear pairing `(A, B) ↦ ∑ i, ∑ j, A i j * B i j`. -/
def frobeniusBilin (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B ↦ ∑ i : m, ∑ j : n, A i j * B i j)
    (fun _ _ _ ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Definitional expansion of `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_def (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = ∑ i : m, ∑ j : n, A i j * B i j := rfl

@[simp, grind =] theorem frobeniusBilin_apply (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = ∑ i : m, ∑ j : n, A i j * B i j := rfl

/-- Symmetry of `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_symm (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = frobeniusBilin m n B A := by simp only [frobeniusBilin_apply, mul_comm]

/-- Trace formula `(Aᵀ * B).trace` for `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = (Aᵀ * B).trace := by
  simp only [frobeniusBilin_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]; exact Finset.sum_comm

/-- Trace formula `(A * Bᵀ).trace` for `Matrix.frobeniusBilin`. -/
theorem frobeniusBilin_eq_trace_mul_transpose (A B : Matrix m n ℝ) :
    frobeniusBilin m n A B = (A * Bᵀ).trace := by
  simp only [frobeniusBilin_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]

open scoped Matrix.Norms.Frobenius in
/-- Self-pairing equals the squared Frobenius norm: `frobeniusBilin m n A A = ‖A‖ ^ 2`. -/
theorem frobeniusBilin_self_eq_norm_sq (A : Matrix m n ℝ) :
    frobeniusBilin m n A A = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; rfl

end FrobeniusBilin

/-! ### 2. Matrix Nuclear Norm Bridge and Core API -/

section NuclearNormBasic

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The **matrix nuclear norm** (trace norm / Schatten 1-norm) of a real matrix `X : Matrix m n ℝ`,
defined directly as `TauCeti.UnitarilyInvariantSeminorm.nuclear` of `Matrix.toEuclideanLin X`. -/
noncomputable def nuclearNorm (X : Matrix m n ℝ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
    (Matrix.toEuclideanLin X)

/-- Definitional expansion of `Matrix.nuclearNorm`. -/
theorem nuclearNorm_def (X : Matrix m n ℝ) :
    nuclearNorm X = TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) := rfl

/-- The nuclear norm equals the sum of all singular values of `X.toEuclideanLin`. -/
theorem nuclearNorm_eq_sum_singularValues (X : Matrix m n ℝ) :
    nuclearNorm X = ∑ i : Fin (Fintype.card n), X.toEuclideanLin.singularValues i := by
  have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      X.toEuclideanLin.singularValues i = X.toEuclideanLin.singularValues.sum fun _ s ↦ s :=
    X.toEuclideanLin.sum_fin_singularValues id rfl
  rw [nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hsum]
  exact Finset.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)))
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- The matrix nuclear norm is nonnegative. -/
theorem nuclearNorm_nonneg (X : Matrix m n ℝ) : 0 ≤ nuclearNorm X :=
  nuclearNorm_eq_sum_singularValues X ▸
    Finset.sum_nonneg fun i _ ↦ X.toEuclideanLin.singularValues_nonneg i

@[simp, grind =] theorem nuclearNorm_zero : nuclearNorm (0 : Matrix m n ℝ) = 0 := by
  rw [nuclearNorm_def, map_zero, map_zero]

@[simp] theorem nuclearNorm_eq_zero_iff {X : Matrix m n ℝ} : nuclearNorm X = 0 ↔ X = 0 := by
  rw [nuclearNorm_def, ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).map_eq_zero_iff

@[simp, grind =] theorem nuclearNorm_neg (X : Matrix m n ℝ) : nuclearNorm (-X) = nuclearNorm X := by
  rw [nuclearNorm_def, map_neg, map_neg_eq_map, nuclearNorm_def]

@[simp, grind =] theorem nuclearNorm_smul (c : ℝ) (X : Matrix m n ℝ) :
    nuclearNorm (c • X) = |c| * nuclearNorm X := by
  rw [nuclearNorm_def, map_smul, map_smul_eq_mul, Real.norm_eq_abs, nuclearNorm_def]

@[simp, grind =] theorem nuclearNorm_transpose [DecidableEq m] (X : Matrix m n ℝ) :
    nuclearNorm Xᵀ = nuclearNorm X := by
  rw [nuclearNorm_def, nuclearNorm_def, ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint]

/-- Subadditivity (triangle inequality) of `Matrix.nuclearNorm`. -/
theorem nuclearNorm_add_le (X Y : Matrix m n ℝ) :
    nuclearNorm (X + Y) ≤ nuclearNorm X + nuclearNorm Y := by
  rw [nuclearNorm_def, map_add]; exact map_add_le_add _ _ _

/-- Reverse triangle inequality for `Matrix.nuclearNorm`. -/
theorem abs_nuclearNorm_sub_nuclearNorm_le (X Y : Matrix m n ℝ) :
    |nuclearNorm X - nuclearNorm Y| ≤ nuclearNorm (X - Y) := by
  have h1 := nuclearNorm_add_le (Y - X) X
  rw [sub_add_cancel, show Y - X = -(X - Y) by abel, nuclearNorm_neg] at h1
  have h2 := nuclearNorm_add_le (X - Y) Y; rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The matrix nuclear norm is convex on `Matrix m n ℝ`. -/
theorem convexOn_nuclearNorm :
    ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) (nuclearNorm (m := m) (n := n)) :=
  ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ (nuclearNorm_add_le (a • X) (b • Y)).trans_eq (by
    rw [nuclearNorm_smul, nuclearNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]; rfl)⟩

open scoped Matrix.Norms.L2Operator in
/-- The nuclear norm dominates the Euclidean operator norm: `‖X‖ ≤ nuclearNorm X`. -/
theorem l2_opNorm_le_nuclearNorm (X : Matrix m n ℝ) : ‖X‖ ≤ nuclearNorm X := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, nuclearNorm_def,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_one]
  simpa only [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] using
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply
      (𝕜 := ℝ) (E := EuclideanSpace ℝ n) (F := EuclideanSpace ℝ m) 1 (Matrix.toEuclideanLin X)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_eq_tauCeti_frobenius (X : Matrix m n ℝ) :
    ‖X‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) (Matrix.toEuclideanLin X) := by
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
    LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := Matrix.toEuclideanLin X)
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)

open scoped Matrix.Norms.Frobenius in
/-- The nuclear norm dominates the Frobenius norm: `‖X‖_F ≤ nuclearNorm X`. -/
theorem frobenius_norm_le_nuclearNorm (X : Matrix m n ℝ) : ‖X‖ ≤ nuclearNorm X := by
  rw [frobenius_norm_eq_tauCeti_frobenius]
  refine le_of_sq_le_sq ?_ (nuclearNorm_nonneg X)
  rw [LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues, nuclearNorm_eq_sum_singularValues]
  have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
      X.toEuclideanLin.singularValues i ^ 2 =
      ∑ i : Fin (Fintype.card n), X.toEuclideanLin.singularValues i ^ 2 :=
    Finset.sum_equiv (finCongr (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)))
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hsum]; exact sum_sq_le_sq_sum_nonneg fun i _ ↦ X.toEuclideanLin.singularValues_nonneg i

open scoped Matrix.Norms.Frobenius in
/-- Rank-sharp upper bound: `nuclearNorm X ≤ √(X.rank) * ‖X‖_F`. -/
theorem nuclearNorm_le_sqrt_rank_mul_frobenius (X : Matrix m n ℝ) :
    nuclearNorm X ≤ √(X.rank : ℝ) * ‖X‖ := by
  rw [nuclearNorm_def, frobenius_norm_eq_tauCeti_frobenius,
    Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
    (Matrix.toEuclideanLin X)

/-- The matrix nuclear norm is continuous on `Matrix m n ℝ`. -/
theorem continuous_nuclearNorm : Continuous (nuclearNorm (m := m) (n := n)) := by
  open scoped Matrix.Norms.Frobenius in
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
    fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  calc |nuclearNorm X - nuclearNorm Y|
      ≤ nuclearNorm (X - Y) := abs_nuclearNorm_sub_nuclearNorm_le X Y
    _ ≤ √((X - Y).rank : ℝ) * ‖X - Y‖ := nuclearNorm_le_sqrt_rank_mul_frobenius (X - Y)
    _ ≤ √(Fintype.card n : ℝ) * ‖X - Y‖ := by gcongr; exact_mod_cast (X - Y).rank_le_card_width

private lemma norm_toEuclideanLin_of_transpose_mul_self
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {U : Matrix p q ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ q) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p ℝ) x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
    show (1 : Matrix p p ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    show (1 : Matrix q q ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Left multiplication by an isometric matrix (`Uᵀ * U = 1`) preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_mul_left_of_transpose_mul_self {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    nuclearNorm (U * A) = nuclearNorm A := by
  have hsv : (U * A).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      rw [toEuclideanLin_mul_apply]; exact norm_toEuclideanLin_of_transpose_mul_self hU _
  simp only [nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, hsv]

/-- Right multiplication by `Vᵀ` (`Vᵀ * V = 1`) preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_mul_transpose_of_transpose_mul_self {r : Type*} [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (A : Matrix m r ℝ) :
    nuclearNorm (A * Vᵀ) = nuclearNorm A := by
  classical
  rw [← nuclearNorm_transpose (A * Vᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    nuclearNorm_mul_left_of_transpose_mul_self hV Aᵀ, nuclearNorm_transpose]

/-- The nuclear norm of a diagonal matrix `diagonal σ` equals `∑ i, |σ i|`. -/
theorem nuclearNorm_diagonal {r : Type*} [Fintype r] [DecidableEq r] (σ : r → ℝ) :
    nuclearNorm (Matrix.diagonal σ) = ∑ i : r, |σ i| := by
  let e : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  let f : Fin (Fintype.card r) → ℝ := fun k ↦ |σ (e k)|
  let π : Fin (Fintype.card r) ≃ r := (Fin.revPerm.trans (Tuple.sort f)).trans e
  have hπ : Antitone fun k : Fin (Fintype.card r) ↦ ‖σ (π k)‖ := fun _ _ hab ↦ by
    simp only [π, Equiv.trans_apply, Fin.revPerm_apply, Real.norm_eq_abs]
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
  have hdiag (k : Fin (Fintype.card r)) :
      (Matrix.diagonal σ).toEuclideanLin.singularValues k = |σ (π k)| := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Real.norm_eq_abs] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun r ℝ) σ π hπ k
  rw [nuclearNorm_eq_sum_singularValues]; simp_rw [hdiag]
  exact Fintype.sum_equiv π (fun k ↦ |σ (π k)|) (fun i ↦ |σ i|) fun _ ↦ rfl

/-- The nuclear norm of `U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `σ ≥ 0`) is `∑ i, σ i`.
-/
theorem nuclearNorm_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i) :
    nuclearNorm (U * Matrix.diagonal σ * Vᵀ) = ∑ i : r, σ i := by
  rw [nuclearNorm_mul_transpose_of_transpose_mul_self hV (U * Matrix.diagonal σ),
    nuclearNorm_mul_left_of_transpose_mul_self hU (Matrix.diagonal σ), nuclearNorm_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hσ i)

/-- The nuclear norm of a matrix with a compact SVD `D` equals the sum of its singular values. -/
theorem CompactSVD.IsCompactSVD.nuclearNorm_eq {p q r : ℕ} {D : CompactSVD p q r}
    {X : Matrix (Fin p) (Fin q) ℝ} (h : D.IsCompactSVD X) :
    nuclearNorm X = ∑ i : Fin r, D.s i := by
  rcases (CompactSVD.isCompactSVD_iff D X).mp h with ⟨hU, hV, hs, rfl⟩
  exact nuclearNorm_of_svd hU hV hs

end NuclearNormBasic

section CompactSVDPos

/-- Every real matrix `X : Matrix m n ℝ` admits a strictly positive compact SVD of exact inner
dimension `X.rank`: `X = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ i, 0 < σ i`. -/
theorem exists_compactSVD_pos {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ∃ (U : Matrix m (Fin X.rank) ℝ) (V : Matrix n (Fin X.rank) ℝ) (σ : Fin X.rank → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ X = U * Matrix.diagonal σ * Vᵀ := by
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  let X' := X.submatrix em.symm en.symm; let D := canonicalThinSVD X'
  have hrank : X'.rank = X.rank := Matrix.rank_submatrix X em.symm en.symm
  have hD : D.IsOrderedThinSVD X' := isOrderedThinSVD_canonicalThinSVD X'
  have hr_le : X.rank ≤ min (Fintype.card m) (Fintype.card n) :=
    le_min X.rank_le_card_height X.rank_le_card_width
  refine ⟨Matrix.of fun i k ↦ D.U (em i) (Fin.castLE hr_le k),
    Matrix.of fun j k ↦ D.V (en j) (Fin.castLE hr_le k), fun k ↦ D.s (Fin.castLE hr_le k),
    reindex_orthonormalCols hr_le em D.U ((CompactSVD.isCompactSVD_iff D X').mp hD.1).1,
    reindex_orthonormalCols hr_le en D.V ((CompactSVD.isCompactSVD_iff D X').mp hD.1).2.1,
    fun k ↦ by rw [hD.singularValues_pos_iff_lt_rank, hrank]; exact k.isLt, ?_⟩
  ext i j
  rw [show X i j = X' (em i) (en j) by simp [X'], hD.1.2.2.2, CompactSVD.eval_apply,
    mul_diagonal_mul_transpose_apply]
  refine sum_fin_castLE hr_le (fun l ↦ D.U (em i) l * D.s l * D.V (en j) l) fun l hl ↦ ?_
  have hneg : ¬ 0 < D.s l := by rw [hD.singularValues_pos_iff_lt_rank, hrank]; omega
  simp [show D.s l = 0 by linarith [hD.1.2.2.1 l]]

end CompactSVDPos

/-! ### 3. Trace Duality (Hölder Nuclear–Spectral Duality) -/

section TraceDuality

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma trace_transpose_mul_svd_eq_sum {r : Type*} [Fintype r] [DecidableEq r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (σ : r → ℝ) :
    (Gᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace =
      ∑ k : r, σ k * ⟪WithLp.toLp 2 (fun i : m ↦ U i k),
        G.toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ V j k))⟫_ℝ := by
  have hentry (k : r) : ⟪WithLp.toLp 2 (fun i : m ↦ U i k),
      G.toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ V j k))⟫_ℝ = (Vᵀ * Gᵀ * U) k k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (Gᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace
      = (Gᵀ * U * Matrix.diagonal σ * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (Gᵀ * U * Matrix.diagonal σ)).trace := Matrix.trace_mul_comm _ _
    _ = (Vᵀ * Gᵀ * U * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]
    _ = ∑ k : r, (Vᵀ * Gᵀ * U) k k * σ k := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [hentry k, mul_comm]

/-- A partial isometry `U * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`) has operator norm at most `1`. -/
theorem l2_opNorm_mul_transpose_le_one_of_transpose_mul_self
    {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * Vᵀ‖ ≤ 1 := by
  classical
  refine opNorm_le_one_of_apply fun x ↦ ?_
  rw [toEuclideanLin_mul_apply, norm_toEuclideanLin_of_transpose_mul_self hU]
  have hV_le : ‖V‖ ≤ 1 := opNorm_le_one_of_apply fun y ↦
    (norm_toEuclideanLin_of_transpose_mul_self hV y).le
  have hVt_le : ‖Vᵀ‖ ≤ 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose V).trans_le hV_le
  exact (norm_toEuclideanLin_le Vᵀ x).trans (mul_le_of_le_one_left (norm_nonneg x) hVt_le)

/-- Pairing `X = U * diagonal σ * Vᵀ` with its polar factor `U * Vᵀ` attains `nuclearNorm X`. -/
theorem trace_transpose_mul_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {X : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) :
    ((U * Vᵀ)ᵀ * X).trace = nuclearNorm X := by
  rw [hX, nuclearNorm_of_svd hU hV hσ, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc (V * Uᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace
      = (V * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (V * Matrix.diagonal σ)).trace := by rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = ∑ i : r, σ i := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]

/-- Every real matrix `X` admits `G` with `‖G‖ ≤ 1` and `(Gᵀ * X).trace = nuclearNorm X`. -/
theorem exists_polar_factor_trace_eq (X : Matrix m n ℝ) :
    ∃ G : Matrix m n ℝ, ‖G‖ ≤ 1 ∧ (Gᵀ * X).trace = nuclearNorm X := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_compactSVD_pos X
  exact ⟨U * Vᵀ, l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hU hV,
    trace_transpose_mul_of_svd hU hV (fun i ↦ (hσ i).le) hX⟩

/-- **Hölder nuclear–spectral trace duality**: `|(Gᵀ * X).trace| ≤ ‖G‖ * nuclearNorm X`. -/
theorem abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (G X : Matrix m n ℝ) :
    |(Gᵀ * X).trace| ≤ ‖G‖ * nuclearNorm X := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_compactSVD_pos X
  have htr : (Gᵀ * X).trace = ∑ k : Fin X.rank, σ k * ⟪WithLp.toLp 2 (fun i : m ↦ U i k),
      G.toEuclideanLin (WithLp.toLp 2 (fun j : n ↦ V j k))⟫_ℝ := by
    conv_lhs => rw [hX]; exact trace_transpose_mul_svd_eq_sum G U V σ
  have hnn : nuclearNorm X = ∑ k : Fin X.rank, σ k := by
    conv_lhs => rw [hX]; exact nuclearNorm_of_svd hU hV (fun i ↦ (hσ i).le)
  rw [htr, hnn, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hσ k), mul_comm ‖G‖]
  refine mul_le_mul_of_nonneg_left ?_ (hσ k).le
  let u := WithLp.toLp 2 (fun i : m ↦ U i k); let v := WithLp.toLp 2 (fun j : n ↦ V j k)
  calc |⟪u, G.toEuclideanLin v⟫_ℝ| ≤ ‖u‖ * ‖G.toEuclideanLin v‖ := abs_real_inner_le_norm u _
    _ = ‖G.toEuclideanLin v‖ := by rw [norm_col_eq_one_of_transpose_mul_self hU k, one_mul]
    _ ≤ ‖G‖ * ‖v‖ := norm_toEuclideanLin_le G v
    _ = ‖G‖ := by rw [norm_col_eq_one_of_transpose_mul_self hV k, mul_one]

/-- The nuclear norm is the maximum trace pairing over the spectral unit ball `{G | ‖G‖ ≤ 1}`. -/
theorem isGreatest_trace_unitBall_nuclearNorm (X : Matrix m n ℝ) :
    IsGreatest {t : ℝ | ∃ G : Matrix m n ℝ, ‖G‖ ≤ 1 ∧ t = (Gᵀ * X).trace} (nuclearNorm X) := by
  refine ⟨?_, fun _ ⟨G, hG, ht⟩ ↦ ht ▸ (le_abs_self _).trans ?_⟩
  · obtain ⟨G, hG, htr⟩ := exists_polar_factor_trace_eq X; exact ⟨G, hG, htr.symm⟩
  · exact (abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G X).trans
      (mul_le_of_le_one_left (nuclearNorm_nonneg X) hG)

/-- Variational dual formula: `nuclearNorm X = sup_{‖G‖ ≤ 1} (Gᵀ * X).trace`. -/
theorem nuclearNorm_eq_sSup_trace (X : Matrix m n ℝ) :
    nuclearNorm X = sSup {t : ℝ | ∃ G : Matrix m n ℝ, ‖G‖ ≤ 1 ∧ t = (Gᵀ * X).trace} :=
  (isGreatest_trace_unitBall_nuclearNorm X).csSup_eq.symm

private lemma unit_col_orth {p : Type*} [Fintype p] (w : p → ℝ) (hw : ‖WithLp.toLp 2 w‖ ≠ 0) :
    (Matrix.of fun i (_ : Unit) ↦ ‖WithLp.toLp 2 w‖⁻¹ * w i)ᵀ *
      (Matrix.of fun i (_ : Unit) ↦ ‖WithLp.toLp 2 w‖⁻¹ * w i) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Matrix.of_apply]
  have h : ∑ i : p, (‖WithLp.toLp 2 w‖⁻¹ * w i) * (‖WithLp.toLp 2 w‖⁻¹ * w i) =
      ‖WithLp.toLp 2 w‖⁻¹ * ‖WithLp.toLp 2 w‖⁻¹ * (w ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, ← sq_norm_toLp_eq_dot]; field_simp [hw]

/-- Exact nuclear norm of a rank-one outer product `vecMulVec u v`. -/
theorem nuclearNorm_vecMulVec (u : m → ℝ) (v : n → ℝ) :
    nuclearNorm (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  by_cases ha : ‖WithLp.toLp 2 u‖ = 0
  · have hu : u = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp ha)) i
    simp [show Matrix.vecMulVec u v = 0 by ext i j; simp [hu, Matrix.vecMulVec_apply], ha]
  · by_cases hb : ‖WithLp.toLp 2 v‖ = 0
    · have hv : v = 0 := funext fun j ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hb)) j
      simp [show Matrix.vecMulVec u v = 0 by ext i j; simp [hv, Matrix.vecMulVec_apply], hb]
    · let U : Matrix m Unit ℝ := Matrix.of fun i _ ↦ ‖WithLp.toLp 2 u‖⁻¹ * u i
      let V : Matrix n Unit ℝ := Matrix.of fun j _ ↦ ‖WithLp.toLp 2 v‖⁻¹ * v j
      have heq : Matrix.vecMulVec u v =
          U * Matrix.diagonal (fun _ : Unit ↦ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) * Vᵀ := by
        ext i j; rw [mul_diagonal_mul_transpose_apply]
        simp only [Matrix.vecMulVec_apply, Fintype.sum_unique, U, V, Matrix.of_apply]
        field_simp [ha, hb]
      rw [heq, nuclearNorm_of_svd (unit_col_orth u ha) (unit_col_orth v hb)
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)), Fintype.sum_unique]

end TraceDuality

/-! ### 4. Semidefinite Schur-Complement and Burer–Monteiro Characterizations -/

section SDPAndBurerMonteiro

open scoped Matrix.Norms.L2Operator in
/-- **Dual SDP Schur-complement characterization of the spectral unit ball**:
`[[I, Z], [Zᵀ, I]]` is positive semidefinite if and only if `‖Z‖ ≤ 1`. -/
theorem posSemidef_fromBlocks_one_iff_opNorm_le_one
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Z : Matrix m n ℝ) :
    (Matrix.fromBlocks (1 : Matrix m m ℝ) Z Zᵀ (1 : Matrix n n ℝ)).PosSemidef ↔ ‖Z‖ ≤ 1 := by
  have hquad (x : m → ℝ) (y : n → ℝ) :
      Sum.elim x y ⬝ᵥ Matrix.fromBlocks (1 : Matrix m m ℝ) Z Zᵀ (1 : Matrix n n ℝ) *ᵥ
          Sum.elim x y =
        (x + Z *ᵥ y) ⬝ᵥ (x + Z *ᵥ y) + (y ⬝ᵥ y - (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y)) := by
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec,
      Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hcross : ∑ i : m, x i * (Z *ᵥ y) i = ∑ j : n, y j * (Zᵀ *ᵥ x) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring
    linarith [hcross, show ∑ i : m, (Z *ᵥ y) i * x i = ∑ i : m, x i * (Z *ᵥ y) i from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  have hnorm_iff : ‖Z‖ ≤ 1 ↔ ∀ y : n → ℝ, (Z *ᵥ y) ⬝ᵥ (Z *ᵥ y) ≤ y ⬝ᵥ y := by
    refine ⟨fun hZ y ↦ ?_, fun hy ↦ opNorm_le_one_of_apply fun v ↦
      le_of_sq_le_sq ?_ (norm_nonneg v)⟩
    · rw [← sq_norm_toLp_eq_dot, ← sq_norm_toLp_eq_dot]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_toEuclideanLin_le Z (WithLp.toLp 2 y)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hZ)) 2
    · have hv : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        simpa only [WithLp.toLp_ofLp] using sq_norm_toLp_eq_dot v.ofLp
      have hZv : ‖Z.toEuclideanLin v‖ ^ 2 = (Z *ᵥ v.ofLp) ⬝ᵥ (Z *ᵥ v.ofLp) :=
        sq_norm_toLp_eq_dot (Z *ᵥ v.ofLp)
      rw [hZv, hv]; exact hy v.ofLp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, hnorm_iff]
  refine ⟨fun ⟨_, hpsd⟩ y ↦ ?_, fun hy ↦ ⟨by ext (i | i) (j | j) <;>
    simp [Matrix.one_apply, eq_comm], fun w ↦ ?_⟩⟩
  · have h0 := hpsd (Sum.elim (-(Z *ᵥ y)) y)
    rw [star_trivial, hquad] at h0; simp only [neg_add_cancel, zero_dotProduct, zero_add] at h0
    linarith
  · rw [star_trivial, ← Sum.elim_comp_inl_inr w, hquad]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (sub_nonneg.mpr (hy (w ∘ Sum.inr)))

/-- **Primal SDP lower bound**: if `[[W₁, X], [Xᵀ, W₂]]` is positive semidefinite, then
`nuclearNorm X ≤ (W₁.trace + W₂.trace) / 2`. -/
theorem nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W₁ : Matrix m m ℝ} {X : Matrix m n ℝ} {W₂ : Matrix n n ℝ}
    (h : (Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef) :
    nuclearNorm X ≤ (W₁.trace + W₂.trace) / 2 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨G, hG_norm, hG_tr⟩ := exists_polar_factor_trace_eq X
  have hdual := (posSemidef_fromBlocks_one_iff_opNorm_le_one (-G)).mpr (by
    open scoped Matrix.Norms.L2Operator in simpa only [norm_neg] using hG_norm)
  have htr : 0 ≤ (Matrix.fromBlocks (1 : Matrix m m ℝ) (-G) (-G)ᵀ (1 : Matrix n n ℝ) *
      Matrix.fromBlocks W₁ X Xᵀ W₂).trace := by
    simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
      hdual.trace_transpose_mul_mul_mul_nonneg h (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ)
  rw [Matrix.fromBlocks_multiply, show ∀ (A : Matrix m m ℝ) B C (D : Matrix n n ℝ),
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace from fun _ _ _ _ ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂]] at htr
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.trace_add,
    Matrix.trace_neg] at htr
  rw [show (G * Xᵀ).trace = (Gᵀ * X).trace by
    rw [← Matrix.trace_transpose (G * Xᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm], hG_tr] at htr
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Burer–Monteiro lower bound**: `L * Rᵀ = X → nuclearNorm X ≤ (‖L‖_F^2 + ‖R‖_F^2) / 2`. -/
theorem nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    {X : Matrix m n ℝ} {L : Matrix m r ℝ} {R : Matrix n r ℝ} (h : L * Rᵀ = X) :
    nuclearNorm X ≤ (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2 := by
  have hpsd : (Matrix.fromBlocks (L * Lᵀ) X Xᵀ (R * Rᵀ)).PosSemidef := by
    rw [← h]; exact posSemidef_fromBlocks_gram L R
  rw [← frobeniusBilin_self_eq_norm_sq L, frobeniusBilin_eq_trace_mul_transpose,
    ← frobeniusBilin_self_eq_norm_sq R, frobeniusBilin_eq_trace_mul_transpose]
  exact nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks hpsd

open scoped Matrix.Norms.Frobenius in
private lemma pad_sqrt_frobenius_sq {p : Type*} [Fintype p] {a r : ℕ} (hr : a ≤ r)
    (Q : Matrix p (Fin a) ℝ) (σ : Fin a → ℝ) (hQ : Qᵀ * Q = 1) (hσ : ∀ l, 0 ≤ σ l) :
    ‖Matrix.of (fun i (k : Fin r) ↦
      if hk : k.val < a then Q i ⟨k.val, hk⟩ * √(σ ⟨k.val, hk⟩) else 0)‖ ^ 2 =
          ∑ l : Fin a, σ l := by
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply, Finset.sum_comm,
    sum_fin_castLE hr _ fun k hk ↦ by simp [Nat.not_lt.mpr hk]]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlt : (Fin.castLE hr l).val < a := l.isLt
  have hll : ∑ i : p, Q i l * Q i l = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun hQ l) l
  simp only [Matrix.of_apply, hlt, ↓reduceDIte,
    show (⟨(Fin.castLE hr l).val, hlt⟩ : Fin a) = l from Fin.ext rfl]
  calc ∑ i : p, Q i l * √(σ l) * (Q i l * √(σ l))
      = (√(σ l) * √(σ l)) * ∑ i : p, Q i l * Q i l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = σ l := by rw [Real.mul_self_sqrt (hσ l), hll, mul_one]

open scoped Matrix.Norms.Frobenius in
/-- **Burer–Monteiro attainment**: for any `r ≥ X.rank`, there exist `L : Matrix m (Fin r) ℝ` and
`R : Matrix n (Fin r) ℝ` with `L * Rᵀ = X` and `(‖L‖_F^2 + ‖R‖_F^2) / 2 = nuclearNorm X`. -/
theorem exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {r : ℕ} (hr : X.rank ≤ r) :
    ∃ (L : Matrix m (Fin r) ℝ) (R : Matrix n (Fin r) ℝ),
      L * Rᵀ = X ∧ (‖L‖ ^ 2 + ‖R‖ ^ 2) / 2 = nuclearNorm X := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_compactSVD_pos X
  let L : Matrix m (Fin r) ℝ := Matrix.of fun i k ↦
    if hk : k.val < X.rank then U i ⟨k.val, hk⟩ * √(σ ⟨k.val, hk⟩) else 0
  let R : Matrix n (Fin r) ℝ := Matrix.of fun j k ↦
    if hk : k.val < X.rank then V j ⟨k.val, hk⟩ * √(σ ⟨k.val, hk⟩) else 0
  refine ⟨L, R, ?_, ?_⟩
  · ext i j; conv_rhs => rw [hX, mul_diagonal_mul_transpose_apply]
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, L, R, Matrix.of_apply]
    rw [sum_fin_castLE hr _ fun k hk ↦ by simp [Nat.not_lt.mpr hk]]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlt : (Fin.castLE hr l).val < X.rank := l.isLt
    simp only [hlt, ↓reduceDIte,
      show (⟨(Fin.castLE hr l).val, hlt⟩ : Fin X.rank) = l from Fin.ext rfl]
    calc U i l * √(σ l) * (V j l * √(σ l)) = U i l * (√(σ l) * √(σ l)) * V j l := by ring
      _ = U i l * σ l * V j l := by rw [Real.mul_self_sqrt (hσ l).le]
  · have hnn : nuclearNorm X = ∑ l : Fin X.rank, σ l := by
      conv_lhs => rw [hX]; exact nuclearNorm_of_svd hU hV (fun l ↦ (hσ l).le)
    rw [show ‖L‖ ^ 2 = ∑ l, σ l from pad_sqrt_frobenius_sq hr U σ hU (fun l ↦ (hσ l).le),
      show ‖R‖ ^ 2 = ∑ l, σ l from pad_sqrt_frobenius_sq hr V σ hV (fun l ↦ (hσ l).le), hnn]
    ring

/-- **Primal SDP attainment**: every `X` admits `W₁, W₂` with `[[W₁, X], [Xᵀ, W₂]] ≽ 0` and
`(W₁.trace + W₂.trace) / 2 = nuclearNorm X`. -/
theorem exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    ∃ (W₁ : Matrix m m ℝ) (W₂ : Matrix n n ℝ),
      (Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef ∧
        (W₁.trace + W₂.trace) / 2 = nuclearNorm X := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, X.rank ≤ r := ⟨X.rank, le_rfl⟩
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨L, R, hmul, hnorm⟩ := exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm X hr
  refine ⟨L * Lᵀ, R * Rᵀ, by rw [← hmul]; exact posSemidef_fromBlocks_gram L R, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rw [← frobeniusBilin_eq_trace_mul_transpose L L, frobeniusBilin_self_eq_norm_sq,
    ← frobeniusBilin_eq_trace_mul_transpose R R, frobeniusBilin_self_eq_norm_sq, hnorm]

/-- Semidefinite variational formula for `Matrix.nuclearNorm`. -/
theorem nuclearNorm_eq_sInf_half_trace_sdp
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    nuclearNorm X = sInf {t : ℝ | ∃ (W₁ : Matrix m m ℝ) (W₂ : Matrix n n ℝ),
      (Matrix.fromBlocks W₁ X Xᵀ W₂).PosSemidef ∧ t = (W₁.trace + W₂.trace) / 2} := by
  symm
  refine IsLeast.csInf_eq ⟨?_, fun _ ⟨_, _, hpsd, ht⟩ ↦
    ht ▸ nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks hpsd⟩
  obtain ⟨W₁, W₂, hpsd, htr⟩ := exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm X
  exact ⟨W₁, W₂, hpsd, htr.symm⟩

end SDPAndBurerMonteiro

/-! ### 5. Watson–Borwein–Lewis–Bach Nuclear Norm Subdifferential -/

section Subdifferential

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The subdifferential of `Matrix.nuclearNorm` at `X`, defined directly via
`TauCeti.subdifferential` with respect to `Matrix.frobeniusBilin`. -/
noncomputable def nuclearNormSubdiff (X : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  TauCeti.subdifferential (frobeniusBilin m n) (fun Z ↦ (nuclearNorm Z : EReal)) X

/-- Definitional expansion of `Matrix.nuclearNormSubdiff`. -/
theorem nuclearNormSubdiff_def (X : Matrix m n ℝ) :
    nuclearNormSubdiff X =
      TauCeti.subdifferential (frobeniusBilin m n) (fun Z ↦ (nuclearNorm Z : EReal)) X := rfl

/-- Subgradient inequality characterization of `Matrix.nuclearNormSubdiff`. -/
theorem mem_nuclearNormSubdiff_iff {X G : Matrix m n ℝ} :
    G ∈ nuclearNormSubdiff X ↔
      ∀ Z : Matrix m n ℝ, nuclearNorm X + (Gᵀ * (Z - X)).trace ≤ nuclearNorm Z := by
  rw [nuclearNormSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun _ ↦ by rw [frobeniusBilin_symm, frobeniusBilin_eq_trace_transpose_mul]

/-- The nuclear norm subdifferential is convex. -/
theorem convex_nuclearNormSubdiff (X : Matrix m n ℝ) : Convex ℝ (nuclearNormSubdiff X) :=
  TauCeti.convex_subdifferential (frobeniusBilin m n) (fun Z ↦ (nuclearNorm Z : EReal)) X

/-- **Dual characterization**: `G` lies in `nuclearNormSubdiff X` iff `‖G‖ ≤ 1` and
`(Gᵀ * X).trace = nuclearNorm X`. -/
theorem mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq {X G : Matrix m n ℝ} :
    G ∈ nuclearNormSubdiff X ↔ ‖G‖ ≤ 1 ∧ (Gᵀ * X).trace = nuclearNorm X := by
  rw [mem_nuclearNormSubdiff_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hG, htr⟩ Z ↦ ?_⟩
  · have h0 := h 0; have h2 := h ((2 : ℝ) • X)
    simp only [zero_sub, Matrix.mul_neg, Matrix.trace_neg, nuclearNorm_zero] at h0
    rw [show (2 : ℝ) • X - X = X by module, nuclearNorm_smul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have htr : (Gᵀ * X).trace = nuclearNorm X := by linarith
    refine ⟨opNorm_le_one_of_apply fun y ↦ ?_, htr⟩
    set u : m → ℝ := G *ᵥ y.ofLp
    have htrace : (Gᵀ * Matrix.vecMulVec u y.ofLp).trace = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [sq_norm_toLp_eq_dot, ← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ j : n, G i j * Matrix.vecMulVec u y.ofLp i j
          = u i * ∑ j : n, G i j * y.ofLp j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                simp only [Matrix.vecMulVec_apply]; ring
        _ = u i * u i := rfl
    have hZ := h (Matrix.vecMulVec u y.ofLp); rw [Matrix.mul_sub, Matrix.trace_sub, htr] at hZ
    have hineq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ * ‖y‖ := by
      calc ‖WithLp.toLp 2 u‖ ^ 2 = (Gᵀ * Matrix.vecMulVec u y.ofLp).trace := htrace.symm
        _ ≤ nuclearNorm (Matrix.vecMulVec u y.ofLp) := by linarith
        _ = ‖WithLp.toLp 2 u‖ * ‖y‖ := nuclearNorm_vecMulVec u y.ofLp
    change ‖WithLp.toLp 2 u‖ ≤ ‖y‖
    by_cases hu : ‖WithLp.toLp 2 u‖ = 0
    · rw [hu]; exact norm_nonneg y
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hineq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
  · rw [Matrix.mul_sub, Matrix.trace_sub, htr, add_sub_cancel]
    exact (le_abs_self _).trans ((abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G Z).trans
      (mul_le_of_le_one_left (nuclearNorm_nonneg Z) hG))

/-- The nuclear norm subdifferential is closed in `Matrix m n ℝ`. -/
theorem isClosed_nuclearNormSubdiff (X : Matrix m n ℝ) : IsClosed (nuclearNormSubdiff X) := by
  have heq : nuclearNormSubdiff X =
      {G : Matrix m n ℝ | ‖G‖ ≤ 1} ∩ {G : Matrix m n ℝ | (Gᵀ * X).trace = nuclearNorm X} :=
    Set.ext fun _ ↦ mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq
  rw [heq]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_eq ?_ continuous_const)
  rw [show (fun G : Matrix m n ℝ ↦ (Gᵀ * X).trace) = fun G ↦ ∑ i : m, ∑ j : n, G i j * X i j from
    funext fun G ↦ by rw [← frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_apply]]
  fun_prop

/-- The nuclear norm subdifferential is nonempty at every matrix `X`. -/
theorem nuclearNormSubdiff_nonempty (X : Matrix m n ℝ) : (nuclearNormSubdiff X).Nonempty := by
  obtain ⟨G, hG, htr⟩ := exists_polar_factor_trace_eq X
  exact ⟨G, mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mpr ⟨hG, htr⟩⟩

/-- At `0`, the nuclear norm subdifferential is the closed spectral unit ball. -/
@[simp] theorem mem_nuclearNormSubdiff_zero_iff {G : Matrix m n ℝ} :
    G ∈ nuclearNormSubdiff (0 : Matrix m n ℝ) ↔ ‖G‖ ≤ 1 := by
  simp [mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq]

/-- Residual witness predicate for the Watson–Borwein–Lewis–Bach subdifferential theorem. -/
def IsNuclearSubgradWitness {r : Type*}
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (W : Matrix m n ℝ) : Prop :=
  Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1

/-- Definitional expansion of `Matrix.IsNuclearSubgradWitness`. -/
theorem isNuclearSubgradWitness_def {r : Type*}
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (W : Matrix m n ℝ) :
    IsNuclearSubgradWitness U V W ↔ Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1 := Iff.rfl

@[simp, grind =] theorem isNuclearSubgradWitness_iff {r : Type*}
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (W : Matrix m n ℝ) :
    IsNuclearSubgradWitness U V W ↔ Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1 := Iff.rfl

private lemma decomp_pythagoras {r : Type*} [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) (y : EuclideanSpace ℝ n) :
    Vᵀ.toEuclideanLin (y - (V * Vᵀ).toEuclideanLin y) = 0 ∧
      ‖y‖ ^ 2 = ‖(V * Vᵀ).toEuclideanLin y‖ ^ 2 + ‖y - (V * Vᵀ).toEuclideanLin y‖ ^ 2 := by
  set y₁ := (V * Vᵀ).toEuclideanLin y; set y₂ := y - y₁
  have hVy₂ : Vᵀ.toEuclideanLin y₂ = 0 := by
    rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  have horth : ⟪y₁, y₂⟫_ℝ = 0 := by
    rw [show y₁ = V.toEuclideanLin (Vᵀ.toEuclideanLin y) from toEuclideanLin_mul_apply V Vᵀ y,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hVy₂, inner_zero_right]
  refine ⟨hVy₂, ?_⟩
  conv_lhs => rw [show y = y₁ + y₂ by simp [y₂]]
  rw [norm_add_sq_real, horth]; ring

omit [Fintype m] in
private lemma apply_eq_of_mul_V_eq_zero {r : Type*} [Fintype r]
    {V : Matrix n r ℝ} {W : Matrix m n ℝ} (hWV : W * V = 0) (y : EuclideanSpace ℝ n) :
    W.toEuclideanLin y = W.toEuclideanLin (y - (V * Vᵀ).toEuclideanLin y) := by
  classical
  rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hWV, Matrix.zero_mul, map_zero,
    LinearMap.zero_apply, sub_zero]

/-- **Watson–Borwein–Lewis–Bach characterization of the nuclear norm subdifferential**:
for any compact SVD `X = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and strictly
positive singular values `∀ i, 0 < σ i`, a matrix `G` lies in `nuclearNormSubdiff X` if and only if
`G = U * Vᵀ + W` for some `W` with `IsNuclearSubgradWitness U V W`. -/
theorem mem_nuclearNormSubdiff_iff_exists_witness
    {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {X G : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) :
    G ∈ nuclearNormSubdiff X ↔ ∃ W, G = U * Vᵀ + W ∧ IsNuclearSubgradWitness U V W := by
  classical
  rw [mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq]
  constructor
  · rintro ⟨hG_norm, hG_tr⟩
    let ucol : r → EuclideanSpace ℝ m := fun k ↦ WithLp.toLp 2 (fun i ↦ U i k)
    let vcol : r → EuclideanSpace ℝ n := fun k ↦ WithLp.toLp 2 (fun j ↦ V j k)
    have hinner_le (k : r) : ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ ≤ 1 := by
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [norm_col_eq_one_of_transpose_mul_self hU k, one_mul]
      exact (norm_toEuclideanLin_le G (vcol k)).trans (by
        rw [norm_col_eq_one_of_transpose_mul_self hV k, mul_one]; exact hG_norm)
    have hsum_zero : ∑ k : r, σ k * (1 - ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ) = 0 := by
      have h1 : (Gᵀ * X).trace = ∑ k : r, σ k * ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ := by
        rw [hX, trace_transpose_mul_svd_eq_sum]
      have h2 : nuclearNorm X = ∑ k : r, σ k := by
        rw [hX, nuclearNorm_of_svd hU hV (fun k ↦ (hσ k).le)]
      have h3 : ∑ k : r, σ k * (1 - ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ) =
          (∑ k : r, σ k) - ∑ k : r, σ k * ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hinner_eq (k : r) : ⟪ucol k, G.toEuclideanLin (vcol k)⟫_ℝ = 1 := by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hσ j).le (sub_nonneg.mpr (hinner_le j))).mp hsum_zero k (Finset.mem_univ k)
      linarith [(mul_eq_zero.mp ht).resolve_left (hσ k).ne']
    have hGV : G * V = U := mul_eq_of_opNorm_le_one_of_inner_eq_one hG_norm hU hV hinner_eq
    have hGtU : Gᵀ * U = V := by
      refine mul_eq_of_opNorm_le_one_of_inner_eq_one (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.l2_opNorm_conjTranspose G).trans_le hG_norm) hV hU fun k ↦ ?_
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_comm, hinner_eq k]
    have hWV : (G - U * Vᵀ) * V = 0 := by
      rw [Matrix.sub_mul, hGV, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    refine ⟨G - U * Vᵀ, by abel, ?_, hWV, opNorm_le_one_of_apply fun y ↦ ?_⟩
    · have hUtG : Uᵀ * G = Vᵀ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
          congrArg Matrix.transpose hGtU
      rw [Matrix.mul_sub, hUtG, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    · set y₂ := y - (V * Vᵀ).toEuclideanLin y
      obtain ⟨hVy₂, hpyth⟩ := decomp_pythagoras hV y
      have hUVy₂ : (U * Vᵀ).toEuclideanLin y₂ = 0 := by
        rw [toEuclideanLin_mul_apply, hVy₂, map_zero]
      rw [apply_eq_of_mul_V_eq_zero hWV y, map_sub Matrix.toEuclideanLin G (U * Vᵀ),
        LinearMap.sub_apply, hUVy₂, sub_zero]
      exact (norm_toEuclideanLin_le G y₂).trans ((mul_le_of_le_one_left (norm_nonneg y₂)
        hG_norm).trans (le_of_sq_le_sq
          (by nlinarith [sq_nonneg ‖(V * Vᵀ).toEuclideanLin y‖]) (norm_nonneg y)))
  · rintro ⟨W, rfl, hUW, hWV, hW_norm⟩
    refine ⟨opNorm_le_one_of_apply fun y ↦ le_of_sq_le_sq ?_ (norm_nonneg y), ?_⟩
    · set y₁ := (V * Vᵀ).toEuclideanLin y; set y₂ := y - y₁
      obtain ⟨_, hpyth⟩ := decomp_pythagoras hV y
      have horth : ⟪(U * Vᵀ).toEuclideanLin y, W.toEuclideanLin y₂⟫_ℝ = 0 := by
        rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply, hUW,
          map_zero, LinearMap.zero_apply, inner_zero_right]
      have hUV : ‖(U * Vᵀ).toEuclideanLin y‖ = ‖y₁‖ := by
        rw [toEuclideanLin_mul_apply, norm_toEuclideanLin_of_transpose_mul_self hU,
          show y₁ = V.toEuclideanLin (Vᵀ.toEuclideanLin y) from toEuclideanLin_mul_apply V Vᵀ y,
          norm_toEuclideanLin_of_transpose_mul_self hV]
      have hW :=
        (norm_toEuclideanLin_le W y₂).trans (mul_le_of_le_one_left (norm_nonneg y₂) hW_norm)
      rw [map_add Matrix.toEuclideanLin (U * Vᵀ) W, LinearMap.add_apply,
        apply_eq_of_mul_V_eq_zero hWV y, norm_add_sq_real, horth, hUV, hpyth]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hW 2]
    · rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
        trace_transpose_mul_of_svd hU hV (fun i ↦ (hσ i).le) hX]
      have hWU : Wᵀ * U = 0 := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
          congrArg Matrix.transpose hUW
      rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWU, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.trace_zero, add_zero]

/-- Every subgradient of `Matrix.nuclearNorm` has operator norm at most `1`. -/
theorem opNorm_le_one_of_mem_nuclearNormSubdiff {X G : Matrix m n ℝ}
    (hG : G ∈ nuclearNormSubdiff X) : ‖G‖ ≤ 1 :=
  (mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mp hG).1

/-- Every subgradient of `Matrix.nuclearNorm` at `X ≠ 0` has operator norm `1`. -/
theorem opNorm_eq_one_of_mem_nuclearNormSubdiff_ne_zero {X G : Matrix m n ℝ}
    (hX : X ≠ 0) (hG : G ∈ nuclearNormSubdiff X) : ‖G‖ = 1 := by
  obtain ⟨hle, htr⟩ := mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq.mp hG
  have hpos : 0 < nuclearNorm X :=
    lt_of_le_of_ne (nuclearNorm_nonneg X) (Ne.symm (mt nuclearNorm_eq_zero_iff.mp hX))
  have h := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G X
  rw [htr, abs_of_pos hpos] at h
  exact le_antisymm hle (le_of_mul_le_mul_right (by simpa only [one_mul] using h) hpos)

/-- Operator-norm sharpness: for nonempty `r`, `Uᵀ * U = 1`, `Vᵀ * V = 1`, and
`IsNuclearSubgradWitness U V W`, one has `‖U * Vᵀ + W‖ = 1`. -/
theorem opNorm_add_eq_one_of_isNuclearSubgradWitness
    {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {W : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hW : IsNuclearSubgradWitness U V W) :
    ‖U * Vᵀ + W‖ = 1 := by
  let X : Matrix m n ℝ := U * Matrix.diagonal (fun _ : r ↦ (1 : ℝ)) * Vᵀ
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have hnn : nuclearNorm X = (Fintype.card r : ℝ) := by
      rw [nuclearNorm_of_svd hU hV (fun _ ↦ zero_le_one)]; simp
    rw [h0, nuclearNorm_zero] at hnn
    exact absurd hnn.symm (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact opNorm_eq_one_of_mem_nuclearNormSubdiff_ne_zero hX_ne
    ((mem_nuclearNormSubdiff_iff_exists_witness hU hV (fun _ ↦ zero_lt_one) rfl).mpr ⟨W, rfl, hW⟩)

end Subdifferential

/-! ### 6. Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Non-vacuity and non-tautology witness on `Fin 2 × Fin 2`: for the rank-1 matrix
`X = Matrix.single 0 0 2`, `W = Matrix.single 1 1 1` is a nonzero `IsNuclearSubgradWitness`,
`U * Uᵀ + W = 1 ∈ nuclearNormSubdiff X` has operator norm `1`, `nuclearNorm X = 2`,
while `0 ∉ nuclearNormSubdiff X` and `(2 : ℝ) • W` fails `IsNuclearSubgradWitness`. -/
theorem rankOneWitness_nuclearNormSubdiff_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 2
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 1
    Uᵀ * U = 1 ∧ X = U * Matrix.diagonal (fun _ ↦ (2 : ℝ)) * Uᵀ ∧
      nuclearNorm X = 2 ∧ W ≠ 0 ∧ IsNuclearSubgradWitness U U W ∧
      U * Uᵀ + W = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ nuclearNormSubdiff X ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ nuclearNormSubdiff X ∧
      ¬ IsNuclearSubgradWitness U U ((2 : ℝ) • W) := by
  intro X U W
  have hU : Uᵀ * U = 1 := by ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hX : X = U * Matrix.diagonal (fun _ ↦ (2 : ℝ)) * Uᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, Matrix.mul_apply, Matrix.single]
  have hnn : nuclearNorm X = 2 := by
    rw [hX, nuclearNorm_of_svd hU hU (fun _ ↦ by norm_num)]; simp
  have hW_norm : ‖W‖ = 1 := by
    have hdiag : W = Matrix.diagonal ![0, (1 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.single]
    rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]; norm_num [Fin.univ_succ]
  have hWit : IsNuclearSubgradWitness U U W :=
    ⟨by ext i j; fin_cases i; fin_cases j <;> simp [U, W, Matrix.mul_apply, Matrix.single],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [U, W, Matrix.mul_apply, Matrix.single],
     hW_norm.le⟩
  have hsum : U * Uᵀ + W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, W, Matrix.mul_apply, Matrix.single]
  refine ⟨hU, hX, hnn, fun h0 ↦ by
    have := congrFun (congrFun h0 1) 1; simp [W, Matrix.single] at this, hWit, hsum, ?_, ?_, ?_, ?_⟩
  · rw [← hsum]
    exact (mem_nuclearNormSubdiff_iff_exists_witness hU hU (fun _ ↦ by norm_num) hX).mpr
      ⟨W, rfl, hWit⟩
  · rw [← hsum]; exact opNorm_add_eq_one_of_isNuclearSubgradWitness hU hU hWit
  · rw [mem_nuclearNormSubdiff_iff_opNorm_le_one_and_trace_eq]
    intro h; have := h.2; simp [hnn] at this
  · intro h; have hle := h.2.2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hW_norm] at hle; linarith

/-- Zero-matrix strict inequality witness: `0 ∈ nuclearNormSubdiff 0` with `‖0‖ = 0 < 1`,
showing `X ≠ 0` is strictly necessary in `opNorm_eq_one_of_mem_nuclearNormSubdiff_ne_zero`. -/
theorem zero_mem_nuclearNormSubdiff_zero_fin_two :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ nuclearNormSubdiff (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ < 1 :=
  ⟨mem_nuclearNormSubdiff_zero_iff.mpr (by simp), by simp⟩

/-- Sharp counterexample showing strict positivity `0 < σ i` is strictly necessary in
`Matrix.mem_nuclearNormSubdiff_iff_exists_witness`. -/
theorem not_exists_witness_zero_sigma_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let σ : Fin 1 → ℝ := fun _ ↦ 0
    Uᵀ * U = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) = U * Matrix.diagonal σ * Uᵀ ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ nuclearNormSubdiff (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
        (0 : Matrix (Fin 2) (Fin 2) ℝ) = U * Uᵀ + W ∧ IsNuclearSubgradWitness U U W := by
  intro U σ
  have hU : Uᵀ * U = 1 := by ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  refine ⟨hU, fun _ ↦ le_rfl,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [U, σ, Matrix.mul_apply],
    mem_nuclearNormSubdiff_zero_iff.mpr (by simp), ?_⟩
  rintro ⟨W, hW_eq, hUW, _, _⟩
  rw [eq_neg_of_add_eq_zero_right hW_eq.symm, Matrix.mul_neg, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, neg_eq_zero] at hUW
  have h0 : (Uᵀ * U) 0 0 = 0 := by simp [hUW]
  rw [hU] at h0; simp at h0

end Witnesses

end Matrix
