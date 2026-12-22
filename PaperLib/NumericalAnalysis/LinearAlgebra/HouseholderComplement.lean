module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Factored Householder Orthogonal Complements and Matrix-Free Subspace Actions

This module develops matrix-free rank-one Householder updates, sequential factored reflector
products, column-eliminating Householder vector sequences, diagonal-unitary compression of
orthonormal-column matrices over `ℝ` and `ℂ`, universal orthogonal-complement projector uniqueness,
and exact matrix-free right and left actions against the trailing `(N - r)`-dimensional Householder
orthogonal complement inside `namespace Matrix`.

## Main declarations

* `Matrix.extractTrailingCols`, `Matrix.padTopZero`: trailing `(N - r)`-column extraction and
  zero-top-padded `N × p` block embedding for `r ≤ N`.
* `Matrix.householderBeta`, `Matrix.householderRightMul`, `Matrix.householderLeftMul`,
  `Matrix.householderSeqProd`, `Matrix.applyHouseholderRightSeq`,
  `Matrix.applyHouseholderLeftSeq`: unified Householder normalization scalar `β(u)`, single-step
  and `r`-step matrix-free right/left rank-one updates, and factored unitary reflector products.
* `Matrix.householderRankOneSeqFlops`, `Matrix.denseSeqMulFlops`,
  `Matrix.householderVecStorage`: arithmetic operation and factored-vector storage count formulas
  and strict complexity comparisons against dense reflector multiplication and dense storage.
* `Matrix.IsUpperTriangular.isDiag_of_mem_unitaryGroup`, `Matrix.concatOrthonormalCols`,
  `Matrix.mul_conjTranspose_add_complement_eq_one`,
  `Matrix.complement_mul_conjTranspose_eq_one_sub`: diagonal unitarity of upper-triangular unitary
  matrices and universal resolution of the identity `V₁ V₁ᴴ + W Wᴴ = 1` for arbitrary orthonormal
  complements.
* `Matrix.prependZeroEuclidean`, `Matrix.householderQRVecs`, `Matrix.householderLeadingCols`,
  `Matrix.householderComplement`, `Matrix.householderUpperFactor`,
  `Matrix.matrixFreeMulComplement`, `Matrix.matrixFreeComplementMul`: recursive column-eliminating
  Householder vector sequence, upper-trapezoidal QR compression, orthonormal complement projector
  decomposition, exact matrix-free products `A * V̂` and `V̂ * B`, and `[Nontrivial]` complex-phase
  and hypothesis-sharpness witnesses on `Matrix (Fin 2) (Fin 1) ℂ`.

## References

* Davoud Mirzaei, Behnam Hashemi, Vahid Azimi-Mousolou, *LREI: A fast numerical solver for
  quantum Landau-Lifshitz equations*, arXiv:2508.21200 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Trailing column extraction and zero-top-padded block embedding -/

section BlockSlicing
variable {m r N p : ℕ} {R : Type*}

private lemma sum_fin_split [AddCommMonoid R] (hr : r ≤ N) (f : Fin N → R) :
    (∑ k : Fin N, f k) =
      (∑ i : Fin r, f ⟨i.val, by omega⟩) + (∑ j : Fin (N - r), f ⟨r + j.val, by omega⟩) := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; congr 1

/-- Extracts the trailing `N - r` columns (`r ≤ N`) of an `m × N` matrix `M`. -/
def extractTrailingCols (hr : r ≤ N) (M : Matrix (Fin m) (Fin N) R) :
    Matrix (Fin m) (Fin (N - r)) R :=
  of fun (i : Fin m) (j : Fin (N - r)) ↦ M i ⟨r + j.val, by omega⟩

/-- Definitional formula for `Matrix.extractTrailingCols`. -/
theorem extractTrailingCols_def (hr : r ≤ N) (M : Matrix (Fin m) (Fin N) R) :
    extractTrailingCols hr M =
      of fun (i : Fin m) (j : Fin (N - r)) ↦ M i ⟨r + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem extractTrailingCols_apply (hr : r ≤ N)
    (M : Matrix (Fin m) (Fin N) R) (i : Fin m) (j : Fin (N - r)) :
    extractTrailingCols hr M i j = M i ⟨r + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem extractTrailingCols_zero [Zero R] (hr : r ≤ N) :
    extractTrailingCols hr (0 : Matrix (Fin m) (Fin N) R) = 0 := by ext; simp

/-- Left multiplication commutes with extracting the trailing `N - r` columns. -/
theorem mul_extractTrailingCols {k : ℕ} [Semiring R] (hr : r ≤ N)
    (A : Matrix (Fin k) (Fin m) R) (M : Matrix (Fin m) (Fin N) R) :
    A * extractTrailingCols hr M = extractTrailingCols hr (A * M) := by
  ext i j; simp [Matrix.mul_apply]

/-- Embeds an `(N - r) × p` matrix `B` (`r ≤ N`) into `M_{N × p}(R)` by placing an `r × p` zero
block on top. -/
def padTopZero [Zero R] (hr : r ≤ N) (B : Matrix (Fin (N - r)) (Fin p) R) :
    Matrix (Fin N) (Fin p) R :=
  of fun (i : Fin N) (j : Fin p) ↦ if h : i.val < r then 0 else B ⟨i.val - r, by omega⟩ j

/-- Definitional formula for `Matrix.padTopZero`. -/
theorem padTopZero_def [Zero R] (hr : r ≤ N) (B : Matrix (Fin (N - r)) (Fin p) R) :
    padTopZero hr B =
      of fun (i : Fin N) (j : Fin p) ↦
        if h : i.val < r then 0 else B ⟨i.val - r, by omega⟩ j := by rfl

@[simp, grind =] theorem padTopZero_apply [Zero R] (hr : r ≤ N)
    (B : Matrix (Fin (N - r)) (Fin p) R) (i : Fin N) (j : Fin p) :
    padTopZero hr B i j = if h : i.val < r then 0 else B ⟨i.val - r, by omega⟩ j := by rfl

/-- In the top `r` rows (`i < r`), `Matrix.padTopZero hr B` vanishes. -/
theorem padTopZero_apply_of_lt [Zero R] (hr : r ≤ N)
    (B : Matrix (Fin (N - r)) (Fin p) R) {i : Fin N} (hi : i.val < r) (j : Fin p) :
    padTopZero hr B i j = 0 := by simp [hi]

/-- In the bottom `N - r` rows (`r ≤ i`), `Matrix.padTopZero hr B` recovers `B`. -/
theorem padTopZero_apply_of_le [Zero R] (hr : r ≤ N)
    (B : Matrix (Fin (N - r)) (Fin p) R) {i : Fin N} (hi : r ≤ i.val) (j : Fin p) :
    padTopZero hr B i j = B ⟨i.val - r, by omega⟩ j := by simp [Nat.not_lt.mpr hi]

@[grind =] theorem padTopZero_apply_natAdd [Zero R] (hr : r ≤ N)
    (B : Matrix (Fin (N - r)) (Fin p) R) (j : Fin (N - r)) (l : Fin p) :
    padTopZero hr B ⟨r + j.val, by omega⟩ l = B j l := by
  have hlt : ¬ r + j.val < r := by omega
  simp [hlt]

@[simp, grind =] theorem padTopZero_zero [Zero R] (hr : r ≤ N) :
    padTopZero hr (0 : Matrix (Fin (N - r)) (Fin p) R) = 0 := by
  ext i j; by_cases hi : i.val < r <;> simp [hi]

/-- Multiplying any `m × N` matrix `Q` on the right by `padTopZero hr B` selects the product of
the trailing `N - r` columns of `Q` with `B`. -/
theorem mul_padTopZero [Semiring R] (hr : r ≤ N)
    (Q : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin (N - r)) (Fin p) R) :
    Q * padTopZero hr B = extractTrailingCols hr Q * B := by
  ext a b
  rw [Matrix.mul_apply, sum_fin_split hr, Matrix.mul_apply]
  have htop : ∑ i : Fin r, Q a ⟨i.val, by omega⟩ * padTopZero hr B ⟨i.val, by omega⟩ b = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt]
  rw [htop, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [padTopZero_apply_natAdd, extractTrailingCols_apply]
end BlockSlicing

/-! ### 2. Matrix-free rank-one Householder updates and factored reflector products -/

section RankOneHouseholder
variable {𝕜 m I p : Type*} [RCLike 𝕜] [Fintype I]

/-- Real normalization scalar `β(u) = 0` if `u = 0` and `2 / ‖u‖²` if `u ≠ 0` for the rank-one
Householder reflection `I - β(u) u uᴴ`. -/
noncomputable def householderBeta (u : EuclideanSpace 𝕜 I) : ℝ :=
  if u = 0 then 0 else 2 / ‖u‖ ^ 2

/-- Definitional formula for `Matrix.householderBeta`. -/
theorem householderBeta_def (u : EuclideanSpace 𝕜 I) :
    householderBeta u = if u = 0 then 0 else 2 / ‖u‖ ^ 2 := by rfl

@[simp, grind =] theorem householderBeta_zero :
    householderBeta (0 : EuclideanSpace 𝕜 I) = 0 := by simp [householderBeta]

/-- For `u ≠ 0`, `Matrix.householderBeta u = 2 / ‖u‖²`. -/
theorem householderBeta_of_ne_zero {u : EuclideanSpace 𝕜 I} (hu : u ≠ 0) :
    householderBeta u = 2 / ‖u‖ ^ 2 := by simp [householderBeta, hu]

/-- The Householder normalization scalar `Matrix.householderBeta u` is always nonnegative. -/
theorem householderBeta_nonneg (u : EuclideanSpace 𝕜 I) : 0 ≤ householderBeta u := by
  rw [householderBeta_def]; split_ifs
  · exact le_rfl
  · positivity

/-- Unified rank-one representation `H(u) = 1 - β(u) u uᴴ` valid for all `u` (including `0`). -/
theorem householder_eq_one_sub_householderBeta [DecidableEq I] (u : EuclideanSpace 𝕜 I) :
    householder u = 1 - householderBeta u • vecMulVec u.ofLp (star u.ofLp) := by
  rw [householder_def, householderBeta_def]; split_ifs <;> simp

/-- Matrix-free right rank-one Householder update `A - β(u) (A u) uᴴ`. -/
noncomputable def householderRightMul (A : Matrix m I 𝕜) (u : EuclideanSpace 𝕜 I) : Matrix m I 𝕜 :=
  A - householderBeta u • vecMulVec (A *ᵥ u.ofLp) (star u.ofLp)

/-- Definitional formula for `Matrix.householderRightMul`. -/
theorem householderRightMul_def (A : Matrix m I 𝕜) (u : EuclideanSpace 𝕜 I) :
    householderRightMul A u =
      A - householderBeta u • vecMulVec (A *ᵥ u.ofLp) (star u.ofLp) := by rfl

@[simp, grind =] theorem householderRightMul_apply (A : Matrix m I 𝕜)
    (u : EuclideanSpace 𝕜 I) (i : m) (j : I) :
    householderRightMul A u i j =
      A i j - householderBeta u • ((A *ᵥ u.ofLp) i * star (u.ofLp j)) := by
  simp [householderRightMul, vecMulVec_apply]

@[simp, grind =] theorem householderRightMul_zero_right (A : Matrix m I 𝕜) :
    householderRightMul A 0 = A := by simp [householderRightMul]

@[simp, grind =] theorem householderRightMul_zero_left (u : EuclideanSpace 𝕜 I) :
    householderRightMul (0 : Matrix m I 𝕜) u = 0 := by ext i j; simp [householderRightMul]

/-- The right rank-one Householder update `householderRightMul A u` equals the matrix product
`A * householder u`. -/
theorem householderRightMul_eq_mul_householder [DecidableEq I]
    (A : Matrix m I 𝕜) (u : EuclideanSpace 𝕜 I) :
    householderRightMul A u = A * householder u := by
  rw [householder_eq_one_sub_householderBeta, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    householderRightMul_def]
  congr 2; ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- Matrix-free left rank-one Householder update `B - β(u) u (Bᴴ u)ᴴ`. -/
noncomputable def householderLeftMul (u : EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) : Matrix I p 𝕜 :=
  B - householderBeta u • vecMulVec u.ofLp (star (Bᴴ *ᵥ u.ofLp))

/-- Definitional formula for `Matrix.householderLeftMul`. -/
theorem householderLeftMul_def (u : EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    householderLeftMul u B =
      B - householderBeta u • vecMulVec u.ofLp (star (Bᴴ *ᵥ u.ofLp)) := by rfl

@[simp, grind =] theorem householderLeftMul_apply (u : EuclideanSpace 𝕜 I)
    (B : Matrix I p 𝕜) (i : I) (j : p) :
    householderLeftMul u B i j =
      B i j - householderBeta u • (u.ofLp i * star ((Bᴴ *ᵥ u.ofLp) j)) := by
  simp [householderLeftMul, vecMulVec_apply]

@[simp, grind =] theorem householderLeftMul_zero_left (B : Matrix I p 𝕜) :
    householderLeftMul 0 B = B := by simp [householderLeftMul]

@[simp, grind =] theorem householderLeftMul_zero_right (u : EuclideanSpace 𝕜 I) :
    householderLeftMul u (0 : Matrix I p 𝕜) = 0 := by
  ext i j; simp [householderLeftMul]

/-- The left rank-one Householder update `householderLeftMul u B` equals the matrix product
`householder u * B`. -/
theorem householderLeftMul_eq_householder_mul [DecidableEq I]
    (u : EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    householderLeftMul u B = householder u * B := by
  rw [householder_eq_one_sub_householderBeta, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    householderLeftMul_def]
  congr 2; ext i j
  simp only [vecMulVec_apply, Pi.star_apply, mulVec, dotProduct, conjTranspose_apply,
    RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.mul_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Sequential factored Householder reflector product `H(u_0) * H(u_1) * ⋯ * H(u_{r-1})`. -/
noncomputable def householderSeqProd [DecidableEq I] :
    ∀ {r : ℕ}, (Fin r → EuclideanSpace 𝕜 I) → Matrix I I 𝕜
  | 0, _ => 1
  | _ + 1, u => householder (u 0) * householderSeqProd (u ∘ Fin.succ)

@[simp, grind =] theorem householderSeqProd_zero [DecidableEq I]
    (u : Fin 0 → EuclideanSpace 𝕜 I) : householderSeqProd u = 1 := by rfl

/-- Head-tail recursion formula for `Matrix.householderSeqProd`. -/
theorem householderSeqProd_succ [DecidableEq I] {r : ℕ}
    (u : Fin (r + 1) → EuclideanSpace 𝕜 I) :
    householderSeqProd u = householder (u 0) * householderSeqProd (u ∘ Fin.succ) := by rfl

/-- Characterization of `Matrix.householderSeqProd` as `(List.ofFn (householder ∘ u)).prod`. -/
theorem householderSeqProd_def [DecidableEq I] {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 I) :
    householderSeqProd u = (List.ofFn fun k ↦ householder (u k)).prod := by
  induction r with
  | zero => simp
  | succ r ih => rw [householderSeqProd_succ, List.ofFn_succ, List.prod_cons, ih]; rfl

/-- Prefix-last decomposition `Q(u_0, …, u_r) = Q(u_0, …, u_{r-1}) * H(u_r)`. -/
theorem householderSeqProd_snoc [DecidableEq I] {r : ℕ}
    (u : Fin (r + 1) → EuclideanSpace 𝕜 I) :
    householderSeqProd u =
      householderSeqProd (u ∘ Fin.castSucc) * householder (u (Fin.last r)) := by
  induction r with
  | zero =>
    rw [householderSeqProd_succ, householderSeqProd_zero, householderSeqProd_zero,
      Matrix.mul_one, Matrix.one_mul]; rfl
  | succ r ih =>
    rw [householderSeqProd_succ, ih (u ∘ Fin.succ), ← Matrix.mul_assoc]; rfl

/-- Every factored Householder product belongs to `unitaryGroup I 𝕜`. -/
theorem householderSeqProd_mem_unitaryGroup [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) : householderSeqProd u ∈ unitaryGroup I 𝕜 := by
  induction r with
  | zero => exact Submonoid.one_mem _
  | succ r ih =>
    rw [householderSeqProd_succ]
    exact Submonoid.mul_mem _ (householder_mem_unitaryGroup (u 0)) (ih (u ∘ Fin.succ))

/-- Every factored Householder product has unitary columns. -/
theorem isUnitaryCols_householderSeqProd [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) : (householderSeqProd u).IsUnitaryCols :=
  IsUnitaryCols.of_mem_unitaryGroup (householderSeqProd_mem_unitaryGroup u)

/-- Taking the conjugate transpose of `Matrix.householderSeqProd u` reverses the reflector order. -/
theorem conjTranspose_householderSeqProd [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) :
    (householderSeqProd u)ᴴ = householderSeqProd (u ∘ Fin.rev) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [householderSeqProd_succ, conjTranspose_mul, conjTranspose_householder, ih,
      householderSeqProd_snoc (u ∘ Fin.rev)]
    congr 1
    · congr 1; ext k; simp [Function.comp_apply, Fin.rev_castSucc]
    · simp [Function.comp_apply]

@[simp, grind =] theorem conjTranspose_householderSeqProd_mul_self [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) : (householderSeqProd u)ᴴ * householderSeqProd u = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.mp (householderSeqProd_mem_unitaryGroup u)

@[simp, grind =] theorem householderSeqProd_mul_conjTranspose_self [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) : householderSeqProd u * (householderSeqProd u)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp (householderSeqProd_mem_unitaryGroup u)

/-- Sequential matrix-free right Householder application `((A ↦ R_{u_0}(A)) ↦ ⋯ ↦ R_{u_{r-1}})`. -/
noncomputable def applyHouseholderRightSeq :
    ∀ {r : ℕ}, Matrix m I 𝕜 → (Fin r → EuclideanSpace 𝕜 I) → Matrix m I 𝕜
  | 0, A, _ => A
  | _ + 1, A, u => applyHouseholderRightSeq (householderRightMul A (u 0)) (u ∘ Fin.succ)

@[simp, grind =] theorem applyHouseholderRightSeq_zero
    (A : Matrix m I 𝕜) (u : Fin 0 → EuclideanSpace 𝕜 I) :
    applyHouseholderRightSeq A u = A := by rfl

/-- Stepwise unfolding of `Matrix.applyHouseholderRightSeq` on `r + 1` vectors. -/
theorem applyHouseholderRightSeq_succ {r : ℕ}
    (A : Matrix m I 𝕜) (u : Fin (r + 1) → EuclideanSpace 𝕜 I) :
    applyHouseholderRightSeq A u =
      applyHouseholderRightSeq (householderRightMul A (u 0)) (u ∘ Fin.succ) := by rfl

/-- Fold characterization of `Matrix.applyHouseholderRightSeq`. -/
theorem applyHouseholderRightSeq_def {r : ℕ}
    (A : Matrix m I 𝕜) (u : Fin r → EuclideanSpace 𝕜 I) :
    applyHouseholderRightSeq A u =
      Fin.foldl r (fun M k ↦ householderRightMul M (u k)) A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => rw [applyHouseholderRightSeq_succ, Fin.foldl_succ, ih]; rfl

/-- Sequential matrix-free right updates evaluate `A * householderSeqProd u` identically. -/
theorem applyHouseholderRightSeq_eq_mul [DecidableEq I] {r : ℕ}
    (A : Matrix m I 𝕜) (u : Fin r → EuclideanSpace 𝕜 I) :
    applyHouseholderRightSeq A u = A * householderSeqProd u := by
  induction r generalizing A with
  | zero => simp
  | succ r ih =>
    rw [applyHouseholderRightSeq_succ, ih, householderRightMul_eq_mul_householder,
      Matrix.mul_assoc, ← householderSeqProd_succ]

/-- Sequential matrix-free left Householder application `L_{u_0}(L_{u_1}(⋯ L_{u_{r-1}}(B)))`. -/
noncomputable def applyHouseholderLeftSeq :
    ∀ {r : ℕ}, (Fin r → EuclideanSpace 𝕜 I) → Matrix I p 𝕜 → Matrix I p 𝕜
  | 0, _, B => B
  | _ + 1, u, B => householderLeftMul (u 0) (applyHouseholderLeftSeq (u ∘ Fin.succ) B)

@[simp, grind =] theorem applyHouseholderLeftSeq_zero
    (u : Fin 0 → EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    applyHouseholderLeftSeq u B = B := by rfl

/-- Stepwise unfolding of `Matrix.applyHouseholderLeftSeq` on `r + 1` vectors. -/
theorem applyHouseholderLeftSeq_succ {r : ℕ}
    (u : Fin (r + 1) → EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    applyHouseholderLeftSeq u B =
      householderLeftMul (u 0) (applyHouseholderLeftSeq (u ∘ Fin.succ) B) := by rfl

/-- Right-fold characterization of `Matrix.applyHouseholderLeftSeq`. -/
theorem applyHouseholderLeftSeq_def {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    applyHouseholderLeftSeq u B =
      Fin.foldr r (fun k M ↦ householderLeftMul (u k) M) B := by
  induction r with
  | zero => rfl
  | succ r ih => rw [applyHouseholderLeftSeq_succ, Fin.foldr_succ, ih]; rfl

/-- Sequential matrix-free left updates evaluate `householderSeqProd u * B` identically. -/
theorem applyHouseholderLeftSeq_eq_mul [DecidableEq I] {r : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 I) (B : Matrix I p 𝕜) :
    applyHouseholderLeftSeq u B = householderSeqProd u * B := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [applyHouseholderLeftSeq_succ, ih, householderLeftMul_eq_householder_mul,
      ← Matrix.mul_assoc, ← householderSeqProd_succ]
end RankOneHouseholder

/-! ### 3. Arithmetic operation and factored-vector storage counts -/

section ComplexityCounts

/-- Scalar arithmetic operation count `4 * m * N * r` for `r` sequential rank-one Householder
updates on an `m × N` (or `N × m`) matrix. -/
def householderRankOneSeqFlops (m N r : ℕ) : ℕ := 4 * m * N * r

/-- Definitional formula for `Matrix.householderRankOneSeqFlops`. -/
theorem householderRankOneSeqFlops_def (m N r : ℕ) :
    householderRankOneSeqFlops m N r = 4 * m * N * r := by rfl

@[simp, grind =] theorem householderRankOneSeqFlops_zero_right (m N : ℕ) :
    householderRankOneSeqFlops m N 0 = 0 := by rfl

/-- When `m = r`, `r` rank-one Householder updates cost `4 * N * r ^ 2` scalar operations. -/
theorem householderRankOneSeqFlops_self_left (N r : ℕ) :
    householderRankOneSeqFlops r N r = 4 * N * r ^ 2 := by
  rw [householderRankOneSeqFlops_def]; ring

/-- Leading-order Householder QR vector construction (`2 * N * r ^ 2`) plus `r` rank-one updates on
an `r × N` (or `N × r`) matrix totals `6 * N * r ^ 2` scalar operations. -/
theorem qr_add_householderRankOneSeqFlops (N r : ℕ) :
    2 * N * r ^ 2 + householderRankOneSeqFlops r N r = 6 * N * r ^ 2 := by
  rw [householderRankOneSeqFlops_self_left]; ring

/-- Scalar arithmetic operation count `2 * m * N ^ 2 * r` for `r` naive dense `m × N` by `N × N`
matrix multiplications. -/
def denseSeqMulFlops (m N r : ℕ) : ℕ := 2 * m * N ^ 2 * r

/-- Definitional formula for `Matrix.denseSeqMulFlops`. -/
theorem denseSeqMulFlops_def (m N r : ℕ) :
    denseSeqMulFlops m N r = 2 * m * N ^ 2 * r := by rfl

@[simp, grind =] theorem denseSeqMulFlops_zero_right (m N : ℕ) :
    denseSeqMulFlops m N 0 = 0 := by rfl

/-- Whenever `0 < m`, `0 < r`, and `2 < N`, sequential rank-one Householder updates strictly beat
naive dense `N × N` matrix multiplications (`4 m N r < 2 m N² r`). -/
theorem householderRankOneSeqFlops_lt_denseSeqMulFlops {m N r : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hN : 2 < N) :
    householderRankOneSeqFlops m N r < denseSeqMulFlops m N r := by
  rw [householderRankOneSeqFlops_def, denseSeqMulFlops_def]
  have hmr : 0 < m * N * r := Nat.mul_pos (Nat.mul_pos hm (by omega)) hr
  nlinarith

/-- Scalar entry count `N * r` required to store `r` Householder vectors in `𝕜^N`. -/
def householderVecStorage (N r : ℕ) : ℕ := N * r

/-- Definitional formula for `Matrix.householderVecStorage`. -/
theorem householderVecStorage_def (N r : ℕ) : householderVecStorage N r = N * r := by rfl

@[simp, grind =] theorem householderVecStorage_zero_right (N : ℕ) :
    householderVecStorage N 0 = 0 := by rfl

/-- When `0 < N` and `r < N`, storing `r` Householder vectors uses strictly fewer entries than a
dense `N × N` unitary matrix (`N * r < N ^ 2`). -/
theorem householderVecStorage_lt_sq {N r : ℕ} (hN : 0 < N) (hr : r < N) :
    householderVecStorage N r < N ^ 2 := by
  rw [householderVecStorage_def, sq]; exact Nat.mul_lt_mul_of_pos_left hr hN

/-- When `0 < N` and `2 * r < N`, storing `r` Householder vectors uses strictly fewer entries than
forming a dense `N × (N - r)` orthogonal complement (`N * r < N * (N - r)`). -/
theorem householderVecStorage_lt_complement_dense {N r : ℕ} (hN : 0 < N) (hr : 2 * r < N) :
    householderVecStorage N r < N * (N - r) := by
  rw [householderVecStorage_def]; exact Nat.mul_lt_mul_of_pos_left (by omega) hN
end ComplexityCounts

/-! ### 4. Diagonal unitary upper-triangular matrices and universal complement projectors -/

section UnitaryTriangularAndUniversalProjector

private lemma star_isUpperTriangular_of_mem_unitaryGroup {I R : Type*}
    [Fintype I] [DecidableEq I] [LinearOrder I] [CommRing R] [StarRing R]
    {M : Matrix I I R} (hM : M.IsUpperTriangular) (hMU : M ∈ unitaryGroup I R) :
    (star M).IsUpperTriangular := by
  have hright : M * star M = 1 := mem_unitaryGroup_iff.mp hMU
  let _ : Invertible M := invertibleOfRightInverse M (star M) hright
  rw [← inv_eq_right_inv hright]
  exact blockTriangular_inv_of_blockTriangular hM

/-- Over any commutative star ring, an upper-triangular matrix belonging to `unitaryGroup I R` is
diagonal (`M.IsDiag`). -/
theorem IsUpperTriangular.isDiag_of_mem_unitaryGroup {I R : Type*}
    [Fintype I] [DecidableEq I] [LinearOrder I] [CommRing R] [StarRing R]
    {M : Matrix I I R} (hM : M.IsUpperTriangular) (hMU : M ∈ unitaryGroup I R) :
    M.IsDiag := by
  have hstar := star_isUpperTriangular_of_mem_unitaryGroup hM hMU
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h0 : (star M) j i = 0 := hstar hlt
    rwa [star_eq_conjTranspose, conjTranspose_apply, star_eq_zero] at h0
  · exact absurd rfl hij
  · exact hM hgt

/-- Over `ℝ` or `ℂ`, every diagonal entry of an upper-triangular unitary matrix has norm `1`. -/
theorem IsUpperTriangular.norm_diag_eq_one_of_mem_unitaryGroup {I 𝕜 : Type*}
    [Fintype I] [DecidableEq I] [LinearOrder I] [RCLike 𝕜]
    {M : Matrix I I 𝕜} (hM : M.IsUpperTriangular) (hMU : M ∈ unitaryGroup I 𝕜) (i : I) :
    ‖M i i‖ = 1 := by
  have hstar := star_isUpperTriangular_of_mem_unitaryGroup hM hMU
  have hdiag : M i i * star (M i i) = 1 := by
    rw [← star_apply, ← mul_apply_diag_of_isUpperTriangular hM hstar,
      mem_unitaryGroup_iff.mp hMU, one_apply_eq]
  rw [RCLike.star_def, RCLike.mul_conj] at hdiag
  have hsq : ‖M i i‖ ^ 2 = 1 := by exact_mod_cast hdiag
  nlinarith [norm_nonneg (M i i)]

/-- Concatenates `V₁ : Matrix (Fin N) (Fin r) R` and `V₂ : Matrix (Fin N) (Fin (N - r)) R`
(`r ≤ N`) columnwise into a square `N × N` matrix `[V₁ ; V₂]`. -/
def concatOrthonormalCols {r N : ℕ} {R : Type*} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R) :
    Matrix (Fin N) (Fin N) R :=
  of fun (i k : Fin N) ↦ if h : k.val < r then V₁ i ⟨k.val, h⟩ else V₂ i ⟨k.val - r, by omega⟩

/-- Definitional formula for `Matrix.concatOrthonormalCols`. -/
theorem concatOrthonormalCols_def {r N : ℕ} {R : Type*} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R) :
    concatOrthonormalCols hr V₁ V₂ =
      of fun (i k : Fin N) ↦
        if h : k.val < r then V₁ i ⟨k.val, h⟩ else V₂ i ⟨k.val - r, by omega⟩ := by rfl

@[simp, grind =] theorem concatOrthonormalCols_apply {r N : ℕ} {R : Type*} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R) (i k : Fin N) :
    concatOrthonormalCols hr V₁ V₂ i k =
      if h : k.val < r then V₁ i ⟨k.val, h⟩ else V₂ i ⟨k.val - r, by omega⟩ := by rfl

/-- If `V₁` (`N × r`) and `V₂` (`N × (N - r)`) have unitary columns and `V₁ᴴ * V₂ = 0`, then their
column concatenation `[V₁ ; V₂]` belongs to `unitaryGroup (Fin N) R`. -/
theorem concatOrthonormalCols_mem_unitaryGroup {r N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (hr : r ≤ N) {V₁ : Matrix (Fin N) (Fin r) R} {V₂ : Matrix (Fin N) (Fin (N - r)) R}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    concatOrthonormalCols hr V₁ V₂ ∈ unitaryGroup (Fin N) R := by
  have horth' : V₂ᴴ * V₁ = 0 := by
    rw [← conjTranspose_zero, ← horth, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext k₁ k₂
  by_cases hk₁ : k₁.val < r <;> by_cases hk₂ : k₂.val < r
  · have h := congrFun (congrFun (isUnitaryCols_iff.mp hV₁) ⟨k₁, hk₁⟩) ⟨k₂, hk₂⟩
    simpa [Matrix.mul_apply, hk₁, hk₂, Matrix.one_apply, Fin.ext_iff] using h
  · have h := congrFun (congrFun horth ⟨k₁, hk₁⟩) ⟨k₂.val - r, by omega⟩
    have hne : k₁ ≠ k₂ := fun heq ↦ hk₂ (heq ▸ hk₁)
    simpa [Matrix.mul_apply, hk₁, hk₂, Matrix.one_apply, hne] using h
  · have h := congrFun (congrFun horth' ⟨k₁.val - r, by omega⟩) ⟨k₂, hk₂⟩
    have hne : k₁ ≠ k₂ := fun heq ↦ hk₁ (heq ▸ hk₂)
    simpa [Matrix.mul_apply, hk₁, hk₂, Matrix.one_apply, hne] using h
  · have h := congrFun (congrFun (isUnitaryCols_iff.mp hV₂)
      ⟨k₁.val - r, by omega⟩) ⟨k₂.val - r, by omega⟩
    have heq_iff : k₁.val - r = k₂.val - r ↔ k₁ = k₂ := by rw [Fin.ext_iff]; omega
    simpa [Matrix.mul_apply, hk₁, hk₂, Matrix.one_apply, Fin.ext_iff, heq_iff] using h

/-- **Universal orthogonal-complement resolution of the identity**: if `V₁` (`N × r`) and `V₂`
(`N × (N - r)`) have unitary columns and `V₁ᴴ * V₂ = 0` (`r ≤ N`), then
`V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1`. -/
theorem mul_conjTranspose_add_complement_eq_one {r N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (hr : r ≤ N) {V₁ : Matrix (Fin N) (Fin r) R} {V₂ : Matrix (Fin N) (Fin (N - r)) R}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1 := by
  have hU := mem_unitaryGroup_iff.mp (concatOrthonormalCols_mem_unitaryGroup hr hV₁ hV₂ horth)
  rw [star_eq_conjTranspose] at hU
  ext a b
  have hab := congrFun (congrFun hU a) b
  rw [Matrix.mul_apply, sum_fin_split hr] at hab
  rw [← hab, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ¬ r + j.val < r := by omega
    simp [hj]

/-- Any orthonormal complement `V₂ : Matrix (Fin N) (Fin (N - r)) R` of `V₁` (`V₁.IsUnitaryCols`,
`V₂.IsUnitaryCols`, `V₁ᴴ * V₂ = 0`) satisfies `V₂ * V₂ᴴ = 1 - V₁ * V₁ᴴ`. -/
theorem complement_mul_conjTranspose_eq_one_sub {r N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (hr : r ≤ N) {V₁ : Matrix (Fin N) (Fin r) R} {V₂ : Matrix (Fin N) (Fin (N - r)) R}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    V₂ * V₂ᴴ = 1 - V₁ * V₁ᴴ :=
  eq_sub_of_add_eq' (mul_conjTranspose_add_complement_eq_one hr hV₁ hV₂ horth)

/-- Any two `(N - r)`-column orthonormal complements `W₁, W₂` of `V₁` induce the identical
orthogonal projector `W₁ * W₁ᴴ = W₂ * W₂ᴴ`. -/
theorem complement_mul_conjTranspose_unique {r N : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (hr : r ≤ N) {V₁ : Matrix (Fin N) (Fin r) R}
    {W₁ W₂ : Matrix (Fin N) (Fin (N - r)) R}
    (hV₁ : V₁.IsUnitaryCols) (hW₁ : W₁.IsUnitaryCols) (horth₁ : V₁ᴴ * W₁ = 0)
    (hW₂ : W₂.IsUnitaryCols) (horth₂ : V₁ᴴ * W₂ = 0) :
    W₁ * W₁ᴴ = W₂ * W₂ᴴ := by
  rw [complement_mul_conjTranspose_eq_one_sub hr hV₁ hW₁ horth₁,
    complement_mul_conjTranspose_eq_one_sub hr hV₁ hW₂ horth₂]
end UnitaryTriangularAndUniversalProjector

/-! ### 5. Column-eliminating Householder sequence, QR compression, and matrix-free complement -/

section HouseholderQRComplement
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Isometric coordinate embedding `𝕜^N → 𝕜^{N+1}` prepending `0` in coordinate `0`. -/
noncomputable def prependZeroEuclidean {N : ℕ}
    (v : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i ↦ v.ofLp i))

/-- Definitional formula for `Matrix.prependZeroEuclidean`. -/
theorem prependZeroEuclidean_def {N : ℕ} (v : EuclideanSpace 𝕜 (Fin N)) :
    prependZeroEuclidean v = WithLp.toLp 2 (Fin.cases 0 (fun i ↦ v.ofLp i)) := by rfl

@[simp, grind =] theorem prependZeroEuclidean_ofLp_zero {N : ℕ}
    (v : EuclideanSpace 𝕜 (Fin N)) : (prependZeroEuclidean v).ofLp 0 = 0 := by rfl

@[simp, grind =] theorem prependZeroEuclidean_ofLp_succ {N : ℕ}
    (v : EuclideanSpace 𝕜 (Fin N)) (i : Fin N) :
    (prependZeroEuclidean v).ofLp i.succ = v.ofLp i := by rfl

@[simp, grind =] theorem prependZeroEuclidean_eq_zero_iff {N : ℕ}
    {v : EuclideanSpace 𝕜 (Fin N)} : prependZeroEuclidean v = 0 ↔ v = 0 := by
  constructor
  · intro hv; ext i
    simpa using congrFun (congrArg WithLp.ofLp hv) i.succ
  · rintro rfl; ext k; cases k using Fin.cases <;> simp

@[simp, grind =] theorem prependZeroEuclidean_zero {N : ℕ} :
    prependZeroEuclidean (0 : EuclideanSpace 𝕜 (Fin N)) = 0 :=
  prependZeroEuclidean_eq_zero_iff.mpr rfl

@[simp, grind =] theorem norm_prependZeroEuclidean {N : ℕ} (v : EuclideanSpace 𝕜 (Fin N)) :
    ‖prependZeroEuclidean v‖ = ‖v‖ := by
  have hsq : ‖prependZeroEuclidean v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def liftUnitaryBlock {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftUnitaryBlock_zero_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜) :
    liftUnitaryBlock U 0 0 = 1 := rfl

@[simp] private lemma liftUnitaryBlock_zero_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (j : Fin n) : liftUnitaryBlock U 0 j.succ = 0 := rfl

@[simp] private lemma liftUnitaryBlock_succ_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (i : Fin n) : liftUnitaryBlock U i.succ 0 = 0 := rfl

@[simp] private lemma liftUnitaryBlock_succ_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜)
    (i j : Fin n) : liftUnitaryBlock U i.succ j.succ = U i j := rfl

private lemma liftUnitaryBlock_one {n : ℕ} :
    liftUnitaryBlock (1 : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftUnitaryBlock_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) 𝕜) :
    liftUnitaryBlock U * liftUnitaryBlock V = liftUnitaryBlock (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftUnitaryBlock_conjTranspose {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝕜) :
    (liftUnitaryBlock U)ᴴ = liftUnitaryBlock Uᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma householder_prependZeroEuclidean {N : ℕ} (v : EuclideanSpace 𝕜 (Fin N)) :
    householder (prependZeroEuclidean v) = liftUnitaryBlock (householder v) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases
  · simp [householder_apply]
  · simp [householder_apply, Ne.symm (Fin.succ_ne_zero _)]
  · simp [householder_apply, Fin.succ_ne_zero]
  · simp [householder_apply, Matrix.one_apply, Fin.succ_inj]

private lemma householderSeqProd_prependZeroEuclidean {r N : ℕ}
    (u : Fin r → EuclideanSpace 𝕜 (Fin N)) :
    householderSeqProd (fun k ↦ prependZeroEuclidean (u k)) =
      liftUnitaryBlock (householderSeqProd u) := by
  induction r with
  | zero => simp [liftUnitaryBlock_one]
  | succ r ih =>
    rw [householderSeqProd_succ, householder_prependZeroEuclidean,
      show ((fun k ↦ prependZeroEuclidean (u k)) ∘ Fin.succ) =
        fun k ↦ prependZeroEuclidean (u k.succ) from rfl,
      ih, liftUnitaryBlock_mul]; rfl

/-- Recursive sequence of `r` Householder vectors `(u_0, …, u_{r-1}) ∈ (𝕜^N)^r` (`r ≤ N`)
eliminating subdiagonal entries of `V₁ : Matrix (Fin N) (Fin r) 𝕜` column by column. -/
noncomputable def householderQRVecs :
    ∀ {r N : ℕ}, r ≤ N → Matrix (Fin N) (Fin r) 𝕜 → Fin r → EuclideanSpace 𝕜 (Fin N)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, 0, hr, _ => absurd hr (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hr, V₁ =>
    let u₀ := householderElimVec 0 (WithLp.toLp 2 fun i ↦ V₁ i 0)
    let M := householderLeftMul u₀ V₁
    let B₁ := of fun i j ↦ M i.succ j.succ
    Fin.cases u₀ (fun k ↦
      prependZeroEuclidean (householderQRVecs (Nat.le_of_succ_le_succ hr) B₁ k))

/-- At `r = 0`, `Matrix.householderQRVecs` is the empty tuple `Fin.elim0`. -/
theorem householderQRVecs_def_zero {N : ℕ} (hr : 0 ≤ N) (V₁ : Matrix (Fin N) (Fin 0) 𝕜) :
    householderQRVecs hr V₁ = Fin.elim0 := by rfl

@[simp, grind =] theorem householderQRVecs_succ_zero {r N : ℕ} (hr : r + 1 ≤ N + 1)
    (V₁ : Matrix (Fin (N + 1)) (Fin (r + 1)) 𝕜) :
    householderQRVecs hr V₁ 0 = householderElimVec 0 (WithLp.toLp 2 fun i ↦ V₁ i 0) := by rfl

/-- Recursive step formula for `Matrix.householderQRVecs` at index `k.succ`. -/
@[simp, grind =] theorem householderQRVecs_succ_succ {r N : ℕ} (hr : r + 1 ≤ N + 1)
    (V₁ : Matrix (Fin (N + 1)) (Fin (r + 1)) 𝕜) (k : Fin r) :
    householderQRVecs hr V₁ k.succ =
      prependZeroEuclidean (householderQRVecs (Nat.le_of_succ_le_succ hr)
        (of fun i j ↦ householderLeftMul
          (householderElimVec 0 (WithLp.toLp 2 fun l ↦ V₁ l 0)) V₁ i.succ j.succ) k) := by rfl

/-- Trailing support property: for `i < k`, entry `i` of `householderQRVecs hr V₁ k` is `0`. -/
theorem householderQRVecs_ofLp_eq_zero_of_lt {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) {k : Fin r} {i : Fin N} (hik : i.val < k.val) :
    (householderQRVecs hr V₁ k).ofLp i = 0 := by
  induction r generalizing N with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    cases N with
    | zero => exact absurd hr (Nat.not_succ_le_zero r)
    | succ N =>
      cases k using Fin.cases with
      | zero => simp at hik
      | succ k' =>
        cases i using Fin.cases with
        | zero => simp
        | succ i' =>
          simp only [householderQRVecs_succ_succ, prependZeroEuclidean_ofLp_succ]
          exact ih (Nat.le_of_succ_le_succ hr) _ (Nat.succ_lt_succ_iff.mp hik)

/-- Leading `r`-column block `Q₁ ∈ M_{N × r}(𝕜)` of `householderSeqProd (householderQRVecs hr V₁)`.
-/
noncomputable def householderLeadingCols {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : Matrix (Fin N) (Fin r) 𝕜 :=
  of fun (i : Fin N) (j : Fin r) ↦ householderSeqProd (householderQRVecs hr V₁) i ⟨j.val, by omega⟩

/-- Definitional formula for `Matrix.householderLeadingCols`. -/
theorem householderLeadingCols_def {r N : ℕ} (hr : r ≤ N) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    householderLeadingCols hr V₁ =
      of fun (i : Fin N) (j : Fin r) ↦
        householderSeqProd (householderQRVecs hr V₁) i ⟨j.val, by omega⟩ := by rfl

@[simp, grind =] theorem householderLeadingCols_apply {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (i : Fin N) (j : Fin r) :
    householderLeadingCols hr V₁ i j =
      householderSeqProd (householderQRVecs hr V₁) i ⟨j.val, by omega⟩ := by rfl

/-- Trailing `(N - r)`-column Householder orthogonal complement `V̂ ∈ M_{N × (N - r)}(𝕜)` extracted
from `householderSeqProd (householderQRVecs hr V₁)`. -/
noncomputable def householderComplement {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : Matrix (Fin N) (Fin (N - r)) 𝕜 :=
  extractTrailingCols hr (householderSeqProd (householderQRVecs hr V₁))

/-- Definitional formula for `Matrix.householderComplement`. -/
theorem householderComplement_def {r N : ℕ} (hr : r ≤ N) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    householderComplement hr V₁ =
      extractTrailingCols hr (householderSeqProd (householderQRVecs hr V₁)) := by rfl

@[simp, grind =] theorem householderComplement_apply {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (i : Fin N) (j : Fin (N - r)) :
    householderComplement hr V₁ i j =
      householderSeqProd (householderQRVecs hr V₁) i ⟨r + j.val, by omega⟩ := by rfl

/-- Top `r × r` upper-triangular Householder compression factor `R₁` of `(Qᴴ * V₁)`. -/
noncomputable def householderUpperFactor {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜 :=
  of fun (i j : Fin r) ↦ ((householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁) ⟨i.val, by omega⟩ j

/-- Definitional formula for `Matrix.householderUpperFactor`. -/
theorem householderUpperFactor_def {r N : ℕ} (hr : r ≤ N) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    householderUpperFactor hr V₁ =
      of fun (i j : Fin r) ↦
        ((householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁) ⟨i.val, by omega⟩ j := by rfl

@[simp, grind =] theorem householderUpperFactor_apply {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (i j : Fin r) :
    householderUpperFactor hr V₁ i j =
      ((householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁) ⟨i.val, by omega⟩ j := by rfl

/-- Matrix-free right product `A * V̂` computed by applying the `r` rank-one Householder updates to
`A` and extracting the trailing `N - r` columns. -/
noncomputable def matrixFreeMulComplement {m r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    Matrix (Fin m) (Fin (N - r)) 𝕜 :=
  extractTrailingCols hr (applyHouseholderRightSeq A (householderQRVecs hr V₁))

/-- Definitional formula for `Matrix.matrixFreeMulComplement`. -/
theorem matrixFreeMulComplement_def {m r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    matrixFreeMulComplement hr A V₁ =
      extractTrailingCols hr (applyHouseholderRightSeq A (householderQRVecs hr V₁)) := by rfl

@[simp, grind =] theorem matrixFreeMulComplement_apply {m r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) (V₁ : Matrix (Fin N) (Fin r) 𝕜)
    (i : Fin m) (j : Fin (N - r)) :
    matrixFreeMulComplement hr A V₁ i j =
      applyHouseholderRightSeq A (householderQRVecs hr V₁) i ⟨r + j.val, by omega⟩ := by rfl

/-- Matrix-free left product `V̂ * B` computed by zero-padding `B` on top and applying the `r`
rank-one Householder updates from the left. -/
noncomputable def matrixFreeComplementMul {r N p : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (B : Matrix (Fin (N - r)) (Fin p) 𝕜) :
    Matrix (Fin N) (Fin p) 𝕜 :=
  applyHouseholderLeftSeq (householderQRVecs hr V₁) (padTopZero hr B)

/-- Definitional formula for `Matrix.matrixFreeComplementMul`. -/
theorem matrixFreeComplementMul_def {r N p : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (B : Matrix (Fin (N - r)) (Fin p) 𝕜) :
    matrixFreeComplementMul hr V₁ B =
      applyHouseholderLeftSeq (householderQRVecs hr V₁) (padTopZero hr B) := by rfl

/-- **Upper-trapezoidal Householder QR compression**: for every `V₁ : Matrix (Fin N) (Fin r) 𝕜`
with `r ≤ N`, `(householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁` is upper trapezoidal. -/
theorem isUpperTrapezoidal_conjTranspose_householderSeqProd_mul {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    ((householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁).IsUpperTrapezoidal := by
  induction r generalizing N with
  | zero => exact isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j
  | succ r ih =>
    cases N with
    | zero => exact absurd hr (Nat.not_succ_le_zero r)
    | succ N =>
      let x₀ : EuclideanSpace 𝕜 (Fin (N + 1)) := WithLp.toLp 2 fun i ↦ V₁ i 0
      let u₀ := householderElimVec 0 x₀
      let M := householderLeftMul u₀ V₁
      let B₁ : Matrix (Fin N) (Fin r) 𝕜 := of fun i j ↦ M i.succ j.succ
      let u' := householderQRVecs (Nat.le_of_succ_le_succ hr) B₁
      let Q' := householderSeqProd u'
      have hQ : householderSeqProd (householderQRVecs hr V₁) =
          householder u₀ * liftUnitaryBlock Q' := by
        rw [householderSeqProd_succ]
        change householder u₀ * householderSeqProd (fun k ↦ prependZeroEuclidean (u' k)) = _
        rw [householderSeqProd_prependZeroEuclidean]
      have hM : householder u₀ * V₁ = M := (householderLeftMul_eq_householder_mul u₀ V₁).symm
      have hR_eq : (householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁ =
          liftUnitaryBlock Q'ᴴ * M := by
        rw [hQ, conjTranspose_mul, conjTranspose_householder, Matrix.mul_assoc, hM,
          liftUnitaryBlock_conjTranspose]
      have hM_col0 : ∀ i : Fin N, M i.succ 0 = 0 := fun i ↦ by
        have hmul : (householder u₀ * V₁) i.succ 0 =
            ((householder u₀).toEuclideanLin x₀).ofLp i.succ := by
          simp [x₀, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]
        rw [← hM, hmul]; simp [u₀, Fin.succ_ne_zero]
      rw [isUpperTrapezoidal_iff, hR_eq]
      intro i j hji
      cases i using Fin.cases with
      | zero => simp at hji
      | succ i' =>
        cases j using Fin.cases with
        | zero => rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [hM_col0]
        | succ j' =>
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [liftUnitaryBlock_succ_zero, zero_mul, zero_add, liftUnitaryBlock_succ_succ]
          exact isUpperTrapezoidal_iff.mp (ih (Nat.le_of_succ_le_succ hr) B₁) i' j'
            (Nat.succ_lt_succ_iff.mp hji)

/-- Rows `r ≤ i < N` of `(householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁` vanish identically.
-/
theorem conjTranspose_householderSeqProd_mul_apply_of_le {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) {i : Fin N} (hi : r ≤ i.val) (j : Fin r) :
    ((householderSeqProd (householderQRVecs hr V₁))ᴴ * V₁) i j = 0 :=
  isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_conjTranspose_householderSeqProd_mul hr V₁) i j
    (lt_of_lt_of_le j.isLt hi)

/-- The `r × r` factor `Matrix.householderUpperFactor hr V₁` is upper triangular. -/
theorem isUpperTriangular_householderUpperFactor {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : (householderUpperFactor hr V₁).IsUpperTriangular := by
  intro i j hji
  rw [householderUpperFactor_apply]
  exact isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_conjTranspose_householderSeqProd_mul hr V₁)
    ⟨i.val, by omega⟩ j hji

/-- Thin Householder QR identity `householderLeadingCols hr V₁ * householderUpperFactor hr V₁ = V₁`.
-/
theorem householderLeadingCols_mul_householderUpperFactor {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    householderLeadingCols hr V₁ * householderUpperFactor hr V₁ = V₁ := by
  let Q := householderSeqProd (householderQRVecs hr V₁)
  have hQR : Q * (Qᴴ * V₁) = V₁ := by
    rw [← Matrix.mul_assoc, householderSeqProd_mul_conjTranspose_self, Matrix.one_mul]
  ext a b
  have hab := congrFun (congrFun hQR a) b
  rw [Matrix.mul_apply, sum_fin_split hr] at hab
  have hbot : ∑ j : Fin (N - r), Q a ⟨r + j.val, by omega⟩ * (Qᴴ * V₁) ⟨r + j.val, by omega⟩ b =
      0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [conjTranspose_householderSeqProd_mul_apply_of_le hr V₁ (by simp), mul_zero]
  rwa [hbot, add_zero] at hab

/-- The leading `r` columns `Matrix.householderLeadingCols hr V₁` have unitary columns. -/
theorem isUnitaryCols_householderLeadingCols {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : (householderLeadingCols hr V₁).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext i j
  have h := congrFun (congrFun
    (conjTranspose_householderSeqProd_mul_self (householderQRVecs hr V₁))
    ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

/-- The trailing `N - r` columns `Matrix.householderComplement hr V₁` have unitary columns for
every `V₁ : Matrix (Fin N) (Fin r) 𝕜`. -/
theorem isUnitaryCols_householderComplement {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : (householderComplement hr V₁).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext i j
  have h := congrFun (congrFun
    (conjTranspose_householderSeqProd_mul_self (householderQRVecs hr V₁))
    ⟨r + i.val, by omega⟩) ⟨r + j.val, by omega⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

/-- Mutual orthogonality `Q₁ᴴ * V̂ = 0` between leading and trailing Householder column blocks. -/
@[simp, grind =] theorem conjTranspose_householderLeadingCols_mul_householderComplement {r N : ℕ}
    (hr : r ≤ N) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    (householderLeadingCols hr V₁)ᴴ * householderComplement hr V₁ = 0 := by
  ext i j
  have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨r + j.val, by omega⟩ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval; have hi := i.isLt; omega
  have h := congrFun (congrFun
    (conjTranspose_householderSeqProd_mul_self (householderQRVecs hr V₁))
    ⟨i.val, by omega⟩) ⟨r + j.val, by omega⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using h

/-- Unconditional projector decomposition `Q₁ * Q₁ᴴ + V̂ * V̂ᴴ = 1` of the factored Householder
matrix into its leading `r` and trailing `N - r` column blocks. -/
theorem householderLeadingCols_mul_conjTranspose_add_complement {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    householderLeadingCols hr V₁ * (householderLeadingCols hr V₁)ᴴ +
      householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1 :=
  mul_conjTranspose_add_complement_eq_one hr
    (isUnitaryCols_householderLeadingCols hr V₁)
    (isUnitaryCols_householderComplement hr V₁)
    (conjTranspose_householderLeadingCols_mul_householderComplement hr V₁)

/-- For every `V₁ : Matrix (Fin N) (Fin r) 𝕜`, `V₁ᴴ * householderComplement hr V₁ = 0`. -/
@[simp, grind =] theorem conjTranspose_mul_householderComplement {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : V₁ᴴ * householderComplement hr V₁ = 0 := by
  calc V₁ᴴ * householderComplement hr V₁
      = (householderLeadingCols hr V₁ * householderUpperFactor hr V₁)ᴴ *
          householderComplement hr V₁ := by rw [householderLeadingCols_mul_householderUpperFactor]
    _ = (householderUpperFactor hr V₁)ᴴ *
          ((householderLeadingCols hr V₁)ᴴ * householderComplement hr V₁) := by
        rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [conjTranspose_householderLeadingCols_mul_householderComplement, Matrix.mul_zero]

/-- For every `V₁ : Matrix (Fin N) (Fin r) 𝕜`, `(householderComplement hr V₁)ᴴ * V₁ = 0`. -/
@[simp, grind =] theorem conjTranspose_householderComplement_mul {r N : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) : (householderComplement hr V₁)ᴴ * V₁ = 0 := by
  rw [← conjTranspose_zero, ← conjTranspose_mul_householderComplement hr V₁,
    conjTranspose_mul, conjTranspose_conjTranspose]

/-- When `V₁` has unitary columns, the upper factor `householderUpperFactor hr V₁` belongs to
`unitaryGroup (Fin r) 𝕜`. -/
theorem householderUpperFactor_mem_unitaryGroup {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) :
    householderUpperFactor hr V₁ ∈ unitaryGroup (Fin r) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hgram := (isUnitaryCols_householderLeadingCols hr V₁).conjTranspose_mul_self_mul
    (householderUpperFactor hr V₁)
  rw [householderLeadingCols_mul_householderUpperFactor hr V₁, isUnitaryCols_iff.mp hV₁] at hgram
  exact hgram.symm

/-- When `V₁` has unitary columns, `householderUpperFactor hr V₁` is a diagonal matrix. -/
theorem isDiag_householderUpperFactor {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) :
    (householderUpperFactor hr V₁).IsDiag :=
  (isUpperTriangular_householderUpperFactor hr V₁).isDiag_of_mem_unitaryGroup
    (householderUpperFactor_mem_unitaryGroup hr hV₁)

/-- When `V₁` has unitary columns, off-diagonal entries of `householderUpperFactor hr V₁` vanish. -/
theorem householderUpperFactor_apply_of_ne {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) {i j : Fin r} (hij : i ≠ j) :
    householderUpperFactor hr V₁ i j = 0 :=
  isDiag_householderUpperFactor hr hV₁ hij

/-- When `V₁` has unitary columns, every diagonal entry of `householderUpperFactor hr V₁` has unit
modulus `‖R₁ i i‖ = 1`. -/
theorem norm_householderUpperFactor_diag {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) (i : Fin r) :
    ‖householderUpperFactor hr V₁ i i‖ = 1 :=
  (isUpperTriangular_householderUpperFactor hr V₁).norm_diag_eq_one_of_mem_unitaryGroup
    (householderUpperFactor_mem_unitaryGroup hr hV₁) i

/-- When `V₁` has unitary columns, the leading Householder columns span the exact same orthogonal
projector as `V₁`: `Q₁ * Q₁ᴴ = V₁ * V₁ᴴ`. -/
theorem householderLeadingCols_mul_conjTranspose_eq {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) :
    householderLeadingCols hr V₁ * (householderLeadingCols hr V₁)ᴴ = V₁ * V₁ᴴ := by
  have hR := mem_unitaryGroup_iff.mp (householderUpperFactor_mem_unitaryGroup hr hV₁)
  rw [star_eq_conjTranspose] at hR
  calc householderLeadingCols hr V₁ * (householderLeadingCols hr V₁)ᴴ
      = householderLeadingCols hr V₁ * (1 : Matrix (Fin r) (Fin r) 𝕜) *
          (householderLeadingCols hr V₁)ᴴ := by rw [Matrix.mul_one]
    _ = householderLeadingCols hr V₁ *
          (householderUpperFactor hr V₁ * (householderUpperFactor hr V₁)ᴴ) *
          (householderLeadingCols hr V₁)ᴴ := by rw [hR]
    _ = (householderLeadingCols hr V₁ * householderUpperFactor hr V₁) *
          (householderLeadingCols hr V₁ * householderUpperFactor hr V₁)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = V₁ * V₁ᴴ := by rw [householderLeadingCols_mul_householderUpperFactor]

/-- **Orthonormal-complement projector resolution of the identity**: when `V₁` has unitary columns,
`V₁ * V₁ᴴ + householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1`. -/
theorem mul_conjTranspose_add_householderComplement_mul_conjTranspose {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) :
    V₁ * V₁ᴴ + householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1 :=
  mul_conjTranspose_add_complement_eq_one hr hV₁
    (isUnitaryCols_householderComplement hr V₁)
    (conjTranspose_mul_householderComplement hr V₁)

/-- **Complementary orthogonal projector formula**: when `V₁` has unitary columns,
`householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1 - V₁ * V₁ᴴ`. -/
theorem householderComplement_mul_conjTranspose_eq_one_sub {r N : ℕ} (hr : r ≤ N)
    {V₁ : Matrix (Fin N) (Fin r) 𝕜} (hV₁ : V₁.IsUnitaryCols) :
    householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1 - V₁ * V₁ᴴ :=
  complement_mul_conjTranspose_eq_one_sub hr hV₁
    (isUnitaryCols_householderComplement hr V₁)
    (conjTranspose_mul_householderComplement hr V₁)

/-- **Exact matrix-free right complement product**: for every `A : Matrix (Fin m) (Fin N) 𝕜` and
`V₁ : Matrix (Fin N) (Fin r) 𝕜` (`r ≤ N`), `matrixFreeMulComplement hr A V₁` equals
`A * householderComplement hr V₁` identically. -/
theorem matrixFreeMulComplement_eq {m r N : ℕ} (hr : r ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) (V₁ : Matrix (Fin N) (Fin r) 𝕜) :
    matrixFreeMulComplement hr A V₁ = A * householderComplement hr V₁ := by
  rw [matrixFreeMulComplement_def, applyHouseholderRightSeq_eq_mul,
    ← mul_extractTrailingCols, householderComplement_def]

/-- **Exact matrix-free left complement product**: for every `V₁ : Matrix (Fin N) (Fin r) 𝕜` and
`B : Matrix (Fin (N - r)) (Fin p) 𝕜` (`r ≤ N`), `matrixFreeComplementMul hr V₁ B` equals
`householderComplement hr V₁ * B` identically. -/
theorem matrixFreeComplementMul_eq {r N p : ℕ} (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) 𝕜) (B : Matrix (Fin (N - r)) (Fin p) 𝕜) :
    matrixFreeComplementMul hr V₁ B = householderComplement hr V₁ * B := by
  rw [matrixFreeComplementMul_def, applyHouseholderLeftSeq_eq_mul,
    mul_padTopZero, householderComplement_def]
end HouseholderQRComplement

/-! ### 6. Concrete complex-phase and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Nontrivial complex-phase witness on `Matrix (Fin 2) (Fin 1) ℂ`**: for the pure-imaginary unit
column `V₁ = [i; 0]`, `V₁.IsUnitaryCols` holds, the Householder upper factor has imaginary diagonal
`R₁ 0 0 = -i ≠ 1` and `Q₁ ≠ V₁`, while the trailing Householder complement `V̂ = [0; 1]` satisfies
`V̂.IsUnitaryCols`, `V₁ᴴ * V̂ = 0`, and `V₁ * V₁ᴴ + V̂ * V̂ᴴ = 1` on the nose. -/
theorem exists_complex_phase_householderComplement_fin_two :
    ∃ V₁ : Matrix (Fin 2) (Fin 1) ℂ,
      let hr : 1 ≤ 2 := by decide
      V₁.IsUnitaryCols ∧
      householderUpperFactor hr V₁ 0 0 = -Complex.I ∧
      householderUpperFactor hr V₁ 0 0 ≠ 1 ∧
      householderLeadingCols hr V₁ ≠ V₁ ∧
      householderComplement hr V₁ 0 0 = 0 ∧
      householderComplement hr V₁ 1 0 = 1 ∧
      V₁ᴴ * householderComplement hr V₁ = 0 ∧
      V₁ * V₁ᴴ + householderComplement hr V₁ * (householderComplement hr V₁)ᴴ = 1 := by
  let hr : 1 ≤ 2 := by decide
  let V₁ : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ if i = 0 then Complex.I else 0
  have hV₁ : V₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V₁, Matrix.mul_apply]
  let x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ V₁ i 0
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, V₁]
    nlinarith [norm_nonneg x₀]
  have hu₀_eq : householderElimVec 0 x₀ =
      (2 * Complex.I : ℂ) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext k
    rw [householderElimVec_def, householderTarget_def, householderPhase_def, hx₀_norm]
    fin_cases k
    · simp [x₀, V₁, ← two_mul]
    · simp [x₀, V₁]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hH : householder (householderElimVec 0 x₀) =
      householder (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
    rw [hu₀_eq, householder_smul h2I]
  have hQ : householderSeqProd (householderQRVecs hr V₁) =
      householder (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
    rw [householderSeqProd_succ, householderSeqProd_zero, Matrix.mul_one,
      householderQRVecs_succ_zero]
    exact hH
  have he0_ne : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
    intro h0; have h1 := congrFun (congrArg WithLp.ofLp h0) 0; simp at h1
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
  have hR00 : householderUpperFactor hr V₁ 0 0 = -Complex.I := by
    have h12 : (1 - 2 : ℂ) * Complex.I = -Complex.I := by ring
    rw [householderUpperFactor_apply, hQ, conjTranspose_householder, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [householder_apply, he0_ne, he0_norm, V₁, h12]
  have hR00_ne : (-Complex.I : ℂ) ≠ 1 := by
    intro h; have him := congrArg Complex.im h; simp at him
  have hQ1_ne : householderLeadingCols hr V₁ ≠ V₁ := by
    intro h
    have him := congrArg Complex.im (congrFun (congrFun h 0) 0)
    rw [householderLeadingCols_apply, hQ] at him
    simp [householder_apply, he0_ne, he0_norm, V₁] at him
  refine ⟨V₁, hV₁, hR00, hR00 ▸ hR00_ne, hQ1_ne, ?_, ?_,
    conjTranspose_mul_householderComplement hr V₁,
    mul_conjTranspose_add_householderComplement_mul_conjTranspose hr hV₁⟩
  · rw [householderComplement_apply, hQ]; simp [householder_apply, he0_ne, he0_norm]
  · rw [householderComplement_apply, hQ]; simp [householder_apply, he0_ne, he0_norm]

/-- **Sharpness witness on `Matrix (Fin 2) (Fin 1) ℂ`**: dropping `V₁.IsUnitaryCols` (`V₀ = 0`)
preserves `(householderComplement hr V₀).IsUnitaryCols` and `V₀ᴴ * householderComplement hr V₀ = 0`
while refuting `V₀ * V₀ᴴ + householderComplement hr V₀ * (householderComplement hr V₀)ᴴ = 1`. -/
theorem exists_not_projector_sum_eq_one_of_not_isUnitaryCols_fin_two :
    ∃ V₀ : Matrix (Fin 2) (Fin 1) ℂ,
      let hr : 1 ≤ 2 := by decide
      ¬ V₀.IsUnitaryCols ∧
      (householderComplement hr V₀).IsUnitaryCols ∧
      V₀ᴴ * householderComplement hr V₀ = 0 ∧
      V₀ * V₀ᴴ + householderComplement hr V₀ * (householderComplement hr V₀)ᴴ ≠ 1 := by
  let hr : 1 ≤ 2 := by decide
  refine ⟨0, not_isUnitaryCols_zero, isUnitaryCols_householderComplement hr 0,
    conjTranspose_mul_householderComplement hr 0, ?_⟩
  intro hsum
  have hx₀ : (WithLp.toLp 2 fun i : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 1) ℂ) i 0) = 0 := by
    ext k; simp
  have hu₀ : householderElimVec 0
      (WithLp.toLp 2 fun i : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 1) ℂ) i 0) = 0 := by
    rw [hx₀, householderElimVec_def, householderTarget_def]; simp
  have hQ : householderSeqProd (householderQRVecs hr (0 : Matrix (Fin 2) (Fin 1) ℂ)) = 1 := by
    rw [householderSeqProd_succ, householderSeqProd_zero, Matrix.mul_one,
      householderQRVecs_succ_zero, hu₀, householder_zero]
  have h00 := congrFun (congrFun hsum 0) 0
  simp [Matrix.mul_apply, householderComplement_apply, hQ] at h00
end Witnesses

end Matrix
