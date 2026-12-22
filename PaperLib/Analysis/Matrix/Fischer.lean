module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Fischer's and Hadamard–Fischer's Block Determinant Inequalities

For positive-semidefinite matrices $A \in M_{n \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this module
develops the block-partition indicator matrix $P_f$ for a partition $f: n \to \iota$, the
$2 \times 2$ Fischer block determinant inequality for arbitrary positive-semidefinite block
matrices $M \in M_{(m \oplus n) \times (m \oplus n)}(\mathbb{K})$, and the general
Hadamard–Fischer block partition inequality
$$
  \det(A) \le \prod_{k \in \iota} \det\bigl(A[f^{-1}(k)]\bigr)
$$
in both function-partition and `Finset`-partition formulations, with real-part and $\mathbb{R}$
specializations, Hadamard's inequality recovered at the singleton partition $f = \mathrm{id}$, and
explicit $3 \times 3$ strict separation and indefinite obstruction witnesses.

## Main declarations

- `Matrix.blockIndicatorMatrix`, `Matrix.blockIndicatorMatrix_def`,
  `Matrix.blockIndicatorMatrix_apply`, `Matrix.blockIndicatorMatrix_diag`,
  `Matrix.posSemidef_blockIndicatorMatrix`, `Matrix.det_hadamard_blockIndicatorMatrix`.
- `Matrix.PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂`,
  `Matrix.PosSemidef.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂`,
  `Matrix.PosSemidef.re_det_fromBlocks_le`,
  `Matrix.PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂_real`.
- `Matrix.PosSemidef.det_le_prod_submatrix`, `Matrix.PosSemidef.re_det_le_prod_re_submatrix`,
  `Matrix.PosSemidef.det_le_prod_submatrix_real`,
  `Matrix.PosSemidef.det_le_prod_submatrix_finset`,
  `Matrix.PosSemidef.re_det_le_prod_re_submatrix_finset`,
  `Matrix.PosSemidef.det_le_prod_diag_of_fischer`.
- `Matrix.fischerSeparationMatrix`, `Matrix.posDef_fischerSeparationMatrix`,
  `Matrix.fischerSeparationMatrix_strict_bounds`,
  `Matrix.fischerIndefiniteMatrix`, `Matrix.isHermitian_fischerIndefiniteMatrix`,
  `Matrix.not_posSemidef_fischerIndefiniteMatrix`,
  `Matrix.fischerIndefiniteMatrix_violates_fischer`.

## Source correspondence

- `Matrix.blockIndicatorMatrix`,
  `Matrix.blockIndicatorMatrix_def`, `Matrix.blockIndicatorMatrix_apply`,
  `Matrix.blockIndicatorMatrix_diag`, `Matrix.posSemidef_blockIndicatorMatrix`,
  `Matrix.det_hadamard_blockIndicatorMatrix`.
-
  `Matrix.PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂`,
  `Matrix.PosSemidef.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂`,
  `Matrix.PosSemidef.re_det_fromBlocks_le`,
  `Matrix.PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂_real`,
  `Matrix.PosSemidef.det_le_prod_submatrix`, `Matrix.PosSemidef.re_det_le_prod_re_submatrix`,
  `Matrix.PosSemidef.det_le_prod_submatrix_real`,
  `Matrix.PosSemidef.det_le_prod_submatrix_finset`,
  `Matrix.PosSemidef.re_det_le_prod_re_submatrix_finset`,
  `Matrix.PosSemidef.det_le_prod_diag_of_fischer`.
- `Matrix.fischerSeparationMatrix`,
  `Matrix.posDef_fischerSeparationMatrix`, `Matrix.fischerSeparationMatrix_strict_bounds`,
  `Matrix.fischerIndefiniteMatrix`, `Matrix.isHermitian_fischerIndefiniteMatrix`,
  `Matrix.not_posSemidef_fischerIndefiniteMatrix`,
  `Matrix.fischerIndefiniteMatrix_violates_fischer`.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Block-Partition Indicator Matrix -/

section BlockIndicator

/-- The block-partition indicator matrix $P_f \in M_{n \times n}(\mathbb{K})$ associated to a
partition function $f : n \to \iota$, with $(P_f)_{ij} = 1$ if $f(i) = f(j)$ and $0$ otherwise. -/
def blockIndicatorMatrix (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {n ι : Type*} [DecidableEq ι]
    (f : n → ι) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ if f i = f j then 1 else 0

/-- Definitional expansion of `Matrix.blockIndicatorMatrix`. -/
theorem blockIndicatorMatrix_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {n ι : Type*}
    [DecidableEq ι] (f : n → ι) :
    blockIndicatorMatrix 𝕜 f = Matrix.of fun i j ↦ if f i = f j then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockIndicatorMatrix`. -/
@[simp, grind =] theorem blockIndicatorMatrix_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {n ι : Type*} [DecidableEq ι] (f : n → ι) (i j : n) :
    blockIndicatorMatrix 𝕜 f i j = if f i = f j then 1 else 0 := by rfl

/-- Every diagonal entry of `Matrix.blockIndicatorMatrix` equals `1`. -/
theorem blockIndicatorMatrix_diag {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {n ι : Type*}
    [DecidableEq ι] (f : n → ι) (i : n) : blockIndicatorMatrix 𝕜 f i i = 1 := by simp

/-- The block-partition indicator matrix is positive semidefinite, being the sum of the rank-one
positive-semidefinite matrices $v_k v_k^*$ where $v_k(i) = \mathbf{1}_{f(i) = k}$. -/
theorem posSemidef_blockIndicatorMatrix (𝕜 : Type*) [RCLike 𝕜] {n ι : Type*} [Finite n]
    [Finite ι] [DecidableEq ι] (f : n → ι) : (blockIndicatorMatrix 𝕜 f).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : blockIndicatorMatrix 𝕜 f =
      ∑ k : ι, vecMulVec (fun i : n ↦ if f i = k then (1 : 𝕜) else 0)
        (star fun i : n ↦ if f i = k then (1 : 𝕜) else 0) := by
    ext i j
    rw [blockIndicatorMatrix_apply, Matrix.sum_apply, Finset.sum_eq_single (f i)
      (fun k _ hne ↦ by simp [vecMulVec_apply, Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [vecMulVec_apply, Pi.star_apply, ↓reduceIte, one_mul]
    by_cases hfj : f i = f j
    · simp [hfj]
    · simp [hfj, Ne.symm hfj]
  rw [hsum]
  exact posSemidef_sum Finset.univ fun k _ ↦ posSemidef_vecMulVec_self_star _

/-- Hadamard multiplication of a matrix $A$ by `blockIndicatorMatrix R f` zeroes all off-block
entries, so its determinant equals the product of the fiber principal minors
$\prod_{k \in \iota} \det(A[f^{-1}(k)])$. -/
theorem det_hadamard_blockIndicatorMatrix {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (f : n → ι) (A : Matrix n n R) :
    (A ⊙ blockIndicatorMatrix R f).det =
      ∏ k : ι, (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
        (fun x : {i : n // f i = k} ↦ x.val)).det := by
  let e : (k : ι) × {i : n // f i = k} ≃ n := Equiv.sigmaFiberEquiv f
  rw [← det_submatrix_equiv_self e (A ⊙ blockIndicatorMatrix R f)]
  have hblk : (A ⊙ blockIndicatorMatrix R f).submatrix e e =
      blockDiagonal' fun k : ι ↦
        A.submatrix (fun x : {i : n // f i = k} ↦ x.val) (fun x : {i : n // f i = k} ↦ x.val) := by
    ext ⟨k₁, ⟨i₁, hi₁⟩⟩ ⟨k₂, ⟨i₂, hi₂⟩⟩
    simp only [submatrix_apply, hadamard_apply, blockIndicatorMatrix_apply, e,
      Equiv.sigmaFiberEquiv_apply, blockDiagonal'_apply]
    by_cases hk : k₁ = k₂
    · subst hk; simp [hi₁, hi₂]
    · have hne : f i₁ ≠ f i₂ := by rwa [hi₁, hi₂]
      simp [hk, hne]
  rw [hblk, det_blockDiagonal']

end BlockIndicator

/-! ### Fischer's $2 \times 2$ Block Determinant Inequality -/

section FischerTwoBlocks

private lemma prod_submatrix_det_eq_ofReal {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] (f : n → ι) {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    (∏ k : ι, (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det) =
      ((∏ k : ι, RCLike.re (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
        (fun x : {i : n // f i = k} ↦ x.val)).det : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact ((hA.submatrix (fun x : {i : n // f i = k} ↦ x.val)).isHermitian.ofReal_re_det).symm

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Fischer's inequality** for an arbitrary positive-semidefinite block matrix on $m \oplus n$:
$\det(M) \le \det(M_{11})\,\det(M_{22})$. -/
theorem PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂
    {M : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hM : M.PosSemidef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  let B := fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂
  have hblk : M = B := by
    have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
      ext i j; exact (hM.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
    simpa only [B, ← h21] using (fromBlocks_toBlocks M).symm
  have hB : B.PosSemidef := hblk ▸ hM
  simpa only [B, ← hblk] using hB.det_fromBlocks_le

/-- Real-part formulation of **Fischer's inequality** for an arbitrary positive-semidefinite
block matrix on $m \oplus n$:
$\mathrm{Re}(\det M) \le \mathrm{Re}(\det M_{11})\,\mathrm{Re}(\det M_{22})$. -/
theorem PosSemidef.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂
    {M : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hM : M.PosSemidef) :
    RCLike.re M.det ≤ RCLike.re M.toBlocks₁₁.det * RCLike.re M.toBlocks₂₂.det := by
  have h := RCLike.re_le_re hM.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂
  rwa [← hM.toBlocks₁₁.isHermitian.ofReal_re_det,
    ← hM.toBlocks₂₂.isHermitian.ofReal_re_det, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h

/-- Real-part formulation of **Fischer's inequality** for an explicit Hermitian block matrix
$\begin{pmatrix} A & B \\ B^* & D \end{pmatrix} \ge 0$. -/
theorem PosSemidef.re_det_fromBlocks_le {A : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D : Matrix n n 𝕜} (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    RCLike.re (fromBlocks A B Bᴴ D).det ≤ RCLike.re A.det * RCLike.re D.det := by
  simpa only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂] using
    h.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂

/-- Real specialization of **Fischer's inequality** for a positive-semidefinite real block matrix
on $m \oplus n$: $\det(M) \le \det(M_{11})\,\det(M_{22})$. -/
theorem PosSemidef.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂_real
    {M : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hM : M.PosSemidef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det :=
  hM.det_le_det_toBlocks₁₁_mul_det_toBlocks₂₂

end FischerTwoBlocks

/-! ### General Hadamard–Fischer Block Partition Inequalities -/

section HadamardFischer

variable {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **General Hadamard–Fischer block partition inequality** (function-partition form): for any
positive-semidefinite matrix $A \in M_{n \times n}(\mathbb{K})$ and any partition map
$f : n \to \iota$, $\det(A) \le \prod_{k \in \iota} \det(A[f^{-1}(k)])$. -/
theorem PosSemidef.det_le_prod_submatrix [Fintype ι] [DecidableEq ι] (f : n → ι)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.det ≤ ∏ k : ι, (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det := by
  have h := hA.det_mul_prod_diag_le_det_hadamard (posSemidef_blockIndicatorMatrix 𝕜 f)
  simpa only [blockIndicatorMatrix_diag, Finset.prod_const_one, mul_one,
    det_hadamard_blockIndicatorMatrix] using h

/-- Real-part formulation of the **general Hadamard–Fischer block partition inequality**:
$\mathrm{Re}(\det A) \le \prod_{k \in \iota} \mathrm{Re}(\det(A[f^{-1}(k)]))$. -/
theorem PosSemidef.re_det_le_prod_re_submatrix [Fintype ι] [DecidableEq ι] (f : n → ι)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    RCLike.re A.det ≤ ∏ k : ι, RCLike.re (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det := by
  have h := RCLike.re_le_re (hA.det_le_prod_submatrix f)
  rwa [prod_submatrix_det_eq_ofReal f hA, RCLike.ofReal_re] at h

/-- Real specialization of the **general Hadamard–Fischer block partition inequality**. -/
theorem PosSemidef.det_le_prod_submatrix_real [Fintype ι] [DecidableEq ι] (f : n → ι)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.det ≤ ∏ k : ι, (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det :=
  hA.det_le_prod_submatrix f

/-- **General Hadamard–Fischer block partition inequality** (`Finset`-partition form): for any
pairwise disjoint `P : Finset (Finset n)` covering `Finset.univ`,
$\det(A) \le \prod_{B \in P} \det(A[B])$. -/
theorem PosSemidef.det_le_prod_submatrix_finset (P : Finset (Finset n))
    (hdisj : (P : Set (Finset n)).PairwiseDisjoint id)
    (hcover : P.biUnion id = Finset.univ) {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.det ≤ ∏ B ∈ P, (A.submatrix (fun x : B ↦ x.val) (fun x : B ↦ x.val)).det := by
  have hex (i : n) : ∃ B : P, i ∈ B.val := by
    have hi : i ∈ P.biUnion id := hcover.symm ▸ Finset.mem_univ i
    obtain ⟨B, hBP, hiB⟩ := Finset.mem_biUnion.mp hi
    exact ⟨⟨B, hBP⟩, hiB⟩
  choose f hf using hex
  have huniq : ∀ (i : n) (B : P), i ∈ B.val → f i = B := by
    intro i B hiB
    by_contra hne
    have hdis : Disjoint (f i).val B.val :=
      hdisj (f i).property B.property (fun h ↦ hne (Subtype.ext h))
    exact Finset.disjoint_left.mp hdis (hf i) hiB
  have hmain := hA.det_le_prod_submatrix f
  rw [← Finset.prod_coe_sort P
    (fun B ↦ (A.submatrix (fun x : B ↦ x.val) (fun x : B ↦ x.val)).det)]
  refine hmain.trans_eq (Finset.prod_congr rfl fun B _ ↦ ?_)
  let e : {i : n // f i = B} ≃ B.val :=
    { toFun := fun x ↦ ⟨x.val, by simpa only [x.property] using hf x.val⟩
      invFun := fun y ↦ ⟨y.val, huniq y.val B y.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hsub :
      A.submatrix (fun x : {i : n // f i = B} ↦ x.val) (fun x : {i : n // f i = B} ↦ x.val) =
        (A.submatrix (fun y : B.val ↦ y.val) (fun y : B.val ↦ y.val)).submatrix e e := by
    ext x y; rfl
  rw [hsub, det_submatrix_equiv_self]

/-- Real-part formulation of the `Finset`-partition **Hadamard–Fischer inequality**. -/
theorem PosSemidef.re_det_le_prod_re_submatrix_finset (P : Finset (Finset n))
    (hdisj : (P : Set (Finset n)).PairwiseDisjoint id)
    (hcover : P.biUnion id = Finset.univ) {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    RCLike.re A.det ≤
      ∏ B ∈ P, RCLike.re (A.submatrix (fun x : B ↦ x.val) (fun x : B ↦ x.val)).det := by
  have h := RCLike.re_le_re (hA.det_le_prod_submatrix_finset P hdisj hcover)
  have hprod : (∏ B ∈ P, (A.submatrix (fun x : B ↦ x.val) (fun x : B ↦ x.val)).det) =
      ((∏ B ∈ P,
        RCLike.re (A.submatrix (fun x : B ↦ x.val) (fun x : B ↦ x.val)).det : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    exact Finset.prod_congr rfl fun B _ ↦
      ((hA.submatrix (fun x : B ↦ x.val)).isHermitian.ofReal_re_det).symm
  rwa [hprod, RCLike.ofReal_re] at h

/-- **Hadamard's determinant inequality** recovered as the singleton-partition ($f = \mathrm{id}$)
specialization of `PosSemidef.det_le_prod_submatrix`. -/
theorem PosSemidef.det_le_prod_diag_of_fischer {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.det ≤ ∏ i : n, A i i := by
  have h := hA.det_le_prod_submatrix (id : n → n)
  refine h.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact det_toSquareBlock_id A i

end HadamardFischer

/-! ### Nontrivial $3 \times 3$ Separation and Indefinite Obstruction Witnesses -/

section Witnesses

/-- The positive-definite $3 \times 3$ matrix
$\begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 0 \\ 1 & 0 & 2 \end{pmatrix}$ over `𝕜`, strictly separating
Fischer's block bound from Hadamard's diagonal bound ($4 < 3 \cdot 2 = 6 < 2 \cdot 2 \cdot 2 = 8$).
-/
def fischerSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of ![![(2 : 𝕜), 1, 1], ![1, 2, 0], ![1, 0, 2]]

/-- Definitional expansion of `Matrix.fischerSeparationMatrix`. -/
theorem fischerSeparationMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    fischerSeparationMatrix 𝕜 =
      Matrix.of ![![(2 : 𝕜), 1, 1], ![1, 2, 0], ![1, 0, 2]] := by rfl

/-- Entrywise evaluation of `Matrix.fischerSeparationMatrix`. -/
@[simp, grind =] theorem fischerSeparationMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 3) :
    fischerSeparationMatrix 𝕜 i j = ![![(2 : 𝕜), 1, 1], ![1, 2, 0], ![1, 0, 2]] i j := by rfl

/-- `fischerSeparationMatrix 𝕜` is strictly positive definite (`A > 0`). -/
theorem posDef_fischerSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (fischerSeparationMatrix 𝕜).PosDef := by
  have hherm : (fischerSeparationMatrix 𝕜).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fischerSeparationMatrix_apply]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (fischerSeparationMatrix 𝕜 *ᵥ x) =
      star (x 0 + x 1) * (x 0 + x 1) + star (x 0 + x 2) * (x 0 + x 2) +
        star (x 1) * x 1 + star (x 2) * x 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, fischerSeparationMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.star_apply, star_add]
    ring
  rw [hquad]
  have hterm (z : 𝕜) : 0 ≤ star z * z := by simp [RCLike.star_def, RCLike.conj_mul]
  have hterm_pos {z : 𝕜} (hz : z ≠ 0) : (0 : 𝕜) < star z * z := by
    simpa [RCLike.star_def, RCLike.conj_mul] using
      (RCLike.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz)) :
        (0 : 𝕜) < ((‖z‖ ^ 2 : ℝ) : 𝕜))
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0])
  rcases hne with hx0 | hx1 | hx2
  · by_cases hx1 : x 1 = 0
    · have h01 : x 0 + x 1 ≠ 0 := by simpa [hx1] using hx0
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (hterm_pos h01) (hterm _)) (hterm _)) (hterm _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (add_nonneg (hterm _) (hterm _)) (hterm_pos hx1)) (hterm _)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (add_nonneg (hterm _) (hterm _)) (hterm_pos hx1)) (hterm _)
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (add_nonneg (hterm _) (hterm _)) (hterm _)) (hterm_pos hx2)

/-- The determinant of `Matrix.fischerSeparationMatrix 𝕜` equals `4`. -/
@[simp] theorem det_fischerSeparationMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (fischerSeparationMatrix 𝕜).det = 4 := by
  rw [fischerSeparationMatrix_def, det_fin_three]; norm_num

/-- Strict $3 \times 3$ separation of Fischer's block bound from Hadamard's diagonal bound:
for $A = \begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 0 \\ 1 & 0 & 2 \end{pmatrix} > 0$ partitioned into
$\{0, 1\} \sqcup \{2\}$,
$\det(A) = 4 < 3 \cdot 2 = 6 = \det(A[\{0, 1\}])\,\det(A[\{2\}]) < 8 = \prod_i A_{ii}$. -/
theorem fischerSeparationMatrix_strict_bounds (𝕜 : Type*) [RCLike 𝕜] :
    let A := fischerSeparationMatrix 𝕜
    let f : Fin 3 → Fin 2 := ![0, 0, 1]
    A.PosDef ∧ A.det = 4 ∧
      (∏ k : Fin 2, (A.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
        (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) = 6 ∧
      (∏ i : Fin 3, A i i) = 8 ∧
      A.det < ∏ k : Fin 2, (A.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
        (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det ∧
      (∏ k : Fin 2, (A.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
        (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) < ∏ i : Fin 3, A i i := by
  dsimp only
  let A := fischerSeparationMatrix 𝕜
  let f : Fin 3 → Fin 2 := ![0, 0, 1]
  have hdetA : A.det = 4 := det_fischerSeparationMatrix 𝕜
  have hprod_diag : (∏ i : Fin 3, A i i) = 8 := by
    rw [Fin.prod_univ_three]; simp [A, fischerSeparationMatrix_apply]; norm_num
  have hprod_blk : (∏ k : Fin 2, (A.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
      (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) = 6 := by
    rw [← det_hadamard_blockIndicatorMatrix f A, det_fin_three]
    simp [A, f, fischerSeparationMatrix_apply, blockIndicatorMatrix_apply]; norm_num
  refine ⟨posDef_fischerSeparationMatrix 𝕜, hdetA, hprod_blk, hprod_diag, ?_, ?_⟩
  · rw [hdetA, hprod_blk]; exact_mod_cast (by norm_num : (4 : ℝ) < 6)
  · rw [hprod_blk, hprod_diag]; exact_mod_cast (by norm_num : (6 : ℝ) < 8)

/-- The Hermitian indefinite $3 \times 3$ matrix
$\begin{pmatrix} 1 & 2 & 2 \\ 2 & 1 & 2 \\ 2 & 2 & 1 \end{pmatrix}$ over `𝕜`, providing a
negative witness showing that positive semidefiniteness cannot be relaxed to Hermiticity in
Fischer's inequality ($\det = 5 > (-3) \cdot 1 = -3$). -/
def fischerIndefiniteMatrix (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of ![![(1 : 𝕜), 2, 2], ![2, 1, 2], ![2, 2, 1]]

/-- Definitional expansion of `Matrix.fischerIndefiniteMatrix`. -/
theorem fischerIndefiniteMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    fischerIndefiniteMatrix 𝕜 =
      Matrix.of ![![(1 : 𝕜), 2, 2], ![2, 1, 2], ![2, 2, 1]] := by rfl

/-- Entrywise evaluation of `Matrix.fischerIndefiniteMatrix`. -/
@[simp, grind =] theorem fischerIndefiniteMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (i j : Fin 3) :
    fischerIndefiniteMatrix 𝕜 i j = ![![(1 : 𝕜), 2, 2], ![2, 1, 2], ![2, 2, 1]] i j := by rfl

/-- `fischerIndefiniteMatrix 𝕜` is Hermitian. -/
theorem isHermitian_fischerIndefiniteMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (fischerIndefiniteMatrix 𝕜).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fischerIndefiniteMatrix_apply]

/-- `fischerIndefiniteMatrix 𝕜` is not positive semidefinite (witnessed at $v = (1, -1, 0)$ where
$v^* M v = -2 < 0$). -/
theorem not_posSemidef_fischerIndefiniteMatrix (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (fischerIndefiniteMatrix 𝕜).PosSemidef := by
  intro hpsd
  let v : Fin 3 → 𝕜 := ![1, -1, 0]
  have h := hpsd.re_dotProduct_nonneg v
  have hval : star v ⬝ᵥ (fischerIndefiniteMatrix 𝕜 *ᵥ v) = (-2 : 𝕜) := by
    simp only [v, dotProduct, mulVec, Fin.sum_univ_three, fischerIndefiniteMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.star_apply, star_one, star_neg]
    norm_num
  rw [hval] at h
  have hre : RCLike.re (-2 : 𝕜) = -2 := by simp
  linarith

/-- The determinant of `Matrix.fischerIndefiniteMatrix 𝕜` equals `5`. -/
@[simp] theorem det_fischerIndefiniteMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (fischerIndefiniteMatrix 𝕜).det = 5 := by
  rw [fischerIndefiniteMatrix_def, det_fin_three]; norm_num

/-- Indefinite obstruction witness: for the Hermitian non-PSD matrix
$M = \begin{pmatrix} 1 & 2 & 2 \\ 2 & 1 & 2 \\ 2 & 2 & 1 \end{pmatrix}$ partitioned into
$\{0, 1\} \sqcup \{2\}$, one has
$\det(M) = 5 > -3 = (-3) \cdot 1 = \det(M[\{0, 1\}])\,\det(M[\{2\}])$, violating Fischer's
inequality. -/
theorem fischerIndefiniteMatrix_violates_fischer (𝕜 : Type*) [RCLike 𝕜] :
    let M := fischerIndefiniteMatrix 𝕜
    let f : Fin 3 → Fin 2 := ![0, 0, 1]
    M.IsHermitian ∧ ¬ M.PosSemidef ∧ M.det = 5 ∧
      (∏ k : Fin 2, (M.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
        (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) = -3 ∧
      (∏ k : Fin 2, (M.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
        (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) < M.det := by
  dsimp only
  let M := fischerIndefiniteMatrix 𝕜
  let f : Fin 3 → Fin 2 := ![0, 0, 1]
  have hdetM : M.det = 5 := det_fischerIndefiniteMatrix 𝕜
  have hprod_blk : (∏ k : Fin 2, (M.submatrix (fun x : {i : Fin 3 // f i = k} ↦ x.val)
      (fun x : {i : Fin 3 // f i = k} ↦ x.val)).det) = -3 := by
    rw [← det_hadamard_blockIndicatorMatrix f M, det_fin_three]
    simp [M, f, fischerIndefiniteMatrix_apply, blockIndicatorMatrix_apply]; norm_num
  refine ⟨isHermitian_fischerIndefiniteMatrix 𝕜, not_posSemidef_fischerIndefiniteMatrix 𝕜,
    hdetM, hprod_blk, ?_⟩
  rw [hdetM, hprod_blk]; exact_mod_cast (by norm_num : (-3 : ℝ) < 5)

end Witnesses

end Matrix
