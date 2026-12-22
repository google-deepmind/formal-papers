module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

/-!
# Block Krylov Subspaces, Block Arnoldi Decompositions, and Block FOM Projections

Block Krylov subspaces $\mathcal{K}_m(A, V_1)$, shift and affine invariance over commutative rings,
block coordinate selectors and padded block matrix calculus, block upper-Hessenberg and $m$-step
$p$-block Arnoldi decompositions, thick-restarted (deflated) block Arnoldi invariance on invariant
subspaces, block Full Orthogonalization Method (FOM) Galerkin orthogonality and Frobenius residual
norm identities, and concrete `Fin 2 × Fin 2` witnesses over `[RCLike 𝕜]`:

1. **Block Krylov subspaces & shift invariance (`Matrix.blockKrylovSubspace`)**: span of
   columns of $A^k V_1$ for $k < m$, step monotonicity, inductive step decomposition, shift
   invariance $\mathcal{K}_m(A - \tau I, V_1) = \mathcal{K}_m(A, V_1)$, and affine scaling
   invariance $\mathcal{K}_m(I - \tau A, V_1) = \mathcal{K}_m(A, V_1)$ for units $\tau$.
2. **Block coordinate selectors & padded block matrices**: canonical block selectors
   `Matrix.blockColProj`, `Matrix.firstBlockProj`, `Matrix.lastBlockProj`, column-block
   concatenation `Matrix.blockAppendCol`, top/bottom padding `Matrix.blockPadTop`,
   `Matrix.blockPadBottom`, `Matrix.blockEyePad`, and block extraction `Matrix.blockTopPart`,
   `Matrix.blockBottomPart` with `@[simp, grind =]` evaluation and multiplication identities.
3. **Block upper-Hessenberg & block Arnoldi decompositions (`Matrix.IsBlockHessenberg`,
   `Matrix.IsBlockArnoldiDecomp`)**: block upper-Hessenberg predicate, rectangular Hessenberg
   extension `Matrix.blockExtendHessenberg`, Galerkin compression $V^* A V = H$, shifted
   recurrence $(A - \tau I) V = [V, V_{\mathrm{next}}](\widetilde{H} - \tau \widetilde{I})$,
   and preconditioned recurrence
   $(I - \tau A) V = [V, V_{\mathrm{next}}](\widetilde{I} - \tau \widetilde{H})$.
4. **Thick-restarted block Arnoldi invariance & block FOM**: preservation of orthonormality and
   $A V_k^{\mathrm{new}} = V_{k+p}^{\mathrm{new}} \widetilde{H}_k^{\mathrm{new}}$ under
   $H$-invariant orthonormal subspaces $P$, general block FOM Galerkin orthogonality equivalence,
   residual collinearity and Frobenius norm identity, and concrete `Fin 2 × Fin 2` witnesses.

## Main declarations

- `Matrix.blockKrylovSubspace`, `Matrix.blockKrylovSubspace_add_smul_one`,
  `Matrix.blockKrylovSubspace_sub_smul_one`, `Matrix.blockKrylovSubspace_one_sub_smul_le`,
  `Matrix.blockKrylovSubspace_one_sub_smul_of_isUnit`.
- `Matrix.blockColProj`, `Matrix.firstBlockProj`, `Matrix.lastBlockProj`, `Matrix.blockAppendCol`,
  `Matrix.blockPadTop`, `Matrix.blockPadBottom`, `Matrix.blockEyePad`, `Matrix.blockTopPart`,
  `Matrix.blockBottomPart`, `Matrix.blockExtendHessenberg`.
- `Matrix.IsBlockHessenberg`, `Matrix.IsBlockArnoldiDecomp`,
  `Matrix.IsBlockArnoldiDecomp.isUnitaryCols_append`,
  `Matrix.IsBlockArnoldiDecomp.mul_eq_append`,
  `Matrix.IsBlockArnoldiDecomp.conjTranspose_mul_mul`,
  `Matrix.IsBlockArnoldiDecomp.shift`,
  `Matrix.IsBlockArnoldiDecomp.shift_mul_eq_append`,
  `Matrix.IsBlockArnoldiDecomp.one_sub_smul_mul_eq_append`,
  `Matrix.blockRestartExt`, `Matrix.IsBlockArnoldiDecomp.deflatedRestart`.
- `Matrix.IsBlockFOMSol`, `Matrix.isBlockFOMSol_iff_projected`,
  `Matrix.blockFOM_residual_eq`, `Matrix.blockFOM_residual_frobenius_norm`,
  `Matrix.exists_isBlockArnoldiDecomp_and_not_fin_four`.

## References

* Gang Wu, Hong-kui Pang, Jiang-li Sun, *Preconditioning the Restarted and Shifted Block FOM
  Algorithm for Matrix Exponential Computation*, arXiv:1405.0707 (2014) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Block Krylov subspaces and affine shift invariance -/

section BlockKrylovSemiring
variable {I J R : Type*} [Fintype I] [Semiring R]

/-- The order-$m$ block Krylov subspace
$\mathcal{K}_m(A, V_1) = \mathrm{span}_R \{ (A^k V_1)_{\bullet, j} \mid k < m,\, j \in J \}$. -/
def blockKrylovSubspace [DecidableEq I] (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    Submodule R (I → R) :=
  Submodule.span R {v : I → R | ∃ (k : ℕ) (_ : k < m) (j : J), v = ((A ^ k) * V₁).col j}

/-- Definitional expansion of `Matrix.blockKrylovSubspace`. -/
theorem blockKrylovSubspace_def [DecidableEq I] (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    A.blockKrylovSubspace V₁ m =
      Submodule.span R {v : I → R | ∃ (k : ℕ) (_ : k < m) (j : J), v = ((A ^ k) * V₁).col j} :=
  rfl

/-- The order-`0` block Krylov subspace is `⊥`. -/
@[simp, grind =] theorem blockKrylovSubspace_zero [DecidableEq I] (A : Matrix I I R)
    (V₁ : Matrix I J R) : A.blockKrylovSubspace V₁ 0 = ⊥ := by
  simp [blockKrylovSubspace_def]

/-- The order-`1` block Krylov subspace is the column span of `V₁`. -/
@[simp, grind =] theorem blockKrylovSubspace_one [DecidableEq I] (A : Matrix I I R)
    (V₁ : Matrix I J R) :
    A.blockKrylovSubspace V₁ 1 = Submodule.span R (Set.range V₁.col) := by
  rw [blockKrylovSubspace_def]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Nat.lt_one_iff, Set.mem_range]
  exact ⟨fun ⟨k, hk, j, hv⟩ ↦ ⟨j, by simpa [hk] using hv.symm⟩,
    fun ⟨j, hv⟩ ↦ ⟨0, rfl, j, by simpa using hv.symm⟩⟩

/-- Every column `(A ^ k * V₁).col j` with `k < m` lies in `A.blockKrylovSubspace V₁ m`. -/
theorem pow_mul_col_mem_blockKrylovSubspace [DecidableEq I] (A : Matrix I I R) (V₁ : Matrix I J R)
    {k m : ℕ} (hk : k < m) (j : J) : ((A ^ k) * V₁).col j ∈ A.blockKrylovSubspace V₁ m :=
  Submodule.subset_span ⟨k, hk, j, rfl⟩

/-- When `1 ≤ m`, every column `V₁.col j` lies in `A.blockKrylovSubspace V₁ m`. -/
theorem col_mem_blockKrylovSubspace_self [DecidableEq I] (A : Matrix I I R) (V₁ : Matrix I J R)
    {m : ℕ} (hm : 1 ≤ m) (j : J) : V₁.col j ∈ A.blockKrylovSubspace V₁ m := by
  simpa using A.pow_mul_col_mem_blockKrylovSubspace V₁ hm j

/-- Monotonicity of `Matrix.blockKrylovSubspace` in the step count `m`. -/
theorem blockKrylovSubspace_mono [DecidableEq I] (A : Matrix I I R) (V₁ : Matrix I J R)
    {k m : ℕ} (hkm : k ≤ m) : A.blockKrylovSubspace V₁ k ≤ A.blockKrylovSubspace V₁ m :=
  Submodule.span_mono fun _ ⟨r, hr, j, hv⟩ ↦ ⟨r, hr.trans_le hkm, j, hv⟩

end BlockKrylovSemiring

section BlockKrylovComm
variable {I J R : Type*} [Fintype I] [DecidableEq I]

/-- Inductive step expansion:
$\mathcal{K}_{m+1}(A, V_1) = \mathrm{span}(V_1) \sqcup A(\mathcal{K}_m(A, V_1))$. -/
theorem blockKrylovSubspace_succ_eq_sup [CommSemiring R] (A : Matrix I I R) (V₁ : Matrix I J R)
    (m : ℕ) :
    A.blockKrylovSubspace V₁ (m + 1) =
      Submodule.span R (Set.range V₁.col) ⊔ (A.blockKrylovSubspace V₁ m).map A.mulVecLin := by
  have hmap : (A.blockKrylovSubspace V₁ m).map A.mulVecLin ≤ A.blockKrylovSubspace V₁ (m + 1) := by
    rw [blockKrylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, j, rfl⟩, rfl⟩
    change A *ᵥ ((A ^ k * V₁).col j) ∈ A.blockKrylovSubspace V₁ (m + 1)
    rw [col_mul_eq_mulVec_col, mulVec_mulVec, ← pow_succ', ← col_mul_eq_mulVec_col]
    exact A.pow_mul_col_mem_blockKrylovSubspace V₁ (Nat.succ_lt_succ hk) j
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
    hj ▸ A.col_mem_blockKrylovSubspace_self V₁ (Nat.succ_pos m) j) hmap)
  rw [blockKrylovSubspace_def, Submodule.span_le]
  rintro _ ⟨_ | k, hk, j, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, by simp⟩)
  · refine Submodule.mem_sup_right ⟨(A ^ k * V₁).col j,
      A.pow_mul_col_mem_blockKrylovSubspace V₁ (Nat.lt_of_succ_lt_succ hk) j, ?_⟩
    change A *ᵥ ((A ^ k * V₁).col j) = (A ^ (k + 1) * V₁).col j
    rw [col_mul_eq_mulVec_col, mulVec_mulVec, ← pow_succ', ← col_mul_eq_mulVec_col]

private lemma smul_add_smul_one_pow_mul_col [CommSemiring R] (a c : R) (A : Matrix I I R)
    (V₁ : Matrix I J R) (k : ℕ) (j : J) :
    (((a • A + c • (1 : Matrix I I R)) ^ k) * V₁).col j =
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : R) * a ^ r * c ^ (k - r)) • ((A ^ r * V₁).col j) := by
  have hcomm : Commute (a • A) (c • (1 : Matrix I I R)) :=
    (Commute.one_right (a • A)).smul_right c
  rw [hcomm.add_pow, Matrix.sum_mul]
  ext i
  simp only [col_apply, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm :
      ((a • A) ^ r * (c • (1 : Matrix I I R)) ^ (k - r) * (k.choose r : Matrix I I R)) * V₁ =
        ((k.choose r : R) * a ^ r * c ^ (k - r)) • (A ^ r * V₁) := by
    rw [← nsmul_one (k.choose r)]
    simp only [← Nat.cast_smul_eq_nsmul R, smul_pow, one_pow, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul, mul_comm (a ^ r), mul_assoc]
  rw [hterm, Matrix.smul_apply, smul_eq_mul]

/-- For any scalars `a, c : R`, $\mathcal{K}_m(a A + c I, V_1) \le \mathcal{K}_m(A, V_1)$. -/
theorem blockKrylovSubspace_smul_add_smul_one_le [CommSemiring R] (a c : R)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (a • A + c • (1 : Matrix I I R)).blockKrylovSubspace V₁ m ≤ A.blockKrylovSubspace V₁ m := by
  rw [blockKrylovSubspace_def, Submodule.span_le]
  rintro _ ⟨k, hk, j, rfl⟩
  rw [smul_add_smul_one_pow_mul_col]
  refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
  exact A.pow_mul_col_mem_blockKrylovSubspace V₁
    ((Finset.mem_range_succ_iff.mp hr).trans_lt hk) j

/-- For any scalar shift `c : R`, $\mathcal{K}_m(A + c I, V_1) \le \mathcal{K}_m(A, V_1)$. -/
theorem blockKrylovSubspace_add_smul_one_le [CommSemiring R] (c : R)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (A + c • (1 : Matrix I I R)).blockKrylovSubspace V₁ m ≤ A.blockKrylovSubspace V₁ m := by
  simpa only [one_smul] using blockKrylovSubspace_smul_add_smul_one_le (1 : R) c A V₁ m

/-- **Shift invariance of block Krylov subspaces**: over a commutative ring,
$\mathcal{K}_m(A + c I, V_1) = \mathcal{K}_m(A, V_1)$ for every `c : R`. -/
@[simp] theorem blockKrylovSubspace_add_smul_one [CommRing R] (c : R)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (A + c • (1 : Matrix I I R)).blockKrylovSubspace V₁ m = A.blockKrylovSubspace V₁ m := by
  refine le_antisymm (blockKrylovSubspace_add_smul_one_le c A V₁ m) ?_
  have h := blockKrylovSubspace_add_smul_one_le (-c) (A + c • (1 : Matrix I I R)) V₁ m
  rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h

/-- **Subtraction shift invariance of block Krylov subspaces**:
$\mathcal{K}_m(A - \tau I, V_1) = \mathcal{K}_m(A, V_1)$ for every `τ : R`. -/
@[simp] theorem blockKrylovSubspace_sub_smul_one [CommRing R] (τ : R)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (A - τ • (1 : Matrix I I R)).blockKrylovSubspace V₁ m = A.blockKrylovSubspace V₁ m := by
  rw [sub_eq_add_neg, ← neg_smul, blockKrylovSubspace_add_smul_one]

/-- **Affine unit-scaling invariance of block Krylov subspaces**: if `IsUnit a`, then
$\mathcal{K}_m(a A + c I, V_1) = \mathcal{K}_m(A, V_1)$. -/
theorem blockKrylovSubspace_smul_add_smul_one_of_isUnit [CommRing R] {a : R} (ha : IsUnit a)
    (c : R) (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (a • A + c • (1 : Matrix I I R)).blockKrylovSubspace V₁ m = A.blockKrylovSubspace V₁ m := by
  rcases ha with ⟨u, rfl⟩
  refine le_antisymm (blockKrylovSubspace_smul_add_smul_one_le (u : R) c A V₁ m) ?_
  have h := blockKrylovSubspace_smul_add_smul_one_le ((u⁻¹ : Rˣ) : R) (-((u⁻¹ : Rˣ) : R) * c)
    ((u : R) • A + c • (1 : Matrix I I R)) V₁ m
  have hid : ((u⁻¹ : Rˣ) : R) • ((u : R) • A + c • (1 : Matrix I I R)) +
      (-((u⁻¹ : Rˣ) : R) * c) • (1 : Matrix I I R) = A := by
    rw [smul_add, smul_smul, Units.inv_mul, one_smul, smul_smul, add_assoc, ← add_smul]
    simp
  rwa [hid] at h

/-- For every `τ : R`, the preconditioned operator $I - \tau A$ generates a subspace of
$\mathcal{K}_m(A, V_1)$: $\mathcal{K}_m(I - \tau A, V_1) \le \mathcal{K}_m(A, V_1)$. -/
theorem blockKrylovSubspace_one_sub_smul_le [CommRing R] (τ : R)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (1 - τ • A).blockKrylovSubspace V₁ m ≤ A.blockKrylovSubspace V₁ m := by
  have heq : (1 : Matrix I I R) - τ • A = (-τ) • A + (1 : R) • (1 : Matrix I I R) := by
    rw [neg_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [heq]
  exact blockKrylovSubspace_smul_add_smul_one_le (-τ) 1 A V₁ m

/-- When `IsUnit τ`, the preconditioned operator $I - \tau A$ has the exact same order-$m$ block
Krylov subspace as $A$: $\mathcal{K}_m(I - \tau A, V_1) = \mathcal{K}_m(A, V_1)$. -/
theorem blockKrylovSubspace_one_sub_smul_of_isUnit [CommRing R] {τ : R} (hτ : IsUnit τ)
    (A : Matrix I I R) (V₁ : Matrix I J R) (m : ℕ) :
    (1 - τ • A).blockKrylovSubspace V₁ m = A.blockKrylovSubspace V₁ m := by
  have heq : (1 : Matrix I I R) - τ • A = (-τ) • A + (1 : R) • (1 : Matrix I I R) := by
    rw [neg_smul, one_smul, sub_eq_add_neg, add_comm]
  rw [heq]
  exact blockKrylovSubspace_smul_add_smul_one_of_isUnit hτ.neg 1 A V₁ m

end BlockKrylovComm

/-! ### 2. Block coordinate selectors and padded block matrices -/

section BlockSelectorsAndPadding

/-- Canonical `j`-th block column selector $E_j \in M_{mp \times p}(R)$ picking out rows
`((j, 0), ..., (j, p - 1))`. -/
def blockColProj (m p : ℕ) (j : Fin m) (R : Type*) [Zero R] [One R] :
    Matrix (Fin m × Fin p) (Fin p) R :=
  Matrix.of fun (b, r) c ↦ if b = j ∧ r = c then 1 else 0

/-- Definitional expansion of `Matrix.blockColProj`. -/
theorem blockColProj_def (m p : ℕ) (j : Fin m) (R : Type*) [Zero R] [One R] :
    blockColProj m p j R = Matrix.of fun (b, r) c ↦ if b = j ∧ r = c then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.blockColProj`. -/
@[simp, grind =] theorem blockColProj_apply {m p : ℕ} {j : Fin m} {R : Type*} [Zero R] [One R]
    (b : Fin m) (r c : Fin p) :
    blockColProj m p j R (b, r) c = if b = j ∧ r = c then 1 else 0 := rfl

/-- Orthonormality of the columns of `blockColProj m p j R` under transpose. -/
@[simp] theorem transpose_blockColProj_mul_blockColProj (m p : ℕ) (j : Fin m) (R : Type*)
    [Semiring R] : (blockColProj m p j R)ᵀ * blockColProj m p j R = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j, r) fun x hx ↦ by
    rcases x with ⟨b, s⟩
    have hne : ¬(b = j ∧ s = r) := fun ⟨hb, hs⟩ ↦ hx (by subst hb hs; rfl)
    simp [hne]]
  by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]

/-- Orthonormality of the columns of `blockColProj m p j R` under conjugate transpose. -/
@[simp] theorem conjTranspose_blockColProj_mul_blockColProj (m p : ℕ) (j : Fin m) (R : Type*)
    [Semiring R] [StarRing R] : (blockColProj m p j R)ᴴ * blockColProj m p j R = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j, r) fun x hx ↦ by
    rcases x with ⟨b, s⟩
    have hne : ¬(b = j ∧ s = r) := fun ⟨hb, hs⟩ ↦ hx (by subst hb hs; rfl)
    simp [hne]]
  by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]

/-- Every canonical block selector `blockColProj m p j R` has unitary columns. -/
theorem blockColProj_isUnitaryCols (m p : ℕ) (j : Fin m) (R : Type*)
    [Semiring R] [StarRing R] : (blockColProj m p j R).IsUnitaryCols :=
  isUnitaryCols_iff.mpr (conjTranspose_blockColProj_mul_blockColProj m p j R)

/-- Left multiplication by `(blockColProj m p j R)ᵀ` extracts the `j`-th $p$-row block. -/
@[simp] theorem transpose_blockColProj_mul {Q R : Type*} {m p : ℕ} [Semiring R] (j : Fin m)
    (Z : Matrix (Fin m × Fin p) Q R) (r : Fin p) (q : Q) :
    ((blockColProj m p j R)ᵀ * Z) r q = Z (j, r) q := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j, r) fun x hx ↦ by
    rcases x with ⟨b, s⟩
    have hne : ¬(b = j ∧ s = r) := fun ⟨hb, hs⟩ ↦ hx (by subst hb hs; rfl)
    simp [hne]]
  simp

/-- Right multiplication by `blockColProj m p j R` extracts the `j`-th $p$-column block. -/
@[simp] theorem mul_blockColProj {Q R : Type*} {m p : ℕ} [Semiring R]
    (H : Matrix Q (Fin m × Fin p) R) (j : Fin m) (q : Q) (c : Fin p) :
    (H * blockColProj m p j R) q c = H q (j, c) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j, c) fun x hx ↦ by
    rcases x with ⟨b, s⟩
    have hne : ¬(b = j ∧ s = c) := fun ⟨hb, hs⟩ ↦ hx (by subst hb hs; rfl)
    simp [hne]]
  simp

/-- Completeness of the orthogonal block projectors:
$\sum_{j=0}^{m-1} E_j E_j^{\mathrm{T}} = I_{mp}$. -/
@[simp] theorem sum_blockColProj_mul_transpose (m p : ℕ) (R : Type*) [Semiring R] :
    ∑ j : Fin m, blockColProj m p j R * (blockColProj m p j R)ᵀ = 1 := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, blockColProj_apply, transpose_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single b₁ (fun j _ hj ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hj.symm])
    (by simp)]
  rw [Fintype.sum_eq_single r₁ fun c hc ↦ by simp [hc.symm]]
  by_cases h : (b₁, r₁) = (b₂, r₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
  · have hne : ¬(b₂ = b₁ ∧ r₂ = r₁) := fun ⟨hb, hr⟩ ↦ h (by subst hb hr; rfl)
    simp [h, hne]

/-- First block selector $E_1 \in M_{mp \times p}(R)$ (zero when `m = 0`). -/
def firstBlockProj (m p : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin m × Fin p) (Fin p) R :=
  if h : 0 < m then blockColProj m p ⟨0, h⟩ R else 0

/-- Definitional expansion of `Matrix.firstBlockProj`. -/
theorem firstBlockProj_def (m p : ℕ) (R : Type*) [Zero R] [One R] :
    firstBlockProj m p R = if h : 0 < m then blockColProj m p ⟨0, h⟩ R else 0 := rfl

/-- On `m + 1`, `firstBlockProj (m + 1) p R` is `blockColProj (m + 1) p 0 R`. -/
@[simp] theorem firstBlockProj_succ (m p : ℕ) (R : Type*) [Zero R] [One R] :
    firstBlockProj (m + 1) p R = blockColProj (m + 1) p 0 R := by
  rw [firstBlockProj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Nat.succ_pos m))

/-- Last block selector $E_m \in M_{mp \times p}(R)$ (zero when `m = 0`). -/
def lastBlockProj (m p : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin m × Fin p) (Fin p) R :=
  if h : 0 < m then blockColProj m p ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ R else 0

/-- Definitional expansion of `Matrix.lastBlockProj`. -/
theorem lastBlockProj_def (m p : ℕ) (R : Type*) [Zero R] [One R] :
    lastBlockProj m p R =
      if h : 0 < m then blockColProj m p ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ R else 0 := rfl

/-- On `m + 1`, `lastBlockProj (m + 1) p R` is `blockColProj (m + 1) p (Fin.last m) R`. -/
@[simp] theorem lastBlockProj_succ (m p : ℕ) (R : Type*) [Zero R] [One R] :
    lastBlockProj (m + 1) p R = blockColProj (m + 1) p (Fin.last m) R := by
  rw [lastBlockProj_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Nat.succ_pos m))

/-- When `0 < m`, `(firstBlockProj m p R)ᵀ * firstBlockProj m p R = 1`. -/
theorem transpose_firstBlockProj_mul_firstBlockProj {m : ℕ} (hm : 0 < m) (p : ℕ) (R : Type*)
    [Semiring R] : (firstBlockProj m p R)ᵀ * firstBlockProj m p R = 1 := by
  rw [firstBlockProj_def]
  split_ifs
  exact transpose_blockColProj_mul_blockColProj m p ⟨0, hm⟩ R

/-- When `0 < m`, `firstBlockProj m p R` has unitary columns. -/
theorem firstBlockProj_isUnitaryCols {m : ℕ} (hm : 0 < m) (p : ℕ) (R : Type*)
    [Semiring R] [StarRing R] : (firstBlockProj m p R).IsUnitaryCols := by
  rw [firstBlockProj_def]
  split_ifs
  exact blockColProj_isUnitaryCols m p ⟨0, hm⟩ R

/-- When `0 < m`, `(lastBlockProj m p R)ᵀ * lastBlockProj m p R = 1`. -/
theorem transpose_lastBlockProj_mul_lastBlockProj {m : ℕ} (hm : 0 < m) (p : ℕ) (R : Type*)
    [Semiring R] : (lastBlockProj m p R)ᵀ * lastBlockProj m p R = 1 := by
  rw [lastBlockProj_def]
  split_ifs
  exact transpose_blockColProj_mul_blockColProj m p ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ R

/-- When `0 < m`, `lastBlockProj m p R` has unitary columns. -/
theorem lastBlockProj_isUnitaryCols {m : ℕ} (hm : 0 < m) (p : ℕ) (R : Type*)
    [Semiring R] [StarRing R] : (lastBlockProj m p R).IsUnitaryCols := by
  rw [lastBlockProj_def]
  split_ifs
  exact blockColProj_isUnitaryCols m p ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ R

/-- Column-block concatenation $\mathcal{V}_{m+1} = [\mathcal{V}_m, V_{m+1}]$. -/
def blockAppendCol {I R : Type*} {m p : ℕ} (V : Matrix I (Fin m × Fin p) R)
    (V_next : Matrix I (Fin p) R) : Matrix I (Fin (m + 1) × Fin p) R :=
  Matrix.of fun i (b, c) ↦ Fin.lastCases (V_next i c) (fun b' ↦ V i (b', c)) b

/-- Definitional expansion of `Matrix.blockAppendCol`. -/
theorem blockAppendCol_def {I R : Type*} {m p : ℕ} (V : Matrix I (Fin m × Fin p) R)
    (V_next : Matrix I (Fin p) R) :
    blockAppendCol V V_next =
      Matrix.of fun i (b, c) ↦ Fin.lastCases (V_next i c) (fun b' ↦ V i (b', c)) b := rfl

/-- Evaluation of `Matrix.blockAppendCol` on the leading `m` blocks. -/
@[simp, grind =] theorem blockAppendCol_apply_castSucc {I R : Type*} {m p : ℕ}
    (V : Matrix I (Fin m × Fin p) R) (V_next : Matrix I (Fin p) R)
    (i : I) (b : Fin m) (c : Fin p) :
    blockAppendCol V V_next i (b.castSucc, c) = V i (b, c) := by
  simp [blockAppendCol_def]

/-- Evaluation of `Matrix.blockAppendCol` on the trailing block `Fin.last m`. -/
@[simp, grind =] theorem blockAppendCol_apply_last {I R : Type*} {m p : ℕ}
    (V : Matrix I (Fin m × Fin p) R) (V_next : Matrix I (Fin p) R) (i : I) (c : Fin p) :
    blockAppendCol V V_next i (Fin.last m, c) = V_next i c := by
  simp [blockAppendCol_def]

/-- Padding a matrix $M \in M_{mp \times q}(R)$ with $p$ zero rows at the bottom. -/
def blockPadTop {Q R : Type*} {m p : ℕ} [Zero R] (M : Matrix (Fin m × Fin p) Q R) :
    Matrix (Fin (m + 1) × Fin p) Q R :=
  Matrix.of fun (b, r) q ↦ Fin.lastCases 0 (fun b' ↦ M (b', r) q) b

/-- Definitional expansion of `Matrix.blockPadTop`. -/
theorem blockPadTop_def {Q R : Type*} {m p : ℕ} [Zero R] (M : Matrix (Fin m × Fin p) Q R) :
    blockPadTop M = Matrix.of fun (b, r) q ↦ Fin.lastCases 0 (fun b' ↦ M (b', r) q) b := rfl

/-- Evaluation of `Matrix.blockPadTop` on the leading `m` row blocks. -/
@[simp, grind =] theorem blockPadTop_apply_castSucc {Q R : Type*} {m p : ℕ} [Zero R]
    (M : Matrix (Fin m × Fin p) Q R) (b : Fin m) (r : Fin p) (q : Q) :
    blockPadTop M (b.castSucc, r) q = M (b, r) q := by
  simp [blockPadTop_def]

/-- Evaluation of `Matrix.blockPadTop` on the trailing zero row block `Fin.last m`. -/
@[simp, grind =] theorem blockPadTop_apply_last {Q R : Type*} {m p : ℕ} [Zero R]
    (M : Matrix (Fin m × Fin p) Q R) (r : Fin p) (q : Q) :
    blockPadTop M (Fin.last m, r) q = 0 := by
  simp [blockPadTop_def]

/-- Padding a matrix $N \in M_{p \times q}(R)$ with $mp$ zero rows at the top. -/
def blockPadBottom {Q R : Type*} {m p : ℕ} [Zero R] (N : Matrix (Fin p) Q R) :
    Matrix (Fin (m + 1) × Fin p) Q R :=
  Matrix.of fun (b, r) q ↦ Fin.lastCases (N r q) (fun _ ↦ 0) b

/-- Definitional expansion of `Matrix.blockPadBottom`. -/
theorem blockPadBottom_def {Q R : Type*} {m p : ℕ} [Zero R] (N : Matrix (Fin p) Q R) :
    blockPadBottom (m := m) N = Matrix.of fun (b, r) q ↦ Fin.lastCases (N r q) (fun _ ↦ 0) b :=
  rfl

/-- Evaluation of `Matrix.blockPadBottom` on the leading `m` zero row blocks. -/
@[simp, grind =] theorem blockPadBottom_apply_castSucc {Q R : Type*} {m p : ℕ} [Zero R]
    (N : Matrix (Fin p) Q R) (b : Fin m) (r : Fin p) (q : Q) :
    blockPadBottom (m := m) N (b.castSucc, r) q = 0 := by
  simp [blockPadBottom_def]

/-- Evaluation of `Matrix.blockPadBottom` on the trailing row block `Fin.last m`. -/
@[simp, grind =] theorem blockPadBottom_apply_last {Q R : Type*} {m p : ℕ} [Zero R]
    (N : Matrix (Fin p) Q R) (r : Fin p) (q : Q) :
    blockPadBottom (m := m) N (Fin.last m, r) q = N r q := by
  simp [blockPadBottom_def]

/-- The rectangular identity $\widetilde{I}_m = \begin{bmatrix} I_{mp} \\ 0 \end{bmatrix}$. -/
def blockEyePad (m p : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (m + 1) × Fin p) (Fin m × Fin p) R :=
  blockPadTop (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) R)

/-- Definitional expansion of `Matrix.blockEyePad`. -/
theorem blockEyePad_def (m p : ℕ) (R : Type*) [Zero R] [One R] :
    blockEyePad m p R = blockPadTop (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) R) := rfl

/-- Leading-block extraction $G(1:mp, :)$ of a matrix on `Fin (m + 1) × Fin p`. -/
def blockTopPart {Q R : Type*} {m p : ℕ} (G : Matrix (Fin (m + 1) × Fin p) Q R) :
    Matrix (Fin m × Fin p) Q R :=
  Matrix.of fun (b, r) q ↦ G (b.castSucc, r) q

/-- Definitional expansion of `Matrix.blockTopPart`. -/
theorem blockTopPart_def {Q R : Type*} {m p : ℕ} (G : Matrix (Fin (m + 1) × Fin p) Q R) :
    blockTopPart G = Matrix.of fun (b, r) q ↦ G (b.castSucc, r) q := rfl

/-- Entrywise evaluation of `Matrix.blockTopPart`. -/
@[simp, grind =] theorem blockTopPart_apply {Q R : Type*} {m p : ℕ}
    (G : Matrix (Fin (m + 1) × Fin p) Q R) (b : Fin m) (r : Fin p) (q : Q) :
    blockTopPart G (b, r) q = G (b.castSucc, r) q := rfl

/-- Trailing-block extraction $G(mp+1:(m+1)p, :)$ of a matrix on `Fin (m + 1) × Fin p`. -/
def blockBottomPart {Q R : Type*} {m p : ℕ} (G : Matrix (Fin (m + 1) × Fin p) Q R) :
    Matrix (Fin p) Q R :=
  Matrix.of fun r q ↦ G (Fin.last m, r) q

/-- Definitional expansion of `Matrix.blockBottomPart`. -/
theorem blockBottomPart_def {Q R : Type*} {m p : ℕ} (G : Matrix (Fin (m + 1) × Fin p) Q R) :
    blockBottomPart G = Matrix.of fun r q ↦ G (Fin.last m, r) q := rfl

/-- Entrywise evaluation of `Matrix.blockBottomPart`. -/
@[simp, grind =] theorem blockBottomPart_apply {Q R : Type*} {m p : ℕ}
    (G : Matrix (Fin (m + 1) × Fin p) Q R) (r : Fin p) (q : Q) :
    blockBottomPart G r q = G (Fin.last m, r) q := rfl

/-- `blockTopPart` cancels `blockPadTop`. -/
@[simp] theorem blockTopPart_blockPadTop {Q R : Type*} {m p : ℕ} [Zero R]
    (M : Matrix (Fin m × Fin p) Q R) : blockTopPart (blockPadTop M) = M := by
  ext ⟨b, r⟩ q; simp

/-- `blockBottomPart` annihilates `blockPadTop`. -/
@[simp] theorem blockBottomPart_blockPadTop {Q R : Type*} {m p : ℕ} [Zero R]
    (M : Matrix (Fin m × Fin p) Q R) : blockBottomPart (blockPadTop M) = 0 := by
  ext r q; simp

/-- `blockTopPart` annihilates `blockPadBottom`. -/
@[simp] theorem blockTopPart_blockPadBottom {Q R : Type*} {m p : ℕ} [Zero R]
    (N : Matrix (Fin p) Q R) : blockTopPart (blockPadBottom (m := m) N) = 0 := by
  ext ⟨b, r⟩ q; simp

/-- `blockBottomPart` cancels `blockPadBottom`. -/
@[simp] theorem blockBottomPart_blockPadBottom {Q R : Type*} {m p : ℕ} [Zero R]
    (N : Matrix (Fin p) Q R) : blockBottomPart (blockPadBottom (m := m) N) = N := by
  ext r q; simp

/-- Every block matrix on `Fin (m + 1) × Fin p` splits as `blockPadTop` plus `blockPadBottom`. -/
theorem blockPadTop_add_blockPadBottom {Q R : Type*} {m p : ℕ} [AddZeroClass R]
    (G : Matrix (Fin (m + 1) × Fin p) Q R) :
    blockPadTop (blockTopPart G) + blockPadBottom (blockBottomPart G) = G := by
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- When `0 < m`, `firstBlockProj (m + 1) p R = blockPadTop (firstBlockProj m p R)`. -/
theorem blockPadTop_firstBlockProj {m : ℕ} (hm : 0 < m) (p : ℕ) (R : Type*) [Zero R] [One R] :
    blockPadTop (firstBlockProj m p R) = firstBlockProj (m + 1) p R := by
  ext ⟨b, r⟩ c
  rw [firstBlockProj_def, firstBlockProj_succ]
  split_ifs
  induction b using Fin.lastCases with
  | cast b' =>
    rw [blockPadTop_apply_castSucc, blockColProj_apply, blockColProj_apply]
    congr 1; simp [Fin.ext_iff]
  | last =>
    rw [blockPadTop_apply_last, blockColProj_apply]
    split_ifs with h
    · obtain ⟨hb, -⟩ := h
      have h0 : (Fin.last m : Fin (m + 1)).val = 0 := congrArg Fin.val hb
      simp only [Fin.val_last] at h0
      exact False.elim (hm.ne' h0)
    · rfl

section BlockMultiplication
variable {I Q S R : Type*} [Semiring R]

/-- Multiplying `[V, V_next]` by a bottom-zero-padded matrix `blockPadTop M` yields `V * M`. -/
@[simp] theorem blockAppendCol_mul_blockPadTop {m p : ℕ} (V : Matrix I (Fin m × Fin p) R)
    (V_next : Matrix I (Fin p) R) (M : Matrix (Fin m × Fin p) Q R) :
    blockAppendCol V V_next * blockPadTop M = V * M := by
  ext i q
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_castSucc]
  simp only [blockAppendCol_apply_castSucc, blockPadTop_apply_castSucc,
    blockAppendCol_apply_last, blockPadTop_apply_last, mul_zero, Finset.sum_const_zero, add_zero]

/-- Multiplying `[V, V_next]` by a top-zero-padded matrix `blockPadBottom N` yields `V_next * N`. -/
@[simp] theorem blockAppendCol_mul_blockPadBottom {m p : ℕ} (V : Matrix I (Fin m × Fin p) R)
    (V_next : Matrix I (Fin p) R) (N : Matrix (Fin p) Q R) :
    blockAppendCol V V_next * blockPadBottom (m := m) N = V_next * N := by
  ext i q
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp

/-- Multiplying `[V, V_next]` by `blockEyePad m p R` recovers `V`. -/
@[simp] theorem blockAppendCol_mul_blockEyePad {m p : ℕ} (V : Matrix I (Fin m × Fin p) R)
    (V_next : Matrix I (Fin p) R) :
    blockAppendCol V V_next * blockEyePad m p R = V := by
  rw [blockEyePad_def, blockAppendCol_mul_blockPadTop, Matrix.mul_one]

/-- Scalar multiplication commutes with `blockPadTop`. -/
@[simp] theorem smul_blockPadTop {m p : ℕ} (c : R) (M : Matrix (Fin m × Fin p) Q R) :
    c • blockPadTop M = blockPadTop (c • M) := by
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- Scalar multiplication commutes with `blockPadBottom`. -/
@[simp] theorem smul_blockPadBottom {m p : ℕ} (c : R) (N : Matrix (Fin p) Q R) :
    c • blockPadBottom (m := m) N = blockPadBottom (c • N) := by
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- Addition distributes into `blockPadTop`. -/
@[simp] theorem blockPadTop_add {m p : ℕ} (M₁ M₂ : Matrix (Fin m × Fin p) Q R) :
    blockPadTop (M₁ + M₂) = blockPadTop M₁ + blockPadTop M₂ := by
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- Addition distributes into `blockPadBottom`. -/
@[simp] theorem blockPadBottom_add {m p : ℕ} (N₁ N₂ : Matrix (Fin p) Q R) :
    blockPadBottom (m := m) (N₁ + N₂) = blockPadBottom (m := m) N₁ + blockPadBottom (m := m) N₂ :=
  by
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- Right multiplication of `blockPadTop M` by `K : Matrix Q S R`. -/
@[simp] theorem blockPadTop_mul [Fintype Q] {m p : ℕ} (M : Matrix (Fin m × Fin p) Q R)
    (K : Matrix Q S R) : blockPadTop M * K = blockPadTop (M * K) := by
  ext ⟨b, r⟩ s
  induction b using Fin.lastCases with
  | cast b' => simp [Matrix.mul_apply]
  | last => simp [Matrix.mul_apply]

/-- Right multiplication of `blockPadBottom N` by `K : Matrix Q S R`. -/
@[simp] theorem blockPadBottom_mul [Fintype Q] {m p : ℕ} (N : Matrix (Fin p) Q R)
    (K : Matrix Q S R) : blockPadBottom (m := m) N * K = blockPadBottom (N * K) := by
  ext ⟨b, r⟩ s
  induction b using Fin.lastCases with
  | cast b' => simp [Matrix.mul_apply]
  | last => simp [Matrix.mul_apply]

end BlockMultiplication

section BlockStarMultiplication
variable {I Q S R : Type*} [Semiring R] [StarRing R]

/-- Inner product of two `blockPadTop` matrices equals `M₁ᴴ * M₂`. -/
@[simp] theorem conjTranspose_blockPadTop_mul_blockPadTop {m p : ℕ}
    (M₁ : Matrix (Fin m × Fin p) Q R) (M₂ : Matrix (Fin m × Fin p) S R) :
    (blockPadTop M₁)ᴴ * blockPadTop M₂ = M₁ᴴ * M₂ := by
  ext q s
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_castSucc]
  simp

/-- Inner product of two `blockPadBottom` matrices equals `N₁ᴴ * N₂`. -/
@[simp] theorem conjTranspose_blockPadBottom_mul_blockPadBottom {m p : ℕ}
    (N₁ : Matrix (Fin p) Q R) (N₂ : Matrix (Fin p) S R) :
    (blockPadBottom (m := m) N₁)ᴴ * blockPadBottom (m := m) N₂ = N₁ᴴ * N₂ := by
  ext q s
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp

/-- `blockPadTop` and `blockPadBottom` have mutually orthogonal column ranges. -/
@[simp] theorem conjTranspose_blockPadTop_mul_blockPadBottom {m p : ℕ}
    (M : Matrix (Fin m × Fin p) Q R) (N : Matrix (Fin p) S R) :
    (blockPadTop M)ᴴ * blockPadBottom (m := m) N = 0 := by
  ext q s
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp

/-- `blockPadBottom` and `blockPadTop` have mutually orthogonal column ranges. -/
@[simp] theorem conjTranspose_blockPadBottom_mul_blockPadTop {m p : ℕ}
    (N : Matrix (Fin p) Q R) (M : Matrix (Fin m × Fin p) S R) :
    (blockPadBottom (m := m) N)ᴴ * blockPadTop M = 0 := by
  ext q s
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp

/-- `[V, V_next]` has unitary columns whenever `V` and `V_next` have unitary columns and
`Vᴴ * V_next = 0`. -/
theorem isUnitaryCols_blockAppendCol [Fintype I] {m p : ℕ} {V : Matrix I (Fin m × Fin p) R}
    {V_next : Matrix I (Fin p) R} (hV : V.IsUnitaryCols) (hVn : V_next.IsUnitaryCols)
    (hVVn : Vᴴ * V_next = 0) : (blockAppendCol V V_next).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  induction b₁ using Fin.lastCases with
  | last =>
    induction b₂ using Fin.lastCases with
    | last =>
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (isUnitaryCols_iff.mp hVn) c₁) c₂
    | cast b₂' =>
      have hconj := congrArg star (congrFun (congrFun hVVn (b₂', c₂)) c₁)
      simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castSucc_lt_last b₂').ne', mul_comm] using
        hconj
  | cast b₁' =>
    induction b₂ using Fin.lastCases with
    | last =>
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hVVn (b₁', c₁)) c₂
    | cast b₂' =>
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (isUnitaryCols_iff.mp hV) (b₁', c₁)) (b₂', c₂)

end BlockStarMultiplication

end BlockSelectorsAndPadding

/-! ### 3. Block upper-Hessenberg matrices and block Arnoldi decompositions -/

section BlockArnoldiDecomp

/-- A matrix `H : Matrix (Fin m × Fin p) (Fin m × Fin p) R` is *block upper Hessenberg* if every
$p \times p$ block strictly below the first block subdiagonal vanishes:
`H (i, r) (j, c) = 0` whenever `(j : ℕ) + 1 < (i : ℕ)`. -/
def IsBlockHessenberg {m p : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) : Prop :=
  ∀ (i j : Fin m) (r c : Fin p), (j : ℕ) + 1 < (i : ℕ) → H (i, r) (j, c) = 0

/-- Definitional expansion of `Matrix.IsBlockHessenberg`. -/
theorem isBlockHessenberg_def {m p : ℕ} {R : Type*} [Zero R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) :
    H.IsBlockHessenberg ↔ ∀ (i j : Fin m) (r c : Fin p), (j : ℕ) + 1 < (i : ℕ) →
      H (i, r) (j, c) = 0 := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockHessenberg`. -/
@[simp, grind =] theorem isBlockHessenberg_iff {m p : ℕ} {R : Type*} [Zero R]
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) R} :
    H.IsBlockHessenberg ↔ ∀ (i j : Fin m) (r c : Fin p), (j : ℕ) + 1 < (i : ℕ) →
      H (i, r) (j, c) = 0 := Iff.rfl

/-- Adding a scalar multiple of `1` preserves `Matrix.IsBlockHessenberg`. -/
theorem IsBlockHessenberg.add_smul_one {m p : ℕ} {R : Type*} [Semiring R]
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) R} (hH : H.IsBlockHessenberg) (c : R) :
    (H + c • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) R)).IsBlockHessenberg := by
  intro i j r s hij
  have hne : (i, r) ≠ (j, s) := fun h ↦ by
    have := congrArg (fun x : Fin m × Fin p ↦ (x.1 : ℕ)) h
    dsimp at this
    omega
  simp [hH i j r s hij, hne]

/-- Subtracting a scalar multiple of `1` preserves `Matrix.IsBlockHessenberg`. -/
theorem IsBlockHessenberg.sub_smul_one {m p : ℕ} {R : Type*} [Ring R]
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) R} (hH : H.IsBlockHessenberg) (τ : R) :
    (H - τ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) R)).IsBlockHessenberg := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact hH.add_smul_one (-τ)

/-- The extended $(m+1)p \times mp$ block upper-Hessenberg matrix
$\widetilde{\mathcal{H}}_m =
\begin{bmatrix} \mathcal{H}_m \\ H_{m+1,m} E_m^{\mathrm{T}} \end{bmatrix}$. -/
def blockExtendHessenberg {m p : ℕ} {R : Type*} [Semiring R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    Matrix (Fin (m + 1) × Fin p) (Fin m × Fin p) R :=
  blockPadTop H + blockPadBottom (H_sub * (lastBlockProj m p R)ᵀ)

/-- Definitional expansion of `Matrix.blockExtendHessenberg`. -/
theorem blockExtendHessenberg_def {m p : ℕ} {R : Type*} [Semiring R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    blockExtendHessenberg H H_sub =
      blockPadTop H + blockPadBottom (H_sub * (lastBlockProj m p R)ᵀ) := rfl

/-- Leading-block extraction of `blockExtendHessenberg H H_sub` recovers `H`. -/
@[simp] theorem blockTopPart_blockExtendHessenberg {m p : ℕ} {R : Type*} [Semiring R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    blockTopPart (blockExtendHessenberg H H_sub) = H := by
  ext ⟨b, r⟩ q
  simp [blockExtendHessenberg_def]

/-- Trailing-block extraction of `blockExtendHessenberg H H_sub` recovers
`H_sub * (lastBlockProj m p R)ᵀ`. -/
@[simp] theorem blockBottomPart_blockExtendHessenberg {m p : ℕ} {R : Type*} [Semiring R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    blockBottomPart (blockExtendHessenberg H H_sub) = H_sub * (lastBlockProj m p R)ᵀ := by
  ext r q
  simp [blockExtendHessenberg_def]

/-- Multiplying `[V, V_next]` by `blockExtendHessenberg H H_sub` gives
`V * H + V_next * H_sub * (lastBlockProj m p R)ᵀ`. -/
theorem blockAppendCol_mul_blockExtendHessenberg {I R : Type*} {m p : ℕ} [Semiring R]
    (V : Matrix I (Fin m × Fin p) R) (V_next : Matrix I (Fin p) R)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    blockAppendCol V V_next * blockExtendHessenberg H H_sub =
      V * H + V_next * H_sub * (lastBlockProj m p R)ᵀ := by
  rw [blockExtendHessenberg_def, Matrix.mul_add, blockAppendCol_mul_blockPadTop,
    blockAppendCol_mul_blockPadBottom, Matrix.mul_assoc V_next]

/-- Shifted extended Hessenberg identity:
$\widetilde{\mathcal{H}}_m - \tau \widetilde{I}_m = \widetilde{\mathcal{H}_m - \tau I}$. -/
theorem blockExtendHessenberg_sub_smul_blockEyePad {m p : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) (τ : R) :
    blockExtendHessenberg H H_sub - τ • blockEyePad m p R =
      blockExtendHessenberg (H - τ • 1) H_sub := by
  rw [blockExtendHessenberg_def, blockExtendHessenberg_def, blockEyePad_def, smul_blockPadTop]
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp [sub_eq_add_neg]
  | last => simp

/-- Preconditioned extended Hessenberg identity:
$\widetilde{I}_m - \tau \widetilde{\mathcal{H}}_m =
\widetilde{(I - \tau \mathcal{H}_m), (-\tau H_{m+1,m})}$. -/
theorem blockEyePad_sub_smul_blockExtendHessenberg {m p : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) (τ : R) :
    blockEyePad m p R - τ • blockExtendHessenberg H H_sub =
      blockExtendHessenberg (1 - τ • H) (-τ • H_sub) := by
  rw [blockExtendHessenberg_def, blockExtendHessenberg_def, blockEyePad_def, smul_add,
    smul_blockPadTop, smul_blockPadBottom, ← Matrix.smul_mul]
  ext ⟨b, r⟩ q
  induction b using Fin.lastCases with
  | cast b' => simp
  | last => simp

/-- Gram matrix of `blockExtendHessenberg M H_sub`:
$\widetilde{M}^* \widetilde{M} =
M^* M + E_m H_{\mathrm{sub}}^* H_{\mathrm{sub}} E_m^{\mathrm{T}}$. -/
theorem conjTranspose_blockExtendHessenberg_mul_self {m p : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (M : Matrix (Fin m × Fin p) (Fin m × Fin p) R) (H_sub : Matrix (Fin p) (Fin p) R) :
    (blockExtendHessenberg M H_sub)ᴴ * blockExtendHessenberg M H_sub =
      Mᴴ * M + lastBlockProj m p R * H_subᴴ * H_sub * (lastBlockProj m p R)ᵀ := by
  rw [blockExtendHessenberg_def, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    conjTranspose_blockPadTop_mul_blockPadTop, conjTranspose_blockPadTop_mul_blockPadBottom,
    conjTranspose_blockPadBottom_mul_blockPadTop, conjTranspose_blockPadBottom_mul_blockPadBottom,
    add_zero, zero_add]
  congr 1
  have hlast : ((lastBlockProj m p R)ᵀ)ᴴ = lastBlockProj m p R := by
    rw [lastBlockProj_def]
    split_ifs with hm
    · ext ⟨b, r⟩ c; simp only [conjTranspose_apply, transpose_apply, blockColProj_apply]
      split_ifs <;> simp
    · ext ⟨b, r⟩ c; simp
  rw [conjTranspose_mul, hlast]
  simp only [Matrix.mul_assoc]

/-- An $m$-step $p$-block Arnoldi decomposition of $A \in M_{n \times n}(\mathbb{K})$:
$\mathcal{V}_m^* \mathcal{V}_m = I_{mp}$, $V_{m+1}^* V_{m+1} = I_p$,
$\mathcal{V}_m^* V_{m+1} = 0$, $\mathcal{H}_m$ is block upper Hessenberg, and
$A \mathcal{V}_m = \mathcal{V}_m \mathcal{H}_m + V_{m+1} H_{m+1,m} E_m^{\mathrm{T}}$. -/
def IsBlockArnoldiDecomp {I : Type*} {m p : ℕ} {𝕜 : Type*} [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix I I 𝕜) (V : Matrix I (Fin m × Fin p) 𝕜)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜)
    (V_next : Matrix I (Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) : Prop :=
  V.IsUnitaryCols ∧ V_next.IsUnitaryCols ∧ Vᴴ * V_next = 0 ∧ H.IsBlockHessenberg ∧
    A * V = V * H + V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ

/-- Definitional expansion of `Matrix.IsBlockArnoldiDecomp`. -/
theorem isBlockArnoldiDecomp_def {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix I I 𝕜) (V : Matrix I (Fin m × Fin p) 𝕜)
    (H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜)
    (V_next : Matrix I (Fin p) 𝕜) (H_sub : Matrix (Fin p) (Fin p) 𝕜) :
    A.IsBlockArnoldiDecomp V H V_next H_sub ↔
      V.IsUnitaryCols ∧ V_next.IsUnitaryCols ∧ Vᴴ * V_next = 0 ∧ H.IsBlockHessenberg ∧
        A * V = V * H + V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockArnoldiDecomp`. -/
@[simp, grind =] theorem isBlockArnoldiDecomp_iff {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜} :
    A.IsBlockArnoldiDecomp V H V_next H_sub ↔
      V.IsUnitaryCols ∧ V_next.IsUnitaryCols ∧ Vᴴ * V_next = 0 ∧ H.IsBlockHessenberg ∧
        A * V = V * H + V_next * H_sub * (lastBlockProj m p 𝕜)ᵀ := Iff.rfl

/-- The concatenated basis $\mathcal{V}_{m+1} = [\mathcal{V}_m, V_{m+1}]$ has unitary columns. -/
theorem IsBlockArnoldiDecomp.isUnitaryCols_append {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) :
    (blockAppendCol V V_next).IsUnitaryCols :=
  isUnitaryCols_blockAppendCol h.1 h.2.1 h.2.2.1

/-- Extended Hessenberg form of the block Arnoldi recurrence:
$A \mathcal{V}_m = \mathcal{V}_{m+1} \widetilde{\mathcal{H}}_m$. -/
theorem IsBlockArnoldiDecomp.mul_eq_append {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) :
    A * V = blockAppendCol V V_next * blockExtendHessenberg H H_sub := by
  rw [blockAppendCol_mul_blockExtendHessenberg, h.2.2.2.2]

/-- Block Galerkin compression: $\mathcal{V}_m^* A \mathcal{V}_m = \mathcal{H}_m$. -/
theorem IsBlockArnoldiDecomp.conjTranspose_mul_mul {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Ring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) :
    Vᴴ * A * V = H := by
  rw [Matrix.mul_assoc, h.2.2.2.2, Matrix.mul_add, ← Matrix.mul_assoc Vᴴ V H,
    isUnitaryCols_iff.mp h.1, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ (V_next * H_sub),
    ← Matrix.mul_assoc Vᴴ V_next H_sub, h.2.2.1, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Subdiagonal block recovery: $V_{m+1}^* A \mathcal{V}_m = H_{m+1,m} E_m^{\mathrm{T}}$. -/
theorem IsBlockArnoldiDecomp.conjTranspose_next_mul_mul {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Ring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) :
    V_nextᴴ * A * V = H_sub * (lastBlockProj m p 𝕜)ᵀ := by
  have hVnV : V_nextᴴ * V = 0 := by
    simpa [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h.2.2.1
  rw [Matrix.mul_assoc, h.2.2.2.2, Matrix.mul_add, ← Matrix.mul_assoc V_nextᴴ V H, hVnV,
    Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V_nextᴴ (V_next * H_sub),
    ← Matrix.mul_assoc V_nextᴴ V_next H_sub, isUnitaryCols_iff.mp h.2.1, Matrix.one_mul]

/-- Invariant-subspace breakdown: if $H_{m+1,m} = 0$, then
$A \mathcal{V}_m = \mathcal{V}_m \mathcal{H}_m$. -/
theorem IsBlockArnoldiDecomp.mul_eq_of_eq_zero {I : Type*} {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [Ring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) (hh : H_sub = 0) :
    A * V = V * H := by
  rw [h.2.2.2.2, hh, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- **Shifted block Arnoldi decomposition**: if $(\mathcal{V}_m, \mathcal{H}_m, V_{m+1}, H_{m+1,m})$
is a block Arnoldi decomposition of $A$, then
$(\mathcal{V}_m, \mathcal{H}_m - \tau I, V_{m+1}, H_{m+1,m})$ is a block Arnoldi decomposition of
$A - \tau I$. -/
theorem IsBlockArnoldiDecomp.shift {I : Type*} [DecidableEq I] {m p : ℕ} {𝕜 : Type*}
    [Fintype I] [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (A - τ • (1 : Matrix I I 𝕜)).IsBlockArnoldiDecomp V (H - τ • 1) V_next H_sub := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.sub_smul_one τ, ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h.2.2.2.2]
  abel

/-- Extended shifted block Arnoldi recurrence:
$(A - \tau I) \mathcal{V}_m =
\mathcal{V}_{m+1}(\widetilde{\mathcal{H}}_m - \tau \widetilde{I}_m)$. -/
theorem IsBlockArnoldiDecomp.shift_mul_eq_append {I : Type*} [DecidableEq I] {m p : ℕ}
    {𝕜 : Type*} [Fintype I] [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    (A - τ • (1 : Matrix I I 𝕜)) * V =
      blockAppendCol V V_next * (blockExtendHessenberg H H_sub - τ • blockEyePad m p 𝕜) := by
  rw [blockExtendHessenberg_sub_smul_blockEyePad, (h.shift τ).mul_eq_append]

/-- Preconditioned block Arnoldi recurrence:
$(I - \tau A) \mathcal{V}_m =
\mathcal{V}_{m+1}(\widetilde{I}_m - \tau \widetilde{\mathcal{H}}_m)$. -/
theorem IsBlockArnoldiDecomp.one_sub_smul_mul_eq_append {I : Type*} [DecidableEq I] {m p : ℕ}
    {𝕜 : Type*} [Fintype I] [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub) (τ : 𝕜) :
    ((1 : Matrix I I 𝕜) - τ • A) * V =
      blockAppendCol V V_next * (blockEyePad m p 𝕜 - τ • blockExtendHessenberg H H_sub) := by
  rw [blockEyePad_sub_smul_blockExtendHessenberg, blockAppendCol_mul_blockExtendHessenberg,
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, h.2.2.2.2, smul_add, Matrix.mul_smul, Matrix.smul_mul, neg_smul,
    ← sub_eq_add_neg, sub_add_eq_sub_sub]

end BlockArnoldiDecomp

/-! ### 4. Thick-restarted (deflated) block Arnoldi invariance -/

section ThickRestartDeflation

/-- Block-diagonal extension $P_{k+p} = \begin{bmatrix} P_k & 0 \\ 0 & I_p \end{bmatrix}$
of an orthonormal Ritz/Schur basis $P_k \in M_{mp \times k}(R)$. -/
def blockRestartExt {m p k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin m × Fin p) (Fin k) R) :
    Matrix (Fin (m + 1) × Fin p) (Fin k ⊕ Fin p) R :=
  Matrix.of fun (b, r) col ↦ match col with
    | Sum.inl j => blockPadTop P (b, r) j
    | Sum.inr c => blockPadBottom (1 : Matrix (Fin p) (Fin p) R) (b, r) c

/-- Definitional expansion of `Matrix.blockRestartExt`. -/
theorem blockRestartExt_def {m p k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin m × Fin p) (Fin k) R) :
    blockRestartExt P = Matrix.of fun (b, r) col ↦ match col with
      | Sum.inl j => blockPadTop P (b, r) j
      | Sum.inr c => blockPadBottom (1 : Matrix (Fin p) (Fin p) R) (b, r) c := rfl

/-- Left column block evaluation of `Matrix.blockRestartExt`. -/
@[simp, grind =] theorem blockRestartExt_apply_inl {m p k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin m × Fin p) (Fin k) R) (row : Fin (m + 1) × Fin p) (j : Fin k) :
    blockRestartExt P row (Sum.inl j) = blockPadTop P row j := rfl

/-- Right column block evaluation of `Matrix.blockRestartExt`. -/
@[simp, grind =] theorem blockRestartExt_apply_inr {m p k : ℕ} {R : Type*} [Zero R] [One R]
    (P : Matrix (Fin m × Fin p) (Fin k) R) (row : Fin (m + 1) × Fin p) (c : Fin p) :
    blockRestartExt P row (Sum.inr c) =
      blockPadBottom (1 : Matrix (Fin p) (Fin p) R) row c := rfl

/-- When $P_k$ has unitary columns ($P_k^* P_k = I_k$), $P_{k+p}$ has unitary columns. -/
theorem blockRestartExt_isUnitaryCols {m p k : ℕ} {R : Type*} [Semiring R] [StarRing R]
    {P : Matrix (Fin m × Fin p) (Fin k) R} (hP : P.IsUnitaryCols) :
    (blockRestartExt P).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext c₁ c₂
  rcases c₁ with j₁ | r₁ <;> rcases c₂ with j₂ | r₂
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      (congrFun (congrFun (conjTranspose_blockPadTop_mul_blockPadTop P P) j₁) j₂).trans
        (congrFun (congrFun (isUnitaryCols_iff.mp hP) j₁) j₂)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (conjTranspose_blockPadTop_mul_blockPadBottom P
        (1 : Matrix (Fin p) (Fin p) R)) j₁) r₂
  · simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (conjTranspose_blockPadBottom_mul_blockPadTop
        (1 : Matrix (Fin p) (Fin p) R) P) r₁) j₂
  · have h1 := congrFun (congrFun (conjTranspose_blockPadBottom_mul_blockPadBottom (m := m)
      (1 : Matrix (Fin p) (Fin p) R) (1 : Matrix (Fin p) (Fin p) R)) r₁) r₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1

/-- Left $k$ columns of $\mathcal{V}_{m+1} P_{k+p}$ equal $\mathcal{V}_m P_k$. -/
@[simp] theorem blockAppendCol_mul_blockRestartExt_inl {I R : Type*} {m p k : ℕ} [Semiring R]
    (V : Matrix I (Fin m × Fin p) R) (V_next : Matrix I (Fin p) R)
    (P : Matrix (Fin m × Fin p) (Fin k) R) (i : I) (j : Fin k) :
    (blockAppendCol V V_next * blockRestartExt P) i (Sum.inl j) = (V * P) i j := by
  have h := congrFun (congrFun (blockAppendCol_mul_blockPadTop V V_next P) i) j
  simpa [Matrix.mul_apply] using h

/-- Right $p$ columns of $\mathcal{V}_{m+1} P_{k+p}$ equal $V_{m+1}$. -/
@[simp] theorem blockAppendCol_mul_blockRestartExt_inr {I R : Type*} {m p k : ℕ} [Semiring R]
    (V : Matrix I (Fin m × Fin p) R) (V_next : Matrix I (Fin p) R)
    (P : Matrix (Fin m × Fin p) (Fin k) R) (i : I) (c : Fin p) :
    (blockAppendCol V V_next * blockRestartExt P) i (Sum.inr c) = V_next i c := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc, Matrix.one_apply]

/-- **Thick-restarted (deflated) block Arnoldi invariance**: given a block Arnoldi decomposition
$A \mathcal{V}_m = \mathcal{V}_{m+1} \widetilde{\mathcal{H}}_m$ and an orthonormal basis
$P_k \in M_{mp \times k}(\mathbb{K})$ ($P_k^* P_k = I_k$) of a $k$-dimensional
$\mathcal{H}_m$-invariant subspace ($\mathcal{H}_m P_k = P_k S_k$), let
$\mathcal{V}_{k+p}^{\mathrm{new}} = \mathcal{V}_{m+1} P_{k+p}$,
$\mathcal{V}_k^{\mathrm{new}} = \mathcal{V}_m P_k$,
and $\widetilde{\mathcal{H}}_k^{\mathrm{new}} = P_{k+p}^* \widetilde{\mathcal{H}}_m P_k$. Then:
1. Both $\mathcal{V}_{k+p}^{\mathrm{new}}$ and $\mathcal{V}_k^{\mathrm{new}}$ have unitary columns.
2. $\widetilde{\mathcal{H}}_k^{\mathrm{new}}$ has top block $P_k^* \mathcal{H}_m P_k$ and
   bottom block $H_{m+1,m} E_m^{\mathrm{T}} P_k$.
3. The thick-restarted block Arnoldi relation
   $A \mathcal{V}_k^{\mathrm{new}} =
   \mathcal{V}_{k+p}^{\mathrm{new}} \widetilde{\mathcal{H}}_k^{\mathrm{new}}$
   holds identically. -/
theorem IsBlockArnoldiDecomp.deflatedRestart {I : Type*} {m p k : ℕ} {𝕜 : Type*}
    [Fintype I] [Semiring 𝕜] [StarRing 𝕜]
    {A : Matrix I I 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {H : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {H_sub : Matrix (Fin p) (Fin p) 𝕜}
    (h : A.IsBlockArnoldiDecomp V H V_next H_sub)
    {P : Matrix (Fin m × Fin p) (Fin k) 𝕜} (hP : P.IsUnitaryCols)
    {S : Matrix (Fin k) (Fin k) 𝕜} (hinv : H * P = P * S) :
    let V_new := blockAppendCol V V_next * blockRestartExt P
    let V_k_new := V * P
    let H_k_new := (blockRestartExt P)ᴴ * blockExtendHessenberg H H_sub * P
    V_new.IsUnitaryCols ∧ V_k_new.IsUnitaryCols ∧
      (∀ j₁ j₂ : Fin k, H_k_new (Sum.inl j₁) j₂ = (Pᴴ * H * P) j₁ j₂) ∧
      (∀ r : Fin p, ∀ j : Fin k,
        H_k_new (Sum.inr r) j = (H_sub * (lastBlockProj m p 𝕜)ᵀ * P) r j) ∧
      A * V_k_new = V_new * H_k_new := by
  intro V_new V_k_new H_k_new
  have hVnew : V_new.IsUnitaryCols :=
    h.isUnitaryCols_append.mul (blockRestartExt_isUnitaryCols hP)
  have hVk : V_k_new.IsUnitaryCols := h.1.mul hP
  have htop : ∀ j₁ j₂ : Fin k, H_k_new (Sum.inl j₁) j₂ = (Pᴴ * H * P) j₁ j₂ := by
    intro j₁ j₂
    rw [Matrix.mul_assoc Pᴴ H P]
    simp only [H_k_new, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
      conjTranspose_apply, blockRestartExt_apply_inl, blockPadTop_apply_castSucc,
      blockPadTop_apply_last, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
      blockExtendHessenberg_def, Matrix.add_apply, blockPadBottom_apply_castSucc,
      Matrix.mul_assoc]
  have hbot : ∀ r : Fin p, ∀ j : Fin k,
      H_k_new (Sum.inr r) j = (H_sub * (lastBlockProj m p 𝕜)ᵀ * P) r j := by
    intro r j
    simp [H_k_new, blockExtendHessenberg_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_castSucc, Matrix.one_apply, apply_ite star, star_one, star_zero]
  have hproj : blockRestartExt P * H_k_new = blockExtendHessenberg H H_sub * P := by
    have hS : S = Pᴴ * H * P := by
      rw [← Matrix.one_mul S, ← isUnitaryCols_iff.mp hP, Matrix.mul_assoc Pᴴ P S, ← hinv,
        ← Matrix.mul_assoc]
    ext ⟨b, r⟩ j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    induction b using Fin.lastCases with
    | cast b' =>
      have hsum1 : ∑ x : Fin k, blockRestartExt P (b'.castSucc, r) (Sum.inl x) *
          H_k_new (Sum.inl x) j = (P * S) (b', r) j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [blockRestartExt_apply_inl, blockPadTop_apply_castSucc, htop x j, hS]
      have hsum2 : ∑ x : Fin p, blockRestartExt P (b'.castSucc, r) (Sum.inr x) *
          H_k_new (Sum.inr x) j = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hsum1, hsum2, add_zero, ← hinv]
      simp [blockExtendHessenberg_def, Matrix.mul_apply, Fintype.sum_prod_type]
    | last =>
      have hsum1 : ∑ x : Fin k, blockRestartExt P (Fin.last m, r) (Sum.inl x) *
          H_k_new (Sum.inl x) j = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      have hsum2 : ∑ x : Fin p, blockRestartExt P (Fin.last m, r) (Sum.inr x) *
          H_k_new (Sum.inr x) j = (H_sub * (lastBlockProj m p 𝕜)ᵀ * P) r j := by
        rw [Finset.sum_eq_single r (fun x _ hx ↦ by
          rw [blockRestartExt_apply_inr, blockPadBottom_apply_last, Matrix.one_apply_ne hx.symm,
            zero_mul]) (by simp)]
        rw [blockRestartExt_apply_inr, blockPadBottom_apply_last, Matrix.one_apply_eq, one_mul,
          hbot r j]
      rw [hsum1, hsum2, zero_add]
      simp [blockExtendHessenberg_def, Matrix.mul_apply, Fintype.sum_prod_type]
  have hrel : A * V_k_new = V_new * H_k_new := by
    calc A * V_k_new = (A * V) * P := (Matrix.mul_assoc A V P).symm
      _ = blockAppendCol V V_next * (blockExtendHessenberg H H_sub * P) := by
        rw [h.mul_eq_append, Matrix.mul_assoc]
      _ = V_new * H_k_new := by rw [← hproj, Matrix.mul_assoc]
  exact ⟨hVnew, hVk, htop, hbot, hrel⟩

end ThickRestartDeflation

/-! ### 5. Block FOM Galerkin orthogonality and Frobenius residual norm identity -/

section BlockFOM
variable {I : Type*} {m p q : ℕ} {𝕜 : Type*} [Fintype I]

/-- A correction `Z` defines a *block FOM solution* for `(M, B, X₀)` with respect to basis `V`
if `Vᴴ * (B - M * (X₀ + V * Z)) = 0`. -/
def IsBlockFOMSol [Ring 𝕜] [StarRing 𝕜] (M : Matrix I I 𝕜) (B X₀ : Matrix I (Fin q) 𝕜)
    (V : Matrix I (Fin m × Fin p) 𝕜) (Z : Matrix (Fin m × Fin p) (Fin q) 𝕜) : Prop :=
  Vᴴ * (B - M * (X₀ + V * Z)) = 0

/-- Definitional expansion of `Matrix.IsBlockFOMSol`. -/
theorem isBlockFOMSol_def [Ring 𝕜] [StarRing 𝕜] (M : Matrix I I 𝕜) (B X₀ : Matrix I (Fin q) 𝕜)
    (V : Matrix I (Fin m × Fin p) 𝕜) (Z : Matrix (Fin m × Fin p) (Fin q) 𝕜) :
    IsBlockFOMSol M B X₀ V Z ↔ Vᴴ * (B - M * (X₀ + V * Z)) = 0 := Iff.rfl

/-- Simplification characterization of `Matrix.IsBlockFOMSol`. -/
@[simp, grind =] theorem isBlockFOMSol_iff [Ring 𝕜] [StarRing 𝕜] {M : Matrix I I 𝕜}
    {B X₀ : Matrix I (Fin q) 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜} :
    IsBlockFOMSol M B X₀ V Z ↔ Vᴴ * (B - M * (X₀ + V * Z)) = 0 := Iff.rfl

/-- **Block FOM Galerkin–projected equivalence**: under an orthonormal block relation
$M \mathcal{V}_m = \mathcal{V}_m \mathcal{M}_m + V_{m+1} S_m E_m^{\mathrm{T}}$ with initial
residual $B - M X_0 = \mathcal{V}_m E_1 \widehat{R}$, Galerkin orthogonality
$\mathcal{V}_m^* (B - M(X_0 + \mathcal{V}_m Z)) = 0$ holds if and only if
$\mathcal{M}_m Z = E_1 \widehat{R}$. -/
theorem isBlockFOMSol_iff_projected [Ring 𝕜] [StarRing 𝕜] {M : Matrix I I 𝕜}
    {B X₀ : Matrix I (Fin q) 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {M_proj : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {S_sub : Matrix (Fin p) (Fin p) 𝕜}
    {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hV : V.IsUnitaryCols) (hVVn : Vᴴ * V_next = 0)
    (hMV : M * V = V * M_proj + V_next * S_sub * (lastBlockProj m p 𝕜)ᵀ)
    (hR0 : B - M * X₀ = V * (firstBlockProj m p 𝕜 * R_hat))
    (Z : Matrix (Fin m × Fin p) (Fin q) 𝕜) :
    IsBlockFOMSol M B X₀ V Z ↔ M_proj * Z = firstBlockProj m p 𝕜 * R_hat := by
  have hres : B - M * (X₀ + V * Z) =
      V * (firstBlockProj m p 𝕜 * R_hat - M_proj * Z) -
        V_next * (S_sub * (lastBlockProj m p 𝕜)ᵀ * Z) := by
    rw [Matrix.mul_add, ← sub_sub, hR0, ← Matrix.mul_assoc M V Z, hMV, Matrix.add_mul,
      Matrix.mul_assoc V M_proj Z, ← sub_sub, ← Matrix.mul_sub, Matrix.mul_assoc V_next S_sub,
      Matrix.mul_assoc V_next]
  rw [isBlockFOMSol_iff, hres, Matrix.mul_sub, ← Matrix.mul_assoc Vᴴ V, isUnitaryCols_iff.mp hV,
    Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V_next, hVVn, Matrix.zero_mul, sub_zero, sub_eq_zero,
    eq_comm]

/-- **Block FOM residual collinearity**: when $\mathcal{M}_m Z = E_1 \widehat{R}$, the block FOM
residual lies in the column space of $V_{m+1}$:
$B - M(X_0 + \mathcal{V}_m Z) = -V_{m+1}(S_m E_m^{\mathrm{T}} Z)$. -/
theorem blockFOM_residual_eq [Ring 𝕜] {M : Matrix I I 𝕜} {B X₀ : Matrix I (Fin q) 𝕜}
    {V : Matrix I (Fin m × Fin p) 𝕜} {M_proj : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {S_sub : Matrix (Fin p) (Fin p) 𝕜}
    {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hMV : M * V = V * M_proj + V_next * S_sub * (lastBlockProj m p 𝕜)ᵀ)
    (hR0 : B - M * X₀ = V * (firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜} (hZ : M_proj * Z = firstBlockProj m p 𝕜 * R_hat) :
    B - M * (X₀ + V * Z) = - (V_next * (S_sub * (lastBlockProj m p 𝕜)ᵀ * Z)) := by
  rw [Matrix.mul_add, ← sub_sub, hR0, ← Matrix.mul_assoc M V Z, hMV, Matrix.add_mul,
    Matrix.mul_assoc V M_proj Z, hZ, ← sub_sub, sub_self, zero_sub, Matrix.mul_assoc V_next S_sub,
    Matrix.mul_assoc V_next]

open scoped Matrix.Norms.Frobenius in
/-- **Block FOM Frobenius residual norm identity**: when $V_{m+1}$ has unitary columns and
$\mathcal{M}_m Z = E_1 \widehat{R}$,
$\|B - M(X_0 + \mathcal{V}_m Z)\|_F = \|S_m E_m^{\mathrm{T}} Z\|_F$. -/
theorem blockFOM_residual_frobenius_norm [RCLike 𝕜] {M : Matrix I I 𝕜}
    {B X₀ : Matrix I (Fin q) 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {M_proj : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {S_sub : Matrix (Fin p) (Fin p) 𝕜}
    {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hVn : V_next.IsUnitaryCols)
    (hMV : M * V = V * M_proj + V_next * S_sub * (lastBlockProj m p 𝕜)ᵀ)
    (hR0 : B - M * X₀ = V * (firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜} (hZ : M_proj * Z = firstBlockProj m p 𝕜 * R_hat) :
    ‖B - M * (X₀ + V * Z)‖ = ‖S_sub * (lastBlockProj m p 𝕜)ᵀ * Z‖ := by
  rw [blockFOM_residual_eq hMV hR0 hZ, norm_neg, hVn.frobenius_norm_mul_left]

/-- Every column of the block FOM residual lies in the column space of `V_next`. -/
theorem blockFOM_residual_collinear_cols [RCLike 𝕜] {M : Matrix I I 𝕜}
    {B X₀ : Matrix I (Fin q) 𝕜} {V : Matrix I (Fin m × Fin p) 𝕜}
    {M_proj : Matrix (Fin m × Fin p) (Fin m × Fin p) 𝕜}
    {V_next : Matrix I (Fin p) 𝕜} {S_sub : Matrix (Fin p) (Fin p) 𝕜}
    {R_hat : Matrix (Fin p) (Fin q) 𝕜}
    (hMV : M * V = V * M_proj + V_next * S_sub * (lastBlockProj m p 𝕜)ᵀ)
    (hR0 : B - M * X₀ = V * (firstBlockProj m p 𝕜 * R_hat))
    {Z : Matrix (Fin m × Fin p) (Fin q) 𝕜} (hZ : M_proj * Z = firstBlockProj m p 𝕜 * R_hat)
    (j : Fin q) :
    WithLp.toLp 2 (fun i : I ↦ (B - M * (X₀ + V * Z)) i j) ∈
      LinearMap.range V_next.toEuclideanLin := by
  classical
  let C : Matrix (Fin p) (Fin q) 𝕜 := - (S_sub * (lastBlockProj m p 𝕜)ᵀ * Z)
  refine ⟨WithLp.toLp 2 (fun r : Fin p ↦ C r j), WithLp.ofLp_injective 2 <| ?_⟩
  ext i
  rw [blockFOM_residual_eq hMV hR0 hZ, ← Matrix.mul_neg]
  change (V_next *ᵥ fun r ↦ C r j) i = (V_next * C) i j
  rw [Matrix.mul_apply, mulVec, dotProduct]

end BlockFOM

/-! ### 6. Non-vacuity and separation witnesses on `Fin 4` -/

section BlockArnoldiWitnesses

/-- Concrete `Fin 4` (`m = 3, p = 1`, dimension `4`) non-vacuity and separation witness for
`Matrix.IsBlockArnoldiDecomp` and `IsBlockArnoldiDecomp.deflatedRestart`:
exhibits a non-diagonal `4 × 4` matrix `A`, an orthonormal `4 × 3` block basis `V` with nonzero
block upper-Hessenberg `H`, a non-zero `4 × 1` next block `V_next` with `H_sub = 1`, a `k = 1`
invariant subspace `P` realizing the thick-restarted block Arnoldi recurrence, and a negative
witness failing `IsBlockArnoldiDecomp`. -/
theorem exists_isBlockArnoldiDecomp_and_not_fin_four (𝕜 : Type*) [RCLike 𝕜] :
    let V : Matrix (Fin 4) (Fin 3 × Fin 1) 𝕜 :=
      Matrix.of fun i (b, _) ↦ if (i : ℕ) = (b : ℕ) then (1 : 𝕜) else 0
    let H : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) 𝕜 :=
      Matrix.of fun (b₁, _) (b₂, _) ↦
        if (b₁ : ℕ) = 0 ∧ (b₂ : ℕ) = 0 then (2 : 𝕜)
        else if (b₁ : ℕ) = 1 ∧ (b₂ : ℕ) = 0 then (1 : 𝕜)
        else if (b₁ : ℕ) = 1 ∧ (b₂ : ℕ) = 1 then (3 : 𝕜)
        else if (b₁ : ℕ) = 2 ∧ (b₂ : ℕ) = 2 then (5 : 𝕜)
        else 0
    let V_next : Matrix (Fin 4) (Fin 1) 𝕜 :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 3 then (1 : 𝕜) else 0
    let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
      V * H * Vᴴ + V_next * (1 : Matrix (Fin 1) (Fin 1) 𝕜) * (lastBlockProj 3 1 𝕜)ᵀ * Vᴴ
    let P : Matrix (Fin 3 × Fin 1) (Fin 1) 𝕜 := blockColProj 3 1 2 𝕜
    (A.IsBlockArnoldiDecomp V H V_next 1 ∧
      (∀ (b : Fin 3) (r c₂ : Fin 1),
        (H * P) (b, r) c₂ = (P * Matrix.diagonal (fun _ : Fin 1 ↦ (5 : 𝕜))) (b, r) c₂)) ∧
      ¬ A.IsBlockArnoldiDecomp 0 H V_next 1 := by
  dsimp only
  set V : Matrix (Fin 4) (Fin 3 × Fin 1) 𝕜 :=
    Matrix.of fun i (b, _) ↦ if (i : ℕ) = (b : ℕ) then (1 : 𝕜) else 0
  set H : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) 𝕜 :=
    Matrix.of fun (b₁, _) (b₂, _) ↦
      if (b₁ : ℕ) = 0 ∧ (b₂ : ℕ) = 0 then (2 : 𝕜)
      else if (b₁ : ℕ) = 1 ∧ (b₂ : ℕ) = 0 then (1 : 𝕜)
      else if (b₁ : ℕ) = 1 ∧ (b₂ : ℕ) = 1 then (3 : 𝕜)
      else if (b₁ : ℕ) = 2 ∧ (b₂ : ℕ) = 2 then (5 : 𝕜)
      else 0
  set V_next : Matrix (Fin 4) (Fin 1) 𝕜 :=
    Matrix.of fun i _ ↦ if (i : ℕ) = 3 then (1 : 𝕜) else 0
  set A : Matrix (Fin 4) (Fin 4) 𝕜 :=
    V * H * Vᴴ + V_next * (1 : Matrix (Fin 1) (Fin 1) 𝕜) * (lastBlockProj 3 1 𝕜)ᵀ * Vᴴ
  set P : Matrix (Fin 3 × Fin 1) (Fin 1) 𝕜 := blockColProj 3 1 2 𝕜
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [V]
  have hVn : V_next.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext c₁ c₂
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases c₁; fin_cases c₂; simp [V_next]
  have hVVn : Vᴴ * V_next = 0 := by
    ext ⟨b, r⟩ c
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases b <;> (fin_cases r; fin_cases c; simp [V, V_next])
  have hH : H.IsBlockHessenberg := by
    intro i j r c hij
    fin_cases i <;> fin_cases j <;> simp_all [H]
  refine ⟨⟨⟨hV, hVn, hVVn, hH, ?_⟩, fun b r c₂ ↦ ?_⟩,
    fun hneg ↦ not_isUnitaryCols_zero hneg.1⟩
  · have hV1 : Vᴴ * V = 1 := isUnitaryCols_iff.mp hV
    rw [Matrix.add_mul, Matrix.mul_assoc (V * H), hV1, Matrix.mul_one,
      Matrix.mul_assoc _ Vᴴ V, hV1, Matrix.mul_one]
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases b <;> (fin_cases r; fin_cases c₂; simp [H, P])

end BlockArnoldiWitnesses

end Matrix
