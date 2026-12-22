module

public import PaperLib.GroupTheory.SingerCycle.UnitaryHermitian
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Multi-Block Diagonal Matrix Embeddings, Cyclic Shifts, and Diagonal Torus Intersections

Reusable matrix-group infrastructure for ordered partitions $d : \mathrm{Fin}\ k \to \mathbb{N}$:
multi-block diagonal embeddings into $\mathrm{GL}_n(R)$ and $\mathrm{GU}_n(E)$, cyclic shift
permutation coupling via `finRotate`, diagonalization of size-$2$ blocks under simultaneous block
and rotated-block invariance, and (under standard Lean axioms) conjugate intersections of diagonal
tori in both
$\mathrm{GL}_m(F)$ and $\mathrm{GU}_m(E)$ (including the sharp normality counterexample for
$\mathrm{GU}_2(2)$ and an explicit all-nonzero $3 \times 3$ unitary Householder matrix).

## Main declarations

- `Matrix.BlockScalar.blockStart`, `Matrix.BlockScalar.blockIndexEquiv`,
  `Matrix.BlockScalar.val_blockIndexEquiv`, `Matrix.BlockScalar.finRotate_blockIndexEquiv_of_lt`,
  `Matrix.BlockScalar.finRotate_blockIndexEquiv_last`: ordered partition offsets and cyclic shift
  endpoints.
- `Matrix.BlockScalar.blockDiagMatrix`, `Matrix.BlockScalar.blockDiagGLHom`,
  `Matrix.BlockScalar.blockDiagUnitaryHom`, `Matrix.BlockScalar.blockDiagGLSubgroup`,
  `Matrix.BlockScalar.blockDiagUnitarySubgroup`, `Matrix.BlockScalar.blockScalarGLHom`,
  `Matrix.BlockScalar.blockScalarUnitaryHom`, `Matrix.BlockScalar.reindexGLMulEquiv`,
  `Matrix.BlockScalar.reindexUnitaryMulEquiv`: multi-block diagonal embeddings, subgroup conjugation
  and intersection transport, and block-scalar commutation.
- `Matrix.BlockScalar.diagonalGL`, `Matrix.BlockScalar.diagonalGLSubgroup`,
  `Matrix.BlockScalar.diagonalUnitary`, `Matrix.BlockScalar.diagonalUnitarySubgroup`,
  `Matrix.BlockScalar.permGL`, `Matrix.BlockScalar.permUnitary`,
  `Matrix.BlockScalar.conj_inv_finRotate_blockScalarGLHom`,
  `Matrix.BlockScalar.conj_inv_finRotate_blockScalarUnitaryHom`,
  `Matrix.BlockScalar.isDiagonal_of_blockDiagGL_and_conj_inv_finRotate`,
  `Matrix.BlockScalar.isDiagonal_of_blockDiagUnitary_and_conj_inv_finRotate`: diagonal tori,
  permutation matrices, block-scalar cyclic shift, and size-$2$ block diagonalization.
- `Matrix.BlockScalar.exists_conj_inf_diagonalGL_eq_center`,
  `Matrix.BlockScalar.unitaryHouseholder`,
  `Matrix.BlockScalar.exists_conj_inf_diagonalUnitary_eq_center_of_natCast_ne_zero`,
  `Matrix.BlockScalar.exists_unitaryTwo_all_entries_ne_zero`,
  `Matrix.BlockScalar.exists_conj_inf_diagonalUnitary_two_eq_center`,
  `Matrix.BlockScalar.exists_two_conj_inf_diagonalUnitary_eq_center`,
  `Matrix.BlockScalar.exists_unitaryThree_all_entries_ne_zero_of_natCast_three_ne_zero`,
  `Matrix.BlockScalar.diagonalUnitarySubgroup_two_normal_of_card_two`: diagonal torus conjugate
  intersections in $\mathrm{GL}_m(F)$ and $\mathrm{GU}_m(E)$, Householder unitary matrices, and
  sharpness at $\mathrm{GU}_2(2)$.
- `Matrix.BlockScalar.diagonalGLSubgroup_zmod_three_witness`,
  `Matrix.BlockScalar.diagonalUnitarySubgroup_galoisField_two_two_witness`: concrete nontrivial
  witnesses.
-/

@[expose] public section

namespace Matrix.BlockScalar

open scoped Matrix

/-! ### 1. Ordered Partition Indexing -/

section PartitionIndexing

variable {k : ℕ}

/-- Cumulative offset `∑ j < i, d j` of block `i` in an ordered partition `d : Fin k → ℕ`. -/
def blockStart (d : Fin k → ℕ) (i : Fin k) : ℕ := ∑ j ∈ Finset.univ.filter (· < i), d j

lemma blockStart_def (d : Fin k → ℕ) (i : Fin k) :
    blockStart d i = ∑ j ∈ Finset.univ.filter (· < i), d j := rfl

@[simp, grind =]
theorem blockStart_zero [NeZero k] (d : Fin k → ℕ) : blockStart d 0 = 0 := by
  simp [blockStart_def]

/-- Advancing from block `i` to block `i + 1` adds `d i` to `blockStart d`. -/
theorem blockStart_succ (d : Fin k → ℕ) {i : Fin k} (hi : i.val + 1 < k) :
    blockStart d ⟨i.val + 1, hi⟩ = blockStart d i + d i := by
  have hflt : Finset.univ.filter (· < (⟨i.val + 1, hi⟩ : Fin k)) =
      insert i (Finset.univ.filter (· < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [blockStart_def, hflt, Finset.sum_insert (by simp), add_comm, blockStart_def]

/-- For every block `i`, `blockStart d i + d i ≤ ∑ j, d j`. -/
theorem blockStart_add_le_sum (d : Fin k → ℕ) (i : Fin k) :
    blockStart d i + d i ≤ ∑ j : Fin k, d j := by
  calc blockStart d i + d i = ∑ j ∈ insert i (Finset.univ.filter (· < i)), d j := by
        rw [Finset.sum_insert (by simp), add_comm, blockStart_def]
    _ ≤ ∑ j : Fin k, d j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- At the final block (`i.1 + 1 = k`), `blockStart d i + d i = ∑ j, d j`. -/
theorem blockStart_add_eq_sum_of_last (d : Fin k → ℕ) {i : Fin k} (hi : i.val + 1 = k) :
    blockStart d i + d i = ∑ j : Fin k, d j := by
  have hcov : insert i (Finset.univ.filter (· < i)) = Finset.univ := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [← hcov, Finset.sum_insert (by simp), add_comm, blockStart_def]

/-- Canonical order-preserving equivalence `(Σ i : Fin k, Fin (d i)) ≃ Fin (∑ i, d i)`. -/
def blockIndexEquiv (d : Fin k → ℕ) : (Σ i : Fin k, Fin (d i)) ≃ Fin (∑ i : Fin k, d i) :=
  finSigmaFinEquiv

lemma blockIndexEquiv_def (d : Fin k → ℕ) : blockIndexEquiv d = finSigmaFinEquiv := rfl

@[simp, grind =]
theorem val_blockIndexEquiv (d : Fin k → ℕ) (x : Σ i : Fin k, Fin (d i)) :
    (blockIndexEquiv d x : ℕ) = blockStart d x.1 + x.2.val := by
  rw [blockIndexEquiv_def, finSigmaFinEquiv_apply, blockStart_def]; congr 1
  refine Finset.sum_nbij (fun j : Fin x.1.val ↦ Fin.castLE x.1.isLt.le j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Strict monotonicity across distinct blocks for `Matrix.BlockScalar.blockIndexEquiv`. -/
theorem blockIndexEquiv_lt_of_fst_lt (d : Fin k → ℕ) {i j : Fin k} (hij : i < j)
    (a : Fin (d i)) (b : Fin (d j)) : blockIndexEquiv d ⟨i, a⟩ < blockIndexEquiv d ⟨j, b⟩ := by
  rw [Fin.lt_def, val_blockIndexEquiv, val_blockIndexEquiv]; dsimp only
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.elim (· ▸ hij) (lt_trans · hij)
  have hle : blockStart d i + d i ≤ blockStart d j := by
    rw [blockStart_def, add_comm, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset hsub
  omega

/-- Strict monotonicity within a single block for `Matrix.BlockScalar.blockIndexEquiv`. -/
theorem blockIndexEquiv_lt_iff_of_fst_eq (d : Fin k → ℕ) (i : Fin k) (a b : Fin (d i)) :
    blockIndexEquiv d ⟨i, a⟩ < blockIndexEquiv d ⟨i, b⟩ ↔ a < b := by
  simp only [Fin.lt_def, val_blockIndexEquiv, Nat.add_lt_add_iff_left]

private lemma val_finRotate_of_lt {N : ℕ} {x : Fin N} (hx : x.val + 1 < N) :
    (finRotate N x : ℕ) = x.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact congrArg Fin.val (finRotate_of_lt (n := m) (k := x.val) (by omega))

private lemma val_finRotate_of_eq {N : ℕ} {x : Fin N} (hx : x.val + 1 = N) :
    (finRotate N x : ℕ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [show x = Fin.last m from Fin.ext (by simp only [Fin.val_last]; omega), finRotate_last]; rfl

/-- Within block `i`, `finRotate` advances `⟨i, a⟩` to `⟨i, a + 1⟩` whenever `a.1 + 1 < d i`. -/
theorem finRotate_blockIndexEquiv_of_lt (d : Fin k → ℕ) (i : Fin k) {a : Fin (d i)}
    (ha : a.val + 1 < d i) :
    finRotate (∑ j : Fin k, d j) (blockIndexEquiv d ⟨i, a⟩) =
      blockIndexEquiv d ⟨i, ⟨a.val + 1, ha⟩⟩ := by
  have hle := blockStart_add_le_sum d i
  apply Fin.ext
  rw [val_finRotate_of_lt (by rw [val_blockIndexEquiv]; dsimp only; omega),
    val_blockIndexEquiv, val_blockIndexEquiv]; dsimp only; omega

/-- At the last element of block `i`, `finRotate` jumps to the first element of block
`finRotate k i` when every block is nonempty. -/
theorem finRotate_blockIndexEquiv_last {d : Fin k → ℕ} (hd : ∀ j : Fin k, 1 ≤ d j)
    (i : Fin k) {a : Fin (d i)} (ha : a.val + 1 = d i) :
    finRotate (∑ j : Fin k, d j) (blockIndexEquiv d ⟨i, a⟩) =
      blockIndexEquiv d ⟨finRotate k i, ⟨0, hd (finRotate k i)⟩⟩ := by
  apply Fin.ext
  by_cases hi : i.val + 1 < k
  · have hrot : finRotate k i = ⟨i.val + 1, hi⟩ := Fin.ext (val_finRotate_of_lt hi)
    have hsucc := blockStart_succ d hi
    have hle := blockStart_add_le_sum d ⟨i.val + 1, hi⟩
    have hd1 := hd ⟨i.val + 1, hi⟩
    rw [val_finRotate_of_lt (by rw [val_blockIndexEquiv]; dsimp only; omega),
      val_blockIndexEquiv, hrot, val_blockIndexEquiv, hsucc]; dsimp only; omega
  · have hi_eq : i.val + 1 = k := by omega
    have hlast_sum := blockStart_add_eq_sum_of_last d hi_eq
    have : NeZero k := ⟨by omega⟩
    have hrot0 : finRotate k i = 0 := Fin.ext (val_finRotate_of_eq hi_eq)
    rw [val_finRotate_of_eq (by rw [val_blockIndexEquiv]; dsimp only; omega),
      hrot0, val_blockIndexEquiv, blockStart_zero]; rfl

/-- Inverse `finRotate` steps back within block `i` when `0 < a.1`. -/
theorem finRotate_symm_blockIndexEquiv_of_pos (d : Fin k → ℕ) (i : Fin k) {a : Fin (d i)}
    (ha : 0 < a.val) :
    (finRotate (∑ j : Fin k, d j)).symm (blockIndexEquiv d ⟨i, a⟩) =
      blockIndexEquiv d ⟨i, ⟨a.val - 1, by omega⟩⟩ := by
  rw [Equiv.symm_apply_eq]
  let a' : Fin (d i) := ⟨a.val - 1, by omega⟩
  have ha' : a'.val + 1 < d i := by dsimp [a']; omega
  have h1 : (⟨i, a⟩ : Σ j, Fin (d j)) = ⟨i, ⟨a'.val + 1, ha'⟩⟩ :=
    congrArg (Sigma.mk i) (Fin.ext (by dsimp [a']; omega))
  exact (congrArg (blockIndexEquiv d) h1).trans (finRotate_blockIndexEquiv_of_lt d i ha').symm

private lemma sigma_zero_ext {d : Fin k → ℕ} {i₁ i₂ : Fin k} (hi : i₁ = i₂)
    (h₁ : 0 < d i₁) (h₂ : 0 < d i₂) :
    (⟨i₁, ⟨0, h₁⟩⟩ : Σ j : Fin k, Fin (d j)) = ⟨i₂, ⟨0, h₂⟩⟩ := by subst hi; rfl

/-- Inverse `finRotate` at the first element of block `i` lands at the last element of block
`(finRotate k).symm i` when every block is nonempty. -/
theorem finRotate_symm_blockIndexEquiv_zero {d : Fin k → ℕ} (hd : ∀ j : Fin k, 1 ≤ d j)
    (i : Fin k) :
    (finRotate (∑ j : Fin k, d j)).symm (blockIndexEquiv d ⟨i, ⟨0, hd i⟩⟩) =
      blockIndexEquiv d ⟨(finRotate k).symm i,
        ⟨d ((finRotate k).symm i) - 1, by have := hd ((finRotate k).symm i); omega⟩⟩ := by
  rw [Equiv.symm_apply_eq]
  have h := finRotate_blockIndexEquiv_last hd ((finRotate k).symm i)
    (a := ⟨d ((finRotate k).symm i) - 1, by have := hd ((finRotate k).symm i); omega⟩)
    (by dsimp only; have := hd ((finRotate k).symm i); omega)
  exact (congrArg (blockIndexEquiv d)
    (sigma_zero_ext (Equiv.apply_symm_apply (finRotate k) i).symm _ _)).trans h.symm

end PartitionIndexing

/-! ### 2. Multi-Block Diagonal Embeddings (`GL` and `GU`) -/

section BlockDiagMatrices

private lemma pi_map_conj {k : ℕ} {G : Fin k → Type*} {G₀ : Type*} [∀ i, Group (G i)] [Group G₀]
    (f : (∀ i : Fin k, G i) →* G₀) (H : ∀ i : Fin k, Subgroup (G i)) (x : ∀ i : Fin k, G i) :
    ((Subgroup.pi Set.univ H).map f).map (MulAut.conj (f x)).toMonoidHom =
      (Subgroup.pi Set.univ (fun i ↦ (H i).map (MulAut.conj (x i)).toMonoidHom)).map f := by
  ext M; simp only [Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_true_left,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i ↦ x i * g i * (x i)⁻¹, fun i ↦ ⟨g i, hg i, rfl⟩, by
      simp only [← map_inv, ← map_mul]; rfl⟩
  · rintro ⟨g, hg, rfl⟩; choose h hh hconj using hg
    refine ⟨f h, ⟨h, hh, rfl⟩, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]; congr 1; funext i; exact hconj i

private lemma pi_map_inf {k : ℕ} {G : Fin k → Type*} {G₀ : Type*} [∀ i, Group (G i)] [Group G₀]
    {f : (∀ i : Fin k, G i) →* G₀} (hf : Function.Injective f)
    (H₁ H₂ : ∀ i : Fin k, Subgroup (G i)) :
    (Subgroup.pi Set.univ H₁).map f ⊓ (Subgroup.pi Set.univ H₂).map f =
      (Subgroup.pi Set.univ (fun i ↦ H₁ i ⊓ H₂ i)).map f := by
  ext M; simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, heq⟩⟩
    obtain rfl : g₂ = g₁ := hf heq; exact ⟨g₂, fun i ↦ ⟨hg₁ i, hg₂ i⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, fun i ↦ (hg i).1, rfl⟩, ⟨g, fun i ↦ (hg i).2, rfl⟩⟩

variable {k n m : ℕ} {d : Fin k → ℕ}

/-- Multi-block diagonal matrix on `Fin n` induced by `e : (Σ i : Fin k, Fin (d i)) ≃ Fin n`. -/
def blockDiagMatrix {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex e e (Matrix.blockDiagonal' M)

lemma blockDiagMatrix_def {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    blockDiagMatrix e M = Matrix.reindex e e (Matrix.blockDiagonal' M) := rfl

@[simp, grind =]
theorem blockDiagMatrix_apply_eq {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) (i : Fin k) (a b : Fin (d i)) :
    blockDiagMatrix e M (e ⟨i, a⟩) (e ⟨i, b⟩) = M i a b := by simp [blockDiagMatrix_def]

/-- Off-block entries of `Matrix.BlockScalar.blockDiagMatrix` vanish. -/
theorem blockDiagMatrix_apply_ne {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) {i j : Fin k} (hij : i ≠ j)
    (a : Fin (d i)) (b : Fin (d j)) : blockDiagMatrix e M (e ⟨i, a⟩) (e ⟨j, b⟩) = 0 := by
  simp [blockDiagMatrix_def, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

/-- `Matrix.BlockScalar.blockDiagMatrix e` is injective. -/
theorem blockDiagMatrix_injective {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    Function.Injective (blockDiagMatrix e (R := R)) := fun _ _ h ↦ by
  funext i; ext a b; simpa using congrFun (congrFun h (e ⟨i, a⟩)) (e ⟨i, b⟩)

@[simp]
theorem blockDiagMatrix_one {R : Type*} [Zero R] [One R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    blockDiagMatrix e (1 : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) = 1 := by
  simp [blockDiagMatrix_def]

@[simp]
theorem blockDiagMatrix_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (M N : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    blockDiagMatrix e (fun i ↦ M i * N i) = blockDiagMatrix e M * blockDiagMatrix e N := by
  simp [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

@[simp]
theorem blockDiagMatrix_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    (blockDiagMatrix e M)ᴴ = blockDiagMatrix e (fun i ↦ (M i)ᴴ) := by simp [blockDiagMatrix_def]

@[simp]
theorem blockDiagMatrix_diagonal {R : Type*} [Zero R] (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (v : ∀ i : Fin k, Fin (d i) → R) :
    blockDiagMatrix e (fun i ↦ Matrix.diagonal (v i)) =
      Matrix.diagonal (fun x ↦ v (e.symm x).1 (e.symm x).2) := by
  ext x y; obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x; obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b
    · subst hab; simp only [blockDiagMatrix_apply_eq, Matrix.diagonal_apply_eq]
      generalize h : e.symm (e ⟨i, a⟩) = p
      have hp : p = ⟨i, a⟩ := h.symm.trans (e.symm_apply_apply ⟨i, a⟩); subst hp; rfl
    · simp [hab]
  · have hne : e ⟨i, a⟩ ≠ e ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst (e.injective h))
    simp [blockDiagMatrix_apply_ne e _ hij, hne]

section GLBlocks

variable {R : Type*} [CommRing R]

/-- Reindexing isomorphism `GL_n(R) ≃* GL_m(R)` along `e : Fin n ≃ Fin m`. -/
def reindexGLMulEquiv (e : Fin n ≃ Fin m) :
    Matrix.GeneralLinearGroup (Fin n) R ≃* Matrix.GeneralLinearGroup (Fin m) R where
  toFun g := Units.mk (Matrix.reindex e e g.val) (Matrix.reindex e e g.inv)
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
  invFun g := Units.mk (Matrix.reindex e.symm e.symm g.val) (Matrix.reindex e.symm e.symm g.inv)
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

@[simp, grind =]
theorem coe_reindexGLMulEquiv (e : Fin n ≃ Fin m) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (reindexGLMulEquiv e g : Matrix (Fin m) (Fin m) R) =
      Matrix.reindex e e (g : Matrix (Fin n) (Fin n) R) := rfl

/-- Multi-block diagonal embedding `(∀ i, GL_{d i}(R)) →* GL_n(R)`. -/
def blockDiagGLHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    (∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R) →*
      Matrix.GeneralLinearGroup (Fin n) R where
  toFun g := Units.mk (blockDiagMatrix e fun i ↦ (g i).val) (blockDiagMatrix e fun i ↦ (g i).inv)
    (by rw [← blockDiagMatrix_mul]; simp only [Units.val_inv]; exact blockDiagMatrix_one e)
    (by rw [← blockDiagMatrix_mul]; simp only [Units.inv_val]; exact blockDiagMatrix_one e)
  map_one' := Units.ext (blockDiagMatrix_one e)
  map_mul' _ _ := Units.ext (blockDiagMatrix_mul e _ _)

@[simp, grind =]
theorem coe_blockDiagGLHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (g : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R) :
    (blockDiagGLHom e g : Matrix (Fin n) (Fin n) R) =
      blockDiagMatrix e fun i ↦ (g i : Matrix (Fin (d i)) (Fin (d i)) R) := rfl

/-- `Matrix.BlockScalar.blockDiagGLHom e` is injective. -/
theorem blockDiagGLHom_injective (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    Function.Injective (blockDiagGLHom e (R := R)) := fun _ _ h ↦ by
  funext i; exact Units.ext (congrFun (blockDiagMatrix_injective e
    (congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) R ↦ (M : Matrix (Fin n) (Fin n) R)) h)) i)

/-- Block-diagonal subgroup of `GL_n(R)` assembled from block subgroups `H i ≤ GL_{d i}(R)`. -/
def blockDiagGLSubgroup (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  (Subgroup.pi Set.univ H).map (blockDiagGLHom e)

lemma blockDiagGLSubgroup_def (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R)) :
    blockDiagGLSubgroup e H = (Subgroup.pi Set.univ H).map (blockDiagGLHom e) := rfl

@[simp, grind =]
theorem mem_blockDiagGLSubgroup_iff (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R))
    {M : Matrix.GeneralLinearGroup (Fin n) R} :
    M ∈ blockDiagGLSubgroup e H ↔
      ∃ g : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R,
        (∀ i : Fin k, g i ∈ H i) ∧ blockDiagGLHom e g = M := by
  simp [blockDiagGLSubgroup_def, Subgroup.mem_pi]

/-- Conjugating `blockDiagGLSubgroup e H` by `blockDiagGLHom e x` conjugates each block `H i`. -/
theorem blockDiagGLSubgroup_map_conj (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R))
    (x : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R) :
    (blockDiagGLSubgroup e H).map (MulAut.conj (blockDiagGLHom e x)).toMonoidHom =
      blockDiagGLSubgroup e (fun i ↦ (H i).map (MulAut.conj (x i)).toMonoidHom) :=
  pi_map_conj (blockDiagGLHom e) H x

/-- Intersection of two `blockDiagGLSubgroup`s is the blockwise intersection. -/
theorem blockDiagGLSubgroup_inf (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H₁ H₂ : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R)) :
    blockDiagGLSubgroup e H₁ ⊓ blockDiagGLSubgroup e H₂ =
      blockDiagGLSubgroup e (fun i ↦ H₁ i ⊓ H₂ i) :=
  pi_map_inf (blockDiagGLHom_injective e) H₁ H₂

/-- Monotonicity of `Matrix.BlockScalar.blockDiagGLSubgroup`. -/
theorem blockDiagGLSubgroup_mono (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    {H₁ H₂ : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R)}
    (h : ∀ i : Fin k, H₁ i ≤ H₂ i) : blockDiagGLSubgroup e H₁ ≤ blockDiagGLSubgroup e H₂ := by
  rintro M ⟨g, hg, rfl⟩; exact ⟨g, fun i _ ↦ h i (hg i trivial), rfl⟩

/-- Reindexing `blockDiagGLSubgroup e H` along `σ` yields `blockDiagGLSubgroup (e.trans σ) H`. -/
theorem map_reindexGLMulEquiv_blockDiagGLSubgroup (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (σ : Fin n ≃ Fin m) (H : ∀ i : Fin k, Subgroup (Matrix.GeneralLinearGroup (Fin (d i)) R)) :
    (blockDiagGLSubgroup e H).map (reindexGLMulEquiv σ).toMonoidHom =
      blockDiagGLSubgroup (e.trans σ) H := by
  have hcomp (g : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R) :
      reindexGLMulEquiv σ (blockDiagGLHom e g) = blockDiagGLHom (e.trans σ) g := by
    ext x y; simp [blockDiagMatrix_def, Matrix.reindex_apply]
  ext M; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_blockDiagGLSubgroup_iff]
  exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hM⟩ ↦ ⟨g, hg, (hcomp g).symm.trans hM⟩,
    fun ⟨g, hg, hM⟩ ↦ ⟨blockDiagGLHom e g, ⟨g, hg, rfl⟩, (hcomp g).trans hM⟩⟩

/-- Block-scalar embedding `(Fin k → Rˣ) →* GL_n(R)` placing `α i • I_{d i}` in block `i`. -/
def blockScalarGLHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    (Fin k → Rˣ) →* Matrix.GeneralLinearGroup (Fin n) R :=
  (blockDiagGLHom e).comp (MonoidHom.pi fun i ↦
    (Matrix.GeneralLinearGroup.scalar (Fin (d i))).comp (Pi.evalMonoidHom (fun _ ↦ Rˣ) i))

lemma blockScalarGLHom_def (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (α : Fin k → Rˣ) :
    blockScalarGLHom e α =
      blockDiagGLHom e (fun i ↦ Matrix.GeneralLinearGroup.scalar (Fin (d i)) (α i)) := rfl

@[simp, grind =]
theorem coe_blockScalarGLHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (α : Fin k → Rˣ) :
    (blockScalarGLHom e α : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun x ↦ (α (e.symm x).1 : R)) := by
  simp [blockScalarGLHom_def, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

@[simp]
theorem blockScalarGLHom_apply_const (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (c : Rˣ) :
    blockScalarGLHom e (fun _ ↦ c) = Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  ext x y; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

/-- Every block-diagonal element commutes with every block-scalar element in `GL_n(R)`. -/
theorem commute_blockDiagGLHom_blockScalarGLHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (S : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R) (α : Fin k → Rˣ) :
    blockDiagGLHom e S * blockScalarGLHom e α = blockScalarGLHom e α * blockDiagGLHom e S := by
  rw [blockScalarGLHom_def, ← map_mul, ← map_mul]; congr 1; funext i; ext a b
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_comm]

end GLBlocks

section UnitaryBlocks

variable {E : Type*} [CommRing E] [StarRing E]

/-- Reindexing isomorphism `GU_n(E) ≃* GU_m(E)` along `e : Fin n ≃ Fin m`. -/
def reindexUnitaryMulEquiv (e : Fin n ≃ Fin m) :
    Matrix.unitaryGroup (Fin n) E ≃* Matrix.unitaryGroup (Fin m) E where
  toFun g := ⟨Matrix.reindex e e g.val, by
    rw [Matrix.mem_unitaryGroup_iff']; change
        (Matrix.reindex e e g.val)ᴴ * Matrix.reindex e e g.val = 1
    rw [Matrix.conjTranspose_reindex]; simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hg : g.valᴴ * g.val = 1 := g.property.1; rw [hg]; exact Matrix.submatrix_one_equiv e.symm⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.reindex e.symm e.symm g.val)ᴴ * Matrix.reindex e.symm e.symm g.val = 1
    rw [Matrix.conjTranspose_reindex]; simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hg : g.valᴴ * g.val = 1 := g.property.1; rw [hg]; exact Matrix.submatrix_one_equiv e⟩
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' _ _ := Subtype.ext (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv])

@[simp, grind =]
theorem coe_reindexUnitaryMulEquiv (e : Fin n ≃ Fin m) (g : Matrix.unitaryGroup (Fin n) E) :
    (reindexUnitaryMulEquiv e g : Matrix (Fin m) (Fin m) E) = Matrix.reindex e e g.val := rfl

/-- Multi-block diagonal embedding `(∀ i, GU_{d i}(E)) →* GU_n(E)`. -/
def blockDiagUnitaryHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    (∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E) →* Matrix.unitaryGroup (Fin n) E where
  toFun g := ⟨blockDiagMatrix e fun i ↦ (g i).val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (blockDiagMatrix e fun i ↦ (g i).val)ᴴ * (blockDiagMatrix e fun i ↦ (g i).val) = 1
    rw [blockDiagMatrix_conjTranspose, ← blockDiagMatrix_mul]
    simpa only [show (fun i ↦ (g i).valᴴ * (g i).val) = (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) E)
      from funext fun i ↦ (g i).property.1] using blockDiagMatrix_one e⟩
  map_one' := Subtype.ext (blockDiagMatrix_one e)
  map_mul' _ _ := Subtype.ext (blockDiagMatrix_mul e _ _)

@[simp, grind =]
theorem coe_blockDiagUnitaryHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (g : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E) :
    (blockDiagUnitaryHom e g : Matrix (Fin n) (Fin n) E) =
        blockDiagMatrix e fun i ↦ (g i).val := rfl

/-- `Matrix.BlockScalar.blockDiagUnitaryHom e` is injective. -/
theorem blockDiagUnitaryHom_injective (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    Function.Injective (blockDiagUnitaryHom e (E := E)) := fun _ _ h ↦ by
  funext i; exact Subtype.ext (congrFun (blockDiagMatrix_injective e (congrArg Subtype.val h)) i)

/-- Block-diagonal subgroup of `GU_n(E)` assembled from block subgroups `H i ≤ GU_{d i}(E)`. -/
def blockDiagUnitarySubgroup (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E)) :
    Subgroup (Matrix.unitaryGroup (Fin n) E) :=
  (Subgroup.pi Set.univ H).map (blockDiagUnitaryHom e)

lemma blockDiagUnitarySubgroup_def (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E)) :
    blockDiagUnitarySubgroup e H = (Subgroup.pi Set.univ H).map (blockDiagUnitaryHom e) := rfl

@[simp, grind =]
theorem mem_blockDiagUnitarySubgroup_iff (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E))
    {M : Matrix.unitaryGroup (Fin n) E} :
    M ∈ blockDiagUnitarySubgroup e H ↔
      ∃ g : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E,
        (∀ i : Fin k, g i ∈ H i) ∧ blockDiagUnitaryHom e g = M := by
  simp [blockDiagUnitarySubgroup_def, Subgroup.mem_pi]

/-- Conjugating `blockDiagUnitarySubgroup e H` by `blockDiagUnitaryHom e x` conjugates each block.
-/
theorem blockDiagUnitarySubgroup_map_conj (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E))
    (x : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E) :
    (blockDiagUnitarySubgroup e H).map (MulAut.conj (blockDiagUnitaryHom e x)).toMonoidHom =
      blockDiagUnitarySubgroup e (fun i ↦ (H i).map (MulAut.conj (x i)).toMonoidHom) :=
  pi_map_conj (blockDiagUnitaryHom e) H x

/-- Intersection of two `blockDiagUnitarySubgroup`s is the blockwise intersection. -/
theorem blockDiagUnitarySubgroup_inf (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (H₁ H₂ : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E)) :
    blockDiagUnitarySubgroup e H₁ ⊓ blockDiagUnitarySubgroup e H₂ =
      blockDiagUnitarySubgroup e (fun i ↦ H₁ i ⊓ H₂ i) :=
  pi_map_inf (blockDiagUnitaryHom_injective e) H₁ H₂

/-- Monotonicity of `Matrix.BlockScalar.blockDiagUnitarySubgroup`. -/
theorem blockDiagUnitarySubgroup_mono (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    {H₁ H₂ : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E)}
    (h : ∀ i : Fin k, H₁ i ≤ H₂ i) :
    blockDiagUnitarySubgroup e H₁ ≤ blockDiagUnitarySubgroup e H₂ := by
  rintro M ⟨g, hg, rfl⟩; exact ⟨g, fun i _ ↦ h i (hg i trivial), rfl⟩

/-- Reindexing `blockDiagUnitarySubgroup e H` along `σ` yields
`blockDiagUnitarySubgroup (e.trans σ) H`. -/
theorem map_reindexUnitaryMulEquiv_blockDiagUnitarySubgroup (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (σ : Fin n ≃ Fin m) (H : ∀ i : Fin k, Subgroup (Matrix.unitaryGroup (Fin (d i)) E)) :
    (blockDiagUnitarySubgroup e H).map (reindexUnitaryMulEquiv σ).toMonoidHom =
      blockDiagUnitarySubgroup (e.trans σ) H := by
  have hcomp (g : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E) :
      reindexUnitaryMulEquiv σ (blockDiagUnitaryHom e g) = blockDiagUnitaryHom (e.trans σ) g := by
    ext x y; simp [blockDiagMatrix_def, Matrix.reindex_apply]
  ext M; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_blockDiagUnitarySubgroup_iff]
  exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hM⟩ ↦ ⟨g, hg, (hcomp g).symm.trans hM⟩,
    fun ⟨g, hg, hM⟩ ↦ ⟨blockDiagUnitaryHom e g, ⟨g, hg, rfl⟩, (hcomp g).trans hM⟩⟩

/-- Block-scalar embedding `(Fin k → unitary E) →* GU_n(E)` placing `α i • I_{d i}` in block `i`.
-/
def blockScalarUnitaryHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) :
    (Fin k → unitary E) →* Matrix.unitaryGroup (Fin n) E :=
  (blockDiagUnitaryHom e).comp (MonoidHom.pi fun i ↦
    (SingerCycle.unitaryScalarHom (d i) E).comp (Pi.evalMonoidHom (fun _ ↦ unitary E) i))

lemma blockScalarUnitaryHom_def (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (α : Fin k → unitary E) :
    blockScalarUnitaryHom e α =
      blockDiagUnitaryHom e (fun i ↦ SingerCycle.unitaryScalarHom (d i) E (α i)) := rfl

@[simp, grind =]
theorem coe_blockScalarUnitaryHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (α : Fin k → unitary E) :
    (blockScalarUnitaryHom e α : Matrix (Fin n) (Fin n) E) =
      Matrix.diagonal (fun x ↦ (α (e.symm x).1 : E)) := by
  simp [blockScalarUnitaryHom_def, Matrix.scalar_apply]

@[simp]
theorem blockScalarUnitaryHom_apply_const (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (u : unitary E) :
    blockScalarUnitaryHom e (fun _ ↦ u) = SingerCycle.unitaryScalarHom n E u := by
  ext x y; simp [Matrix.scalar_apply]

/-- Every block-diagonal element commutes with every block-scalar element in `GU_n(E)`. -/
theorem commute_blockDiagUnitaryHom_blockScalarUnitaryHom (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n)
    (S : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E) (α : Fin k → unitary E) :
    blockDiagUnitaryHom e S * blockScalarUnitaryHom e α =
      blockScalarUnitaryHom e α * blockDiagUnitaryHom e S := by
  rw [blockScalarUnitaryHom_def, ← map_mul, ← map_mul]; congr 1; funext i; ext a b
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

end UnitaryBlocks

end BlockDiagMatrices

/-! ### 3. Diagonal Tori and Cyclic Shift Permutation Coupling -/

section DiagonalAndPerm

section GLTorus

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Diagonal torus embedding `(Fin m → Rˣ) →* GL_m(R)`. -/
def diagonalGL : (Fin m → Rˣ) →* Matrix.GeneralLinearGroup (Fin m) R where
  toFun v := Units.mk (Matrix.diagonal fun i ↦ (v i).val) (Matrix.diagonal fun i ↦ (v i).inv)
    (by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one])
    (by simp [Matrix.diagonal_mul_diagonal, Matrix.diagonal_one])
  map_one' := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' _ _ := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

@[simp, grind =]
theorem coe_diagonalGL (v : Fin m → Rˣ) :
    (diagonalGL v : Matrix (Fin m) (Fin m) R) = Matrix.diagonal fun i ↦ (v i : R) := rfl

/-- `Matrix.BlockScalar.diagonalGL` is injective. -/
theorem diagonalGL_injective : Function.Injective (diagonalGL (m := m) (R := R)) := fun _ _ h ↦ by
  funext i; exact Units.ext (by
    simpa using congrFun (congrFun (congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin m) R ↦ (M : Matrix (Fin m) (Fin m) R)) h) i) i)

@[simp]
theorem diagonalGL_const (c : Rˣ) :
    diagonalGL (fun _ : Fin m ↦ c) = Matrix.GeneralLinearGroup.scalar (Fin m) c := by
  ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

variable (m R) in
/-- The diagonal subgroup of `GL_m(R)`. -/
def diagonalGLSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin m) R) :=
  (diagonalGL (m := m) (R := R)).range

variable (m R) in
lemma diagonalGLSubgroup_def :
    diagonalGLSubgroup m R = (diagonalGL (m := m) (R := R)).range := rfl

@[simp, grind =]
theorem mem_diagonalGLSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin m) R} :
    g ∈ diagonalGLSubgroup m R ↔ ∃ v : Fin m → Rˣ, diagonalGL v = g := Iff.rfl

/-- A matrix in `GL_m(R)` lies in `Matrix.BlockScalar.diagonalGLSubgroup` iff all off-diagonal
entries vanish. -/
theorem mem_diagonalGLSubgroup_iff_offDiag_eq_zero {g : Matrix.GeneralLinearGroup (Fin m) R} :
    g ∈ diagonalGLSubgroup m R ↔
      ∀ i j : Fin m, i ≠ j → (g : Matrix (Fin m) (Fin m) R) i j = 0 := by
  refine ⟨fun ⟨v, hv⟩ i j hij ↦ by rw [← hv, coe_diagonalGL, Matrix.diagonal_apply_ne _ hij],
    fun hg ↦ ?_⟩
  have hmul (i : Fin m) : g i i * g⁻¹ i i = 1 := by
    have hp : (g.val * g⁻¹.val) i i = 1 := by rw [Units.mul_inv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hki ↦ by rw [hg i k hki.symm, zero_mul]) (by simp)] at hp
    exact hp
  refine ⟨fun i ↦ Units.mk (g i i) (g⁻¹ i i) (hmul i) (by rw [mul_comm, hmul i]), Units.ext ?_⟩
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij, hg i j hij]

/-- Diagonal entries of a matrix in `Matrix.BlockScalar.diagonalGLSubgroup` multiply with their
inverse diagonal entries to `1`. -/
theorem mul_inv_diag_of_mem_diagonalGLSubgroup {g : Matrix.GeneralLinearGroup (Fin m) R}
    (hg : g ∈ diagonalGLSubgroup m R) (i : Fin m) :
    (g : Matrix (Fin m) (Fin m) R) i i *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) i i = 1 := by
  rcases hg with ⟨v, rfl⟩
  rw [← map_inv, coe_diagonalGL, coe_diagonalGL]
  simp

variable (m R) in
/-- Scalar matrices lie in `Matrix.BlockScalar.diagonalGLSubgroup`. -/
theorem range_scalar_le_diagonalGLSubgroup :
    (Matrix.GeneralLinearGroup.scalar (Fin m) (R := R)).range ≤ diagonalGLSubgroup m R := by
  rintro _ ⟨c, rfl⟩; exact ⟨fun _ ↦ c, diagonalGL_const c⟩

variable (R) in
/-- Permutation-matrix homomorphism `Equiv.Perm (Fin n) →* GL_n(R)`. -/
def permGL : Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun σ := Units.mk (Matrix.permMatrixHom (R := R) σ) (Matrix.permMatrixHom (R := R) σ⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

variable (R) in
@[simp, grind =]
theorem coe_permGL (σ : Equiv.Perm (Fin n)) :
    (permGL R σ : Matrix (Fin n) (Fin n) R) = Matrix.permMatrixHom (R := R) σ := rfl

/-- Left multiplication by `permGL R σ` permutes rows by `σ⁻¹`. -/
@[grind =]
theorem permGL_mul_apply (σ : Equiv.Perm (Fin n)) (M : Matrix.GeneralLinearGroup (Fin n) R)
    (i j : Fin n) :
    ((permGL R σ * M : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      (M : Matrix (Fin n) (Fin n) R) (σ⁻¹ i) j := by
  change ((σ⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * M.val) i j = M.val (σ⁻¹ i) j
  rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

/-- Right multiplication by `permGL R σ` permutes columns by `σ`. -/
@[grind =]
theorem mul_permGL_apply (M : Matrix.GeneralLinearGroup (Fin n) R) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    ((M * permGL R σ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      (M : Matrix (Fin n) (Fin n) R) i (σ j) := by
  change (M.val * (σ⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)) i j = M.val i (σ j)
  rw [PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq]; rfl

end GLTorus

section UnitaryTorus

variable {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]

/-- Diagonal torus embedding `(Fin m → unitary E) →* GU_m(E)`. -/
def diagonalUnitary : (Fin m → unitary E) →* Matrix.unitaryGroup (Fin m) E where
  toFun v := ⟨Matrix.diagonal fun i ↦ (v i : E), by
    rw [Matrix.diagonal_mem_unitary]
    exact ⟨funext fun i ↦ (v i).property.1, funext fun i ↦ (v i).property.2⟩⟩
  map_one' := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' _ _ := Subtype.ext (by simp [Matrix.diagonal_mul_diagonal])

@[simp, grind =]
theorem coe_diagonalUnitary (v : Fin m → unitary E) :
    (diagonalUnitary v : Matrix (Fin m) (Fin m) E) = Matrix.diagonal fun i ↦ (v i : E) := rfl

/-- `Matrix.BlockScalar.diagonalUnitary` is injective. -/
theorem diagonalUnitary_injective :
    Function.Injective (diagonalUnitary (m := m) (E := E)) := fun _ _ h ↦ by
  funext i; exact Subtype.ext (by simpa using congrFun (congrFun (congrArg Subtype.val h) i) i)

@[simp]
theorem diagonalUnitary_const (u : unitary E) :
    diagonalUnitary (fun _ : Fin m ↦ u) = SingerCycle.unitaryScalarHom m E u := by
  ext i j; simp [Matrix.scalar_apply]

variable (m E) in
/-- The diagonal subgroup of `GU_m(E)`. -/
def diagonalUnitarySubgroup : Subgroup (Matrix.unitaryGroup (Fin m) E) :=
  (diagonalUnitary (m := m) (E := E)).range

variable (m E) in
lemma diagonalUnitarySubgroup_def :
    diagonalUnitarySubgroup m E = (diagonalUnitary (m := m) (E := E)).range := rfl

@[simp, grind =]
theorem mem_diagonalUnitarySubgroup_iff {g : Matrix.unitaryGroup (Fin m) E} :
    g ∈ diagonalUnitarySubgroup m E ↔ ∃ v : Fin m → unitary E, diagonalUnitary v = g := Iff.rfl

variable (m E) in
/-- Scalar unitary matrices lie in `Matrix.BlockScalar.diagonalUnitarySubgroup`. -/
theorem unitaryScalarSubgroup_le_diagonalUnitarySubgroup :
    SingerCycle.unitaryScalarSubgroup m E ≤ diagonalUnitarySubgroup m E := by
  rintro _ ⟨u, rfl⟩; exact ⟨fun _ ↦ u, diagonalUnitary_const u⟩

variable (E) in
/-- Permutation-matrix homomorphism `Equiv.Perm (Fin n) →* GU_n(E)`. -/
def permUnitary : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) E where
  toFun σ := ⟨Matrix.permMatrixHom (R := E) σ, by
    rw [Matrix.mem_unitaryGroup_iff']; change (σ⁻¹.permMatrix E)ᴴ * (σ⁻¹.permMatrix E) = 1
    rw [Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

variable (E) in
@[simp, grind =]
theorem coe_permUnitary (σ : Equiv.Perm (Fin n)) :
    (permUnitary E σ : Matrix (Fin n) (Fin n) E) = Matrix.permMatrixHom (R := E) σ := rfl

end UnitaryTorus

private lemma permMatrixHom_inv_mul_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.permMatrixHom (R := R) σ⁻¹ * M * Matrix.permMatrixHom (R := R) σ) i j =
      M (σ i) (σ j) := by
  simp only [Matrix.permMatrixHom_apply, inv_inv, Matrix.mul_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by
      have hne : σ.symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq σ).mp h)
      change (∑ x : Fin n, (if σ i = x then (1 : R) else 0) * M x k) *
          (if σ.symm k = j then 1 else 0) = 0; simp [hne]) (by simp)]
  change (∑ x : Fin n, (if σ i = x then (1 : R) else 0) * M x (σ j)) *
      (if σ.symm (σ j) = j then 1 else 0) = M (σ i) (σ j)
  simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp

/-- Conjugating `M ∈ GL_n(R)` by `(permGL R σ)⁻¹` permutes row and column indices by `σ`. -/
@[simp, grind =]
theorem conj_inv_permGL_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (((permGL R σ)⁻¹ * M * permGL R σ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i j = (M : Matrix (Fin n) (Fin n) R) (σ i) (σ j) := by
  have hinv : (((permGL R σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Matrix.permMatrixHom (R := R) σ⁻¹ := by rw [← map_inv]; rfl
  simp only [Units.val_mul, hinv, coe_permGL]; exact permMatrixHom_inv_mul_mul_apply σ M.val i j

/-- Conjugating `M ∈ GL_n(R)` by `permGL R σ` permutes row and column indices by `σ⁻¹`. -/
@[simp, grind =]
theorem conj_permGL_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    ((permGL R σ * M * (permGL R σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i j = (M : Matrix (Fin n) (Fin n) R) (σ⁻¹ i) (σ⁻¹ j) := by
  simpa [map_inv] using conj_inv_permGL_apply (R := R) σ⁻¹ M i j

/-- Conjugating `M ∈ GU_n(E)` by `(permUnitary E σ)⁻¹` permutes row and column indices by `σ`. -/
@[simp, grind =]
theorem conj_inv_permUnitary_apply {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix.unitaryGroup (Fin n) E) (i j : Fin n) :
    (((permUnitary E σ)⁻¹ * M * permUnitary E σ : Matrix.unitaryGroup (Fin n) E) :
      Matrix (Fin n) (Fin n) E) i j = M.val (σ i) (σ j) := by
  have hinv : (((permUnitary E σ)⁻¹ : Matrix.unitaryGroup (Fin n) E) :
      Matrix (Fin n) (Fin n) E) = Matrix.permMatrixHom (R := E) σ⁻¹ := by rw [← map_inv]; rfl
  simp only [Matrix.UnitaryGroup.mul_val, hinv, coe_permUnitary]
  exact permMatrixHom_inv_mul_mul_apply σ M.val i j

private lemma diagonal_finRotate_blockIndexEquiv {α : Type*} [Zero α] {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i : Fin k, 1 ≤ d i) (f : Fin k → α) (x y : Fin (∑ i : Fin k, d i)) :
    Matrix.diagonal (fun z ↦ f ((blockIndexEquiv d).symm z).1)
        (finRotate (∑ i : Fin k, d i) x) (finRotate (∑ i : Fin k, d i) y) =
      Matrix.diagonal (fun z ↦ if ((blockIndexEquiv d).symm z).2.val + 1 <
          d ((blockIndexEquiv d).symm z).1 then f ((blockIndexEquiv d).symm z).1
        else f (finRotate k ((blockIndexEquiv d).symm z).1)) x y := by
  simp only [Matrix.diagonal_apply, (finRotate (∑ r : Fin k, d r)).injective.eq_iff]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    obtain ⟨⟨i, a⟩, rfl⟩ := (blockIndexEquiv d).surjective x
    generalize hp : (blockIndexEquiv d).symm (blockIndexEquiv d ⟨i, a⟩) = p
    have hpeq : p = ⟨i, a⟩ := hp.symm.trans ((blockIndexEquiv d).symm_apply_apply ⟨i, a⟩)
    subst hpeq
    by_cases hlt : a.val + 1 < d i
    · simp only [hlt, ↓reduceIte, finRotate_blockIndexEquiv_of_lt d i hlt, Equiv.symm_apply_apply]
    · simp only [hlt, ↓reduceIte, finRotate_blockIndexEquiv_last hd i (a := a) (by omega),
        Equiv.symm_apply_apply]
  · simp [hxy]

/-- Block-scalar cyclic shift in `GL`: conjugating `blockScalarGLHom (blockIndexEquiv d) α` by
`(permGL R (finRotate _))⁻¹` produces the diagonal block matrix with `i`-th block
`diag(α i, ..., α i, α (finRotate k i))`. -/
theorem conj_inv_finRotate_blockScalarGLHom {R : Type*} [CommRing R] {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i : Fin k, 1 ≤ d i) (α : Fin k → Rˣ) :
    (permGL R (finRotate (∑ i : Fin k, d i)))⁻¹ *
        blockScalarGLHom (blockIndexEquiv d) α *
        permGL R (finRotate (∑ i : Fin k, d i)) =
      blockDiagGLHom (blockIndexEquiv d) (fun i ↦
        diagonalGL fun a : Fin (d i) ↦ if a.val + 1 < d i then α i else α (finRotate k i)) := by
  ext x y
  rw [conj_inv_permGL_apply, coe_blockScalarGLHom, coe_blockDiagGLHom]
  simp only [coe_diagonalGL, blockDiagMatrix_diagonal, apply_ite Units.val]
  exact diagonal_finRotate_blockIndexEquiv hd (fun i ↦ (α i : R)) x y

/-- Block-scalar cyclic shift in `GU`: conjugating `blockScalarUnitaryHom (blockIndexEquiv d) α`
by `(permUnitary E (finRotate _))⁻¹` produces the diagonal block matrix with `i`-th block
`diag(α i, ..., α i, α (finRotate k i))`. -/
theorem conj_inv_finRotate_blockScalarUnitaryHom {E : Type*} [CommRing E] [StarRing E] {k : ℕ}
    {d : Fin k → ℕ} (hd : ∀ i : Fin k, 1 ≤ d i) (α : Fin k → unitary E) :
    (permUnitary E (finRotate (∑ i : Fin k, d i)))⁻¹ *
        blockScalarUnitaryHom (blockIndexEquiv d) α *
        permUnitary E (finRotate (∑ i : Fin k, d i)) =
      blockDiagUnitaryHom (blockIndexEquiv d) (fun i ↦
        diagonalUnitary fun a : Fin (d i) ↦ if a.val +
            1 < d i then α i else α (finRotate k i)) := by
  ext x y
  rw [conj_inv_permUnitary_apply, coe_blockScalarUnitaryHom, coe_blockDiagUnitaryHom]
  simp only [coe_diagonalUnitary, blockDiagMatrix_diagonal, apply_ite Subtype.val]
  exact diagonal_finRotate_blockIndexEquiv hd (fun i ↦ (α i : E)) x y

private lemma finRotate_symm_ne_self_of_two_le {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (finRotate k).symm i ≠ i := fun h ↦ by
  have h1 := congrArg Fin.val ((Equiv.symm_apply_eq (finRotate k)).mp h)
  by_cases hi : i.val + 1 < k
  · rw [val_finRotate_of_lt hi] at h1; omega
  · rw [val_finRotate_of_eq (by omega)] at h1; omega

private lemma offDiag_eq_zero_of_blockDiagMatrix_conj_finRotate {R : Type*} [Zero R] {k : ℕ}
    {d : Fin k → ℕ} (hk : 2 ≤ k) (hd : ∀ i : Fin k, 1 ≤ d i)
    (M M' : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R)
    (hconj : ∀ x y : Fin (∑ r : Fin k, d r),
      blockDiagMatrix (blockIndexEquiv d) M
        (finRotate (∑ r : Fin k, d r) x) (finRotate (∑ r : Fin k, d r) y) =
      blockDiagMatrix (blockIndexEquiv d) M' x y)
    {i : Fin k} (hdi : d i = 2) (a b : Fin (d i)) (hab : a ≠ b) : M i a b = 0 := by
  let j := (finRotate k).symm i; have hji : j ≠ i := finRotate_symm_ne_self_of_two_le hk i
  let a₀ : Fin (d i) := ⟨0, by omega⟩; let a₁ : Fin (d i) := ⟨1, by omega⟩
  let b_last : Fin (d j) := ⟨d j - 1, by have := hd j; omega⟩
  have hrot_last : finRotate (∑ r : Fin k, d r) (blockIndexEquiv d ⟨j, b_last⟩) =
      blockIndexEquiv d ⟨i, a₀⟩ :=
    (finRotate_blockIndexEquiv_last hd j (a := b_last)
      (by dsimp [b_last]; have := hd j; omega)).trans
      (congrArg (blockIndexEquiv d) (sigma_zero_ext (Equiv.apply_symm_apply (finRotate k) i) _ _))
  have hrot_zero : finRotate (∑ r : Fin k, d r) (blockIndexEquiv d ⟨i, a₀⟩) =
      blockIndexEquiv d ⟨i, a₁⟩ :=
    finRotate_blockIndexEquiv_of_lt d i (a := a₀) (by dsimp [a₀]; omega)
  have h01 : M i a₀ a₁ = 0 := by
    have h := hconj (blockIndexEquiv d ⟨j, b_last⟩) (blockIndexEquiv d ⟨i, a₀⟩)
    rwa [hrot_last, hrot_zero, blockDiagMatrix_apply_eq, blockDiagMatrix_apply_ne _ _ hji] at h
  have h10 : M i a₁ a₀ = 0 := by
    have h := hconj (blockIndexEquiv d ⟨i, a₀⟩) (blockIndexEquiv d ⟨j, b_last⟩)
    rwa [hrot_last, hrot_zero, blockDiagMatrix_apply_eq,
      blockDiagMatrix_apply_ne _ _ hji.symm] at h
  have hfin (c : Fin (d i)) : c = a₀ ∨ c = a₁ :=
    (by omega : c.val = 0 ∨ c.val = 1).imp Fin.ext Fin.ext
  rcases hfin a with rfl | rfl <;> rcases hfin b with rfl | rfl
  · exact (hab rfl).elim
  · exact h01
  · exact h10
  · exact (hab rfl).elim

/-- If `2 ≤ k`, `∀ i, 1 ≤ d i`, and `g = blockDiagGLHom (blockIndexEquiv d) M` remains
block-diagonal after conjugation by `(permGL R (finRotate _))⁻¹`, then `M i` is diagonal on every
block of size `d i = 2`. -/
theorem isDiagonal_of_blockDiagGL_and_conj_inv_finRotate {R : Type*} [CommRing R] {k : ℕ}
    {d : Fin k → ℕ} (hk : 2 ≤ k) (hd : ∀ i : Fin k, 1 ≤ d i)
    (M M' : ∀ i : Fin k, Matrix.GeneralLinearGroup (Fin (d i)) R)
    (hconj : (permGL R (finRotate (∑ i : Fin k, d i)))⁻¹ *
        blockDiagGLHom (blockIndexEquiv d) M *
        permGL R (finRotate (∑ i : Fin k, d i)) =
      blockDiagGLHom (blockIndexEquiv d) M') {i : Fin k} (hdi : d i = 2) :
    M i ∈ diagonalGLSubgroup (d i) R := by
  have hoff := offDiag_eq_zero_of_blockDiagMatrix_conj_finRotate hk hd
    (fun r ↦ (M r : Matrix (Fin (d r)) (Fin (d r)) R))
    (fun r ↦ (M' r : Matrix (Fin (d r)) (Fin (d r)) R)) (fun x y ↦ by
      simpa [conj_inv_permGL_apply, coe_blockDiagGLHom] using congrFun (congrFun (congrArg
        (fun G : Matrix.GeneralLinearGroup (Fin (∑ r : Fin k, d r)) R ↦
          (G : Matrix (Fin (∑ r : Fin k, d r)) (Fin (∑ r : Fin k, d r)) R)) hconj) x) y) hdi
  have hunit (a : Fin (d i)) : IsUnit ((M i : Matrix (Fin (d i)) (Fin (d i)) R) a a) := by
    have hmul := congrFun (congrFun (M i).mul_inv a) a
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [hoff a b hba.symm, zero_mul]) (by simp)]
      at hmul
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  refine ⟨fun a ↦ (hunit a).unit, ?_⟩
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [hab, hoff a b hab]

/-- If `2 ≤ k`, `∀ i, 1 ≤ d i`, and `g = blockDiagUnitaryHom (blockIndexEquiv d) M` remains
block-diagonal after conjugation by `(permUnitary E (finRotate _))⁻¹`, then `M i` is diagonal on
every block of size `d i = 2`. -/
theorem isDiagonal_of_blockDiagUnitary_and_conj_inv_finRotate {E : Type*} [CommRing E] [StarRing E]
    {k : ℕ} {d : Fin k → ℕ} (hk : 2 ≤ k) (hd : ∀ i : Fin k, 1 ≤ d i)
    (M M' : ∀ i : Fin k, Matrix.unitaryGroup (Fin (d i)) E)
    (hconj : (permUnitary E (finRotate (∑ i : Fin k, d i)))⁻¹ *
        blockDiagUnitaryHom (blockIndexEquiv d) M *
        permUnitary E (finRotate (∑ i : Fin k, d i)) =
      blockDiagUnitaryHom (blockIndexEquiv d) M') {i : Fin k} (hdi : d i = 2) :
    M i ∈ diagonalUnitarySubgroup (d i) E := by
  have hoff := offDiag_eq_zero_of_blockDiagMatrix_conj_finRotate hk hd
    (fun r ↦ (M r).val) (fun r ↦ (M' r).val) (fun x y ↦ by
      simpa [conj_inv_permUnitary_apply, coe_blockDiagUnitaryHom] using
        congrFun (congrFun (congrArg Subtype.val hconj) x) y) hdi
  have hu (a : Fin (d i)) : (M i).val a a ∈ unitary E := by
    have hmul := congrFun (congrFun (M i).property.2 a) a
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hmul
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [hoff a b hba.symm, zero_mul]) (by simp)]
      at hmul
    exact ⟨by rwa [mul_comm], hmul⟩
  refine ⟨fun a ↦ ⟨(M i).val a a, hu a⟩, ?_⟩
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [hab, hoff a b hab]

end DiagonalAndPerm

/-! ### 4. standard Lean axioms Diagonal Torus Conjugate Intersections -/

section LinearDiagonalTorus

/-- Under standard Lean axioms, single-conjugate intersection for the diagonal torus of `GL_m(F)`:
using the explicit
upper-unitriangular matrix `u_{ij} = 1_{i ≤ j}`, `D ∩ D^u = Z(GL_m(F))`. -/
theorem exists_conj_inf_diagonalGL_eq_center {F : Type*} [Field F] (m : ℕ) :
    ∃ u : Matrix.GeneralLinearGroup (Fin m) F,
      diagonalGLSubgroup m F ⊓ (diagonalGLSubgroup m F).map (MulAut.conj u).toMonoidHom =
        Subgroup.center (Matrix.GeneralLinearGroup (Fin m) F) := by
  let U : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  let Uinv : Matrix (Fin m) (Fin m) F := Matrix.of fun i j ↦
    if i = j then 1 else if i.val + 1 = j.val then -1 else 0
  have hmul1 : U * Uinv = 1 := by
    ext i j; simp only [U, Uinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj0 : j.val = 0
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj, show k.val + 1 ≠ j.val by omega])
        (by simp)]
      simp [show i ≤ j ↔ i = j by rw [Fin.le_def, Fin.ext_iff]; omega]
    · let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj'_ne : j' ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
      rw [← Finset.sum_subset (s₁ := {j, j'}) (Finset.subset_univ _) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, show k.val + 1 ≠ j.val from fun h ↦ hk.2 (Fin.ext (by dsimp [j']; omega))]),
        Finset.sum_pair hj'_ne.symm]
      simp only [↓reduceIte, mul_one, hj'_ne, show j'.val + 1 = j.val by dsimp [j']; omega, mul_neg]
      by_cases hij : i = j
      · subst hij; simp [show ¬ (i ≤ j') by rw [Fin.le_def]; dsimp [j']; omega]
      · by_cases hilt : i ≤ j
        · simp [hij, hilt, show i ≤ j' by
            rw [Fin.le_def] at hilt ⊢; have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
            dsimp [j']; omega]
        · simp [hij, hilt, show ¬ (i ≤ j') by rw [Fin.le_def] at hilt ⊢; dsimp [j']; omega]
  have hmul2 : Uinv * U = 1 := by
    ext i j; simp only [U, Uinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.val + 1 < m
    · let i' : Fin m := ⟨i.val + 1, hi⟩
      have hi'_ne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
      rw [← Finset.sum_subset (s₁ := {i, i'}) (Finset.subset_univ _) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Ne.symm hk.1, show i.val +
            1 ≠ k.val from fun h ↦ hk.2 (Fin.ext (by dsimp [i']; omega))]),
        Finset.sum_pair hi'_ne]
      simp only [↓reduceIte, one_mul, hi'_ne, show i.val + 1 = i'.val from rfl, neg_mul]
      by_cases hij : i = j
      · subst hij; simp [show ¬ (i' ≤ i) by rw [Fin.le_def]; dsimp [i']; omega]
      · by_cases hilt : i ≤ j
        · simp [hij, hilt, show i' ≤ j by
            rw [Fin.le_def] at hilt ⊢; have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
            dsimp [i']; omega]
        · simp [hij, hilt, show ¬ (i' ≤ j) by rw [Fin.le_def] at hilt ⊢; dsimp [i']; omega]
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm, show i.val + 1 ≠ k.val by omega])
        (by simp)]
      simp [show i ≤ j ↔ i = j by rw [Fin.le_def, Fin.ext_iff]; omega]
  let u : Matrix.GeneralLinearGroup (Fin m) F := Units.mk U Uinv hmul1 hmul2
  refine ⟨u, le_antisymm ?_ ?_⟩
  · rintro g ⟨⟨α, rfl⟩, ⟨_, ⟨β, rfl⟩, hconj⟩⟩
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by ext i; exact i.elim0⟩
    · have hcomm : diagonalGL α * u = u * diagonalGL β := by
        have : u * diagonalGL β * u⁻¹ = diagonalGL α := hconj; rw [← this]; group
      let last : Fin m := ⟨m - 1, by omega⟩
      refine ⟨β last, ?_⟩
      ext i j; by_cases hij : i = j
      · subst hij
        have hentry := congrFun (congrFun (congrArg
          (fun M : Matrix.GeneralLinearGroup (Fin m) F ↦ (M : Matrix (Fin m) (Fin m) F)) hcomm) i)
          last
        have hU : (u : Matrix (Fin m) (Fin m) F) i last = 1 := by
          simp [u, U, show i ≤ last by rw [Fin.le_def]; dsimp [last]; omega]
        simp only [Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul, Matrix.mul_diagonal, hU,
          mul_one, one_mul] at hentry
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hentry]
      · simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hij]
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    refine le_inf (range_scalar_le_diagonalGLSubgroup m F) ?_
    rintro _ ⟨c, rfl⟩
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin m) c,
      range_scalar_le_diagonalGLSubgroup m F ⟨c, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hcenter : Matrix.GeneralLinearGroup.scalar (Fin m) c ∈
        Subgroup.center (Matrix.GeneralLinearGroup (Fin m) F) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff.mp hcenter u]; group

end LinearDiagonalTorus

section UnitaryDiagonalTorus

variable {E : Type*} [Field E] [StarRing E]

/-- Unitary Householder matrix `I_m - ((1 - ω) / m) * J_m ∈ GU_m(E)` for `ω ∈ unitary E` and
`(m : E) ≠ 0`, valid in every characteristic. -/
def unitaryHouseholder (m : ℕ) (ω : unitary E) (hm : (m : E) ≠ 0) :
    Matrix.unitaryGroup (Fin m) E :=
  let c : E := (1 - (ω : E)) / (m : E)
  ⟨Matrix.of fun i j ↦ (if i = j then 1 else 0) - c, by
    have hstar_c : star c = (1 - star (ω : E)) / (m : E) := by
      simp [c, div_eq_mul_inv, star_natCast]
    have hrel : c + star c = (m : E) * (star c * c) := by
      rw [mul_comm (star c) c, hstar_c]; dsimp only [c]
      have hω : (ω : E) * star (ω : E) = 1 := ω.property.2; field_simp [hm]; linear_combination -hω
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, star_sub]
    have hterm (k : Fin m) :
        (star (if k = i then (1 : E) else 0) - star c) * ((if k = j then 1 else 0) - c) =
          (if k = i then (1 : E) else 0) * (if k = j then 1 else 0) -
            (if k = i then (1 : E) else 0) * c - star c * (if k = j then 1 else 0) +
            star c * c := by
      rw [show star (if k = i then (1 : E) else 0) = if k = i then 1 else 0 by split_ifs <;> simp]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp),
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp),
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
    simp only [↓reduceIte, one_mul, mul_one]; linear_combination -hrel⟩

@[simp, grind =]
theorem coe_unitaryHouseholder (m : ℕ) (ω : unitary E) (hm : (m : E) ≠ 0) (i j : Fin m) :
    (unitaryHouseholder m ω hm : Matrix (Fin m) (Fin m) E) i j =
      (if i = j then 1 else 0) - (1 - (ω : E)) / (m : E) := rfl

variable [Finite E] [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]

private lemma exists_unitary_ne_one : ∃ ω : unitary E, ω ≠ 1 := by
  have hcard : 3 ≤ Nat.card (unitary E) := by
    rw [SingerCycle.natCard_unitary_eq]
    have h2 := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
    omega
  have : Nontrivial (unitary E) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne 1

private lemma center_le_map_conj_diagonalUnitary {m : ℕ} (hm : 1 ≤ m)
    (u : Matrix.unitaryGroup (Fin m) E) :
    Subgroup.center (Matrix.unitaryGroup (Fin m) E) ≤
      (diagonalUnitarySubgroup m E).map (MulAut.conj u).toMonoidHom := fun z hz ↦
  ⟨z, unitaryScalarSubgroup_le_diagonalUnitarySubgroup m E
      ((SingerCycle.unitaryScalarSubgroup_eq_center (E := E) hm).symm ▸ hz), by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [Subgroup.mem_center_iff.mp hz u]; group⟩

private lemma two_eq_zero_of_natCard_eqLocusField_eq_two
    (hq : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2) : (2 : E) = 0 := by
  have hE4 : Nat.card E = 4 := by
    rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
      (σ := starRingEnd E), hq]; norm_num
  have : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 4 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨n, hprime, hcardp⟩ := FiniteField.card E (ringChar E); rw [hcardE] at hcardp
  have hp2 : ringChar E = 2 := by
    have hdvd : ringChar E ∣ 4 := hcardp ▸ dvd_pow_self (ringChar E) n.pos.ne'
    have hle : ringChar E ≤ 4 := Nat.le_of_dvd (by decide) hdvd; have := hprime.two_le
    rcases (by omega : ringChar E = 2 ∨ ringChar E = 3 ∨ ringChar E = 4) with h | h | h
    · exact h
    · rw [h] at hdvd; omega
    · rw [h] at hprime; exact absurd hprime (by decide)
  simpa using (ringChar.spec E 2).mpr (by rw [hp2])

/-- Single-conjugate intersection for the diagonal torus of `GU_m(E)` when `3 ≤ m` and
`(m : E) ≠ 0`: `D_m ∩ D_m^u = Z(GU_m(E))` via a unitary Householder matrix. -/
theorem exists_conj_inf_diagonalUnitary_eq_center_of_natCast_ne_zero {m : ℕ} (hm3 : 3 ≤ m)
    (hm : (m : E) ≠ 0) :
    ∃ u : Matrix.unitaryGroup (Fin m) E,
      diagonalUnitarySubgroup m E ⊓ (diagonalUnitarySubgroup m E).map (MulAut.conj u).toMonoidHom =
        Subgroup.center (Matrix.unitaryGroup (Fin m) E) := by
  obtain ⟨ω, hω⟩ := exists_unitary_ne_one (E := E)
  let u := unitaryHouseholder m ω hm
  have hc_ne : (1 - (ω : E)) / (m : E) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr fun h1 ↦ hω (Subtype.ext h1.symm)) hm
  refine ⟨u, le_antisymm ?_ (le_inf
    ((SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ m)) ▸
      unitaryScalarSubgroup_le_diagonalUnitarySubgroup m E)
    (center_le_map_conj_diagonalUnitary (by omega : 1 ≤ m) u))⟩
  rintro g ⟨⟨α, rfl⟩, ⟨_, ⟨β, rfl⟩, hconj⟩⟩
  rw [← SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ m)]
  have hcomm : diagonalUnitary α * u = u * diagonalUnitary β := by
    have : u * diagonalUnitary β * u⁻¹ = diagonalUnitary α := hconj; rw [← this]; group
  have hentry (i k : Fin m) (hik : i ≠ k) : α i = β k := by
    have h := congrFun (congrFun (congrArg Subtype.val hcomm) i) k
    simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.diagonal_mul,
      Matrix.mul_diagonal, u, coe_unitaryHouseholder, hik, ↓reduceIte, zero_sub, mul_neg,
      neg_mul, neg_inj] at h
    exact Subtype.ext (mul_right_cancel₀ hc_ne (by simpa [mul_comm] using h))
  let i₀ : Fin m := ⟨0, by omega⟩; refine ⟨α i₀, ?_⟩
  rw [← diagonalUnitary_const]; congr 1; funext i
  by_cases hi : i = i₀
  · rw [hi]
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, i₀} : Finset (Fin m))) (t := Finset.univ) (by
        calc ({i, i₀} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
          _ < Fintype.card (Fin m) := by simp; omega
          _ = (Finset.univ : Finset (Fin m)).card := (Finset.card_univ).symm)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact (hentry i₀ k (Ne.symm hk.2)).trans (hentry i k (Ne.symm hk.1)).symm

/-- When `3 ≤ |Fix(star)|`, there exists `u ∈ GU_2(E)` with all four entries nonzero. -/
theorem exists_unitaryTwo_all_entries_ne_zero
    (hq : 3 ≤ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))) :
    ∃ u : Matrix.unitaryGroup (Fin 2) E, ∀ i j : Fin 2, u.val i j ≠ 0 := by
  classical
  let K := (starRingEnd E).eqLocusField (RingHom.id E); have : Fintype K := Fintype.ofFinite K
  have hKcard : 3 ≤ Nat.card K := hq
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({(0 : K), (1 : K)} : Finset K)) (t := Finset.univ) (by
      calc ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
        _ < Nat.card K := by omega
        _ = (Finset.univ : Finset K).card := by rw [Finset.card_univ, Nat.card_eq_fintype_card])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨a, ha⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := starRingEnd E) x
  obtain ⟨b, hb⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := starRingEnd E)
    (1 - x)
  have ha_eq : a * star a = (x : E) := by
    simpa [RingHom.coe_relNorm_apply, starRingEnd_apply] using congrArg Subtype.val ha
  have hb_eq : b * star b = 1 - (x : E) := by
    simpa [RingHom.coe_relNorm_apply, starRingEnd_apply] using congrArg Subtype.val hb
  have ha_ne : a ≠ 0 := fun h0 ↦ hx.1 (Subtype.ext (by rw [← ha_eq, h0, zero_mul]; rfl))
  have hb_ne : b ≠ 0 := fun h0 ↦ hx.2 (Subtype.ext
    (sub_eq_zero.mp (by rw [← hb_eq, h0, zero_mul] : (1 : E) - (x : E) = 0)).symm)
  let M : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => -star b | 1, 1 => star a
  have hM : M ∈ Matrix.unitaryGroup (Fin 2) E := by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, M, Matrix.of_apply,
        Matrix.one_apply, star_neg, star_star] <;>
      simp [mul_comm (star a) a, mul_comm (star b) b, ha_eq, hb_eq] <;> ring
  refine ⟨⟨M, hM⟩, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact ha_ne
  · exact hb_ne
  · exact neg_ne_zero.mpr (star_ne_zero.mpr hb_ne)
  · exact star_ne_zero.mpr ha_ne

/-- Single-conjugate intersection for the diagonal torus of `GU_2(E)` when `3 ≤ |Fix(star)|`:
`D_2 ∩ D_2^u = Z(GU_2(E))`. -/
theorem exists_conj_inf_diagonalUnitary_two_eq_center
    (hq : 3 ≤ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))) :
    ∃ u : Matrix.unitaryGroup (Fin 2) E,
      diagonalUnitarySubgroup 2 E ⊓ (diagonalUnitarySubgroup 2 E).map (MulAut.conj u).toMonoidHom =
        Subgroup.center (Matrix.unitaryGroup (Fin 2) E) := by
  obtain ⟨u, hu⟩ := exists_unitaryTwo_all_entries_ne_zero (E := E) hq
  refine ⟨u, le_antisymm ?_ (le_inf
    ((SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ 2)) ▸
      unitaryScalarSubgroup_le_diagonalUnitarySubgroup 2 E)
    (center_le_map_conj_diagonalUnitary (by omega : 1 ≤ 2) u))⟩
  rintro g ⟨⟨α, rfl⟩, ⟨_, ⟨β, rfl⟩, hconj⟩⟩
  rw [← SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ 2)]
  have hcomm : diagonalUnitary α * u = u * diagonalUnitary β := by
    have : u * diagonalUnitary β * u⁻¹ = diagonalUnitary α := hconj; rw [← this]; group
  have hentry (i j : Fin 2) : α i = β j := by
    have h := congrFun (congrFun (congrArg Subtype.val hcomm) i) j
    simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at h
    exact Subtype.ext (mul_right_cancel₀ (hu i j) (by simpa [mul_comm] using h))
  refine ⟨α 0, ?_⟩
  rw [← diagonalUnitary_const]; congr 1; funext i; exact (hentry 0 0).trans (hentry i 0).symm

/-- Two-conjugate intersection for the diagonal torus of `GU_m(E)` for every `3 ≤ m` (including
when `(m : E) = 0`): `D_m ∩ D_m^{u₁} ∩ D_m^{u₂} = Z(GU_m(E))`. -/
theorem exists_two_conj_inf_diagonalUnitary_eq_center {m : ℕ} (hm3 : 3 ≤ m) :
    ∃ u₁ u₂ : Matrix.unitaryGroup (Fin m) E,
      diagonalUnitarySubgroup m E ⊓
        (diagonalUnitarySubgroup m E).map (MulAut.conj u₁).toMonoidHom ⊓
        (diagonalUnitarySubgroup m E).map (MulAut.conj u₂).toMonoidHom =
          Subgroup.center (Matrix.unitaryGroup (Fin m) E) := by
  by_cases hm0 : (m : E) ≠ 0
  · obtain ⟨u, hu⟩ := exists_conj_inf_diagonalUnitary_eq_center_of_natCast_ne_zero (E := E) hm3 hm0
    exact ⟨u, u, by rw [inf_assoc, inf_idem, hu]⟩
  · push Not at hm0
    have hsub1 : ((m - 1 : ℕ) : E) ≠ 0 := by
      have hcast : ((m - 1 : ℕ) : E) + 1 = (m : E) := by
        rw [← Nat.cast_one (R := E), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      intro h0; rw [h0, zero_add] at hcast; exact one_ne_zero (hcast.trans hm0)
    obtain ⟨v, hv⟩ : ∃ v : Matrix.unitaryGroup (Fin (m - 1)) E,
        diagonalUnitarySubgroup (m - 1) E ⊓
          (diagonalUnitarySubgroup (m - 1) E).map (MulAut.conj v).toMonoidHom =
            Subgroup.center (Matrix.unitaryGroup (Fin (m - 1)) E) := by
      by_cases hm4 : 4 ≤ m
      · exact exists_conj_inf_diagonalUnitary_eq_center_of_natCast_ne_zero (E := E) (by omega) hsub1
      · have hm3_eq : m = 3 := by omega
        subst hm3_eq
        refine exists_conj_inf_diagonalUnitary_two_eq_center (E := E) (by
          have h2 := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
            (σ := starRingEnd E)
          by_contra hlt
          have h2zero := two_eq_zero_of_natCard_eqLocusField_eq_two (E := E) (by omega)
          exact one_ne_zero (by
            have : (3 : E) = (2 : E) + 1 := by norm_num
            rw [h2zero, zero_add] at this; exact this.symm.trans hm0))
    let d₁ : Fin 2 → ℕ := ![m - 1, 1]
    let e₁ : (Σ i : Fin 2, Fin (d₁ i)) ≃ Fin m :=
      (blockIndexEquiv d₁).trans (finCongr (by simp [d₁, Fin.sum_univ_two]; omega))
    let d₂ : Fin 2 → ℕ := ![1, m - 1]
    let e₂ : (Σ i : Fin 2, Fin (d₂ i)) ≃ Fin m :=
      (blockIndexEquiv d₂).trans (finCongr (by simp [d₂, Fin.sum_univ_two]; omega))
    let M₁ : ∀ i : Fin 2, Matrix.unitaryGroup (Fin (d₁ i)) E
      | 0 => v | 1 => 1
    let M₂ : ∀ i : Fin 2, Matrix.unitaryGroup (Fin (d₂ i)) E
      | 0 => 1 | 1 => v
    let u₁ := blockDiagUnitaryHom e₁ M₁; let u₂ := blockDiagUnitaryHom e₂ M₂
    refine ⟨u₁, u₂, le_antisymm ?_ (le_inf (le_inf
      ((SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ m)) ▸
        unitaryScalarSubgroup_le_diagonalUnitarySubgroup m E)
      (center_le_map_conj_diagonalUnitary (by omega : 1 ≤ m) u₁))
      (center_le_map_conj_diagonalUnitary (by omega : 1 ≤ m) u₂))⟩
    rintro g ⟨⟨⟨α, rfl⟩, ⟨_, ⟨β₁, rfl⟩, hconj₁⟩⟩, ⟨_, ⟨β₂, rfl⟩, hconj₂⟩⟩
    rw [← SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ m)]
    have hrestrict (α' β' : Fin (m - 1) → unitary E)
        (hcomm' : diagonalUnitary α' * v = v * diagonalUnitary β') :
        ∃ c : unitary E, ∀ a : Fin (m - 1), α' a = c := by
      have hmem : diagonalUnitary α' ∈ Subgroup.center (Matrix.unitaryGroup (Fin (m - 1)) E) := by
        rw [← hv]; exact ⟨⟨α', rfl⟩, ⟨diagonalUnitary β', ⟨β', rfl⟩, by
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; rw [← hcomm']; group⟩⟩
      obtain ⟨c, hc⟩ :=
        (SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ m - 1)) ▸ hmem
      exact ⟨c, fun a ↦ Subtype.ext (by
        simpa [Matrix.scalar_apply] using (congrFun (congrFun (congrArg Subtype.val hc) a) a).symm)⟩
    have hcomm₁ : diagonalUnitary α * u₁ = u₁ * diagonalUnitary β₁ := by
      have : u₁ * diagonalUnitary β₁ * u₁⁻¹ = diagonalUnitary α := hconj₁; rw [← this]; group
    have hcomm₂ : diagonalUnitary α * u₂ = u₂ * diagonalUnitary β₂ := by
      have : u₂ * diagonalUnitary β₂ * u₂⁻¹ = diagonalUnitary α := hconj₂; rw [← this]; group
    obtain ⟨c₁, hc₁⟩ := hrestrict (fun a ↦ α ⟨a.val, by omega⟩) (fun a ↦ β₁ ⟨a.val, by omega⟩) (by
      ext a b
      have he1 (r : Fin (m - 1)) : e₁ ⟨0, r⟩ = ⟨r.val, by omega⟩ := Fin.ext (by simp [e₁, d₁])
      have h := congrFun (congrFun (congrArg Subtype.val hcomm₁) (e₁ ⟨0, a⟩)) (e₁ ⟨0, b⟩)
      simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.diagonal_mul,
        Matrix.mul_diagonal, u₁, coe_blockDiagUnitaryHom] at h
      rw [blockDiagMatrix_apply_eq e₁ (fun i ↦ (M₁ i).val) 0 a b] at h; simpa [he1, M₁] using h)
    obtain ⟨c₂, hc₂⟩ :=
        hrestrict (fun a ↦ α ⟨a.val + 1, by omega⟩) (fun a ↦ β₂ ⟨a.val + 1, by omega⟩)
      (by
        ext a b
        have he2 (r : Fin (m - 1)) : e₂ ⟨1, r⟩ = ⟨r.val + 1, by omega⟩ := by
          apply Fin.ext
          have hst : blockStart d₂ 1 = 1 := by
            simpa [d₂] using blockStart_succ d₂ (i := 0) (by omega)
          simp [e₂, hst]; omega
        have h := congrFun (congrFun (congrArg Subtype.val hcomm₂) (e₂ ⟨1, a⟩)) (e₂ ⟨1, b⟩)
        simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.diagonal_mul,
          Matrix.mul_diagonal, u₂, coe_blockDiagUnitaryHom] at h
        rw [blockDiagMatrix_apply_eq e₂ (fun i ↦ (M₂ i).val) 1 a b] at h; simpa [he2, M₂] using h)
    have hc_eq : c₁ = c₂ := (hc₁ ⟨1, by omega⟩).symm.trans (hc₂ ⟨0, by omega⟩)
    refine ⟨c₁, ?_⟩; rw [← diagonalUnitary_const]; congr 1; funext i
    by_cases hi : i.val < m - 1
    · exact (hc₁ ⟨i.val, hi⟩).symm
    · have hsub : i.val - 1 + 1 = i.val := by omega
      exact hc_eq.trans (by simpa [hsub] using (hc₂ ⟨i.val - 1, by omega⟩).symm)

/-- When `(3 : E) ≠ 0` (in particular whenever `char E = 2`, including `q = 2`), there exists a
`3 × 3` unitary matrix `u ∈ GU_3(E)` with all nine entries nonzero. -/
theorem exists_unitaryThree_all_entries_ne_zero_of_natCast_three_ne_zero (h3 : (3 : E) ≠ 0) :
    ∃ u : Matrix.unitaryGroup (Fin 3) E, ∀ i j : Fin 3, u.val i j ≠ 0 := by
  classical
  have hcard := SingerCycle.natCard_unitary_eq (E := E)
  have hq2 := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω : unitary E, (ω : E) ≠ 1 ∧ (ω : E) ≠ 1 - 3 := by
    by_cases h2zero : (2 : E) = 0
    · obtain ⟨ω, hω⟩ := exists_unitary_ne_one (E := E)
      have h13 : (1 : E) - 3 = 0 := by
        have : (3 : E) = 2 + 1 := by norm_num
        rw [this, h2zero, zero_add, sub_self]
      refine ⟨ω, fun h1 ↦ hω (Subtype.ext h1), fun h0 ↦ ?_⟩
      rw [h13] at h0; have hmul := ω.property.2; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    · have hq3 : 3 ≤ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) := by
        by_contra hlt; exact h2zero (two_eq_zero_of_natCard_eqLocusField_eq_two (E := E) (by omega))
      have : Fintype (unitary E) := Fintype.ofFinite (unitary E)
      let bad : Finset (unitary E) :=
        Finset.univ.filter fun u : unitary E ↦ (u : E) = 1 ∨ (u : E) = 1 - 3
      have hbad_le : bad.card ≤ 2 :=
        (Finset.card_le_card_of_injOn (fun u : unitary E ↦ (u : E)) (fun u hu ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)).trans Finset.card_le_two
      obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]; omega :
          bad.card < (Finset.univ : Finset (unitary E)).card)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hω
      exact ⟨ω, hω.1, hω.2⟩
  refine ⟨unitaryHouseholder 3 ω h3, fun i j ↦ ?_⟩
  rw [coe_unitaryHouseholder]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Nat.cast_ofNat]; intro h0
    have hmul := congrArg (· * (3 : E)) (sub_eq_zero.mp h0)
    rw [one_mul, div_mul_cancel₀ _ h3] at hmul; exact hω2 (by linear_combination hmul)
  · simp only [hij, ↓reduceIte, zero_sub, neg_ne_zero, Nat.cast_ofNat]
    exact div_ne_zero (sub_ne_zero.mpr hω1.symm) h3

/-- Sharpness counterexample at `q = 2` (`GU_2(2)`): every element of `GU_2(E)` is monomial when
`|Fix(star)| = 2`, so `diagonalUnitarySubgroup 2 E` is normal in `GU_2(E)` and strictly contains
`Subgroup.center (GU_2(E))`. -/
theorem diagonalUnitarySubgroup_two_normal_of_card_two
    (hq : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2) :
    (diagonalUnitarySubgroup 2 E).Normal ∧
      diagonalUnitarySubgroup 2 E ≠ Subgroup.center (Matrix.unitaryGroup (Fin 2) E) := by
  let K := (starRingEnd E).eqLocusField (RingHom.id E)
  have hK_eq : ∀ x : K, x = 0 ∨ x = 1 := by
    classical
    have : Fintype K := Fintype.ofFinite K
    have huniv : ({(0 : K), (1 : K)} : Finset K) = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_pair zero_ne_one, ← Nat.card_eq_fintype_card]; exact hq.symm)
    intro x
    simpa using (show x ∈ ({(0 : K), (1 : K)} : Finset K) by rw [huniv]; exact Finset.mem_univ x)
  have hnorm_mem (x : E) : x * star x = 0 ∨ x * star x = 1 := by
    simpa [Subtype.ext_iff, RingHom.coe_relNorm_apply, starRingEnd_apply] using
      hK_eq ((starRingEnd E).relNorm hinv.involutive x)
  have hchar2 : (2 : E) = 0 := two_eq_zero_of_natCard_eqLocusField_eq_two (E := E) hq
  have hzero_of (x : E) (hx : x * star x = 0) : x = 0 := (mul_eq_zero.mp hx).elim id star_eq_zero.mp
  have hmonomial (u : Matrix.unitaryGroup (Fin 2) E) :
      (u.val 0 1 = 0 ∧ u.val 1 0 = 0) ∨ (u.val 0 0 = 0 ∧ u.val 1 1 = 0) := by
    have hrow0 := congrFun (congrFun u.property.2 0) 0; have hrow1 :=
        congrFun (congrFun u.property.2 1) 1
    have hcol0 := congrFun (congrFun u.property.1 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
      Fin.isValue] at hrow0 hrow1 hcol0
    rcases hnorm_mem (u.val 0 0) with h00 | h00 <;> rcases hnorm_mem (u.val 0 1) with h01 | h01
    · rw [h00, h01, add_zero] at hrow0; exact (zero_ne_one hrow0).elim
    · right; have hu00 := hzero_of _ h00
      have h10 : u.val 1 0 * star (u.val 1 0) = 1 := by simpa [hu00, mul_comm] using hcol0
      refine ⟨hu00, (hnorm_mem (u.val 1 1)).elim (hzero_of _) fun h11 ↦ ?_⟩
      rw [h10, h11] at hrow1
      exact (zero_ne_one (hchar2 ▸ (by linear_combination hrow1 : (2 : E) = 1))).elim
    · left; have hu01 := hzero_of _ h01
      refine ⟨hu01, (hnorm_mem (u.val 1 0)).elim (hzero_of _) fun h10 ↦ ?_⟩
      rw [mul_comm (star (u.val 0 0)), h00, mul_comm (star (u.val 1 0)), h10] at hcol0
      exact (zero_ne_one (hchar2 ▸ (by linear_combination hcol0 : (2 : E) = 1))).elim
    · rw [h00, h01] at hrow0
      exact (zero_ne_one (hchar2 ▸ (by linear_combination hrow0 : (2 : E) = 1))).elim
  refine ⟨⟨?_⟩, ?_⟩
  · rintro _ ⟨α, rfl⟩ u
    have hinv_val : (u⁻¹ : Matrix.unitaryGroup (Fin 2) E).val = u.valᴴ := rfl
    rcases hmonomial u with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · have hu00 : u.val 0 0 * star (u.val 0 0) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h01] using
          congrFun (congrFun u.property.2 0) 0
      have hu11 : u.val 1 1 * star (u.val 1 1) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h10] using
          congrFun (congrFun u.property.2 1) 1
      refine ⟨α, ?_⟩; ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.mul_apply,
          Fin.sum_univ_two, hinv_val, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          h01, h10, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          star_zero, mul_zero, zero_mul, add_zero, zero_add]
      · linear_combination -(α 0 : E) * hu00
      · linear_combination -(α 1 : E) * hu11
    · have hu01 : u.val 0 1 * star (u.val 0 1) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h00] using
          congrFun (congrFun u.property.2 0) 0
      have hu10 : u.val 1 0 * star (u.val 1 0) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h11] using
          congrFun (congrFun u.property.2 1) 1
      refine ⟨fun i ↦ α (Equiv.swap 0 1 i), ?_⟩; ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.UnitaryGroup.mul_val, coe_diagonalUnitary, Matrix.mul_apply,
          Fin.sum_univ_two, hinv_val, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          h00, h11, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          Equiv.swap_apply_left, Equiv.swap_apply_right, star_zero, mul_zero, zero_mul, add_zero,
          zero_add]
      · linear_combination -(α 1 : E) * hu01
      · linear_combination -(α 0 : E) * hu10
  · intro heq; obtain ⟨ω, hω⟩ := exists_unitary_ne_one (E := E)
    have hmem : diagonalUnitary ![ω, (1 : unitary E)] ∈
        Subgroup.center (Matrix.unitaryGroup (Fin 2) E) := by rw [← heq]; exact ⟨![ω, 1], rfl⟩
    obtain ⟨c, hc⟩ := (SingerCycle.unitaryScalarSubgroup_eq_center (E := E) (by omega : 1 ≤ 2)) ▸
      hmem
    have h0 := congrFun (congrFun (congrArg Subtype.val hc) 0) 0
    have h1 := congrFun (congrFun (congrArg Subtype.val hc) 1) 1
    simp only [SingerCycle.coe_unitaryScalarHom_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, coe_diagonalUnitary, Matrix.cons_val_zero, Matrix.cons_val_one,
      OneMemClass.coe_one] at h0 h1
    exact hω (Subtype.ext (h0.symm.trans h1))

/-- Corollary of `diagonalUnitarySubgroup_two_normal_of_card_two`: when `|Fix(star)| = 2`, no
conjugate intersection of `diagonalUnitarySubgroup 2 E` ever reduces to `Z(GU_2(E))`. -/
theorem forall_conj_inf_diagonalUnitary_two_ne_center_of_card_two
    (hq : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2)
    (u : Matrix.unitaryGroup (Fin 2) E) :
    diagonalUnitarySubgroup 2 E ⊓ (diagonalUnitarySubgroup 2 E).map (MulAut.conj u).toMonoidHom ≠
      Subgroup.center (Matrix.unitaryGroup (Fin 2) E) := by
  obtain ⟨hnorm, hne⟩ := diagonalUnitarySubgroup_two_normal_of_card_two (E := E) hq
  have hconj : (diagonalUnitarySubgroup 2 E).map (MulAut.conj u).toMonoidHom =
      diagonalUnitarySubgroup 2 E := by
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ hnorm.conj_mem y hy u,
      fun hx ↦ ⟨u⁻¹ * x * u, hnorm.conj_mem' x hx u, by group⟩⟩
  rw [hconj, inf_idem]; exact hne

end UnitaryDiagonalTorus

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete nontrivial witness for `Matrix.BlockScalar.diagonalGLSubgroup` and
`Matrix.BlockScalar.exists_conj_inf_diagonalGL_eq_center` on `GL₂(𝔽₃)`. -/
theorem diagonalGLSubgroup_zmod_three_witness :
    diagonalGLSubgroup 2 (ZMod 3) ≠ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ∧
      ∃ u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
        diagonalGLSubgroup 2 (ZMod 3) ⊓
            (diagonalGLSubgroup 2 (ZMod 3)).map (MulAut.conj u).toMonoidHom =
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  refine ⟨fun heq ↦ ?_, exists_conj_inf_diagonalGL_eq_center 2⟩
  let neg1 : (ZMod 3)ˣ := Units.mk (-1) (-1) (by decide) (by decide)
  have hmem : diagonalGL ![neg1, (1 : (ZMod 3)ˣ)] ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
    rw [← heq]; exact ⟨![neg1, 1], rfl⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem; obtain ⟨c, hc⟩ := hmem
  have h0 := congrFun (congrFun (congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)))
    hc) 0) 0
  have h1 := congrFun (congrFun (congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)))
    hc) 1) 1
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    coe_diagonalGL, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one] at h0 h1
  exact (by decide : (-1 : ZMod 3) ≠ 1) (h0.symm.trans h1)

/-- Concrete nontrivial witness on `𝔽₄ = GaloisField 2 2` with Frobenius `star x = x ^ 2`:
`diagonalUnitarySubgroup 2 𝔽₄` is normal and strictly contains the center of `GU₂(2)`, whereas
`GU₃(2)` admits a unitary matrix with all nine entries nonzero. -/
theorem diagonalUnitarySubgroup_galoisField_two_two_witness :
    ∃ (inst : StarRing (GaloisField 2 2))
      (_ : FiniteField.IsQuadraticInvolution (@starRingEnd (GaloisField 2 2) _ inst)),
      (@diagonalUnitarySubgroup 2 (GaloisField 2 2) _ inst).Normal ∧
        @diagonalUnitarySubgroup 2 (GaloisField 2 2) _ inst ≠
          Subgroup.center (@Matrix.unitaryGroup (Fin 2) _ _ (GaloisField 2 2) _ inst) ∧
        ∃ u : @Matrix.unitaryGroup (Fin 3) _ _ (GaloisField 2 2) _ inst,
          ∀ i j : Fin 3, u.val i j ≠ 0 := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hinv : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two
  let instStar : StarRing (GaloisField 2 2) :=
    { star := σ, star_involutive := hinv.involutive
      star_mul := fun x y ↦ by rw [mul_comm, map_mul]
      star_add := fun x y ↦ map_add σ x y }
  have hσ : starRingEnd (GaloisField 2 2) = σ := RingHom.ext fun _ ↦ rfl
  have : FiniteField.IsQuadraticInvolution (starRingEnd (GaloisField 2 2)) := hσ ▸ hinv
  have hq : Nat.card ((starRingEnd (GaloisField 2 2)).eqLocusField (RingHom.id _)) = 2 := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
      (σ := starRingEnd (GaloisField 2 2))
    rw [GaloisField.card 2 2 two_ne_zero] at hsq; nlinarith
  have h3 : (3 : GaloisField 2 2) ≠ 0 := by
    have h2 : (2 : GaloisField 2 2) = 0 := two_eq_zero_of_natCard_eqLocusField_eq_two hq
    have h3eq : (3 : GaloisField 2 2) = 1 := by
      have : (3 : GaloisField 2 2) = 2 + 1 := by norm_num
      rw [this, h2, zero_add]
    rw [h3eq]; exact one_ne_zero
  obtain ⟨hnorm, hne⟩ := diagonalUnitarySubgroup_two_normal_of_card_two (E := GaloisField 2 2) hq
  obtain ⟨u, hu⟩ :=
    exists_unitaryThree_all_entries_ne_zero_of_natCast_three_ne_zero (E := GaloisField 2 2) h3
  exact ⟨instStar, inferInstance, hnorm, hne, u, hu⟩

end Witnesses

end Matrix.BlockScalar
