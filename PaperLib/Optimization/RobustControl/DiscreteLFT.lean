module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Discrete-Time Multidimensional Linear Fractional Transformations

Finite-dimensional discrete-time structured / multidimensional linear fractional transformations
(LFTs) over semirings and commutative semirings, following Beck–Doyle–Glover (1996), Beck (1999),
and Ball–Groenewald–Malakorn (2005):

1. **Block-structured LFT realizations** (`DiscreteLFT`, `DiscreteLFT.dim`, `blockA`, `blockB`,
   `blockC`, `blockIn`, `blockOut`, `blockProjMat`): realizations $(A, B, C, D)$ on
   $\bigoplus_{i \in \iota} R^{S_i}$ with canonical block embeddings, projections, and idempotents.
2. **Word products and formal IO map** (`DiscreteLFT.wordAFull`, `DiscreteLFT.reachWord`,
   `DiscreteLFT.obsWord`, `DiscreteLFT.formalIO`): noncommutative word evaluations and Hankel
   factorization $M.\mathrm{formalIO}(w_1 \mathbin{+\!\!+} [m] \mathbin{+\!\!+} w_2) =
   M.\mathrm{obsWord}\,m\,w_2 \cdot M.\mathrm{reachWord}\,w_1\,m$.
3. **Functoriality** (`DiscreteLFT.reindex`, `DiscreteLFT.kronRight`, `mul_kronecker_one`):
   state-space reindexing and right Kronecker lifting $M \otimes_r I_W$.

Kalman reachability, observability, minimality, reduction, and isomorphism theory live in
`PaperLib.Optimization.RobustControl.DiscreteLFTRealization`.
All declarations are proved under standard Lean axioms.

## References

* Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère, *On the equivalence between functionally
  affine LPV state-space representations and LFT models*, arXiv:2505.14993 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker

namespace RobustControl

universe u₁ u₂ u₃ u₄ u₅ u₆

/-! ### 1. Discrete LFT realizations and canonical block partitioning -/

/-- A discrete-time structured / multidimensional linear fractional transformation (LFT)
realization $(A, B, C, D)$ over scalar type `R` with block index `ι`, state family `S`, input
index `U`, and output index `Y`. -/
@[ext]
structure DiscreteLFT (ι : Type u₁) (S : ι → Type u₂) (U : Type u₃) (Y : Type u₄)
    (R : Type u₅) where
  /-- Block-structured state transition matrix on `Σ i, S i`. -/
  A : Matrix (Σ i, S i) (Σ i, S i) R
  /-- Input-to-state matrix. -/
  B : Matrix (Σ i, S i) U R
  /-- State-to-output matrix. -/
  C : Matrix Y (Σ i, S i) R
  /-- Direct feedthrough matrix. -/
  D : Matrix Y U R

section BlockPartition

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}

/-- Total state dimension $\sum_{i \in \iota} |S_i|$ of a discrete LFT realization. -/
def DiscreteLFT.dim [Fintype ι] [∀ i, Fintype (S i)] (_M : DiscreteLFT ι S U Y R) : ℕ :=
  Fintype.card (Σ i, S i)

theorem DiscreteLFT.dim_def [Fintype ι] [∀ i, Fintype (S i)] (M : DiscreteLFT ι S U Y R) :
    M.dim = Fintype.card (Σ i, S i) := by rfl

/-- The total state dimension equals the sum of the block dimensions $\sum_i |S_i|$. -/
theorem DiscreteLFT.dim_eq_sum_card [Fintype ι] [∀ i, Fintype (S i)]
    (M : DiscreteLFT ι S U Y R) : M.dim = ∑ i : ι, Fintype.card (S i) := by
  rw [DiscreteLFT.dim_def, Fintype.card_sigma]

/-- The `(i, j)`-th state-transition block $A_{i,j} \in R^{S_i \times S_j}$ of `M`. -/
def DiscreteLFT.blockA (M : DiscreteLFT ι S U Y R) (i j : ι) : Matrix (S i) (S j) R :=
  Matrix.of fun a b ↦ M.A ⟨i, a⟩ ⟨j, b⟩

theorem DiscreteLFT.blockA_def (M : DiscreteLFT ι S U Y R) (i j : ι) :
    M.blockA i j = Matrix.of fun a b ↦ M.A ⟨i, a⟩ ⟨j, b⟩ := by rfl

@[simp]
lemma DiscreteLFT.blockA_apply (M : DiscreteLFT ι S U Y R) (i j : ι) (a : S i) (b : S j) :
    M.blockA i j a b = M.A ⟨i, a⟩ ⟨j, b⟩ := by rfl

/-- The `j`-th input block $B_j \in R^{S_j \times U}$ of `M`. -/
def DiscreteLFT.blockB (M : DiscreteLFT ι S U Y R) (j : ι) : Matrix (S j) U R :=
  Matrix.of fun a u ↦ M.B ⟨j, a⟩ u

theorem DiscreteLFT.blockB_def (M : DiscreteLFT ι S U Y R) (j : ι) :
    M.blockB j = Matrix.of fun a u ↦ M.B ⟨j, a⟩ u := by rfl

@[simp]
lemma DiscreteLFT.blockB_apply (M : DiscreteLFT ι S U Y R) (j : ι) (a : S j) (u : U) :
    M.blockB j a u = M.B ⟨j, a⟩ u := by rfl

/-- The `i`-th output block $C_i \in R^{Y \times S_i}$ of `M`. -/
def DiscreteLFT.blockC (M : DiscreteLFT ι S U Y R) (i : ι) : Matrix Y (S i) R :=
  Matrix.of fun y a ↦ M.C y ⟨i, a⟩

theorem DiscreteLFT.blockC_def (M : DiscreteLFT ι S U Y R) (i : ι) :
    M.blockC i = Matrix.of fun y a ↦ M.C y ⟨i, a⟩ := by rfl

@[simp]
lemma DiscreteLFT.blockC_apply (M : DiscreteLFT ι S U Y R) (i : ι) (y : Y) (a : S i) :
    M.blockC i y a = M.C y ⟨i, a⟩ := by rfl

end BlockPartition

section BlockEmbedProj

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}
variable [DecidableEq ι] [∀ k, DecidableEq (S k)]

/-- Canonical embedding matrix from block `S i` into `Σ k, S k`. -/
def blockIn [Zero R] [One R] (i : ι) : Matrix (Σ k, S k) (S i) R :=
  Matrix.of fun p a ↦ if p = ⟨i, a⟩ then 1 else 0

theorem blockIn_def [Zero R] [One R] (i : ι) :
    blockIn (S := S) (R := R) i = Matrix.of fun p a ↦ if p = ⟨i, a⟩ then 1 else 0 := by rfl

@[simp]
lemma blockIn_apply [Zero R] [One R] (i : ι) (p : Σ k, S k) (a : S i) :
    blockIn (S := S) (R := R) i p a = if p = ⟨i, a⟩ then 1 else 0 := by rfl

/-- Canonical projection matrix from `Σ k, S k` onto block `S i`. -/
def blockOut [Zero R] [One R] (i : ι) : Matrix (S i) (Σ k, S k) R :=
  Matrix.of fun a p ↦ if (⟨i, a⟩ : Σ k, S k) = p then 1 else 0

theorem blockOut_def [Zero R] [One R] (i : ι) :
    blockOut (S := S) (R := R) i =
      Matrix.of fun a p ↦ if (⟨i, a⟩ : Σ k, S k) = p then 1 else 0 := by rfl

@[simp]
lemma blockOut_apply [Zero R] [One R] (i : ι) (a : S i) (p : Σ k, S k) :
    blockOut (S := S) (R := R) i a p = if (⟨i, a⟩ : Σ k, S k) = p then 1 else 0 := by rfl

@[simp]
lemma blockIn_mulVec_same [Semiring R] (i : ι) [Fintype (S i)] (v : S i → R) (a : S i) :
    (blockIn (S := S) (R := R) i *ᵥ v) ⟨i, a⟩ = v a := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma blockIn_mulVec_ne [Semiring R] {i k : ι} [Fintype (S i)] (h : k ≠ i) (v : S i → R)
    (a : S k) : (blockIn (S := S) (R := R) i *ᵥ v) ⟨k, a⟩ = 0 := by
  simp [Matrix.mulVec, dotProduct, h]

/-- `blockIn i *ᵥ v` embeds `v` into block `i` and vanishes on all other blocks. -/
theorem blockIn_mulVec [Semiring R] (i : ι) [Fintype (S i)] (v : S i → R) (p : Σ k, S k) :
    (blockIn (S := S) (R := R) i *ᵥ v) p = if h : p.1 = i then v (h ▸ p.2) else 0 := by
  rcases p with ⟨k, a⟩
  by_cases h : k = i
  · subst h; simp
  · simp [h]

@[simp]
lemma blockOut_mulVec [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] (i : ι)
    (v : (Σ k, S k) → R) (a : S i) : (blockOut (S := S) (R := R) i *ᵥ v) a = v ⟨i, a⟩ := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma vecMul_blockIn [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] (i : ι)
    (v : (Σ k, S k) → R) (a : S i) : (v ᵥ* blockIn (S := S) (R := R) i) a = v ⟨i, a⟩ := by
  simp [Matrix.vecMul, dotProduct]

/-- Canonical idempotent projection matrix `blockIn i * blockOut i` onto the `i`-th state block. -/
def blockProjMat [Semiring R] (i : ι) [Fintype (S i)] : Matrix (Σ k, S k) (Σ k, S k) R :=
  blockIn (S := S) (R := R) i * blockOut (S := S) (R := R) i

theorem blockProjMat_def [Semiring R] (i : ι) [Fintype (S i)] :
    blockProjMat (S := S) (R := R) i =
      blockIn (S := S) (R := R) i * blockOut (S := S) (R := R) i := by rfl

@[simp]
lemma blockProjMat_apply [Semiring R] (i : ι) [Fintype (S i)] (p q : Σ k, S k) :
    blockProjMat (S := S) (R := R) i p q = if p.1 = i ∧ p = q then 1 else 0 := by
  rw [blockProjMat_def, Matrix.mul_apply]
  rcases p with ⟨k, a⟩
  by_cases hk : k = i
  · subst hk
    rw [Finset.sum_eq_single a]
    · simp [eq_comm]
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · simp [hk]

@[simp]
theorem blockOut_mul_blockIn_same [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] (i : ι) :
    blockOut (S := S) (R := R) i * blockIn (S := S) (R := R) i = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨i, a⟩]
  · by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · intro p hp; simp [Ne.symm hp]

@[simp]
theorem blockOut_mul_blockIn_ne [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] {i j : ι}
    (h : i ≠ j) : blockOut (S := S) (R := R) i * blockIn (S := S) (R := R) j = 0 := by
  ext a b; simp [Matrix.mul_apply, h]

@[simp]
theorem blockOut_mul_A_mul_blockIn [Semiring R] [Fintype ι] [∀ k, Fintype (S k)]
    (M : DiscreteLFT ι S U Y R) (i j : ι) : blockOut i * M.A * blockIn j = M.blockA i j := by
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single ⟨i, a⟩]
  · rw [blockOut_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      Matrix.mul_apply, Fintype.sum_eq_single ⟨j, b⟩]
    · simp
    · intro p hp; simp [hp]
  · intro p hp; simp [Ne.symm hp]

@[simp]
theorem blockOut_mul_B [Semiring R] [Fintype ι] [∀ k, Fintype (S k)]
    (M : DiscreteLFT ι S U Y R) (j : ι) : blockOut j * M.B = M.blockB j := by
  ext a u
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨j, a⟩]
  · simp
  · intro p hp; simp [Ne.symm hp]

@[simp]
theorem C_mul_blockIn [Semiring R] [Fintype ι] [∀ k, Fintype (S k)]
    (M : DiscreteLFT ι S U Y R) (i : ι) : M.C * blockIn i = M.blockC i := by
  ext y a
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨i, a⟩]
  · simp
  · intro p hp; simp [hp]

/-- The block projection matrices form a partition of unity: $\sum_i P_i = I$. -/
theorem sum_blockProjMat_eq_one [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] :
    ∑ i : ι, blockProjMat (S := S) (R := R) i = 1 := by
  ext ⟨k, a⟩ ⟨l, b⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · by_cases h : (⟨k, a⟩ : Σ m, S m) = ⟨l, b⟩
    · have hkl : k = l := congrArg Sigma.fst h
      simp [blockProjMat_apply, h, hkl.symm, Matrix.one_apply]
    · simp [blockProjMat_apply, h]
  · intro i _ hik; simp [hik.symm]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

@[simp]
theorem blockProjMat_mul_self [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] (i : ι) :
    blockProjMat (S := S) (R := R) i * blockProjMat (S := S) (R := R) i = blockProjMat i := by
  rw [blockProjMat_def, Matrix.mul_assoc, ← Matrix.mul_assoc (blockOut i),
    blockOut_mul_blockIn_same, Matrix.one_mul]

@[simp]
theorem blockProjMat_mul_ne [Semiring R] [Fintype ι] [∀ k, Fintype (S k)] {i j : ι}
    (h : i ≠ j) : blockProjMat (S := S) (R := R) i * blockProjMat (S := S) (R := R) j = 0 := by
  rw [blockProjMat_def, blockProjMat_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blockOut i) (blockIn j), blockOut_mul_blockIn_ne h,
    Matrix.zero_mul, Matrix.mul_zero]

end BlockEmbedProj

/-! ### 2. Word products and formal input-output map -/

section WordProducts

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}
variable [DecidableEq ι] [∀ k, DecidableEq (S k)] [Fintype ι] [∀ k, Fintype (S k)] [Semiring R]

/-- Full state-space word product along `w : List ι`. -/
def DiscreteLFT.wordAFull (M : DiscreteLFT ι S U Y R) :
    List ι → Matrix (Σ k, S k) (Σ k, S k) R
  | [] => 1
  | i :: rest => rest.foldl (fun acc k ↦ blockProjMat k * M.A * acc) (blockProjMat i)

theorem DiscreteLFT.wordAFull_def (M : DiscreteLFT ι S U Y R) :
    M.wordAFull = fun w ↦ match w with
      | [] => 1
      | i :: rest => rest.foldl (fun acc k ↦ blockProjMat k * M.A * acc) (blockProjMat i) := by
  rfl

private lemma wordAFull_cons (M : DiscreteLFT ι S U Y R) (i : ι) (rest : List ι) :
    M.wordAFull (i :: rest) =
      rest.foldl (fun acc k ↦ blockProjMat k * M.A * acc) (blockProjMat i) := by
  rw [DiscreteLFT.wordAFull_def]

@[simp] lemma DiscreteLFT.wordAFull_nil (M : DiscreteLFT ι S U Y R) : M.wordAFull [] = 1 := by rfl

@[simp] lemma DiscreteLFT.wordAFull_singleton (M : DiscreteLFT ι S U Y R) (i : ι) :
    M.wordAFull [i] = blockProjMat i := by rfl

lemma DiscreteLFT.wordAFull_cons_singleton (M : DiscreteLFT ι S U Y R) (i j : ι) :
    M.wordAFull [i, j] = blockProjMat j * M.A * blockProjMat i := by rfl

private lemma foldl_blockProjMat_mul_right (M : DiscreteLFT ι S U Y R) (rest : List ι)
    (X Ym : Matrix (Σ k, S k) (Σ k, S k) R) :
    rest.foldl (fun acc k ↦ blockProjMat k * M.A * acc) (X * Ym) =
      rest.foldl (fun acc k ↦ blockProjMat k * M.A * acc) X * Ym := by
  induction rest generalizing X with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons, ← Matrix.mul_assoc (blockProjMat k * M.A) X Ym]
    exact ih _

private lemma wordAFull_cons_mul_blockProjMat (M : DiscreteLFT ι S U Y R) (i : ι) (w : List ι) :
    M.wordAFull (i :: w) * blockProjMat i = M.wordAFull (i :: w) := by
  rw [wordAFull_cons, ← foldl_blockProjMat_mul_right, blockProjMat_mul_self]

private lemma blockProjMat_mul_wordAFull_concat (M : DiscreteLFT ι S U Y R) (w : List ι)
    (m : ι) : blockProjMat m * M.wordAFull (w ++ [m]) = M.wordAFull (w ++ [m]) := by
  cases w with
  | nil => simp
  | cons a rest =>
    rw [List.cons_append, wordAFull_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockProjMat_mul_self]

/-- Cons-cons expansion of `wordAFull`. -/
theorem DiscreteLFT.wordAFull_cons_cons (M : DiscreteLFT ι S U Y R) (i j : ι) (w : List ι) :
    M.wordAFull (i :: j :: w) = M.wordAFull (j :: w) * M.A * blockProjMat i := by
  rw [wordAFull_cons, List.foldl_cons, Matrix.mul_assoc (blockProjMat j) M.A (blockProjMat i),
    foldl_blockProjMat_mul_right, ← Matrix.mul_assoc, ← wordAFull_cons]

/-- Right-append expansion of `wordAFull` on nonempty prefixes. -/
theorem DiscreteLFT.wordAFull_append_singleton (M : DiscreteLFT ι S U Y R) {w : List ι}
    (hw : w ≠ []) (j : ι) : M.wordAFull (w ++ [j]) = blockProjMat j * M.A * M.wordAFull w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons i rest =>
    rw [List.cons_append, wordAFull_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← wordAFull_cons]

/-- Multiplicative splitting of `wordAFull` across any interior letter `m`. -/
theorem DiscreteLFT.wordAFull_append_cons (M : DiscreteLFT ι S U Y R) (w₁ : List ι) (m : ι)
    (w₂ : List ι) :
    M.wordAFull (w₁ ++ m :: w₂) = M.wordAFull (m :: w₂) * M.wordAFull (w₁ ++ [m]) := by
  cases w₁ with
  | nil => simpa [List.nil_append] using (wordAFull_cons_mul_blockProjMat M m w₂).symm
  | cons a rest =>
    rw [List.cons_append, wordAFull_cons, show rest ++ m :: w₂ = (rest ++ [m]) ++ w₂ by simp,
      List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Matrix.mul_assoc (blockProjMat m) M.A, foldl_blockProjMat_mul_right,
      ← wordAFull_cons, ← wordAFull_cons]
    calc
      M.wordAFull (m :: w₂) * (M.A * M.wordAFull (a :: rest))
        = (M.wordAFull (m :: w₂) * blockProjMat m) * (M.A * M.wordAFull (a :: rest)) := by
            rw [wordAFull_cons_mul_blockProjMat]
      _ = M.wordAFull (m :: w₂) * (blockProjMat m * M.A * M.wordAFull (a :: rest)) := by
            simp only [Matrix.mul_assoc]
      _ = M.wordAFull (m :: w₂) * M.wordAFull (a :: rest ++ [m]) := by
            rw [← M.wordAFull_append_singleton (List.cons_ne_nil a rest) m]

/-- The `j`-th reachability word matrix `blockOut j * M.wordAFull (w ++ [j]) * M.B`. -/
def DiscreteLFT.reachWord (M : DiscreteLFT ι S U Y R) (w : List ι) (j : ι) :
    Matrix (S j) U R := blockOut j * M.wordAFull (w ++ [j]) * M.B

theorem DiscreteLFT.reachWord_def (M : DiscreteLFT ι S U Y R) (w : List ι) (j : ι) :
    M.reachWord w j = blockOut j * M.wordAFull (w ++ [j]) * M.B := by rfl

@[simp]
lemma DiscreteLFT.reachWord_nil (M : DiscreteLFT ι S U Y R) (j : ι) :
    M.reachWord [] j = M.blockB j := by
  rw [DiscreteLFT.reachWord_def, List.nil_append, DiscreteLFT.wordAFull_singleton,
    blockProjMat_def, ← Matrix.mul_assoc, blockOut_mul_blockIn_same, Matrix.one_mul, blockOut_mul_B]

/-- Recursive step for `reachWord` under appending a block transition `k → j`. -/
theorem DiscreteLFT.reachWord_append_singleton (M : DiscreteLFT ι S U Y R) (w : List ι)
    (k j : ι) : M.reachWord (w ++ [k]) j = M.blockA j k * M.reachWord w k := by
  rw [DiscreteLFT.reachWord_def,
    DiscreteLFT.wordAFull_append_singleton M
      (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil k [])),
    ← blockProjMat_mul_wordAFull_concat M w k, blockProjMat_def, blockProjMat_def]
  calc
    blockOut j *
        (blockIn j * blockOut j * M.A * (blockIn k * blockOut k * M.wordAFull (w ++ [k]))) * M.B
      = (blockOut j * blockIn j) * (blockOut j * M.A * blockIn k) *
          (blockOut k * M.wordAFull (w ++ [k]) * M.B) := by simp only [Matrix.mul_assoc]
    _ = M.blockA j k * M.reachWord w k := by
          rw [blockOut_mul_blockIn_same, Matrix.one_mul, blockOut_mul_A_mul_blockIn,
            ← DiscreteLFT.reachWord_def]

/-- The `i`-th observability word matrix `M.C * M.wordAFull (i :: w) * blockIn i`. -/
def DiscreteLFT.obsWord (M : DiscreteLFT ι S U Y R) (i : ι) (w : List ι) : Matrix Y (S i) R :=
  M.C * M.wordAFull (i :: w) * blockIn i

theorem DiscreteLFT.obsWord_def (M : DiscreteLFT ι S U Y R) (i : ι) (w : List ι) :
    M.obsWord i w = M.C * M.wordAFull (i :: w) * blockIn i := by rfl

@[simp]
lemma DiscreteLFT.obsWord_nil (M : DiscreteLFT ι S U Y R) (i : ι) :
    M.obsWord i [] = M.blockC i := by
  rw [DiscreteLFT.obsWord_def, DiscreteLFT.wordAFull_singleton, blockProjMat_def,
    ← Matrix.mul_assoc M.C (blockIn i), C_mul_blockIn, Matrix.mul_assoc,
    blockOut_mul_blockIn_same, Matrix.mul_one]

/-- Recursive step for `obsWord` under prepending a block transition `i → k`. -/
@[simp]
lemma DiscreteLFT.obsWord_cons (M : DiscreteLFT ι S U Y R) (i k : ι) (w : List ι) :
    M.obsWord i (k :: w) = M.obsWord k w * M.blockA k i := by
  rw [DiscreteLFT.obsWord_def, M.wordAFull_cons_cons i k w,
    ← wordAFull_cons_mul_blockProjMat M k w, blockProjMat_def, blockProjMat_def]
  calc
    M.C * (M.wordAFull (k :: w) * (blockIn k * blockOut k) * M.A * (blockIn i * blockOut i)) *
        blockIn i
      = (M.C * M.wordAFull (k :: w) * blockIn k) * (blockOut k * M.A * blockIn i) *
          (blockOut i * blockIn i) := by simp only [Matrix.mul_assoc]
    _ = M.obsWord k w * M.blockA k i := by
          rw [← DiscreteLFT.obsWord_def, blockOut_mul_A_mul_blockIn,
            blockOut_mul_blockIn_same, Matrix.mul_one]

/-- Formal noncommutative input-output power series coefficients of `M`. -/
def DiscreteLFT.formalIO (M : DiscreteLFT ι S U Y R) : List ι → Matrix Y U R
  | [] => M.D
  | i :: rest => M.C * M.wordAFull (i :: rest) * M.B

theorem DiscreteLFT.formalIO_def (M : DiscreteLFT ι S U Y R) :
    M.formalIO = fun w ↦ match w with
      | [] => M.D
      | i :: rest => M.C * M.wordAFull (i :: rest) * M.B := by rfl

private lemma formalIO_cons (M : DiscreteLFT ι S U Y R) (i : ι) (rest : List ι) :
    M.formalIO (i :: rest) = M.C * M.wordAFull (i :: rest) * M.B := by
  rw [DiscreteLFT.formalIO_def]

@[simp] lemma DiscreteLFT.formalIO_nil (M : DiscreteLFT ι S U Y R) : M.formalIO [] = M.D := by rfl

@[simp]
lemma DiscreteLFT.formalIO_singleton (M : DiscreteLFT ι S U Y R) (i : ι) :
    M.formalIO [i] = M.blockC i * M.blockB i := by
  rw [formalIO_cons, DiscreteLFT.wordAFull_singleton, blockProjMat_def,
    ← Matrix.mul_assoc M.C (blockIn i), C_mul_blockIn, Matrix.mul_assoc, blockOut_mul_B]

/-- Hankel factorization of `formalIO` at any split `w₁ ++ m :: w₂`. -/
theorem DiscreteLFT.formalIO_append_cons (M : DiscreteLFT ι S U Y R) (w₁ : List ι) (m : ι)
    (w₂ : List ι) : M.formalIO (w₁ ++ m :: w₂) = M.obsWord m w₂ * M.reachWord w₁ m := by
  obtain ⟨h, t, hht⟩ := List.exists_cons_of_ne_nil (by simp : w₁ ++ m :: w₂ ≠ [])
  rw [hht, formalIO_cons, ← hht, M.wordAFull_append_cons w₁ m w₂,
    ← wordAFull_cons_mul_blockProjMat M m w₂, blockProjMat_def]
  calc
    M.C * (M.wordAFull (m :: w₂) * (blockIn m * blockOut m) * M.wordAFull (w₁ ++ [m])) * M.B
      = (M.C * M.wordAFull (m :: w₂) * blockIn m) *
          (blockOut m * M.wordAFull (w₁ ++ [m]) * M.B) := by simp only [Matrix.mul_assoc]
    _ = M.obsWord m w₂ * M.reachWord w₁ m := by
          rw [← DiscreteLFT.obsWord_def, ← DiscreteLFT.reachWord_def]

/-- Head factorization of `formalIO` on nonempty words. -/
theorem DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB (M : DiscreteLFT ι S U Y R) (i : ι)
    (w : List ι) : M.formalIO (i :: w) = M.obsWord i w * M.blockB i := by
  simpa using M.formalIO_append_cons [] i w

/-- Tail factorization of `formalIO` on nonempty words. -/
theorem DiscreteLFT.formalIO_concat_eq_blockC_mul_reachWord (M : DiscreteLFT ι S U Y R)
    (w : List ι) (j : ι) : M.formalIO (w ++ [j]) = M.blockC j * M.reachWord w j := by
  simpa using M.formalIO_append_cons w j []

end WordProducts

/-! ### 3. Reindexing and Kronecker right-tensor functoriality -/

section Functoriality

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}

/-- Reindexing of block state spaces along blockwise equivalences `e : ∀ i, S i ≃ S' i`. -/
def DiscreteLFT.reindex {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) : DiscreteLFT ι S' U Y R where
  A := M.A.reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e)
  B := M.B.reindex (Equiv.sigmaCongrRight e) (Equiv.refl U)
  C := M.C.reindex (Equiv.refl Y) (Equiv.sigmaCongrRight e)
  D := M.D

theorem DiscreteLFT.reindex_def {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) :
    M.reindex e =
      { A := M.A.reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e)
        B := M.B.reindex (Equiv.sigmaCongrRight e) (Equiv.refl U)
        C := M.C.reindex (Equiv.refl Y) (Equiv.sigmaCongrRight e)
        D := M.D } := by rfl

@[simp] lemma DiscreteLFT.reindex_A {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) :
    (M.reindex e).A = M.A.reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e) := by
  rw [DiscreteLFT.reindex_def]

@[simp] lemma DiscreteLFT.reindex_B {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) :
    (M.reindex e).B = M.B.reindex (Equiv.sigmaCongrRight e) (Equiv.refl U) := by
  rw [DiscreteLFT.reindex_def]

@[simp] lemma DiscreteLFT.reindex_C {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) :
    (M.reindex e).C = M.C.reindex (Equiv.refl Y) (Equiv.sigmaCongrRight e) := by
  rw [DiscreteLFT.reindex_def]

@[simp] lemma DiscreteLFT.reindex_D {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) : (M.reindex e).D = M.D := by rfl

@[simp] lemma DiscreteLFT.reindex_blockA {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) (i j : ι) :
    (M.reindex e).blockA i j = (M.blockA i j).reindex (e i) (e j) := by ext a b; rfl

@[simp] lemma DiscreteLFT.reindex_blockB {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) (j : ι) :
    (M.reindex e).blockB j = (M.blockB j).reindex (e j) (Equiv.refl U) := by ext a u; rfl

@[simp] lemma DiscreteLFT.reindex_blockC {S' : ι → Type u₆} (M : DiscreteLFT ι S U Y R)
    (e : ∀ i, S i ≃ S' i) (i : ι) :
    (M.reindex e).blockC i = (M.blockC i).reindex (Equiv.refl Y) (e i) := by ext y a; rfl

@[simp]
theorem DiscreteLFT.dim_reindex {S' : ι → Type u₆} [Fintype ι] [∀ i, Fintype (S i)]
    [∀ i, Fintype (S' i)] (M : DiscreteLFT ι S U Y R) (e : ∀ i, S i ≃ S' i) :
    (M.reindex e).dim = M.dim := by
  rw [DiscreteLFT.dim_def, DiscreteLFT.dim_def]
  exact (Fintype.card_congr (Equiv.sigmaCongrRight e)).symm

section ReindexWords

variable {S' : ι → Type u₆} [DecidableEq ι] [∀ k, DecidableEq (S k)] [∀ k, DecidableEq (S' k)]
variable [Fintype ι] [∀ k, Fintype (S k)] [∀ k, Fintype (S' k)] [Semiring R]

theorem DiscreteLFT.reachWord_reindex (M : DiscreteLFT ι S U Y R) (e : ∀ i, S i ≃ S' i)
    (w : List ι) (j : ι) :
    (M.reindex e).reachWord w j = (M.reachWord w j).reindex (e j) (Equiv.refl U) := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton w k ih =>
    rw [DiscreteLFT.reachWord_append_singleton, DiscreteLFT.reindex_blockA, ih k,
      DiscreteLFT.reachWord_append_singleton, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.reindex_apply]
    exact Matrix.submatrix_mul_equiv (M.blockA j k) (M.reachWord w k)
      (e j).symm (e k).symm (Equiv.refl U)

theorem DiscreteLFT.obsWord_reindex (M : DiscreteLFT ι S U Y R) (e : ∀ i, S i ≃ S' i)
    (i : ι) (w : List ι) :
    (M.reindex e).obsWord i w = (M.obsWord i w).reindex (Equiv.refl Y) (e i) := by
  induction w generalizing i with
  | nil => simp
  | cons k w ih =>
    rw [DiscreteLFT.obsWord_cons, ih k, DiscreteLFT.reindex_blockA, DiscreteLFT.obsWord_cons,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
    exact Matrix.submatrix_mul_equiv (M.obsWord k w) (M.blockA k i)
      (Equiv.refl Y) (e k).symm (e i).symm

@[simp]
theorem DiscreteLFT.formalIO_reindex (M : DiscreteLFT ι S U Y R) (e : ∀ i, S i ≃ S' i) :
    (M.reindex e).formalIO = M.formalIO := by
  funext w
  cases w with
  | nil => simp
  | cons i rest =>
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
      DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, M.obsWord_reindex e i rest,
      DiscreteLFT.reindex_blockB, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
    simp

end ReindexWords

/-- Right Kronecker lifting $M \otimes_r I_W$ replacing `S i`, `U`, `Y` with products by `W`. -/
def DiscreteLFT.kronRight (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    DiscreteLFT ι (fun i ↦ S i × W) (U × W) (Y × W) R where
  A := Matrix.of fun p q ↦
    (M.A ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) (⟨q.1, q.2.1⟩, q.2.2)
  B := Matrix.of fun p q ↦ (M.B ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) q
  C := Matrix.of fun p q ↦ (M.C ⊗ₖ (1 : Matrix W W R)) p (⟨q.1, q.2.1⟩, q.2.2)
  D := M.D ⊗ₖ (1 : Matrix W W R)

theorem DiscreteLFT.kronRight_def (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    M.kronRight W =
      { A := Matrix.of fun p q ↦
          (M.A ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) (⟨q.1, q.2.1⟩, q.2.2)
        B := Matrix.of fun p q ↦ (M.B ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) q
        C := Matrix.of fun p q ↦ (M.C ⊗ₖ (1 : Matrix W W R)) p (⟨q.1, q.2.1⟩, q.2.2)
        D := M.D ⊗ₖ (1 : Matrix W W R) } := by rfl

@[simp] lemma DiscreteLFT.kronRight_A (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    (M.kronRight W).A = Matrix.of fun p q ↦
      (M.A ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) (⟨q.1, q.2.1⟩, q.2.2) := by
  rw [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_B (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    (M.kronRight W).B =
      Matrix.of fun p q ↦ (M.B ⊗ₖ (1 : Matrix W W R)) (⟨p.1, p.2.1⟩, p.2.2) q := by
  rw [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_C (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    (M.kronRight W).C =
      Matrix.of fun p q ↦ (M.C ⊗ₖ (1 : Matrix W W R)) p (⟨q.1, q.2.1⟩, q.2.2) := by
  rw [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_D (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] :
    (M.kronRight W).D = M.D ⊗ₖ (1 : Matrix W W R) := by rw [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_blockA (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] (i j : ι) :
    (M.kronRight W).blockA i j = M.blockA i j ⊗ₖ (1 : Matrix W W R) := by
  ext ⟨a, w₁⟩ ⟨b, w₂⟩; simp [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_blockB (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] (j : ι) :
    (M.kronRight W).blockB j = M.blockB j ⊗ₖ (1 : Matrix W W R) := by
  ext ⟨a, w₁⟩ ⟨u, w₂⟩; simp [DiscreteLFT.kronRight_def]

@[simp] lemma DiscreteLFT.kronRight_blockC (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [DecidableEq W] [Zero R] [One R] [Mul R] (i : ι) :
    (M.kronRight W).blockC i = M.blockC i ⊗ₖ (1 : Matrix W W R) := by
  ext ⟨y, w₁⟩ ⟨a, w₂⟩; simp [DiscreteLFT.kronRight_def]

/-- Compatibility of right Kronecker lifting `(· ⊗ₖ 1)` with matrix multiplication. -/
theorem mul_kronecker_one {l m n W R : Type*} [Fintype m] [Fintype W] [DecidableEq W]
    [CommSemiring R] (F : Matrix l m R) (G : Matrix m n R) :
    (F * G) ⊗ₖ (1 : Matrix W W R) = (F ⊗ₖ (1 : Matrix W W R)) * (G ⊗ₖ (1 : Matrix W W R)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

section KronWords

variable [DecidableEq ι] [∀ k, DecidableEq (S k)] [Fintype ι] [∀ k, Fintype (S k)]
variable [CommSemiring R]

theorem DiscreteLFT.kronRight_reachWord (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [Fintype W] [DecidableEq W] (w : List ι) (j : ι) :
    (M.kronRight W).reachWord w j = M.reachWord w j ⊗ₖ (1 : Matrix W W R) := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton w k ih =>
    rw [DiscreteLFT.reachWord_append_singleton, DiscreteLFT.kronRight_blockA, ih k,
      DiscreteLFT.reachWord_append_singleton, mul_kronecker_one]

theorem DiscreteLFT.kronRight_obsWord (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [Fintype W] [DecidableEq W] (i : ι) (w : List ι) :
    (M.kronRight W).obsWord i w = M.obsWord i w ⊗ₖ (1 : Matrix W W R) := by
  induction w generalizing i with
  | nil => simp
  | cons k w ih =>
    rw [DiscreteLFT.obsWord_cons, ih k, DiscreteLFT.kronRight_blockA,
      DiscreteLFT.obsWord_cons, mul_kronecker_one]

@[simp]
theorem DiscreteLFT.kronRight_formalIO (M : DiscreteLFT ι S U Y R) (W : Type u₆)
    [Fintype W] [DecidableEq W] (w : List ι) :
    (M.kronRight W).formalIO w = M.formalIO w ⊗ₖ (1 : Matrix W W R) := by
  cases w with
  | nil => simp
  | cons i rest =>
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
      DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, M.kronRight_obsWord W i rest,
      DiscreteLFT.kronRight_blockB, mul_kronecker_one]

end KronWords

end Functoriality

end RobustControl
