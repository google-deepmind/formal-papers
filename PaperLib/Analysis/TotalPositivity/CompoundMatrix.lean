module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin

/-!
# Rectangular Compound Matrices, Sign Consistency, and Vector Sign Variation Definitions

Foundational carriers and predicates for rectangular multiplicative compound matrices,
(strict) $k$-sign consistency, Peña's signed anti-diagonal matrix $K_m$, discrete forward
differences $\Delta$, vector sign variation $S(u)$, and $k$-variation bounding matrices
$\mathrm{VB}_k$.

## Main declarations

* `Matrix.rectCompoundMatrix`: the $r$-th multiplicative compound matrix $X_{[r]}$ of a
  rectangular matrix $X : \mathrm{Matrix}\,\iota\,\kappa\,R$, indexed by order embeddings
  $(\mathrm{Fin}\,r \hookrightarrow_o \iota) \times (\mathrm{Fin}\,r \hookrightarrow_o \kappa)$.
* `Matrix.IsSignConsistent`, `Matrix.IsStrictlySignConsistent`: rectangular $k$-sign consistency
  ($\mathrm{SC}_k$) and strict $k$-sign consistency ($\mathrm{SSC}_k$), guarded by index
  nonemptiness (`k ≤ min m n` on `Fin m × Fin n`).
* `Matrix.signedAntidiag`: Peña's $m \times m$ signed anti-diagonal matrix $K_m$ with
  $(K_m)_{i, j} = (-1)^j$ on $i + j + 1 = m$ (`0`-indexed), satisfying $\det K_m = 1$ and
  $K_m^2 = (-1)^{m - 1} I_m$ for $m \ge 1$.
* `Matrix.forwardDiffMatrix`, `Matrix.rowForwardDiff`, `Matrix.vecForwardDiff`: discrete forward
  difference matrix $\Delta$ and row/vector forward difference operators.
* `Matrix.listSignChanges`, `Matrix.nonzeroEntries`, `Matrix.signVariation`: zero-stripped adjacent
  sign-change count $S(u) \in \mathbb{Z}$ with $S(0) = -1$.
* `Matrix.IsVariationBounding`: $k$-variation bounding predicate $\mathrm{VB}_k$
  ($\forall u,\, S(u) \le k \implies S(X u) \le k$).

## References

* Maya V. Marmary, Christian Grussler, *Tractable Downfall of Basis Pursuit in Structured Sparse
  Optimization*, arXiv:2503.19126 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Rectangular multiplicative compound matrices and (strict) sign consistency -/

section CompoundAndSignConsistency

variable {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ] [CommRing R]

/-- The $r$-th multiplicative compound matrix $X_{[r]}$ of a rectangular matrix
$X : \mathrm{Matrix}\,\iota\,\kappa\,R$, indexed by strictly increasing $r$-tuples
`I : Fin r ↪o ι` and `J : Fin r ↪o κ` with entries `det (X.submatrix I J)`. -/
def rectCompoundMatrix (r : ℕ) (X : Matrix ι κ R) :
    Matrix (Fin r ↪o ι) (Fin r ↪o κ) R :=
  Matrix.of fun I J ↦ (X.submatrix I J).det

/-- Definitional expansion of `Matrix.rectCompoundMatrix`. -/
theorem rectCompoundMatrix_def (r : ℕ) (X : Matrix ι κ R) :
    rectCompoundMatrix r X = Matrix.of fun (I : Fin r ↪o ι) (J : Fin r ↪o κ) ↦
      (X.submatrix I J).det := rfl

/-- Entrywise evaluation of `Matrix.rectCompoundMatrix`. -/
@[simp, grind =]
theorem rectCompoundMatrix_apply (r : ℕ) (X : Matrix ι κ R) (I : Fin r ↪o ι) (J : Fin r ↪o κ) :
    rectCompoundMatrix r X I J = (X.submatrix I J).det := rfl

/-- Transposing `X` transposes its $r$-th multiplicative compound matrix. -/
@[simp]
theorem rectCompoundMatrix_transpose (r : ℕ) (X : Matrix ι κ R) :
    rectCompoundMatrix r Xᵀ = (rectCompoundMatrix r X)ᵀ := by
  ext J I
  rw [rectCompoundMatrix_apply, transpose_apply, rectCompoundMatrix_apply,
    ← transpose_submatrix, det_transpose]

/-- At order $0$, `rectCompoundMatrix 0 X` has every entry equal to `1`. -/
theorem rectCompoundMatrix_zero_apply (X : Matrix ι κ R) (I : Fin 0 ↪o ι) (J : Fin 0 ↪o κ) :
    rectCompoundMatrix 0 X I J = 1 := by
  simp [rectCompoundMatrix_apply]

/-- `X` is **$k$-sign consistent** ($X \in \mathrm{SC}_k$) if there exist $k$-element chains in
$\iota$ and $\kappa$ (`k ≤ min m n` on `Fin m × Fin n`) and all $k \times k$ minors of $X$ are
either simultaneously $\ge 0$ or simultaneously $\le 0$. -/
def IsSignConsistent [Preorder R] (k : ℕ) (X : Matrix ι κ R) : Prop :=
  Nonempty (Fin k ↪o ι) ∧ Nonempty (Fin k ↪o κ) ∧
    ((∀ I J, 0 ≤ rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J ≤ 0))

theorem isSignConsistent_def [Preorder R] (k : ℕ) (X : Matrix ι κ R) :
    X.IsSignConsistent k ↔
      Nonempty (Fin k ↪o ι) ∧ Nonempty (Fin k ↪o κ) ∧
        ((∀ I J, 0 ≤ rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J ≤ 0)) :=
  Iff.rfl

/-- `X` is **strictly $k$-sign consistent** ($X \in \mathrm{SSC}_k$) if there exist $k$-element
chains in $\iota$ and $\kappa$ (`k ≤ min m n` on `Fin m × Fin n`) and all $k \times k$ minors of
$X$ are either simultaneously $> 0$ or simultaneously $< 0$. -/
def IsStrictlySignConsistent [Preorder R] (k : ℕ) (X : Matrix ι κ R) : Prop :=
  Nonempty (Fin k ↪o ι) ∧ Nonempty (Fin k ↪o κ) ∧
    ((∀ I J, 0 < rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J < 0))

theorem isStrictlySignConsistent_def [Preorder R] (k : ℕ) (X : Matrix ι κ R) :
    X.IsStrictlySignConsistent k ↔
      Nonempty (Fin k ↪o ι) ∧ Nonempty (Fin k ↪o κ) ∧
        ((∀ I J, 0 < rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J < 0)) :=
  Iff.rfl

/-- Strict $k$-sign consistency implies non-strict $k$-sign consistency. -/
theorem IsStrictlySignConsistent.isSignConsistent [Preorder R] {k : ℕ} {X : Matrix ι κ R}
    (h : X.IsStrictlySignConsistent k) : X.IsSignConsistent k := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with hpos | hneg
  · exact Or.inl fun I J ↦ (hpos I J).le
  · exact Or.inr fun I J ↦ (hneg I J).le

/-- Transposition preserves $k$-sign consistency. -/
@[simp, grind =]
theorem isSignConsistent_transpose_iff [Preorder R] (k : ℕ) (X : Matrix ι κ R) :
    Xᵀ.IsSignConsistent k ↔ X.IsSignConsistent k := by
  simp only [isSignConsistent_def, rectCompoundMatrix_transpose, transpose_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.imp (fun h I J ↦ h J I) (fun h I J ↦ h J I)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.imp (fun h J I ↦ h I J) (fun h J I ↦ h I J)⟩⟩

/-- Transposition preserves strict $k$-sign consistency. -/
@[simp, grind =]
theorem isStrictlySignConsistent_transpose_iff [Preorder R] (k : ℕ) (X : Matrix ι κ R) :
    Xᵀ.IsStrictlySignConsistent k ↔ X.IsStrictlySignConsistent k := by
  simp only [isStrictlySignConsistent_def, rectCompoundMatrix_transpose, transpose_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.imp (fun h I J ↦ h J I) (fun h I J ↦ h J I)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.imp (fun h J I ↦ h I J) (fun h J I ↦ h I J)⟩⟩

/-- Existence of an order embedding `Fin k ↪o Fin n` is equivalent to `k ≤ n`. -/
theorem nonempty_orderEmbedding_fin_iff {k n : ℕ} :
    Nonempty (Fin k ↪o Fin n) ↔ k ≤ n := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun hkn ↦ ⟨Fin.castLEOrderEmb hkn⟩⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- On `Fin m × Fin n` matrices, $k$-sign consistency implies `k ≤ min m n`. -/
theorem IsSignConsistent.le_min [Preorder R] {m n k : ℕ} {X : Matrix (Fin m) (Fin n) R}
    (h : X.IsSignConsistent k) : k ≤ min m n :=
  _root_.le_min (nonempty_orderEmbedding_fin_iff.mp h.1)
    (nonempty_orderEmbedding_fin_iff.mp h.2.1)

/-- On `Fin m × Fin n` matrices, strict $k$-sign consistency implies `k ≤ min m n`. -/
theorem IsStrictlySignConsistent.le_min [Preorder R] {m n k : ℕ} {X : Matrix (Fin m) (Fin n) R}
    (h : X.IsStrictlySignConsistent k) : k ≤ min m n :=
  h.isSignConsistent.le_min

/-- Unfolded characterization of `IsSignConsistent` on `Fin m × Fin n` when `k ≤ min m n`. -/
theorem isSignConsistent_fin_iff [Preorder R] {m n k : ℕ} (X : Matrix (Fin m) (Fin n) R)
    (hk : k ≤ min m n) :
    X.IsSignConsistent k ↔
      (∀ I J, 0 ≤ rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J ≤ 0) := by
  rw [isSignConsistent_def, nonempty_orderEmbedding_fin_iff, nonempty_orderEmbedding_fin_iff]
  simp [_root_.le_min_iff.mp hk]

/-- Unfolded characterization of `IsStrictlySignConsistent` on `Fin m × Fin n` when
`k ≤ min m n`. -/
theorem isStrictlySignConsistent_fin_iff [Preorder R] {m n k : ℕ} (X : Matrix (Fin m) (Fin n) R)
    (hk : k ≤ min m n) :
    X.IsStrictlySignConsistent k ↔
      (∀ I J, 0 < rectCompoundMatrix k X I J) ∨ (∀ I J, rectCompoundMatrix k X I J < 0) := by
  rw [isStrictlySignConsistent_def, nonempty_orderEmbedding_fin_iff,
    nonempty_orderEmbedding_fin_iff]
  simp [_root_.le_min_iff.mp hk]

end CompoundAndSignConsistency

/-! ### 2. Peña's signed anti-diagonal matrix `K_m` and discrete forward differences `Δ` -/

section AntidiagAndForwardDiff

/-- Peña's $m \times m$ signed anti-diagonal matrix $K_m$ with `0`-indexed entries
$(K_m)_{i, j} = (-1)^j$ if $i + j + 1 = m$ (corresponding to $1$-indexed $(-1)^{j - 1}$ on
$i + j = m + 1$) and $0$ otherwise. -/
def signedAntidiag (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if i.val + j.val + 1 = m then (-1 : R) ^ j.val else 0

theorem signedAntidiag_def (R : Type*) [Ring R] (m : ℕ) :
    signedAntidiag R m =
      Matrix.of fun (i j : Fin m) ↦ if i.val + j.val + 1 = m then (-1 : R) ^ j.val else 0 := rfl

@[simp, grind =]
theorem signedAntidiag_apply (R : Type*) [Ring R] (m : ℕ) (i j : Fin m) :
    signedAntidiag R m i j = if i.val + j.val + 1 = m then (-1 : R) ^ j.val else 0 := rfl

/-- Row `i` of `signedAntidiag R m` has a single nonzero entry `(-1) ^ i.rev.1` at column
`i.rev`. -/
theorem signedAntidiag_apply_eq_ite_rev (R : Type*) [Ring R] {m : ℕ} (i j : Fin m) :
    signedAntidiag R m i j = if j = i.rev then (-1 : R) ^ j.val else 0 := by
  rw [signedAntidiag_apply]
  have hiff : i.val + j.val + 1 = m ↔ j = i.rev := by
    rw [Fin.ext_iff, Fin.val_rev]; have := i.isLt; have := j.isLt; omega
  by_cases h : j = i.rev
  · subst h
    simp only [↓reduceIte, Fin.val_rev]
    have hi := i.isLt
    have hp : i.val + (m - (i.val + 1)) + 1 = m := by omega
    simp [hp]
  · have hp : ¬ (i.val + j.val + 1 = m) := mt hiff.mp h
    simp [hp, h]

/-- For $m \ge 1$, $(K_m)^2 = (-1)^{m - 1} I_m$. -/
theorem signedAntidiag_mul_self (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    signedAntidiag R m * signedAntidiag R m =
      (-1 : R) ^ (m - 1) • (1 : Matrix (Fin m) (Fin m) R) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · rw [signedAntidiag_apply_eq_ite_rev R i i.rev, signedAntidiag_apply_eq_ite_rev R i.rev j,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp only [↓reduceIte, Fin.rev_rev]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, mul_one, ← pow_add]
      congr 1; rw [Fin.val_rev]; have := j.isLt; omega
    · have hji : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hji]
  · intro k _ hk
    rw [signedAntidiag_apply_eq_ite_rev R i k]
    simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Transpose of `signedAntidiag R m` satisfies $(K_m)^\top = (-1)^{m - 1} K_m$ for $m \ge 1$. -/
theorem signedAntidiag_transpose (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (signedAntidiag R m)ᵀ = (-1 : R) ^ (m - 1) • signedAntidiag R m := by
  ext i j
  change signedAntidiag R m j i = (-1 : R) ^ (m - 1) * signedAntidiag R m i j
  rw [signedAntidiag_apply, signedAntidiag_apply]
  by_cases h : j.val + i.val + 1 = m
  · have h' : i.val + j.val + 1 = m := by omega
    simp only [h, h', ↓reduceIte, ← pow_add]
    have hsum : m - 1 + j.val = 2 * j.val + i.val := by omega
    rw [hsum, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h' : ¬ (i.val + j.val + 1 = m) := by omega
    simp [h, h']

/-- Every signed anti-diagonal matrix $K_m$ has determinant $+1$. -/
@[simp]
theorem det_signedAntidiag (R : Type*) [CommRing R] (m : ℕ) :
    (signedAntidiag R m).det = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [det_succ_row_zero, Finset.sum_eq_single (Fin.last k)]
    · have h0 : signedAntidiag R (k + 1) 0 (Fin.last k) = (-1 : R) ^ k := by
        rw [signedAntidiag_apply]; simp
      have hsub : (signedAntidiag R (k + 1)).submatrix Fin.succ (Fin.last k).succAbove =
          signedAntidiag R k := by
        ext a b
        simp only [submatrix_apply, Fin.succAbove_last, signedAntidiag_apply, Fin.val_succ,
          Fin.val_castSucc]
        by_cases hab : a.val + b.val + 1 = k
        · have hab' : a.val + 1 + b.val = k := by omega
          simp [hab, hab']
        · have hab' : a.val + 1 + b.val ≠ k := by omega
          simp [hab, hab']
      rw [h0, hsub, ih, Fin.val_last, mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · intro j _ hj
      have hval : j.val < k := lt_of_le_of_ne (Fin.le_last j) (Fin.val_injective.ne hj)
      have hne : j.val ≠ k := hval.ne
      rw [signedAntidiag_apply]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every signed anti-diagonal matrix $K_m$ is invertible over any commutative ring. -/
theorem isUnit_signedAntidiag (R : Type*) [CommRing R] (m : ℕ) :
    IsUnit (signedAntidiag R m) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)

/-- The $p \times (p + 1)$ forward-difference matrix $\Delta$ with $(\Delta)_{i, i} = -1$,
$(\Delta)_{i, i + 1} = 1$, and $0$ elsewhere. -/
def forwardDiffMatrix (R : Type*) [Ring R] (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) R :=
  Matrix.of fun i j ↦ if j = i.castSucc then -1 else if j = i.succ then 1 else 0

theorem forwardDiffMatrix_def (R : Type*) [Ring R] (p : ℕ) :
    forwardDiffMatrix R p =
      Matrix.of fun (i : Fin p) (j : Fin (p + 1)) ↦
        if j = i.castSucc then -1 else if j = i.succ then 1 else 0 := rfl

@[simp, grind =]
theorem forwardDiffMatrix_apply (R : Type*) [Ring R] (p : ℕ) (i : Fin p) (j : Fin (p + 1)) :
    forwardDiffMatrix R p i j =
      if j = i.castSucc then -1 else if j = i.succ then 1 else 0 := rfl

/-- Row forward difference $\Delta X \in R^{(n - 1) \times \kappa}$ of $X \in R^{n \times \kappa}$
with entries $(\Delta X)_{i, j} = X_{i + 1, j} - X_{i, j}$. -/
def rowForwardDiff {n : ℕ} {κ R : Type*} [Ring R] (X : Matrix (Fin n) κ R) :
    Matrix (Fin (n - 1)) κ R :=
  Matrix.of fun i j ↦ X ⟨i.val + 1, by omega⟩ j - X ⟨i.val, by omega⟩ j

theorem rowForwardDiff_def {n : ℕ} {κ R : Type*} [Ring R] (X : Matrix (Fin n) κ R) :
    rowForwardDiff X =
      Matrix.of fun (i : Fin (n - 1)) j ↦ X ⟨i.val + 1, by omega⟩ j - X ⟨i.val, by omega⟩ j := rfl

@[simp, grind =]
theorem rowForwardDiff_apply {n : ℕ} {κ R : Type*} [Ring R] (X : Matrix (Fin n) κ R)
    (i : Fin (n - 1)) (j : κ) :
    rowForwardDiff X i j = X ⟨i.val + 1, by omega⟩ j - X ⟨i.val, by omega⟩ j := rfl

/-- On $(p + 1) \times \kappa$ matrices, `rowForwardDiff X` coincides with left multiplication by
`forwardDiffMatrix R p`. -/
theorem rowForwardDiff_succ_eq_mul {p : ℕ} {κ R : Type*} [CommRing R]
    (X : Matrix (Fin (p + 1)) κ R) :
    rowForwardDiff X = forwardDiffMatrix R p * X := by
  ext (i : Fin p) j
  change X i.succ j - X i.castSucc j = ∑ k : Fin (p + 1), forwardDiffMatrix R p i k * X k j
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  rw [Finset.sum_eq_add i.castSucc i.succ hne]
  · simp only [forwardDiffMatrix_apply, ↓reduceIte, hne.symm, neg_one_mul, one_mul]
    ring
  · intro k _ hk
    rcases hk with ⟨hk1, hk2⟩
    simp [forwardDiffMatrix_apply, hk1, hk2]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Vector forward difference $\Delta a \in R^{n - 1}$ of $a \in R^n$ with entries
$(\Delta a)_i = a_{i + 1} - a_i$. -/
def vecForwardDiff {n : ℕ} {R : Type*} [Ring R] (a : Fin n → R) : Fin (n - 1) → R :=
  fun i ↦ a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩

theorem vecForwardDiff_def {n : ℕ} {R : Type*} [Ring R] (a : Fin n → R) :
    vecForwardDiff a = fun (i : Fin (n - 1)) ↦ a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ := rfl

@[simp, grind =]
theorem vecForwardDiff_apply {n : ℕ} {R : Type*} [Ring R] (a : Fin n → R) (i : Fin (n - 1)) :
    vecForwardDiff a i = a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ := rfl

/-- Compatibility between `rowForwardDiff` and matrix-vector multiplication:
$(\Delta X) u = \Delta (X u)$. -/
@[simp]
theorem rowForwardDiff_mulVec {n m : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin m) R) (u : Fin m → R) :
    (rowForwardDiff X) *ᵥ u = vecForwardDiff (X *ᵥ u) := by
  ext i
  simp only [mulVec, dotProduct, rowForwardDiff_apply, vecForwardDiff_apply, sub_mul,
    Finset.sum_sub_distrib]

end AntidiagAndForwardDiff

/-! ### 3. Vector sign variation `S(u)` and `k`-variation bounding `VB_k` -/

section SignVariation

/-- Counts adjacent opposite-sign transitions `a * b < 0` along a list `l : List R`. -/
def listSignChanges {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R] : List R → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + listSignChanges (b :: rest)

@[simp, grind =]
theorem listSignChanges_nil {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R] :
    listSignChanges ([] : List R) = 0 := rfl

@[simp, grind =]
theorem listSignChanges_singleton {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R]
    (a : R) : listSignChanges [a] = 0 := rfl

@[simp, grind =]
theorem listSignChanges_cons_cons {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R]
    (a b : R) (rest : List R) :
    listSignChanges (a :: b :: rest) =
      (if a * b < 0 then 1 else 0) + listSignChanges (b :: rest) := rfl

/-- The ordered list of nonzero entries of `u : Fin n → R`. -/
def nonzeroEntries {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (u : Fin n → R) : List R :=
  (List.ofFn u).filter (· ≠ 0)

theorem nonzeroEntries_def {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (u : Fin n → R) :
    nonzeroEntries u = (List.ofFn u).filter (· ≠ 0) := rfl

/-- Karlin's zero-stripped vector sign variation $S(u) \in \mathbb{Z}$: equals $-1$ when $u = 0$,
and otherwise counts adjacent opposite-sign pairs among the nonzero entries of $u$. -/
def signVariation {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableEq R]
    [DecidableLT R] (u : Fin n → R) : ℤ :=
  if u = 0 then -1 else (listSignChanges (nonzeroEntries u) : ℤ)

theorem signVariation_def {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableEq R]
    [DecidableLT R] (u : Fin n → R) :
    signVariation u = if u = 0 then -1 else (listSignChanges (nonzeroEntries u) : ℤ) := rfl

@[simp, grind =]
theorem signVariation_zero {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableEq R]
    [DecidableLT R] : signVariation (0 : Fin n → R) = -1 := by
  simp [signVariation]

theorem signVariation_of_ne_zero {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R]
    [DecidableEq R] [DecidableLT R] {u : Fin n → R} (hu : u ≠ 0) :
    signVariation u = (listSignChanges (nonzeroEntries u) : ℤ) := by
  simp [signVariation, hu]

theorem signVariation_nonneg_of_ne_zero {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R]
    [DecidableEq R] [DecidableLT R] {u : Fin n → R} (hu : u ≠ 0) :
    0 ≤ signVariation u := by
  rw [signVariation_of_ne_zero hu]; exact Nat.cast_nonneg _

@[simp]
theorem signVariation_eq_neg_one_iff {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R]
    [DecidableEq R] [DecidableLT R] {u : Fin n → R} :
    signVariation u = -1 ↔ u = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [signVariation_of_ne_zero hu, hu, iff_false]
    omega

theorem listSignChanges_le_length_pred {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R] :
    ∀ l : List R, listSignChanges l ≤ l.length - 1
  | [] => by simp
  | [_] => by simp
  | a :: b :: rest => by
    have ih := listSignChanges_le_length_pred (b :: rest)
    simp only [listSignChanges_cons_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- Universal upper bound $S(u) \le n - 1$ for every $u : \mathrm{Fin}\,n \to R$ (including
$u = 0$ and $n = 0$). -/
theorem signVariation_le_pred {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableEq R]
    [DecidableLT R] (u : Fin n → R) :
    signVariation u ≤ (n : ℤ) - 1 := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [signVariation_of_ne_zero hu]
    have hne : nonzeroEntries u ≠ [] := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
      intro hemp
      have hmem : u i ∈ nonzeroEntries u := by
        rw [nonzeroEntries_def, List.mem_filter]
        exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, by simpa using hi⟩
      rw [hemp] at hmem; cases hmem
    have hpos : 1 ≤ (nonzeroEntries u).length := List.length_pos_iff.mpr hne
    have hlen : (nonzeroEntries u).length ≤ n := by
      simpa [nonzeroEntries_def] using List.length_filter_le (· ≠ 0) (List.ofFn u)
    have hbound := listSignChanges_le_length_pred (nonzeroEntries u)
    omega

/-- A matrix $X \in R^{n \times m}$ is **$k$-variation bounding** ($X \in \mathrm{VB}_k$) if
$\forall u \in R^m$, $S(u) \le k \implies S(X u) \le k$. -/
def IsVariationBounding {n m : ℕ} {R : Type*} [CommRing R] [Preorder R] [DecidableEq R]
    [DecidableLT R] (k : ℕ) (X : Matrix (Fin n) (Fin m) R) : Prop :=
  ∀ u : Fin m → R, signVariation u ≤ (k : ℤ) → signVariation (X *ᵥ u) ≤ (k : ℤ)

theorem isVariationBounding_def {n m : ℕ} {R : Type*} [CommRing R] [Preorder R] [DecidableEq R]
    [DecidableLT R] (k : ℕ) (X : Matrix (Fin n) (Fin m) R) :
    X.IsVariationBounding k ↔
      ∀ u : Fin m → R, signVariation u ≤ (k : ℤ) → signVariation (X *ᵥ u) ≤ (k : ℤ) := Iff.rfl

end SignVariation

end Matrix
