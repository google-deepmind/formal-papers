module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Jordan-Kronecker Canonical Blocks, Block-Sum Pencils, and Invariants

Given a commutative ring or field `K`, this module develops the block-level canonical models,
simultaneous congruence equivalence, combinatorial invariants, and block matrix-vector /
kernel-splitting infrastructure for pairs of alternating bilinear forms `(A, B)`:

* **Elementary Jordan-Kronecker blocks (`LinearMap.BilinForm.SkewPencilBlock`)**: odd-dimensional
  Kronecker blocks of dimension `2m + 1` and even-dimensional finite or infinite skew-Jordan
  blocks of dimension `2(r + 1)`, with skew-symmetric zero-diagonal matrices `matA` and `matB`,
  explicit block-row formulas (`kronecker_mulVec_first`, `kronecker_mulVec_last`), and the
  auxiliary `jordanPairMatrix` normal form (`linearComb_jordanFinite_eq`,
  `linearComb_jordanInfty_eq`, `jordanPairMatrix_mulVec_upper`, `jordanPairMatrix_mulVec_lower`).
* **Canonical block-sum alternating pencils (`LinearMap.BilinForm.SkewPencilCarrier`,
  `LinearMap.BilinForm.canonicalPencilA`, `LinearMap.BilinForm.canonicalPencilB`)**: orthogonal
  block sums `∀ i : Fin blocks.length, Fin (blocks.get i).dim → K` over any commutative ring `K`,
  together with coordinatewise kernel splitting (`linearComb_canonicalPencil_add_eq_zero_iff`,
  `mem_ker_linearComb_canonicalPencil_iff`, `kerCanonicalPencilEquiv`).
* **Simultaneous congruence (`LinearMap.BilinForm.SkewPencilEquiv`) and combinatorial invariants
  (`LinearMap.BilinForm.JordanKroneckerInvariants`,
  `LinearMap.BilinForm.jordanKroneckerInvariantsOfBlocks`)**: kernel-dimension invariance and
  extraction of odd Kronecker block sizes and unlabeled projective Segre multisets.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `LinearMap.BilinForm.SkewPencilBlock`, `LinearMap.BilinForm.SkewPencilBlock.jordanPairMatrix`,
  `LinearMap.BilinForm.SkewPencilCarrier`, `LinearMap.BilinForm.canonicalPencilA`,
  `LinearMap.BilinForm.canonicalPencilB`, `LinearMap.BilinForm.isAlt_canonicalPencilA`,
  `LinearMap.BilinForm.isAlt_canonicalPencilB`, `LinearMap.BilinForm.kerCanonicalPencilEquiv`.
* `LinearMap.BilinForm.SkewPencilEquiv`, `LinearMap.BilinForm.JordanKroneckerInvariants`,
  `LinearMap.BilinForm.jordanKroneckerInvariantsOfBlocks`,
  `LinearMap.BilinForm.jordanSegre_eq_zero_iff`,
  `LinearMap.BilinForm.sum_kroneckerSizes_add_sum_jordanSegre`,
  `LinearMap.BilinForm.card_kroneckerSizes_eq_sum_ite`.

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open scoped Matrix

universe u

private lemma sum_fin_get_eq_map_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn]; congr 1; ext i; simp

/-! ### 1. Elementary Jordan-Kronecker blocks and skew-symmetric matrices -/

/-- Elementary canonical block specification for a pair of alternating bilinear forms over `K`:
an odd-dimensional Kronecker block of size `2m + 1`, an even-dimensional finite-eigenvalue
skew-Jordan block of size `2(r + 1)` at `μ ∈ K`, or an even-dimensional infinite-eigenvalue
skew-Jordan block of size `2(r + 1)`. -/
inductive SkewPencilBlock (K : Type u) : Type u
  /-- Odd-dimensional Kronecker block of dimension `2 * halfIndex + 1`. -/
  | kronecker (halfIndex : ℕ) : SkewPencilBlock K
  /-- Even-dimensional skew-Jordan block of size `2 * (orderMinusOne + 1)` at `eigenvalue`. -/
  | jordanFinite (orderMinusOne : ℕ) (eigenvalue : K) : SkewPencilBlock K
  /-- Even-dimensional skew-Jordan block of dimension `2 * (orderMinusOne + 1)` at infinity. -/
  | jordanInfty (orderMinusOne : ℕ) : SkewPencilBlock K

namespace SkewPencilBlock

section Basic

variable {K : Type u}

/-- Underlying vector-space dimension of an elementary Jordan-Kronecker block. -/
@[expose]
def dim : SkewPencilBlock K → ℕ
  | .kronecker m => 2 * m + 1
  | .jordanFinite r _ => 2 * (r + 1)
  | .jordanInfty r => 2 * (r + 1)

@[simp, grind =] theorem dim_kronecker (m : ℕ) :
    (kronecker m : SkewPencilBlock K).dim = 2 * m + 1 := by rfl

@[simp, grind =] theorem dim_jordanFinite (r : ℕ) (μ : K) :
    (jordanFinite r μ).dim = 2 * (r + 1) := by rfl

@[simp, grind =] theorem dim_jordanInfty (r : ℕ) :
    (jordanInfty r : SkewPencilBlock K).dim = 2 * (r + 1) := by rfl

/-- Every elementary Jordan-Kronecker block has strictly positive dimension. -/
@[simp] theorem dim_pos (b : SkewPencilBlock K) : 0 < b.dim := by cases b <;> simp

/-- Half-index parameter `m` of a Kronecker block `.kronecker m` (and `0` on Jordan blocks). -/
def halfIndex : SkewPencilBlock K → ℕ
  | .kronecker m => m
  | .jordanFinite _ _ => 0
  | .jordanInfty _ => 0

@[simp, grind =] theorem halfIndex_kronecker (m : ℕ) :
    (kronecker m : SkewPencilBlock K).halfIndex = m := by rfl

@[simp, grind =] theorem halfIndex_jordanFinite (r : ℕ) (μ : K) :
    (jordanFinite r μ).halfIndex = 0 := by rfl

@[simp, grind =] theorem halfIndex_jordanInfty (r : ℕ) :
    (jordanInfty r : SkewPencilBlock K).halfIndex = 0 := by rfl

/-- Predicate singling out odd-dimensional Kronecker blocks. -/
def IsKronecker : SkewPencilBlock K → Prop
  | .kronecker _ => True
  | .jordanFinite _ _ => False
  | .jordanInfty _ => False

@[simp] theorem isKronecker_kronecker (m : ℕ) :
    (kronecker m : SkewPencilBlock K).IsKronecker := by trivial

@[simp] theorem not_isKronecker_jordanFinite (r : ℕ) (μ : K) :
    ¬ (jordanFinite r μ).IsKronecker := by simp [IsKronecker]

@[simp] theorem not_isKronecker_jordanInfty (r : ℕ) :
    ¬ (jordanInfty r : SkewPencilBlock K).IsKronecker := by simp [IsKronecker]

theorem isKronecker_iff_exists (b : SkewPencilBlock K) :
    b.IsKronecker ↔ ∃ m : ℕ, b = .kronecker m := by cases b <;> simp

theorem dim_eq_two_mul_halfIndex_add_one {b : SkewPencilBlock K} (hb : b.IsKronecker) :
    b.dim = 2 * b.halfIndex + 1 := by cases b <;> simp_all

/-- Optional odd size `2m + 1` extracted from a Kronecker block (`none` on Jordan blocks). -/
def kroneckerSize? : SkewPencilBlock K → Option ℕ
  | .kronecker m => some (2 * m + 1)
  | .jordanFinite _ _ => none
  | .jordanInfty _ => none

@[simp, grind =] theorem kroneckerSize?_kronecker (m : ℕ) :
    (kronecker m : SkewPencilBlock K).kroneckerSize? = some (2 * m + 1) := by rfl

@[simp, grind =] theorem kroneckerSize?_jordanFinite (r : ℕ) (μ : K) :
    (jordanFinite r μ).kroneckerSize? = none := by rfl

@[simp, grind =] theorem kroneckerSize?_jordanInfty (r : ℕ) :
    (jordanInfty r : SkewPencilBlock K).kroneckerSize? = none := by rfl

/-- Optional projective point in `K ∪ {∞}` (`Option K`) attached to a Jordan block (`none` on
Kronecker blocks, `some (some μ)` on finite Jordan blocks, and `some none` at infinity). -/
def jordanPoint? : SkewPencilBlock K → Option (Option K)
  | .kronecker _ => none
  | .jordanFinite _ μ => some (some μ)
  | .jordanInfty _ => some none

@[simp, grind =] theorem jordanPoint?_kronecker (m : ℕ) :
    (kronecker m : SkewPencilBlock K).jordanPoint? = none := by rfl

@[simp, grind =] theorem jordanPoint?_jordanFinite (r : ℕ) (μ : K) :
    (jordanFinite r μ).jordanPoint? = some (some μ) := by rfl

@[simp, grind =] theorem jordanPoint?_jordanInfty (r : ℕ) :
    (jordanInfty r : SkewPencilBlock K).jordanPoint? = some none := by rfl

@[simp] theorem jordanPoint?_eq_none_iff (b : SkewPencilBlock K) :
    b.jordanPoint? = none ↔ b.IsKronecker := by cases b <;> simp

end Basic

section Matrices

variable {K : Type u} [CommRing K]

/-- First canonical skew-symmetric matrix `A` on `Fin b.dim` associated to a block `b`. -/
def matA : (b : SkewPencilBlock K) → Matrix (Fin b.dim) (Fin b.dim) K
  | .kronecker m => Matrix.of fun i j ↦
      if i.val < m ∧ j.val = m + 1 + i.val then 1
      else if j.val < m ∧ i.val = m + 1 + j.val then -1 else 0
  | .jordanFinite r μ => Matrix.of fun i j ↦
      if j.val = (r + 1) + i.val then μ
      else if j.val = (r + 1) + i.val + 1 then 1
      else if i.val = (r + 1) + j.val then -μ
      else if i.val = (r + 1) + j.val + 1 then -1 else 0
  | .jordanInfty r => Matrix.of fun i j ↦
      if j.val = (r + 1) + i.val then 1 else if i.val = (r + 1) + j.val then -1 else 0

/-- Second canonical skew-symmetric matrix `B` on `Fin b.dim` associated to a block `b`. -/
def matB : (b : SkewPencilBlock K) → Matrix (Fin b.dim) (Fin b.dim) K
  | .kronecker m => Matrix.of fun i j ↦
      if 0 < i.val ∧ i.val ≤ m ∧ j.val + 1 = m + 1 + i.val then 1
      else if 0 < j.val ∧ j.val ≤ m ∧ i.val + 1 = m + 1 + j.val then -1 else 0
  | .jordanFinite r _ => Matrix.of fun i j ↦
      if j.val = (r + 1) + i.val then 1 else if i.val = (r + 1) + j.val then -1 else 0
  | .jordanInfty r => Matrix.of fun i j ↦
      if j.val = (r + 1) + i.val + 1 then 1 else if i.val = (r + 1) + j.val + 1 then -1 else 0

/-- Every diagonal entry of `b.matA` vanishes. -/
@[simp] theorem matA_diag_zero (b : SkewPencilBlock K) (i : Fin b.dim) : b.matA i i = 0 := by
  cases b <;> simp only [matA, Matrix.of_apply] <;> split_ifs <;> first | (exfalso; omega) | rfl

/-- Every diagonal entry of `b.matB` vanishes. -/
@[simp] theorem matB_diag_zero (b : SkewPencilBlock K) (i : Fin b.dim) : b.matB i i = 0 := by
  cases b <;> simp only [matB, Matrix.of_apply] <;> split_ifs <;> first | (exfalso; omega) | rfl

/-- The matrix `b.matA` is skew-symmetric (`b.matAᵀ = -b.matA`). -/
@[simp] theorem transpose_matA (b : SkewPencilBlock K) : b.matAᵀ = -b.matA := by
  ext i j
  cases b <;> simp only [matA, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] <;>
    split_ifs <;> first | (exfalso; omega) | ring

/-- The matrix `b.matB` is skew-symmetric (`b.matBᵀ = -b.matB`). -/
@[simp] theorem transpose_matB (b : SkewPencilBlock K) : b.matBᵀ = -b.matB := by
  ext i j
  cases b <;> simp only [matB, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] <;>
    split_ifs <;> first | (exfalso; omega) | ring

theorem matA_swap (b : SkewPencilBlock K) (i j : Fin b.dim) : b.matA j i = -b.matA i j := by
  simpa using congrFun (congrFun b.transpose_matA i) j

theorem matB_swap (b : SkewPencilBlock K) (i j : Fin b.dim) : b.matB j i = -b.matB i j := by
  simpa using congrFun (congrFun b.transpose_matB i) j

private lemma finset_sum_pair {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (f : Fin n → K)
    (hz : ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → f j = 0) :
    ∑ j : Fin n, f j = f i₁ + f i₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
    Finset.sum_eq_zero fun j hj ↦ hz j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
      (Finset.ne_of_mem_erase hj), add_zero]

/-- Upper-half matrix-vector row formula (`0 ≤ k ≤ m`) for a Kronecker block linear
combination `μ • matA + λ • matB`. -/
theorem kronecker_mulVec_first {m : ℕ} (μ lam : K)
    (x : Fin (kronecker m : SkewPencilBlock K).dim → K) (k : ℕ) (hk : k ≤ m) :
    ((μ • (kronecker m : SkewPencilBlock K).matA +
        lam • (kronecker m : SkewPencilBlock K).matB) *ᵥ x)
      ⟨k, by simp; omega⟩ =
      (if h₁ : k < m then μ * x ⟨m + 1 + k, by simp; omega⟩ else 0) +
        (if _h₂ : 0 < k then lam * x ⟨m + k, by simp; omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    matA, matB, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h₁
    · rw [Finset.sum_eq_single ⟨m + 1 + k, by simp; omega⟩]
      · simp [h₁]
      · intro j _ hj; have : j.val ≠ m + 1 + k := fun h ↦ hj (Fin.ext h)
        split_ifs <;> first | (exfalso; omega) | simp
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | (exfalso; omega) | simp
  · split_ifs with h₂
    · rw [Finset.sum_eq_single ⟨m + k, by simp; omega⟩]
      · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
      · intro j _ hj; have : j.val ≠ m + k := fun h ↦ hj (Fin.ext h)
        split_ifs <;> first | (exfalso; omega) | simp
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> first | (exfalso; omega) | simp

/-- Lower-half matrix-vector row formula (`m + 1 + r`, `0 ≤ r < m`) for a Kronecker block
linear combination `μ • matA + λ • matB`. -/
theorem kronecker_mulVec_last {m : ℕ} (μ lam : K)
    (x : Fin (kronecker m : SkewPencilBlock K).dim → K) (r : ℕ) (hr : r < m) :
    ((μ • (kronecker m : SkewPencilBlock K).matA +
        lam • (kronecker m : SkewPencilBlock K).matB) *ᵥ x)
      ⟨m + 1 + r, by simp; omega⟩ =
      -(μ * x ⟨r, by simp; omega⟩ + lam * x ⟨r + 1, by simp; omega⟩) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    matA, matB, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have hA : ∑ j : Fin (kronecker m : SkewPencilBlock K).dim,
      μ * (if m + 1 + r < m ∧ j.val = m + 1 + (m + 1 + r) then (1 : K)
        else if j.val < m ∧ m + 1 + r = m + 1 + j.val then -1 else 0) * x j =
      -μ * x ⟨r, by simp; omega⟩ := by
    rw [Finset.sum_eq_single ⟨r, by simp; omega⟩]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j _ hj; have : j.val ≠ r := fun h ↦ hj (Fin.ext h)
      split_ifs <;> first | (exfalso; omega) | simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hB : ∑ j : Fin (kronecker m : SkewPencilBlock K).dim,
      lam * (if 0 < m + 1 + r ∧ m + 1 + r ≤ m ∧ j.val + 1 = m + 1 + (m + 1 + r) then (1 : K)
        else if 0 < j.val ∧ j.val ≤ m ∧ (m + 1 + r) + 1 = m + 1 + j.val then -1 else 0) * x j =
      -lam * x ⟨r + 1, by simp; omega⟩ := by
    rw [Finset.sum_eq_single ⟨r + 1, by simp; omega⟩]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j _ hj; have : j.val ≠ r + 1 := fun h ↦ hj (Fin.ext h)
      split_ifs <;> first | (exfalso; omega) | simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hA, hB]; ring

/-- Auxiliary `2(r + 1) × 2(r + 1)` skew-symmetric block matrix representing linear
combinations of skew-Jordan blocks. -/
def jordanPairMatrix (r : ℕ) (α β : K) :
    Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) K :=
  Matrix.of fun i j ↦
    if j.val = (r + 1) + i.val then α
    else if j.val = (r + 1) + i.val + 1 then β
    else if i.val = (r + 1) + j.val then -α
    else if i.val = (r + 1) + j.val + 1 then -β else 0

theorem jordanPairMatrix_def (r : ℕ) (α β : K) :
    jordanPairMatrix r α β = Matrix.of fun i j ↦
      if j.val = (r + 1) + i.val then α
      else if j.val = (r + 1) + i.val + 1 then β
      else if i.val = (r + 1) + j.val then -α
      else if i.val = (r + 1) + j.val + 1 then -β else 0 := by rfl

@[simp]
theorem jordanPairMatrix_apply (r : ℕ) (α β : K) (i j : Fin (2 * (r + 1))) :
    jordanPairMatrix r α β i j =
      if j.val = (r + 1) + i.val then α
      else if j.val = (r + 1) + i.val + 1 then β
      else if i.val = (r + 1) + j.val then -α
      else if i.val = (r + 1) + j.val + 1 then -β else 0 := by rfl

/-- Scalar linear combination `μ • matA + λ • matB` of a finite skew-Jordan block expressed as
`jordanPairMatrix`. -/
theorem linearComb_jordanFinite_eq (r : ℕ) (μ₀ μ lam : K) :
    μ • (jordanFinite r μ₀).matA + lam • (jordanFinite r μ₀).matB =
      jordanPairMatrix r (μ * μ₀ + lam) μ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matA, matB, Matrix.of_apply]
  dsimp only [dim] at i j
  rw [jordanPairMatrix_apply]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Scalar linear combination `μ • matA + λ • matB` of an infinite skew-Jordan block expressed as
`jordanPairMatrix`. -/
theorem linearComb_jordanInfty_eq (r : ℕ) (μ lam : K) :
    μ • (jordanInfty r : SkewPencilBlock K).matA +
        lam • (jordanInfty r : SkewPencilBlock K).matB =
      jordanPairMatrix r μ lam := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matA, matB, Matrix.of_apply]
  dsimp only [dim] at i j
  rw [jordanPairMatrix_apply]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Upper-half matrix-vector row formula (`0 ≤ a < r + 1`) for `jordanPairMatrix`. -/
theorem jordanPairMatrix_mulVec_upper {r : ℕ} (α β : K) (x : Fin (2 * (r + 1)) → K)
    (a : ℕ) (ha : a < r + 1) :
    (jordanPairMatrix r α β *ᵥ x) ⟨a, by omega⟩ = α * x ⟨(r + 1) + a, by omega⟩ +
      if h : a + 1 < r + 1 then β * x ⟨(r + 1) + a + 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, jordanPairMatrix_apply]
  split_ifs with h
  · rw [finset_sum_pair (i₁ := ⟨(r + 1) + a, by omega⟩)
      (i₂ := ⟨(r + 1) + a + 1, by omega⟩)
      (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j hj₁ hj₂
      have : j.val ≠ r + 1 + a := fun hv ↦ hj₁ (Fin.ext hv)
      have : j.val ≠ r + 1 + a + 1 := fun hv ↦ hj₂ (Fin.ext hv)
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [Finset.sum_eq_single ⟨(r + 1) + a, by omega⟩]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j _ hj; have : j.val ≠ r + 1 + a := fun hv ↦ hj (Fin.ext hv)
      split_ifs <;> first | (exfalso; omega) | simp
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Lower-half matrix-vector row formula (`(r + 1) + b`, `0 ≤ b < r + 1`) for
`jordanPairMatrix`. -/
theorem jordanPairMatrix_mulVec_lower {r : ℕ} (α β : K) (x : Fin (2 * (r + 1)) → K)
    (b : ℕ) (hb : b < r + 1) :
    (jordanPairMatrix r α β *ᵥ x) ⟨(r + 1) + b, by omega⟩ = -α * x ⟨b, by omega⟩ -
      if h : 0 < b then β * x ⟨b - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, jordanPairMatrix_apply]
  split_ifs with h
  · rw [finset_sum_pair (i₁ := ⟨b, by omega⟩) (i₂ := ⟨b - 1, by omega⟩)
      (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega)]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j hj₁ hj₂
      have : j.val ≠ b := fun hv ↦ hj₁ (Fin.ext hv)
      have : j.val ≠ b - 1 := fun hv ↦ hj₂ (Fin.ext hv)
      split_ifs <;> first | (exfalso; omega) | simp
  · rw [Finset.sum_eq_single ⟨b, by omega⟩]
    · dsimp only; split_ifs <;> first | (exfalso; omega) | ring
    · intro j _ hj; have : j.val ≠ b := fun hv ↦ hj (Fin.ext hv)
      split_ifs <;> first | (exfalso; omega) | simp
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm

end Matrices

end SkewPencilBlock

/-! ### 2. Block-sum carrier and canonical alternating bilinear forms -/

/-- Canonical finite-dimensional coordinate space realizing a list of Jordan-Kronecker blocks as
an orthogonal direct sum `∀ i : Fin blocks.length, Fin (blocks.get i).dim → K`. -/
abbrev SkewPencilCarrier (K : Type u) (blocks : List (SkewPencilBlock K)) : Type u :=
  ∀ i : Fin blocks.length, Fin (blocks.get i).dim → K

/-- Dimension of `SkewPencilCarrier K blocks` over a field `K` equals the sum of block
dimensions. -/
theorem finrank_skewPencilCarrier {K : Type u} [Field K] (blocks : List (SkewPencilBlock K)) :
    Module.finrank K (SkewPencilCarrier K blocks) = (blocks.map SkewPencilBlock.dim).sum := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin]
  exact sum_fin_get_eq_map_sum blocks SkewPencilBlock.dim

private def blockDiagBilinForm {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K))
    (M : ∀ i : Fin blocks.length, Matrix (Fin (blocks.get i).dim) (Fin (blocks.get i).dim) K) :
    BilinForm K (SkewPencilCarrier K blocks) :=
  ∑ i : Fin blocks.length, (Matrix.toBilin' (M i)).comp (LinearMap.proj i) (LinearMap.proj i)

private lemma dotProduct_mulVec_self_eq_zero_of_skew {K : Type u} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdiag : ∀ i : Fin n, M i i = 0) (hskew : Mᵀ = -M)
    (x : Fin n → K) : dotProduct x (M *ᵥ x) = 0 := by
  have hswap : ∀ i j : Fin n, M j i = -M i j := fun i j ↦ by
    simpa using congrFun (congrFun hskew i) j
  simp only [dotProduct, Matrix.mulVec]; simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let Sgt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hsplit : ∑ p : Fin n × Fin n, x p.1 * M p.1 p.2 * x p.2 =
      (∑ p ∈ Slt, x p.1 * M p.1 p.2 * x p.2) + ∑ p ∈ Sgt, x p.1 * M p.1 p.2 * x p.2 := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hp
    rw [le_antisymm hp.2 hp.1, hdiag, mul_zero, zero_mul]
  have hmap : ∑ p ∈ Sgt, x p.1 * M p.1 p.2 * x p.2 =
      ∑ p ∈ Slt, x p.2 * M p.2 p.1 * x p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [Sgt, Slt] using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa [Prod.mk.injEq, and_comm] using h)
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [Sgt, Slt] using hq, rfl⟩) fun _ _ ↦ rfl
  rw [hsplit, hmap, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [hswap p.1 p.2]; ring

/-- First canonical alternating bilinear form `A` on `SkewPencilCarrier K blocks`. -/
def canonicalPencilA {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    BilinForm K (SkewPencilCarrier K blocks) :=
  blockDiagBilinForm blocks (fun i ↦ (blocks.get i).matA)

theorem canonicalPencilA_def {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    canonicalPencilA blocks = ∑ i : Fin blocks.length,
      (Matrix.toBilin' (blocks.get i).matA).comp (LinearMap.proj i) (LinearMap.proj i) := by rfl

@[simp, grind =]
theorem canonicalPencilA_apply {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K))
    (u v : SkewPencilCarrier K blocks) :
    canonicalPencilA blocks u v =
      ∑ i : Fin blocks.length, dotProduct (u i) ((blocks.get i).matA *ᵥ v i) := by
  simp [canonicalPencilA, blockDiagBilinForm, LinearMap.sum_apply, Matrix.toBilin'_apply']

/-- Second canonical alternating bilinear form `B` on `SkewPencilCarrier K blocks`. -/
def canonicalPencilB {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    BilinForm K (SkewPencilCarrier K blocks) :=
  blockDiagBilinForm blocks (fun i ↦ (blocks.get i).matB)

theorem canonicalPencilB_def {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    canonicalPencilB blocks = ∑ i : Fin blocks.length,
      (Matrix.toBilin' (blocks.get i).matB).comp (LinearMap.proj i) (LinearMap.proj i) := by rfl

@[simp, grind =]
theorem canonicalPencilB_apply {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K))
    (u v : SkewPencilCarrier K blocks) :
    canonicalPencilB blocks u v =
      ∑ i : Fin blocks.length, dotProduct (u i) ((blocks.get i).matB *ᵥ v i) := by
  simp [canonicalPencilB, blockDiagBilinForm, LinearMap.sum_apply, Matrix.toBilin'_apply']

/-- The canonical form `canonicalPencilA blocks` is alternating over any commutative ring `K`. -/
theorem isAlt_canonicalPencilA {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    (canonicalPencilA blocks).IsAlt := fun u ↦ by
  rw [canonicalPencilA_apply]
  exact Finset.sum_eq_zero fun i _ ↦ dotProduct_mulVec_self_eq_zero_of_skew (blocks.get i).matA
    (blocks.get i).matA_diag_zero (blocks.get i).transpose_matA (u i)

/-- The canonical form `canonicalPencilB blocks` is alternating over any commutative ring `K`. -/
theorem isAlt_canonicalPencilB {K : Type u} [CommRing K] (blocks : List (SkewPencilBlock K)) :
    (canonicalPencilB blocks).IsAlt := fun u ↦ by
  rw [canonicalPencilB_apply]
  exact Finset.sum_eq_zero fun i _ ↦ dotProduct_mulVec_self_eq_zero_of_skew (blocks.get i).matB
    (blocks.get i).matB_diag_zero (blocks.get i).transpose_matB (u i)

/-- Blockwise matrix-vector characterization of `(μ₁ A + λ₁ B)(u) + (μ₂ A + λ₂ B)(w) = 0` on a
canonical block-sum pencil. -/
theorem linearComb_canonicalPencil_add_eq_zero_iff {K : Type u} [CommRing K]
    (blocks : List (SkewPencilBlock K)) (μ₁ lam₁ μ₂ lam₂ : K)
    (u w : SkewPencilCarrier K blocks) :
    (μ₁ • canonicalPencilA blocks + lam₁ • canonicalPencilB blocks) u +
        (μ₂ • canonicalPencilA blocks + lam₂ • canonicalPencilB blocks) w = 0 ↔
      ∀ i : Fin blocks.length,
        (μ₁ • (blocks.get i).matA + lam₁ • (blocks.get i).matB) *ᵥ u i +
          (μ₂ • (blocks.get i).matA + lam₂ • (blocks.get i).matB) *ᵥ w i = 0 := by
  let M₁ (i : Fin blocks.length) := μ₁ • (blocks.get i).matA + lam₁ • (blocks.get i).matB
  let M₂ (i : Fin blocks.length) := μ₂ • (blocks.get i).matA + lam₂ • (blocks.get i).matB
  have hterm : ∀ (i : Fin blocks.length) (x : Fin (blocks.get i).dim → K),
      μ₁ * dotProduct (u i) ((blocks.get i).matA *ᵥ x) +
        lam₁ * dotProduct (u i) ((blocks.get i).matB *ᵥ x) +
        (μ₂ * dotProduct (w i) ((blocks.get i).matA *ᵥ x) +
          lam₂ * dotProduct (w i) ((blocks.get i).matB *ᵥ x)) =
        -dotProduct (M₁ i *ᵥ u i + M₂ i *ᵥ w i) x := fun i x ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Pi.add_apply, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [M₁, M₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      (blocks.get i).matA_swap r s, (blocks.get i).matB_swap r s]; ring
  rw [LinearMap.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h v ↦ ?_⟩
  · ext r
    have hv := h (Pi.single i (Pi.single r 1))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, canonicalPencilA_apply,
      canonicalPencilB_apply, LinearMap.zero_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib] at hv
    rwa [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same,
      hterm i (Pi.single r 1), dotProduct_single_one, neg_eq_zero] at hv
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, canonicalPencilA_apply,
      canonicalPencilB_apply, LinearMap.zero_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hterm i (v i), h i, zero_dotProduct, neg_zero]

/-- Coordinatewise characterization of the kernel of
`μ • canonicalPencilA + λ • canonicalPencilB`. -/
theorem mem_ker_linearComb_canonicalPencil_iff {K : Type u} [CommRing K]
    (blocks : List (SkewPencilBlock K)) (μ lam : K) (u : SkewPencilCarrier K blocks) :
    u ∈ LinearMap.ker (μ • canonicalPencilA blocks + lam • canonicalPencilB blocks) ↔
      ∀ i : Fin blocks.length,
        (μ • (blocks.get i).matA + lam • (blocks.get i).matB) *ᵥ u i = 0 := by
  simpa using linearComb_canonicalPencil_add_eq_zero_iff blocks μ lam 0 0 u 0

/-- Decomposition of the kernel of `μ • canonicalPencilA + λ • canonicalPencilB` as the product
of the blockwise matrix kernels. -/
def kerCanonicalPencilEquiv {K : Type u} [CommRing K]
    (blocks : List (SkewPencilBlock K)) (μ lam : K) :
    LinearMap.ker (μ • canonicalPencilA blocks + lam • canonicalPencilB blocks) ≃ₗ[K]
      ∀ i : Fin blocks.length,
        LinearMap.ker ((μ • (blocks.get i).matA + lam • (blocks.get i).matB).mulVecLin) where
  toFun u i := ⟨u.val i,
    (mem_ker_linearComb_canonicalPencil_iff blocks μ lam u.val).mp u.property i⟩
  invFun w := ⟨fun i ↦ (w i).val,
    (mem_ker_linearComb_canonicalPencil_iff blocks μ lam _).mpr fun i ↦ (w i).property⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-! ### 3. Equivalence of pairs of bilinear forms (`SkewPencilEquiv`) -/

/-- Simultaneous linear equivalence `(V, A, B) ≃ (V', A', B')` between two pairs of bilinear
forms over a commutative semiring `K`. -/
@[ext]
structure SkewPencilEquiv {K : Type*} {V : Type*} {V' : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid V'] [Module K V']
    (A B : BilinForm K V) (A' B' : BilinForm K V') where
  /-- Underlying `K`-linear equivalence `V ≃ₗ[K] V'`. -/
  toLinearEquiv : V ≃ₗ[K] V'
  /-- Preservation of the first bilinear form. -/
  map_first' : ∀ x y : V, A' (toLinearEquiv x) (toLinearEquiv y) = A x y
  /-- Preservation of the second bilinear form. -/
  map_second' : ∀ x y : V, B' (toLinearEquiv x) (toLinearEquiv y) = B x y

namespace SkewPencilEquiv

section Semiring

variable {K V V' V'' : Type*} [CommSemiring K]
  [AddCommMonoid V] [Module K V] [AddCommMonoid V'] [Module K V']
  [AddCommMonoid V''] [Module K V'']
  {A B : BilinForm K V} {A' B' : BilinForm K V'} {A'' B'' : BilinForm K V''}

/-- Coercion of a `SkewPencilEquiv` to its underlying function `V → V'`. -/
instance instCoeFunSkewPencilEquiv :
    CoeFun (SkewPencilEquiv A B A' B') (fun _ ↦ V → V') where
  coe e := e.toLinearEquiv

@[simp] theorem coe_toLinearEquiv (e : SkewPencilEquiv A B A' B') (x : V) :
    e.toLinearEquiv x = e x := by rfl

@[simp, grind =] theorem map_first (e : SkewPencilEquiv A B A' B') (x y : V) :
    A' (e x) (e y) = A x y := e.map_first' x y

@[simp, grind =] theorem map_second (e : SkewPencilEquiv A B A' B') (x y : V) :
    B' (e x) (e y) = B x y := e.map_second' x y

/-- Identity simultaneous equivalence on `(V, A, B)`. -/
def refl (A B : BilinForm K V) : SkewPencilEquiv A B A B where
  toLinearEquiv := LinearEquiv.refl K V
  map_first' _ _ := rfl
  map_second' _ _ := rfl

@[simp, grind =] theorem refl_apply (A B : BilinForm K V) (x : V) : refl A B x = x := by rfl

/-- Inverse simultaneous equivalence `(V', A', B') ≃ (V, A, B)`. -/
def symm (e : SkewPencilEquiv A B A' B') : SkewPencilEquiv A' B' A B where
  toLinearEquiv := e.toLinearEquiv.symm
  map_first' x y := by
    simpa using (e.map_first (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)).symm
  map_second' x y := by
    simpa using (e.map_second (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)).symm

@[simp, grind =] theorem symm_apply_apply (e : SkewPencilEquiv A B A' B') (x : V) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : SkewPencilEquiv A B A' B') (x : V') :
    e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x

/-- Composition of simultaneous equivalences of bilinear form pencils. -/
def trans (e₁ : SkewPencilEquiv A B A' B') (e₂ : SkewPencilEquiv A' B' A'' B'') :
    SkewPencilEquiv A B A'' B'' where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_first' x y := by simp
  map_second' x y := by simp

@[simp, grind =] theorem trans_apply (e₁ : SkewPencilEquiv A B A' B')
    (e₂ : SkewPencilEquiv A' B' A'' B'') (x : V) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl

theorem map_linearComb (e : SkewPencilEquiv A B A' B') (μ lam : K) (x y : V) :
    (μ • A' + lam • B') (e x) (e y) = (μ • A + lam • B) x y := by simp

theorem mem_ker_linearComb_iff (e : SkewPencilEquiv A B A' B') (μ lam : K) (x : V) :
    e x ∈ LinearMap.ker (μ • A' + lam • B') ↔ x ∈ LinearMap.ker (μ • A + lam • B) := by
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  refine ⟨fun hx y ↦ ?_, fun hx y' ↦ ?_⟩
  · rw [← e.map_linearComb μ lam x y]; exact hx (e y)
  · rw [← e.apply_symm_apply y', e.map_linearComb μ lam x (e.symm y')]; exact hx (e.symm y')

/-- Induced `K`-linear equivalence between the kernels of `μ • A + λ • B` and
`μ • A' + λ • B'`. -/
def kerLinearCombEquiv (e : SkewPencilEquiv A B A' B') (μ lam : K) :
    LinearMap.ker (μ • A + lam • B) ≃ₗ[K] LinearMap.ker (μ • A' + lam • B') where
  toFun x := ⟨e x.val, (e.mem_ker_linearComb_iff μ lam x.val).mpr x.property⟩
  invFun y := ⟨e.symm y.val,
    (e.mem_ker_linearComb_iff μ lam (e.symm y.val)).mp (by simp [y.property])⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; exact map_add e.toLinearEquiv x.val y.val
  map_smul' c x := by ext; exact map_smul e.toLinearEquiv c x.val

end Semiring

/-- Simultaneous equivalence preserves the kernel dimension of every scalar linear combination
`μ • A + λ • B` over a field `K`. -/
theorem finrank_ker_linearComb_eq {K V V' : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    {A B : BilinForm K V} {A' B' : BilinForm K V'}
    (e : SkewPencilEquiv A B A' B') (μ lam : K) :
    Module.finrank K (LinearMap.ker (μ • A + lam • B)) =
      Module.finrank K (LinearMap.ker (μ • A' + lam • B')) :=
  (e.kerLinearCombEquiv μ lam).finrank_eq

end SkewPencilEquiv

/-! ### 4. Combinatorial invariants (`JordanKroneckerInvariants`) -/

/-- Combinatorial Jordan-Kronecker invariant profile consisting of the multiset of odd Kronecker
block dimensions and the multiset of unlabeled Segre multisets of even Jordan block dimensions
grouped by projective eigenvalue. -/
@[ext]
structure JordanKroneckerInvariants : Type where
  /-- Multiset of odd Kronecker block sizes `2m + 1`. -/
  kroneckerSizes : Multiset ℕ
  /-- Multiset of Jordan block-size multisets grouped by projective eigenvalue in `K ∪ {∞}`. -/
  jordanSegre : Multiset (Multiset ℕ)

/-- Extract the combinatorial Jordan-Kronecker invariants from a list of elementary blocks. -/
noncomputable def jordanKroneckerInvariantsOfBlocks {K : Type u}
    (blocks : List (SkewPencilBlock K)) : JordanKroneckerInvariants where
  kroneckerSizes := Multiset.ofList (blocks.filterMap SkewPencilBlock.kroneckerSize?)
  jordanSegre := by
    classical
    exact ((blocks.filterMap SkewPencilBlock.jordanPoint?).toFinset.val).map fun pt ↦
      Multiset.ofList
        ((blocks.filter fun b ↦ decide (b.jordanPoint? = some pt)).map SkewPencilBlock.dim)

@[simp, grind =]
theorem jordanKroneckerInvariantsOfBlocks_kroneckerSizes {K : Type u}
    (blocks : List (SkewPencilBlock K)) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes =
      Multiset.ofList (blocks.filterMap SkewPencilBlock.kroneckerSize?) := by rfl

theorem mem_kroneckerSizes_odd {K : Type u} {blocks : List (SkewPencilBlock K)} {k : ℕ}
    (hk : k ∈ (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes) :
    k = 2 * (k / 2) + 1 := by
  simp only [jordanKroneckerInvariantsOfBlocks_kroneckerSizes, Multiset.mem_coe,
    List.mem_filterMap] at hk
  rcases hk with ⟨b, _, hb⟩; cases b <;> simp at hb; omega

/-- The Jordan-Segre multiset vanishes if and only if every block in `blocks` is Kronecker. -/
theorem jordanSegre_eq_zero_iff {K : Type u} (blocks : List (SkewPencilBlock K)) :
    (jordanKroneckerInvariantsOfBlocks blocks).jordanSegre = 0 ↔
      ∀ b ∈ blocks, b.IsKronecker := by
  classical
  change (((blocks.filterMap SkewPencilBlock.jordanPoint?).toFinset.val).map _ = 0) ↔ _
  simp only [Multiset.map_eq_zero, Finset.val_eq_zero, List.toFinset_eq_empty_iff,
    List.filterMap_eq_nil_iff, SkewPencilBlock.jordanPoint?_eq_none_iff]

private lemma sum_filter_kronecker_add_sum_jordanPoints {K : Type u} [DecidableEq K]
    (pts : Finset (Option K)) (blocks : List (SkewPencilBlock K))
    (hpts : ∀ b ∈ blocks, ∀ pt : Option K, b.jordanPoint? = some pt → pt ∈ pts) :
    (blocks.filterMap SkewPencilBlock.kroneckerSize?).sum +
        ∑ pt ∈ pts,
          ((blocks.filter fun b ↦ decide (b.jordanPoint? = some pt)).map
            SkewPencilBlock.dim).sum =
      (blocks.map SkewPencilBlock.dim).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have ih' := ih fun b' hb' pt hpt ↦ hpts b' (List.mem_cons_of_mem b hb') pt hpt
    have hJ (pt : Option K) (hmem : pt ∈ pts) (hbpt : b.jordanPoint? = some pt)
        (hkr : b.kroneckerSize? = none) :
        (List.filterMap SkewPencilBlock.kroneckerSize? (b :: bs)).sum +
          ∑ x ∈ pts, ((List.filter (fun c ↦ decide (c.jordanPoint? = some x)) (b :: bs)).map
            SkewPencilBlock.dim).sum = (List.map SkewPencilBlock.dim (b :: bs)).sum := by
      rw [← Finset.add_sum_erase pts _ hmem] at ih' ⊢
      have hother : ∑ x ∈ pts.erase pt,
          ((List.filter (fun c ↦ decide (c.jordanPoint? = some x)) (b :: bs)).map
            SkewPencilBlock.dim).sum =
          ∑ x ∈ pts.erase pt, ((List.filter (fun c ↦ decide (c.jordanPoint? = some x)) bs).map
            SkewPencilBlock.dim).sum :=
        Finset.sum_congr rfl fun x hx ↦ by simp [hbpt, (Finset.ne_of_mem_erase hx).symm]
      have hhead : ((List.filter (fun c ↦ decide (c.jordanPoint? = some pt)) (b :: bs)).map
          SkewPencilBlock.dim).sum = b.dim +
          ((List.filter (fun c ↦ decide (c.jordanPoint? = some pt)) bs).map
            SkewPencilBlock.dim).sum := by simp [hbpt]
      simp only [List.filterMap_cons, hkr, hother, hhead, List.map_cons, List.sum_cons]; omega
    cases b with
    | kronecker m =>
      have hsum : ∑ pt ∈ pts, ((List.filter (fun c ↦ decide (c.jordanPoint? = some pt))
          (.kronecker m :: bs)).map SkewPencilBlock.dim).sum =
          ∑ pt ∈ pts, ((List.filter (fun c ↦ decide (c.jordanPoint? = some pt)) bs).map
            SkewPencilBlock.dim).sum := Finset.sum_congr rfl fun pt _ ↦ by simp
      simp only [List.filterMap_cons, SkewPencilBlock.kroneckerSize?_kronecker, List.sum_cons,
        List.map_cons, SkewPencilBlock.dim_kronecker, hsum]; omega
    | jordanFinite r μ => exact hJ (some μ) (hpts _ List.mem_cons_self _ rfl) rfl rfl
    | jordanInfty r => exact hJ none (hpts _ List.mem_cons_self _ rfl) rfl rfl

/-- The sum of all Kronecker block sizes plus the flattened sum of all Jordan-Segre block sizes
equals the total dimension `(blocks.map SkewPencilBlock.dim).sum`. -/
theorem sum_kroneckerSizes_add_sum_jordanSegre {K : Type u}
    (blocks : List (SkewPencilBlock K)) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.sum +
        ((jordanKroneckerInvariantsOfBlocks blocks).jordanSegre.bind _root_.id).sum =
      (blocks.map SkewPencilBlock.dim).sum := by
  classical
  rw [jordanKroneckerInvariantsOfBlocks_kroneckerSizes, Multiset.sum_coe, Multiset.sum_bind]
  change (blocks.filterMap SkewPencilBlock.kroneckerSize?).sum +
    ((((blocks.filterMap SkewPencilBlock.jordanPoint?).toFinset.val).map fun pt ↦
      Multiset.ofList
        ((blocks.filter fun b ↦ decide (b.jordanPoint? = some pt)).map
          SkewPencilBlock.dim)).map (fun m : Multiset ℕ ↦ m.sum)).sum = _
  rw [Multiset.map_map]; dsimp only [Function.comp_def]; simp only [Multiset.sum_coe]
  exact sum_filter_kronecker_add_sum_jordanPoints
    (blocks.filterMap SkewPencilBlock.jordanPoint?).toFinset blocks fun b hb pt hpt ↦
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨b, hb, hpt⟩)

/-- Combinatorial invariants of `k` identical Kronecker blocks of half-index `m`. -/
@[simp]
theorem jordanKroneckerInvariantsOfBlocks_replicate_kronecker {K : Type u} (k m : ℕ) :
    jordanKroneckerInvariantsOfBlocks (List.replicate k (.kronecker m : SkewPencilBlock K)) =
      ⟨Multiset.replicate k (2 * m + 1), 0⟩ := by
  ext1
  · simp [jordanKroneckerInvariantsOfBlocks_kroneckerSizes, Multiset.coe_replicate]
  · rw [jordanSegre_eq_zero_iff]
    intro b hb; rw [List.eq_of_mem_replicate hb]; exact SkewPencilBlock.isKronecker_kronecker m

/-- The number of Kronecker blocks in `blocks` equals the sum of the indicator of
`IsKronecker` over `Fin blocks.length`. -/
theorem card_kroneckerSizes_eq_sum_ite {K : Type u} (blocks : List (SkewPencilBlock K)) :
    (jordanKroneckerInvariantsOfBlocks blocks).kroneckerSizes.card =
      ∑ i : Fin blocks.length,
        @ite ℕ (blocks.get i).IsKronecker (Classical.propDecidable _) 1 0 := by
  rw [jordanKroneckerInvariantsOfBlocks_kroneckerSizes, Multiset.coe_card,
    sum_fin_get_eq_map_sum blocks
      (fun b ↦ @ite ℕ b.IsKronecker (Classical.propDecidable _) 1 0)]
  induction blocks with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih, Nat.add_comm]

end LinearMap.BilinForm
