module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Matrix.Order

/-!
# Support-Bipartition Irreducibility and Diagonal Eigenmatrix Reduction

This module builds on the canonical finite-matrix predicate `Matrix.IsBlockIrreducible` from
`PaperLib.LinearAlgebra.Matrix.MMatrix`, establishing its set-bipartition characterization, its
graph-theoretic equivalence with connectivity of the undirected off-diagonal support graph
(`Matrix.offDiagSupportGraph`), and the reduction of the diagonal eigenmatrix equation
`X ^ 2 = Matrix.diagonal d * X` for standardized symmetric real matrices:

1. **Set-bipartition characterization and invariance**: `Matrix.IsBlockIrreducible M` on a finite
   index type is equivalent to `Nonempty n` together with the nonexistence of a partition of `n`
   into two nonempty disjoint subsets `A, B` with `A ∪ B = Set.univ` and `M i j = 0` on `A × B`
   (`Matrix.isBlockIrreducible_iff_nonempty_and_not_exists_partition`,
   `Matrix.isBlockIrreducible_iff_not_exists_partition`). Unlike `Matrix.IsIrreducible`, which
   requires entrywise nonnegativity `0 ≤ M i j`, `Matrix.IsBlockIrreducible` applies to signed and
   arbitrary entries and is preserved by transposition, permutation/equivalence reindexing, and
   negation.
2. **Constancy transfer and off-diagonal support connectivity**: block-irreducibility transfers
   local constancy across nonzero entries (`Matrix.IsBlockIrreducible.eq_of_forall_ne_zero_imp`).
   For symmetric finite matrices, `Matrix.IsBlockIrreducible` is equivalent to `Bool`-valued
   constancy transfer on nonempty index types
   (`Matrix.IsSymm.isBlockIrreducible_iff_forall_bool_const`) and to connectivity (or
   preconnectivity on nonempty index types) of `Matrix.offDiagSupportGraph`.
3. **Diagonal eigenmatrix reduction**: when a symmetric matrix `X` satisfies
   `X ^ 2 = Matrix.diagonal d * X`, `X` commutes with `Matrix.diagonal d` and (under left
   cancellation of nonzero elements) `d` is constant across nonzero entries of `X`. For a
   standardized symmetric real matrix (`X i i = 1`), `d i = ∑ j, (X i j) ^ 2 ≥ 1`,
   `Matrix.diagonal d - X` is positive semidefinite, and under `X.IsBlockIrreducible`, `d` is a
   constant `γ ≥ 1` with `Matrix.diagonal d = γ • 1`.
4. **Concrete examples and sharpness**: explicit `Fin 2` and `Fin 3` correlation matrices
   demonstrating block-irreducibility with signed entries and sharpness of block-irreducibility
   in diagonal eigenmatrix constancy.

## Main declarations

* `Matrix.isBlockIrreducible_iff_nonempty_and_not_exists_partition`,
  `Matrix.isBlockIrreducible_iff_not_exists_partition`: set-bipartition characterizations of
  `Matrix.IsBlockIrreducible`.
* `Matrix.IsBlockIrreducible.transpose`, `Matrix.IsBlockIrreducible.submatrix_equiv`,
  `Matrix.isBlockIrreducible_reindex_iff`, `Matrix.isBlockIrreducible_of_subsingleton`,
  `Matrix.IsBlockIrreducible.neg`, `Matrix.not_isBlockIrreducible_diagonal`: invariance and
  diagonal reducibility lemmas.
* `Matrix.IsBlockIrreducible.eq_of_forall_ne_zero_imp`,
  `Matrix.IsSymm.isBlockIrreducible_iff_forall_bool_const`: constancy transfer principles.
* `Matrix.offDiagSupportGraph`, `Matrix.offDiagSupportGraph_def`,
  `Matrix.offDiagSupportGraph_adj`, `Matrix.IsSymm.offDiagSupportGraph_adj`,
  `Matrix.isBlockIrreducible_iff_preconnected_offDiagSupportGraph`,
  `Matrix.isBlockIrreducible_iff_connected_offDiagSupportGraph`: off-diagonal support graph and
  connectivity characterizations.
* `Matrix.IsSymm.mul_diagonal_eq_diagonal_mul_of_sq_eq`,
  `Matrix.IsSymm.diag_eq_sum_sq_of_sq_eq_diagonal_mul`,
  `Matrix.IsSymm.one_le_diag_of_sq_eq_diagonal_mul`,
  `Matrix.IsSymm.eq_of_ne_zero_of_sq_eq_diagonal_mul`,
  `Matrix.IsBlockIrreducible.exists_eq_const_of_sq_eq_diagonal_mul`,
  `Matrix.IsSymm.posSemidef_diagonal_sub_of_sq_eq_diagonal_mul`: diagonal eigenmatrix reduction and
  Loewner dominance `Matrix.diagonal d - X ≥ 0`.
* `Matrix.isBlockIrreducible_signedRankOne_finThree`,
  `Matrix.not_isBlockIrreducible_one_finTwo`,
  `Matrix.not_isBlockIrreducible_blockDiagOne_allOnes_finThree`,
  `Matrix.exists_reducible_mem_elliptope_sq_eq_nonconst_diagonal_finThree`: concrete `Fin 2` and
  `Fin 3` examples.

## References

* Pedro Felzenszwalb, Caroline Klivans, Alice Paul, *Iterated Linear Optimization*,
  arXiv:2012.02213 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Set-bipartition characterization and basic invariance -/

section BasicInvariance

/-- A finite square matrix `M : Matrix n n R` is block-irreducible if and only if `n` is nonempty
and cannot be partitioned into two nonempty disjoint subsets `A` and `B` with `A ∪ B = Set.univ`
such that `M i j = 0` whenever `i ∈ A` and `j ∈ B`. -/
theorem isBlockIrreducible_iff_nonempty_and_not_exists_partition {n R : Type*} [Fintype n]
    [Zero R] {M : Matrix n n R} :
    M.IsBlockIrreducible ↔
      Nonempty n ∧ ¬ ∃ A B : Set n, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        A ∪ B = Set.univ ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  classical
  rw [isBlockIrreducible_iff, isBlockReducible_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨s, hs, hs_ne, hzero⟩
    obtain ⟨x, hx⟩ : ∃ x : n, x ∉ s := by
      by_contra hall
      push Not at hall
      exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨{i : n | i ∉ s}, (s : Set n), ⟨x, hx⟩, hs, ?_, ?_, fun i hi j hj ↦ hzero i hi j hj⟩
    · exact Set.disjoint_left.mpr fun i hiA hiB ↦ hiA hiB
    · ext i
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_univ, iff_true]
      exact (em (i ∈ s)).symm
  · rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hzero⟩
    let s : Finset n := Finset.univ.filter fun x ↦ x ∈ B
    have hs : s.Nonempty := ⟨b, by simp [s, hb]⟩
    have hs_ne : s ≠ Finset.univ := fun huniv ↦ by
      have haB : a ∈ B := by
        have haS : a ∈ s := huniv ▸ Finset.mem_univ a
        simpa [s] using haS
      exact Set.disjoint_left.mp hdisj ha haB
    refine ⟨s, hs, hs_ne, fun i hi j hj ↦ ?_⟩
    have hiB : i ∉ B := by simpa [s] using hi
    have hiA : i ∈ A := by
      rcases (Set.ext_iff.mp hunion i).mpr trivial with hA | hB
      · exact hA
      · exact (hiB hB).elim
    have hjB : j ∈ B := by simpa [s] using hj
    exact hzero i hiA j hjB

/-- On a nonempty finite index type `n`, `M : Matrix n n R` is block-irreducible if and only if
`n` cannot be partitioned into two nonempty disjoint subsets `A` and `B` with `A ∪ B = Set.univ`
such that `M i j = 0` whenever `i ∈ A` and `j ∈ B`. -/
theorem isBlockIrreducible_iff_not_exists_partition {n R : Type*} [Fintype n] [Nonempty n]
    [Zero R] {M : Matrix n n R} :
    M.IsBlockIrreducible ↔
      ¬ ∃ A B : Set n, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = 0 := by
  rw [isBlockIrreducible_iff_nonempty_and_not_exists_partition]
  exact and_iff_right ‹Nonempty n›

/-- Block-irreducibility is preserved under matrix transposition. -/
theorem IsBlockIrreducible.transpose {n R : Type*} [Fintype n] [Zero R] {M : Matrix n n R}
    (hM : M.IsBlockIrreducible) : Mᵀ.IsBlockIrreducible :=
  isBlockIrreducible_transpose_iff.mpr hM

/-- Block-irreducibility is preserved under simultaneous row and column reindexing by an
equivalence. -/
theorem IsBlockIrreducible.submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    {M : Matrix n n R} (hM : M.IsBlockIrreducible) (e : m ≃ n) :
    (M.submatrix e e).IsBlockIrreducible :=
  (isBlockIrreducible_submatrix_equiv_iff e).mpr hM

@[grind =]
theorem isBlockIrreducible_reindex_iff {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    {M : Matrix n n R} (e : n ≃ m) :
    (M.reindex e e).IsBlockIrreducible ↔ M.IsBlockIrreducible :=
  isBlockIrreducible_submatrix_equiv_iff e.symm

/-- Every square matrix over a nonempty finite subsingleton index type is block-irreducible. -/
theorem isBlockIrreducible_of_subsingleton {n R : Type*} [Fintype n] [Subsingleton n] [Nonempty n]
    [Zero R] (M : Matrix n n R) : M.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff_not_exists_partition]
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, _, _⟩
  exact Set.disjoint_left.mp hdisj ha (Subsingleton.elim b a ▸ hb)

/-- Block-irreducibility is preserved under matrix negation over a `SubtractionMonoid`. -/
theorem IsBlockIrreducible.neg {n R : Type*} [Fintype n] [SubtractionMonoid R] {M : Matrix n n R}
    (hM : M.IsBlockIrreducible) : (-M).IsBlockIrreducible := by
  have : Nonempty n := hM.nonempty
  rw [isBlockIrreducible_iff_not_exists_partition] at hM ⊢
  rintro ⟨A, B, hA, hB, hdisj, hunion, hzero⟩
  exact hM ⟨A, B, hA, hB, hdisj, hunion, fun i hi j hj ↦ neg_eq_zero.mp (hzero i hi j hj)⟩

/-- Over a nontrivial finite index type `n`, no diagonal matrix is block-irreducible. -/
theorem not_isBlockIrreducible_diagonal {n R : Type*} [Fintype n] [Nontrivial n] [DecidableEq n]
    [Zero R] (d : n → R) : ¬ (Matrix.diagonal d).IsBlockIrreducible := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  have : Nonempty n := ⟨a⟩
  rw [isBlockIrreducible_iff_not_exists_partition, not_not]
  refine ⟨{a}, {x | x ≠ a}, ⟨a, rfl⟩, ⟨b, hab.symm⟩, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hxA hxB ↦ hxB hxA
  · ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em (x = a)
  · intro i hi j hj
    rw [Set.mem_singleton_iff] at hi
    subst hi
    exact diagonal_apply_ne d (Ne.symm hj)

end BasicInvariance

/-! ### 2. Constancy transfer and symmetric graph connectivity -/

section GraphConnectivity

/-- If `M` is block-irreducible and `f : n → α` agrees across every nonzero entry of `M`, then `f`
is constant on `n`. -/
theorem IsBlockIrreducible.eq_of_forall_ne_zero_imp {n R α : Type*} [Fintype n] [Zero R]
    {M : Matrix n n R} (hM : M.IsBlockIrreducible) {f : n → α}
    (hf : ∀ i j, M i j ≠ 0 → f i = f j) (i j : n) : f i = f j := by
  have : Nonempty n := ⟨i⟩
  rw [isBlockIrreducible_iff_not_exists_partition] at hM
  by_contra hne
  refine hM ⟨{k | f k = f i}, {k | f k ≠ f i}, ⟨i, rfl⟩, ⟨j, Ne.symm hne⟩, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun k hkA hkB ↦ hkB hkA
  · ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em (f k = f i)
  · intro a ha b hb
    by_contra hab
    exact hb ((hf a b hab).symm.trans ha)

/-- A symmetric matrix `M` over a nonempty finite index type is block-irreducible if and only if
every `Bool`-valued function on `n` that is constant across nonzero entries of `M` is constant on
`n`. -/
theorem IsSymm.isBlockIrreducible_iff_forall_bool_const {n R : Type*} [Fintype n] [Nonempty n]
    [Zero R] {M : Matrix n n R} (hSymm : M.IsSymm) :
    M.IsBlockIrreducible ↔
      ∀ f : n → Bool, (∀ i j, M i j ≠ 0 → f i = f j) → ∀ i j, f i = f j := by
  refine ⟨fun hM f hf i j ↦ hM.eq_of_forall_ne_zero_imp hf i j, fun hconst ↦ ?_⟩
  rw [isBlockIrreducible_iff_not_exists_partition]
  rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hzero⟩
  classical
  let f : n → Bool := fun k ↦ decide (k ∈ A)
  have hmem_or : ∀ k : n, k ∈ A ∨ k ∈ B := fun k ↦ by
    have hk : k ∈ A ∪ B := hunion.symm ▸ Set.mem_univ k
    exact hk
  have hf : ∀ i j, M i j ≠ 0 → f i = f j := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [f, hi, hj]
    · exfalso
      rcases hmem_or j with hjA | hjB
      · exact hj hjA
      · exact hij (hzero i hi j hjB)
    · exfalso
      rcases hmem_or i with hiA | hiB
      · exact hi hiA
      · have hji : M j i = 0 := hzero j hj i hiB
        exact hij (hSymm.apply j i ▸ hji)
    · simp [f, hi, hj]
  have hab : f a₀ = f b₀ := hconst f hf a₀ b₀
  have hb₀_notA : b₀ ∉ A := Set.disjoint_right.mp hdisj hb₀
  simp [f, ha₀, hb₀_notA] at hab

/-- The off-diagonal support simple graph of a square matrix `M`, with an undirected edge between
distinct indices `i ≠ j` whenever `M i j ≠ 0` or `M j i ≠ 0`. -/
def offDiagSupportGraph {n R : Type*} [Zero R] (M : Matrix n n R) : SimpleGraph n :=
  SimpleGraph.fromRel fun i j ↦ M i j ≠ 0

/-- Definitional equation for `Matrix.offDiagSupportGraph`. -/
theorem offDiagSupportGraph_def {n R : Type*} [Zero R] (M : Matrix n n R) :
    M.offDiagSupportGraph = SimpleGraph.fromRel fun i j ↦ M i j ≠ 0 :=
  rfl

@[simp, grind =]
theorem offDiagSupportGraph_adj {n R : Type*} [Zero R] {M : Matrix n n R} {i j : n} :
    M.offDiagSupportGraph.Adj i j ↔ i ≠ j ∧ (M i j ≠ 0 ∨ M j i ≠ 0) :=
  Iff.rfl

/-- For a symmetric matrix `M`, two indices `i, j` are adjacent in `M.offDiagSupportGraph` if and
only if `i ≠ j` and `M i j ≠ 0`. -/
theorem IsSymm.offDiagSupportGraph_adj {n R : Type*} [Zero R] {M : Matrix n n R}
    (hSymm : M.IsSymm) {i j : n} :
    M.offDiagSupportGraph.Adj i j ↔ i ≠ j ∧ M i j ≠ 0 := by
  rw [Matrix.offDiagSupportGraph_adj, hSymm.apply i j, or_self]

/-- On a nonempty finite index type `n`, a symmetric matrix `M` is block-irreducible if and only if
its off-diagonal support graph is preconnected. -/
theorem isBlockIrreducible_iff_preconnected_offDiagSupportGraph {n R : Type*} [Fintype n]
    [Nonempty n] [Zero R] {M : Matrix n n R} (hSymm : M.IsSymm) :
    M.IsBlockIrreducible ↔ M.offDiagSupportGraph.Preconnected := by
  constructor
  · intro hM u v
    classical
    let f : n → Bool := fun k ↦ decide (M.offDiagSupportGraph.Reachable u k)
    have hf : ∀ i j, M i j ≠ 0 → f i = f j := by
      intro i j hij
      rcases eq_or_ne i j with rfl | hne
      · rfl
      · have hadj : M.offDiagSupportGraph.Adj i j :=
          offDiagSupportGraph_adj.mpr ⟨hne, Or.inl hij⟩
        have hiff : M.offDiagSupportGraph.Reachable u i ↔
            M.offDiagSupportGraph.Reachable u j :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        simp [f, hiff]
    have huv := hM.eq_of_forall_ne_zero_imp hf u v
    simpa [f] using huv
  · intro hPre
    rw [hSymm.isBlockIrreducible_iff_forall_bool_const]
    intro f hf i j
    obtain ⟨w⟩ := hPre i j
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      rcases (offDiagSupportGraph_adj.mp hadj).2 with h1 | h2
      · exact (hf _ _ h1).trans ih
      · exact (hf _ _ h2).symm.trans ih

/-- On a finite index type `n`, a symmetric matrix `M` is block-irreducible if and only if its
off-diagonal support graph is connected. -/
theorem isBlockIrreducible_iff_connected_offDiagSupportGraph {n R : Type*} [Fintype n]
    [Zero R] {M : Matrix n n R} (hSymm : M.IsSymm) :
    M.IsBlockIrreducible ↔ M.offDiagSupportGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro hM
    have : Nonempty n := hM.nonempty
    exact ⟨(isBlockIrreducible_iff_preconnected_offDiagSupportGraph hSymm).mp hM, hM.nonempty⟩
  · rintro ⟨hPre, hne⟩
    exact (isBlockIrreducible_iff_preconnected_offDiagSupportGraph hSymm).mpr hPre

end GraphConnectivity

/-! ### 3. Diagonal eigenmatrix reduction (`X ^ 2 = diagonal d * X`) -/

section DiagonalEigenmatrix

/-- If a symmetric matrix `X` satisfies `X ^ 2 = Matrix.diagonal d * X`, then `X` commutes with
`Matrix.diagonal d`. -/
theorem IsSymm.mul_diagonal_eq_diagonal_mul_of_sq_eq {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] {X : Matrix n n R} (hX : X.IsSymm) {d : n → R}
    (hsq : X ^ 2 = Matrix.diagonal d * X) :
    X * Matrix.diagonal d = Matrix.diagonal d * X := by
  calc X * Matrix.diagonal d
      = (Matrix.diagonal d * X)ᵀ := by rw [transpose_mul, diagonal_transpose, hX.eq]
    _ = (X ^ 2)ᵀ := by rw [hsq]
    _ = X ^ 2 := by rw [sq, transpose_mul, hX.eq]
    _ = Matrix.diagonal d * X := hsq

/-- For a standardized symmetric real matrix `X` satisfying `X ^ 2 = Matrix.diagonal d * X`, each
diagonal entry `d i` equals the squared Euclidean norm `∑ j, (X i j) ^ 2` of row `i`. -/
theorem IsSymm.diag_eq_sum_sq_of_sq_eq_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hStd : X.IsStandardized) {d : n → ℝ}
    (hsq : X ^ 2 = Matrix.diagonal d * X) (i : n) :
    d i = ∑ j, (X i j) ^ 2 := by
  have hdiag : (Matrix.diagonal d * X) i i = d i := by
    rw [diagonal_mul, hStd.diag_apply i, mul_one]
  rw [← hdiag, ← hsq, sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX.apply i j, sq]

/-- For a standardized symmetric real matrix `X` satisfying `X ^ 2 = Matrix.diagonal d * X`, every
entry of `d` satisfies `1 ≤ d i`. -/
theorem IsSymm.one_le_diag_of_sq_eq_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hStd : X.IsStandardized) {d : n → ℝ}
    (hsq : X ^ 2 = Matrix.diagonal d * X) (i : n) :
    1 ≤ d i := by
  rw [hX.diag_eq_sum_sq_of_sq_eq_diagonal_mul hStd hsq i]
  calc (1 : ℝ) = (X i i) ^ 2 := by rw [hStd.diag_apply i, one_pow]
    _ ≤ ∑ j, (X i j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (X i j)) (Finset.mem_univ i)

/-- If a symmetric matrix `X` satisfies `X ^ 2 = Matrix.diagonal d * X`, then `d i = d j` whenever
`X i j ≠ 0`. -/
theorem IsSymm.eq_of_ne_zero_of_sq_eq_diagonal_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] [IsLeftCancelMulZero R] {X : Matrix n n R} (hX : X.IsSymm) {d : n → R}
    (hsq : X ^ 2 = Matrix.diagonal d * X) {i j : n} (hij : X i j ≠ 0) :
    d i = d j := by
  have hcomm := congrFun₂ (hX.mul_diagonal_eq_diagonal_mul_of_sq_eq hsq) i j
  rw [mul_diagonal, diagonal_mul, mul_comm (d i) (X i j)] at hcomm
  exact (mul_left_cancel₀ hij hcomm).symm

/-- If `X` is a block-irreducible standardized symmetric real matrix on a finite index type
satisfying `X ^ 2 = Matrix.diagonal d * X`, then `d` is constant with value `γ ≥ 1` and
`Matrix.diagonal d = γ • 1`. -/
theorem IsBlockIrreducible.exists_eq_const_of_sq_eq_diagonal_mul {n : Type*} [Fintype n]
    [DecidableEq n] {X : Matrix n n ℝ} (hIrr : X.IsBlockIrreducible)
    (hX : X.IsSymm) (hStd : X.IsStandardized) {d : n → ℝ}
    (hsq : X ^ 2 = Matrix.diagonal d * X) :
    ∃ γ : ℝ, 1 ≤ γ ∧ d = (fun _ ↦ γ) ∧ Matrix.diagonal d = γ • (1 : Matrix n n ℝ) := by
  obtain ⟨i₀⟩ := hIrr.nonempty
  refine ⟨d i₀, hX.one_le_diag_of_sq_eq_diagonal_mul hStd hsq i₀, ?_, ?_⟩
  · funext i
    exact hIrr.eq_of_forall_ne_zero_imp
      (fun a b hab ↦ hX.eq_of_ne_zero_of_sq_eq_diagonal_mul hsq hab) i i₀
  · ext i j
    have hdi : d i = d i₀ := hIrr.eq_of_forall_ne_zero_imp
      (fun a b hab ↦ hX.eq_of_ne_zero_of_sq_eq_diagonal_mul hsq hab) i i₀
    by_cases hij : i = j
    · subst hij
      simp [diagonal, hdi]
    · simp [diagonal, hij]

/-- If a standardized symmetric real matrix `X` satisfies `X ^ 2 = Matrix.diagonal d * X`, then
`Matrix.diagonal d - X` is positive semidefinite. -/
theorem IsSymm.posSemidef_diagonal_sub_of_sq_eq_diagonal_mul {n : Type*} [Fintype n]
    [DecidableEq n] {X : Matrix n n ℝ} (hX : X.IsSymm) (hStd : X.IsStandardized) {d : n → ℝ}
    (hsq : X ^ 2 = Matrix.diagonal d * X) :
    (Matrix.diagonal d - X).PosSemidef := by
  have hd_one : ∀ i, 1 ≤ d i := hX.one_le_diag_of_sq_eq_diagonal_mul hStd hsq
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le zero_lt_one (hd_one i)
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ ne_of_gt (hd_pos i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ (hd_pos i).le
  let D : Matrix n n ℝ := Matrix.diagonal d
  let Dinv : Matrix n n ℝ := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hD_Dinv : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℝ) with i
    exact mul_inv_cancel₀ (hd_ne i)
  have hDinv_D : Dinv * D = 1 := by
    dsimp only [D, Dinv]
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℝ) with i
    exact inv_mul_cancel₀ (hd_ne i)
  have hcomm : X * D = D * X := hX.mul_diagonal_eq_diagonal_mul_of_sq_eq hsq
  have hcomm_inv : X * Dinv = Dinv * X := by
    calc X * Dinv = (Dinv * D) * X * Dinv := by rw [hDinv_D, Matrix.one_mul]
      _ = Dinv * (D * X) * Dinv := by simp only [Matrix.mul_assoc]
      _ = Dinv * (X * D) * Dinv := by rw [← hcomm]
      _ = Dinv * X * (D * Dinv) := by simp only [Matrix.mul_assoc]
      _ = Dinv * X := by rw [hD_Dinv, Matrix.mul_one]
  have hX_Dinv_X : X * Dinv * X = X := by
    calc X * Dinv * X = Dinv * (X * X) := by rw [hcomm_inv, Matrix.mul_assoc]
      _ = Dinv * X ^ 2 := by rw [← sq]
      _ = Dinv * (D * X) := by rw [hsq]
      _ = (Dinv * D) * X := by rw [Matrix.mul_assoc]
      _ = X := by rw [hDinv_D, Matrix.one_mul]
  let Q : Matrix n n ℝ := 1 - Dinv * X
  have hQT : Qᵀ = 1 - X * Dinv := by
    dsimp only [Q, Dinv]
    rw [transpose_sub, transpose_one, transpose_mul, hX.eq, diagonal_transpose]
  have hQ_eq : Qᵀ * D * Q = D - X := by
    calc Qᵀ * D * Q = (1 - X * Dinv) * D * (1 - Dinv * X) := by rw [hQT]
      _ = (D - X * (Dinv * D)) * (1 - Dinv * X) := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (D - X) * (1 - Dinv * X) := by rw [hDinv_D, Matrix.mul_one]
      _ = D - (D * Dinv) * X - X + X * Dinv * X := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
      _ = D - X - X + X := by rw [hD_Dinv, Matrix.one_mul, hX_Dinv_X]
      _ = D - X := by abel
  have hD_psd : D.PosSemidef := posSemidef_diagonal_iff.mpr hd_nonneg
  rw [← hQ_eq]
  simpa [Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same Qᵀ

end DiagonalEigenmatrix

/-! ### 4. Concrete benchmark witnesses (`Fin 2` and `Fin 3`) -/

section Witnesses

/-- The signed rank-one `3 × 3` correlation matrix with first row `(1, -1, -1)` is
block-irreducible. -/
theorem isBlockIrreducible_signedRankOne_finThree :
    (Matrix.of fun i j : Fin 3 ↦
      (if i = 0 then (1 : ℝ) else -1) * (if j = 0 then (1 : ℝ) else -1)).IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff_not_exists_partition]
  rintro ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hzero⟩
  have hab := hzero a ha b hb
  simp only [of_apply, mul_eq_zero] at hab
  rcases hab with h1 | h2 <;> split_ifs at * <;> norm_num at *

/-- Joint non-vacuity and signed-entry witness on `Fin 3`: the signed rank-one correlation matrix
with first row `(1, -1, -1)` belongs to `elliptope 3`, is block-irreducible despite having a
strictly negative entry `X 0 1 = -1 < 0`, and satisfies
`X ^ 2 = Matrix.diagonal (fun _ ↦ 3) * X`. -/
theorem signedRankOne_finThree_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      (if i = 0 then (1 : ℝ) else -1) * (if j = 0 then (1 : ℝ) else -1)
    X ∈ elliptope 3 ∧
      X.IsBlockIrreducible ∧
      X 0 1 < 0 ∧
      X ^ 2 = Matrix.diagonal (fun _ ↦ (3 : ℝ)) * X := by
  dsimp only
  refine ⟨?_, isBlockIrreducible_signedRankOne_finThree, by norm_num, ?_⟩
  · let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    have hA : A ∈ unitRowMatrices 3 1 := by
      intro i
      fin_cases i <;> simp [A]
    have hXA : (Matrix.of fun i j : Fin 3 ↦
        (if i = 0 then (1 : ℝ) else -1) * (if j = 0 then (1 : ℝ) else -1)) = A * Aᵀ := by
      ext i j
      simp [A, Matrix.mul_apply]
    rw [hXA]
    exact mul_transpose_self_mem_elliptope hA
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, diagonal] <;> norm_num

/-- The `2 × 2` real identity matrix is not block-irreducible. -/
theorem not_isBlockIrreducible_one_finTwo :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsBlockIrreducible := by
  simpa using not_isBlockIrreducible_diagonal (fun _ : Fin 2 ↦ (1 : ℝ))

/-- The `3 × 3` block-diagonal correlation matrix `diag(1, J_2)` is not block-irreducible. -/
theorem not_isBlockIrreducible_blockDiagOne_allOnes_finThree :
    ¬ (Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∨ j = 0 then (if i = j then (1 : ℝ) else 0) else 1).IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff_not_exists_partition, not_not]
  refine ⟨{0}, {j : Fin 3 | j ≠ 0}, ⟨0, rfl⟩, ⟨1, by decide⟩, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun i hiA hiB ↦ hiB hiA
  · ext i
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em (i = 0)
  · intro i hi j hj
    rw [Set.mem_singleton_iff] at hi
    subst hi
    simp [Ne.symm hj]

/-- Sharpness of `X.IsBlockIrreducible` in
`Matrix.IsBlockIrreducible.exists_eq_const_of_sq_eq_diagonal_mul`: the `3 × 3` block-diagonal
matrix `diag(1, J_2)` belongs to `elliptope 3` and satisfies `X ^ 2 = Matrix.diagonal d * X` for
`d = (1, 2, 2)`, which is not constant. -/
theorem exists_reducible_mem_elliptope_sq_eq_nonconst_diagonal_finThree :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∨ j = 0 then (if i = j then (1 : ℝ) else 0) else 1
    let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 2
    X ∈ elliptope 3 ∧
      ¬ X.IsBlockIrreducible ∧
      X ^ 2 = Matrix.diagonal d * X ∧
      ¬ ∃ γ : ℝ, d = fun _ ↦ γ := by
  dsimp only
  refine ⟨?_, not_isBlockIrreducible_blockDiagOne_allOnes_finThree, ?_, ?_⟩
  · let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i s ↦
      if i = 0 then (if s = 0 then 1 else 0) else (if s = 1 then 1 else 0)
    have hA : A ∈ unitRowMatrices 3 2 := by
      intro i
      fin_cases i <;> simp [A]
    have hXA : (Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∨ j = 0 then (if i = j then (1 : ℝ) else 0) else 1) = A * Aᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
    rw [hXA]
    exact mul_transpose_self_mem_elliptope hA
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_three, diagonal] <;> norm_num
  · rintro ⟨γ, hγ⟩
    have h0 := congrFun hγ 0
    have h1 := congrFun hγ 1
    simp at h0 h1
    linarith

end Witnesses

end Matrix
