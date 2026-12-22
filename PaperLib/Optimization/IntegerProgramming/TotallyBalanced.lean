module

public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Totally Balanced Matrices, Doubly Lexical Orderings, and Fulkerson–Hoffman–Oppenheim Integrality

This module develops the combinatorial and polyhedral theory of totally balanced `{0, 1}`-matrices,
Lubiw's doubly lexical / $\Gamma$-free characterization, and the Fulkerson–Hoffman–Oppenheim
extreme-point integrality theorem for set-partitioning and set-packing equality polyhedra:

- **Totally balanced matrices** (`Matrix.IsTotallyBalanced`): `{0, 1}`-matrices containing no
  $k \times k$ ($k \ge 3$) square submatrix with pairwise distinct columns and all row and column
  sums equal to `2` (equivalently, no such $k \times k$ submatrix for any `k > 0`), together with
  unconditional closure under submatrices, transposition, and row/column permutations.
- **$\Gamma$-free and doubly lexical matrices** (`Matrix.IsGammaFree`, `Matrix.IsDoublyLexical`):
  matrices avoiding the $2 \times 2$ $\Gamma$-subconfiguration
  `[[1, 1], [1, 0]]`, and matrices whose rows and columns are simultaneously sorted in
  right-to-left / bottom-to-top binary lexicographical order via maximizing
  `∑ i j, 2^(i + j) * M i j` (`Matrix.exists_perm_isDoublyLexical`).
- **Lubiw's characterization** (`Matrix.isTotallyBalanced_iff_exists_perm_isGammaFree`): a `{0, 1}`
  matrix is totally balanced if and only if some row and column permutation is $\Gamma$-free.
- **Fulkerson–Hoffman–Oppenheim extreme-point integrality**
  (`Matrix.IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_zeroOne`,
  `Matrix.IsTotallyBalanced.integerHull_setPartitionPolyhedron_eq`): for any finite totally balanced
  matrix `A : Matrix m n ℤ`, every extreme point of `{x : n → ℝ | (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 1}`
  has entries in `{0, 1}` (and hence lies in `intPoints n`), and when every column of `A` is
  nonzero the integer hull coincides with the polyhedron.
- **Nontrivial separation witnesses on `Fin 3`**: a $3 \times 3$ $\Gamma$-free totally balanced
  matrix whose equality polyhedron matches its integer hull, contrasted with `oddCycleSumMatrix`
  (not totally balanced, with fractional extreme point `(1/2, 1/2, 1/2)`).

## Main declarations

- `Matrix.IsTotallyBalanced`, `Matrix.isTotallyBalanced_iff_forall_pos`,
  `Matrix.IsTotallyBalanced.submatrix`, `Matrix.isTotallyBalanced_transpose_iff`: totally balanced
  `{0, 1}`-matrices and structural closure laws.
- `Matrix.IsGammaFree`, `Matrix.IsDoublyLexical`, `Matrix.lexWeight`,
  `Matrix.exists_perm_isDoublyLexical`: $\Gamma$-free matrices and existence of doubly lexical
  orderings.
- `Matrix.IsGammaFree.isTotallyBalanced`,
  `Matrix.IsTotallyBalanced.isGammaFree_of_isDoublyLexical`,
  `Matrix.isTotallyBalanced_iff_exists_perm_isGammaFree`: Lubiw's equivalence theorem.
- `Matrix.setPartitionPolyhedron`,
  `Matrix.IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_zeroOne`,
  `Matrix.IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_intPoints`,
  `Matrix.IsTotallyBalanced.integerHull_setPartitionPolyhedron_eq`:
  Fulkerson–Hoffman–Oppenheim integrality.
- `Matrix.gammaFreeExampleThree`, `Matrix.isTotallyBalanced_gammaFreeExampleThree`,
  `Matrix.not_isTotallyBalanced_oddCycleSumMatrix`,
  `Matrix.half_mem_extremePoints_oddCycleSetPartitionPolyhedron`,
  `Matrix.exists_nontrivial_totallyBalanced_separation`: `Fin 3` witnesses and separation.

## References

* Joni Driessen, Joost de Kruijff, Joachim Arts, Geert-Jan van Houtum, *Optimal Design of Lines
  Replaceable Units*, arXiv:2308.03388 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Totally balanced `{0, 1}`-matrices -/

section TotallyBalanced

/-- A matrix `A : Matrix m n ℤ` is **totally balanced** if it is `{0, 1}`-valued and contains no
`k × k` (`3 ≤ k`) square submatrix with pairwise distinct columns and every row sum and column sum
equal to `2`. -/
def IsTotallyBalanced {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  A.IsZeroOne ∧
    ∀ (k : ℕ), 3 ≤ k → ∀ (f : Fin k → m) (g : Fin k → n),
      Function.Injective f → Function.Injective g →
      (∀ a b, a ≠ b → (fun i ↦ A (f i) (g a)) ≠ (fun i ↦ A (f i) (g b))) →
      (∀ i, ∑ j : Fin k, A (f i) (g j) = 2) →
      (∀ j, ∑ i : Fin k, A (f i) (g j) = 2) → False

/-- Definitional unfolding of `Matrix.IsTotallyBalanced`. -/
lemma isTotallyBalanced_def {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyBalanced =
      (A.IsZeroOne ∧
        ∀ (k : ℕ), 3 ≤ k → ∀ (f : Fin k → m) (g : Fin k → n),
          Function.Injective f → Function.Injective g →
          (∀ a b, a ≠ b → (fun i ↦ A (f i) (g a)) ≠ (fun i ↦ A (f i) (g b))) →
          (∀ i, ∑ j : Fin k, A (f i) (g j) = 2) →
          (∀ j, ∑ i : Fin k, A (f i) (g j) = 2) → False) :=
  rfl

/-- Characterization of `Matrix.IsTotallyBalanced`. -/
@[grind =]
lemma isTotallyBalanced_iff {m n : Type*} {A : Matrix m n ℤ} :
    A.IsTotallyBalanced ↔
      A.IsZeroOne ∧
        ∀ (k : ℕ), 3 ≤ k → ∀ (f : Fin k → m) (g : Fin k → n),
          Function.Injective f → Function.Injective g →
          (∀ a b, a ≠ b → (fun i ↦ A (f i) (g a)) ≠ (fun i ↦ A (f i) (g b))) →
          (∀ i, ∑ j : Fin k, A (f i) (g j) = 2) →
          (∀ j, ∑ i : Fin k, A (f i) (g j) = 2) → False :=
  Iff.rfl

/-- Total balancedness is equivalent to forbidding balanced holes of any positive size `0 < k`,
because `k = 1` and `k = 2` are impossible for `{0, 1}`-matrices with distinct columns and all
row and column sums equal to `2`. -/
theorem isTotallyBalanced_iff_forall_pos {m n : Type*} {A : Matrix m n ℤ} :
    A.IsTotallyBalanced ↔
      A.IsZeroOne ∧
        ∀ (k : ℕ), 0 < k → ∀ (f : Fin k → m) (g : Fin k → n),
          Function.Injective f → Function.Injective g →
          (∀ a b, a ≠ b → (fun i ↦ A (f i) (g a)) ≠ (fun i ↦ A (f i) (g b))) →
          (∀ i, ∑ j : Fin k, A (f i) (g j) = 2) →
          (∀ j, ∑ i : Fin k, A (f i) (g j) = 2) → False := by
  refine ⟨fun ⟨h01, htb⟩ ↦ ⟨h01, fun k hk f g hf hg hdist hrow hcol ↦ ?_⟩,
    fun ⟨h01, hpos⟩ ↦ ⟨h01, fun k hk ↦ hpos k (by omega)⟩⟩
  rcases Nat.lt_trichotomy k 3 with hk3 | rfl | hk3
  · interval_cases k
    · have h0 := hrow 0
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      rcases h01 (f 0) (g 0) with h | h <;> omega
    · have hc0 := hcol 0
      have hc1 := hcol 1
      simp only [Fin.sum_univ_two] at hc0 hc1
      have e00 : A (f 0) (g 0) = 1 := by
        rcases h01 (f 0) (g 0) with h | h <;> rcases h01 (f 1) (g 0) with h' | h' <;> omega
      have e10 : A (f 1) (g 0) = 1 := by
        rcases h01 (f 0) (g 0) with h | h <;> rcases h01 (f 1) (g 0) with h' | h' <;> omega
      have e01 : A (f 0) (g 1) = 1 := by
        rcases h01 (f 0) (g 1) with h | h <;> rcases h01 (f 1) (g 1) with h' | h' <;> omega
      have e11 : A (f 1) (g 1) = 1 := by
        rcases h01 (f 0) (g 1) with h | h <;> rcases h01 (f 1) (g 1) with h' | h' <;> omega
      apply hdist 0 1 (by decide)
      ext i
      fin_cases i <;> [exact e00.trans e01.symm; exact e10.trans e11.symm]
  · exact htb 3 le_rfl f g hf hg hdist hrow hcol
  · exact htb k (le_of_lt hk3) f g hf hg hdist hrow hcol

/-- In a `{0, 1}` vector `v : Fin k → ℤ` summing to `2`, there exist two distinct indices where
`v` takes value `1`. -/
private lemma exists_two_ones_of_sum_eq_two {k : ℕ} {v : Fin k → ℤ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) (hsum : ∑ j : Fin k, v j = 2) :
    ∃ j₁ j₂ : Fin k, j₁ < j₂ ∧ v j₁ = 1 ∧ v j₂ = 1 := by
  by_contra hno
  push Not at hno
  have hle1 : ∑ j : Fin k, v j ≤ 1 := by
    by_cases hex : ∃ j₁ : Fin k, v j₁ = 1
    · rcases hex with ⟨j₁, hj₁⟩
      have hsplit : ∑ j : Fin k, v j = v j₁ + ∑ j ∈ Finset.univ.erase j₁, v j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₁)).symm
      have hrest : ∑ j ∈ Finset.univ.erase j₁, v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          rcases hv j with h | h
          · exact h
          · rcases lt_trichotomy j₁ j with hlt | heq | hlt
            · exact False.elim (hno j₁ j hlt hj₁ h)
            · exact False.elim (hjne heq.symm)
            · exact False.elim (hno j j₁ hlt h hj₁)
      omega
    · push Not at hex
      have hz : ∑ j : Fin k, v j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ (hv j).resolve_right (hex j)
      omega
  omega

/-- If a `{0, 1}` vector `v : Fin k → ℤ` has `∑ t, v t = 2` and `v a = 1`, `v b = 1` for `a ≠ b`,
then `v t = 0` for all `t ∉ {a, b}`. -/
private lemma eq_zero_of_sum_eq_two_of_ne {k : ℕ} {v : Fin k → ℤ}
    (hv : ∀ t, v t = 0 ∨ v t = 1) (hsum : ∑ t : Fin k, v t = 2)
    {a b : Fin k} (hab : a ≠ b) (ha : v a = 1) (hb : v b = 1)
    {t : Fin k} (hta : t ≠ a) (htb : t ≠ b) : v t = 0 := by
  have hnonneg : ∀ s, 0 ≤ v s := fun s ↦ by rcases hv s with h | h <;> omega
  have hpair : ∑ s ∈ ({a, b} : Finset (Fin k)), v s = 2 := by
    rw [Finset.sum_pair hab, ha, hb]; norm_num
  have hs := Finset.sum_sdiff (s₁ := ({a, b} : Finset (Fin k))) (Finset.subset_univ _) (f := v)
  rw [hpair, hsum] at hs
  have hmem : t ∈ Finset.univ \ ({a, b} : Finset (Fin k)) := by
    simp [Finset.mem_sdiff, hta, htb]
  have hle := Finset.single_le_sum (fun s _ ↦ hnonneg s) hmem
  have ht0 := hnonneg t
  omega

/-- In a `{0, 1}` square matrix with distinct columns and all row and column sums equal to `2`, all
rows are pairwise distinct. -/
private lemma rows_distinct_of_cols_distinct_sum_two {k : ℕ} {R : Matrix (Fin k) (Fin k) ℤ}
    (h01 : R.IsZeroOne)
    (hdist : ∀ a b, a ≠ b → (fun i ↦ R i a) ≠ (fun i ↦ R i b))
    (hrow : ∀ i, ∑ j : Fin k, R i j = 2)
    (hcol : ∀ j, ∑ i : Fin k, R i j = 2)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    (fun j ↦ R i₁ j) ≠ (fun j ↦ R i₂ j) := by
  intro heq
  obtain ⟨j₁, j₂, hjlt, h11, h12⟩ :=
    exists_two_ones_of_sum_eq_two (fun j ↦ h01 i₁ j) (hrow i₁)
  have h21 : R i₂ j₁ = 1 := by simpa [← heq] using h11
  have h22 : R i₂ j₂ = 1 := by simpa [← heq] using h12
  apply hdist j₁ j₂ hjlt.ne
  ext i
  by_cases hi1 : i = i₁
  · subst hi1; rw [h11, h12]
  · by_cases hi2 : i = i₂
    · subst hi2; rw [h21, h22]
    · rw [eq_zero_of_sum_eq_two_of_ne (fun t ↦ h01 t j₁) (hcol j₁) hne h11 h21 hi1 hi2,
        eq_zero_of_sum_eq_two_of_ne (fun t ↦ h01 t j₂) (hcol j₂) hne h12 h22 hi1 hi2]

/-- The zero matrix is totally balanced. -/
theorem IsTotallyBalanced.zero {m n : Type*} :
    (0 : Matrix m n ℤ).IsTotallyBalanced := by
  refine ⟨IsZeroOne.zero, fun k hk f _ _ _ _ hrow _ ↦ ?_⟩
  have h0 := hrow ⟨0, by omega⟩
  simp at h0

/-- The identity matrix is totally balanced. -/
theorem IsTotallyBalanced.one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).IsTotallyBalanced := by
  refine ⟨IsZeroOne.one, fun k hk f g _ hg _ hrow _ ↦ ?_⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  have hr : ∑ j : Fin k, (1 : Matrix n n ℤ) (f i₀) (g j) ≤ 1 := by
    by_cases hex : ∃ j₀ : Fin k, f i₀ = g j₀
    · rcases hex with ⟨j₀, hj₀⟩
      have hsplit :
          ∑ j : Fin k, (1 : Matrix n n ℤ) (f i₀) (g j) =
            (1 : Matrix n n ℤ) (f i₀) (g j₀) +
              ∑ j ∈ Finset.univ.erase j₀, (1 : Matrix n n ℤ) (f i₀) (g j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      have hrest :
          ∑ j ∈ Finset.univ.erase j₀, (1 : Matrix n n ℤ) (f i₀) (g j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          exact Matrix.one_apply_ne fun hfg ↦ hjne (hg (hj₀.symm.trans hfg).symm)
      rw [hsplit, hrest, hj₀, Matrix.one_apply_eq]
      norm_num
    · push Not at hex
      have h0 : ∑ j : Fin k, (1 : Matrix n n ℤ) (f i₀) (g j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Matrix.one_apply_ne (hex j)
      omega
  have h2 := hrow i₀
  omega

/-- Every submatrix `A.submatrix r c` (even along non-injective reindexings) of a totally balanced
matrix `A` is totally balanced. -/
theorem IsTotallyBalanced.submatrix {m n m' n' : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyBalanced) (r : m' → m) (c : n' → n) :
    (A.submatrix r c).IsTotallyBalanced := by
  refine ⟨hA.1.submatrix r c, fun k hk f g _ _ hdist hrow hcol ↦ ?_⟩
  let R : Matrix (Fin k) (Fin k) ℤ := (A.submatrix r c).submatrix f g
  have hR01 : R.IsZeroOne := fun i j ↦ hA.1 (r (f i)) (c (g j))
  have hcg_inj : Function.Injective (c ∘ g) := by
    intro a b hab
    by_contra hne
    apply hdist a b hne
    ext i
    exact congrArg (A (r (f i))) hab
  have hrf_inj : Function.Injective (r ∘ f) := by
    intro i₁ i₂ heq
    by_contra hne
    have hrow_ne := rows_distinct_of_cols_distinct_sum_two hR01 hdist hrow hcol hne
    apply hrow_ne
    ext j
    exact congrArg (fun x ↦ A x (c (g j))) heq
  exact hA.2 k hk (r ∘ f) (c ∘ g) hrf_inj hcg_inj hdist hrow hcol

/-- The transpose of a totally balanced matrix is totally balanced. -/
theorem IsTotallyBalanced.transpose {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyBalanced) : Aᵀ.IsTotallyBalanced := by
  refine ⟨hA.1.transpose, fun k hk f g hf hg hdist hrow hcol ↦ ?_⟩
  let R : Matrix (Fin k) (Fin k) ℤ := Aᵀ.submatrix f g
  have hR01 : R.IsZeroOne := fun i j ↦ hA.1 (g j) (f i)
  have hrows : ∀ a b, a ≠ b → (fun j ↦ A (g j) (f a)) ≠ (fun j ↦ A (g j) (f b)) := by
    intro a b hab heq
    have hdist_rows := rows_distinct_of_cols_distinct_sum_two hR01 hdist hrow hcol hab
    apply hdist_rows
    ext j
    exact congrFun heq j
  exact hA.2 k hk g f hg hf hrows hcol hrow

/-- A matrix `A : Matrix m n ℤ` has totally balanced transpose if and only if `A` is totally
balanced. -/
@[simp]
theorem isTotallyBalanced_transpose_iff {m n : Type*} {A : Matrix m n ℤ} :
    Aᵀ.IsTotallyBalanced ↔ A.IsTotallyBalanced :=
  ⟨fun h ↦ A.transpose_transpose ▸ h.transpose, IsTotallyBalanced.transpose⟩

end TotallyBalanced

/-! ### $\Gamma$-free and doubly lexical matrices -/

section GammaFreeAndDoublyLexical

/-- A `{0, 1}`-matrix `M : Matrix (Fin p) (Fin q) ℤ` is **$\Gamma$-free** if it contains no
$2 \times 2$ subconfiguration `r₁ < r₂`, `c₁ < c₂` with `M r₁ c₁ = 1`, `M r₁ c₂ = 1`,
`M r₂ c₁ = 1`, and `M r₂ c₂ = 0`. -/
def IsGammaFree {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  M.IsZeroOne ∧
    ∀ ⦃r₁ r₂ : Fin p⦄ ⦃c₁ c₂ : Fin q⦄,
      r₁ < r₂ → c₁ < c₂ → M r₁ c₁ = 1 → M r₁ c₂ = 1 → M r₂ c₁ = 1 → M r₂ c₂ = 1

/-- Definitional unfolding of `Matrix.IsGammaFree`. -/
lemma isGammaFree_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    M.IsGammaFree =
      (M.IsZeroOne ∧
        ∀ ⦃r₁ r₂ : Fin p⦄ ⦃c₁ c₂ : Fin q⦄,
          r₁ < r₂ → c₁ < c₂ → M r₁ c₁ = 1 → M r₁ c₂ = 1 → M r₂ c₁ = 1 → M r₂ c₂ = 1) :=
  rfl

/-- Characterization of `Matrix.IsGammaFree`. -/
@[grind =]
lemma isGammaFree_iff {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ} :
    M.IsGammaFree ↔
      M.IsZeroOne ∧
        ∀ ⦃r₁ r₂ : Fin p⦄ ⦃c₁ c₂ : Fin q⦄,
          r₁ < r₂ → c₁ < c₂ → M r₁ c₁ = 1 → M r₁ c₂ = 1 → M r₂ c₁ = 1 → M r₂ c₂ = 1 :=
  Iff.rfl

/-- Order-preserving submatrices of a $\Gamma$-free matrix remain $\Gamma$-free. -/
theorem IsGammaFree.submatrix_mono {p q p' q' : ℕ} {M : Matrix (Fin p) (Fin q) ℤ}
    (hM : M.IsGammaFree) {f : Fin p' → Fin p} {g : Fin q' → Fin q}
    (hf : StrictMono f) (hg : StrictMono g) :
    (M.submatrix f g).IsGammaFree :=
  ⟨hM.1.submatrix f g, fun _ _ _ _ hr hc ↦ hM.2 (hf hr) (hg hc)⟩

/-- Transposition preserves $\Gamma$-freeness. -/
theorem IsGammaFree.transpose {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ} (hM : M.IsGammaFree) :
    Mᵀ.IsGammaFree :=
  ⟨hM.1.transpose, fun _ _ _ _ hr hc h11 h12 h21 ↦ hM.2 hc hr h11 h21 h12⟩

/-- `Mᵀ` is $\Gamma$-free if and only if `M` is $\Gamma$-free. -/
@[simp]
theorem isGammaFree_transpose_iff {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ} :
    Mᵀ.IsGammaFree ↔ M.IsGammaFree :=
  ⟨fun h ↦ M.transpose_transpose ▸ h.transpose, IsGammaFree.transpose⟩

/-- A matrix `M : Matrix (Fin p) (Fin q) ℤ` is **doubly lexical** if its rows are sorted in
nondecreasing binary lexicographical order from right to left and its columns are sorted in
nondecreasing binary lexicographical order from bottom to top. -/
def IsDoublyLexical {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  (∀ ⦃r₁ r₂ : Fin p⦄, r₁ < r₂ →
    ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₁ j ≤ ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₂ j) ∧
  (∀ ⦃c₁ c₂ : Fin q⦄, c₁ < c₂ →
    ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₁ ≤ ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₂)

/-- Definitional unfolding of `Matrix.IsDoublyLexical`. -/
lemma isDoublyLexical_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    M.IsDoublyLexical =
      ((∀ ⦃r₁ r₂ : Fin p⦄, r₁ < r₂ →
        ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₁ j ≤ ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₂ j) ∧
      (∀ ⦃c₁ c₂ : Fin q⦄, c₁ < c₂ →
        ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₁ ≤ ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₂)) :=
  rfl

/-- Characterization of `Matrix.IsDoublyLexical`. -/
@[grind =]
lemma isDoublyLexical_iff {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ} :
    M.IsDoublyLexical ↔
      (∀ ⦃r₁ r₂ : Fin p⦄, r₁ < r₂ →
        ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₁ j ≤ ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * M r₂ j) ∧
      (∀ ⦃c₁ c₂ : Fin q⦄, c₁ < c₂ →
        ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₁ ≤ ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * M i c₂) :=
  Iff.rfl

/-- The potential `∑ i j, 2^(i + j) * M i j` whose maximization over row and column permutations
produces a doubly lexical ordering of `M`. -/
def lexWeight {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) : ℤ :=
  ∑ i : Fin p, ∑ j : Fin q, (2 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * M i j

/-- Definitional unfolding of `Matrix.lexWeight`. -/
lemma lexWeight_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    lexWeight M = ∑ i : Fin p, ∑ j : Fin q, (2 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * M i j :=
  rfl

private lemma lexWeight_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    lexWeight Mᵀ = lexWeight M := by
  simp only [lexWeight_def, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm]

private lemma row_lex_of_swap_le {p q : ℕ} {N : Matrix (Fin p) (Fin q) ℤ}
    (hmax : ∀ r₁ r₂ : Fin p, lexWeight (N.submatrix (Equiv.swap r₁ r₂) id) ≤ lexWeight N)
    {r₁ r₂ : Fin p} (hlt : r₁ < r₂) :
    ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * N r₁ j ≤ ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * N r₂ j := by
  let S : Fin p → ℤ := fun i ↦ ∑ j : Fin q, (2 : ℤ) ^ (j : ℕ) * N i j
  have hW (σ : Equiv.Perm (Fin p)) :
      lexWeight (N.submatrix σ id) = ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * S (σ i) := by
    simp only [lexWeight_def, submatrix_apply, id_eq, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, mul_assoc]
  have hle := hmax r₁ r₂
  rw [hW (Equiv.swap r₁ r₂)] at hle
  have hW_id : lexWeight N = ∑ i : Fin p, (2 : ℤ) ^ (i : ℕ) * S i := by
    simpa using hW (Equiv.refl (Fin p))
  rw [hW_id] at hle
  have hsplit (f : Fin p → ℤ) :
      ∑ i : Fin p, f i =
        f r₁ + f r₂ + ∑ i ∈ (Finset.univ.erase r₂).erase r₁, f i := by
    have h1 : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ _⟩
    calc
      ∑ i : Fin p, f i = f r₂ + ∑ i ∈ Finset.univ.erase r₂, f i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r₂)).symm
      _ = f r₂ + (f r₁ + ∑ i ∈ (Finset.univ.erase r₂).erase r₁, f i) := by
        rw [← Finset.add_sum_erase _ f h1]
      _ = f r₁ + f r₂ + ∑ i ∈ (Finset.univ.erase r₂).erase r₁, f i := by ring
  rw [hsplit (fun i ↦ (2 : ℤ) ^ (i : ℕ) * S (Equiv.swap r₁ r₂ i)),
    hsplit (fun i ↦ (2 : ℤ) ^ (i : ℕ) * S i)] at hle
  have hrest :
      ∑ i ∈ (Finset.univ.erase r₂).erase r₁,
        (2 : ℤ) ^ (i : ℕ) * S (Equiv.swap r₁ r₂ i) =
      ∑ i ∈ (Finset.univ.erase r₂).erase r₁, (2 : ℤ) ^ (i : ℕ) * S i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ r₁ := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ r₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hrest] at hle
  have hdiff : ((2 : ℤ) ^ (r₂ : ℕ) - (2 : ℤ) ^ (r₁ : ℕ)) * (S r₁ - S r₂) ≤ 0 := by linarith
  have hpow : (0 : ℤ) < (2 : ℤ) ^ (r₂ : ℕ) - (2 : ℤ) ^ (r₁ : ℕ) := by
    have hlt2 : (2 : ℤ) ^ (r₁ : ℕ) < (2 : ℤ) ^ (r₂ : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) hlt
    omega
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hdiff hpow)

/-- Every matrix `M : Matrix (Fin p) (Fin q) ℤ` admits row and column permutations `(σ, τ)`
putting `M.submatrix σ τ` into doubly lexical order. -/
theorem exists_perm_isDoublyLexical {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    ∃ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)),
      (M.submatrix σ τ).IsDoublyLexical := by
  obtain ⟨⟨σ, τ⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)))
    (fun p' ↦ lexWeight (M.submatrix p'.1 p'.2)) Finset.univ_nonempty
  refine ⟨σ, τ, fun r₁ r₂ hlt ↦ row_lex_of_swap_le (fun a b ↦ ?_) hlt,
    fun c₁ c₂ hlt ↦ ?_⟩
  · have hsub : (M.submatrix σ τ).submatrix (Equiv.swap a b) id =
        M.submatrix (σ * Equiv.swap a b) τ := by
      ext i j; simp
    rw [hsub]
    exact hmax (σ * Equiv.swap a b, τ) (Finset.mem_univ _)
  · have htr := row_lex_of_swap_le (N := (M.submatrix σ τ)ᵀ) (fun a b ↦ ?_) hlt
    · simpa [transpose_apply] using htr
    · have hsub : ((M.submatrix σ τ)ᵀ).submatrix (Equiv.swap a b) id =
          (M.submatrix σ (τ * Equiv.swap a b))ᵀ := by
        ext i j; simp
      rw [hsub, lexWeight_transpose, lexWeight_transpose]
      exact hmax (σ, τ * Equiv.swap a b) (Finset.mem_univ _)

end GammaFreeAndDoublyLexical

/-! ### Lubiw's characterization of totally balanced matrices -/

section Lubiw

/-- Extracts a strictly monotone ordering `f'` of an injective map `f : Fin k → Fin m` together with
a permutation `σ : Fin k ≃ Fin k` satisfying `f' = f ∘ σ`. -/
private lemma exists_strictMono_perm_of_injective {k m : ℕ} {f : Fin k → Fin m}
    (hf : Function.Injective f) :
    ∃ (f' : Fin k → Fin m) (σ : Fin k ≃ Fin k), StrictMono f' ∧ ∀ i, f' i = f (σ i) := by
  let S : Finset (Fin m) := Finset.univ.image f
  have hcard : S.card = k := (Finset.card_image_of_injective _ hf).trans (Fintype.card_fin k)
  let iso := S.orderIsoOfFin hcard
  let f' : Fin k → Fin m := fun i ↦ (iso i).val
  have hf'_mono : StrictMono f' := fun _ _ h ↦ iso.strictMono h
  have hmem : ∀ i : Fin k, f' i ∈ S := fun i ↦ (iso i).property
  choose σ hσ using fun i ↦ Finset.mem_image.mp (hmem i)
  have hσ_eq : ∀ i, f' i = f (σ i) := fun i ↦ (hσ i).2.symm
  have hσ_inj : Function.Injective σ := fun i₁ i₂ h ↦
    hf'_mono.injective (by rw [hσ_eq, hσ_eq, h])
  exact ⟨f', Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hf'_mono, hσ_eq⟩

/-- Every $\Gamma$-free matrix `M : Matrix (Fin p) (Fin q) ℤ` is totally balanced. -/
theorem IsGammaFree.isTotallyBalanced {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ}
    (hM : M.IsGammaFree) : M.IsTotallyBalanced := by
  refine ⟨hM.1, fun k hk f g hf hg hdist hrow hcol ↦ ?_⟩
  obtain ⟨f', σ, hf'_mono, hσ⟩ := exists_strictMono_perm_of_injective hf
  obtain ⟨g', τ, hg'_mono, hτ⟩ := exists_strictMono_perm_of_injective hg
  let R : Matrix (Fin k) (Fin k) ℤ := M.submatrix f' g'
  have hR_gf : R.IsGammaFree := hM.submatrix_mono hf'_mono hg'_mono
  have hR_row (i : Fin k) : ∑ j : Fin k, R i j = 2 := by
    calc
      ∑ j : Fin k, M (f' i) (g' j) = ∑ j : Fin k, M (f (σ i)) (g (τ j)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hσ, hτ]
      _ = ∑ j : Fin k, M (f (σ i)) (g j) := Equiv.sum_comp τ (fun j ↦ M (f (σ i)) (g j))
      _ = 2 := hrow (σ i)
  have hR_col (j : Fin k) : ∑ i : Fin k, R i j = 2 := by
    calc
      ∑ i : Fin k, M (f' i) (g' j) = ∑ i : Fin k, M (f (σ i)) (g (τ j)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hσ, hτ]
      _ = ∑ i : Fin k, M (f i) (g (τ j)) := Equiv.sum_comp σ (fun i ↦ M (f i) (g (τ j)))
      _ = 2 := hcol (τ j)
  have hR_dist : ∀ a b, a ≠ b → (fun i ↦ R i a) ≠ (fun i ↦ R i b) := by
    intro a b hab heq
    apply hdist (τ a) (τ b) (τ.injective.ne hab)
    ext i
    simpa [R, submatrix_apply, hσ, hτ] using congrFun heq (σ.symm i)
  let z₀ : Fin k := ⟨0, by omega⟩
  obtain ⟨r₁, r₂, hr₁₂, hr₁0, hr₂0⟩ :=
    exists_two_ones_of_sum_eq_two (fun i ↦ hR_gf.1 i z₀) (hR_col z₀)
  obtain ⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩ :=
    exists_two_ones_of_sum_eq_two (fun j ↦ hR_gf.1 r₁ j) (hR_row r₁)
  let c : Fin k := if c₁ = z₀ then c₂ else c₁
  have hc_ne : c ≠ z₀ := by
    by_cases h : c₁ = z₀
    · rw [show c = c₂ from ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]
      exact h ▸ hc₁₂.ne'
    · rw [show c = c₁ from ite_eq_right_iff.mpr fun hyes ↦ False.elim (h hyes)]
      exact h
  have hcpos : z₀ < c := Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h ↦ hc_ne (Fin.ext h)))
  have hr₁c : R r₁ c = 1 := by
    by_cases h : c₁ = z₀ <;> simp [c, h, hc₁, hc₂]
  have hr₂c : R r₂ c = 1 := hR_gf.2 hr₁₂ hcpos hr₁0 hr₁c hr₂0
  apply hR_dist z₀ c hc_ne.symm
  ext i
  by_cases hi1 : i = r₁
  · subst hi1; rw [hr₁0, hr₁c]
  · by_cases hi2 : i = r₂
    · subst hi2; rw [hr₂0, hr₂c]
    · rw [eq_zero_of_sum_eq_two_of_ne (fun t ↦ hR_gf.1 t z₀) (hR_col z₀) hr₁₂.ne hr₁0 hr₂0 hi1
        hi2, eq_zero_of_sum_eq_two_of_ne (fun t ↦ hR_gf.1 t c) (hR_col c) hr₁₂.ne hr₁c hr₂c hi1
        hi2]

private lemma sum_two_pow_range (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℤ) ^ j = (2 : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma exists_largest_diff_of_lex_le {n : ℕ} {a b : Fin n → ℤ}
    (ha : ∀ j, a j = 0 ∨ a j = 1) (hb : ∀ j, b j = 0 ∨ b j = 1)
    (hle : ∑ j : Fin n, (2 : ℤ) ^ (j : ℕ) * a j ≤ ∑ j : Fin n, (2 : ℤ) ^ (j : ℕ) * b j)
    {j₀ : Fin n} (ha0 : a j₀ = 1) (hb0 : b j₀ = 0) :
    ∃ j₁ : Fin n, j₀ < j₁ ∧ a j₁ = 0 ∧ b j₁ = 1 ∧ ∀ j, j₁ < j → a j = b j := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ a j ≠ b j
  have hj₀ : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha0, hb0]; norm_num⟩
  let j₁ : Fin n := S.max' ⟨j₀, hj₀⟩
  have hj₁_ne : a j₁ ≠ b j₁ := (Finset.mem_filter.mp (S.max'_mem ⟨j₀, hj₀⟩)).2
  have hj₁_hi : ∀ j, j₁ < j → a j = b j := by
    intro j hj
    by_contra hne
    exact absurd (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le_of_gt hj)
  have hstep : a j₁ = 0 ∧ b j₁ = 1 := by
    rcases ha j₁ with ha1 | ha1 <;> rcases hb j₁ with hb1 | hb1
    · exact False.elim (hj₁_ne (ha1.trans hb1.symm))
    · exact ⟨ha1, hb1⟩
    · have hlt_bound :
          ∑ j ∈ Finset.univ.filter (· < j₁), (2 : ℤ) ^ (j : ℕ) ≤ (2 : ℤ) ^ (j₁ : ℕ) - 1 := by
        have himg :
            ∑ j ∈ Finset.univ.filter (· < j₁), (2 : ℤ) ^ (j : ℕ) =
              ∑ k ∈ (Finset.univ.filter (· < j₁)).image Fin.val, (2 : ℤ) ^ k :=
          (Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h).symm
        have hsub_rng : (Finset.univ.filter (· < j₁)).image Fin.val ⊆ Finset.range j₁ := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        have hle_sum :
            ∑ k ∈ (Finset.univ.filter (· < j₁)).image Fin.val, (2 : ℤ) ^ k ≤
              ∑ k ∈ Finset.range j₁, (2 : ℤ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun k _ _ ↦ by positivity
        exact (himg.trans_le hle_sum).trans (sum_two_pow_range j₁).le
      have hpart :
          ∑ j : Fin n, (2 : ℤ) ^ (j : ℕ) * (a j - b j) =
            (2 : ℤ) ^ (j₁ : ℕ) +
              ∑ j ∈ Finset.univ.filter (· < j₁), (2 : ℤ) ^ (j : ℕ) * (a j - b j) := by
        have hs := Finset.add_sum_erase Finset.univ
          (fun j : Fin n ↦ (2 : ℤ) ^ (j : ℕ) * (a j - b j)) (Finset.mem_univ j₁)
        rw [← hs, ha1, hb1, sub_zero, mul_one]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j₁) (· < j₁)]
        have hhi :
            ∑ j ∈ (Finset.univ.erase j₁).filter (fun j ↦ ¬ j < j₁),
              (2 : ℤ) ^ (j : ℕ) * (a j - b j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, not_lt] at hj
          rw [hj₁_hi j (lt_of_le_of_ne hj.2 (Ne.symm hj.1.1)), sub_self, mul_zero]
        rw [hhi, add_zero]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun ⟨hmem, hlt⟩ ↦ ⟨⟨hlt.ne, hmem⟩, hlt⟩⟩
      have hlow :
          ∑ j ∈ Finset.univ.filter (· < j₁), -(2 : ℤ) ^ (j : ℕ) ≤
            ∑ j ∈ Finset.univ.filter (· < j₁), (2 : ℤ) ^ (j : ℕ) * (a j - b j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow0 : (0 : ℤ) ≤ (2 : ℤ) ^ (j : ℕ) := by positivity
        have hab : -1 ≤ a j - b j := by
          rcases ha j with h1 | h1 <;> rcases hb j with h2 | h2 <;> omega
        nlinarith
      have hneg : -(∑ j ∈ Finset.univ.filter (· < j₁), (2 : ℤ) ^ (j : ℕ)) =
          ∑ j ∈ Finset.univ.filter (· < j₁), -(2 : ℤ) ^ (j : ℕ) := by
        rw [Finset.sum_neg_distrib]
      have hnonpos : ∑ j : Fin n, (2 : ℤ) ^ (j : ℕ) * (a j - b j) ≤ 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      linarith
    · exact False.elim (hj₁_ne (ha1.trans hb1.symm))
  have hj_le : j₀ ≤ j₁ := S.le_max' j₀ hj₀
  have hj_ne : j₀ ≠ j₁ := fun heq ↦ by rw [← heq, ha0] at hstep; omega
  exact ⟨j₁, lt_of_le_of_ne hj_le hj_ne, hstep.1, hstep.2, hj₁_hi⟩

private noncomputable def nextColOfLex {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ)
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical) (rA rB : Fin p) (cB : Fin q) : Fin q :=
  if h : rA < rB ∧ M rA cB = 1 ∧ M rB cB = 0 then
    Classical.choose (exists_largest_diff_of_lex_le
      (fun j ↦ h01 rA j) (fun j ↦ h01 rB j) (hlex.1 h.1) h.2.1 h.2.2)
  else cB

private noncomputable def nextRowOfLex {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ)
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical) (cA cB : Fin q) (rB : Fin p) : Fin p :=
  if h : cA < cB ∧ M rB cA = 1 ∧ M rB cB = 0 then
    Classical.choose (exists_largest_diff_of_lex_le
      (fun i ↦ h01 i cA) (fun i ↦ h01 i cB) (hlex.2 h.1) h.2.1 h.2.2)
  else rB

private lemma nextColOfLex_spec {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ}
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical) {rA rB : Fin p} {cB : Fin q}
    (hr : rA < rB) (hA : M rA cB = 1) (hB : M rB cB = 0) :
    cB < nextColOfLex M h01 hlex rA rB cB ∧
      M rA (nextColOfLex M h01 hlex rA rB cB) = 0 ∧
      M rB (nextColOfLex M h01 hlex rA rB cB) = 1 ∧
      ∀ j, nextColOfLex M h01 hlex rA rB cB < j → M rA j = M rB j := by
  have heq : nextColOfLex M h01 hlex rA rB cB = Classical.choose (exists_largest_diff_of_lex_le
      (fun j ↦ h01 rA j) (fun j ↦ h01 rB j) (hlex.1 hr) hA hB) :=
    dite_eq_left_of_eq_true (eq_true ⟨hr, hA, hB⟩)
  rw [heq]
  exact Classical.choose_spec (exists_largest_diff_of_lex_le
    (fun j ↦ h01 rA j) (fun j ↦ h01 rB j) (hlex.1 hr) hA hB)

private lemma nextRowOfLex_spec {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℤ}
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical) {cA cB : Fin q} {rB : Fin p}
    (hc : cA < cB) (hA : M rB cA = 1) (hB : M rB cB = 0) :
    rB < nextRowOfLex M h01 hlex cA cB rB ∧
      M (nextRowOfLex M h01 hlex cA cB rB) cA = 0 ∧
      M (nextRowOfLex M h01 hlex cA cB rB) cB = 1 ∧
      ∀ i, nextRowOfLex M h01 hlex cA cB rB < i → M i cA = M i cB := by
  have heq : nextRowOfLex M h01 hlex cA cB rB = Classical.choose (exists_largest_diff_of_lex_le
      (fun i ↦ h01 i cA) (fun i ↦ h01 i cB) (hlex.2 hc) hA hB) :=
    dite_eq_left_of_eq_true (eq_true ⟨hc, hA, hB⟩)
  rw [heq]
  exact Classical.choose_spec (exists_largest_diff_of_lex_le
    (fun i ↦ h01 i cA) (fun i ↦ h01 i cB) (hlex.2 hc) hA hB)

private noncomputable def gammaChain {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ)
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical)
    (r₀ r₁ : Fin p) (c₀ c₁ : Fin q) : ℕ → Fin p × Fin q
  | 0 => (r₀, c₀)
  | 1 => (r₁, c₁)
  | k + 2 =>
    let pA := gammaChain M h01 hlex r₀ r₁ c₀ c₁ k
    let pB := gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 1)
    (nextRowOfLex M h01 hlex pA.2 pB.2 pB.1, nextColOfLex M h01 hlex pA.1 pB.1 pB.2)

private lemma gammaChain_succ_succ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ)
    (h01 : M.IsZeroOne) (hlex : M.IsDoublyLexical) (r₀ r₁ : Fin p) (c₀ c₁ : Fin q) (k : ℕ) :
    gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 2) =
      (nextRowOfLex M h01 hlex (gammaChain M h01 hlex r₀ r₁ c₀ c₁ k).2
          (gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 1)).2
          (gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 1)).1,
       nextColOfLex M h01 hlex (gammaChain M h01 hlex r₀ r₁ c₀ c₁ k).1
          (gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 1)).1
          (gammaChain M h01 hlex r₀ r₁ c₀ c₁ (k + 1)).2) :=
  rfl

private def holeEntryBool (k₀ a b : ℕ) : Bool :=
  (a == 0 && b == 0) || (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == k₀ && b == k₀) || (decide (1 ≤ a) && b == a + 1) || (decide (1 ≤ b) && a == b + 1)

private lemma holeEntryBool_eq_true_iff {k₀ a b : ℕ} :
    holeEntryBool k₀ a b = true ↔
      (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = k₀ ∧ b = k₀) ∨ (1 ≤ a ∧ b = a + 1) ∨ (1 ≤ b ∧ a = b + 1) := by
  simp only [holeEntryBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc]

private lemma holeEntryBool_eq_false_iff {k₀ a b : ℕ} :
    holeEntryBool k₀ a b = false ↔
      ¬ ((a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
        (a = k₀ ∧ b = k₀) ∨ (1 ≤ a ∧ b = a + 1) ∨ (1 ≤ b ∧ a = b + 1)) := by
  rw [Bool.eq_false_iff, ne_eq, holeEntryBool_eq_true_iff]

private lemma holeEntryBool_symm (k₀ a b : ℕ) :
    holeEntryBool k₀ a b = holeEntryBool k₀ b a := by
  apply Bool.eq_iff_iff.mpr
  rw [holeEntryBool_eq_true_iff, holeEntryBool_eq_true_iff]
  tauto

private lemma holeEntryBool_row_sum (k₀ : ℕ) (hk₀ : 2 ≤ k₀) (i : Fin (k₀ + 1)) :
    ∑ j : Fin (k₀ + 1), (if holeEntryBool k₀ i.val j.val then (1 : ℤ) else 0) = 2 := by
  have hi_le : i.val ≤ k₀ := Nat.lt_succ_iff.mp i.isLt
  let n₁ : ℕ := if i.val = 0 then 0 else i.val - 1
  let n₂ : ℕ := if i.val = k₀ then k₀ else i.val + 1
  let p₁ : Fin (k₀ + 1) := ⟨n₁, by dsimp only [n₁]; split_ifs <;> omega⟩
  let p₂ : Fin (k₀ + 1) := ⟨n₂, by dsimp only [n₂]; split_ifs <;> omega⟩
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hv : n₁ = n₂ := congrArg Fin.val h
    dsimp only [n₁, n₂] at hv; split_ifs at hv <;> omega
  have hiff : ∀ j : Fin (k₀ + 1), holeEntryBool k₀ i.val j.val = true ↔ j = p₁ ∨ j = p₂ :=
      fun j ↦ by
    rw [holeEntryBool_eq_true_iff]; simp only [Fin.ext_iff, p₁, p₂, n₁, n₂]; split_ifs <;> omega
  have hs := Finset.sum_sdiff (s₁ := ({p₁, p₂} : Finset (Fin (k₀ + 1)))) (Finset.subset_univ _)
    (f := fun j : Fin (k₀ + 1) ↦ if holeEntryBool k₀ i.val j.val then (1 : ℤ) else 0)
  have hpair : ∑ j ∈ ({p₁, p₂} : Finset (Fin (k₀ + 1))),
      (if holeEntryBool k₀ i.val j.val then (1 : ℤ) else 0) = 2 := by
    rw [Finset.sum_pair hne, (hiff p₁).mpr (Or.inl rfl), (hiff p₂).mpr (Or.inr rfl)]; norm_num
  have hrest : ∑ j ∈ Finset.univ \ ({p₁, p₂} : Finset (Fin (k₀ + 1))),
      (if holeEntryBool k₀ i.val j.val then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [Bool.eq_false_iff.mpr (mt (hiff j).mp (not_or.mpr hj.2))]; rfl
  rw [← hs, hrest, zero_add, hpair]

private lemma holeEntryBool_exists_diff {k₀ x y : ℕ} (hk₀ : 2 ≤ k₀) (hxy : x < y) (hy : y ≤ k₀) :
    ∃ t ≤ k₀, holeEntryBool k₀ t x ≠ holeEntryBool k₀ t y := by
  rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hxpos
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxy) with rfl | hy2
    · refine ⟨2, hk₀, ?_⟩
      have h0 : holeEntryBool k₀ 2 0 = false := by rw [holeEntryBool_eq_false_iff]; omega
      have h1 : holeEntryBool k₀ 2 1 = true := by rw [holeEntryBool_eq_true_iff]; omega
      rw [h0, h1]; decide
    · refine ⟨0, by omega, ?_⟩
      have h0 : holeEntryBool k₀ 0 0 = true := by rw [holeEntryBool_eq_true_iff]; omega
      have h1 : holeEntryBool k₀ 0 y = false := by rw [holeEntryBool_eq_false_iff]; omega
      rw [h0, h1]; decide
  · by_cases h12 : x = 1 ∧ y = 2
    · rcases h12 with ⟨rfl, rfl⟩
      refine ⟨0, by omega, ?_⟩
      have h0 : holeEntryBool k₀ 0 1 = true := by rw [holeEntryBool_eq_true_iff]; omega
      have h1 : holeEntryBool k₀ 0 2 = false := by rw [holeEntryBool_eq_false_iff]; omega
      rw [h0, h1]; decide
    · refine ⟨x - 1, by omega, ?_⟩
      have h0 : holeEntryBool k₀ (x - 1) x = true := by rw [holeEntryBool_eq_true_iff]; omega
      have h1 : holeEntryBool k₀ (x - 1) y = false := by rw [holeEntryBool_eq_false_iff]; omega
      rw [h0, h1]; decide

/-- Every doubly lexical, totally balanced `{0, 1}`-matrix is $\Gamma$-free. -/
theorem IsTotallyBalanced.isGammaFree_of_isDoublyLexical {p q : ℕ}
    {M : Matrix (Fin p) (Fin q) ℤ} (htb : M.IsTotallyBalanced) (hlex : M.IsDoublyLexical) :
    M.IsGammaFree := by
  classical
  refine ⟨htb.1, fun r₀ r₁ c₀ c₁ hr₀₁ hc₀₁ h00 h01 h10 ↦ ?_⟩
  by_contra h11_ne
  have h11 : M r₁ c₁ = 0 := (htb.1 r₁ c₁).resolve_right h11_ne
  let ch := gammaChain M htb.1 hlex r₀ r₁ c₀ c₁
  let r : ℕ → Fin p := fun k ↦ (ch k).1
  let c : ℕ → Fin q := fun k ↦ (ch k).2
  have hinv : ∀ k : ℕ, (∀ t, 1 ≤ t → t ≤ k → M (r t) (c t) = 0) →
      r k < r (k + 1) ∧ c k < c (k + 1) ∧ M (r k) (c (k + 1)) = 1 ∧ M (r (k + 1)) (c k) = 1 ∧
        ∀ t < k, r t < r (t + 1) ∧ c t < c (t + 1) ∧
          M (r t) (c (t + 2)) = 0 ∧ M (r (t + 1)) (c (t + 2)) = 1 ∧
          (∀ j, c (t + 2) < j → M (r t) j = M (r (t + 1)) j) ∧
          M (r (t + 2)) (c t) = 0 ∧ M (r (t + 2)) (c (t + 1)) = 1 ∧
          ∀ i, r (t + 2) < i → M i (c t) = M i (c (t + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hr₀₁, hc₀₁, h01, h10, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hzero
      obtain ⟨hrk, hck, hrc, hcr, hprev⟩ :=
        ih fun t ht1 htk ↦ hzero t ht1 (Nat.le_succ_of_le htk)
      have hk1_zero : M (r (k + 1)) (c (k + 1)) = 0 := hzero (k + 1) (Nat.le_add_left 1 k) le_rfl
      have hc_spec := nextColOfLex_spec htb.1 hlex hrk hrc hk1_zero
      have hr_spec := nextRowOfLex_spec htb.1 hlex hck hcr hk1_zero
      have hrc2 : r (k + 2) = nextRowOfLex M htb.1 hlex (c k) (c (k + 1)) (r (k + 1)) :=
        congrArg Prod.fst (gammaChain_succ_succ M htb.1 hlex r₀ r₁ c₀ c₁ k)
      have hcc2 : c (k + 2) = nextColOfLex M htb.1 hlex (r k) (r (k + 1)) (c (k + 1)) :=
        congrArg Prod.snd (gammaChain_succ_succ M htb.1 hlex r₀ r₁ c₀ c₁ k)
      rw [← hrc2] at hr_spec
      rw [← hcc2] at hc_spec
      refine ⟨hr_spec.1, hc_spec.1, hc_spec.2.2.1, hr_spec.2.2.1, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact hprev t hlt
      · exact ⟨hrk, hck, hc_spec.2.1, hc_spec.2.2.1, hc_spec.2.2.2,
          hr_spec.2.1, hr_spec.2.2.1, hr_spec.2.2.2⟩
  have hterm : ∃ k : ℕ, 2 ≤ k ∧ M (r k) (c k) = 1 := by
    by_contra hno; push Not at hno
    have hzero_all : ∀ k t, 1 ≤ t → t ≤ k → M (r t) (c t) = 0 := fun k t ht1 _ ↦ by
      rcases eq_or_lt_of_le ht1 with rfl | ht2
      · exact h11
      · exact (htb.1 (r t) (c t)).resolve_right (hno t ht2)
    have hmono : ∀ t ≤ p, t ≤ (r t : ℕ) := fun t ht ↦ by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t iht =>
        have hlt : (r t : ℕ) < (r (t + 1) : ℕ) := (hinv t (hzero_all t)).1
        have hle := iht (Nat.le_of_succ_le ht)
        omega
    have hlt_p : (r p : ℕ) < p := (r p).isLt
    have hge_p : p ≤ (r p : ℕ) := hmono p le_rfl
    omega
  let k₀ : ℕ := Nat.find hterm
  have hk₀_spec : 2 ≤ k₀ ∧ M (r k₀) (c k₀) = 1 := Nat.find_spec hterm
  have hk₀_ge : 2 ≤ k₀ := hk₀_spec.1
  have hk₀_one : M (r k₀) (c k₀) = 1 := hk₀_spec.2
  have hk₀_zeros : ∀ t, 1 ≤ t → t ≤ k₀ - 1 → M (r t) (c t) = 0 := fun t ht1 htk ↦ by
    rcases eq_or_lt_of_le ht1 with rfl | ht2
    · exact h11
    · refine (htb.1 (r t) (c t)).resolve_right fun h1 ↦ ?_
      have hle : k₀ ≤ t := Nat.find_min' hterm ⟨ht2, h1⟩
      omega
  obtain ⟨hr_last, hc_last, -, -, hchain⟩ := hinv (k₀ - 1) hk₀_zeros
  have hr_step : ∀ t < k₀, r t < r (t + 1) := fun t ht ↦ by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | rfl
    · exact (hchain t hlt).1
    · exact hr_last
  have hc_step : ∀ t < k₀, c t < c (t + 1) := fun t ht ↦ by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | rfl
    · exact (hchain t hlt).2.1
    · exact hc_last
  have hr_strict : ∀ ⦃a b : ℕ⦄, a < b → b ≤ k₀ → r a < r b := fun a b hab hbk ↦ by
    induction b with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
      have hs := hr_step b (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hab' | rfl
      · exact (ih hab' (Nat.le_of_succ_le hbk)).trans hs
      · exact hs
  have hc_strict : ∀ ⦃a b : ℕ⦄, a < b → b ≤ k₀ → c a < c b := fun a b hab hbk ↦ by
    induction b with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
      have hs := hc_step b (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hab' | rfl
      · exact (ih hab' (Nat.le_of_succ_le hbk)).trans hs
      · exact hs
  let R : Matrix (Fin (k₀ + 1)) (Fin (k₀ + 1)) ℤ :=
    M.submatrix (fun i ↦ r i.val) (fun j ↦ c j.val)
  have hcol_gap : ∀ {s b : ℕ}, s + 2 ≤ b → b ≤ k₀ → M (r s) (c b) = 0 := by
    intro s b hsb hb
    have h_ind : ∀ d, s + 2 + d ≤ b → M (r s) (c b) = M (r (s + d)) (c b) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ihd =>
        have ht_lt : s + d < k₀ - 1 := by omega
        have hcb : c (s + d + 2) < c b := hc_strict (by omega) hb
        have heq := (hchain (s + d) ht_lt).2.2.2.2.1 (c b) hcb
        rw [ihd (by omega), heq, show s + d + 1 = s + (d + 1) by omega]
    have hlink := h_ind (b - 2 - s) (by omega)
    have hbot := (hchain (b - 2) (by omega)).2.2.1
    rw [show s + (b - 2 - s) = b - 2 by omega] at hlink
    rw [show b - 2 + 2 = b by omega] at hbot
    exact hlink.trans hbot
  have hrow_gap : ∀ {s a : ℕ}, s + 2 ≤ a → a ≤ k₀ → M (r a) (c s) = 0 := by
    intro s a hsa ha
    have h_ind : ∀ d, s + 2 + d ≤ a → M (r a) (c s) = M (r a) (c (s + d)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ihd =>
        have ht_lt : s + d < k₀ - 1 := by omega
        have hra : r (s + d + 2) < r a := hr_strict (by omega) ha
        have heq := (hchain (s + d) ht_lt).2.2.2.2.2.2.2 (r a) hra
        rw [ihd (by omega), heq, show s + d + 1 = s + (d + 1) by omega]
    have hlink := h_ind (a - 2 - s) (by omega)
    have hbot := (hchain (a - 2) (by omega)).2.2.2.2.2.1
    rw [show s + (a - 2 - s) = a - 2 by omega] at hlink
    rw [show a - 2 + 2 = a by omega] at hbot
    exact hlink.trans hbot
  have hR_val : ∀ a b : Fin (k₀ + 1),
      R a b = if holeEntryBool k₀ a.val b.val then 1 else 0 := by
    intro a b
    dsimp only [R, submatrix_apply]
    have ha_le : a.val ≤ k₀ := Nat.lt_succ_iff.mp a.isLt
    have hb_le : b.val ≤ k₀ := Nat.lt_succ_iff.mp b.isLt
    rcases lt_trichotomy a.val b.val with hab | hab | hba
    · by_cases hb_eq : b.val = a.val + 1
      · by_cases ha0 : a.val = 0
        · have hb1 : b.val = 1 := by omega
          have hp : holeEntryBool k₀ a.val b.val = true :=
            holeEntryBool_eq_true_iff.mpr (Or.inr (Or.inl ⟨ha0, hb1⟩))
          rw [hp, ha0, hb1]; exact h01
        · have hp : holeEntryBool k₀ a.val b.val = true :=
            holeEntryBool_eq_true_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hb_eq⟩)))))
          rw [hp]
          have h1 := (hchain (a.val - 1) (by omega)).2.2.2.1
          simpa [show a.val - 1 + 1 = a.val by omega, show a.val - 1 + 2 = b.val by omega] using h1
      · have hnp : holeEntryBool k₀ a.val b.val = false := by
          rw [holeEntryBool_eq_false_iff]; omega
        rw [hnp]; exact hcol_gap (by omega) hb_le
    · rw [hab]
      rcases eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hbpos
      · have hp : holeEntryBool k₀ b.val b.val = true :=
          holeEntryBool_eq_true_iff.mpr (Or.inl ⟨hb0.symm, hb0.symm⟩)
        rw [hp, ← hb0]; exact h00
      · rcases eq_or_lt_of_le hb_le with hbk | hblt
        · have hp : holeEntryBool k₀ b.val b.val = true :=
            holeEntryBool_eq_true_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbk, hbk⟩))))
          rw [hp, hbk]; exact hk₀_one
        · have hnp : holeEntryBool k₀ b.val b.val = false := by
            rw [holeEntryBool_eq_false_iff]; omega
          rw [hnp]; exact hk₀_zeros b.val hbpos (by omega)
    · by_cases ha_eq : a.val = b.val + 1
      · by_cases hb0 : b.val = 0
        · have ha1 : a.val = 1 := by omega
          have hp : holeEntryBool k₀ a.val b.val = true :=
            holeEntryBool_eq_true_iff.mpr (Or.inr (Or.inr (Or.inl ⟨ha1, hb0⟩)))
          rw [hp, ha1, hb0]; exact h10
        · have hp : holeEntryBool k₀ a.val b.val = true :=
            holeEntryBool_eq_true_iff.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ha_eq⟩)))))
          rw [hp]
          have h1 := (hchain (b.val - 1) (by omega)).2.2.2.2.2.2.1
          simpa [show b.val - 1 + 1 = b.val by omega, show b.val - 1 + 2 = a.val by omega] using h1
      · have hnp : holeEntryBool k₀ a.val b.val = false := by
          rw [holeEntryBool_eq_false_iff]; omega
        rw [hnp]; exact hrow_gap (by omega) ha_le
  have hrow_sum (i : Fin (k₀ + 1)) : ∑ j : Fin (k₀ + 1), R i j = 2 := by
    simp_rw [hR_val]; exact holeEntryBool_row_sum k₀ hk₀_ge i
  have hcol_sum (j : Fin (k₀ + 1)) : ∑ i : Fin (k₀ + 1), R i j = 2 := by
    simp_rw [hR_val, holeEntryBool_symm k₀ _ _]
    exact holeEntryBool_row_sum k₀ hk₀_ge j
  have hcol_dist : ∀ a b, a ≠ b → (fun i ↦ R i a) ≠ (fun i ↦ R i b) := by
    intro a b hab heq
    have hchk {x y : ℕ} (hxy : x < y) (hy : y ≤ k₀)
        (heq_xy : ∀ t : Fin (k₀ + 1), R t ⟨x, by omega⟩ = R t ⟨y, by omega⟩) : False := by
      obtain ⟨t, ht, hne⟩ := holeEntryBool_exists_diff hk₀_ge hxy hy
      have hv := heq_xy ⟨t, by omega⟩
      rw [hR_val, hR_val] at hv
      cases htx : holeEntryBool k₀ t x <;> cases hty : holeEntryBool k₀ t y <;>
        simp_all
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hxy | hyx
    · exact hchk hxy (Nat.lt_succ_iff.mp b.isLt) fun t ↦ congrFun heq t
    · exact hchk hyx (Nat.lt_succ_iff.mp a.isLt) fun t ↦ (congrFun heq t).symm
  have hr_inj : Function.Injective (fun i : Fin (k₀ + 1) ↦ r i.val) := fun a b hab ↦ by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim ((hr_strict h (Nat.lt_succ_iff.mp b.isLt)).ne hab)
    · exact Fin.ext h
    · exact False.elim ((hr_strict h (Nat.lt_succ_iff.mp a.isLt)).ne' hab)
  have hc_inj : Function.Injective (fun j : Fin (k₀ + 1) ↦ c j.val) := fun a b hab ↦ by
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim ((hc_strict h (Nat.lt_succ_iff.mp b.isLt)).ne hab)
    · exact Fin.ext h
    · exact False.elim ((hc_strict h (Nat.lt_succ_iff.mp a.isLt)).ne' hab)
  exact htb.2 (k₀ + 1) (by omega) (fun i ↦ r i.val) (fun j ↦ c j.val) hr_inj hc_inj
    hcol_dist hrow_sum hcol_sum

/-- **Lubiw's characterization theorem**: a matrix `M : Matrix (Fin p) (Fin q) ℤ` is totally
balanced if and only if there exist row and column permutations `(σ, τ)` such that
`M.submatrix σ τ` is $\Gamma$-free. -/
theorem isTotallyBalanced_iff_exists_perm_isGammaFree {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℤ) :
    M.IsTotallyBalanced ↔
      ∃ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)), (M.submatrix σ τ).IsGammaFree := by
  constructor
  · intro htb
    obtain ⟨σ, τ, hlex⟩ := exists_perm_isDoublyLexical M
    exact ⟨σ, τ, (htb.submatrix σ τ).isGammaFree_of_isDoublyLexical hlex⟩
  · rintro ⟨σ, τ, hgf⟩
    have htb : (M.submatrix σ τ).IsTotallyBalanced := hgf.isTotallyBalanced
    have heq : M = (M.submatrix σ τ).submatrix σ.symm τ.symm := by ext i j; simp
    rw [heq]
    exact htb.submatrix σ.symm τ.symm

end Lubiw

/-! ### Fulkerson–Hoffman–Oppenheim extreme-point integrality -/

section FulkersonHoffmanOppenheim

/-- The set-partitioning equality polyhedron
`{x : n → ℝ | (∀ j, 0 ≤ x j) ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = 1}`. -/
def setPartitionPolyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℤ) : Set (n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = 1}

/-- Definitional unfolding of `Matrix.setPartitionPolyhedron`. -/
lemma setPartitionPolyhedron_def {m n : Type*} [Fintype n] (A : Matrix m n ℤ) :
    A.setPartitionPolyhedron =
      {x | (∀ j, 0 ≤ x j) ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = 1} :=
  rfl

/-- Membership in `Matrix.setPartitionPolyhedron`. -/
@[simp, grind =]
lemma mem_setPartitionPolyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℤ}
    {x : n → ℝ} :
    x ∈ A.setPartitionPolyhedron ↔
      (∀ j, 0 ≤ x j) ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x = 1 :=
  Iff.rfl

private lemma setPartitionPolyhedron_eq_halfspacePolyhedron {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) :
    A.setPartitionPolyhedron =
      ((fromRows (fromRows A (-A)) (-(1 : Matrix n n ℤ))).map
        (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim (Sum.elim (fun _ : m ↦ (1 : ℤ)) (fun _ : m ↦ (-1 : ℤ)))
          (fun _ : n ↦ (0 : ℤ)) k : ℤ) : ℝ)) := by
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  have hmul (x : n → ℝ) (k : (m ⊕ m) ⊕ n) :
      (((fromRows (fromRows A (-A)) (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ)) *ᵥ x) k =
        match k with
        | Sum.inl (Sum.inl i) => (A_ℝ *ᵥ x) i
        | Sum.inl (Sum.inr i) => -(A_ℝ *ᵥ x) i
        | Sum.inr j => -x j := by
    rcases k with (i | i) | j
    · rfl
    · simp [A_ℝ, mulVec, dotProduct]
    · simp [mulVec, dotProduct, Matrix.one_apply, apply_ite]
  ext x
  rw [mem_setPartitionPolyhedron_iff, mem_halfspacePolyhedron_iff, Pi.le_def]
  simp only [Sum.forall, hmul, Sum.elim_inl, Sum.elim_inr, Int.cast_one, Int.cast_neg,
    Int.cast_zero, neg_le_neg_iff, neg_nonpos]
  exact ⟨fun ⟨hx0, hAx⟩ ↦ ⟨⟨fun i ↦ (congrFun hAx i).le, fun i ↦ (congrFun hAx i).ge⟩, hx0⟩,
    fun ⟨⟨hle, hge⟩, hx0⟩ ↦ ⟨hx0, funext fun i ↦ le_antisymm (hle i) (hge i)⟩⟩

private lemma eq_one_of_isGammaFree_mulVec_eq_one {k : ℕ} :
    ∀ {M : Matrix (Fin k) (Fin k) ℤ} {x : Fin k → ℝ},
      M.IsGammaFree → M.det ≠ 0 → (∀ j, 0 < x j) →
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = 1 → x = 1 := by
  induction k with
  | zero =>
    intro M x _ _ _ _
    ext j
    exact Fin.elim0 j
  | succ k ih =>
    intro M x hM hdet hxpos hMx
    have hnonneg : ∀ i j, 0 ≤ M i j := fun i j ↦ by rcases hM.1 i j with h | h <;> omega
    have hcol0_ne : ∃ i₀ : Fin (k + 1), M i₀ 0 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hdet
      rw [Matrix.det_succ_column_zero]
      simp [hzero]
    rcases hcol0_ne with ⟨i₀, hi₀⟩
    have hi₀_one : M i₀ 0 = 1 := (hM.1 i₀ 0).resolve_left hi₀
    have hcol0_uniq : ∀ i ≠ i₀, M i 0 = 0 := by
      intro i hine
      by_contra hi_ne
      have hi_one : M i 0 = 1 := (hM.1 i 0).resolve_left hi_ne
      have hpair_le (r₁ r₂ : Fin (k + 1)) (hr : r₁ < r₂) (hr₁ : M r₁ 0 = 1) (hr₂ : M r₂ 0 = 1) :
          False := by
        have hsub : ∀ j : Fin (k + 1), M r₁ j ≤ M r₂ j := fun j ↦ by
          rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hjpos
          · rw [hr₁, hr₂]
          · rcases hM.1 r₁ j with h | h
            · rw [h]; exact hnonneg r₂ j
            · rw [h, hM.2 hr hjpos hr₁ h hr₂]
        have hrows_ne : (fun j ↦ M r₁ j) ≠ (fun j ↦ M r₂ j) := fun heq ↦
          hdet (Matrix.det_zero_of_row_eq hr.ne heq)
        have hex_diff : ∃ j₀ : Fin (k + 1), M r₁ j₀ = 0 ∧ M r₂ j₀ = 1 := by
          by_contra hno; push Not at hno
          apply hrows_ne; ext j
          have hle := hsub j
          rcases hM.1 r₁ j with h1 | h1 <;> rcases hM.1 r₂ j with h2 | h2
          · rw [h1, h2]
          · exact False.elim (hno j h1 h2)
          · omega
          · rw [h1, h2]
        rcases hex_diff with ⟨j₀, hj1, hj2⟩
        have hlt_sum :
            ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) r₁ <
              ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) r₂ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hsub j)) (hxpos j).le
          · rw [hj1, hj2, Int.cast_zero, Int.cast_one, zero_mul, one_mul]
            exact hxpos j₀
        have hr1_eq := congrFun hMx r₁
        have hr2_eq := congrFun hMx r₂
        rw [Pi.one_apply] at hr1_eq hr2_eq
        linarith
      rcases lt_or_gt_of_ne hine with hlt | hlt
      · exact hpair_le i i₀ hlt hi_one hi₀_one
      · exact hpair_le i₀ i hlt hi₀_one hi_one
    let M' : Matrix (Fin k) (Fin k) ℤ := M.submatrix i₀.succAbove Fin.succ
    let x' : Fin k → ℝ := x ∘ Fin.succ
    have hM'_gf : M'.IsGammaFree :=
      hM.submatrix_mono (Fin.strictMono_succAbove i₀) Fin.strictMono_succ
    have hM'_det : M'.det ≠ 0 := by
      intro h0
      apply hdet
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = i₀
      · rw [hi]; change (-1 : ℤ) ^ (i₀ : ℕ) * M i₀ 0 * M'.det = 0; rw [h0, mul_zero]
      · rw [hcol0_uniq i hi, mul_zero, zero_mul]
    have hM'x' : (M'.map (Int.cast : ℤ → ℝ)) *ᵥ x' = 1 := by
      ext i
      have hrow := congrFun hMx (i₀.succAbove i)
      simp only [M', x', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        Function.comp_apply, Pi.one_apply] at hrow ⊢
      rw [Fin.sum_univ_succ, hcol0_uniq (i₀.succAbove i) (Fin.succAbove_ne i₀ i), Int.cast_zero,
        zero_mul, zero_add] at hrow
      exact hrow
    have hx'1 : x' = 1 := ih hM'_gf hM'_det (fun j ↦ hxpos (Fin.succ j)) hM'x'
    have hx'1_apply (j : Fin k) : x (Fin.succ j) = 1 := congrFun hx'1 j
    have hrow_i₀ := congrFun hMx i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.one_apply] at hrow_i₀
    rw [Fin.sum_univ_succ, hi₀_one, Int.cast_one, one_mul] at hrow_i₀
    have htail_eq : ∑ j : Fin k, (M i₀ (Fin.succ j) : ℝ) * x (Fin.succ j) =
        ∑ j : Fin k, (M i₀ (Fin.succ j) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx'1_apply j, mul_one]
    rw [htail_eq] at hrow_i₀
    have htail_int_le : ∑ j : Fin k, M i₀ (Fin.succ j) = 0 := by
      have hlt1_int : ∑ j : Fin k, M i₀ (Fin.succ j) < 1 := by
        exact_mod_cast (by linarith [hxpos 0] : (∑ j : Fin k, (M i₀ (Fin.succ j) : ℝ)) < 1)
      have hnonneg_int : 0 ≤ ∑ j : Fin k, M i₀ (Fin.succ j) :=
        Finset.sum_nonneg fun j _ ↦ hnonneg i₀ (Fin.succ j)
      omega
    have htail_real_zero : ∑ j : Fin k, (M i₀ (Fin.succ j) : ℝ) = 0 := by
      exact_mod_cast htail_int_le
    have hx0_one : x 0 = 1 := by linarith
    ext j
    exact Fin.cases hx0_one hx'1_apply j

/-- **Fulkerson–Hoffman–Oppenheim `{0, 1}` extreme-point theorem**: if `A : Matrix m n ℤ` is
totally balanced over finite index types `m` and `n`, then every extreme point `x` of
`{x : n → ℝ | (∀ j, 0 ≤ x j) ∧ A *ᵥ x = 1}` has every entry equal to `0` or `1`. -/
theorem IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_zeroOne
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsTotallyBalanced) :
    ∀ x ∈ Set.extremePoints ℝ A.setPartitionPolyhedron, ∀ j, x j = 0 ∨ x j = 1 := by
  classical
  intro x hx
  have hmem := setPartitionPolyhedron_eq_halfspacePolyhedron A ▸ hx
  rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hmem
  obtain ⟨hx_in, hker⟩ := hmem
  have hxP : x ∈ A.setPartitionPolyhedron := by
    rw [setPartitionPolyhedron_eq_halfspacePolyhedron]; exact hx_in
  obtain ⟨hx_nonneg, hx_eq⟩ := hxP
  let S := {j : n // 0 < x j}
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let M_st : Matrix ((m ⊕ m) ⊕ n) n ℝ :=
    (fromRows (fromRows A (-A)) (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ)
  have hM_st (y : n → ℝ) (k : (m ⊕ m) ⊕ n) :
      (M_st *ᵥ y) k =
        match k with
        | Sum.inl (Sum.inl i) => (A_ℝ *ᵥ y) i
        | Sum.inl (Sum.inr i) => -(A_ℝ *ᵥ y) i
        | Sum.inr j => -y j := by
    rcases k with (i | i) | j
    · rfl
    · simp [M_st, A_ℝ, mulVec, dotProduct]
    · simp [M_st, mulVec, dotProduct, Matrix.one_apply, apply_ite]
  have hS_inj : ∀ w : S → ℝ, (A_ℝ.submatrix id Subtype.val) *ᵥ w = 0 → w = 0 := by
    intro w hw
    let wExt : n → ℝ := fun j ↦ if h : 0 < x j then w ⟨j, h⟩ else 0
    have hw_mul (i : m) : (A_ℝ *ᵥ wExt) i = 0 := by
      have hwi := congrFun hw i
      have hsum_eq :
          ∑ j : n, A_ℝ i j * wExt j = ∑ j : S, A_ℝ i j.val * w j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < x j)]
        have hz :
            ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < x j), A_ℝ i j * wExt j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hwz : wExt j = 0 :=
              dite_eq_right_iff.mpr fun hp ↦ False.elim ((Finset.mem_filter.mp hj).2 hp)
            rw [hwz, mul_zero]
        rw [hz, add_zero]
        symm
        refine Finset.sum_bij (fun s _ ↦ s.val)
          (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun s _ ↦ by simp [wExt, s.property])
      change ∑ j : n, A_ℝ i j * wExt j = 0
      rw [hsum_eq]
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hwi
    have hwExt0 : wExt = 0 := by
      apply hker wExt
      intro k hk
      change (M_st *ᵥ x) k = _ at hk
      change (M_st *ᵥ wExt) k = 0
      rw [hM_st] at hk ⊢
      rcases k with (i | i) | j
      · exact hw_mul i
      · exact neg_eq_zero.mpr (hw_mul i)
      · simp only [Sum.elim_inr, Int.cast_zero] at hk
        have hj_not : ¬ 0 < x j := by linarith
        have hwz : wExt j = 0 := dite_eq_right_iff.mpr fun hp ↦ False.elim (hj_not hp)
        exact neg_eq_zero.mpr hwz
    ext ⟨j, hj⟩
    simpa [wExt, hj] using congrFun hwExt0 j
  let B_ℝ : Matrix m S ℝ := A_ℝ.submatrix id Subtype.val
  let v : m → (S → ℝ) := fun i ↦ B_ℝ i
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : S → ℝ := fun j ↦ φ (Pi.single j 1)
    have hdot (u : S → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw_zero : w = 0 := hS_inj w (funext fun i ↦ by
      change B_ℝ i ⬝ᵥ w = 0
      rw [hdot (B_ℝ i)]
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨i, rfl⟩)))
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  rw [hspan_v] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (S → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card S = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ S), Module.finrank_eq_card_basis b_κ]
  let k : ℕ := Fintype.card S
  let eκ : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard.symm).symm
  let eS : Fin k ≃ S := (Fintype.equivFin S).symm
  let f : Fin k → m := fun i ↦ a (eκ i)
  let g : Fin k → n := fun j ↦ (eS j).val
  let B : Matrix (Fin k) (Fin k) ℤ := A.submatrix f g
  have hB_tb : B.IsTotallyBalanced := hA.submatrix f g
  obtain ⟨σ, τ, hM_gf⟩ := (isTotallyBalanced_iff_exists_perm_isGammaFree B).mp hB_tb
  let M : Matrix (Fin k) (Fin k) ℤ := B.submatrix σ τ
  let xM : Fin k → ℝ := fun j ↦ x (g (τ j))
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    have hdet_real : (B.map (Int.cast : ℤ → ℝ)).det = 0 := by
      have hm := (Int.castRingHom ℝ).map_det B
      rw [h0, map_zero] at hm
      simpa using hm.symm
    have hdetT : (B.map (Int.cast : ℤ → ℝ))ᵀ.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet_real
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hcomb : ∑ i : Fin k, u i • b_κ (eκ i) = 0 := by
      ext s
      let j : Fin k := eS.symm s
      have hsj : (eS j).val = s.val := congrArg Subtype.val (eS.apply_symm_apply s)
      have huj := congrFun hu0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, B,
        Matrix.submatrix_apply, f, g, hsj] at huj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b_κ,
        Module.Basis.mk_apply, Function.comp_apply, v, B_ℝ, A_ℝ, Matrix.submatrix_apply,
        Matrix.map_apply, id_eq]
      simpa [mul_comm] using huj
    have hu_zero_k : ∀ i : Fin k, u i = 0 := fun i ↦
      linearIndependent_iff'.mp (b_κ.reindex eκ.symm).linearIndependent Finset.univ u
        (by simpa using hcomb) i (Finset.mem_univ i)
    exact hu_ne (funext hu_zero_k)
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hB_det_ne
    have habs : |M.det| = |B.det| := by simp [M]
    rw [h0, abs_zero] at habs
    exact abs_eq_zero.mp habs.symm
  have hxM_pos : ∀ j, 0 < xM j := fun j ↦ (eS (τ j)).property
  have hMxM : (M.map (Int.cast : ℤ → ℝ)) *ᵥ xM = 1 := by
    ext i
    have hrow := congrFun hx_eq (f (σ i))
    simp only [M, B, xM, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Pi.one_apply] at hrow ⊢
    rw [← hrow]
    have hsum_split :
        ∑ j : n, (A (f (σ i)) j : ℝ) * x j = ∑ j : S, (A (f (σ i)) j.val : ℝ) * x j.val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < x j)]
      have hzero_part :
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < x j), (A (f (σ i)) j : ℝ) * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hxj : x j = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hx_nonneg j)
          rw [hxj, mul_zero]
      rw [hzero_part, add_zero]
      symm
      refine Finset.sum_bij (fun s _ ↦ s.val)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_split]
    exact Equiv.sum_comp (τ.trans eS) (fun s : S ↦ (A (f (σ i)) s.val : ℝ) * x s.val)
  have hxM_one : xM = 1 := eq_one_of_isGammaFree_mulVec_eq_one hM_gf hM_det hxM_pos hMxM
  intro j
  by_cases hj : 0 < x j
  · right
    let j' : Fin k := τ.symm (eS.symm ⟨j, hj⟩)
    simpa [xM, g, j'] using congrFun hxM_one j'
  · left
    exact le_antisymm (not_lt.mp hj) (hx_nonneg j)

/-- **Fulkerson–Hoffman–Oppenheim extreme-point integrality**: if `A : Matrix m n ℤ` is totally
balanced over finite index types `m` and `n`, then every extreme point of
`A.setPartitionPolyhedron` belongs to `intPoints n`. -/
theorem IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsTotallyBalanced) :
    Set.extremePoints ℝ A.setPartitionPolyhedron ⊆ intPoints n := by
  intro x hx
  have h01 := hA.extremePoints_setPartitionPolyhedron_subset_zeroOne x hx
  refine mem_intPoints_iff.mpr fun j ↦ ?_
  rcases h01 j with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

/-- **Integer-hull exactness for totally balanced set-partitioning polytopes**: when
`A : Matrix m n ℤ` is totally balanced and every column of `A` contains at least one nonzero entry
(so `P` is bounded inside `[0, 1]^n`), `integerHull A.setPartitionPolyhedron` equals
`A.setPartitionPolyhedron`. -/
theorem IsTotallyBalanced.integerHull_setPartitionPolyhedron_eq
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsTotallyBalanced)
    (hcol : ∀ j : n, ∃ i : m, A i j = 1) :
    integerHull A.setPartitionPolyhedron = A.setPartitionPolyhedron := by
  classical
  have hsub : A.setPartitionPolyhedron ⊆ Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨hx0, hx1⟩ j -
    refine ⟨hx0 j, ?_⟩
    obtain ⟨i, hij⟩ := hcol j
    have hle : x j ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      have hterm : x j = (A i j : ℝ) * x j := by rw [hij, Int.cast_one, one_mul]
      rw [hterm]
      refine Finset.single_le_sum (f := fun t : n ↦ (A i t : ℝ) * x t) (fun t _ ↦ ?_)
        (Finset.mem_univ j)
      rcases hA.1 i t with ht | ht
      · rw [ht, Int.cast_zero, zero_mul]
      · rw [ht, Int.cast_one, one_mul]; exact hx0 t
    have heq := congrFun hx1 i
    rw [Pi.one_apply] at heq
    linarith
  have hbdd : Bornology.IsBounded A.setPartitionPolyhedron :=
    (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset hsub
  have hconv : Convex ℝ A.setPartitionPolyhedron := by
    rw [setPartitionPolyhedron_eq_halfspacePolyhedron]
    exact convex_halfspacePolyhedron _ _
  have hconv_ext :
      convexHull ℝ (Set.extremePoints ℝ A.setPartitionPolyhedron) = A.setPartitionPolyhedron := by
    rw [setPartitionPolyhedron_eq_halfspacePolyhedron] at hbdd ⊢
    exact convexHull_extremePoints_halfspacePolyhedron hbdd
  refine Set.Subset.antisymm (integerHull_subset_of_convex hconv) ?_
  calc
    A.setPartitionPolyhedron = convexHull ℝ (Set.extremePoints ℝ A.setPartitionPolyhedron) :=
      hconv_ext.symm
    _ ⊆ convexHull ℝ (A.setPartitionPolyhedron ∩ intPoints n) :=
      convexHull_mono (Set.subset_inter extremePoints_subset
        hA.extremePoints_setPartitionPolyhedron_subset_intPoints)
    _ = integerHull A.setPartitionPolyhedron := (integerHull_def _).symm

end FulkersonHoffmanOppenheim

/-! ### Positive and negative separation witnesses on `Fin 3` -/

section Witnesses

/-- A `3 × 3` $\Gamma$-free `{0, 1}`-matrix with entries `1` at
`(0,0)`, `(1,0)`, `(1,1)`, `(2,1)`, and `(2,2)`. -/
def gammaFreeExampleThree : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `Matrix.gammaFreeExampleThree`. -/
lemma gammaFreeExampleThree_def :
    gammaFreeExampleThree = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `Matrix.gammaFreeExampleThree` is $\Gamma$-free. -/
theorem isGammaFree_gammaFreeExampleThree : gammaFreeExampleThree.IsGammaFree := by
  refine ⟨fun i j ↦ ?_, fun r₁ r₂ c₁ c₂ hr hc h11 h12 h21 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [gammaFreeExampleThree]
  · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      simp_all [gammaFreeExampleThree]

/-- Positive witness on `Fin 3`: `Matrix.gammaFreeExampleThree` is totally balanced. -/
theorem isTotallyBalanced_gammaFreeExampleThree : gammaFreeExampleThree.IsTotallyBalanced :=
  isGammaFree_gammaFreeExampleThree.isTotallyBalanced

/-- Negative witness on `Fin 3`: the $3$-cycle incidence matrix `Matrix.oddCycleSumMatrix` is not
totally balanced. -/
theorem not_isTotallyBalanced_oddCycleSumMatrix : ¬ oddCycleSumMatrix.IsTotallyBalanced := by
  intro htb
  exact htb.2 3 le_rfl id id Function.injective_id Function.injective_id
    (fun a b hab heq ↦ by
      fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
        [exact absurd (congrFun heq 1) (by decide);
         exact absurd (congrFun heq 0) (by decide);
         exact absurd (congrFun heq 1) (by decide);
         exact absurd (congrFun heq 0) (by decide);
         exact absurd (congrFun heq 0) (by decide);
         exact absurd (congrFun heq 0) (by decide)])
    (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)

/-- The half-integer point `(1/2, 1/2, 1/2)` is an extreme point of the set-partitioning polytope
of `Matrix.oddCycleSumMatrix` that does not belong to `intPoints (Fin 3)`. -/
theorem half_mem_extremePoints_oddCycleSetPartitionPolyhedron :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ oddCycleSumMatrix.setPartitionPolyhedron \ intPoints (Fin 3) := by
  refine ⟨⟨⟨fun _ ↦ by norm_num, ?_⟩, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;>
      simp [oddCycleSumMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · rintro y hy z hz ⟨a, b, ha, hb, hab, heq⟩
    have hy_eq : (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ y = 1 := hy.2
    have hy0 := congrFun hy_eq 0
    have hy1 := congrFun hy_eq 1
    have hy2 := congrFun hy_eq 2
    simp only [oddCycleSumMatrix_def, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Pi.one_apply, Fin.sum_univ_three] at hy0 hy1 hy2
    have e0 : y 0 + y 1 = 1 := by simpa using hy0
    have e1 : y 1 + y 2 = 1 := by simpa using hy1
    have e2 : y 0 + y 2 = 1 := by simpa using hy2
    have hy0_val : y 0 = 1 / 2 := by linarith
    have hy1_val : y 1 = 1 / 2 := by linarith
    have hy2_val : y 2 = 1 / 2 := by linarith
    ext i
    fin_cases i <;> [exact hy0_val; exact hy1_val; exact hy2_val]
  · intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hfloor : (⌊(1 / 2 : ℝ)⌋ : ℝ) = 1 / 2 := by rw [← hz, Int.floor_intCast]
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h0] at hfloor
    norm_num at hfloor

/-- Nontrivial separation witness on `Fin 3`: `Matrix.gammaFreeExampleThree` is totally balanced
(so its set-partitioning polytope coincides with its integer hull), whereas
`Matrix.oddCycleSumMatrix` is not totally balanced and admits the fractional extreme point
`(1/2, 1/2, 1/2)`. -/
theorem exists_nontrivial_totallyBalanced_separation :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℤ),
      A.IsTotallyBalanced ∧
      integerHull A.setPartitionPolyhedron = A.setPartitionPolyhedron ∧
      ¬ B.IsTotallyBalanced ∧
      ∃ x ∈ Set.extremePoints ℝ B.setPartitionPolyhedron, x ∉ intPoints (Fin 3) :=
  ⟨gammaFreeExampleThree, oddCycleSumMatrix,
    isTotallyBalanced_gammaFreeExampleThree,
    isTotallyBalanced_gammaFreeExampleThree.integerHull_setPartitionPolyhedron_eq
      (fun j ↦ by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]),
    not_isTotallyBalanced_oddCycleSumMatrix,
    ⟨fun _ ↦ 1 / 2, half_mem_extremePoints_oddCycleSetPartitionPolyhedron.1,
      half_mem_extremePoints_oddCycleSetPartitionPolyhedron.2⟩⟩

end Witnesses

end Matrix
