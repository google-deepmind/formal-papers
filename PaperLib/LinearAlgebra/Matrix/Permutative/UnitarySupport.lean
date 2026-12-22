module

public import PaperLib.LinearAlgebra.Matrix.Permutative.Quadrangular

/-!
# Weight-One Block Reduction and Unitary Support Characterization up to Order 4

Weight-`1` block reduction for quadrangular and strongly quadrangular `(0,1)`-patterns, the
Severini–Szöllősi characterization of rational orthogonal, real orthogonal, and unitary support for
`(0,1)`-patterns of order at most `4`, and sharpness counterexamples showing the necessity of
`Matrix.HasNoZeroRowOrCol` across orders `1` through `4`, proved under standard Lean axioms.

## Main declarations

- Weight-`1` block reduction: `Matrix.IsZeroOnePattern.patternRowWeight_eq_one_iff`,
  `Matrix.IsZeroOnePattern.patternColWeight_eq_one_iff`,
  `Matrix.IsQuadrangular.unique_entry_of_weight_eq_one`,
  `Matrix.IsStronglyQuadrangular.exists_permEquiv_one_directSum`,
  `Matrix.IsStronglyQuadrangular.exists_permEquiv_one_directSum_succ`.
- Severini–Szöllősi characterization up to order `4`: `Matrix.supportsRatOrthogonal_iff_of_le_four`,
  `Matrix.supportsRealOrthogonal_iff_of_le_four`, `Matrix.supportsUnitary_iff_of_le_four`,
  `Matrix.tfae_supportsUnitary_of_le_four`.
- Sharpness counterexamples for `Matrix.HasNoZeroRowOrCol`: `Matrix.isStronglyQuadrangular_zero`,
  `Matrix.not_hasNoZeroRowOrCol_zero_fin`, `Matrix.not_supportsUnitary_zero_fin`,
  `Matrix.allOnesPlusZero`, `Matrix.allOnesPlusZero_def`, `Matrix.allOnesPlusZero_apply`,
  `Matrix.isZeroOnePattern_allOnesPlusZero`, `Matrix.isStronglyQuadrangular_allOnesPlusZero`,
  `Matrix.not_hasNoZeroRowOrCol_allOnesPlusZero`, `Matrix.not_supportsUnitary_allOnesPlusZero`,
  `Matrix.exists_stronglyQuadrangular_not_supportsUnitary_of_mem_two_three_four`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Weight-1 block reduction -/

section WeightOneReduction

/-- A row of a `(0,1)`-pattern has weight `1` if and only if it contains a unique entry equal to
`1` and vanishes elsewhere. -/
theorem IsZeroOnePattern.patternRowWeight_eq_one_iff {m n : Type*} [Fintype n]
    {M : Matrix m n ℕ} (h01 : M.IsZeroOnePattern) {i : m} :
    M.patternRowWeight i = 1 ↔ ∃ j : n, M i j = 1 ∧ ∀ j' : n, j' ≠ j → M i j' = 0 := by
  classical
  refine ⟨fun hw ↦ ?_, fun ⟨j, hj1, hj0⟩ ↦ ?_⟩
  · have hne : ∑ j : n, M i j ≠ 0 := by rw [patternRowWeight_apply] at hw; omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨j, h01.eq_one_iff_ne_zero.mpr hj, fun j' hj' ↦ ?_⟩
    by_contra hj'0
    have hj1 := h01.eq_one_iff_ne_zero.mpr hj; have hj'1 := h01.eq_one_iff_ne_zero.mpr hj'0
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ M i x)
      (Finset.subset_univ ({j, j'} : Finset n))
    rw [Finset.sum_pair hj'.symm] at hle; rw [patternRowWeight_apply] at hw; omega
  · rw [patternRowWeight_apply, Finset.sum_eq_single j]
    · exact hj1
    · exact fun j' _ hj' ↦ hj0 j' hj'
    · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- A column of a `(0,1)`-pattern has weight `1` if and only if it contains a unique entry equal to
`1` and vanishes elsewhere. -/
theorem IsZeroOnePattern.patternColWeight_eq_one_iff {m n : Type*} [Fintype m]
    {M : Matrix m n ℕ} (h01 : M.IsZeroOnePattern) {j : n} :
    M.patternColWeight j = 1 ↔ ∃ i : m, M i j = 1 ∧ ∀ i' : m, i' ≠ i → M i' j = 0 := by
  rw [← patternRowWeight_transpose]
  exact h01.transpose.patternRowWeight_eq_one_iff

private lemma eq_zero_of_rowWeight_eq_one {n : Type*} [Fintype n]
    {M : Matrix n n ℕ} (hQ : M.IsQuadrangular) (h01 : M.IsZeroOnePattern)
    {i j : n} (hij : M i j = 1) (hrw : M.patternRowWeight i = 1) :
    (∀ j' : n, j' ≠ j → M i j' = 0) ∧ (∀ i' : n, i' ≠ i → M i' j = 0) ∧
      M.patternColWeight j = 1 := by
  obtain ⟨j₀, _, hj₀0⟩ := h01.patternRowWeight_eq_one_iff.mp hrw
  have hjj₀ : j = j₀ := by by_contra hne; have := hj₀0 j hne; omega
  subst hjj₀
  have hcol0 : ∀ i' : n, i' ≠ i → M i' j = 0 := by
    intro i' hi'; by_contra hi'0
    have hi'1 : M i' j = 1 := h01.eq_one_iff_ne_zero.mpr hi'0
    have hinn : M.patternRowInner i i' = 1 := by
      rw [patternRowInner_apply, Finset.sum_eq_single j]
      · simp [hij, hi'1]
      · exact fun j' _ hj' ↦ by simp [hj₀0 j' hj']
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    exact hQ.patternRowInner_ne_one hi'.symm hinn
  exact ⟨hj₀0, hcol0, h01.patternColWeight_eq_one_iff.mpr ⟨i, hij, hcol0⟩⟩

/-- In a quadrangular `(0,1)`-pattern, if row `i` or column `j` has weight `1` and `M i j = 1`,
then `(i, j)` is the unique `1` in both row `i` and column `j`, and both have weight `1`. -/
theorem IsQuadrangular.unique_entry_of_weight_eq_one {n : Type*} [Fintype n]
    {M : Matrix n n ℕ} (hQ : M.IsQuadrangular) (h01 : M.IsZeroOnePattern)
    {i j : n} (hij : M i j = 1) (hw : M.patternRowWeight i = 1 ∨ M.patternColWeight j = 1) :
    M.patternRowWeight i = 1 ∧ M.patternColWeight j = 1 ∧
      (∀ j' : n, j' ≠ j → M i j' = 0) ∧ (∀ i' : n, i' ≠ i → M i' j = 0) := by
  rcases hw with hrw | hcw
  · obtain ⟨h1, h2, h3⟩ := eq_zero_of_rowWeight_eq_one hQ h01 hij hrw; exact ⟨hrw, h3, h1, h2⟩
  · have hrwT : Mᵀ.patternRowWeight j = 1 := by rwa [patternRowWeight_transpose]
    obtain ⟨h1, h2, h3⟩ :=
      eq_zero_of_rowWeight_eq_one ((isQuadrangular_transpose_iff M).mpr hQ) h01.transpose hij hrwT
    rw [patternColWeight_transpose] at h3
    exact ⟨h3, hcw, h2, h1⟩

/-- Weight-`1` block reduction on `Fin (1 + n)`: if row `i` or column `j` of a strongly
quadrangular `(0,1)`-pattern `M` has weight `1` with `M i j = 1`, then `M` is
permutation-equivalent (`Matrix.PermEquiv`) to `[1] ⊕ M'` for a strongly quadrangular
`(0,1)`-pattern `M'` on `Fin n`. -/
theorem IsStronglyQuadrangular.exists_permEquiv_one_directSum {n : ℕ}
    {M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℕ}
    (hSQ : M.IsStronglyQuadrangular) (h01 : M.IsZeroOnePattern)
    {i j : Fin (1 + n)} (hij : M i j = 1)
    (hw : M.patternRowWeight i = 1 ∨ M.patternColWeight j = 1) :
    (∀ j' ≠ j, M i j' = 0) ∧ (∀ i' ≠ i, M i' j = 0) ∧
      ∃ M' : Matrix (Fin n) (Fin n) ℕ,
        M'.IsZeroOnePattern ∧ M'.IsStronglyQuadrangular ∧
        (M.HasNoZeroRowOrCol ↔ M'.HasNoZeroRowOrCol) ∧
        M.PermEquiv (reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ 1) 0 0 M')) := by
  obtain ⟨_, _, hrow0, hcol0⟩ := (hSQ.isQuadrangular h01).unique_entry_of_weight_eq_one h01 hij hw
  refine ⟨hrow0, hcol0, ?_⟩
  let z : Fin (1 + n) := finSumFinEquiv (.inl (0 : Fin 1))
  let σ := Equiv.swap z i; let τ := Equiv.swap z j; let N := M.submatrix σ τ
  let M' : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun a b ↦ N (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b))
  have hNr_ne : ∀ a : Fin n, finSumFinEquiv (.inr a : Fin 1 ⊕ Fin n) ≠ z := fun a heq ↦
    Sum.inr_ne_inl (finSumFinEquiv.injective heq)
  have hsub : N.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ 1) 0 0 M' := by
    ext (a | a) (b | b)
    · rw [Fin.eq_zero a, Fin.eq_zero b]; simp [N, σ, τ, z, hij]
    · rw [Fin.eq_zero a]
      simpa [N, σ, z] using hrow0 _ fun h ↦ hNr_ne b (τ.injective (by simpa [τ] using h))
    · rw [Fin.eq_zero b]
      simpa [N, τ, z] using hcol0 _ fun h ↦ hNr_ne a (σ.injective (by simpa [σ] using h))
    · rfl
  have hN_eq : N = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ 1) 0 0 M') := by
    simpa [reindex_apply, submatrix_submatrix] using
      congrArg (reindex finSumFinEquiv finSumFinEquiv) hsub
  have hperm : M.PermEquiv (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ 1) 0 0 M')) :=
    (permEquiv_iff M _).mpr ⟨σ, τ, hN_eq.symm⟩
  have hOne : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℕ)).HasNoZeroRowOrCol := by
    simp [hasNoZeroRowOrCol_iff, patternRowWeight_apply, patternColWeight_apply]
  refine ⟨M',
    ((isZeroOnePattern_fromBlocks_zero_iff _ _).mp ((isZeroOnePattern_reindex_iff
      finSumFinEquiv finSumFinEquiv _).mp (hperm.isZeroOnePattern_iff.mp h01))).2,
    ((isStronglyQuadrangular_fromBlocks_zero_iff _ _).mp ((isStronglyQuadrangular_reindex_iff
      finSumFinEquiv finSumFinEquiv _).mp (hperm.isStronglyQuadrangular_iff.mp hSQ))).2, ?_, hperm⟩
  rw [hperm.hasNoZeroRowOrCol_iff, hasNoZeroRowOrCol_reindex_iff,
    hasNoZeroRowOrCol_fromBlocks_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨hOne, h⟩⟩

/-- Weight-`1` block reduction on `Fin (n + 1)` via `finSumFinEquiv` composed with
`finCongr (Nat.add_comm 1 n)`. -/
theorem IsStronglyQuadrangular.exists_permEquiv_one_directSum_succ {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (hSQ : M.IsStronglyQuadrangular) (h01 : M.IsZeroOnePattern)
    {i j : Fin (n + 1)} (hij : M i j = 1)
    (hw : M.patternRowWeight i = 1 ∨ M.patternColWeight j = 1) :
    (∀ j' ≠ j, M i j' = 0) ∧ (∀ i' ≠ i, M i' j = 0) ∧
      ∃ M' : Matrix (Fin n) (Fin n) ℕ,
        M'.IsZeroOnePattern ∧ M'.IsStronglyQuadrangular ∧
        (M.HasNoZeroRowOrCol ↔ M'.HasNoZeroRowOrCol) ∧
        M.PermEquiv
          (reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
            (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
            (fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ 1) 0 0 M')) := by
  let c : Fin (1 + n) ≃ Fin (n + 1) := finCongr (Nat.add_comm 1 n)
  let M₀ : Matrix (Fin (1 + n)) (Fin (1 + n)) ℕ := reindex c.symm c.symm M
  have hw₀ : M₀.patternRowWeight (c.symm i) = 1 ∨ M₀.patternColWeight (c.symm j) = 1 := by
    simpa [M₀, reindex_apply, patternRowWeight_submatrix_equiv,
      patternColWeight_submatrix_equiv] using hw
  obtain ⟨_, _, hrow0, hcol0⟩ := (hSQ.isQuadrangular h01).unique_entry_of_weight_eq_one h01 hij hw
  obtain ⟨_, _, M', h01', hSQ', hNoZero₀, hperm₀⟩ :=
    ((isStronglyQuadrangular_reindex_iff _ _ M).mpr hSQ).exists_permEquiv_one_directSum
      ((isZeroOnePattern_reindex_iff _ _ M).mpr h01) (by simpa [M₀] using hij) hw₀
  obtain ⟨σ, τ, hστ⟩ := (permEquiv_iff _ _).mp hperm₀
  refine ⟨hrow0, hcol0, M', h01', hSQ', (hasNoZeroRowOrCol_reindex_iff _ _ M).symm.trans hNoZero₀,
    (permEquiv_iff _ _).mpr ⟨c.symm.trans (σ.trans c), c.symm.trans (τ.trans c), ?_⟩⟩
  ext a b
  simpa [M₀, c, reindex_apply, submatrix_apply] using congrFun (congrFun hστ (c.symm a)) (c.symm b)

end WeightOneReduction

/-! ### 2. Severini–Szöllősi characterization up to order 4 -/

section SeveriniSzollosi

private lemma supportsRatOrthogonal_of_int_matrix {n : ℕ}
    (P : Fin n → Fin n → ℕ) (B : Fin n → Fin n → ℤ) (d : ℤ) (hd : d ≠ 0 := by decide)
    (hBB : ∀ i j : Fin n, ∑ k : Fin n, B i k * B j k = if i = j then d ^ 2 else 0 := by decide)
    (hpat : ∀ i j : Fin n, (if B i j = 0 then 0 else 1) = P i j := by decide) :
    (Matrix.of P).SupportsRatOrthogonal := by
  let A : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ (d : ℚ)⁻¹ * (B i j : ℚ)
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [supportsRatOrthogonal_iff]
  refine ⟨A, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [A, transpose_apply, of_apply]
    have hpull : ∑ k : Fin n, (d : ℚ)⁻¹ * (B i k : ℚ) * ((d : ℚ)⁻¹ * (B j k : ℚ)) =
        (d : ℚ)⁻¹ * (d : ℚ)⁻¹ * ∑ k : Fin n, (B i k : ℚ) * (B j k : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull]; have hij := hBB i j
    by_cases h : i = j
    · simp only [h, ↓reduceIte] at hij ⊢
      have hijq : ∑ k : Fin n, (B j k : ℚ) * (B j k : ℚ) = (d : ℚ) ^ 2 := by exact_mod_cast hij
      rw [hijq]; field_simp [hdq]
    · simp only [h, ↓reduceIte] at hij ⊢
      have hijq : ∑ k : Fin n, (B i k : ℚ) * (B j k : ℚ) = 0 := by exact_mod_cast hij
      rw [hijq, mul_zero]
  · ext i j; rw [nonzeroPattern_apply_ite, of_apply, ← hpat i j]
    have hA0 : A i j = 0 ↔ B i j = 0 := by simp [A, hdq]
    by_cases hB : B i j = 0 <;> simp [hA0, hB]

private lemma supportsRatOrthogonal_one_fin_one :
    (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℕ)).SupportsRatOrthogonal :=
  supportsRatOrthogonal_of_int_matrix _ ![![1]] 1

private lemma supportsRatOrthogonal_fin_one {M : Matrix (Fin 1) (Fin 1) ℕ}
    (h01 : M.IsZeroOnePattern) (hNZ : M.HasNoZeroRowOrCol) : M.SupportsRatOrthogonal := by
  have h1 : 1 ≤ M 0 0 := by simpa [patternRowWeight_apply] using hNZ.one_le_patternRowWeight 0
  have hle := h01.le_one 0 0
  have heq : M = Matrix.of fun (_ _ : Fin 1) ↦ 1 := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; dsimp; omega
  rw [heq]; exact supportsRatOrthogonal_one_fin_one

private lemma supportsRatOrthogonal_of_min_weight_one {n : ℕ}
    (ih : ∀ M' : Matrix (Fin n) (Fin n) ℕ, M'.IsZeroOnePattern → M'.HasNoZeroRowOrCol →
      M'.IsStronglyQuadrangular → M'.SupportsRatOrthogonal)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (h01 : M.IsZeroOnePattern) (hNZ : M.HasNoZeroRowOrCol) (hSQ : M.IsStronglyQuadrangular)
    (hw1 : (∃ i, M.patternRowWeight i = 1) ∨ (∃ j, M.patternColWeight j = 1)) :
    M.SupportsRatOrthogonal := by
  have hex : ∃ i j, M i j = 1 ∧ (M.patternRowWeight i = 1 ∨ M.patternColWeight j = 1) := by
    rcases hw1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨j, hj1, _⟩ := h01.patternRowWeight_eq_one_iff.mp hi; exact ⟨i, j, hj1, Or.inl hi⟩
    · obtain ⟨i, hi1, _⟩ := h01.patternColWeight_eq_one_iff.mp hj; exact ⟨i, j, hi1, Or.inr hj⟩
  obtain ⟨i, j, hij, hw⟩ := hex
  obtain ⟨_, _, M', h01', hSQ', hNZ_iff, hperm⟩ :=
    hSQ.exists_permEquiv_one_directSum_succ h01 hij hw
  exact hperm.supportsRatOrthogonal_iff.mpr
    ((supportsRatOrthogonal_reindex_iff _ _ _).mpr
      (supportsRatOrthogonal_one_fin_one.fromBlocks_zero (ih M' h01' (hNZ_iff.mp hNZ) hSQ')))

private lemma min_weight_two_or_eq_one {m : ℕ} {M : Matrix (Fin m) (Fin m) ℕ}
    (hNZ : M.HasNoZeroRowOrCol) :
    ((∃ i, M.patternRowWeight i = 1) ∨ (∃ j, M.patternColWeight j = 1)) ∨
      ((∀ i, 2 ≤ M.patternRowWeight i) ∧ (∀ j, 2 ≤ M.patternColWeight j)) := by
  by_cases h : (∃ i, M.patternRowWeight i = 1) ∨ (∃ j, M.patternColWeight j = 1)
  · exact Or.inl h
  · push Not at h
    exact Or.inr
      ⟨fun i ↦ by have := hNZ.one_le_patternRowWeight i; have := h.1 i; omega,
       fun j ↦ by have := hNZ.one_le_patternColWeight j; have := h.2 j; omega⟩

private lemma supportsRatOrthogonal_fin_two_min_two {M : Matrix (Fin 2) (Fin 2) ℕ}
    (h01 : M.IsZeroOnePattern) (hrow : ∀ i, 2 ≤ M.patternRowWeight i) :
    M.SupportsRatOrthogonal := by
  have hr0 := hrow 0; have hr1 := hrow 1
  rw [patternRowWeight_apply, Fin.sum_univ_two] at hr0 hr1
  have h00 := h01.le_one 0 0; have h01' := h01.le_one 0 1
  have h10 := h01.le_one 1 0; have h11 := h01.le_one 1 1
  have hall : M = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  rw [hall]; exact supportsRatOrthogonal_of_int_matrix _ ![![3, 4], ![4, -3]] 5

private lemma supportsRatOrthogonal_fin_three_min_two {M : Matrix (Fin 3) (Fin 3) ℕ}
    (h01 : M.IsZeroOnePattern) (hQ : M.IsQuadrangular)
    (hrow : ∀ i, 2 ≤ M.patternRowWeight i) (hcol : ∀ j, 2 ≤ M.patternColWeight j) :
    M.SupportsRatOrthogonal := by
  by_cases hall : ∀ i j : Fin 3, M i j = 1
  · have hM : M = Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simpa using hall _ _
    rw [hM]; exact supportsRatOrthogonal_of_int_matrix _ ![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]] 3
  · push Not at hall; obtain ⟨i₀, j₀, hijne⟩ := hall
    have hij0 : M i₀ j₀ = 0 := by rcases h01.eq_zero_or_eq_one i₀ j₀ with h | h <;> omega
    let N := M.submatrix (Equiv.swap 0 i₀) (Equiv.swap 2 j₀)
    have hperm : M.PermEquiv N := (permEquiv_iff M N).mpr ⟨_, _, rfl⟩
    have hN01 : N.IsZeroOnePattern := hperm.isZeroOnePattern_iff.mp h01
    have hNQ : N.IsQuadrangular := hperm.isQuadrangular_iff.mp hQ
    have hN02 : N 0 2 = 0 := by simp [N, hij0]
    have hN0 : N 0 0 = 1 ∧ N 0 1 = 1 := by
      have h : 2 ≤ N.patternRowWeight 0 := by rw [patternRowWeight_submatrix_equiv]; exact hrow _
      rw [patternRowWeight_apply, Fin.sum_univ_three, hN02] at h
      have h0 := hN01.le_one 0 0; have h1 := hN01.le_one 0 1; omega
    have hNi01 : ∀ i : Fin 3, i ≠ 0 → N i 0 = 1 ∧ N i 1 = 1 := fun i hi ↦ by
      have hr : 2 ≤ N.patternRowWeight i := by rw [patternRowWeight_submatrix_equiv]; exact hrow _
      rw [patternRowWeight_apply, Fin.sum_univ_three] at hr
      have hle2 := hN01.le_one i 2; have hle0 := hN01.le_one i 0; have hle1 := hN01.le_one i 1
      have hinn := hNQ.patternRowInner_ne_one hi.symm
      rw [patternRowInner_apply, Fin.sum_univ_three, hN0.1, hN0.2, hN02] at hinn; omega
    have hNc2 : N 1 2 = 1 ∧ N 2 2 = 1 := by
      have hc : 2 ≤ N.patternColWeight 2 := by rw [patternColWeight_submatrix_equiv]; exact hcol _
      rw [patternColWeight_apply, Fin.sum_univ_three, hN02] at hc
      have h1 := hN01.le_one 1 2; have h2 := hN01.le_one 2 2; omega
    have hNeq : N = Matrix.of ![![1, 1, 0], ![1, 1, 1], ![1, 1, 1]] := by
      have h1 := hNi01 1 (by decide); have h2 := hNi01 2 (by decide)
      ext i j; fin_cases i <;> fin_cases j <;> simp [hN0, hN02, h1, h2, hNc2]
    rw [hperm.supportsRatOrthogonal_iff, hNeq]
    exact supportsRatOrthogonal_of_int_matrix _ ![![15, 20, 0], ![12, -9, 20], ![16, -12, -15]] 25

private def liftSuccPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 fun a ↦ (π a).succ
  invFun := Fin.cases 0 fun a ↦ (π.symm a).succ
  left_inv x := Fin.cases rfl (fun a ↦ by simp) x
  right_inv x := Fin.cases rfl (fun a ↦ by simp) x

private lemma exists_permEquiv_complDiag {m : ℕ} :
    ∀ {M : Matrix (Fin m) (Fin m) ℕ}, M.IsZeroOnePattern →
      (∀ i j₁ j₂, M i j₁ = 0 → M i j₂ = 0 → j₁ = j₂) →
      (∀ j i₁ i₂, M i₁ j = 0 → M i₂ j = 0 → i₁ = i₂) →
      ∃ k ≤ m, M.PermEquiv
        (Matrix.of fun i j : Fin m ↦ if i = j ∧ i.val < k then 0 else 1) := by
  induction m with
  | zero => intro M _ _ _; exact ⟨0, le_rfl,
      (permEquiv_iff _ _).mpr ⟨1, 1, by ext i; exact i.elim0⟩⟩
  | succ m ih =>
    intro M h01 hrow hcol; by_cases hall : ∀ i j, M i j ≠ 0
    · exact ⟨0, Nat.zero_le _, (permEquiv_iff _ _).mpr
        ⟨1, 1, by ext i j; simp [h01.eq_one_iff_ne_zero.mpr (hall i j)]⟩⟩
    · push Not at hall; obtain ⟨i₀, j₀, hij0⟩ := hall
      let σ₀ := Equiv.swap (0 : Fin (m + 1)) i₀; let τ₀ := Equiv.swap (0 : Fin (m + 1)) j₀
      let N := M.submatrix σ₀ τ₀
      have hperm₀ : M.PermEquiv N := (permEquiv_iff M N).mpr ⟨σ₀, τ₀, rfl⟩
      have hN00 : N 0 0 = 0 := by simp [N, σ₀, τ₀, hij0]
      have hNrow : ∀ i j₁ j₂, N i j₁ = 0 → N i j₂ = 0 → j₁ = j₂ := fun i j₁ j₂ h₁ h₂ ↦
        τ₀.injective (hrow (σ₀ i) (τ₀ j₁) (τ₀ j₂) h₁ h₂)
      have hNcol : ∀ j i₁ i₂, N i₁ j = 0 → N i₂ j = 0 → i₁ = i₂ := fun j i₁ i₂ h₁ h₂ ↦
        σ₀.injective (hcol (τ₀ j) (σ₀ i₁) (σ₀ i₂) h₁ h₂)
      have hN01 : N.IsZeroOnePattern := h01.submatrix σ₀ τ₀
      have hN0s : ∀ b : Fin m, N 0 b.succ = 1 := fun b ↦
        hN01.eq_one_iff_ne_zero.mpr fun h0 ↦ Fin.succ_ne_zero b (hNrow 0 b.succ 0 h0 hN00)
      have hNs0 : ∀ a : Fin m, N a.succ 0 = 1 := fun a ↦
        hN01.eq_one_iff_ne_zero.mpr fun h0 ↦ Fin.succ_ne_zero a (hNcol 0 a.succ 0 h0 hN00)
      let N' : Matrix (Fin m) (Fin m) ℕ := N.submatrix Fin.succ Fin.succ
      obtain ⟨k', hk', hperm'⟩ := ih (M := N') (hN01.submatrix Fin.succ Fin.succ)
        (fun a b₁ b₂ h₁ h₂ ↦ Fin.succ_injective _ (hNrow a.succ b₁.succ b₂.succ h₁ h₂))
        (fun b a₁ a₂ h₁ h₂ ↦ Fin.succ_injective _ (hNcol b.succ a₁.succ a₂.succ h₁ h₂))
      obtain ⟨σ', τ', hστ'⟩ := (permEquiv_iff _ _).mp hperm'
      refine ⟨k' + 1, Nat.succ_le_succ hk', hperm₀.trans
        ((permEquiv_iff _ _).mpr ⟨liftSuccPerm σ', liftSuccPerm τ', ?_⟩)⟩
      ext i j; refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · simp [liftSuccPerm, hN00]
      · simp [liftSuccPerm, hN0s, (Fin.succ_ne_zero b).symm]
      · simp [liftSuccPerm, hNs0]
      · simpa [liftSuccPerm, N', Fin.succ_inj, Nat.succ_lt_succ_iff] using
          congrFun (congrFun hστ' a) b

private lemma supportsRatOrthogonal_complDiag_four {k : ℕ} (hk : k ≤ 4) :
    (Matrix.of fun i j : Fin 4 ↦ if i = j ∧ i.val < k then 0 else 1).SupportsRatOrthogonal := by
  interval_cases k
  · exact supportsRatOrthogonal_of_int_matrix _
      ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]] 2
  · exact supportsRatOrthogonal_of_int_matrix _
      ![![0, -3, -6, -6], ![-3, 8, -2, -2], ![-6, -2, 5, -4], ![-6, -2, -4, 5]] 9
  · exact supportsRatOrthogonal_of_int_matrix _
      ![![0, 5, -10, -10], ![-5, 0, -10, 10], ![14, -2, -4, 3], ![-2, -14, -3, -4]] 15
  · exact supportsRatOrthogonal_of_int_matrix _ ![![0, 7548, 1887, 2516], ![3848, 0, -5772, 4329],
      ![-5967, -1768, 0, 5304], ![-4056, 2601, -5476, -3696]] 8177
  · exact supportsRatOrthogonal_of_int_matrix _
      ![![0, 1, 2, 2], ![-1, 0, 2, -2], ![-2, -2, 0, 1], ![-2, 2, -1, 0]] 3

private lemma supportsRatOrthogonal_fin_four_min_three {M : Matrix (Fin 4) (Fin 4) ℕ}
    (h01 : M.IsZeroOnePattern) (hrow : ∀ i, 3 ≤ M.patternRowWeight i)
    (hcol : ∀ j, 3 ≤ M.patternColWeight j) : M.SupportsRatOrthogonal := by
  have huniq : ∀ v : Fin 4 → ℕ, (∀ x, v x ≤ 1) → 3 ≤ ∑ x, v x →
      ∀ x₁ x₂, v x₁ = 0 → v x₂ = 0 → x₁ = x₂ := by
    intro v hv hsum x₁ x₂ h₁ h₂; by_contra hne
    have hx₂ : x₂ ∈ Finset.univ.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ x₂⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁), h₁, zero_add,
      ← Finset.add_sum_erase _ _ hx₂, h₂, zero_add] at hsum
    have hle : ∑ x ∈ (Finset.univ.erase x₁).erase x₂, v x ≤
        ((Finset.univ.erase x₁).erase x₂).card := by
      simpa using Finset.sum_le_card_nsmul _ v 1 fun x _ ↦ hv x
    have hcard : ((Finset.univ.erase x₁).erase x₂).card = 2 := by
      rw [Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem (Finset.mem_univ x₁)]; rfl
    omega
  obtain ⟨k, hk, hperm⟩ := exists_permEquiv_complDiag h01
    (fun i ↦ huniq (M i) (h01.le_one i) (by simpa only [patternRowWeight_apply] using hrow i))
    (fun j ↦ huniq (fun i ↦ M i j) (fun i ↦ h01.le_one i j)
      (by simpa only [patternColWeight_apply] using hcol j))
  exact hperm.supportsRatOrthogonal_iff.mpr (supportsRatOrthogonal_complDiag_four hk)

private lemma not_three_rows_two_cols {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hRSQ : M.IsRowStronglyQuadrangular) (S : Finset (Fin 4)) (hScard : S.card = 3)
    (c₁ c₂ : Fin 4) (hc : ∀ i ∈ S, M i c₁ = 1)
    (hlight : ∀ j : Fin 4, j ≠ c₁ → j ≠ c₂ → ∑ i ∈ S, M i j ≤ 1) : False := by
  have hno_iso : ∀ i ∈ S, ∃ i' ∈ S, i' ≠ i ∧ M.patternRowInner i i' ≠ 0 := by
    intro i hi
    have hcard_er : (S.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hScard]
    obtain ⟨i', hi'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i).card)
    obtain ⟨hi'ne, hi'S⟩ := Finset.mem_erase.mp hi'
    have h1 : 1 ≤ M.patternRowInner i i' := by
      rw [patternRowInner_apply, ← show M i c₁ * M i' c₁ = 1 by simp [hc i hi, hc i' hi'S]]
      exact Finset.single_le_sum (f := fun j ↦ M i j * M i' j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₁)
    exact ⟨i', hi'S, hi'ne, by omega⟩
  have hle := (isRowStronglyQuadrangular_iff M).mp hRSQ S hno_iso
  have hsub : M.heavyCols S ⊆ {c₁, c₂} := by
    intro j hj; rw [mem_heavyCols_iff] at hj; by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have := hlight j hmem.1 hmem.2; omega
  have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le c₁ {c₂})
  rw [Finset.card_singleton] at hcard_le; omega

private lemma supportsRatOrthogonal_fin_four_r_two_norm {N : Matrix (Fin 4) (Fin 4) ℕ}
    (hN01 : N.IsZeroOnePattern) (hNSQ : N.IsStronglyQuadrangular)
    (hrow : ∀ i, 2 ≤ N.patternRowWeight i) (hr0 : N 0 0 = 1 ∧ N 0 1 = 1 ∧ N 0 2 = 0 ∧ N 0 3 = 0)
    (hc0 : N 1 0 = 1 ∧ N 1 1 = 1 ∧ N 2 0 = 0 ∧ N 2 1 = 0 ∧ N 3 0 = 0 ∧ N 3 1 = 0) :
    N.SupportsRatOrthogonal := by
  have hNQ := hNSQ.isQuadrangular hN01
  have hN2 : N 2 2 = 1 ∧ N 2 3 = 1 := by
    have h := hrow 2; rw [patternRowWeight_apply, Fin.sum_univ_four, hc0.2.2.1, hc0.2.2.2.1] at h
    have h2 := hN01.le_one 2 2; have h3 := hN01.le_one 2 3; omega
  have hN3 : N 3 2 = 1 ∧ N 3 3 = 1 := by
    have h := hrow 3
    rw [patternRowWeight_apply, Fin.sum_univ_four, hc0.2.2.2.2.1, hc0.2.2.2.2.2] at h
    have h2 := hN01.le_one 3 2; have h3 := hN01.le_one 3 3; omega
  have hN1 : N 1 2 = 0 ∧ N 1 3 = 0 := by
    have hinn := hNQ.patternRowInner_ne_one (i := 2) (k := 1) (by decide)
    rw [patternRowInner_apply, Fin.sum_univ_four, hc0.2.2.1, hc0.2.2.2.1, hN2.1, hN2.2] at hinn
    rcases hN01.eq_zero_or_eq_one 1 2 with h12 | h12 <;>
      rcases hN01.eq_zero_or_eq_one 1 3 with h13 | h13
    · exact ⟨h12, h13⟩
    · omega
    · omega
    · exact (not_three_rows_two_cols hNSQ.row {1, 2, 3} (by decide) 2 3
        (fun i hi ↦ by fin_cases i <;> simp_all) (fun j _ _ ↦ by fin_cases j <;> simp_all)).elim
  have hNeq : N = Matrix.of ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hc0, hN1, hN2, hN3]
  rw [hNeq]; exact supportsRatOrthogonal_of_int_matrix _
    ![![3, 4, 0, 0], ![4, -3, 0, 0], ![0, 0, 3, 4], ![0, 0, 4, -3]] 5

private lemma supportsRatOrthogonal_fin_four_r_one_norm {N : Matrix (Fin 4) (Fin 4) ℕ}
    (hN01 : N.IsZeroOnePattern) (hNSQ : N.IsStronglyQuadrangular)
    (hrow : ∀ i, 2 ≤ N.patternRowWeight i) (hcol : ∀ j, 2 ≤ N.patternColWeight j)
    (hr0 : N 0 0 = 1 ∧ N 0 1 = 1 ∧ N 0 2 = 0 ∧ N 0 3 = 0)
    (hc0 : N 1 0 = 0 ∧ N 1 1 = 0 ∧ N 2 0 = 1 ∧ N 2 1 = 1 ∧ N 3 0 = 1 ∧ N 3 1 = 1) :
    N.SupportsRatOrthogonal := by
  have hNQ := hNSQ.isQuadrangular hN01
  have hN1 : N 1 2 = 1 ∧ N 1 3 = 1 := by
    have h := hrow 1; rw [patternRowWeight_apply, Fin.sum_univ_four, hc0.1, hc0.2.1] at h
    have h2 := hN01.le_one 1 2; have h3 := hN01.le_one 1 3; omega
  have h23 : N 2 3 = N 2 2 := by
    have hinn := hNQ.patternRowInner_ne_one (i := 1) (k := 2) (by decide)
    rw [patternRowInner_apply, Fin.sum_univ_four, hc0.1, hc0.2.1, hN1.1, hN1.2] at hinn
    rcases hN01.eq_zero_or_eq_one 2 2 with h2 | h2 <;>
      rcases hN01.eq_zero_or_eq_one 2 3 with h3 | h3 <;> omega
  have h33 : N 3 3 = N 3 2 := by
    have hinn := hNQ.patternRowInner_ne_one (i := 1) (k := 3) (by decide)
    rw [patternRowInner_apply, Fin.sum_univ_four, hc0.1, hc0.2.1, hN1.1, hN1.2] at hinn
    rcases hN01.eq_zero_or_eq_one 3 2 with h2 | h2 <;>
      rcases hN01.eq_zero_or_eq_one 3 3 with h3 | h3 <;> omega
  have hN23 : N 2 2 = 1 ∧ N 2 3 = 1 ∧ N 3 2 = 1 ∧ N 3 3 = 1 := by
    have hc2 := hcol 2; rw [patternColWeight_apply, Fin.sum_univ_four, hr0.2.2.1, hN1.1] at hc2
    rcases hN01.eq_zero_or_eq_one 2 2 with h22 | h22 <;>
      rcases hN01.eq_zero_or_eq_one 3 2 with h32 | h32
    · omega
    · exact (not_three_rows_two_cols hNSQ.row {0, 2, 3} (by decide) 0 1
        (fun i hi ↦ by fin_cases i <;> simp_all) (fun j _ _ ↦ by fin_cases j <;> simp_all)).elim
    · exact (not_three_rows_two_cols hNSQ.row {0, 2, 3} (by decide) 0 1
        (fun i hi ↦ by fin_cases i <;> simp_all) (fun j _ _ ↦ by fin_cases j <;> simp_all)).elim
    · exact ⟨h22, by omega, h32, by omega⟩
  have hNeq : N = Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hc0, hN1, hN23]
  rw [hNeq]; exact supportsRatOrthogonal_of_int_matrix _
    ![![15, 20, 0, 0], ![0, 0, 15, 20], ![12, -9, 16, -12], ![16, -12, -12, 9]] 25

private lemma supportsRatOrthogonal_fin_four_r_zero_zero13 {N : Matrix (Fin 4) (Fin 4) ℕ}
    (hN01 : N.IsZeroOnePattern) (hNSQ : N.IsStronglyQuadrangular)
    (hcol : ∀ j, 2 ≤ N.patternColWeight j) (hr0 : N 0 0 = 1 ∧ N 0 1 = 1 ∧ N 0 2 = 0 ∧ N 0 3 = 0)
    (hall01 : ∀ i : Fin 4, N i 0 = 1 ∧ N i 1 = 1) (hN13 : N 1 3 = 0) :
    N.SupportsRatOrthogonal := by
  have hNQ := hNSQ.isQuadrangular hN01
  have hN12 : N 1 2 = 1 := by
    rcases hN01.eq_zero_or_eq_one 1 2 with h0 | h1
    · exfalso; refine not_three_rows_two_cols hNSQ.row {0, 1, 2} (by decide) 0 1
        (fun i hi ↦ by fin_cases i <;> simp_all) fun j _ _ ↦ ?_
      have hle2 := hN01.le_one 2 2; have hle3 := hN01.le_one 2 3; fin_cases j <;> simp_all
    · exact h1
  have hNc3 : N 2 3 = 1 ∧ N 3 3 = 1 := by
    have hc := hcol 3; rw [patternColWeight_apply, Fin.sum_univ_four, hr0.2.2.2, hN13] at hc
    have h2 := hN01.le_one 2 3; have h3 := hN01.le_one 3 3; omega
  have hNc2 : N 2 2 = 1 ∧ N 3 2 = 1 := by
    have hc := hcol 2; rw [patternColWeight_apply, Fin.sum_univ_four, hr0.2.2.1, hN12] at hc
    have hinn := hNQ.patternColInner_ne_one (j := 2) (l := 3) (by decide)
    rw [patternColInner_apply, Fin.sum_univ_four, hr0.2.2.1, hN13, hNc3.1, hNc3.2] at hinn
    have h2 := hN01.le_one 2 2; have h3 := hN01.le_one 3 2; omega
  have hNeq : N = Matrix.of ![![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 1, 1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hall01, hN12, hN13, hNc2, hNc3]
  rw [hNeq]; exact supportsRatOrthogonal_of_int_matrix _
    ![![75, 100, 0, 0], ![60, -45, 100, 0], ![48, -36, -45, 100], ![64, -48, -60, -75]] 125

private lemma supportsRatOrthogonal_fin_four_row_zero_norm {M : Matrix (Fin 4) (Fin 4) ℕ}
    (h01 : M.IsZeroOnePattern) (hSQ : M.IsStronglyQuadrangular)
    (hrow : ∀ i, 2 ≤ M.patternRowWeight i) (hcol : ∀ j, 2 ≤ M.patternColWeight j)
    (hr0 : M 0 0 = 1 ∧ M 0 1 = 1 ∧ M 0 2 = 0 ∧ M 0 3 = 0) : M.SupportsRatOrthogonal := by
  have hQ := hSQ.isQuadrangular h01
  have hpref : ∀ i : Fin 4, M i 1 = M i 0 := by
    intro i; by_cases hi0 : i = 0; · subst hi0; omega
    have hinn := hQ.patternRowInner_ne_one (Ne.symm hi0)
    rw [patternRowInner_apply, Fin.sum_univ_four, hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2] at hinn
    rcases h01.eq_zero_or_eq_one i 0 with h0 | h0 <;>
      rcases h01.eq_zero_or_eq_one i 1 with h1 | h1 <;> omega
  have hc0 : 1 ≤ M 1 0 + M 2 0 + M 3 0 := by
    have h := hcol 0; rw [patternColWeight_apply, Fin.sum_univ_four, hr0.1] at h; omega
  have hp1 := hpref 1; have hp2 := hpref 2; have hp3 := hpref 3
  have hr2_via : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      (M (σ 1) 0 = 1 ∧ M (σ 1) 1 = 1 ∧ M (σ 2) 0 = 0 ∧ M (σ 2) 1 = 0 ∧
        M (σ 3) 0 = 0 ∧ M (σ 3) 1 = 0) → M.SupportsRatOrthogonal := fun σ hσ0 hc0' ↦
    ((permEquiv_iff M _).mpr ⟨σ, Equiv.refl _, rfl⟩).supportsRatOrthogonal_iff.mpr
      (supportsRatOrthogonal_fin_four_r_two_norm (h01.submatrix _ _)
        ((isStronglyQuadrangular_reindex_iff σ.symm (Equiv.refl _) M).mpr hSQ)
        (fun i ↦ by rw [patternRowWeight_submatrix_equiv]; exact hrow _) (by simp [hσ0, hr0]) hc0')
  have hr1_via : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      (M (σ 1) 0 = 0 ∧ M (σ 1) 1 = 0 ∧ M (σ 2) 0 = 1 ∧ M (σ 2) 1 = 1 ∧
        M (σ 3) 0 = 1 ∧ M (σ 3) 1 = 1) → M.SupportsRatOrthogonal := fun σ hσ0 hc0' ↦
    ((permEquiv_iff M _).mpr ⟨σ, Equiv.refl _, rfl⟩).supportsRatOrthogonal_iff.mpr
      (supportsRatOrthogonal_fin_four_r_one_norm (h01.submatrix _ _)
        ((isStronglyQuadrangular_reindex_iff σ.symm (Equiv.refl _) M).mpr hSQ)
        (fun i ↦ by rw [patternRowWeight_submatrix_equiv]; exact hrow _)
        (fun j ↦ by rw [patternColWeight_submatrix_equiv]; exact hcol _) (by simp [hσ0, hr0]) hc0')
  rcases h01.eq_zero_or_eq_one 1 0 with h10 | h10 <;>
    rcases h01.eq_zero_or_eq_one 2 0 with h20 | h20 <;>
    rcases h01.eq_zero_or_eq_one 3 0 with h30 | h30
  · omega
  · exact hr2_via (Equiv.swap 1 3) (by decide)
      (by simp [Equiv.swap_apply_def, h10, h20, h30, hp1, hp2, hp3])
  · exact hr2_via (Equiv.swap 1 2) (by decide)
      (by simp [Equiv.swap_apply_def, h10, h20, h30, hp1, hp2, hp3])
  · exact hr1_via (Equiv.refl _) rfl ⟨h10, by dsimp; omega, h20, by dsimp; omega, h30,
      by dsimp; omega⟩
  · exact hr2_via (Equiv.refl _) rfl ⟨h10, by dsimp; omega, h20, by dsimp; omega, h30,
      by dsimp; omega⟩
  · exact hr1_via (Equiv.swap 1 2) (by decide)
      (by simp [Equiv.swap_apply_def, h10, h20, h30, hp1, hp2, hp3])
  · exact hr1_via (Equiv.swap 1 3) (by decide)
      (by simp [Equiv.swap_apply_def, h10, h20, h30, hp1, hp2, hp3])
  · have hall01 : ∀ i : Fin 4, M i 0 = 1 ∧ M i 1 = 1 := fun i ↦ by
      fin_cases i <;> simp [hr0, h10, h20, h30, hp1, hp2, hp3]
    by_cases hall_suf : ∀ i : Fin 4, i ≠ 0 → M i 2 = 1 ∧ M i 3 = 1
    · have hMeq : M = Matrix.of ![![1, 1, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]] := by
        have h1 := hall_suf 1 (by decide); have h2 := hall_suf 2 (by decide)
        have h3 := hall_suf 3 (by decide)
        ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, hall01, h1, h2, h3]
      rw [hMeq]; exact supportsRatOrthogonal_of_int_matrix _
        ![![9, 12, 0, 0], ![-4, 3, 10, 10], ![8, -6, -5, 10], ![8, -6, 10, -5]] 15
    · push Not at hall_suf; obtain ⟨i₀, hi₀, hnot⟩ := hall_suf
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 i₀
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi₀.symm
      have hr0_via : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ 1 = 1 →
          M 0 (τ 2) = 0 → M 0 (τ 3) = 0 → M i₀ (τ 3) = 0 → M.SupportsRatOrthogonal :=
        fun τ hτ0 hτ1 hτ2 hτ3 hi₀3 ↦ by
          have hp : M.PermEquiv (M.submatrix σ τ) := (permEquiv_iff M _).mpr ⟨σ, τ, rfl⟩
          exact hp.supportsRatOrthogonal_iff.mpr
            (supportsRatOrthogonal_fin_four_r_zero_zero13 (h01.submatrix _ _)
              ((isStronglyQuadrangular_reindex_iff σ.symm τ.symm M).mpr hSQ)
              (fun j ↦ by rw [patternColWeight_submatrix_equiv]; exact hcol _)
              (by simp [hσ0, hτ0, hτ1, hτ2, hτ3, hr0])
              (fun i ↦ by simp [hτ0, hτ1, hall01 (σ i)]) (by simp [σ, hi₀3]))
      rcases h01.eq_zero_or_eq_one i₀ 2 with h2 | h2
      · exact hr0_via (Equiv.swap 2 3) (by decide) (by decide) hr0.2.2.2 hr0.2.2.1 h2
      · rcases h01.eq_zero_or_eq_one i₀ 3 with h3 | h3
        · exact hr0_via (Equiv.refl _) rfl rfl hr0.2.2.1 hr0.2.2.2 h3
        · exact (hnot h2 h3).elim

private lemma supportsRatOrthogonal_fin_four_row_wt_two {M : Matrix (Fin 4) (Fin 4) ℕ}
    (h01 : M.IsZeroOnePattern) (hSQ : M.IsStronglyQuadrangular)
    (hrow : ∀ i, 2 ≤ M.patternRowWeight i) (hcol : ∀ j, 2 ≤ M.patternColWeight j)
    (i₀ : Fin 4) (hi₀ : M.patternRowWeight i₀ = 2) : M.SupportsRatOrthogonal := by
  let N₀ := M.submatrix (Equiv.swap 0 i₀) (Equiv.refl _)
  have hp₀ : M.PermEquiv N₀ := (permEquiv_iff M N₀).mpr ⟨_, 1, rfl⟩
  have hN₀01 : N₀.IsZeroOnePattern := hp₀.isZeroOnePattern_iff.mp h01
  have hw0 : N₀ 0 0 + N₀ 0 1 + N₀ 0 2 + N₀ 0 3 = 2 := by
    have : N₀.patternRowWeight 0 = 2 := by rw [patternRowWeight_submatrix_equiv]; simpa using hi₀
    rwa [patternRowWeight_apply, Fin.sum_univ_four] at this
  have hexτ : ∃ τ : Equiv.Perm (Fin 4),
      N₀ 0 (τ 0) = 1 ∧ N₀ 0 (τ 1) = 1 ∧ N₀ 0 (τ 2) = 0 ∧ N₀ 0 (τ 3) = 0 := by
    rcases hN₀01.eq_zero_or_eq_one 0 0 with h0 | h0 <;>
      rcases hN₀01.eq_zero_or_eq_one 0 1 with h1 | h1 <;>
      rcases hN₀01.eq_zero_or_eq_one 0 2 with h2 | h2 <;>
      rcases hN₀01.eq_zero_or_eq_one 0 3 with h3 | h3
    any_goals omega
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by simp [Equiv.swap_apply_def, h0, h1, h2, h3]⟩
    · exact ⟨Equiv.swap 0 3, by simp [Equiv.swap_apply_def, h0, h1, h2, h3]⟩
    · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def, h0, h1, h2, h3]⟩
    · exact ⟨Equiv.swap 1 3, by simp [Equiv.swap_apply_def, h0, h1, h2, h3]⟩
    · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_def, h0, h1, h2, h3]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1, h2, h3]⟩
  obtain ⟨τ, hτ⟩ := hexτ
  let N := N₀.submatrix (Equiv.refl _) τ
  have hp : M.PermEquiv N := hp₀.trans ((permEquiv_iff N₀ N).mpr ⟨1, τ, rfl⟩)
  exact hp.supportsRatOrthogonal_iff.mpr (supportsRatOrthogonal_fin_four_row_zero_norm
    (hp.isZeroOnePattern_iff.mp h01) (hp.isStronglyQuadrangular_iff.mp hSQ)
    (fun i ↦ by simp only [N, N₀, patternRowWeight_submatrix_equiv]; exact hrow _)
    (fun j ↦ by simp only [N, N₀, patternColWeight_submatrix_equiv]; exact hcol _) hτ)

private lemma supportsRatOrthogonal_of_le_four_aux {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern)
    (hNZ : M.HasNoZeroRowOrCol) (hSQ : M.IsStronglyQuadrangular) : M.SupportsRatOrthogonal := by
  have h1 : ∀ M₁ : Matrix (Fin 1) (Fin 1) ℕ, M₁.IsZeroOnePattern → M₁.HasNoZeroRowOrCol →
      M₁.IsStronglyQuadrangular → M₁.SupportsRatOrthogonal :=
    fun _ h01₁ hNZ₁ _ ↦ supportsRatOrthogonal_fin_one h01₁ hNZ₁
  have h2 : ∀ M₂ : Matrix (Fin 2) (Fin 2) ℕ, M₂.IsZeroOnePattern → M₂.HasNoZeroRowOrCol →
      M₂.IsStronglyQuadrangular → M₂.SupportsRatOrthogonal := fun M₂ h01₂ hNZ₂ hSQ₂ ↦
    (min_weight_two_or_eq_one hNZ₂).elim
      (supportsRatOrthogonal_of_min_weight_one h1 h01₂ hNZ₂ hSQ₂)
      fun ⟨hr, _⟩ ↦ supportsRatOrthogonal_fin_two_min_two h01₂ hr
  have h3 : ∀ M₃ : Matrix (Fin 3) (Fin 3) ℕ, M₃.IsZeroOnePattern → M₃.HasNoZeroRowOrCol →
      M₃.IsStronglyQuadrangular → M₃.SupportsRatOrthogonal := fun M₃ h01₃ hNZ₃ hSQ₃ ↦
    (min_weight_two_or_eq_one hNZ₃).elim
      (supportsRatOrthogonal_of_min_weight_one h2 h01₃ hNZ₃ hSQ₃)
      fun ⟨hr, hc⟩ ↦ supportsRatOrthogonal_fin_three_min_two h01₃ (hSQ₃.isQuadrangular h01₃) hr hc
  interval_cases n
  · exact (supportsRatOrthogonal_iff M).mpr ⟨1, Submonoid.one_mem _, by ext i; exact i.elim0⟩
  · exact h1 M h01 hNZ hSQ
  · exact h2 M h01 hNZ hSQ
  · exact h3 M h01 hNZ hSQ
  · rcases min_weight_two_or_eq_one hNZ with hw1 | ⟨hr, hc⟩
    · exact supportsRatOrthogonal_of_min_weight_one h3 h01 hNZ hSQ hw1
    · by_cases hw2 : (∃ i, M.patternRowWeight i = 2) ∨ (∃ j, M.patternColWeight j = 2)
      · rcases hw2 with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
        · exact supportsRatOrthogonal_fin_four_row_wt_two h01 hSQ hr hc i₀ hi₀
        · exact (supportsRatOrthogonal_transpose_iff M).mp
            (supportsRatOrthogonal_fin_four_row_wt_two h01.transpose
              ((isStronglyQuadrangular_transpose_iff M).mpr hSQ)
              (fun j ↦ by simpa only [patternRowWeight_transpose] using hc j)
              (fun i ↦ by simpa only [patternColWeight_transpose] using hr i) j₀
              (by simpa only [patternRowWeight_transpose] using hj₀))
      · push Not at hw2
        exact supportsRatOrthogonal_fin_four_min_three h01
          (fun i ↦ by have := hr i; have := hw2.1 i; omega)
          (fun j ↦ by have := hc j; have := hw2.2 j; omega)

/-- Severini–Szöllősi characterization of rational orthogonal support up to order `4`: a
`(0,1)`-pattern of order `n ≤ 4` supports a rational orthogonal matrix if and only if it has no
zero row or column and is strongly quadrangular. -/
theorem supportsRatOrthogonal_iff_of_le_four {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern) :
    M.SupportsRatOrthogonal ↔ M.HasNoZeroRowOrCol ∧ M.IsStronglyQuadrangular :=
  ⟨fun h ↦ ⟨h.supportsRealOrthogonal.supportsUnitary.hasNoZeroRowOrCol,
      h.supportsRealOrthogonal.supportsUnitary.isStronglyQuadrangular⟩,
    fun ⟨hNZ, hSQ⟩ ↦ supportsRatOrthogonal_of_le_four_aux hn h01 hNZ hSQ⟩

/-- Severini–Szöllősi characterization of real orthogonal support up to order `4`. -/
theorem supportsRealOrthogonal_iff_of_le_four {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern) :
    M.SupportsRealOrthogonal ↔ M.HasNoZeroRowOrCol ∧ M.IsStronglyQuadrangular :=
  ⟨fun h ↦ ⟨h.supportsUnitary.hasNoZeroRowOrCol, h.supportsUnitary.isStronglyQuadrangular⟩,
    fun ⟨hNZ, hSQ⟩ ↦ (supportsRatOrthogonal_of_le_four_aux hn h01 hNZ hSQ).supportsRealOrthogonal⟩

/-- Severini–Szöllősi characterization of unitary support up to order `4`. -/
theorem supportsUnitary_iff_of_le_four {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern) :
    M.SupportsUnitary ↔ M.HasNoZeroRowOrCol ∧ M.IsStronglyQuadrangular :=
  ⟨fun h ↦ ⟨h.hasNoZeroRowOrCol, h.isStronglyQuadrangular⟩,
    fun ⟨hNZ, hSQ⟩ ↦
      (supportsRatOrthogonal_of_le_four_aux hn h01 hNZ hSQ).supportsRealOrthogonal.supportsUnitary⟩

/-- Equivalence of rational orthogonal support, real orthogonal support, unitary support, and
strong quadrangularity without zero rows or columns for `(0,1)`-patterns of order `n ≤ 4`. -/
theorem tfae_supportsUnitary_of_le_four {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern) :
    List.TFAE [M.SupportsRatOrthogonal, M.SupportsRealOrthogonal, M.SupportsUnitary,
      M.HasNoZeroRowOrCol ∧ M.IsStronglyQuadrangular] := by
  tfae_have 1 → 2 := SupportsRatOrthogonal.supportsRealOrthogonal
  tfae_have 2 → 3 := SupportsRealOrthogonal.supportsUnitary
  tfae_have 3 → 4 := fun h ↦ ⟨h.hasNoZeroRowOrCol, h.isStronglyQuadrangular⟩
  tfae_have 4 → 1 := fun ⟨hNZ, hSQ⟩ ↦ supportsRatOrthogonal_of_le_four_aux hn h01 hNZ hSQ
  tfae_finish

end SeveriniSzollosi

/-! ### 3. Sharpness counterexamples for the no-zero-row-or-column condition -/

section Counterexamples

private lemma isRowStronglyQuadrangular_zero {m n : Type*} [Fintype n] :
    (0 : Matrix m n ℕ).IsRowStronglyQuadrangular := by
  rw [isRowStronglyQuadrangular_iff]
  intro S hS; rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · obtain ⟨_, _, _, hinn⟩ := hS i hi; simp at hinn

/-- The zero pattern of any finite order is vacuously strongly quadrangular. -/
theorem isStronglyQuadrangular_zero {n : Type*} [Fintype n] :
    (0 : Matrix n n ℕ).IsStronglyQuadrangular :=
  (isStronglyQuadrangular_iff _).mpr ⟨isRowStronglyQuadrangular_zero,
    by rw [isColStronglyQuadrangular_iff, transpose_zero]; exact isRowStronglyQuadrangular_zero⟩

/-- For `n ≥ 1`, the zero pattern on `Fin n` fails `Matrix.HasNoZeroRowOrCol`. -/
theorem not_hasNoZeroRowOrCol_zero_fin {n : ℕ} [NeZero n] :
    ¬ (0 : Matrix (Fin n) (Fin n) ℕ).HasNoZeroRowOrCol := by
  intro h; have := h.one_le_patternRowWeight 0; simp at this

/-- For `n ≥ 1`, the zero pattern on `Fin n` is strongly quadrangular yet supports no unitary
matrix. -/
theorem not_supportsUnitary_zero_fin {n : ℕ} [NeZero n] :
    ¬ (0 : Matrix (Fin n) (Fin n) ℕ).SupportsUnitary :=
  fun h ↦ not_hasNoZeroRowOrCol_zero_fin h.hasNoZeroRowOrCol

private lemma isStronglyQuadrangular_allOnes {n : Type*} [Fintype n] :
    (Matrix.of fun (_ _ : n) ↦ (1 : ℕ)).IsStronglyQuadrangular := by
  have hr : (Matrix.of fun (_ _ : n) ↦ (1 : ℕ)).IsRowStronglyQuadrangular := by
    rw [isRowStronglyQuadrangular_iff]
    intro S hS; rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · obtain ⟨i', hi'S, hi'ne, _⟩ := hS i hi
      have h2 : 2 ≤ S.card := by
        classical
        have hsub : ({i, i'} : Finset n) ⊆ S := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi
          · rwa [Finset.mem_singleton.mp hx']
        simpa [Finset.card_pair hi'ne.symm] using Finset.card_le_card hsub
      have huniv : (Matrix.of fun (_ _ : n) ↦ (1 : ℕ)).heavyCols S = Finset.univ := by
        ext j; simp [h2]
      rw [huniv, Finset.card_univ]; exact S.card_le_univ
  exact (isStronglyQuadrangular_iff _).mpr ⟨hr, (isColStronglyQuadrangular_iff _).mpr hr⟩

/-- The `(0,1)`-pattern `J_m ⊕ [0]` on `Fin (m + 1)` obtained by bordering the `m × m` all-ones
pattern with a zero row and zero column. -/
def allOnesPlusZero (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Matrix.of fun (_ _ : Fin m) ↦ 1) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℕ))

/-- Definitional characterization of `Matrix.allOnesPlusZero`. -/
theorem allOnesPlusZero_def (m : ℕ) :
    allOnesPlusZero m =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Matrix.of fun (_ _ : Fin m) ↦ 1) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℕ)) := by
  rfl

/-- Entrywise evaluation of `Matrix.allOnesPlusZero`. -/
@[simp, grind =]
theorem allOnesPlusZero_apply (m : ℕ) (i j : Fin (m + 1)) :
    allOnesPlusZero m i j =
      (fromBlocks (Matrix.of fun (_ _ : Fin m) ↦ 1) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℕ))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rfl

/-- `Matrix.allOnesPlusZero m` is a `(0,1)`-pattern. -/
theorem isZeroOnePattern_allOnesPlusZero (m : ℕ) : (allOnesPlusZero m).IsZeroOnePattern := by
  rw [allOnesPlusZero_def, isZeroOnePattern_reindex_iff, isZeroOnePattern_fromBlocks_zero_iff]
  exact ⟨(isZeroOnePattern_iff _).mpr fun _ _ ↦ Or.inr rfl, isZeroOnePattern_zero⟩

/-- `Matrix.allOnesPlusZero m` is strongly quadrangular for every `m : ℕ`. -/
theorem isStronglyQuadrangular_allOnesPlusZero (m : ℕ) :
    (allOnesPlusZero m).IsStronglyQuadrangular := by
  rw [allOnesPlusZero_def, isStronglyQuadrangular_reindex_iff,
    isStronglyQuadrangular_fromBlocks_zero_iff]
  exact ⟨isStronglyQuadrangular_allOnes, isStronglyQuadrangular_zero⟩

/-- `Matrix.allOnesPlusZero m` fails `Matrix.HasNoZeroRowOrCol`. -/
theorem not_hasNoZeroRowOrCol_allOnesPlusZero (m : ℕ) :
    ¬ (allOnesPlusZero m).HasNoZeroRowOrCol := by
  rw [allOnesPlusZero_def, hasNoZeroRowOrCol_reindex_iff, hasNoZeroRowOrCol_fromBlocks_zero_iff]
  exact fun ⟨_, h0⟩ ↦ not_hasNoZeroRowOrCol_zero_fin h0

/-- `Matrix.allOnesPlusZero m` (`J_m ⊕ [0]`) supports no unitary matrix. -/
theorem not_supportsUnitary_allOnesPlusZero (m : ℕ) : ¬ (allOnesPlusZero m).SupportsUnitary :=
  fun h ↦ not_hasNoZeroRowOrCol_allOnesPlusZero m h.hasNoZeroRowOrCol

/-- For each `n ∈ {2, 3, 4}`, `J_{n - 1} ⊕ [0]` (reindexed to `Fin n`) is a strongly quadrangular
`(0,1)`-pattern failing `Matrix.HasNoZeroRowOrCol` and supporting no unitary matrix. -/
theorem exists_stronglyQuadrangular_not_supportsUnitary_of_mem_two_three_four
    {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4) :
    let h1 : 1 ≤ n := by omega
    let M : Matrix (Fin n) (Fin n) ℕ :=
      reindex (finCongr (Nat.sub_add_cancel h1)) (finCongr (Nat.sub_add_cancel h1))
        (allOnesPlusZero (n - 1))
    M.IsZeroOnePattern ∧ M.IsStronglyQuadrangular ∧
      ¬ M.HasNoZeroRowOrCol ∧ ¬ M.SupportsUnitary := by
  intro h1 M
  have hNZ : ¬ M.HasNoZeroRowOrCol := by
    dsimp only [M]; rw [hasNoZeroRowOrCol_reindex_iff]
    exact not_hasNoZeroRowOrCol_allOnesPlusZero (n - 1)
  refine ⟨?_, ?_, hNZ, fun hsup ↦ hNZ hsup.hasNoZeroRowOrCol⟩
  · dsimp only [M]; rw [isZeroOnePattern_reindex_iff]; exact isZeroOnePattern_allOnesPlusZero _
  · dsimp only [M]; rw [isStronglyQuadrangular_reindex_iff]
    exact isStronglyQuadrangular_allOnesPlusZero _

end Counterexamples

end Matrix
