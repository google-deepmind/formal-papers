module

public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.LinearAlgebra.Matrix.Permutative.CirculantThree
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover

/-!
# Classification and Permutation-Span Coincidence of Order-Three Orthogonal Permutative Matrices

Complete classification of `3 × 3` orthogonal permutative matrices (OPMs) over fields into the
four algebraic curve families `Matrix.opmThreeFamilyX₁`, `Matrix.opmThreeFamilyYNeg₁`,
`Matrix.opmThreeFamilyZ₁`, and `Matrix.opmThreeFamilyWNeg₁`, pairwise disjointness and marginal
row-sum characterizations away from characteristic `2`, the subgroup `Matrix.opmThreeSubgroup` of
`Matrix.orthogonalGroup (Fin 3) K`, coincidence of `O_3(K) ∩ L_3(K)` with `OPM_3(K)` via Kapoor's
row/column-sum criterion and two-entry equal-multiset elimination, and rational, `ZMod 5`,
`GaloisField 2 2`, and `Fin 2` sharpness witnesses, proved under standard Lean axioms.

## Main declarations

- Transposition-pair collapse:
  `Matrix.exists_eq_of_mem_orthogonalGroup_fin_three_of_not_threeCycles`.
- Complete classification, disjointness, marginal-sum criteria, and subgroup structure:
  `Matrix.isOrthogonalPermutative_fin_three_iff`, `Matrix.pairwise_disjoint_opmThreeFamilies`,
  `Matrix.mem_opmThreeFamilyX₁_iff_isOrthogonalPermutative`,
  `Matrix.mem_opmThreeFamilyYNeg₁_iff_isOrthogonalPermutative`,
  `Matrix.mem_opmThreeFamilyZ₁_iff_isOrthogonalPermutative`,
  `Matrix.mem_opmThreeFamilyWNeg₁_iff_isOrthogonalPermutative`,
  `Matrix.isOrthogonalPermutative_fin_three_row_sum_eq_one_iff`,
  `Matrix.isOrthogonalPermutative_fin_three_row_sum_eq_neg_one_iff`,
  `Matrix.IsOrthogonalPermutative.mul_fin_three`,
  `Matrix.IsOrthogonalPermutative.transpose_fin_three`,
  `Matrix.IsOrthogonalPermutative.inv_fin_three`, `Matrix.opmThreeSubgroup`,
  `Matrix.opmThreeSubgroup_def`, `Matrix.mem_opmThreeSubgroup_iff`.
- Coincidence with `O_3(K) ∩ L_3(K)` via Kapoor and two-entry elimination:
  `Matrix.isPermutative_of_mem_orthogonalGroup_fin_three_of_row_col_sum_eq`,
  `Matrix.mem_permSpan_iff_isPermutative_of_mem_orthogonalGroup_fin_three`,
  `Matrix.orthogonalGroup_inter_permSpan_fin_three`.
- Curve realizations and sharpness witnesses:
  `Matrix.groverMatrix_three_eq_opmThreeCirculantPlus`,
  `Matrix.groverMatrix_three_mem_opmThreeFamilyX₁`,
  `Matrix.opmThreeCirculantPlus_three_sevenths_mem_opmThreeFamilyX₁`,
  `Matrix.injective_row_zero_opmThreeCirculantPlus_three_sevenths`,
  `Matrix.swap_mul_opmThreeCirculantPlus_three_sevenths_mem_opmThreeFamilyZ₁`,
  `Matrix.opmThreeCirculantPlus_four_three_mem_opmThreeFamilyX₁_zmod_five`,
  `Matrix.exists_root_galoisField_two_two`, `Matrix.charTwoNonPermutativeFinThree`,
  `Matrix.charTwoNonPermutativeFinThree_def`,
  `Matrix.charTwoNonPermutativeFinThree_mem_orthogonalGroup`,
  `Matrix.charTwoNonPermutativeFinThree_mem_permSpan`,
  `Matrix.not_isPermutative_charTwoNonPermutativeFinThree`,
  `Matrix.charTwoNonPermutativeFinThree_witness`,
  `Matrix.finTwoRatOrthogonalWitness_mem_orthogonalGroup`,
  `Matrix.finTwoRatOrthogonalWitness_not_mem_permSpan`,
  `Matrix.not_isPermutative_finTwoRatOrthogonalWitness`,
  `Matrix.not_isPermutative_one_add_swap_one_two_permMatrix`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Transposition-pair collapse for order-3 orthogonal matrices -/

section TranspositionPairCollapse

private lemma fin_three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma row_ne_of_mem_orthogonalGroup {R : Type*} [CommRing R] [Nontrivial R]
    {B : Matrix (Fin 3) (Fin 3) R} (hB : B ∈ Matrix.orthogonalGroup (Fin 3) R)
    {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) : B i₁ ≠ B i₂ := fun heq ↦ by
  have hR := (mem_orthogonalGroup_iff (Fin 3) R).mp hB
  have hdiag : ∑ j : Fin 3, B i₁ j * B i₁ j = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hR i₁) i₁
  have hoff : ∑ j : Fin 3, B i₁ j * B i₂ j = 0 := by
    simpa [Matrix.mul_apply, hne] using congrFun (congrFun hR i₁) i₂
  rw [heq] at hdiag hoff
  exact one_ne_zero (hdiag.symm.trans hoff)

private lemma perm_fin_three_eq_of_zero_one {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) : σ = τ := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · have hsum : σ 0 + σ 1 + σ 2 = τ 0 + τ 1 + τ 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using
        (Equiv.sum_comp σ fun k : Fin 3 ↦ k).trans (Equiv.sum_comp τ fun k : Fin 3 ↦ k).symm
    rw [h0, h1] at hsum
    exact add_left_cancel hsum

private lemma perm_fin_three_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.addRight 1 ∨ σ = Equiv.addRight 2 := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases fin_three_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin_three_cases (σ 1) with h1 | h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · exact Or.inl (perm_fin_three_eq_of_zero_one h0 h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (perm_fin_three_eq_of_zero_one h0 h1))))
  · exact Or.inr (Or.inl (perm_fin_three_eq_of_zero_one h0 h1))
  · exact absurd (h0.trans h1.symm) h01
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (perm_fin_three_eq_of_zero_one h0 h1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (perm_fin_three_eq_of_zero_one h0 h1)))))
  · exact Or.inr (Or.inr (Or.inl (perm_fin_three_eq_of_zero_one h0 h1)))
  · exact absurd (h0.trans h1.symm) h01

private lemma eq_of_canonical_two_transpositions {R : Type*} [CommRing R] [NoZeroDivisors R]
    {y : Fin 3 → R}
    (hM : Matrix.of ![![y 0, y 1, y 2], ![y 1, y 0, y 2], ![y 2, y 1, y 0]] ∈
      Matrix.orthogonalGroup (Fin 3) R) : y 1 = y 2 := by
  have hR := (mem_orthogonalGroup_iff (Fin 3) R).mp hM
  have hC := (mem_orthogonalGroup_iff' (Fin 3) R).mp hM
  have hr01 : y 0 * y 1 + y 1 * y 0 + y 2 * y 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hR 0) 1
  have hc01 : y 0 * y 1 + y 1 * y 0 + y 2 * y 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hC 0) 1
  have hr02 : y 0 * y 2 + y 1 * y 1 + y 2 * y 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hR 0) 2
  have hc02 : y 0 * y 2 + y 1 * y 2 + y 2 * y 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hC 0) 2
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination hr01 - hc01 + hr02 - hc02))

private lemma eq_of_canonical_transposition_cycle {R : Type*} [CommRing R] [NoZeroDivisors R]
    {y : Fin 3 → R}
    (hM : Matrix.of ![![y 0, y 1, y 2], ![y 1, y 0, y 2], ![y 1, y 2, y 0]] ∈
      Matrix.orthogonalGroup (Fin 3) R) : y 1 = y 2 := by
  have hR := (mem_orthogonalGroup_iff (Fin 3) R).mp hM
  have hC := (mem_orthogonalGroup_iff' (Fin 3) R).mp hM
  have hr01 : y 0 * y 1 + y 1 * y 0 + y 2 * y 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hR 0) 1
  have hc01 : y 0 * y 1 + y 1 * y 0 + y 1 * y 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hC 0) 1
  have hr12 : y 1 * y 1 + y 0 * y 2 + y 2 * y 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hR 1) 2
  have hc12 : y 1 * y 2 + y 0 * y 2 + y 2 * y 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hC 1) 2
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination hr01 - hc01 + hr12 - hc12))

private lemma exists_pair_eq_of_apply_eq {R : Type*} {x : Fin 3 → R}
    (τ : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) (h : x (τ i) = x (τ j)) :
    x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
  have hne : τ i ≠ τ j := τ.injective.ne hij
  rcases fin_three_cases (τ i) with ha | ha | ha <;>
    rcases fin_three_cases (τ j) with hb | hb | hb <;> simp_all [eq_comm]

private lemma collapse_of_row_one_transposition {R : Type*} [CommRing R] [NoZeroDivisors R]
    {B : Matrix (Fin 3) (Fin 3) R} (hB : B ∈ Matrix.orthogonalGroup (Fin 3) R)
    {x : Fin 3 → R} {σ₁ σ₂ : Equiv.Perm (Fin 3)}
    (hrows : ∀ i j : Fin 3, B i j = x ((![1, σ₁, σ₂] : Fin 3 → Equiv.Perm (Fin 3)) i j))
    (hσ₁ : σ₁ = Equiv.swap 0 1 ∨ σ₁ = Equiv.swap 0 2 ∨ σ₁ = Equiv.swap 1 2) :
    x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Or.inl (Subsingleton.elim _ _)
  let τ₁ : Equiv.Perm (Fin 3) :=
    if σ₁ = Equiv.swap 0 1 then 1
    else if σ₁ = Equiv.swap 0 2 then Equiv.swap 1 2 else Equiv.swap 0 2
  have hτ₁_conj : τ₁⁻¹ * σ₁ * τ₁ = Equiv.swap 0 1 := by
    rcases hσ₁ with rfl | rfl | rfl <;> exact perm_fin_three_eq_of_zero_one (by decide) (by decide)
  let C : Matrix (Fin 3) (Fin 3) R := B * (τ₁⁻¹).permMatrix R
  have hC : C ∈ Matrix.orthogonalGroup (Fin 3) R :=
    Submonoid.mul_mem _ hB (permMatrix_mem_orthogonalGroup R τ₁⁻¹)
  let y : Fin 3 → R := x ∘ τ₁
  let π₂ : Equiv.Perm (Fin 3) := τ₁⁻¹ * σ₂ * τ₁
  have hCrows : ∀ i j : Fin 3,
      C i j = y ((![1, Equiv.swap 0 1, π₂] : Fin 3 → Equiv.Perm (Fin 3)) i j) := by
    intro i j
    rw [show C i j = B i (τ₁ j) by simp [C, mul_permMatrix_apply, Equiv.Perm.inv_def], hrows]
    fin_cases i
    · rfl
    · simp [y, ← hτ₁_conj, Equiv.Perm.mul_apply]
    · simp [y, π₂, Equiv.Perm.mul_apply]
  have hy_to_x {i j : Fin 3} (hij : i ≠ j) (hy : y i = y j) :
      x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 :=
    exists_pair_eq_of_apply_eq τ₁ hij hy
  rcases perm_fin_three_cases π₂ with hπ | hπ | hπ | hπ | hπ | hπ
  · exact (row_ne_of_mem_orthogonalGroup hC (i₁ := 0) (i₂ := 2) (by decide)
      (funext fun j ↦ by simp [hCrows, hπ])).elim
  · exact (row_ne_of_mem_orthogonalGroup hC (i₁ := 1) (i₂ := 2) (by decide)
      (funext fun j ↦ by simp [hCrows, hπ])).elim
  · refine hy_to_x (by decide) (eq_of_canonical_two_transpositions ?_)
    convert hC using 1
    ext i j
    rw [hCrows, hπ]
    fin_cases i <;> fin_cases j <;> rfl
  · have hy : (y ∘ Equiv.swap 0 1) 1 = (y ∘ Equiv.swap 0 1) 2 := by
      refine eq_of_canonical_two_transpositions ?_
      convert Submonoid.mul_mem _ hC (permMatrix_mem_orthogonalGroup R (Equiv.swap 0 1)) using 1
      ext i j
      rw [mul_permMatrix_apply, Equiv.symm_swap, hCrows, hπ]
      fin_cases i <;> fin_cases j <;> rfl
    exact hy_to_x (i := 0) (j := 2) (by decide) (by simpa [Equiv.swap_apply_def] using hy)
  · refine hy_to_x (by decide) (eq_of_canonical_transposition_cycle ?_)
    convert hC using 1
    ext i j
    rw [hCrows, hπ]
    fin_cases i <;> fin_cases j <;> rfl
  · have hy : (y ∘ Equiv.swap 0 1) 1 = (y ∘ Equiv.swap 0 1) 2 := by
      refine eq_of_canonical_transposition_cycle ?_
      convert Submonoid.mul_mem _ hC (permMatrix_mem_orthogonalGroup R (Equiv.swap 0 1)) using 1
      ext i j
      rw [mul_permMatrix_apply, Equiv.symm_swap, hCrows, hπ]
      fin_cases i <;> fin_cases j <;> rfl
    exact hy_to_x (i := 0) (j := 2) (by decide) (by simpa [Equiv.swap_apply_def] using hy)

/-- **Transposition-pair collapse lemma**: if `B ∈ Matrix.orthogonalGroup (Fin 3) R` over a
commutative ring without zero divisors has rows `r_i = x ∘ π_i` with `π_0 = 1`, `π_1, π_2 ≠ 1`,
`π_1 ≠ π_2`, and `{π_1, π_2}` is not the pair `{Equiv.addRight 1, Equiv.addRight 2}` of
`3`-cycles, then at least two of `x 0, x 1, x 2` are equal. -/
theorem exists_eq_of_mem_orthogonalGroup_fin_three_of_not_threeCycles
    {R : Type*} [CommRing R] [NoZeroDivisors R]
    {B : Matrix (Fin 3) (Fin 3) R} (hB : B ∈ Matrix.orthogonalGroup (Fin 3) R)
    {x : Fin 3 → R} {π : Fin 3 → Equiv.Perm (Fin 3)}
    (hrows : ∀ i j : Fin 3, B i j = x (π i j))
    (hπ₀ : π 0 = 1) (hπ₁ : π 1 ≠ 1) (hπ₂ : π 2 ≠ 1) (hπ₁₂ : π 1 ≠ π 2)
    (hcycle : ({π 1, π 2} : Set (Equiv.Perm (Fin 3))) ≠
      {Equiv.addRight 1, Equiv.addRight 2}) :
    x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
  have hrows' : ∀ i j : Fin 3,
      B i j = x ((![1, π 1, π 2] : Fin 3 → Equiv.Perm (Fin 3)) i j) := by
    intro i j
    rw [hrows]
    fin_cases i <;> simp [hπ₀]
  have h1_or : (π 1 = Equiv.swap 0 1 ∨ π 1 = Equiv.swap 0 2 ∨ π 1 = Equiv.swap 1 2) ∨
      (π 1 = Equiv.addRight 1 ∨ π 1 = Equiv.addRight 2) := by
    rcases perm_fin_three_cases (π 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exact (hπ₁ h1).elim
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  rcases h1_or with h1_tr | h1_cyc
  · exact collapse_of_row_one_transposition hB hrows' h1_tr
  · have h2_tr : π 2 = Equiv.swap 0 1 ∨ π 2 = Equiv.swap 0 2 ∨ π 2 = Equiv.swap 1 2 := by
      rcases perm_fin_three_cases (π 2) with h2 | h2 | h2 | h2 | h2 | h2
      · exact (hπ₂ h2).elim
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
      · rcases h1_cyc with h1 | h1
        · exact (hπ₁₂ (h1.trans h2.symm)).elim
        exfalso
        apply hcycle
        rw [h1, h2, Set.pair_comm]
      · rcases h1_cyc with h1 | h1
        · exfalso
          apply hcycle
          rw [h1, h2]
        exact (hπ₁₂ (h1.trans h2.symm)).elim
    exact collapse_of_row_one_transposition (σ₁ := π 2) (σ₂ := π 1)
      (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R (Equiv.swap 1 2)) hB)
      (fun i j ↦ by
        rw [permMatrix_mul_apply, hrows']
        fin_cases i <;> simp [Equiv.swap_apply_def])
      h2_tr

end TranspositionPairCollapse

/-! ### 2. Complete classification and subgroup structure of order-3 OPMs -/

section OrderThreeClassification

private lemma swap_one_two_permMatrix_mul_self {R : Type*} [Semiring R] :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * (Equiv.swap (1 : Fin 3) 2).permMatrix R = 1 := by
  rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]

private lemma swap_one_two_permMatrix_mul_cancel_left {R : Type*} [Semiring R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R *
      ((Equiv.swap (1 : Fin 3) 2).permMatrix R * A) = A := by
  rw [← Matrix.mul_assoc, swap_one_two_permMatrix_mul_self, Matrix.one_mul]

private lemma transpose_swap_one_two_permMatrix {R : Type*} [Semiring R] :
    ((Equiv.swap (1 : Fin 3) 2).permMatrix R)ᵀ = (Equiv.swap (1 : Fin 3) 2).permMatrix R := by
  rw [transpose_permMatrix, Equiv.Perm.inv_def, Equiv.symm_swap]

private lemma det_neg_fin_three {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    (-A).det = -A.det := by
  rw [det_neg, Fintype.card_fin]
  ring

private lemma row_comp_perm_mem_circulant_of_pair_eq {R : Type*} {x : Fin 3 → R}
    (hpair : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) (σ : Equiv.Perm (Fin 3)) :
    (x ∘ σ) = x ∨ (x ∘ σ) = (fun j ↦ x (j + 2)) ∨ (x ∘ σ) = (fun j ↦ x (j + 1)) := by
  rcases perm_fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases hpair with h | h | h
    · exact Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h])
    · exact Or.inr (Or.inr (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
    · exact Or.inr (Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
  · rcases hpair with h | h | h
    · exact Or.inr (Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
    · exact Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h])
    · exact Or.inr (Or.inr (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
  · rcases hpair with h | h | h
    · exact Or.inr (Or.inr (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
    · exact Or.inr (Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h]))
    · exact Or.inl (by funext j; fin_cases j <;> simp [Equiv.swap_apply_def, h])
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private lemma eq_rowCirculant_or_swap_mul_eq_rowCirculant {R : Type*} [CommRing R] [IsDomain R]
    {B : Matrix (Fin 3) (Fin 3) R} (hB : B.IsOrthogonalPermutative) :
    B = rowCirculant (B 0) ∨
      (Equiv.swap (1 : Fin 3) 2).permMatrix R * B = rowCirculant (B 0) := by
  have hOrth := hB.mem_orthogonalGroup
  have hPerm := hB.isPermutative
  rw [isPermutative_iff_row_zero] at hPerm
  obtain ⟨σ₁, hσ₁⟩ := hPerm 1
  obtain ⟨σ₂, hσ₂⟩ := hPerm 2
  have hr01 : B 0 ≠ B 1 := row_ne_of_mem_orthogonalGroup hOrth (by decide)
  have hr02 : B 0 ≠ B 2 := row_ne_of_mem_orthogonalGroup hOrth (by decide)
  have hr12 : B 1 ≠ B 2 := row_ne_of_mem_orthogonalGroup hOrth (by decide)
  have hrows : ∀ i j : Fin 3, B i j = B 0 ((![1, σ₁, σ₂] : Fin 3 → Equiv.Perm (Fin 3)) i j) := by
    intro i j
    fin_cases i
    · rfl
    · exact hσ₁ j
    · exact hσ₂ j
  have hσ₁_ne1 : σ₁ ≠ 1 := fun h ↦ hr01 (funext fun j ↦ by simpa [h] using (hσ₁ j).symm)
  have hσ₂_ne1 : σ₂ ≠ 1 := fun h ↦ hr02 (funext fun j ↦ by simpa [h] using (hσ₂ j).symm)
  have hσ₁₂ : σ₁ ≠ σ₂ := fun h ↦ hr12 (funext fun j ↦ by rw [hσ₁, hσ₂, h])
  have htwo_rows :
      (B 1 = (fun j ↦ B 0 (j + 2)) ∧ B 2 = (fun j ↦ B 0 (j + 1))) ∨
      (B 1 = (fun j ↦ B 0 (j + 1)) ∧ B 2 = (fun j ↦ B 0 (j + 2))) := by
    by_cases hcyc : ({σ₁, σ₂} : Set (Equiv.Perm (Fin 3))) = {Equiv.addRight 1, Equiv.addRight 2}
    · have hmem₁ : σ₁ ∈ ({Equiv.addRight 1, Equiv.addRight 2} : Set (Equiv.Perm (Fin 3))) :=
        hcyc ▸ Set.mem_insert _ _
      have hmem₂ : σ₂ ∈ ({Equiv.addRight 1, Equiv.addRight 2} : Set (Equiv.Perm (Fin 3))) :=
        hcyc ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rcases hmem₁ with rfl | h1' <;> rcases hmem₂ with rfl | h2'
      · exact (hσ₁₂ rfl).elim
      · rw [Set.mem_singleton_iff] at h2'
        subst h2'
        exact Or.inr ⟨funext hσ₁, funext hσ₂⟩
      · rw [Set.mem_singleton_iff] at h1'
        subst h1'
        exact Or.inl ⟨funext hσ₁, funext hσ₂⟩
      · rw [Set.mem_singleton_iff] at h1' h2'
        exact (hσ₁₂ (h1'.trans h2'.symm)).elim
    · have hpair := exists_eq_of_mem_orthogonalGroup_fin_three_of_not_threeCycles
        hOrth hrows rfl hσ₁_ne1 hσ₂_ne1 hσ₁₂ hcyc
      have hb1 : B 1 = B 0 ∘ σ₁ := funext hσ₁
      have hb2 : B 2 = B 0 ∘ σ₂ := funext hσ₂
      rcases row_comp_perm_mem_circulant_of_pair_eq hpair σ₁ with c1 | c1 | c1
      · exact (hr01 (hb1.trans c1).symm).elim
      · rcases row_comp_perm_mem_circulant_of_pair_eq hpair σ₂ with c2 | c2 | c2
        · exact (hr02 (hb2.trans c2).symm).elim
        · exact (hr12 ((hb1.trans c1).trans (hb2.trans c2).symm)).elim
        · exact Or.inl ⟨hb1.trans c1, hb2.trans c2⟩
      · rcases row_comp_perm_mem_circulant_of_pair_eq hpair σ₂ with c2 | c2 | c2
        · exact (hr02 (hb2.trans c2).symm).elim
        · exact Or.inr ⟨hb1.trans c1, hb2.trans c2⟩
        · exact (hr12 ((hb1.trans c1).trans (hb2.trans c2).symm)).elim
  rcases htwo_rows with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · refine Or.inl ?_
    rw [rowCirculant_fin_three_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [congrFun hb1, congrFun hb2]
  · refine Or.inr ?_
    rw [rowCirculant_fin_three_eq_of]
    ext i j
    rw [permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, congrFun hb1, congrFun hb2]

private lemma rowCirculant_mem_X₁_or_YNeg₁_of_mem_orthogonalGroup {R : Type*} [CommRing R]
    [IsDomain R] {a : Fin 3 → R}
    (hOrth : rowCirculant a ∈ Matrix.orthogonalGroup (Fin 3) R) :
    rowCirculant a ∈ opmThreeFamilyX₁ R ∨ rowCirculant a ∈ opmThreeFamilyYNeg₁ R := by
  have hR := (mem_orthogonalGroup_iff (Fin 3) R).mp hOrth
  have h00 : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
    have h := congrFun (congrFun hR 0) 0
    rw [rowCirculant_fin_three_eq_of] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have h01 : a 0 * a 2 + a 1 * a 0 + a 2 * a 1 = 0 := by
    have h := congrFun (congrFun hR 0) 1
    rw [rowCirculant_fin_three_eq_of] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  rcases sq_eq_one_iff.mp (by linear_combination h00 + 2 * h01 : (a 0 + a 1 + a 2) ^ 2 = 1) with
    hsum | hsum
  · have ha : rowCirculant a = opmThreeCirculantPlus (a 0) (a 1) := by
      rw [rowCirculant_fin_three_eq_of, opmThreeCirculantPlus_eq_of,
        show a 2 = 1 - a 0 - a 1 by linear_combination hsum]
    rw [ha] at hOrth ⊢
    exact Or.inl ((opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff _ _).mpr
      ((opmThreeCirculantPlus_mem_orthogonalGroup_iff _ _).mp hOrth))
  · have ha : rowCirculant a = opmThreeCirculantMinus (a 0) (a 1) := by
      rw [rowCirculant_fin_three_eq_of, opmThreeCirculantMinus_eq_of,
        show a 2 = -1 - a 0 - a 1 by linear_combination hsum]
    rw [ha] at hOrth ⊢
    exact Or.inr ((opmThreeCirculantMinus_mem_opmThreeFamilyYNeg₁_iff _ _).mpr
      ((opmThreeCirculantMinus_mem_orthogonalGroup_iff _ _).mp hOrth))

/-- **Classification of order-`3` orthogonal permutative matrices**: over any field `K`, a
`3 × 3` matrix is orthogonal permutative if and only if it belongs to one of
`opmThreeFamilyX₁ K`, `opmThreeFamilyYNeg₁ K`, `opmThreeFamilyZ₁ K`, or
`opmThreeFamilyWNeg₁ K`. -/
theorem isOrthogonalPermutative_fin_three_iff {K : Type*} [Field K]
    {B : Matrix (Fin 3) (Fin 3) K} :
    B.IsOrthogonalPermutative ↔
      B ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyYNeg₁ K ∪
        opmThreeFamilyZ₁ K ∪ opmThreeFamilyWNeg₁ K := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · rcases eq_rowCirculant_or_swap_mul_eq_rowCirculant hB with hcirc | hswap
    · rcases rowCirculant_mem_X₁_or_YNeg₁_of_mem_orthogonalGroup
        (hcirc ▸ hB.mem_orthogonalGroup) with hX | hY
      · exact Or.inl (Or.inl (Or.inl (hcirc.symm ▸ hX)))
      · exact Or.inl (Or.inl (Or.inr (hcirc.symm ▸ hY)))
    · have hOrth : rowCirculant (B 0) ∈ Matrix.orthogonalGroup (Fin 3) K :=
        hswap ▸ Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup K _) hB.mem_orthogonalGroup
      have hBeq : B = (Equiv.swap (1 : Fin 3) 2).permMatrix K * rowCirculant (B 0) := by
        rw [← hswap, swap_one_two_permMatrix_mul_cancel_left]
      rcases rowCirculant_mem_X₁_or_YNeg₁_of_mem_orthogonalGroup hOrth with hX | hY
      · exact Or.inl (Or.inr (mem_opmThreeFamilyZ₁_iff.mpr ⟨rowCirculant (B 0), hX, hBeq⟩))
      · exact Or.inr (mem_opmThreeFamilyWNeg₁_iff.mpr ⟨rowCirculant (B 0), hY, hBeq⟩)
  · rintro (((hX | hY) | hZ) | hW)
    · exact isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ hX
    · exact isOrthogonalPermutative_of_mem_opmThreeFamilyYNeg₁ hY
    · exact isOrthogonalPermutative_of_mem_opmThreeFamilyZ₁ hZ
    · exact isOrthogonalPermutative_of_mem_opmThreeFamilyWNeg₁ hW

section DisjointnessAndMarginalSums

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma one_ne_neg_one_of_neZero_two : (1 : K) ≠ -1 := fun h ↦
  NeZero.ne (2 : K) (by linear_combination h)

/-- All four order-`3` OPM families are pairwise disjoint when `2 ≠ 0` in `K`. -/
theorem pairwise_disjoint_opmThreeFamilies :
    Pairwise (Function.onFun Disjoint
      ![opmThreeFamilyX₁ K, opmThreeFamilyYNeg₁ K, opmThreeFamilyZ₁ K, opmThreeFamilyWNeg₁ K]) := by
  have hr {S T : Set (Matrix (Fin 3) (Fin 3) K)} (hS : ∀ A ∈ S, ∑ j, A 0 j = 1)
      (hT : ∀ A ∈ T, ∑ j, A 0 j = -1) : Disjoint S T :=
    Set.disjoint_left.mpr fun A h1 h2 ↦
      one_ne_neg_one_of_neZero_two ((hS A h1).symm.trans (hT A h2))
  have hd {S T : Set (Matrix (Fin 3) (Fin 3) K)} (hS : ∀ A ∈ S, A.det = 1)
      (hT : ∀ A ∈ T, A.det = -1) : Disjoint S T :=
    Set.disjoint_left.mpr fun A h1 h2 ↦
      one_ne_neg_one_of_neZero_two ((hS A h1).symm.trans (hT A h2))
  have hXY := hr (fun _ h ↦ sum_row_eq_one_of_mem_opmThreeFamilyX₁ h 0)
    (fun _ h ↦ sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ h 0)
  have hXZ := hd (fun _ ↦ det_eq_one_of_mem_opmThreeFamilyX₁)
    (fun _ ↦ det_eq_neg_one_of_mem_opmThreeFamilyZ₁)
  have hXW := hr (fun _ h ↦ sum_row_eq_one_of_mem_opmThreeFamilyX₁ h 0)
    (fun _ h ↦ sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ h 0)
  have hYZ := (hr (fun _ h ↦ sum_row_eq_one_of_mem_opmThreeFamilyZ₁ h 0)
    (fun _ h ↦ sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ h 0)).symm
  have hYW := (hd (fun _ ↦ det_eq_one_of_mem_opmThreeFamilyWNeg₁)
    (fun _ ↦ det_eq_neg_one_of_mem_opmThreeFamilyYNeg₁)).symm
  have hZW := hr (fun _ h ↦ sum_row_eq_one_of_mem_opmThreeFamilyZ₁ h 0)
    (fun _ h ↦ sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ h 0)
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hij rfl).elim
  | 0, 1 => exact hXY | 0, 2 => exact hXZ | 0, 3 => exact hXW
  | 1, 0 => exact hXY.symm | 1, 2 => exact hYZ | 1, 3 => exact hYW
  | 2, 0 => exact hXZ.symm | 2, 1 => exact hYZ.symm | 2, 3 => exact hZW
  | 3, 0 => exact hXW.symm | 3, 1 => exact hYW.symm | 3, 2 => exact hZW.symm

/-- `opmThreeFamilyX₁ K` consists of order-`3` OPMs with row sum `1` and `det = 1` (`2 ≠ 0`). -/
theorem mem_opmThreeFamilyX₁_iff_isOrthogonalPermutative {B : Matrix (Fin 3) (Fin 3) K} :
    B ∈ opmThreeFamilyX₁ K ↔
      B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = 1) ∧ B.det = 1 := by
  refine ⟨fun h ↦ ⟨isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ h,
    sum_row_eq_one_of_mem_opmThreeFamilyX₁ h, det_eq_one_of_mem_opmThreeFamilyX₁ h⟩, ?_⟩
  rintro ⟨hOPM, hrow, hdet⟩
  rcases isOrthogonalPermutative_fin_three_iff.mp hOPM with (((hX | hY) | hZ) | hW)
  · exact hX
  · exact (one_ne_neg_one_of_neZero_two
      ((hrow 0).symm.trans (sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ hY 0))).elim
  · exact (one_ne_neg_one_of_neZero_two
      (hdet.symm.trans (det_eq_neg_one_of_mem_opmThreeFamilyZ₁ hZ))).elim
  · exact (one_ne_neg_one_of_neZero_two
      ((hrow 0).symm.trans (sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ hW 0))).elim

/-- `opmThreeFamilyZ₁ K` consists of order-`3` OPMs with row sum `1` and `det = -1` (`2 ≠ 0`). -/
theorem mem_opmThreeFamilyZ₁_iff_isOrthogonalPermutative {B : Matrix (Fin 3) (Fin 3) K} :
    B ∈ opmThreeFamilyZ₁ K ↔
      B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = 1) ∧ B.det = -1 := by
  refine ⟨fun h ↦ ⟨isOrthogonalPermutative_of_mem_opmThreeFamilyZ₁ h,
    sum_row_eq_one_of_mem_opmThreeFamilyZ₁ h, det_eq_neg_one_of_mem_opmThreeFamilyZ₁ h⟩, ?_⟩
  rintro ⟨hOPM, hrow, hdet⟩
  rcases isOrthogonalPermutative_fin_three_iff.mp hOPM with (((hX | hY) | hZ) | hW)
  · exact (one_ne_neg_one_of_neZero_two
      ((det_eq_one_of_mem_opmThreeFamilyX₁ hX).symm.trans hdet)).elim
  · exact (one_ne_neg_one_of_neZero_two
      ((hrow 0).symm.trans (sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ hY 0))).elim
  · exact hZ
  · exact (one_ne_neg_one_of_neZero_two
      ((hrow 0).symm.trans (sum_row_eq_neg_one_of_mem_opmThreeFamilyWNeg₁ hW 0))).elim

omit [NeZero (2 : K)] in
private lemma neg_row_sum_iff {B : Matrix (Fin 3) (Fin 3) K} :
    (∀ i, ∑ j, (-B) i j = 1) ↔ ∀ i, ∑ j, B i j = -1 :=
  ⟨fun hr i ↦ by
      have h := hr i
      simp only [Matrix.neg_apply, Finset.sum_neg_distrib] at h
      linear_combination -h,
    fun hr i ↦ by simp [Finset.sum_neg_distrib, hr i]⟩

/-- `opmThreeFamilyYNeg₁ K` consists of order-`3` OPMs with row sum `-1` and `det = -1`
(`2 ≠ 0`). -/
theorem mem_opmThreeFamilyYNeg₁_iff_isOrthogonalPermutative {B : Matrix (Fin 3) (Fin 3) K} :
    B ∈ opmThreeFamilyYNeg₁ K ↔
      B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = -1) ∧ B.det = -1 := by
  rw [← neg_mem_opmThreeFamilyX₁_iff, mem_opmThreeFamilyX₁_iff_isOrthogonalPermutative,
    neg_row_sum_iff, det_neg_fin_three]
  exact ⟨fun ⟨h, hr, hd⟩ ↦ ⟨by simpa using h.neg, hr, by linear_combination -hd⟩,
    fun ⟨h, hr, hd⟩ ↦ ⟨h.neg, hr, by linear_combination -hd⟩⟩

/-- `opmThreeFamilyWNeg₁ K` consists of order-`3` OPMs with row sum `-1` and `det = 1` (`2 ≠ 0`). -/
theorem mem_opmThreeFamilyWNeg₁_iff_isOrthogonalPermutative {B : Matrix (Fin 3) (Fin 3) K} :
    B ∈ opmThreeFamilyWNeg₁ K ↔
      B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = -1) ∧ B.det = 1 := by
  rw [← neg_mem_opmThreeFamilyZ₁_iff, mem_opmThreeFamilyZ₁_iff_isOrthogonalPermutative,
    neg_row_sum_iff, det_neg_fin_three]
  exact ⟨fun ⟨h, hr, hd⟩ ↦ ⟨by simpa using h.neg, hr, by linear_combination -hd⟩,
    fun ⟨h, hr, hd⟩ ↦ ⟨h.neg, hr, by linear_combination -hd⟩⟩

/-- Marginal-sum `+1` characterization of order-`3` orthogonal permutative matrices (`2 ≠ 0`). -/
theorem isOrthogonalPermutative_fin_three_row_sum_eq_one_iff {B : Matrix (Fin 3) (Fin 3) K} :
    B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = 1) ↔
      B ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyZ₁ K := by
  refine ⟨fun ⟨hOPM, hrow⟩ ↦ ?_, ?_⟩
  · rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hOPM.mem_orthogonalGroup with
      hdet | hdet
    · exact Or.inl (mem_opmThreeFamilyX₁_iff_isOrthogonalPermutative.mpr ⟨hOPM, hrow, hdet⟩)
    · exact Or.inr (mem_opmThreeFamilyZ₁_iff_isOrthogonalPermutative.mpr ⟨hOPM, hrow, hdet⟩)
  · rintro (hX | hZ)
    · exact ⟨isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ hX,
        sum_row_eq_one_of_mem_opmThreeFamilyX₁ hX⟩
    · exact ⟨isOrthogonalPermutative_of_mem_opmThreeFamilyZ₁ hZ,
        sum_row_eq_one_of_mem_opmThreeFamilyZ₁ hZ⟩

/-- Marginal-sum `-1` characterization of order-`3` orthogonal permutative matrices (`2 ≠ 0`). -/
theorem isOrthogonalPermutative_fin_three_row_sum_eq_neg_one_iff
    {B : Matrix (Fin 3) (Fin 3) K} :
    B.IsOrthogonalPermutative ∧ (∀ i, ∑ j, B i j = -1) ↔
      B ∈ opmThreeFamilyYNeg₁ K ∪ opmThreeFamilyWNeg₁ K := by
  rw [← neg_row_sum_iff, ← and_congr_left_iff.mpr fun _ ↦
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩,
    isOrthogonalPermutative_fin_three_row_sum_eq_one_iff,
    Set.mem_union, Set.mem_union, neg_mem_opmThreeFamilyX₁_iff, neg_mem_opmThreeFamilyZ₁_iff]

end DisjointnessAndMarginalSums

section OrderThreeSubgroup

private lemma rowCirculant_mul_rowCirculant {R : Type*} [Semiring R] {n : ℕ}
    (a b : Fin n → R) :
    rowCirculant a * rowCirculant b =
      rowCirculant (fun d ↦ ∑ m : Fin n, a m * b (d - m)) := by
  ext i j
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [Matrix.mul_apply, rowCirculant_apply]
  simp_rw [rowCirculant_apply]
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [show m + i - i = m by abel, show j - (m + i) = j - i - m by abel]

private lemma conj_swap_one_two_rowCirculant {R : Type*} [Semiring R] (a : Fin 3 → R) :
    (Equiv.swap (1 : Fin 3) 2).permMatrix R * rowCirculant a *
      (Equiv.swap (1 : Fin 3) 2).permMatrix R = rowCirculant (fun k ↦ a (-k)) := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, rowCirculant_apply, rowCirculant_apply]
  fin_cases i <;> fin_cases j <;> rfl

private lemma transpose_rowCirculant_eq_rowCirculant_neg {R : Type*} (a : Fin 3 → R) :
    (rowCirculant a)ᵀ = rowCirculant (fun k ↦ a (-k)) := by
  ext i j
  rw [transpose_apply, rowCirculant_apply, rowCirculant_apply]
  congr 1
  abel

private lemma exists_circulant_or_swap_of_isOrthogonalPermutative {K : Type*} [Field K]
    {B : Matrix (Fin 3) (Fin 3) K} (hB : B.IsOrthogonalPermutative) :
    (∃ a, B = rowCirculant a) ∨
      (∃ a, B = (Equiv.swap (1 : Fin 3) 2).permMatrix K * rowCirculant a) := by
  rcases eq_rowCirculant_or_swap_mul_eq_rowCirculant hB with h | h
  · exact Or.inl ⟨B 0, h⟩
  · exact Or.inr ⟨B 0, by rw [← h, swap_one_two_permMatrix_mul_cancel_left]⟩

/-- Order-`3` orthogonal permutative matrices over a field are closed under multiplication. -/
theorem IsOrthogonalPermutative.mul_fin_three {K : Type*} [Field K]
    {A B : Matrix (Fin 3) (Fin 3) K}
    (hA : A.IsOrthogonalPermutative) (hB : B.IsOrthogonalPermutative) :
    (A * B).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨Submonoid.mul_mem _ hA.mem_orthogonalGroup hB.mem_orthogonalGroup, ?_⟩
  rcases exists_circulant_or_swap_of_isOrthogonalPermutative hA with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases exists_circulant_or_swap_of_isOrthogonalPermutative hB with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [rowCirculant_mul_rowCirculant]
    exact isPermutative_rowCirculant _
  · have h : rowCirculant a * ((Equiv.swap (1 : Fin 3) 2).permMatrix K * rowCirculant b) =
        (Equiv.swap (1 : Fin 3) 2).permMatrix K *
          (rowCirculant (fun k ↦ a (-k)) * rowCirculant b) := by
      rw [← conj_swap_one_two_rowCirculant]
      simp only [← Matrix.mul_assoc, swap_one_two_permMatrix_mul_self, Matrix.one_mul]
    rw [h, rowCirculant_mul_rowCirculant]
    exact (isPermutative_rowCirculant _).permMatrix_mul _
  · rw [Matrix.mul_assoc, rowCirculant_mul_rowCirculant]
    exact (isPermutative_rowCirculant _).permMatrix_mul _
  · have h : (Equiv.swap (1 : Fin 3) 2).permMatrix K * rowCirculant a *
        ((Equiv.swap (1 : Fin 3) 2).permMatrix K * rowCirculant b) =
        rowCirculant (fun k ↦ a (-k)) * rowCirculant b := by
      rw [← conj_swap_one_two_rowCirculant]
      simp only [Matrix.mul_assoc]
    rw [h, rowCirculant_mul_rowCirculant]
    exact isPermutative_rowCirculant _

/-- Order-`3` orthogonal permutative matrices over a field are closed under transposition. -/
theorem IsOrthogonalPermutative.transpose_fin_three {K : Type*} [Field K]
    {B : Matrix (Fin 3) (Fin 3) K} (hB : B.IsOrthogonalPermutative) :
    Bᵀ.IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin 3) K).mp hB.mem_orthogonalGroup
  · rcases exists_circulant_or_swap_of_isOrthogonalPermutative hB with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [transpose_rowCirculant_eq_rowCirculant_neg]
      exact isPermutative_rowCirculant _
    · rw [transpose_mul, transpose_swap_one_two_permMatrix,
        transpose_rowCirculant_eq_rowCirculant_neg, ← conj_swap_one_two_rowCirculant,
        Matrix.mul_assoc, swap_one_two_permMatrix_mul_self, Matrix.mul_one]
      exact (isPermutative_rowCirculant _).permMatrix_mul _

/-- Order-`3` orthogonal permutative matrices over a field are closed under matrix inversion. -/
theorem IsOrthogonalPermutative.inv_fin_three {K : Type*} [Field K]
    {B : Matrix (Fin 3) (Fin 3) K} (hB : B.IsOrthogonalPermutative) :
    B⁻¹.IsOrthogonalPermutative := by
  rw [Matrix.inv_eq_left_inv ((mem_orthogonalGroup_iff' (Fin 3) K).mp hB.mem_orthogonalGroup)]
  exact hB.transpose_fin_three

/-- The subgroup `OPM_3(K) ≤ O_3(K)` of `3 × 3` orthogonal permutative matrices over a field `K`. -/
def opmThreeSubgroup (K : Type*) [Field K] : Subgroup (Matrix.orthogonalGroup (Fin 3) K) where
  carrier := {B | (B : Matrix (Fin 3) (Fin 3) K).IsPermutative}
  mul_mem' {A B} hA hB :=
    (IsOrthogonalPermutative.mul_fin_three
      ((isOrthogonalPermutative_iff _).mpr ⟨A.property, hA⟩)
      ((isOrthogonalPermutative_iff _).mpr ⟨B.property, hB⟩)).isPermutative
  one_mem' := isPermutative_one
  inv_mem' {B} hB :=
    (IsOrthogonalPermutative.transpose_fin_three
      ((isOrthogonalPermutative_iff _).mpr ⟨B.property, hB⟩)).isPermutative

/-- Definitional characterization of the carrier of `Matrix.opmThreeSubgroup`. -/
theorem opmThreeSubgroup_def (K : Type*) [Field K] :
    (opmThreeSubgroup K : Set (Matrix.orthogonalGroup (Fin 3) K)) =
      {B : Matrix.orthogonalGroup (Fin 3) K | (B : Matrix (Fin 3) (Fin 3) K).IsPermutative} := by
  rfl

/-- Membership characterization for `Matrix.opmThreeSubgroup`. -/
@[simp, grind =]
theorem mem_opmThreeSubgroup_iff {K : Type*} [Field K]
    {B : Matrix.orthogonalGroup (Fin 3) K} :
    B ∈ opmThreeSubgroup K ↔ (B : Matrix (Fin 3) (Fin 3) K).IsPermutative := by
  rfl

end OrderThreeSubgroup

end OrderThreeClassification

/-! ### 3. Coincidence of `O_3(K) ∩ L_3(K)` with `OPM_3(K)` via Kapoor and two-entry elimination -/

section OrderThreeSpanCoincidence

private lemma row_sq_sum_eq_one_of_mem_orthogonalGroup {R : Type*} [CommRing R]
    {B : Matrix (Fin 3) (Fin 3) R} (hOrth : B ∈ Matrix.orthogonalGroup (Fin 3) R) (i : Fin 3) :
    ∑ j : Fin 3, B i j ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 3) R).mp hOrth) i) i
  simpa [Matrix.mul_apply, sq] using h

private lemma col_sq_sum_eq_one_of_mem_orthogonalGroup {R : Type*} [CommRing R]
    {B : Matrix (Fin 3) (Fin 3) R} (hOrth : B ∈ Matrix.orthogonalGroup (Fin 3) R) (j : Fin 3) :
    ∑ i : Fin 3, B i j ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 3) R).mp hOrth) j) j
  simpa [Matrix.mul_apply, sq] using h

private lemma fin_three_eq_zero_of_ne_one_of_ne_two {k : Fin 3} (h1 : k ≠ 1) (h2 : k ≠ 2) :
    k = 0 := by
  fin_cases k <;> simp_all

/-- Over an integral domain with `2 ≠ 0`, any `3 × 3` orthogonal matrix whose row sums and column
sums all equal a common scalar `s` is permutative, proved via two-entry equal-multiset elimination
(`Matrix.eq_or_eq_swap_of_sum_eq_of_sum_sq_eq`). -/
theorem isPermutative_of_mem_orthogonalGroup_fin_three_of_row_col_sum_eq
    {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {B : Matrix (Fin 3) (Fin 3) R} (hOrth : B ∈ Matrix.orthogonalGroup (Fin 3) R) {s : R}
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, B i j = s)
    (hcol : ∀ j : Fin 3, ∑ i : Fin 3, B i j = s) :
    B.IsPermutative := by
  have hfirst : (B 0 1 = B 1 0 ∧ B 0 2 = B 2 0) ∨ (B 0 1 = B 2 0 ∧ B 0 2 = B 1 0) :=
    eq_or_eq_swap_of_sum_eq_of_sum_sq_eq (u := fun j ↦ B 0 j) (v := fun j ↦ B j 0)
      (a := 1) (b := 2) (by decide)
      (fun k hk1 hk2 ↦ by rw [fin_three_eq_zero_of_ne_one_of_ne_two hk1 hk2])
      ((hrow 0).trans (hcol 0).symm)
      ((row_sq_sum_eq_one_of_mem_orthogonalGroup hOrth 0).trans
        (col_sq_sum_eq_one_of_mem_orthogonalGroup hOrth 0).symm)
  have hex_col0 : ∀ i : Fin 3, ∃ τ : Equiv.Perm (Fin 3), B i 0 = B 0 (τ 0) := by
    intro i
    fin_cases i
    · exact ⟨1, rfl⟩
    · rcases hfirst with ⟨h01, _⟩ | ⟨_, h02⟩
      · exact ⟨Equiv.swap 0 1, by simpa using h01.symm⟩
      · exact ⟨Equiv.swap 0 2, by simpa using h02.symm⟩
    · rcases hfirst with ⟨_, h02⟩ | ⟨h01, _⟩
      · exact ⟨Equiv.swap 0 2, by simpa using h02.symm⟩
      · exact ⟨Equiv.swap 0 1, by simpa using h01.symm⟩
  rw [isPermutative_iff_row_zero]
  intro i
  obtain ⟨τ, hτ0⟩ := hex_col0 i
  have hrest :=
    eq_or_eq_swap_of_sum_eq_of_sum_sq_eq (u := fun j ↦ B i j) (v := fun j ↦ B 0 (τ j))
      (a := 1) (b := 2) (by decide)
      (fun k hk1 hk2 ↦ by
        rw [fin_three_eq_zero_of_ne_one_of_ne_two hk1 hk2]
        exact hτ0)
      ((hrow i).trans ((hrow 0).symm.trans (Equiv.sum_comp τ fun j ↦ B 0 j).symm))
      ((row_sq_sum_eq_one_of_mem_orthogonalGroup hOrth i).trans
        ((row_sq_sum_eq_one_of_mem_orthogonalGroup hOrth 0).symm.trans
          (Equiv.sum_comp τ fun j ↦ B 0 j ^ 2).symm))
  rcases hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨τ, fun j ↦ ?_⟩
    fin_cases j
    · exact hτ0
    · exact h1
    · exact h2
  · refine ⟨(Equiv.swap 1 2).trans τ, fun j ↦ ?_⟩
    fin_cases j
    · simpa [Equiv.swap_apply_def] using hτ0
    · simpa [Equiv.swap_apply_def] using h1
    · simpa [Equiv.swap_apply_def] using h2

/-- **Coincidence of `O_3(K) ∩ L_3(K)` and `OPM_3(K)`**: over a field `K` of characteristic `≠ 2`,
an orthogonal `3 × 3` matrix belongs to `Matrix.permSpan (Fin 3) K` iff it is permutative. -/
theorem mem_permSpan_iff_isPermutative_of_mem_orthogonalGroup_fin_three
    {K : Type*} [Field K] [NeZero (2 : K)]
    {B : Matrix (Fin 3) (Fin 3) K} (hB : B ∈ Matrix.orthogonalGroup (Fin 3) K) :
    B ∈ permSpan (Fin 3) K ↔ B.IsPermutative := by
  refine ⟨fun hSpan ↦ ?_, fun hPerm ↦ ?_⟩
  · obtain ⟨s, _, hrow, hcol⟩ :=
      exists_row_col_sum_eq_one_or_neg_one_of_mem_permSpan_of_mem_orthogonalGroup hSpan hB
    exact isPermutative_of_mem_orthogonalGroup_fin_three_of_row_col_sum_eq hB hrow hcol
  · rcases isOrthogonalPermutative_fin_three_iff.mp ((isOrthogonalPermutative_iff _).mpr
      ⟨hB, hPerm⟩) with (((hX | hY) | hZ) | hW)
    · exact mem_permSpan_of_mem_opmThreeFamilyX₁ hX
    · exact mem_permSpan_of_mem_opmThreeFamilyYNeg₁ hY
    · exact mem_permSpan_of_mem_opmThreeFamilyZ₁ hZ
    · exact mem_permSpan_of_mem_opmThreeFamilyWNeg₁ hW

/-- Set-level equality `O_3(K) ∩ L_3(K) = OPM_3(K)` over any field `K` of characteristic `≠ 2`. -/
theorem orthogonalGroup_inter_permSpan_fin_three {K : Type*} [Field K] [NeZero (2 : K)] :
    (Matrix.orthogonalGroup (Fin 3) K : Set (Matrix (Fin 3) (Fin 3) K)) ∩
      (permSpan (Fin 3) K : Set (Matrix (Fin 3) (Fin 3) K)) =
      {B | B.IsOrthogonalPermutative} := by
  ext B
  change (B ∈ Matrix.orthogonalGroup (Fin 3) K ∧ B ∈ permSpan (Fin 3) K) ↔
    B.IsOrthogonalPermutative
  rw [isOrthogonalPermutative_iff]
  exact and_congr_right fun hB ↦
    mem_permSpan_iff_isPermutative_of_mem_orthogonalGroup_fin_three hB

end OrderThreeSpanCoincidence

/-! ### 4. Concrete curve realizations and sharpness witnesses -/

section OrderThreeWitnesses

private lemma permMatrix_apply_ite {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Whenever `(3 : K) ≠ 0`, the `3 × 3` Grover diffusion matrix equals
`Matrix.opmThreeCirculantPlus ((2 : K) / 3 - 1) ((2 : K) / 3)`. -/
theorem groverMatrix_three_eq_opmThreeCirculantPlus {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    groverMatrix 3 K = opmThreeCirculantPlus ((2 : K) / 3 - 1) ((2 : K) / 3) := by
  have hoff : 1 - ((2 : K) / 3 - 1) - (2 : K) / 3 = (2 : K) / 3 := by
    field_simp [h3]
    ring
  rw [opmThreeCirculantPlus_eq_of, hoff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [groverMatrix_apply]

/-- Whenever `(3 : K) ≠ 0`, the `3 × 3` Grover diffusion matrix belongs to
`Matrix.opmThreeFamilyX₁ K`. -/
theorem groverMatrix_three_mem_opmThreeFamilyX₁ {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    groverMatrix 3 K ∈ opmThreeFamilyX₁ K := by
  rw [groverMatrix_three_eq_opmThreeCirculantPlus h3,
    opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff]
  field_simp [h3]
  ring

/-- Rational order-`3` OPM witness `C_+(3/7, 6/7) ∈ opmThreeFamilyX₁ ℚ`. -/
theorem opmThreeCirculantPlus_three_sevenths_mem_opmThreeFamilyX₁ :
    opmThreeCirculantPlus (3 / 7 : ℚ) (6 / 7) ∈ opmThreeFamilyX₁ ℚ := by
  rw [opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff]
  norm_num

/-- Row `0` of `opmThreeCirculantPlus (3 / 7 : ℚ) (6 / 7)` has three pairwise distinct entries. -/
theorem injective_row_zero_opmThreeCirculantPlus_three_sevenths :
    Function.Injective (opmThreeCirculantPlus (3 / 7 : ℚ) (6 / 7) 0) := by
  intro i j hij
  rw [opmThreeCirculantPlus_eq_of] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Symmetric rational order-`3` OPM witness `P_{(12)} * C_+(3/7, 6/7) ∈ opmThreeFamilyZ₁ ℚ`. -/
theorem swap_mul_opmThreeCirculantPlus_three_sevenths_mem_opmThreeFamilyZ₁ :
    (Equiv.swap (1 : Fin 3) 2).permMatrix ℚ * opmThreeCirculantPlus (3 / 7 : ℚ) (6 / 7) ∈
      opmThreeFamilyZ₁ ℚ :=
  mem_opmThreeFamilyZ₁_iff.mpr
    ⟨opmThreeCirculantPlus (3 / 7 : ℚ) (6 / 7),
      opmThreeCirculantPlus_three_sevenths_mem_opmThreeFamilyX₁, rfl⟩

/-- Prime-field order-`3` OPM witness `C_+(4, 3) ∈ opmThreeFamilyX₁ (ZMod 5)`. -/
theorem opmThreeCirculantPlus_four_three_mem_opmThreeFamilyX₁_zmod_five :
    opmThreeCirculantPlus (4 : ZMod 5) 3 ∈ opmThreeFamilyX₁ (ZMod 5) := by
  rw [opmThreeCirculantPlus_mem_opmThreeFamilyX₁_iff]
  decide

/-- `GaloisField 2 2` contains a root `ω` of `ω ^ 2 + ω + 1 = 0`. -/
theorem exists_root_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hex : ∃ ω : F, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra! h
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · simp [h x hx0]
    have hle : (Finset.univ : Finset F).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le 0 {1}).trans (by simp))
    rw [Finset.card_univ, hcard] at hle
    omega
  obtain ⟨ω, hω0, hω1⟩ := hex
  have hpow : ω ^ 4 = ω := hcard ▸ FiniteField.pow_card ω
  have hfac : ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hpow
  exact ⟨ω, (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hω0 (sub_ne_zero.mpr hω1))⟩

/-- Concrete characteristic-`2` sharpness witness over the `4`-element field `GaloisField 2 2`:
an orthogonal `3 × 3` matrix in `Matrix.permSpan (Fin 3) (GaloisField 2 2)` that is not
permutative. -/
noncomputable def charTwoNonPermutativeFinThree : Matrix (Fin 3) (Fin 3) (GaloisField 2 2) :=
  let ω := Classical.choose exists_root_galoisField_two_two
  Matrix.of ![![0, ω, ω ^ 2], ![0, ω ^ 2, ω], ![1, 0, 0]]

/-- Definitional characterization of `Matrix.charTwoNonPermutativeFinThree`. -/
theorem charTwoNonPermutativeFinThree_def :
    charTwoNonPermutativeFinThree =
      let ω := Classical.choose exists_root_galoisField_two_two
      Matrix.of ![![0, ω, ω ^ 2], ![0, ω ^ 2, ω], ![1, 0, 0]] := by
  rfl

private lemma charTwo_two_eq_zero : (2 : GaloisField 2 2) = 0 := by
  have : CharP (GaloisField 2 2) 2 :=
    (Algebra.charP_iff (ZMod 2) (GaloisField 2 2) 2).mp inferInstance
  exact CharP.cast_eq_zero (GaloisField 2 2) 2

private lemma charTwo_matrix_props {K : Type*} [Field K] {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (h2 : (2 : K) = 0) :
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, ω, ω ^ 2], ![0, ω ^ 2, ω], ![1, 0, 0]]
    B ∈ Matrix.orthogonalGroup (Fin 3) K ∧ B ∈ permSpan (Fin 3) K ∧ ¬ B.IsPermutative := by
  intro B
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [B, Fin.sum_univ_three]
    · linear_combination (ω ^ 2 - ω + 1) * hω - h2
    · linear_combination ω ^ 3 * h2
    · linear_combination ω ^ 3 * h2
    · linear_combination (ω ^ 2 - ω + 1) * hω - h2
  · have hexp : B = ω • (1 : Matrix (Fin 3) (Fin 3) K) +
        ω • (Equiv.addRight (2 : Fin 3)).permMatrix K +
        ω • (Equiv.swap (0 : Fin 3) 1).permMatrix K + (Equiv.swap (0 : Fin 3) 2).permMatrix K +
        ω • (Equiv.swap (1 : Fin 3) 2).permMatrix K := by
      ext i j
      simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        permMatrix_apply_ite, Equiv.coe_addRight]
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
      · linear_combination -ω * h2
      · linear_combination hω - (ω + 1) * h2
      · linear_combination -ω * h2
      · linear_combination hω - (ω + 1) * h2
      · linear_combination -ω * h2
      · linear_combination -ω * h2
    rw [hexp]
    exact add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ one_mem_permSpan)
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))) (permMatrix_mem_permSpan _))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))
  · intro hPerm
    rw [isPermutative_iff] at hPerm
    obtain ⟨σ, hσ⟩ := hPerm 0 2
    have h0 : (1 : K) = (![0, ω, ω ^ 2] : Fin 3 → K) (σ 0) := hσ 0
    rcases fin_three_cases (σ 0) with hk | hk | hk
    · rw [hk] at h0
      exact one_ne_zero h0
    · rw [hk] at h0
      simp only [cons_val_one, cons_val_zero] at h0
      rw [← h0] at hω
      exact one_ne_zero (by linear_combination hω - h2)
    · rw [hk] at h0
      simp only [cons_val] at h0
      rw [← h0] at hω
      have hω0 : ω = 0 := by linear_combination hω - h2
      rw [hω0] at h0
      simp at h0

/-- `Matrix.charTwoNonPermutativeFinThree` belongs to
`Matrix.orthogonalGroup (Fin 3) (GaloisField 2 2)`. -/
theorem charTwoNonPermutativeFinThree_mem_orthogonalGroup :
    charTwoNonPermutativeFinThree ∈ Matrix.orthogonalGroup (Fin 3) (GaloisField 2 2) :=
  (charTwo_matrix_props (Classical.choose_spec exists_root_galoisField_two_two)
    charTwo_two_eq_zero).1

/-- `Matrix.charTwoNonPermutativeFinThree` belongs to
`Matrix.permSpan (Fin 3) (GaloisField 2 2)`. -/
theorem charTwoNonPermutativeFinThree_mem_permSpan :
    charTwoNonPermutativeFinThree ∈ permSpan (Fin 3) (GaloisField 2 2) :=
  (charTwo_matrix_props (Classical.choose_spec exists_root_galoisField_two_two)
    charTwo_two_eq_zero).2.1

/-- `Matrix.charTwoNonPermutativeFinThree` is not permutative. -/
theorem not_isPermutative_charTwoNonPermutativeFinThree :
    ¬ charTwoNonPermutativeFinThree.IsPermutative :=
  (charTwo_matrix_props (Classical.choose_spec exists_root_galoisField_two_two)
    charTwo_two_eq_zero).2.2

/-- Combined characteristic-`2` sharpness theorem over `GaloisField 2 2`:
`O_3(𝔽₄) ∩ L_3(𝔽₄)` strictly contains `OPM_3(𝔽₄)`. -/
theorem charTwoNonPermutativeFinThree_witness :
    charTwoNonPermutativeFinThree ∈ Matrix.orthogonalGroup (Fin 3) (GaloisField 2 2) ∧
      charTwoNonPermutativeFinThree ∈ permSpan (Fin 3) (GaloisField 2 2) ∧
      ¬ charTwoNonPermutativeFinThree.IsPermutative :=
  ⟨charTwoNonPermutativeFinThree_mem_orthogonalGroup,
    charTwoNonPermutativeFinThree_mem_permSpan,
    not_isPermutative_charTwoNonPermutativeFinThree⟩

/-- The `2 × 2` rational rotation `(5 : ℚ)⁻¹ • ![![3, 4], ![-4, 3]]` lies in
`Matrix.orthogonalGroup (Fin 2) ℚ`. -/
theorem finTwoRatOrthogonalWitness_mem_orthogonalGroup :
    (5 : ℚ)⁻¹ • Matrix.of ![![(3 : ℚ), 4], ![-4, 3]] ∈ Matrix.orthogonalGroup (Fin 2) ℚ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The `2 × 2` rational rotation `(5 : ℚ)⁻¹ • ![![3, 4], ![-4, 3]]` does not lie in
`Matrix.permSpan (Fin 2) ℚ`. -/
theorem finTwoRatOrthogonalWitness_not_mem_permSpan :
    (5 : ℚ)⁻¹ • Matrix.of ![![(3 : ℚ), 4], ![-4, 3]] ∉ permSpan (Fin 2) ℚ := by
  intro hSpan
  obtain ⟨s, hs, hrow, _⟩ :=
    exists_row_col_sum_eq_one_or_neg_one_of_mem_permSpan_of_mem_orthogonalGroup hSpan
      finTwoRatOrthogonalWitness_mem_orthogonalGroup
  have hr0 := hrow 0
  simp only [Fin.sum_univ_two] at hr0
  rcases hs with rfl | rfl <;> norm_num at hr0

/-- The `2 × 2` rational rotation `(5 : ℚ)⁻¹ • ![![3, 4], ![-4, 3]]` is not permutative. -/
theorem not_isPermutative_finTwoRatOrthogonalWitness :
    ¬ ((5 : ℚ)⁻¹ • Matrix.of ![![(3 : ℚ), 4], ![-4, 3]]).IsPermutative := by
  intro hPerm
  rw [isPermutative_iff] at hPerm
  obtain ⟨σ, hσ⟩ := hPerm 0 1
  have h0 := hσ 0
  generalize hk : σ 0 = k at h0
  fin_cases k <;> simp at h0 <;> norm_num at h0

/-- Permutative matrices of order `3` are not closed under addition over any nontrivial semiring:
`1 + P_{(12)}` is never permutative, even though both `1` and `P_{(12)}` are permutative. -/
theorem not_isPermutative_one_add_swap_one_two_permMatrix {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ ((1 : Matrix (Fin 3) (Fin 3) R) + (Equiv.swap (1 : Fin 3) 2).permMatrix R).IsPermutative := by
  intro hPerm
  rw [isPermutative_iff] at hPerm
  obtain ⟨σ, hσ⟩ := hPerm 0 1
  have h_eq_zero (j : Fin 3) (hj : ((1 : Matrix (Fin 3) (Fin 3) R) +
      (Equiv.swap (1 : Fin 3) 2).permMatrix R) 1 j = 1) : σ j = 0 := by
    have heq := (hσ j).symm.trans hj
    simp only [Matrix.add_apply, Matrix.one_apply, permMatrix_apply_ite] at heq
    rcases fin_three_cases (σ j) with h0 | h1 | h2
    · exact h0
    · rw [h1] at heq
      simp [Equiv.swap_apply_def] at heq
    · rw [h2] at heq
      simp [Equiv.swap_apply_def] at heq
  have hσ1 : σ 1 = 0 := h_eq_zero 1 (by simp)
  have hσ2 : σ 2 = 0 := h_eq_zero 2 (by simp)
  exact absurd (σ.injective (hσ1.trans hσ2.symm)) (by decide)

end OrderThreeWitnesses

end Matrix
