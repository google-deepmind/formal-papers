module

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import Mathlib.Data.Pi.Interval

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl

/-!
# Integer-Preserving Cut Operators and Exact Finite Termination of Branch-and-Cut

This module formalizes integer-preserving rational cutting-plane operators, fractional-coordinate
branching over integer boxes, and the exact finite branch-and-cut algorithm for pure integer linear
programs in finite-dimensional coordinate spaces `n → ℝ`:

- Integer-preserving rational cut operators (`IsIntegerCutOperator`), closed under identity,
  composition, `elemCGClosure`, and `iteratedCGClosure k`.
- Fractional-coordinate branching (`card_Icc_update_floor_add_ceil`,
  `mem_intPoints_inter_Icc_iff_update_or`) and integer box cardinality
  (`ncard_Icc_inter_intPoints`, `ncard_pi_Icc_int_of_le`, `card_pi_Icc_int_of_le`).
- Search trees (`BranchCutTree`) and recursive solver (`branchCutStep`, `branchCutTree`,
  `branchCutSolve`) with cut strengthening, extreme-point LP attainment, and incumbent pruning.
- Universal and product node-count bounds (`branchCutTree_nodeCount_le_max`,
  `branchCutTree_nodeCount_le_prod`), exactness (`branchCutSolve_eq_none_iff`,
  `branchCutSolve_eq_some_spec`, `exists_branchCutSolve_eq_some_of_nonempty`), Chvátal–Gomory
  specializations, and nontrivial separation and optimality witnesses on `Fin 2 → ℝ`.

## Main declarations

- `IsIntegerCutOperator`, `isIntegerCutOperator_id`, `IsIntegerCutOperator.comp`,
  `isIntegerCutOperator_elemCGClosure`, `isIntegerCutOperator_iteratedCGClosure`: integer-preserving
  rational cutting-plane operators.
- `card_Icc_update_floor_add_ceil`, `card_Icc_update_floor_lt`, `card_Icc_update_ceil_lt`,
  `mem_intPoints_inter_Icc_iff_update_or`, `ncard_Icc_inter_intPoints`, `ncard_pi_Icc_int_of_le`,
  `card_pi_Icc_int_of_le`: fractional-coordinate box partitioning and integer box cardinality
  formulas.
- `BranchCutTree`, `BranchCutTree.nodeCount`, `branchCutStep`, `branchCutTree`, `branchCutSolve`:
  branch-and-cut search trees and recursive solver with incumbent pruning.
- `branchCutTree_nodeCount_le_max`, `branchCutTree_nodeCount_le_prod`: universal and product
  node-count bounds.
- `branchCutSolve_eq_none_iff`, `branchCutSolve_eq_some_spec`,
  `exists_branchCutSolve_eq_some_of_nonempty`: exactness of branch-and-cut.

## References

* Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik, *Improved Sample
  Complexity Bounds for Branch-and-Cut*, arXiv:2111.11207 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Integer-preserving rational cut operators -/

section CutOperators

/-- An operator `cut : Set (n → ℝ) → Set (n → ℝ)` is an integer-preserving rational cut operator if
for every rational polyhedron `Q` in `n → ℝ`, `cut Q` is a rational polyhedron contained in `Q`
preserving `Q ∩ intPoints n`. -/
def IsIntegerCutOperator {n : Type*} [Finite n] (cut : Set (n → ℝ) → Set (n → ℝ)) : Prop :=
  ∀ Q : Set (n → ℝ),
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q →
      cut Q ⊆ Q ∧
        TauCeti.IsRationalPolyhedron
          (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (cut Q) ∧
        cut Q ∩ intPoints n = Q ∩ intPoints n

/-- Definitional equality for `IsIntegerCutOperator`. -/
lemma isIntegerCutOperator_def {n : Type*} [Finite n] (cut : Set (n → ℝ) → Set (n → ℝ)) :
    IsIntegerCutOperator cut =
      (∀ Q : Set (n → ℝ),
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q →
          cut Q ⊆ Q ∧
            TauCeti.IsRationalPolyhedron
              (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (cut Q) ∧
            cut Q ∩ intPoints n = Q ∩ intPoints n) :=
  rfl

/-- Characterization of `IsIntegerCutOperator cut` as shrinking every rational polyhedron `Q` to a
rational polyhedron with the same integer points `Q ∩ intPoints n`. -/
@[simp, grind =]
lemma isIntegerCutOperator_iff {n : Type*} [Finite n] {cut : Set (n → ℝ) → Set (n → ℝ)} :
    IsIntegerCutOperator cut ↔
      ∀ Q : Set (n → ℝ),
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q →
          cut Q ⊆ Q ∧
            TauCeti.IsRationalPolyhedron
              (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (cut Q) ∧
            cut Q ∩ intPoints n = Q ∩ intPoints n :=
  Iff.rfl

/-- The identity map on subsets of `n → ℝ` is an integer-preserving rational cut operator
(corresponding to pure branch-and-bound without cutting planes). -/
theorem isIntegerCutOperator_id {n : Type*} [Finite n] :
    IsIntegerCutOperator (id : Set (n → ℝ) → Set (n → ℝ)) :=
  fun _ hQ ↦ ⟨Set.Subset.rfl, hQ, rfl⟩

/-- The composition of two integer-preserving rational cut operators is an integer-preserving
rational cut operator. -/
theorem IsIntegerCutOperator.comp {n : Type*} [Finite n]
    {cut₁ cut₂ : Set (n → ℝ) → Set (n → ℝ)}
    (h₁ : IsIntegerCutOperator cut₁) (h₂ : IsIntegerCutOperator cut₂) :
    IsIntegerCutOperator (cut₁ ∘ cut₂) := by
  intro Q hQ
  obtain ⟨hsub₂, hrat₂, hint₂⟩ := h₂ Q hQ
  obtain ⟨hsub₁, hrat₁, hint₁⟩ := h₁ (cut₂ Q) hrat₂
  exact ⟨hsub₁.trans hsub₂, hrat₁, hint₁.trans hint₂⟩

/-- By Schrijver's polyhedrality theorem and lattice-point preservation, `elemCGClosure` is an
integer-preserving rational cut operator. -/
theorem isIntegerCutOperator_elemCGClosure {n : Type*} [Fintype n] :
    IsIntegerCutOperator (elemCGClosure : Set (n → ℝ) → Set (n → ℝ)) :=
  fun Q hQ ↦ ⟨elemCGClosure_subset, isRationalPolyhedron_elemCGClosure hQ,
    elemCGClosure_inter_intPoints Q⟩

/-- For every `k : ℕ`, `iteratedCGClosure k` is an integer-preserving rational cut operator. -/
theorem isIntegerCutOperator_iteratedCGClosure {n : Type*} [Fintype n] (k : ℕ) :
    IsIntegerCutOperator (iteratedCGClosure k : Set (n → ℝ) → Set (n → ℝ)) :=
  fun Q hQ ↦ ⟨iteratedCGClosure_subset, isRationalPolyhedron_iteratedCGClosure k hQ,
    iteratedCGClosure_inter_intPoints k Q⟩

end CutOperators

/-! ### Fractional-coordinate branching and integer box cardinality -/

section BoxPartition

/-- If `x` lies in `[ℓ_ℝ, u_ℝ]` for `ℓ u : n → ℤ`, tightening `u j` to `⌊x j⌋` preserves
`ℓ ≤ Function.update u j ⌊x j⌋`. -/
theorem le_update_floor_of_mem_Icc {n : Type*} [DecidableEq n] {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) (j : n) :
    ℓ ≤ Function.update u j ⌊x j⌋ := by
  intro i
  by_cases hij : i = j
  · subst hij; simpa using Int.le_floor.mpr (hx.1 i)
  · simpa [hij] using Int.cast_le.mp ((hx.1 i).trans (hx.2 i))

/-- If `x` lies in `[ℓ_ℝ, u_ℝ]` for `ℓ u : n → ℤ`, tightening `ℓ j` to `⌈x j⌉` preserves
`Function.update ℓ j ⌈x j⌉ ≤ u`. -/
theorem update_ceil_le_of_mem_Icc {n : Type*} [DecidableEq n] {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) (j : n) :
    Function.update ℓ j ⌈x j⌉ ≤ u := by
  intro i
  by_cases hij : i = j
  · subst hij; simpa using Int.ceil_le.mpr (hx.2 i)
  · simpa [hij] using Int.cast_le.mp ((hx.1 i).trans (hx.2 i))

/-- For `x` in `[ℓ_ℝ, u_ℝ]`, the left child integer box `Finset.Icc ℓ (Function.update u j ⌊x j⌋)`
contains at least one integer vector. -/
theorem one_le_card_Icc_update_floor {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) (j : n) :
    1 ≤ (Finset.Icc ℓ (Function.update u j ⌊x j⌋)).card :=
  Finset.one_le_card.mpr (Finset.nonempty_Icc.mpr (le_update_floor_of_mem_Icc hx j))

/-- For `x` in `[ℓ_ℝ, u_ℝ]`, the right child integer box `Finset.Icc (Function.update ℓ j ⌈x j⌉) u`
contains at least one integer vector. -/
theorem one_le_card_Icc_update_ceil {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) (j : n) :
    1 ≤ (Finset.Icc (Function.update ℓ j ⌈x j⌉) u).card :=
  Finset.one_le_card.mpr (Finset.nonempty_Icc.mpr (update_ceil_le_of_mem_Icc hx j))

private lemma ceil_eq_floor_add_one_of_not_int {r : ℝ} (hf : ¬ ∃ z : ℤ, (z : ℝ) = r) :
    ⌈r⌉ = ⌊r⌋ + 1 :=
  (Int.ceil_eq_floor_add_one_iff_notMem r).mpr fun ⟨z, hz⟩ ↦ hf ⟨z, hz⟩

/-- When `x j` is non-integral, the left and right child integer boxes obtained by branching on
`⌊x j⌋` and `⌈x j⌉` are disjoint. -/
theorem disjoint_Icc_update_floor_ceil {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ u : n → ℤ) {x : n → ℝ} {j : n} (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j) :
    Disjoint (Finset.Icc ℓ (Function.update u j ⌊x j⌋))
      (Finset.Icc (Function.update ℓ j ⌈x j⌉) u) := by
  have hceil := ceil_eq_floor_add_one_of_not_int hf
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have h₁ : z j ≤ ⌊x j⌋ := by simpa using (Finset.mem_Icc.mp hz₁).2 j
  have h₂ : ⌈x j⌉ ≤ z j := by simpa using (Finset.mem_Icc.mp hz₂).1 j
  omega

/-- When `x` lies in `[ℓ_ℝ, u_ℝ]` and `x j` is non-integral, the left and right child integer
boxes cover `Finset.Icc ℓ u`. -/
theorem Icc_update_floor_union_ceil_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ} {j : n}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j) :
    Finset.Icc ℓ (Function.update u j ⌊x j⌋) ∪
      Finset.Icc (Function.update ℓ j ⌈x j⌉) u = Finset.Icc ℓ u := by
  have hceil := ceil_eq_floor_add_one_of_not_int hf
  ext z
  simp only [Finset.mem_union, Finset.mem_Icc, Pi.le_def]
  constructor
  · rintro (⟨hzℓ, hzu⟩ | ⟨hzℓ, hzu⟩)
    · refine ⟨hzℓ, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        have hfu : ⌊x i⌋ ≤ u i := Int.cast_le.mp ((Int.floor_le (x i)).trans (hx.2 i))
        exact (by simpa using hzu i : z i ≤ ⌊x i⌋).trans hfu
      · simpa [hij] using hzu i
    · refine ⟨fun i ↦ ?_, hzu⟩
      by_cases hij : i = j
      · subst hij
        have hℓc : ℓ i ≤ ⌈x i⌉ := Int.cast_le.mp ((hx.1 i).trans (Int.le_ceil (x i)))
        exact hℓc.trans (by simpa using hzℓ i)
      · simpa [hij] using hzℓ i
  · rintro ⟨hzℓ, hzu⟩
    rcases le_or_gt (z j) ⌊x j⌋ with hzj | hzj
    · left
      refine ⟨hzℓ, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simpa using hzj
      · simpa [hij] using hzu i
    · right
      refine ⟨fun i ↦ ?_, hzu⟩
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; omega
      · simpa [hij] using hzℓ i

/-- Fractional-coordinate branching partitions `Finset.Icc ℓ u`: the cardinalities of the two
child integer boxes sum to `(Finset.Icc ℓ u).card`. -/
theorem card_Icc_update_floor_add_ceil {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ} {j : n}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j) :
    (Finset.Icc ℓ (Function.update u j ⌊x j⌋)).card +
      (Finset.Icc (Function.update ℓ j ⌈x j⌉) u).card = (Finset.Icc ℓ u).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_Icc_update_floor_ceil ℓ u hf),
    Icc_update_floor_union_ceil_eq hx hf]

/-- Under fractional-coordinate branching on `x j`, the left child integer box has strictly fewer
lattice points than `Finset.Icc ℓ u`. -/
theorem card_Icc_update_floor_lt {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ} {j : n}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j) :
    (Finset.Icc ℓ (Function.update u j ⌊x j⌋)).card < (Finset.Icc ℓ u).card := by
  have h2 := one_le_card_Icc_update_ceil hx j
  have hadd := card_Icc_update_floor_add_ceil hx hf
  omega

/-- Under fractional-coordinate branching on `x j`, the right child integer box has strictly fewer
lattice points than `Finset.Icc ℓ u`. -/
theorem card_Icc_update_ceil_lt {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} {x : n → ℝ} {j : n}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j) :
    (Finset.Icc (Function.update ℓ j ⌈x j⌉) u).card < (Finset.Icc ℓ u).card := by
  have h1 := one_le_card_Icc_update_floor hx j
  have hadd := card_Icc_update_floor_add_ceil hx hf
  omega

/-- Every integer point `y ∈ intPoints n` belongs to `[ℓ_ℝ, u_ℝ]` if and only if it belongs to the
left child box `[ℓ_ℝ, (update u j ⌊x j⌋)_ℝ]` or the right child box
`[(update ℓ j ⌈x j⌉)_ℝ, u_ℝ]`. -/
theorem mem_intPoints_inter_Icc_iff_update_or {n : Type*} [DecidableEq n]
    {ℓ u : n → ℤ} {x y : n → ℝ} {j : n}
    (hx : x ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hf : ¬ ∃ z : ℤ, (z : ℝ) = x j)
    (hy : y ∈ intPoints n) :
    y ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) ↔
      y ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ ((Function.update u j ⌊x j⌋ i : ℤ) : ℝ)) ∨
        y ∈ Set.Icc (fun i ↦ ((Function.update ℓ j ⌈x j⌉ i : ℤ) : ℝ)) (fun i ↦ (u i : ℝ)) := by
  have hceil := ceil_eq_floor_add_one_of_not_int hf
  obtain ⟨zy, hzy⟩ := mem_intPoints_iff.mp hy j
  simp only [Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨hyℓ, hyu⟩
    rcases le_or_gt zy ⌊x j⌋ with hle | hgt
    · left
      refine ⟨hyℓ, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; rw [Function.update_self, ← hzy]; exact Int.cast_le.mpr hle
      · simpa [hij] using hyu i
    · right
      refine ⟨fun i ↦ ?_, hyu⟩
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, ← hzy]
        exact Int.cast_le.mpr (by omega)
      · simpa [hij] using hyℓ i
  · rintro (⟨hyℓ, hyu⟩ | ⟨hyℓ, hyu⟩)
    · refine ⟨hyℓ, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        exact (by simpa using hyu i : y i ≤ (⌊x i⌋ : ℝ)).trans ((Int.floor_le (x i)).trans (hx.2 i))
      · simpa [hij] using hyu i
    · refine ⟨fun i ↦ ?_, hyu⟩
      by_cases hij : i = j
      · subst hij
        exact ((hx.1 i).trans (Int.le_ceil (x i))).trans (by simpa using hyℓ i)
      · simpa [hij] using hyℓ i

/-- The number of integer lattice points in `[ℓ_ℝ, u_ℝ]` equals `(Set.Icc ℓ u).ncard`. -/
@[simp]
theorem ncard_Icc_inter_intPoints {n : Type*} (ℓ u : n → ℤ) :
    (Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) ∩ intPoints n).ncard =
      (Set.Icc ℓ u).ncard := by
  have hinj : Function.Injective (fun (z : n → ℤ) (i : n) ↦ (z i : ℝ)) :=
    fun z₁ z₂ h ↦ funext fun i ↦ Int.cast_injective (congr_fun h i)
  have himg : (fun (z : n → ℤ) (i : n) ↦ (z i : ℝ)) '' Set.Icc ℓ u =
      Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) ∩ intPoints n := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨z, ⟨hzℓ, hzu⟩, rfl⟩
      exact ⟨⟨fun i ↦ Int.cast_le.mpr (hzℓ i), fun i ↦ Int.cast_le.mpr (hzu i)⟩,
        mem_intPoints_iff.mpr fun i ↦ ⟨z i, rfl⟩⟩
    · rintro ⟨⟨hxℓ, hxu⟩, hxInt⟩
      refine ⟨fun i ↦ ⌊x i⌋, ⟨fun i ↦ Int.le_floor.mpr (hxℓ i), fun i ↦ ?_⟩,
        funext (mem_intPoints_iff_floor_eq.mp hxInt)⟩
      exact Int.cast_le.mp ((mem_intPoints_iff_floor_eq.mp hxInt i).trans_le (hxu i))
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Whenever `ℓ ≤ u` in `n → ℤ`, the cardinality of the integer box `Finset.Icc ℓ u` equals
`∏ i : n, (u i - ℓ i + 1).toNat`. -/
theorem card_pi_Icc_int_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ u : n → ℤ} (hℓu : ℓ ≤ u) :
    (Finset.Icc ℓ u).card = ∏ i : n, (u i - ℓ i + 1).toNat := by
  rw [Pi.card_Icc]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : ℓ i ≤ u i := hℓu i
  rw [Int.card_Icc]
  congr 1
  omega

/-- Whenever `ℓ ≤ u` in `n → ℤ`, `(Set.Icc ℓ u).ncard` equals `∏ i : n, (u i - ℓ i + 1).toNat`. -/
theorem ncard_pi_Icc_int_of_le {n : Type*} [Fintype n]
    {ℓ u : n → ℤ} (hℓu : ℓ ≤ u) :
    (Set.Icc ℓ u).ncard = ∏ i : n, (u i - ℓ i + 1).toNat := by
  classical
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, card_pi_Icc_int_of_le hℓu]

/-- Whenever `ℓ ≤ u` in `n → ℤ`, `∏ i : n, (u i - ℓ i + 1).toNat` is at least `1`. -/
theorem one_le_prod_sub_add_one_toNat_of_le {n : Type*} [Fintype n]
    {ℓ u : n → ℤ} (hℓu : ℓ ≤ u) :
    1 ≤ ∏ i : n, (u i - ℓ i + 1).toNat := by
  refine Finset.one_le_prod fun i _ ↦ ?_
  have hi : ℓ i ≤ u i := hℓu i
  omega

end BoxPartition

/-! ### Branch-and-cut search trees -/

/-- Explicit finite search tree traced by a branch-and-cut solver on `n → ℝ`. -/
inductive BranchCutTree (n : Type*) where
  /-- Leaf node pruned because its cut-strengthened relaxation is infeasible. -/
  | infeasible : BranchCutTree n
  /-- Leaf node pruned by bound against the current incumbent objective value. -/
  | prunedByBound : BranchCutTree n
  /-- Leaf node achieving an improving integral relaxation optimum `z : n → ℤ`. -/
  | integralOpt (z : n → ℤ) : BranchCutTree n
  /-- Branching node splitting coordinate `j : n` into `left` and `right` subtrees. -/
  | branch (j : n) (left right : BranchCutTree n) : BranchCutTree n

namespace BranchCutTree

/-- Total number of explored search-tree nodes in a `BranchCutTree`. -/
def nodeCount {n : Type*} : BranchCutTree n → ℕ
  | .infeasible => 1
  | .prunedByBound => 1
  | .integralOpt _ => 1
  | .branch _ left right => 1 + left.nodeCount + right.nodeCount

/-- An infeasible leaf node contributes `1` to `BranchCutTree.nodeCount`. -/
@[simp]
lemma nodeCount_infeasible {n : Type*} : (infeasible : BranchCutTree n).nodeCount = 1 := rfl

/-- A bound-pruned leaf node contributes `1` to `BranchCutTree.nodeCount`. -/
@[simp]
lemma nodeCount_prunedByBound {n : Type*} : (prunedByBound : BranchCutTree n).nodeCount = 1 := rfl

/-- An integral-optimum leaf node contributes `1` to `BranchCutTree.nodeCount`. -/
@[simp]
lemma nodeCount_integralOpt {n : Type*} (z : n → ℤ) :
    (integralOpt z).nodeCount = 1 := rfl

/-- The node count of a branching node is `1` plus the node counts of its two child subtrees. -/
@[simp]
lemma nodeCount_branch {n : Type*} (j : n) (left right : BranchCutTree n) :
    (branch j left right).nodeCount = 1 + left.nodeCount + right.nodeCount := rfl

/-- Every branch-and-cut search tree has at least one explored node. -/
theorem one_le_nodeCount {n : Type*} (t : BranchCutTree n) : 1 ≤ t.nodeCount := by
  cases t with
  | infeasible | prunedByBound | integralOpt _ => simp
  | branch _ _ _ => simp; omega

end BranchCutTree

end

/-! ### Well-founded recursive branch-and-cut solver, node-count bounds, and exactness -/

public section

private abbrev IsNodeRelaxation {n : Type*} [Finite n] (ℓ u : n → ℤ) (Qcut : Set (n → ℝ)) : Prop :=
  Qcut.Nonempty ∧
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Qcut ∧
    Qcut ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))

private noncomputable def nodeOptVertex {n : Type*} [Fintype n] (w : n → ℝ) {ℓ u : n → ℤ}
    {Qcut : Set (n → ℝ)} (h : IsNodeRelaxation ℓ u Qcut) : n → ℝ :=
  Classical.choose (exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron h.2.1
    (isCompact_Icc.isBounded.subset h.2.2) h.1 w)

private lemma nodeOptVertex_spec {n : Type*} [Fintype n] (w : n → ℝ) {ℓ u : n → ℤ}
    {Qcut : Set (n → ℝ)} (h : IsNodeRelaxation ℓ u Qcut) :
    nodeOptVertex w h ∈ Set.extremePoints ℝ Qcut ∧ nodeOptVertex w h ∈ ratPoints n ∧
      IsMaxOn (fun y ↦ w ⬝ᵥ y) Qcut (nodeOptVertex w h) :=
  Classical.choose_spec (exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron h.2.1
    (isCompact_Icc.isBounded.subset h.2.2) h.1 w)

private lemma nodeOptVertex_mem_Icc {n : Type*} [Fintype n] (w : n → ℝ) {ℓ u : n → ℤ}
    {Qcut : Set (n → ℝ)} (h : IsNodeRelaxation ℓ u Qcut) :
    nodeOptVertex w h ∈ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) :=
  h.2.2 (nodeOptVertex_spec w h).1.1

private noncomputable def fracCoord {n : Type*} {x : n → ℝ} (hx : x ∉ intPoints n) : n :=
  Classical.choose (not_forall.mp (mt mem_intPoints_iff.mpr hx))

private lemma fracCoord_spec {n : Type*} {x : n → ℝ} (hx : x ∉ intPoints n) :
    ¬ ∃ z : ℤ, (z : ℝ) = x (fracCoord hx) :=
  Classical.choose_spec (not_forall.mp (mt mem_intPoints_iff.mpr hx))

private def isDomByIncumbent {n : Type*} [Fintype n] (w x : n → ℝ) : Option (n → ℤ) → Prop
  | none => False
  | some zInc => w ⬝ᵥ x ≤ w ⬝ᵥ (fun i ↦ (zInc i : ℝ))

private noncomputable def branchCutStepAux {n : Type*} [Fintype n] [DecidableEq n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) (inc : Option (n → ℤ)) : BranchCutTree n × Option (n → ℤ) :=
  let Q : Set (n → ℝ) := P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))
  let Qcut : Set (n → ℝ) := cut Q
  @dite _ (IsNodeRelaxation ℓ u Qcut)
    (Classical.propDecidable _)
    (fun h ↦
      let xStar := nodeOptVertex w h
      @ite _ (isDomByIncumbent w xStar inc) (Classical.propDecidable _)
        (.prunedByBound, inc)
        (@dite _ (xStar ∈ intPoints n) (Classical.propDecidable _)
          (fun _ ↦
            let zStar : n → ℤ := fun i ↦ ⌊xStar i⌋
            (.integralOpt zStar, some zStar))
          (fun hxInt ↦
            let j : n := fracCoord hxInt
            let resLeft := branchCutStepAux cut w Qcut ℓ (Function.update u j ⌊xStar j⌋) inc
            let resRight := branchCutStepAux cut w Qcut (Function.update ℓ j ⌈xStar j⌉) u resLeft.2
            (.branch j resLeft.1 resRight.1, resRight.2))))
    (fun _ ↦ (.infeasible, inc))
termination_by (Finset.Icc ℓ u).card
decreasing_by
  · exact card_Icc_update_floor_lt (nodeOptVertex_mem_Icc w h) (fracCoord_spec hxInt)
  · exact card_Icc_update_ceil_lt (nodeOptVertex_mem_Icc w h) (fracCoord_spec hxInt)

/-- Recursive branch-and-cut solver on subproblem `(P, ℓ, u)` with incumbent `inc`: strengthens
`Q = P ∩ [ℓ_ℝ, u_ℝ]` via `Qcut = cut Q`, selects a rational extreme-point maximizer of `w ⬝ᵥ ·` on
`Qcut`, prunes by bound, updates `inc` when integral, or branches on a fractional coordinate while
propagating `Qcut` to both child subproblems. -/
noncomputable def branchCutStep {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) (inc : Option (n → ℤ)) : BranchCutTree n × Option (n → ℤ) :=
  let _ : DecidableEq n := Classical.decEq n
  branchCutStepAux cut w P ℓ u inc

/-- Top-level branch-and-cut search tree rooted at box `[ℓ, u]` with initial incumbent `none`. -/
noncomputable def branchCutTree {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) : BranchCutTree n :=
  (branchCutStep cut w P ℓ u none).1

/-- Unfolding equation for `branchCutTree` in terms of `branchCutStep`. -/
lemma branchCutTree_def {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) :
    branchCutTree cut w P ℓ u = (branchCutStep cut w P ℓ u none).1 := by
  rfl

/-- Top-level branch-and-cut solver returning `some z*` for an optimal integer vector `z* : n → ℤ`
or `none` when no integer feasible point exists. -/
noncomputable def branchCutSolve {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) : Option (n → ℤ) :=
  (branchCutStep cut w P ℓ u none).2

/-- Unfolding equation for `branchCutSolve` in terms of `branchCutStep`. -/
lemma branchCutSolve_def {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) :
    branchCutSolve cut w P ℓ u = (branchCutStep cut w P ℓ u none).2 := by
  rfl

/-- Pairing `branchCutTree` and `branchCutSolve` recovers the root `branchCutStep` evaluation at
initial incumbent `none`. -/
@[simp]
theorem branchCutTree_prod_branchCutSolve {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) :
    (branchCutTree cut w P ℓ u, branchCutSolve cut w P ℓ u) =
      branchCutStep cut w P ℓ u none := by
  rfl

private lemma branchCutStepAux_nodeCount_le {n : Type*} [Fintype n] [DecidableEq n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) (inc : Option (n → ℤ)) :
    (branchCutStepAux cut w P ℓ u inc).1.nodeCount ≤ max 1 (2 * (Finset.Icc ℓ u).card - 1) := by
  revert P ℓ u inc
  intro P ℓ u
  induction hM : (Finset.Icc ℓ u).card using Nat.strong_induction_on generalizing P ℓ u with
  | ind M ih =>
    intro inc
    rw [branchCutStepAux.eq_1]
    dsimp only
    split_ifs with h hdom hxInt
    · simp
    · simp
    · have hmem := nodeOptVertex_mem_Icc w h
      have hfrac := fracCoord_spec hxInt
      have h1 := one_le_card_Icc_update_floor hmem (fracCoord hxInt)
      have h2 := one_le_card_Icc_update_ceil hmem (fracCoord hxInt)
      have hadd := card_Icc_update_floor_add_ceil hmem hfrac
      rw [hM] at hadd
      have ih1 := ih _ (by omega)
        (cut (P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))) ℓ
        (Function.update u (fracCoord hxInt) ⌊nodeOptVertex w h (fracCoord hxInt)⌋) rfl inc
      have ih2 := ih _ (by omega)
        (cut (P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))))
        (Function.update ℓ (fracCoord hxInt) ⌈nodeOptVertex w h (fracCoord hxInt)⌉) u rfl
        (branchCutStepAux cut w (cut (P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))) ℓ
          (Function.update u (fracCoord hxInt) ⌊nodeOptVertex w h (fracCoord hxInt)⌋) inc).2
      simp only [BranchCutTree.nodeCount_branch]
      omega
    · simp

/-- Universal node-count bound for any branch-and-cut subproblem `(P, ℓ, u)` and any initial
incumbent `inc`, expressed in terms of `(Set.Icc ℓ u).ncard`. -/
theorem branchCutStep_nodeCount_le_max {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) (inc : Option (n → ℤ)) :
    (branchCutStep cut w P ℓ u inc).1.nodeCount ≤ max 1 (2 * (Set.Icc ℓ u).ncard - 1) := by
  classical
  dsimp only [branchCutStep]
  rw [← Finset.coe_Icc, Set.ncard_coe_finset]
  exact @branchCutStepAux_nodeCount_le n _ (Classical.decEq n) cut w P ℓ u inc

/-- Finset-cardinality form of `branchCutStep_nodeCount_le_max` when `[DecidableEq n]` is
available. -/
theorem branchCutStep_nodeCount_le_max_finset {n : Type*} [Fintype n] [DecidableEq n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) (inc : Option (n → ℤ)) :
    (branchCutStep cut w P ℓ u inc).1.nodeCount ≤ max 1 (2 * (Finset.Icc ℓ u).card - 1) := by
  simpa [← Finset.coe_Icc, Set.ncard_coe_finset] using
    branchCutStep_nodeCount_le_max cut w P ℓ u inc

/-- **Universal branch-and-cut search-tree size bound.** For arbitrary integer vectors
`ℓ u : n → ℤ`, the search tree `branchCutTree cut w P ℓ u` explores at most
`max 1 (2 * (Set.Icc ℓ u).ncard - 1)` nodes. -/
theorem branchCutTree_nodeCount_le_max {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) :
    (branchCutTree cut w P ℓ u).nodeCount ≤ max 1 (2 * (Set.Icc ℓ u).ncard - 1) := by
  rw [branchCutTree_def]
  exact branchCutStep_nodeCount_le_max cut w P ℓ u none

/-- Finset-cardinality form of `branchCutTree_nodeCount_le_max` when `[DecidableEq n]` is
available. -/
theorem branchCutTree_nodeCount_le_max_finset {n : Type*} [Fintype n] [DecidableEq n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    (ℓ u : n → ℤ) :
    (branchCutTree cut w P ℓ u).nodeCount ≤ max 1 (2 * (Finset.Icc ℓ u).card - 1) := by
  simpa [← Finset.coe_Icc, Set.ncard_coe_finset] using
    branchCutTree_nodeCount_le_max cut w P ℓ u

/-- **Sharp product node-count bound.** When `ℓ ≤ u` in `n → ℤ`, `branchCutTree cut w P ℓ u`
explores at most `2 * (∏ i : n, (u i - ℓ i + 1).toNat) - 1` nodes. -/
theorem branchCutTree_nodeCount_le_prod {n : Type*} [Fintype n]
    (cut : Set (n → ℝ) → Set (n → ℝ)) (w : n → ℝ) (P : Set (n → ℝ))
    {ℓ u : n → ℤ} (hℓu : ℓ ≤ u) :
    (branchCutTree cut w P ℓ u).nodeCount ≤ 2 * (∏ i : n, (u i - ℓ i + 1).toNat) - 1 := by
  have hmax := branchCutTree_nodeCount_le_max cut w P ℓ u
  rw [ncard_pi_Icc_int_of_le hℓu] at hmax
  have hone := one_le_prod_sub_add_one_toNat_of_le hℓu
  omega

private def incValid {n : Type*} (P : Set (n → ℝ)) : Option (n → ℤ) → Prop
  | none => True
  | some z => (fun i ↦ (z i : ℝ)) ∈ P ∩ intPoints n

private def optDom {n : Type*} [Fintype n] (w : n → ℝ) :
    Option (n → ℤ) → (n → ℝ) → Prop
  | none, _ => False
  | some z, y => w ⬝ᵥ y ≤ w ⬝ᵥ (fun i ↦ (z i : ℝ))

private def incMono {n : Type*} [Fintype n] (w : n → ℝ) :
    Option (n → ℤ) → Option (n → ℤ) → Prop
  | none, _ => True
  | some _, none => False
  | some z₀, some z₁ => w ⬝ᵥ (fun i ↦ (z₀ i : ℝ)) ≤ w ⬝ᵥ (fun i ↦ (z₁ i : ℝ))

private lemma incMono_refl {n : Type*} [Fintype n] (w : n → ℝ) (inc : Option (n → ℤ)) :
    incMono w inc inc := by
  cases inc <;> simp [incMono]

private lemma incMono_trans {n : Type*} [Fintype n] (w : n → ℝ)
    {a b c : Option (n → ℤ)} (hab : incMono w a b) (hbc : incMono w b c) : incMono w a c :=
  match a, b, c with
  | none, _, _ => trivial
  | some _, none, _ => False.elim hab
  | some _, some _, none => False.elim hbc
  | some _, some _, some _ => hab.trans hbc

private lemma optDom_of_incMono {n : Type*} [Fintype n] (w : n → ℝ)
    {a b : Option (n → ℤ)} {y : n → ℝ} (hdom : optDom w a y) (hab : incMono w a b) :
    optDom w b y :=
  match a, b with
  | none, _ => False.elim hdom
  | some _, none => False.elim hab
  | some _, some _ => hdom.trans hab

private lemma branchCutStepAux_correct {n : Type*} [Fintype n] [DecidableEq n]
    {cut : Set (n → ℝ) → Set (n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (w : n → ℝ) {P₀ P : Set (n → ℝ)} (hsubP₀ : P ⊆ P₀)
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (ℓ u : n → ℤ) {inc : Option (n → ℤ)} (hinc : incValid P₀ inc) :
    let out := (branchCutStepAux cut w P ℓ u inc).2
    incValid P₀ out ∧
      incMono w inc out ∧
      ∀ y ∈ P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) ∩ intPoints n,
        optDom w out y := by
  revert P ℓ u inc
  intro P hsubP₀ hP ℓ u
  induction hM : (Finset.Icc ℓ u).card using Nat.strong_induction_on generalizing P ℓ u with
  | ind M ih =>
    intro inc hinc
    let box : Set (n → ℝ) := Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))
    have hQ_rat : TauCeti.IsRationalPolyhedron
        (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) (P ∩ box) :=
      hP.inter (isRationalPolyhedron_pi_Icc_int ℓ u)
    obtain ⟨hQcut_sub, hQcut_rat, hQcut_int⟩ := isIntegerCutOperator_iff.mp hcut (P ∩ box) hQ_rat
    have hQcut_box : cut (P ∩ box) ⊆ box := hQcut_sub.trans Set.inter_subset_right
    have hQcut_subP₀ : cut (P ∩ box) ⊆ P₀ :=
      hQcut_sub.trans (Set.inter_subset_left.trans hsubP₀)
    rw [branchCutStepAux.eq_1]
    dsimp only
    split_ifs with h hdom hxInt
    · refine ⟨hinc, incMono_refl w inc, fun y hy ↦ ?_⟩
      have hy_cut : y ∈ cut (P ∩ box) := (hQcut_int.symm ▸ hy).1
      have hmax : w ⬝ᵥ y ≤ w ⬝ᵥ nodeOptVertex w h := (nodeOptVertex_spec w h).2.2 hy_cut
      cases inc with
      | none => exact False.elim hdom
      | some _ => exact hmax.trans hdom
    · let xStar := nodeOptVertex w h
      let zStar : n → ℤ := fun i ↦ ⌊xStar i⌋
      have hcast_eq : (fun i ↦ (zStar i : ℝ)) = xStar :=
        funext (mem_intPoints_iff_floor_eq.mp hxInt)
      have hxStar_P₀ : xStar ∈ P₀ ∩ intPoints n :=
        ⟨hQcut_subP₀ (nodeOptVertex_spec w h).1.1, hxInt⟩
      have hvalid' : incValid P₀ (some zStar) := by simpa [incValid, hcast_eq] using hxStar_P₀
      have hmono' : incMono w inc (some zStar) := by
        cases inc with
        | none => trivial
        | some _ =>
          dsimp [isDomByIncumbent, incMono] at hdom ⊢
          exact hcast_eq ▸ le_of_not_ge hdom
      refine ⟨hvalid', hmono', fun y hy ↦ ?_⟩
      dsimp [optDom]
      exact hcast_eq ▸ (nodeOptVertex_spec w h).2.2 (hQcut_int.symm ▸ hy).1
    · let xStar := nodeOptVertex w h
      let j := fracCoord hxInt
      have hmem := nodeOptVertex_mem_Icc w h
      have hfrac := fracCoord_spec hxInt
      have hlt_left := hM ▸ card_Icc_update_floor_lt hmem hfrac
      have hlt_right := hM ▸ card_Icc_update_ceil_lt hmem hfrac
      obtain ⟨hvalL, hmonoL, hdomL⟩ :=
        ih _ hlt_left hQcut_subP₀ hQcut_rat ℓ (Function.update u j ⌊xStar j⌋) rfl hinc
      obtain ⟨hvalR, hmonoR, hdomR⟩ :=
        ih _ hlt_right hQcut_subP₀ hQcut_rat (Function.update ℓ j ⌈xStar j⌉) u rfl hvalL
      refine ⟨hvalR, incMono_trans w hmonoL hmonoR, fun y hy ↦ ?_⟩
      have hyCut : y ∈ cut (P ∩ box) := (hQcut_int.symm ▸ hy).1
      have hyBox : y ∈ box := hy.1.2
      have hyInt : y ∈ intPoints n := hy.2
      rcases (mem_intPoints_inter_Icc_iff_update_or hmem hfrac hyInt).mp hyBox with hyL | hyR
      · exact optDom_of_incMono w (hdomL y ⟨⟨hyCut, hyL⟩, hyInt⟩) hmonoR
      · exact hdomR y ⟨⟨hyCut, hyR⟩, hyInt⟩
    · refine ⟨hinc, incMono_refl w inc, fun y hy ↦ ?_⟩
      exact False.elim (h ⟨⟨y, (hQcut_int.symm ▸ hy).1⟩, hQcut_rat, hQcut_box⟩)

private lemma branchCutSolve_correct {n : Type*} [Fintype n]
    {cut : Set (n → ℝ) → Set (n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (ℓ u : n → ℤ) :
    incValid P (branchCutSolve cut w P ℓ u) ∧
      incMono w none (branchCutSolve cut w P ℓ u) ∧
      ∀ y ∈ P ∩ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)) ∩ intPoints n,
        optDom w (branchCutSolve cut w P ℓ u) y := by
  let _ : DecidableEq n := Classical.decEq n
  exact branchCutStepAux_correct hcut w Set.Subset.rfl hP ℓ u trivial

/-- **Exact infeasibility characterization for branch-and-cut.** For any rational polyhedron
`P ⊆ [ℓ_ℝ, u_ℝ]` and integer-preserving rational cut operator `cut`, `branchCutSolve cut w P ℓ u`
returns `none` if and only if `P` contains no integer lattice points (`P ∩ intPoints n = ∅`). -/
theorem branchCutSolve_eq_none_iff {n : Type*} [Fintype n]
    {cut : Set (n → ℝ) → Set (n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) :
    branchCutSolve cut w P ℓ u = none ↔ P ∩ intPoints n = ∅ := by
  obtain ⟨hval, _, hdom⟩ := branchCutSolve_correct hcut w hP ℓ u
  constructor
  · intro hnone
    rw [Set.eq_empty_iff_forall_notMem]
    intro y ⟨hyP, hyInt⟩
    have hd := hdom y ⟨⟨hyP, hsub hyP⟩, hyInt⟩
    rwa [hnone] at hd
  · intro hemp
    cases hsolve : branchCutSolve cut w P ℓ u with
    | none => rfl
    | some z =>
      rw [hsolve] at hval
      change (fun i ↦ (z i : ℝ)) ∈ P ∩ intPoints n at hval
      rw [hemp] at hval; exact False.elim hval

/-- **Exact integer optimality for branch-and-cut.** If `branchCutSolve cut w P ℓ u = some zStar`
for a rational polyhedron `P ⊆ [ℓ_ℝ, u_ℝ]` and `IsIntegerCutOperator cut`, then `zStar` is an
integer point of `P` maximizing `w ⬝ᵥ ·` over `P ∩ intPoints n`. -/
theorem branchCutSolve_eq_some_spec {n : Type*} [Fintype n]
    {cut : Set (n → ℝ) → Set (n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    {zStar : n → ℤ} (hsolve : branchCutSolve cut w P ℓ u = some zStar) :
    (fun i ↦ (zStar i : ℝ)) ∈ P ∩ intPoints n ∧
      ∀ x ∈ P ∩ intPoints n, w ⬝ᵥ x ≤ w ⬝ᵥ (fun i ↦ (zStar i : ℝ)) := by
  obtain ⟨hval, _, hdom⟩ := branchCutSolve_correct hcut w hP ℓ u
  rw [hsolve] at hval hdom
  exact ⟨hval, fun x ⟨hxP, hxInt⟩ ↦ hdom x ⟨⟨hxP, hsub hxP⟩, hxInt⟩⟩

/-- Whenever a rational polyhedron `P ⊆ [ℓ_ℝ, u_ℝ]` contains at least one integer point,
`branchCutSolve cut w P ℓ u` returns `some zStar` achieving the greatest objective value of
`w ⬝ᵥ ·` over `P ∩ intPoints n`. -/
theorem exists_branchCutSolve_eq_some_of_nonempty {n : Type*} [Fintype n]
    {cut : Set (n → ℝ) → Set (n → ℝ)} (hcut : IsIntegerCutOperator cut)
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    (hne : (P ∩ intPoints n).Nonempty) :
    ∃ zStar : n → ℤ,
      branchCutSolve cut w P ℓ u = some zStar ∧
        (fun i ↦ (zStar i : ℝ)) ∈ P ∩ intPoints n ∧
        IsGreatest ((fun x ↦ w ⬝ᵥ x) '' (P ∩ intPoints n)) (w ⬝ᵥ (fun i ↦ (zStar i : ℝ))) := by
  cases hsolve : branchCutSolve cut w P ℓ u with
  | none =>
    exact False.elim (hne.ne_empty ((branchCutSolve_eq_none_iff hcut w hP hsub).mp hsolve))
  | some zStar =>
    obtain ⟨hmem, hmax⟩ := branchCutSolve_eq_some_spec hcut w hP hsub hsolve
    exact ⟨zStar, rfl, hmem, ⟨Set.mem_image_of_mem _ hmem, fun _ ⟨x, hx, hwx⟩ ↦ hwx ▸ hmax x hx⟩⟩

/-! ### Chvátal–Gomory branch-and-cut specializations -/

/-- Exact infeasibility characterization for branch-and-cut strengthened by `elemCGClosure`. -/
theorem branchCutSolve_elemCGClosure_eq_none_iff {n : Type*} [Fintype n]
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) :
    branchCutSolve elemCGClosure w P ℓ u = none ↔ P ∩ intPoints n = ∅ :=
  branchCutSolve_eq_none_iff isIntegerCutOperator_elemCGClosure w hP hsub

/-- Exact integer optimality for branch-and-cut strengthened by `elemCGClosure`. -/
theorem branchCutSolve_elemCGClosure_eq_some_spec {n : Type*} [Fintype n]
    (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    {zStar : n → ℤ} (hsolve : branchCutSolve elemCGClosure w P ℓ u = some zStar) :
    (fun i ↦ (zStar i : ℝ)) ∈ P ∩ intPoints n ∧
      ∀ x ∈ P ∩ intPoints n, w ⬝ᵥ x ≤ w ⬝ᵥ (fun i ↦ (zStar i : ℝ)) :=
  branchCutSolve_eq_some_spec isIntegerCutOperator_elemCGClosure w hP hsub hsolve

/-- Exact infeasibility characterization for branch-and-cut strengthened by `k` rounds of
Chvátal–Gomory cuts `iteratedCGClosure k`. -/
theorem branchCutSolve_iteratedCGClosure_eq_none_iff {n : Type*} [Fintype n]
    (k : ℕ) (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ))) :
    branchCutSolve (iteratedCGClosure k) w P ℓ u = none ↔ P ∩ intPoints n = ∅ :=
  branchCutSolve_eq_none_iff (isIntegerCutOperator_iteratedCGClosure k) w hP hsub

/-- Exact integer optimality for branch-and-cut strengthened by `iteratedCGClosure k`. -/
theorem branchCutSolve_iteratedCGClosure_eq_some_spec {n : Type*} [Fintype n]
    (k : ℕ) (w : n → ℝ) {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    {ℓ u : n → ℤ} (hsub : P ⊆ Set.Icc (fun i ↦ (ℓ i : ℝ)) (fun i ↦ (u i : ℝ)))
    {zStar : n → ℤ} (hsolve : branchCutSolve (iteratedCGClosure k) w P ℓ u = some zStar) :
    (fun i ↦ (zStar i : ℝ)) ∈ P ∩ intPoints n ∧
      ∀ x ∈ P ∩ intPoints n, w ⬝ᵥ x ≤ w ⬝ᵥ (fun i ↦ (zStar i : ℝ)) :=
  branchCutSolve_eq_some_spec (isIntegerCutOperator_iteratedCGClosure k) w hP hsub hsolve

/-! ### Non-vacuity and separation witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Negative witness on `Fin 2 → ℝ`: the constant-empty operator `fun _ ↦ ∅` fails to be an
integer-preserving rational cut operator because it discards the integer points of `[0, 1]^2`. -/
theorem not_isIntegerCutOperator_const_empty_fin_two :
    ¬ IsIntegerCutOperator (fun _ : Set (Fin 2 → ℝ) ↦ (∅ : Set (Fin 2 → ℝ))) := by
  intro h
  have hQ := (isIntegerCutOperator_iff.mp h (Set.Icc (0 : Fin 2 → ℝ) 1)
    isRationalPolyhedron_Icc_zero_one_fin_two).2.2
  have h0 : (0 : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 ∩ intPoints (Fin 2) :=
    ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, zero_mem_intPoints⟩
  exact (hQ.symm ▸ h0).1

/-- Nontrivial positive and negative separation witness for `IsIntegerCutOperator` on
`Fin 2 → ℝ`. -/
theorem exists_nontrivial_isIntegerCutOperator_separation :
    ∃ (n : Type) (_ : Fintype n) (cutPos cutNeg : Set (n → ℝ) → Set (n → ℝ)),
      Nontrivial (n → ℝ) ∧ IsIntegerCutOperator cutPos ∧ ¬ IsIntegerCutOperator cutNeg :=
  ⟨Fin 2, inferInstance, elemCGClosure, fun _ ↦ ∅, inferInstance,
    isIntegerCutOperator_elemCGClosure, not_isIntegerCutOperator_const_empty_fin_two⟩

private lemma isRationalPolyhedron_const_Icc_fin_two (a b : ℚ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2))
      (Set.Icc (fun _ : Fin 2 ↦ (a : ℝ)) (fun _ ↦ (b : ℝ))) :=
  isRationalPolyhedron_pi_Icc_rat (fun _ ↦ a) (fun _ ↦ b)

/-- Active optimality witness on `Fin 2 → ℝ`: on the fractional square `[0, 1/2]^2 ⊆ [0, 1]^2`
with positive objective `w = (1, 1)`, Chvátal–Gomory branch-and-cut returns the unique optimal
integer solution `0 : Fin 2 → ℤ` (despite the LP relaxation having fractional optimum
`(1/2, 1/2)`). -/
theorem branchCutSolve_elemCGClosure_Icc_zero_half_fin_two :
    branchCutSolve elemCGClosure (fun _ : Fin 2 ↦ (1 : ℝ))
      (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) 0 1 = some 0 := by
  let P : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)
  have hP : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2)) P := by
    convert isRationalPolyhedron_const_Icc_fin_two 0 (1 / 2) <;> simp
  have hsub : P ⊆ Set.Icc (fun i : Fin 2 ↦ (((0 : Fin 2 → ℤ) i : ℤ) : ℝ))
      (fun i : Fin 2 ↦ (((1 : Fin 2 → ℤ) i : ℤ) : ℝ)) :=
    fun _ hx ↦ ⟨fun i ↦ by simpa using hx.1 i, fun i ↦ (hx.2 i).trans (by norm_num)⟩
  obtain ⟨zStar, hsolve, hzMem, _⟩ :=
    exists_branchCutSolve_eq_some_of_nonempty isIntegerCutOperator_elemCGClosure
      (fun _ : Fin 2 ↦ (1 : ℝ)) hP hsub ⟨0, ⟨le_rfl, fun _ ↦ by norm_num⟩, zero_mem_intPoints⟩
  have hzZero : zStar = 0 := by
    ext i
    have h0r : (0 : ℝ) ≤ (zStar i : ℝ) := hzMem.1.1 i
    have h0le : (0 : ℤ) ≤ zStar i := by exact_mod_cast h0r
    have hlt1 : zStar i < 1 := by
      by_contra h1
      have h1' : (1 : ℝ) ≤ (zStar i : ℝ) := by exact_mod_cast not_lt.mp h1
      linarith [hzMem.1.2 i]
    simp only [Pi.zero_apply]
    omega
  rw [hsolve, hzZero]

/-- Active infeasibility witness on `Fin 2 → ℝ`: on the nonempty fractional box
`[1/3, 2/3]^2 ⊆ [0, 1]^2`, Chvátal–Gomory branch-and-cut certifies integer infeasibility by
returning `none`. -/
theorem branchCutSolve_elemCGClosure_infeasible_fin_two :
    branchCutSolve elemCGClosure (fun _ : Fin 2 ↦ (1 : ℝ))
      (Set.Icc (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun _ ↦ 2 / 3)) 0 1 = none := by
  let P : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun _ ↦ 2 / 3)
  have hP : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin 2)) P := by
    convert isRationalPolyhedron_const_Icc_fin_two (1 / 3) (2 / 3) <;> norm_num
  have hsub : P ⊆ Set.Icc (fun i : Fin 2 ↦ (((0 : Fin 2 → ℤ) i : ℤ) : ℝ))
      (fun i : Fin 2 ↦ (((1 : Fin 2 → ℤ) i : ℤ) : ℝ)) :=
    fun _ hx ↦ ⟨fun i ↦ by have := hx.1 i; simp; linarith,
      fun i ↦ by have := hx.2 i; simp; linarith⟩
  refine (branchCutSolve_elemCGClosure_eq_none_iff (fun _ : Fin 2 ↦ (1 : ℝ)) hP hsub).mpr ?_
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxP, hxInt⟩
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxInt 0
  have hz_gt0 : 0 < z := by
    by_contra hle0
    have hle0' : (z : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle0
    linarith [hz ▸ hxP.1 0]
  have hz_lt1 : z < 1 := by
    by_contra hge1
    have hge1' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast not_lt.mp hge1
    linarith [hz ▸ hxP.2 0]
  omega

end Witnesses

end
