module

public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.ExtremeHull
public import PaperLib.Optimization.IntegerProgramming.GhouilaHouri

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row-Partitioned `{0, 1}` Total Unimodularity and Integral Linear Programming Attainment

This module establishes the bipartite row-partition criterion for total unimodularity
(Wolsey–Nemhauser, *Integer and Combinatorial Optimization*, Corollary 2.8) together with
integral linear programming attainment over bounded totally unimodular polyhedra
(Wolsey–Nemhauser Proposition 2.3):

1. **Row-partitioned `{0, 1}` total unimodularity (`Matrix.IsRowPartitionedBinary`)**: over any
   commutative ring `R`, any `{0, 1}` matrix `A : Matrix m n R` whose rows admit a bipartition
   `P : m → Bool` such that every column has at most one nonzero entry in each part is totally
   unimodular (`Matrix.isTotallyUnimodular_of_rowPartition`), proved via `ℤ`-lifting and
   Ghouila-Houri's equitable row-bicoloring characterization. Immediate corollaries cover stacked
   column-unique `{0, 1}` matrices `fromRows A₁ A₂` and appending arbitrary signed unit rows
   (`fromRows_unitlike`).
2. **Integer LP attainment over bounded totally unimodular polyhedra**: for `[Finite m] [Fintype n]`
   and totally unimodular `A : Matrix m n ℤ`, any linear objective `c : n → ℝ` on a nonempty bounded
   half-space polyhedron `P = {x | A *ᵥ x ≤ b}` (or two-sided box-and-row polyhedron) attains its
   minimum and maximum at an extreme point in `P ∩ intPoints n`, giving `sInf` equality between `P`
   and `P ∩ intPoints n` and binary attainment when `P ⊆ [0, 1]^n`.
3. **Positive and negative separation witnesses**: the `4 × 4` incidence matrix of `K_{2,2}`
   (`Matrix.k22IncidenceMatrix`) is row-partitioned binary, totally unimodular, and attains an
   integer/binary minimum on `[0, 1]^4 ∩ {x | A *ᵥ x ≤ 1}`, whereas the `3 × 3` cyclic matrix
   `Matrix.cyclicOnesFin3` admits no row bipartition (`∀ P : Fin 3 → Bool`), fails total
   unimodularity, and attains fractional LP value `-3/2` strictly below the integer minimum `-1` on
   `oddCycleFracPolytope`.

## Main declarations

- `Matrix.IsRowPartitionedBinary`, `Matrix.isRowPartitionedBinary_def`,
  `Matrix.isRowPartitionedBinary_iff`, `Matrix.IsRowPartitionedBinary.submatrix`,
  `Matrix.IsRowPartitionedBinary.isTotallyUnimodular`,
  `Matrix.isTotallyUnimodular_of_rowPartition`,
  `Matrix.isTotallyUnimodular_fromRows_of_colUnique`,
  `Matrix.isTotallyUnimodular_fromRows_of_rowPartition_and_unit`.
- `Optimization.exists_int_isMinOn_halfspacePolyhedron`,
  `Optimization.exists_int_isMaxOn_halfspacePolyhedron`,
  `Optimization.sInf_halfspacePolyhedron_eq_intPoints`,
  `Optimization.exists_binary_isMinOn_halfspacePolyhedron`,
  `Optimization.sInf_halfspacePolyhedron_eq_binary`,
  `Optimization.exists_int_isMinOn_box_inter`,
  `Optimization.exists_binary_isMinOn_unitBox_inter`.
- `Matrix.k22IncidenceMatrix`, `Matrix.isRowPartitionedBinary_k22IncidenceMatrix`,
  `Matrix.isTotallyUnimodular_k22IncidenceMatrix`,
  `Matrix.not_isRowPartitionedBinary_cyclicOnesFin3`,
  `Optimization.oddCycleFracPolytope`,
  `Optimization.exists_binary_isMinOn_k22_matching`,
  `Optimization.oddCycleFracPolytope_lp_lt_int`,
  `Matrix.exists_nontrivial_rowPartition_tu_separation`.

## References

* Concepción Domínguez, Juan de Dios Jaime-Alcántara, *Stable formulations for the Capacitated
  Facility Location Problem with Customer Preferences*, arXiv:2507.21944 (2025) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### Row-partitioned `{0, 1}` matrices and total unimodularity -/

namespace Matrix

section RowPartition

variable {m m' n n' R : Type*}

/-- A matrix `A : Matrix m n R` is *row-partitioned binary* with respect to `P : m → Bool` if every
entry of `A` lies in `{0, 1}` and every column `j : n` has at most one nonzero entry in each part
`{i | P i = true}` and `{i | P i = false}`. -/
def IsRowPartitionedBinary [Zero R] [One R] (P : m → Bool) (A : Matrix m n R) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    ∀ j : n, ∀ i₁ i₂ : m, P i₁ = P i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂

lemma isRowPartitionedBinary_def [Zero R] [One R] (P : m → Bool) (A : Matrix m n R) :
    IsRowPartitionedBinary P A =
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧
        ∀ j : n, ∀ i₁ i₂ : m, P i₁ = P i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂) := by
  rfl

lemma isRowPartitionedBinary_iff [Zero R] [One R] {P : m → Bool} {A : Matrix m n R} :
    IsRowPartitionedBinary P A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        ∀ j : n, ∀ i₁ i₂ : m, P i₁ = P i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂ :=
  Iff.rfl

/-- Every entry of a row-partitioned binary matrix is `0` or `1`. -/
theorem IsRowPartitionedBinary.zero_or_one [Zero R] [One R] {P : m → Bool} {A : Matrix m n R}
    (hA : IsRowPartitionedBinary P A) (i : m) (j : n) :
    A i j = 0 ∨ A i j = 1 :=
  hA.1 i j

/-- Two nonzero entries in the same column and the same partition block must lie in the same row. -/
theorem IsRowPartitionedBinary.eq_of_mem_part [Zero R] [One R] {P : m → Bool} {A : Matrix m n R}
    (hA : IsRowPartitionedBinary P A) {j : n} {i₁ i₂ : m}
    (hP : P i₁ = P i₂) (h₁ : A i₁ j ≠ 0) (h₂ : A i₂ j ≠ 0) :
    i₁ = i₂ :=
  hA.2 j i₁ i₂ hP h₁ h₂

/-- Row-partitioned binarity passes to submatrices along any injective row map `f` and arbitrary
column map `g`. -/
theorem IsRowPartitionedBinary.submatrix [Zero R] [One R] {P : m → Bool} {A : Matrix m n R}
    (hA : IsRowPartitionedBinary P A) {f : m' → m} (hf : Function.Injective f) (g : n' → n) :
    IsRowPartitionedBinary (P ∘ f) (A.submatrix f g) := by
  refine ⟨fun i j ↦ hA.1 (f i) (g j), fun j i₁ i₂ hP h₁ h₂ ↦ ?_⟩
  exact hf (hA.2 (g j) (f i₁) (f i₂) hP h₁ h₂)

private lemma sum_filter_unique_eq_zero_or_one {m : Type*} (S : Finset m) (b : Bool)
    (P : m → Bool) (f : m → ℤ)
    (hf01 : ∀ i, f i = 0 ∨ f i = 1)
    (hfuniq : ∀ i₁ i₂, P i₁ = P i₂ → f i₁ ≠ 0 → f i₂ ≠ 0 → i₁ = i₂) :
    (∑ i ∈ S with P i = b, f i) = 0 ∨ (∑ i ∈ S with P i = b, f i) = 1 := by
  classical
  by_cases hne : ∃ i₀ ∈ S, P i₀ = b ∧ f i₀ ≠ 0
  · obtain ⟨i₀, hi₀S, hi₀P, hi₀nz⟩ := hne
    have hi₀_one : f i₀ = 1 := (hf01 i₀).resolve_left hi₀nz
    right
    rw [Finset.sum_eq_single i₀]
    · exact hi₀_one
    · intro i hiS hne_i
      by_contra hnz
      have hiP : P i = b := (Finset.mem_filter.mp hiS).2
      exact hne_i (hfuniq i i₀ (hiP.trans hi₀P.symm) hnz hi₀nz)
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hi₀S, hi₀P⟩))
  · push Not at hne
    left
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hiS, hiP⟩ := Finset.mem_filter.mp hi
    exact hne i hiS hiP

/-- **Wolsey–Nemhauser two-part row-partition total unimodularity (Corollary 2.8).** Over any
commutative ring `R`, every row-partitioned binary matrix `A : Matrix m n R` is totally
unimodular. -/
theorem IsRowPartitionedBinary.isTotallyUnimodular [CommRing R] {P : m → Bool}
    {A : Matrix m n R} (hA : IsRowPartitionedBinary P A) :
    A.IsTotallyUnimodular := by
  classical
  by_cases htriv : (1 : R) = 0
  · rw [isTotallyUnimodular_iff]
    intro k f g
    refine ⟨0, ?_⟩
    have hzero : A.submatrix f g = 0 := by
      ext i j
      rcases hA.1 (f i) (g j) with h0 | h1
      · exact h0
      · exact h1.trans htriv
    cases k with
    | zero =>
      have : (1 : R) = 0 := htriv
      simp [this]
    | succ k =>
      simp [hzero]
  let A_ℤ : Matrix m n ℤ := of fun i j ↦ if A i j = 0 then 0 else 1
  have hA_ℤ01 : ∀ i j, A_ℤ i j = 0 ∨ A_ℤ i j = 1 := fun i j ↦ by
    by_cases h0 : A i j = 0 <;> simp [A_ℤ, h0]
  have hA_ℤuniq : ∀ j i₁ i₂, P i₁ = P i₂ → A_ℤ i₁ j ≠ 0 → A_ℤ i₂ j ≠ 0 → i₁ = i₂ := by
    intro j i₁ i₂ hP h₁ h₂
    have ha₁ : A i₁ j ≠ 0 := fun h0 ↦ h₁ (by simp [A_ℤ, h0])
    have ha₂ : A i₂ j ≠ 0 := fun h0 ↦ h₂ (by simp [A_ℤ, h0])
    exact hA.2 j i₁ i₂ hP ha₁ ha₂
  have hrow : A_ℤ.HasEquitableRowBicoloring := by
    intro S
    refine ⟨fun i ↦ if P i then 1 else -1, fun i _ ↦ by cases P i <;> simp, fun j ↦ ?_⟩
    have hsplit :
        (∑ i ∈ S, (if P i then (1 : ℤ) else -1) * A_ℤ i j) =
          (∑ i ∈ S with P i = true, A_ℤ i j) -
            (∑ i ∈ S with P i = false, A_ℤ i j) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not S (fun i ↦ P i = true)
        (fun i ↦ (if P i then (1 : ℤ) else -1) * A_ℤ i j)).symm
      rw [hpart]
      have hT :
          (∑ i ∈ S with P i = true, (if P i then (1 : ℤ) else -1) * A_ℤ i j) =
            ∑ i ∈ S with P i = true, A_ℤ i j :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have hF :
          (∑ i ∈ S with P i = false, A_ℤ i j) =
            ∑ i ∈ S with ¬ P i = true, A_ℤ i j := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        cases P i <;> simp
      have hF2 :
          (∑ i ∈ S with ¬ P i = true, (if P i then (1 : ℤ) else -1) * A_ℤ i j) =
            -∑ i ∈ S with P i = false, A_ℤ i j := by
        rw [hF, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hfalse : P i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [hfalse]
      rw [hT, hF2, sub_eq_add_neg]
    rw [hsplit]
    have h1 := sum_filter_unique_eq_zero_or_one S true P (fun i ↦ A_ℤ i j)
      (fun i ↦ hA_ℤ01 i j) (fun i₁ i₂ ↦ hA_ℤuniq j i₁ i₂)
    have h2 := sum_filter_unique_eq_zero_or_one S false P (fun i ↦ A_ℤ i j)
      (fun i ↦ hA_ℤ01 i j) (fun i₁ i₂ ↦ hA_ℤuniq j i₁ i₂)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hmap : A_ℤ.map (Int.cast : ℤ → R) = A := by
    ext i j
    rcases hA.1 i j with h0 | h1
    · simp [A_ℤ, h0]
    · simp [A_ℤ, h1, htriv]
  rw [← hmap]
  exact isTotallyUnimodular_of_int_equitableRowBicoloring hrow

/-- **Wolsey–Nemhauser two-part row-partition total unimodularity (direct form).** Over any
commutative ring `R`, if `A : Matrix m n R` has entries in `{0, 1}` and `P : m → Bool` separates
every column's nonzero entries so each block contains at most one nonzero entry per column, then
`A` is totally unimodular. -/
theorem isTotallyUnimodular_of_rowPartition [CommRing R] (P : m → Bool) {A : Matrix m n R}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (huniq : ∀ j : n, ∀ i₁ i₂ : m, P i₁ = P i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 → i₁ = i₂) :
    A.IsTotallyUnimodular :=
  (show IsRowPartitionedBinary P A from ⟨h01, huniq⟩).isTotallyUnimodular

/-- Stacking two `{0, 1}` matrices `A₁ : Matrix m₁ n R` and `A₂ : Matrix m₂ n R` vertically yields
a totally unimodular matrix `fromRows A₁ A₂` whenever every column of `A₁` and every column of `A₂`
has at most one nonzero entry. -/
theorem isTotallyUnimodular_fromRows_of_colUnique {m₁ m₂ n R : Type*} [CommRing R]
    {A₁ : Matrix m₁ n R} {A₂ : Matrix m₂ n R}
    (h₁01 : ∀ i j, A₁ i j = 0 ∨ A₁ i j = 1)
    (h₂01 : ∀ i j, A₂ i j = 0 ∨ A₂ i j = 1)
    (h₁uniq : ∀ j : n, ∀ i₁ i₂ : m₁, A₁ i₁ j ≠ 0 → A₁ i₂ j ≠ 0 → i₁ = i₂)
    (h₂uniq : ∀ j : n, ∀ i₁ i₂ : m₂, A₂ i₁ j ≠ 0 → A₂ i₂ j ≠ 0 → i₁ = i₂) :
    (fromRows A₁ A₂).IsTotallyUnimodular := by
  let P : m₁ ⊕ m₂ → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  refine isTotallyUnimodular_of_rowPartition P ?_ ?_
  · intro i j
    cases i with
    | inl i => exact h₁01 i j
    | inr i => exact h₂01 i j
  · intro j i₁ i₂ hP h₁ h₂
    rcases i₁ with i₁ | i₁ <;> rcases i₂ with i₂ | i₂
    · exact congrArg Sum.inl (h₁uniq j i₁ i₂ h₁ h₂)
    · simp [P] at hP
    · simp [P] at hP
    · exact congrArg Sum.inr (h₂uniq j i₁ i₂ h₁ h₂)

/-- Appending any matrix `B : Matrix m' n R` whose rows have at most one nonzero entry (in
`{-1, 1}`) below a row-partitioned binary matrix `A : Matrix m n R` preserves total
unimodularity. -/
theorem isTotallyUnimodular_fromRows_of_rowPartition_and_unit {m' : Type*} [DecidableEq n]
    [CommRing R] (P : m → Bool) {A : Matrix m n R} {B : Matrix m' n R}
    (hA : IsRowPartitionedBinary P A)
    (hB : Nonempty n → ∀ i : m', ∃ j : n, ∃ s : SignType, B i = Pi.single j s.cast) :
    (fromRows A B).IsTotallyUnimodular :=
  hA.isTotallyUnimodular.fromRows_unitlike hB

end RowPartition

end Matrix

/-! ### Integral LP attainment on bounded totally unimodular polyhedra -/

namespace Optimization

section TUAttainment

open Matrix

/-- **Wolsey–Nemhauser LP integer attainment (Proposition 2.3).** For `[Finite m] [Fintype n]` and
a totally unimodular matrix `A : Matrix m n ℤ`, every linear objective `c ⬝ᵥ ·` on a nonempty
bounded half-space polyhedron `P = (A.map Int.cast).halfspacePolyhedron (b ·)` attains its minimum
at an integer extreme point of `P`. -/
theorem exists_int_isMinOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty)
    (hbdd :
      Bornology.IsBounded ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (c : n → ℝ) :
    ∃ x ∈ Set.extremePoints ℝ ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))),
      x ∈ intPoints n ∧
        IsMinOn (fun y ↦ c ⬝ᵥ y)
          ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) x := by
  obtain ⟨v, hvExt, hvMin⟩ :=
    PaperLib.LinearProgramming.exists_mem_extremePoints_isMinOn_halfspacePolyhedron hne hbdd c
  exact ⟨v, hvExt, hA.extremePoints_halfspacePolyhedron_subset_intPoints b hvExt, hvMin⟩

/-- Maximization dual of `exists_int_isMinOn_halfspacePolyhedron`: every linear objective `c ⬝ᵥ ·`
on a nonempty bounded totally unimodular polyhedron attains its maximum at an integer extreme
point. -/
theorem exists_int_isMaxOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty)
    (hbdd :
      Bornology.IsBounded ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (c : n → ℝ) :
    ∃ x ∈ Set.extremePoints ℝ ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))),
      x ∈ intPoints n ∧
        IsMaxOn (fun y ↦ c ⬝ᵥ y)
          ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) x := by
  obtain ⟨v, hvExt, hvInt, hvMin⟩ := exists_int_isMinOn_halfspacePolyhedron hA b hne hbdd (-c)
  refine ⟨v, hvExt, hvInt, fun y hy ↦ ?_⟩
  have hle : (-c) ⬝ᵥ v ≤ (-c) ⬝ᵥ y := hvMin hy
  rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
  exact hle

/-- Infimal objective equality between a nonempty bounded totally unimodular half-space polyhedron
and its integer points. -/
theorem sInf_halfspacePolyhedron_eq_intPoints {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty)
    (hbdd :
      Bornology.IsBounded ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (c : n → ℝ) :
    sInf ((fun y ↦ c ⬝ᵥ y) ''
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) =
    sInf ((fun y ↦ c ⬝ᵥ y) ''
      (((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) ∩ intPoints n)) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  obtain ⟨v, hvExt, hvInt, hvMin⟩ := exists_int_isMinOn_halfspacePolyhedron hA b hne hbdd c
  have hvP : v ∈ P := extremePoints_subset hvExt
  have hP : IsLeast ((fun y ↦ c ⬝ᵥ y) '' P) (c ⬝ᵥ v) :=
    ⟨⟨v, hvP, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hvMin hy⟩
  have hZ : IsLeast ((fun y ↦ c ⬝ᵥ y) '' (P ∩ intPoints n)) (c ⬝ᵥ v) :=
    ⟨⟨v, ⟨hvP, hvInt⟩, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hvMin hy.1⟩
  exact hP.csInf_eq.trans hZ.csInf_eq.symm

private lemma isBinaryVec_of_mem_intPoints_of_unitBox {n : Type*} {x : n → ℝ}
    (hxInt : x ∈ intPoints n) (hxBox : ∀ j : n, 0 ≤ x j ∧ x j ≤ 1) :
    IsBinaryVec x := by
  intro j
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxInt j
  have h0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ (hxBox j).1)
  have h1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ (hxBox j).2)
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hz01 with rfl | rfl
  · left; exact hz.symm.trans Int.cast_zero
  · right; exact hz.symm.trans Int.cast_one

/-- Binary LP attainment on a nonempty totally unimodular half-space polyhedron contained in
`[0, 1]^n`: every linear objective attains its minimum at a binary extreme point. -/
theorem exists_binary_isMinOn_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty)
    (hunit : (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ⊆
      Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1)
    (c : n → ℝ) :
    ∃ x ∈ Set.extremePoints ℝ ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))),
      IsBinaryVec x ∧
        IsMinOn (fun y ↦ c ⬝ᵥ y)
          ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) x := by
  have hbdd :
      Bornology.IsBounded ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) :=
    (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset hunit
  obtain ⟨v, hvExt, hvInt, hvMin⟩ := exists_int_isMinOn_halfspacePolyhedron hA b hne hbdd c
  have hvP := extremePoints_subset hvExt
  refine ⟨v, hvExt, isBinaryVec_of_mem_intPoints_of_unitBox hvInt
    (fun j ↦ hunit hvP j (Set.mem_univ j)), hvMin⟩

/-- Infimal objective equality between a nonempty totally unimodular half-space polyhedron inside
`[0, 1]^n` and its binary points. -/
theorem sInf_halfspacePolyhedron_eq_binary {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))).Nonempty)
    (hunit : (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ⊆
      Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1)
    (c : n → ℝ) :
    sInf ((fun y ↦ c ⬝ᵥ y) ''
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) =
    sInf ((fun y ↦ c ⬝ᵥ y) ''
      {y ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) |
        IsBinaryVec y}) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  obtain ⟨v, hvExt, hvBin, hvMin⟩ := exists_binary_isMinOn_halfspacePolyhedron hA b hne hunit c
  have hvP : v ∈ P := extremePoints_subset hvExt
  have hP : IsLeast ((fun y ↦ c ⬝ᵥ y) '' P) (c ⬝ᵥ v) :=
    ⟨⟨v, hvP, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hvMin hy⟩
  have hB : IsLeast ((fun y ↦ c ⬝ᵥ y) '' {y ∈ P | IsBinaryVec y}) (c ⬝ᵥ v) :=
    ⟨⟨v, ⟨hvP, hvBin⟩, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hvMin hy.1⟩
  exact hP.csInf_eq.trans hB.csInf_eq.symm

/-- Integer LP attainment for two-sided box and row-bounded systems
`{x | ℓ ≤ x ≤ u ∧ b₁ ≤ A *ᵥ x ≤ b₂}` with totally unimodular `A : Matrix m n ℤ`. -/
theorem exists_int_isMinOn_box_inter {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (ℓ u : n → ℤ) (b₁ b₂ : m → ℤ)
    (hne : {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))}.Nonempty)
    (c : n → ℝ) :
    ∃ x ∈ {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))},
      x ∈ intPoints n ∧
        IsMinOn (fun y ↦ c ⬝ᵥ y)
          {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
            (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
            A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} x := by
  classical
  let P : Set (n → ℝ) := {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
    (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
    A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))}
  let A_stack : Matrix ((m ⊕ m) ⊕ (n ⊕ n)) n ℤ :=
    fromRows (fromRows A (-A)) (fromRows (1 : Matrix n n ℤ) (-(1 : Matrix n n ℤ)))
  let b_stack : (m ⊕ m) ⊕ (n ⊕ n) → ℤ := Sum.elim (Sum.elim b₂ (-b₁)) (Sum.elim u (-ℓ))
  have hP_eq :
      {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
        (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} =
      (A_stack.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (b_stack k : ℝ)) := by
    ext x
    rw [Set.mem_ofPred_eq, mem_halfspacePolyhedron_iff, Pi.le_def]
    have hmul (k : (m ⊕ m) ⊕ (n ⊕ n)) :
        ((A_stack.map (Int.cast : ℤ → ℝ)) *ᵥ x) k =
          match k with
          | Sum.inl (Sum.inl i) => (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i
          | Sum.inl (Sum.inr i) => -(A.map (Int.cast : ℤ → ℝ) *ᵥ x) i
          | Sum.inr (Sum.inl j) => x j
          | Sum.inr (Sum.inr j) => -x j := by
      rcases k with (i | i) | (j | j)
      · rfl
      · simp [A_stack, mulVec, dotProduct]
      · simp [A_stack, mulVec, dotProduct, Matrix.one_apply, apply_ite]
      · simp [A_stack, mulVec, dotProduct, Matrix.one_apply, apply_ite]
    simp only [Pi.le_def, Sum.forall, hmul, b_stack, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Int.cast_neg, neg_le_neg_iff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩,
      fun ⟨⟨h4, h3⟩, ⟨h2, h1⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hsub : P ⊆ Set.pi Set.univ fun i : n ↦ Set.Icc (ℓ i : ℝ) (u i : ℝ) := by
    rintro x ⟨hℓ, hu, -, -⟩ i -
    exact ⟨hℓ i, hu i⟩
  have hbdd : Bornology.IsBounded P :=
    (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset hsub
  change Bornology.IsBounded
    {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} at hbdd
  rw [hP_eq] at hne hbdd ⊢
  obtain ⟨x, hxExt, hxInt, hxMin⟩ :=
    exists_int_isMinOn_halfspacePolyhedron hA.fromRows_twoSided b_stack hne hbdd c
  exact ⟨x, extremePoints_subset hxExt, hxInt, hxMin⟩

/-- Binary LP attainment for unit-box two-sided systems `{x | 0 ≤ x ≤ 1 ∧ b₁ ≤ A *ᵥ x ≤ b₂}`
with totally unimodular `A : Matrix m n ℤ`. -/
theorem exists_binary_isMinOn_unitBox_inter {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b₁ b₂ : m → ℤ)
    (hne : {x : n → ℝ | (0 : n → ℝ) ≤ x ∧ x ≤ (1 : n → ℝ) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))}.Nonempty)
    (c : n → ℝ) :
    ∃ x ∈ {x : n → ℝ | (0 : n → ℝ) ≤ x ∧ x ≤ (1 : n → ℝ) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))},
      IsBinaryVec x ∧
        IsMinOn (fun y ↦ c ⬝ᵥ y)
          {x : n → ℝ | (0 : n → ℝ) ≤ x ∧ x ≤ (1 : n → ℝ) ∧
            (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
            A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} x := by
  have h0 : (fun _ : n ↦ ((0 : ℤ) : ℝ)) = 0 := by ext; simp
  have h1 : (fun _ : n ↦ ((1 : ℤ) : ℝ)) = 1 := by ext; simp
  rw [← h0, ← h1] at hne ⊢
  obtain ⟨x, hxP, hxInt, hxMin⟩ := exists_int_isMinOn_box_inter hA 0 1 b₁ b₂ hne c
  refine ⟨x, hxP, isBinaryVec_of_mem_intPoints_of_unitBox hxInt fun j ↦ ?_, hxMin⟩
  exact ⟨by simpa using hxP.1 j, by simpa using hxP.2.1 j⟩

end TUAttainment

end Optimization

/-! ### Non-vacuity and odd-cycle separation witnesses -/

section Witnesses

namespace Matrix

/-- Incidence matrix of the complete bipartite graph `K_{2,2}`: rows `Fin 2 ⊕ Fin 2` index the
two vertex parts and columns `Fin 2 × Fin 2` index the four edges `(u, v)`. -/
def k22IncidenceMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2) ℤ :=
  of fun r e ↦
    match r with
    | Sum.inl u => if u = e.1 then 1 else 0
    | Sum.inr v => if v = e.2 then 1 else 0

lemma k22IncidenceMatrix_def :
    k22IncidenceMatrix = of fun (r : Fin 2 ⊕ Fin 2) (e : Fin 2 × Fin 2) ↦
      match r with
      | Sum.inl u => if u = e.1 then 1 else 0
      | Sum.inr v => if v = e.2 then 1 else 0 := by
  rfl

/-- `k22IncidenceMatrix` is row-partitioned binary with respect to
`Sum.elim (fun _ ↦ true) (fun _ ↦ false)`. -/
theorem isRowPartitionedBinary_k22IncidenceMatrix :
    IsRowPartitionedBinary (Sum.elim (fun _ : Fin 2 ↦ true) (fun _ : Fin 2 ↦ false))
      k22IncidenceMatrix := by
  refine ⟨fun r e ↦ ?_, fun e r₁ r₂ hP h₁ h₂ ↦ ?_⟩
  · rcases r with u | v
    · by_cases heq : u = e.1 <;> simp [k22IncidenceMatrix, heq]
    · by_cases heq : v = e.2 <;> simp [k22IncidenceMatrix, heq]
  · rcases r₁ with u₁ | v₁ <;> rcases r₂ with u₂ | v₂
    · simp only [k22IncidenceMatrix, of_apply, ne_eq] at h₁ h₂
      have hu₁ : u₁ = e.1 := by by_contra h; simp [h] at h₁
      have hu₂ : u₂ = e.1 := by by_contra h; simp [h] at h₂
      rw [hu₁, hu₂]
    · simp at hP
    · simp at hP
    · simp only [k22IncidenceMatrix, of_apply, ne_eq] at h₁ h₂
      have hv₁ : v₁ = e.2 := by by_contra h; simp [h] at h₁
      have hv₂ : v₂ = e.2 := by by_contra h; simp [h] at h₂
      rw [hv₁, hv₂]

/-- Positive witness: `k22IncidenceMatrix` is totally unimodular. -/
theorem isTotallyUnimodular_k22IncidenceMatrix :
    k22IncidenceMatrix.IsTotallyUnimodular :=
  isRowPartitionedBinary_k22IncidenceMatrix.isTotallyUnimodular

/-- Negative witness: the `3 × 3` cyclic triangle incidence matrix `cyclicOnesFin3` admits no
row bipartition separating all columns, because any `Bool`-coloring assigns two of the three rows
to the same part and those two rows share a column with entry `1`. -/
theorem not_isRowPartitionedBinary_cyclicOnesFin3 (P : Fin 3 → Bool) :
    ¬ IsRowPartitionedBinary P cyclicOnesFin3 := by
  intro hP
  rcases h0 : P 0 with _ | _ <;> rcases h1 : P 1 with _ | _ <;> rcases h2 : P 2 with _ | _
  all_goals
    first
    | exact absurd (hP.2 0 0 2 (h0.trans h2.symm) (by decide) (by decide)) (by decide)
    | exact absurd (hP.2 1 0 1 (h0.trans h1.symm) (by decide) (by decide)) (by decide)
    | exact absurd (hP.2 2 1 2 (h1.trans h2.symm) (by decide) (by decide)) (by decide)

end Matrix

namespace Optimization

open scoped Matrix

/-- Fractional odd-cycle polytope `{x ∈ [0, 1]^3 | cyclicOnesFin3 *ᵥ x ≤ 1}` in `Fin 3 → ℝ`. -/
def oddCycleFracPolytope : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | (0 : Fin 3 → ℝ) ≤ x ∧ x ≤ (1 : Fin 3 → ℝ) ∧
    Matrix.cyclicOnesFin3.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (1 : Fin 3 → ℝ)}

lemma oddCycleFracPolytope_def :
    oddCycleFracPolytope =
      {x : Fin 3 → ℝ | (0 : Fin 3 → ℝ) ≤ x ∧ x ≤ (1 : Fin 3 → ℝ) ∧
        Matrix.cyclicOnesFin3.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (1 : Fin 3 → ℝ)} := by
  rfl

/-- Positive LP witness on `K_{2,2}`: minimizing `-(∑ e, x e)` over fractional `K_{2,2}` matchings
attains an integral binary matching. -/
theorem exists_binary_isMinOn_k22_matching :
    ∃ x ∈ {x : Fin 2 × Fin 2 → ℝ | (0 : Fin 2 × Fin 2 → ℝ) ≤ x ∧ x ≤ (1 : Fin 2 × Fin 2 → ℝ) ∧
      (0 : Fin 2 ⊕ Fin 2 → ℝ) ≤ Matrix.k22IncidenceMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      Matrix.k22IncidenceMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (1 : Fin 2 ⊕ Fin 2 → ℝ)},
      IsBinaryVec x ∧
        IsMinOn (fun y ↦ (fun _ ↦ (-1 : ℝ)) ⬝ᵥ y)
          {x : Fin 2 × Fin 2 → ℝ | (0 : Fin 2 × Fin 2 → ℝ) ≤ x ∧ x ≤ (1 : Fin 2 × Fin 2 → ℝ) ∧
            (0 : Fin 2 ⊕ Fin 2 → ℝ) ≤ Matrix.k22IncidenceMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
            Matrix.k22IncidenceMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (1 : Fin 2 ⊕ Fin 2 → ℝ)}
          x := by
  have h0 : (fun _ : Fin 2 ⊕ Fin 2 ↦ ((0 : ℤ) : ℝ)) = 0 := by ext; simp
  have h1 : (fun _ : Fin 2 ⊕ Fin 2 ↦ ((1 : ℤ) : ℝ)) = 1 := by ext; simp
  rw [← h0, ← h1]
  refine exists_binary_isMinOn_unitBox_inter Matrix.isTotallyUnimodular_k22IncidenceMatrix 0 1
    ⟨0, le_rfl, fun _ ↦ zero_le_one, ?_, ?_⟩ (fun _ ↦ -1)
  · intro r; simp
  · intro r; simp

/-- Negative LP sharpness witness on `Fin 3 → ℝ`: `(1/2, 1/2, 1/2)` lies in `oddCycleFracPolytope`
with objective value `-3/2` for `(-1, -1, -1) ⬝ᵥ x`, strictly below `-1 ≤ (-1, -1, -1) ⬝ᵥ z` for
every integer vector `z ∈ oddCycleFracPolytope ∩ intPoints (Fin 3)`. -/
theorem oddCycleFracPolytope_lp_lt_int :
    ∃ x ∈ oddCycleFracPolytope,
      ∀ z ∈ oddCycleFracPolytope ∩ intPoints (Fin 3),
        (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ x < (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ z := by
  let x₀ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ oddCycleFracPolytope := by
    rw [oddCycleFracPolytope_def]
    refine ⟨fun _ ↦ by norm_num [x₀], fun _ ↦ by norm_num [x₀], fun i ↦ ?_⟩
    fin_cases i <;>
      simp [x₀, Matrix.mulVec, dotProduct, Matrix.cyclicOnesFin3_def, Fin.sum_univ_three] <;>
      norm_num
  refine ⟨x₀, hx₀, fun z ⟨hzP, hzInt⟩ ↦ ?_⟩
  rw [oddCycleFracPolytope_def] at hzP
  obtain ⟨n, hn⟩ := mem_intPoints_iff.mp hzInt 0
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hzInt 1
  obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hzInt 2
  have h01 (u : ℤ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu : (u : ℝ) = a) :
      u = 0 ∨ u = 1 := by
    have hlo : 0 ≤ u := by exact_mod_cast (hu.symm ▸ ha0)
    have hhi : u ≤ 1 := by exact_mod_cast (hu.symm ▸ ha1)
    omega
  have hn01 := h01 n (z 0) (hzP.1 0) (hzP.2.1 0) hn
  have hm01 := h01 m (z 1) (hzP.1 1) (hzP.2.1 1) hm
  have hk01 := h01 k (z 2) (hzP.1 2) (hzP.2.1 2) hk
  have hr0 : z 0 + z 1 ≤ 1 := by
    have h := hzP.2.2 0
    simpa [Matrix.mulVec, dotProduct, Matrix.cyclicOnesFin3_def, Fin.sum_univ_three] using h
  have hr1 : z 1 + z 2 ≤ 1 := by
    have h := hzP.2.2 1
    simpa [Matrix.mulVec, dotProduct, Matrix.cyclicOnesFin3_def, Fin.sum_univ_three] using h
  have hr2 : z 0 + z 2 ≤ 1 := by
    have h := hzP.2.2 2
    simpa [Matrix.mulVec, dotProduct, Matrix.cyclicOnesFin3_def, Fin.sum_univ_three] using h
  have hsum_le : z 0 + z 1 + z 2 ≤ 1 := by
    rw [← hn, ← hm] at hr0
    rw [← hm, ← hk] at hr1
    rw [← hn, ← hk] at hr2
    rw [← hn, ← hm, ← hk]
    have h0' : n + m ≤ 1 := by exact_mod_cast hr0
    have h1' : m + k ≤ 1 := by exact_mod_cast hr1
    have h2' : n + k ≤ 1 := by exact_mod_cast hr2
    have hsum_int : n + m + k ≤ 1 := by omega
    exact_mod_cast hsum_int
  have hxval : (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ x₀ = -3 / 2 := by
    simp [x₀, dotProduct]
    norm_num
  have hzval : (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ z = -(z 0 + z 1 + z 2) := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hxval, hzval]
  linarith

end Optimization

namespace Matrix

/-- Combined positive and negative separation witness: `k22IncidenceMatrix` admits a row
bipartition and is totally unimodular, whereas `cyclicOnesFin3` admits no row bipartition, is not
totally unimodular, and admits a strictly fractional LP optimum on `oddCycleFracPolytope`. -/
theorem exists_nontrivial_rowPartition_tu_separation :
    (IsRowPartitionedBinary (Sum.elim (fun _ : Fin 2 ↦ true) (fun _ : Fin 2 ↦ false))
        k22IncidenceMatrix ∧
      k22IncidenceMatrix.IsTotallyUnimodular) ∧
    (∀ P : Fin 3 → Bool, ¬ IsRowPartitionedBinary P cyclicOnesFin3) ∧
      ¬ cyclicOnesFin3.IsTotallyUnimodular ∧
      (∃ x ∈ Optimization.oddCycleFracPolytope,
        ∀ z ∈ Optimization.oddCycleFracPolytope ∩ intPoints (Fin 3),
          (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ x < (fun _ : Fin 3 ↦ (-1 : ℝ)) ⬝ᵥ z) :=
  ⟨⟨isRowPartitionedBinary_k22IncidenceMatrix, isTotallyUnimodular_k22IncidenceMatrix⟩,
    not_isRowPartitionedBinary_cyclicOnesFin3,
    not_isTotallyUnimodular_cyclicOnesFin3,
    Optimization.oddCycleFracPolytope_lp_lt_int⟩

end Matrix

end Witnesses
