/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

/-!
# Adjacency Characteristic Polynomials and Spectra of Balanced Trees

Formalizes the Rojo–Soto (2005) characteristic polynomial factorization and distinct real
eigenvalue characterization for finite balanced trees `(G, hG, o)` of height `l` and branching
vector `c : Fin l → ℕ+`, on top of `PaperLib.Combinatorics.SimpleGraph.RootedTree` and
`PaperLib.Combinatorics.SimpleGraph.Spectrum`.

## Main declarations

- **Binary level-incidence matrices (`Matrix`)**: `Matrix.levelIncidence`,
  `Matrix.levelIncidence_def`, `Matrix.levelIncidence_apply`, `Matrix.levelIncidence_self`,
  `Matrix.map_levelIncidence`, `Matrix.levelIncidence_mul_eq_ite`,
  `Matrix.transpose_mul_self_levelIncidence`.
- **Level data & polynomials (`SimpleGraph`)**: `SimpleGraph.levelCard*`,
  `SimpleGraph.shiftedLevelCard*`, `SimpleGraph.balancedTreeExp*`,
  `SimpleGraph.balancedTreeActiveLevels*`, `SimpleGraph.balancedTreePoly*`,
  `SimpleGraph.map_balancedTreePoly`, `SimpleGraph.monic_balancedTreePoly`,
  `SimpleGraph.natDegree_balancedTreePoly`, `SimpleGraph.balancedTreePoly_ne_zero`.
- **Canonical balanced trees (`SimpleGraph`)**: `SimpleGraph.BalancedTreeVertex*`,
  `SimpleGraph.balancedTreeVertexEquivSigma`, `SimpleGraph.card_balancedTreeVertex*`,
  `SimpleGraph.balancedTreeRoot*`, `SimpleGraph.balancedTree`, `SimpleGraph.balancedTree_adj*`,
  `SimpleGraph.balancedTree_isTree`, `SimpleGraph.vertexLength_balancedTreeRoot`,
  `SimpleGraph.childrenFinset_balancedTreeRoot`, `SimpleGraph.IsTree.IsBalancedTree*`,
  `SimpleGraph.IsTree.isBalancedTree_iff_degree`, `SimpleGraph.Iso.isBalancedTree_iff`,
  `SimpleGraph.IsTree.IsBalancedTree.nonempty_iso_balancedTree`.
- **Rojo–Soto factorization, spectrum & witnesses (`SimpleGraph`)**:
  `SimpleGraph.charpoly_adjMatrix_balancedTree*`,
  `SimpleGraph.charpoly_adjMatrix_of_isBalancedTree*`,
  `SimpleGraph.signedAdjCharpoly_of_isBalancedTree`,
  `SimpleGraph.mem_range_adjEigenvalues_iff_of_isBalancedTree`,
  `SimpleGraph.range_adjEigenvalues_of_isBalancedTree`, and concrete witnesses
  (`SimpleGraph.charpoly_adjMatrix_balancedTree_one_three`,
  `SimpleGraph.charpoly_adjMatrix_balancedTree_two_three_one`,
  `SimpleGraph.not_isBalancedTree_pathGraph_four_one`).

## References

* Ivan Damnjanović, Slobodan Filipovski, Dragan Stevanović, *Spectral properties of balanced
  trees and dendrimers*, arXiv:2210.08337 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### 1. Binary Level-Incidence Matrices -/

namespace Matrix

section LevelIncidence

/-- Binary `α × β` level-incidence matrix over `R` placing `1` at `(i, j)` when
`⌊i · β / α⌋ = j` and `0` otherwise. When `α = c · β` (`β > 0`), this matches the parent-child
incidence map `⌊i / c⌋ = j`. -/
def levelIncidence (α β : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin α) (Fin β) R :=
  Matrix.of fun i j ↦ if (i.val * β) / α = j.val then 1 else 0

/-- Definitional expansion of `Matrix.levelIncidence`. -/
theorem levelIncidence_def (α β : ℕ) (R : Type*) [Zero R] [One R] :
    levelIncidence α β R = Matrix.of fun i j ↦ if (i.val * β) / α = j.val then 1 else 0 := rfl

/-- Entrywise formula for `Matrix.levelIncidence`. -/
@[simp, grind =]
theorem levelIncidence_apply (α β : ℕ) (R : Type*) [Zero R] [One R] (i : Fin α) (j : Fin β) :
    levelIncidence α β R i j = if (i.val * β) / α = j.val then 1 else 0 := rfl

/-- When `α = β`, `Matrix.levelIncidence β β R` is the identity matrix. -/
@[simp]
theorem levelIncidence_self (β : ℕ) (R : Type*) [Zero R] [One R] :
    levelIncidence β β R = 1 := by
  ext i j; rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact Fin.elim0 i
  · simp [levelIncidence_apply, Nat.mul_div_cancel _ hβ, Matrix.one_apply, Fin.ext_iff]

/-- Mapping `Matrix.levelIncidence α β R` entrywise along a ring homomorphism `f : R →+* S`
yields `Matrix.levelIncidence α β S`. -/
@[simp]
theorem map_levelIncidence (α β : ℕ) {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) : (levelIncidence α β R).map f = levelIncidence α β S := by
  ext i j; by_cases h : (i.val * β) / α = j.val <;> simp [levelIncidence_apply, h]

/-- When `α = c * β` with `0 < β`, `levelIncidence (c * β) β R i j` equals `1` iff
`i.val / c = j.val`. -/
theorem levelIncidence_mul_eq_ite {c β : ℕ} (R : Type*) [Zero R] [One R] (hβ : 0 < β)
    (i : Fin (c * β)) (j : Fin β) :
    levelIncidence (c * β) β R i j = if i.val / c = j.val then 1 else 0 := by
  rw [levelIncidence_apply, Nat.mul_div_mul_right i.val c hβ]

/-- Orthogonality of `Matrix.levelIncidence α β R`: whenever `0 < β` and `β ∣ α`,
`Bᵀ * B = ((α / β : ℕ) : R) • 1`. -/
theorem transpose_mul_self_levelIncidence {α β : ℕ} (R : Type*) [Semiring R] (hβ : 0 < β)
    (hdvd : β ∣ α) :
    (levelIncidence α β R)ᵀ * levelIncidence α β R =
      ((α / β : ℕ) : R) • (1 : Matrix (Fin β) (Fin β) R) := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left c hβ, mul_comm β c]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, levelIncidence_mul_eq_ite R hβ,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_one]
    have hdiag :
        (∑ x : Fin (c * β), (if x.val / c = j₁.val then (1 : R) else 0) *
            (if x.val / c = j₁.val then (1 : R) else 0)) =
          ∑ x : Fin (c * β), if x.val / c = j₁.val then (1 : R) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    have hsum : (∑ i : Fin (c * β), if i.val / c = j₁.val then (1 : R) else 0) =
        (((Finset.univ.filter fun i : Fin (c * β) ↦ i.val / c = j₁.val).card : ℕ) : R) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag, hsum]; congr 1
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [Finset.eq_empty_of_isEmpty]
    · suffices hbij : (Finset.univ : Finset (Fin c)).card =
          (Finset.univ.filter fun i : Fin (c * β) ↦ i.val / c = j₁.val).card by
        simpa only [Finset.card_fin] using hbij.symm
      refine Finset.card_bij (fun r _ ↦ Fin.cast (mul_comm β c) (finProdFinEquiv (j₁, r)))
        (fun r _ ↦ by
          dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
          rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt r.isLt, zero_add])
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by
          have hval := congrArg Fin.val h
          dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at hval
          simp only [Fin.val_cast] at hval; omega))
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i.val % c, Nat.mod_lt _ hc⟩, Finset.mem_univ _, Fin.ext ?_⟩
          dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]; simp only [Fin.val_cast]
          have hdiv : i.val / c = j₁.val := hi
          have hdm := Nat.mod_add_div i.val c; rw [hdiv] at hdm; omega)
  · simp only [hj, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact False.elim (hj (Fin.ext (h1.symm.trans h2)))
      all_goals simp

end LevelIncidence

end Matrix

/-! ### 2. Level Cardinalities, Exponents, Active Levels, and Recurrence Polynomials -/

namespace SimpleGraph

section BalancedTreeData

/-- Number of vertices at depth `k` in a balanced tree of height `l` with branching vector
`c : Fin l → ℕ+`, returning `1` at `k = 0`, `levelCard l c j * c j` for `k = j + 1` with `j < l`,
and `0` for `k > l`. -/
def levelCard (l : ℕ) (c : Fin l → ℕ+) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if h : j < l then levelCard l c j * (c ⟨j, h⟩ : ℕ) else 0

/-- Definitional expansion of `SimpleGraph.levelCard`. -/
theorem levelCard_def (l : ℕ) (c : Fin l → ℕ+) (k : ℕ) :
    levelCard l c k = match k with
      | 0 => 1 | j + 1 => if h : j < l then levelCard l c j * (c ⟨j, h⟩ : ℕ) else 0 := by
  cases k <;> rfl

/-- At level `0`, a balanced tree has a unique vertex (the root). -/
@[simp]
theorem levelCard_zero (l : ℕ) (c : Fin l → ℕ+) : levelCard l c 0 = 1 := rfl

/-- Successor recurrence for `SimpleGraph.levelCard` below height `l`. -/
theorem levelCard_succ_of_lt {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (h : j < l) :
    levelCard l c (j + 1) = levelCard l c j * (c ⟨j, h⟩ : ℕ) := dite_eq_left h

private lemma div_lt_levelCard {l : ℕ} {c : Fin l → ℕ+} {k : ℕ} (hk : k < l)
    {n : ℕ} (hn : n < levelCard l c (k + 1)) :
    n / (c ⟨k, hk⟩ : ℕ) < levelCard l c k := by
  rw [levelCard_succ_of_lt hk] at hn; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Above height `l`, `SimpleGraph.levelCard` vanishes. -/
theorem levelCard_succ_of_le {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (h : l ≤ j) :
    levelCard l c (j + 1) = 0 := dite_eq_right (Nat.not_lt_of_ge h)

/-- Every active level `j ≤ l` of a balanced tree has strictly positive vertex count. -/
theorem levelCard_pos {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : j ≤ l) : 0 < levelCard l c j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [levelCard_succ_of_lt (Nat.lt_of_succ_le hj)]
    exact Nat.mul_pos (ih (Nat.le_of_succ_le hj)) (c ⟨k, Nat.lt_of_succ_le hj⟩).pos

/-- Level cardinalities are nondecreasing up to the tree height `l`. -/
theorem levelCard_mono {l : ℕ} {c : Fin l → ℕ+} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l) :
    levelCard l c i ≤ levelCard l c j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hm_lt : m < l := Nat.lt_of_succ_le hj
    rw [levelCard_succ_of_lt hm_lt]
    exact (ih (Nat.le_of_succ_le hj)).trans (Nat.le_mul_of_pos_right _ (c ⟨m, hm_lt⟩).pos)

/-- Level cardinalities divide one another up to the tree height `l`. -/
theorem levelCard_dvd_levelCard {l : ℕ} {c : Fin l → ℕ+} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l) :
    levelCard l c i ∣ levelCard l c j := by
  induction hij with
  | refl => exact dvd_rfl
  | @step m _ ih =>
    rw [levelCard_succ_of_lt (Nat.lt_of_succ_le hj)]
    exact dvd_mul_of_dvd_left (ih (Nat.le_of_succ_le hj)) _

/-- Shifted level cardinality `n_{k-1}`, defined as `0` at `k = 0` and `levelCard l c k` at
`k + 1`. -/
def shiftedLevelCard (l : ℕ) (c : Fin l → ℕ+) : ℕ → ℕ | 0 => 0 | k + 1 => levelCard l c k

/-- Definitional expansion of `SimpleGraph.shiftedLevelCard`. -/
theorem shiftedLevelCard_def (l : ℕ) (c : Fin l → ℕ+) (k : ℕ) :
    shiftedLevelCard l c k = match k with | 0 => 0 | k' + 1 => levelCard l c k' := by
  cases k <;> rfl

@[simp]
theorem shiftedLevelCard_zero (l : ℕ) (c : Fin l → ℕ+) : shiftedLevelCard l c 0 = 0 := rfl

@[simp]
theorem shiftedLevelCard_succ (l : ℕ) (c : Fin l → ℕ+) (k : ℕ) :
    shiftedLevelCard l c (k + 1) = levelCard l c k := rfl

/-- Multiplicity exponent `n_{l + 1 - j} - n_{l - j}` of the polynomial factor `Q_j` in the
Rojo–Soto characteristic polynomial factorization of a balanced tree. -/
def balancedTreeExp (l : ℕ) (c : Fin l → ℕ+) (j : ℕ) : ℕ :=
  shiftedLevelCard l c (l + 2 - j) - shiftedLevelCard l c (l + 1 - j)

/-- Definitional expansion of `SimpleGraph.balancedTreeExp`. -/
theorem balancedTreeExp_def (l : ℕ) (c : Fin l → ℕ+) (j : ℕ) :
    balancedTreeExp l c j =
      shiftedLevelCard l c (l + 2 - j) - shiftedLevelCard l c (l + 1 - j) := rfl

/-- The top polynomial factor `Q_{l + 1}` always appears with exponent `1`. -/
@[simp]
theorem balancedTreeExp_succ_self (l : ℕ) (c : Fin l → ℕ+) :
    balancedTreeExp l c (l + 1) = 1 := by
  simp [balancedTreeExp_def, show l + 2 - (l + 1) = 1 by omega]

/-- At `j = 0`, `SimpleGraph.balancedTreeExp l c 0` vanishes. -/
@[simp]
theorem balancedTreeExp_zero (l : ℕ) (c : Fin l → ℕ+) : balancedTreeExp l c 0 = 0 := by
  simp [balancedTreeExp_def, levelCard_succ_of_le (le_refl l)]

/-- For `j > l + 1`, `SimpleGraph.balancedTreeExp l c j` vanishes. -/
theorem balancedTreeExp_of_succ_lt {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : l + 1 < j) :
    balancedTreeExp l c j = 0 := by
  simp [balancedTreeExp_def, show l + 2 - j = 0 by omega, show l + 1 - j = 0 by omega]

/-- For `j ≤ l`, `balancedTreeExp l c j` simplifies to `levelCard l c (l + 1 - j) -
levelCard l c (l - j)`. -/
theorem balancedTreeExp_of_le {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj : j ≤ l) :
    balancedTreeExp l c j = levelCard l c (l + 1 - j) - levelCard l c (l - j) := by
  rw [balancedTreeExp_def, show l + 2 - j = (l + 1 - j) + 1 by omega,
    show l + 1 - j = (l - j) + 1 by omega, shiftedLevelCard_succ, shiftedLevelCard_succ]

/-- Product formula for `balancedTreeExp l c j` on `1 ≤ j ≤ l`:
`n_{l - j} * (c_{l - j} - 1)`. -/
theorem balancedTreeExp_eq_mul {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    balancedTreeExp l c j = levelCard l c (l - j) * ((c ⟨l - j, by omega⟩ : ℕ) - 1) := by
  rw [balancedTreeExp_of_le hjl, show l + 1 - j = (l - j) + 1 by omega,
    levelCard_succ_of_lt (by omega), Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Positivity characterization of `SimpleGraph.balancedTreeExp l c j`: positive precisely at
`j = l + 1` or at `1 ≤ j ≤ l` with branching factor `(c ⟨l - j, _⟩ : ℕ) ≠ 1`. -/
theorem balancedTreeExp_pos_iff {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} :
    0 < balancedTreeExp l c j ↔
      j = l + 1 ∨ ∃ _ : 1 ≤ j ∧ j ≤ l, (c ⟨l - j, by omega⟩ : ℕ) ≠ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rcases lt_trichotomy j (l + 1) with hlt | rfl | hgt
    · have hjl : j ≤ l := by omega
      have hidx : l - j < l := by omega
      rw [balancedTreeExp_eq_mul hj1 hjl]
      have hpos : 0 < levelCard l c (l - j) := levelCard_pos (by omega)
      have hcpos : 0 < (c ⟨l - j, hidx⟩ : ℕ) := (c ⟨l - j, hidx⟩).pos
      exact ⟨fun h ↦ Or.inr ⟨⟨hj1, hjl⟩, by have := Nat.pos_of_mul_pos_left h; omega⟩,
        fun h ↦ by rcases h with rfl | ⟨_, hne⟩ <;> [omega; exact Nat.mul_pos hpos (by omega)]⟩
    · simp
    · simp only [balancedTreeExp_of_succ_lt hgt, lt_self_iff_false, false_iff]
      rintro (rfl | ⟨⟨_, hjl⟩, _⟩) <;> omega

/-- Set of active polynomial indices `j ∈ {1, …, l + 1}` with strictly positive exponent
`0 < balancedTreeExp l c j`. -/
def balancedTreeActiveLevels (l : ℕ) (c : Fin l → ℕ+) : Finset ℕ :=
  (Finset.Icc 1 (l + 1)).filter fun j ↦ 0 < balancedTreeExp l c j

/-- Definitional expansion of `SimpleGraph.balancedTreeActiveLevels`. -/
theorem balancedTreeActiveLevels_def (l : ℕ) (c : Fin l → ℕ+) :
    balancedTreeActiveLevels l c =
      (Finset.Icc 1 (l + 1)).filter fun j ↦ 0 < balancedTreeExp l c j := rfl

/-- Membership characterization of `SimpleGraph.balancedTreeActiveLevels`. -/
@[simp, grind =]
theorem mem_balancedTreeActiveLevels_iff {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} :
    j ∈ balancedTreeActiveLevels l c ↔ 1 ≤ j ∧ j ≤ l + 1 ∧ 0 < balancedTreeExp l c j := by
  simp [balancedTreeActiveLevels_def, and_assoc]

/-- The top index `l + 1` always lies in `SimpleGraph.balancedTreeActiveLevels l c`. -/
theorem succ_mem_balancedTreeActiveLevels (l : ℕ) (c : Fin l → ℕ+) :
    l + 1 ∈ balancedTreeActiveLevels l c := by simp

/-- For `1 ≤ j ≤ l`, `j` lies in `SimpleGraph.balancedTreeActiveLevels l c` iff the branching
factor at level `l - j` is not `1`. -/
theorem mem_balancedTreeActiveLevels_iff_ne_one {l : ℕ} {c : Fin l → ℕ+} {j : ℕ}
    (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    j ∈ balancedTreeActiveLevels l c ↔ (c ⟨l - j, by omega⟩ : ℕ) ≠ 1 := by
  rw [mem_balancedTreeActiveLevels_iff, balancedTreeExp_pos_iff]
  exact ⟨by rintro ⟨_, _, rfl | ⟨_, hne⟩⟩ <;> [omega; exact hne],
    fun hne ↦ ⟨hj1, by omega, Or.inr ⟨⟨hj1, hjl⟩, hne⟩⟩⟩

/-- The Rojo–Soto recurrence polynomials `Q_j(X)` over a commutative ring `R`, defined by
`Q_0 = 1`, `Q_1 = X`, and `Q_{j + 2} = X · Q_{j + 1} - c_{l - 1 - j} · Q_j` for `j < l` (and `0`
for `j ≥ l`). -/
noncomputable def balancedTreePoly (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+) :
    ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X
  | j + 2 =>
    if h : j < l then
      Polynomial.X * balancedTreePoly R l c (j + 1) -
        Polynomial.C ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R) * balancedTreePoly R l c j
    else 0

/-- Base case `Q_0 = 1` of `SimpleGraph.balancedTreePoly`. -/
@[simp]
theorem balancedTreePoly_zero (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+) :
    balancedTreePoly R l c 0 = 1 := rfl

/-- Base case `Q_1 = X` of `SimpleGraph.balancedTreePoly`. -/
@[simp]
theorem balancedTreePoly_one (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+) :
    balancedTreePoly R l c 1 = Polynomial.X := rfl

/-- Three-term recurrence for `SimpleGraph.balancedTreePoly R l c (j + 2)` when `j < l`. -/
theorem balancedTreePoly_add_two (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+)
    {j : ℕ} (h : j < l) :
    balancedTreePoly R l c (j + 2) =
      Polynomial.X * balancedTreePoly R l c (j + 1) -
        Polynomial.C ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R) * balancedTreePoly R l c j :=
  dite_eq_left h

/-- Above index `l + 1`, `SimpleGraph.balancedTreePoly` vanishes. -/
theorem balancedTreePoly_add_two_of_le (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+)
    {j : ℕ} (h : l ≤ j) :
    balancedTreePoly R l c (j + 2) = 0 :=
  dite_eq_right (Nat.not_lt_of_ge h)

/-- Base-change compatibility of `SimpleGraph.balancedTreePoly` along any ring homomorphism
`f : R →+* S`. -/
@[simp]
theorem map_balancedTreePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (c : Fin l → ℕ+) (k : ℕ) :
    (balancedTreePoly R l c k).map f = balancedTreePoly S l c k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      by_cases hjl : j < l
      · rw [balancedTreePoly_add_two R l c hjl, balancedTreePoly_add_two S l c hjl,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.map_C, map_natCast, ih (j + 1) (by omega), ih j (by omega)]
      · have hle : l ≤ j := Nat.le_of_not_lt hjl
        rw [balancedTreePoly_add_two_of_le R l c hle, balancedTreePoly_add_two_of_le S l c hle,
          Polynomial.map_zero]

private lemma monic_and_natDegree_balancedTreePoly (R : Type*) [CommRing R] (l : ℕ)
    (c : Fin l → ℕ+) :
    ∀ k ≤ l + 1, (balancedTreePoly R l c k).Monic ∧
      (∀ [Nontrivial R], (balancedTreePoly R l c k).natDegree = k) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨Polynomial.monic_one, fun {_} ↦ Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X, fun {_} ↦ Polynomial.natDegree_X⟩
    | j + 2 =>
      have hj : j < l := by omega
      obtain ⟨h1m, h1d⟩ := ih (j + 1) (by omega) (by omega)
      obtain ⟨_, h0d⟩ := ih j (by omega) (by omega)
      rw [balancedTreePoly_add_two R l c hj]
      have hdeg [Nontrivial R] :
          (Polynomial.C ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R) *
            balancedTreePoly R l c j).natDegree <
            (Polynomial.X * balancedTreePoly R l c (j + 1)).natDegree := by
        rw [Polynomial.natDegree_X_mul h1m.ne_zero, h1d]
        have := (Polynomial.natDegree_C_mul_le ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R)
          (balancedTreePoly R l c j)).trans h0d.le
        omega
      constructor
      · rcases subsingleton_or_nontrivial R with _ | hnt
        · exact Polynomial.monic_of_subsingleton _
        · exact (Polynomial.monic_X.mul h1m).sub_of_left (Polynomial.degree_lt_degree (@hdeg hnt))
      · intro _
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg,
          Polynomial.natDegree_X_mul h1m.ne_zero, h1d]

/-- For every `k ≤ l + 1`, `balancedTreePoly R l c k` is monic. -/
theorem monic_balancedTreePoly (R : Type*) [CommRing R] (l : ℕ) (c : Fin l → ℕ+)
    {k : ℕ} (hk : k ≤ l + 1) : (balancedTreePoly R l c k).Monic :=
  (monic_and_natDegree_balancedTreePoly R l c k hk).1

/-- Over any nontrivial commutative ring `R`, `balancedTreePoly R l c k` has exact degree `k`
for all `k ≤ l + 1`. -/
theorem natDegree_balancedTreePoly (R : Type*) [CommRing R] [Nontrivial R] (l : ℕ)
    (c : Fin l → ℕ+) {k : ℕ} (hk : k ≤ l + 1) : (balancedTreePoly R l c k).natDegree = k :=
  (monic_and_natDegree_balancedTreePoly R l c k hk).2

/-- Over any nontrivial commutative ring `R`, `balancedTreePoly R l c k` is nonzero for all
`k ≤ l + 1`. -/
theorem balancedTreePoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (l : ℕ)
    (c : Fin l → ℕ+) {k : ℕ} (hk : k ≤ l + 1) : balancedTreePoly R l c k ≠ 0 :=
  (monic_balancedTreePoly R l c hk).ne_zero

end BalancedTreeData

/-! ### 3. Canonical Balanced Trees and Rooted Classification -/

section CanonicalBalancedTree

/-- Canonical vertex type of the balanced tree of height `l` and branching vector
`c : Fin l → ℕ+`: pairs consisting of a depth `level : Fin (l + 1)` and an intra-level index
`idx : Fin (levelCard l c level.val)`. -/
structure BalancedTreeVertex (l : ℕ) (c : Fin l → ℕ+) where
  /-- Depth of the vertex from the root (`0 ≤ level ≤ l`). -/
  level : Fin (l + 1)
  /-- Index of the vertex within its level (`0 ≤ idx < levelCard l c level`). -/
  idx : Fin (levelCard l c level.val)

/-- Extensionality characterization of `SimpleGraph.BalancedTreeVertex` in terms of `level` and
`idx.val`. -/
theorem BalancedTreeVertex.ext_iff_val {l : ℕ} {c : Fin l → ℕ+}
    {u v : BalancedTreeVertex l c} :
    u = v ↔ u.level = v.level ∧ u.idx.val = v.idx.val := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases u with ⟨lu, iu⟩; rcases v with ⟨lv, iv⟩; rintro ⟨hl, hi⟩
    dsimp only at hl hi; subst hl; exact congrArg (BalancedTreeVertex.mk lu) (Fin.ext hi)

instance instDecidableEqBalancedTreeVertex (l : ℕ) (c : Fin l → ℕ+) :
    DecidableEq (BalancedTreeVertex l c) := fun u v ↦
  decidable_of_iff (u.level = v.level ∧ u.idx.val = v.idx.val) BalancedTreeVertex.ext_iff_val.symm

/-- Equivalence between `SimpleGraph.BalancedTreeVertex l c` and the dependent sum
`Σ k : Fin (l + 1), Fin (levelCard l c k.val)`. -/
def balancedTreeVertexEquivSigma (l : ℕ) (c : Fin l → ℕ+) :
    BalancedTreeVertex l c ≃ Σ k : Fin (l + 1), Fin (levelCard l c k.val) where
  toFun v := ⟨v.level, v.idx⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBalancedTreeVertex (l : ℕ) (c : Fin l → ℕ+) :
    Fintype (BalancedTreeVertex l c) :=
  Fintype.ofEquiv _ (balancedTreeVertexEquivSigma l c).symm

/-- Total number of vertices in the canonical balanced tree of height `l` and branching vector
`c`. -/
theorem card_balancedTreeVertex (l : ℕ) (c : Fin l → ℕ+) :
    Fintype.card (BalancedTreeVertex l c) = ∑ k : Fin (l + 1), levelCard l c k.val := by
  rw [Fintype.card_congr (balancedTreeVertexEquivSigma l c), Fintype.card_sigma]; simp

/-- Range-sum form of `SimpleGraph.card_balancedTreeVertex`. -/
theorem card_balancedTreeVertex_eq_sum_range (l : ℕ) (c : Fin l → ℕ+) :
    Fintype.card (BalancedTreeVertex l c) = ∑ k ∈ Finset.range (l + 1), levelCard l c k := by
  rw [card_balancedTreeVertex, Fin.sum_univ_eq_sum_range]

/-- Canonical root vertex at level `0` and index `0` in `SimpleGraph.BalancedTreeVertex l c`. -/
def balancedTreeRoot (l : ℕ) (c : Fin l → ℕ+) : BalancedTreeVertex l c := ⟨0, ⟨0, by simp⟩⟩

@[simp]
theorem balancedTreeRoot_level (l : ℕ) (c : Fin l → ℕ+) : (balancedTreeRoot l c).level = 0 := rfl

@[simp]
theorem balancedTreeRoot_idx_val (l : ℕ) (c : Fin l → ℕ+) :
    (balancedTreeRoot l c).idx.val = 0 := rfl

instance instInhabitedBalancedTreeVertex (l : ℕ) (c : Fin l → ℕ+) :
    Inhabited (BalancedTreeVertex l c) := ⟨balancedTreeRoot l c⟩

/-- The canonical balanced tree of height `l` with branching vector `c : Fin l → ℕ+` on
`SimpleGraph.BalancedTreeVertex l c`. -/
def balancedTree (l : ℕ) (c : Fin l → ℕ+) : SimpleGraph (BalancedTreeVertex l c) where
  Adj u v :=
    (if h : v.level.val = u.level.val + 1 then
      v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val
    else False) ∨
    (if h : u.level.val = v.level.val + 1 then
      u.idx.val / (c ⟨v.level.val, by have := u.level.isLt; omega⟩ : ℕ) = v.idx.val
    else False)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> (split_ifs at h with hl; omega)⟩

instance instDecidableRelBalancedTreeAdj (l : ℕ) (c : Fin l → ℕ+) :
    DecidableRel (balancedTree l c).Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (if h : v.level.val = u.level.val + 1 then
      v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val
    else False) ∨
    (if h : u.level.val = v.level.val + 1 then
      u.idx.val / (c ⟨v.level.val, by have := u.level.isLt; omega⟩ : ℕ) = v.idx.val
    else False)))

private lemma balancedTree_dite_iff {l : ℕ} {c : Fin l → ℕ+} (u v : BalancedTreeVertex l c) :
    (if h : v.level.val = u.level.val + 1 then
      v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val
    else False) ↔
      ∃ _ : v.level.val = u.level.val + 1,
        v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val := by
  split_ifs with h <;> [exact ⟨fun hdiv ↦ ⟨h, hdiv⟩, fun ⟨_, hdiv⟩ ↦ hdiv⟩;
    exact ⟨False.elim, fun ⟨h', _⟩ ↦ h h'⟩]

/-- Adjacency characterization in `SimpleGraph.balancedTree l c`: two vertices are adjacent iff
their levels differ by `1` and dividing the deeper vertex's index by the branching factor at the
shallower level recovers the shallower vertex's index. -/
@[simp, grind =]
theorem balancedTree_adj_iff {l : ℕ} {c : Fin l → ℕ+} {u v : BalancedTreeVertex l c} :
    (balancedTree l c).Adj u v ↔
      (∃ _ : v.level.val = u.level.val + 1,
        v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val) ∨
      (∃ _ : u.level.val = v.level.val + 1,
        u.idx.val / (c ⟨v.level.val, by have := u.level.isLt; omega⟩ : ℕ) = v.idx.val) :=
  (balancedTree_dite_iff u v).or (balancedTree_dite_iff v u)

/-- Specialized adjacency characterization when `v.level.val = u.level.val + 1`. -/
theorem balancedTree_adj_of_succ {l : ℕ} {c : Fin l → ℕ+} {u v : BalancedTreeVertex l c}
    (h : v.level.val = u.level.val + 1) :
    (balancedTree l c).Adj u v ↔
      v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val := by
  rw [balancedTree_adj_iff]
  exact ⟨by rintro (⟨_, hdiv⟩ | ⟨h', _⟩) <;> [exact hdiv; omega], fun hdiv ↦ Or.inl ⟨h, hdiv⟩⟩

private lemma balancedTree_reachable_root (l : ℕ) (c : Fin l → ℕ+) (v : BalancedTreeVertex l c) :
    ∃ p : (balancedTree l c).Walk (balancedTreeRoot l c) v, p.length = v.level.val := by
  obtain ⟨k, hk⟩ : ∃ k, v.level.val = k := ⟨v.level.val, rfl⟩
  induction k generalizing v with
  | zero =>
    have hidx : v.idx.val = 0 := by
      have hlt : v.idx.val < levelCard l c 0 := hk ▸ v.idx.isLt
      rw [levelCard_zero] at hlt; omega
    obtain rfl : v = balancedTreeRoot l c := BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hk, hidx⟩
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    have hkl : k < l := by have := v.level.isLt; omega
    let p : BalancedTreeVertex l c :=
      ⟨⟨k, by omega⟩, ⟨v.idx.val / (c ⟨k, hkl⟩ : ℕ), div_lt_levelCard hkl (hk ▸ v.idx.isLt)⟩⟩
    obtain ⟨w, hw⟩ := ih p rfl
    have hadj : (balancedTree l c).Adj p v := by rw [balancedTree_adj_of_succ (by simp [p, hk])]
    exact ⟨w.concat hadj, by simpa [p, hk] using hw⟩

/-- Every canonical balanced tree `SimpleGraph.balancedTree l c` is a tree. -/
theorem balancedTree_isTree (l : ℕ) (c : Fin l → ℕ+) : (balancedTree l c).IsTree where
  connected := Connected.mk fun u v ↦ by
    obtain ⟨pu, -⟩ := balancedTree_reachable_root l c u
    obtain ⟨pv, -⟩ := balancedTree_reachable_root l c v
    exact (pu.reverse.append pv).reachable
  isAcyclic := by
    intro v cyc hcyc
    obtain ⟨w, hw, hmax⟩ := cyc.support.toFinset.exists_max_image
      (fun x : BalancedTreeVertex l c ↦ x.level.val) ⟨v, by simp⟩
    rw [List.mem_toFinset] at hw
    let rot := cyc.rotate w hw; have hrot : rot.IsCycle := hcyc.rotate hw
    have hstep (x : BalancedTreeVertex l c) (hadj : (balancedTree l c).Adj w x)
        (hle : x.level.val ≤ w.level.val) : ∃ h : w.level.val = x.level.val + 1,
          w.idx.val / (c ⟨x.level.val, by have := w.level.isLt; omega⟩ : ℕ) = x.idx.val := by
      rw [balancedTree_adj_iff] at hadj
      rcases hadj with ⟨hl, _⟩ | ⟨hl, hdiv⟩ <;> [omega; exact ⟨hl, hdiv⟩]
    obtain ⟨hl1, hdiv1⟩ := hstep _ (rot.adj_snd hrot.not_nil) (hmax _
      (List.mem_toFinset.mpr ((cyc.mem_support_rotate_iff w hw).mp (rot.getVert_mem_support 1))))
    obtain ⟨hl2, hdiv2⟩ := hstep _ (rot.adj_penultimate hrot.not_nil).symm
      (hmax _ (List.mem_toFinset.mpr ((cyc.mem_support_rotate_iff w hw).mp
        (rot.getVert_mem_support (rot.length - 1)))))
    have hidx : rot.snd.idx.val = rot.penultimate.idx.val := by
      rw [← hdiv1, ← hdiv2]; simp_rw [show rot.snd.level.val = rot.penultimate.level.val by omega]
    exact hrot.snd_ne_penultimate (BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by omega), hidx⟩)

/-- Root distance in `SimpleGraph.balancedTree l c` equals the vertex level `v.level.val`. -/
@[simp]
theorem vertexLength_balancedTreeRoot (l : ℕ) (c : Fin l → ℕ+) (v : BalancedTreeVertex l c) :
    (balancedTree l c).vertexLength (balancedTreeRoot l c) v = v.level.val := by
  rw [vertexLength_def]
  have hwalk_ge : ∀ (a b : BalancedTreeVertex l c) (w : (balancedTree l c).Walk a b),
      b.level.val ≤ a.level.val + w.length := by
    intro a b w; induction w with
    | nil => simp
    | @cons x y z hxy tail ih =>
      rw [balancedTree_adj_iff] at hxy; rw [Walk.length_cons]
      rcases hxy with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := balancedTree_reachable_root l c v; exact hp ▸ dist_le p
  · obtain ⟨q, hq⟩ :=
      (balancedTree_isTree l c).connected.exists_walk_length_eq_dist (balancedTreeRoot l c) v
    have hle := hwalk_ge (balancedTreeRoot l c) v q
    rw [hq, balancedTreeRoot_level, Fin.val_zero, zero_add] at hle; exact hle

/-- Membership in `(balancedTree_isTree l c).childrenFinset (balancedTreeRoot l c) u` holds iff
`v` sits at level `u.level + 1` and divides down to `u.idx`. -/
theorem mem_childrenFinset_balancedTreeRoot_iff {l : ℕ} {c : Fin l → ℕ+}
    {u v : BalancedTreeVertex l c} :
    v ∈ (balancedTree_isTree l c).childrenFinset (balancedTreeRoot l c) u ↔
      ∃ _ : v.level.val = u.level.val + 1,
        v.idx.val / (c ⟨u.level.val, by have := v.level.isLt; omega⟩ : ℕ) = u.idx.val := by
  rw [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq,
    ← vertexLength_def, ← vertexLength_def, vertexLength_balancedTreeRoot,
    vertexLength_balancedTreeRoot, balancedTree_adj_iff]
  exact ⟨by rintro ⟨(⟨hl, hdiv⟩ | ⟨hl, _⟩), _⟩ <;> [exact ⟨hl, hdiv⟩; omega],
    fun ⟨hl, hdiv⟩ ↦ ⟨Or.inl ⟨hl, hdiv⟩, hl⟩⟩

/-- Explicit formula for the children finset of `u` in `SimpleGraph.balancedTree l c` rooted at
`SimpleGraph.balancedTreeRoot l c`. -/
theorem childrenFinset_balancedTreeRoot (l : ℕ) (c : Fin l → ℕ+) (u : BalancedTreeVertex l c) :
    (balancedTree_isTree l c).childrenFinset (balancedTreeRoot l c) u =
      if h : u.level.val < l then
        (Finset.univ : Finset (Fin (c ⟨u.level.val, h⟩ : ℕ))).image fun r ↦
          ⟨⟨u.level.val + 1, by omega⟩,
            Fin.cast (levelCard_succ_of_lt h).symm (finProdFinEquiv (u.idx, r))⟩
      else ∅ := by
  split_ifs with h
  · ext v; rw [mem_childrenFinset_balancedTreeRoot_iff, Finset.mem_image]; constructor
    · rintro ⟨hl, hdiv⟩
      refine ⟨⟨v.idx.val % (c ⟨u.level.val, h⟩ : ℕ), Nat.mod_lt _ (c ⟨u.level.val, h⟩).pos⟩,
        Finset.mem_univ _, BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hl.symm, ?_⟩⟩
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]; simp only [Fin.val_cast]
      have hdm := Nat.mod_add_div v.idx.val (c ⟨u.level.val, h⟩ : ℕ)
      have hdiv' : v.idx.val / (c ⟨u.level.val, h⟩ : ℕ) = u.idx.val := hdiv
      rw [hdiv'] at hdm; exact hdm
    · rintro ⟨r, -, rfl⟩; refine ⟨rfl, ?_⟩
      dsimp only [finProdFinEquiv, Equiv.coe_fn_mk]; simp only [Fin.val_cast]
      rw [Nat.add_mul_div_left _ _ (c ⟨u.level.val, h⟩).pos, Nat.div_eq_of_lt r.isLt, zero_add]
  · ext v; rw [mem_childrenFinset_balancedTreeRoot_iff]
    simp only [Finset.notMem_empty, iff_false, not_exists]; intro hl; have := v.level.isLt; omega

/-- Below height `l`, every vertex at level `u.level` in `SimpleGraph.balancedTree l c` has
exactly `c u.level` children. -/
theorem card_childrenFinset_balancedTreeRoot_of_lt {l : ℕ} {c : Fin l → ℕ+}
    {u : BalancedTreeVertex l c} (h : u.level.val < l) :
    ((balancedTree_isTree l c).childrenFinset (balancedTreeRoot l c) u).card =
      (c ⟨u.level.val, h⟩ : ℕ) := by
  rw [childrenFinset_balancedTreeRoot, dite_eq_left h, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ hr; have hval := (BalancedTreeVertex.ext_iff_val.mp hr).2
    dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at hval
    simp only [Fin.val_cast] at hval; exact Fin.ext (by omega)

/-- At height `l`, vertices of `SimpleGraph.balancedTree l c` have no children. -/
theorem childrenFinset_balancedTreeRoot_of_ge {l : ℕ} {c : Fin l → ℕ+}
    {u : BalancedTreeVertex l c} (h : l ≤ u.level.val) :
    (balancedTree_isTree l c).childrenFinset (balancedTreeRoot l c) u = ∅ := by
  rw [childrenFinset_balancedTreeRoot, dite_eq_right (Nat.not_lt_of_ge h)]

/-- Predicate characterizing when a rooted tree `(G, hG, o)` is balanced of height `l` with
branching vector `c : Fin l → ℕ+`: every vertex has root distance at most `l`, and every vertex at
depth `j < l` has finitely many children of cardinality `(c j : ℕ)`. -/
def IsTree.IsBalancedTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) (l : ℕ)
    (c : Fin l → ℕ+) : Prop :=
  (∀ v : V, G.vertexLength o v ≤ l) ∧
    ∀ (j : Fin l) (v : V), G.vertexLength o v = j.val →
      (hG.children o v).Finite ∧ (hG.children o v).ncard = (c j : ℕ)

/-- Definitional expansion of `SimpleGraph.IsTree.IsBalancedTree`. -/
theorem IsTree.isBalancedTree_def {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (l : ℕ) (c : Fin l → ℕ+) :
    hG.IsBalancedTree o l c ↔
      (∀ v : V, G.vertexLength o v ≤ l) ∧
        ∀ (j : Fin l) (v : V), G.vertexLength o v = j.val →
          (hG.children o v).Finite ∧ (hG.children o v).ncard = (c j : ℕ) := Iff.rfl

/-- Every canonical balanced tree `(balancedTree l c, balancedTreeRoot l c)` satisfies
`SimpleGraph.IsTree.IsBalancedTree`. -/
theorem IsTree.isBalancedTree_balancedTree (l : ℕ) (c : Fin l → ℕ+) :
    (balancedTree_isTree l c).IsBalancedTree (balancedTreeRoot l c) l c := by
  refine ⟨fun v ↦ ?_, fun j v hv ↦ ?_⟩
  · rw [vertexLength_balancedTreeRoot]; exact Nat.lt_succ_iff.mp v.level.isLt
  · rw [vertexLength_balancedTreeRoot] at hv
    refine ⟨(balancedTree_isTree l c).finite_children _ _, ?_⟩
    rw [← (balancedTree_isTree l c).coe_childrenFinset (balancedTreeRoot l c) v,
      Set.ncard_coe_finset, card_childrenFinset_balancedTreeRoot_of_lt (hv ▸ j.isLt)]
    exact congrArg (fun x : Fin l ↦ (c x : ℕ)) (Fin.ext hv)

private lemma IsTree.degree_root_eq_ncard_children {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (o : V) : G.degree o = (hG.children o o).ncard := by
  have hset : G.neighborFinset o = hG.childrenFinset o o := by
    ext w; rw [mem_neighborFinset, IsTree.mem_childrenFinset_iff, hG.adj_iff_isChild_or_isChild]
    exact ⟨fun h ↦ h.elim id fun hwo ↦ False.elim (hwo.ne_root rfl), Or.inl⟩
  rw [← G.card_neighborFinset_eq_degree, hset, ← hG.coe_childrenFinset o o, Set.ncard_coe_finset]

private lemma IsTree.degree_eq_ncard_children_add_one {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] {o v : V} (hv : v ≠ o) :
    G.degree v = (hG.children o v).ncard + 1 := by
  classical
  have hnot : hG.treeParent o v ∉ hG.childrenFinset o v := by
    intro hmem; rw [IsTree.mem_childrenFinset_iff] at hmem
    have := hmem.vertexLength_eq; have := hG.vertexLength_treeParent_add_one hv; omega
  have hset : G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff,
      hG.adj_iff_isChild_or_isChild, ← hG.treeParent_eq_iff hv, eq_comm, or_comm]
  rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
    ← hG.coe_childrenFinset o v, Set.ncard_coe_finset]

/-- Degree characterization of `SimpleGraph.IsTree.IsBalancedTree` for locally finite trees of
height `1 ≤ l`: the root has degree `c 0`, every vertex at depth `0 < j < l` has degree
`c j + 1`, and every vertex at depth `l` is a leaf (degree `1`). -/
theorem IsTree.isBalancedTree_iff_degree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {o : V} {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℕ+) :
    hG.IsBalancedTree o l c ↔
      G.degree o = (c ⟨0, hl⟩ : ℕ) ∧
        (∀ (j : Fin l) (v : V), 0 < j.val → G.vertexLength o v = j.val →
          G.degree v = (c j : ℕ) + 1) ∧
        ∀ v : V, G.vertexLength o v = l → G.degree v = 1 := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨(hG.degree_root_eq_ncard_children o).trans (hch ⟨0, hl⟩ o (vertexLength_self G o)).2,
      fun j v _ hv ↦ ?_, fun v hv ↦ ?_⟩
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
      rw [hG.degree_eq_ncard_children_add_one hvne, (hch j v hv).2]
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
      have hempty : hG.children o v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have := (hG.mem_children_iff.mp hw).vertexLength_eq; have := hle w; omega
      rw [hG.degree_eq_ncard_children_add_one hvne, hempty, Set.ncard_empty]
  · rintro ⟨h0, hj, hl_deg⟩
    have hle : ∀ v : V, G.vertexLength o v ≤ l := by
      suffices hno : ∀ n (v : V), G.vertexLength o v = l + 1 + n → False by
        intro v; by_contra hgt; exact hno (G.vertexLength o v - (l + 1)) v (by omega)
      intro n; induction n with
      | zero =>
        intro v hv
        have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
        have hp_len : G.vertexLength o (hG.treeParent o v) = l := by
          have := hG.vertexLength_treeParent_add_one hvne; omega
        have hpne : hG.treeParent o v ≠ o := fun hpo ↦ by
          rw [hpo, vertexLength_self] at hp_len; omega
        have hp_deg := hl_deg (hG.treeParent o v) hp_len
        rw [hG.degree_eq_ncard_children_add_one hpne] at hp_deg
        have hpos : 0 < (hG.children o (hG.treeParent o v)).ncard :=
          (Set.ncard_pos (hG.finite_children o _)).mpr ⟨v, hG.isChild_treeParent hvne⟩
        omega
      | succ n ih =>
        intro v hv; have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
        have := hG.vertexLength_treeParent_add_one hvne; exact ih (hG.treeParent o v) (by omega)
    refine ⟨hle, fun j v hv ↦ ⟨hG.finite_children o v, ?_⟩⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hvo : v = o := hG.vertexLength_eq_zero_iff.mp (hv.trans hj0)
      rw [hvo, ← hG.degree_root_eq_ncard_children o, show j = ⟨0, hl⟩ from Fin.ext hj0]; exact h0
    · have hvne : v ≠ o := fun hvo ↦ by rw [hvo, vertexLength_self] at hv; omega
      have hdeg := hj j v hjpos hv; rw [hG.degree_eq_ncard_children_add_one hvne] at hdeg; omega

private lemma Iso.isChild_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) (hH : H.IsTree) (o u v : V) :
    hH.IsChild (e o) (e u) (e v) ↔ hG.IsChild o u v := by
  rw [hH.isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq,
    e.map_adj_iff, e.dist_eq, e.dist_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsTree.IsBalancedTree` along root transport. -/
theorem Iso.isBalancedTree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) (hH : H.IsTree) (o : V) (l : ℕ) (c : Fin l → ℕ+) :
    hG.IsBalancedTree o l c ↔ hH.IsBalancedTree (e o) l c := by
  have himg (u : V) : hH.children (e o) (e u) = e '' (hG.children o u) := by
    ext w
    exact ⟨fun hw ↦ ⟨e.symm w, by
        rw [hG.mem_children_iff, ← e.isChild_iff hG hH o u (e.symm w), e.apply_symm_apply]
        exact hw,
      e.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (e.isChild_iff hG hH o u v).mpr hv⟩
  constructor
  · rintro ⟨hle, hch⟩; refine ⟨fun w ↦ ?_, fun j w hw ↦ ?_⟩
    · rw [← e.apply_symm_apply w, vertexLength_def, e.dist_eq, ← vertexLength_def]
      exact hle (e.symm w)
    · rw [← e.apply_symm_apply w, vertexLength_def, e.dist_eq, ← vertexLength_def] at hw
      obtain ⟨hfin, hcard⟩ := hch j (e.symm w) hw; rw [← e.apply_symm_apply w, himg]
      exact ⟨hfin.image e, by rw [Set.ncard_image_of_injective _ e.injective, hcard]⟩
  · rintro ⟨hle, hch⟩; refine ⟨fun v ↦ ?_, fun j v hv ↦ ?_⟩
    · rw [vertexLength_def, ← e.dist_eq o v, ← vertexLength_def]; exact hle (e v)
    · rw [vertexLength_def, ← e.dist_eq o v, ← vertexLength_def] at hv
      obtain ⟨hfin, hcard⟩ := hch j (e v) hv; rw [himg] at hfin hcard
      refine ⟨hfin.of_finite_image e.injective.injOn, ?_⟩
      rwa [Set.ncard_image_of_injective _ e.injective] at hcard

private noncomputable def sigmaChildrenLevelEquiv {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (k : ℕ) :
    (Σ p : {v : V // G.vertexLength o v = k}, hG.children o p.val) ≃
      {w : V // G.vertexLength o w = k + 1} where
  toFun q := ⟨q.2.val, by rw [q.2.property.vertexLength_eq, q.1.property]⟩
  invFun w :=
    have hwne : w.val ≠ o := fun h ↦ by have := w.property; rw [h, vertexLength_self] at this; omega
    ⟨⟨hG.treeParent o w.val, by
        have := hG.vertexLength_treeParent_add_one hwne; have := w.property; omega⟩,
      ⟨w.val, hG.isChild_treeParent hwne⟩⟩
  left_inv q := by
    rcases q with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    have hpar : hG.treeParent o w = v := hG.isAncestor_treeParent_of_isChild hw
    refine Sigma.ext (Subtype.ext hpar)
      ((Subtype.heq_iff_coe_eq fun x ↦ by simp only [hG.mem_children_iff, hpar]).mpr rfl)
  right_inv _ := Subtype.ext rfl

private noncomputable def levelEquivBalancedTree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    ∀ (k : ℕ), k ≤ l → Fin (levelCard l c k) ≃ {v : V // G.vertexLength o v = k}
  | 0, _ =>
    { toFun := fun _ ↦ ⟨o, vertexLength_self G o⟩
      invFun := fun _ ↦ Fin.cast (levelCard_zero l c).symm 0
      left_inv := fun i ↦ Fin.ext (by have hlt : i.val < 1 := i.isLt; simp; omega)
      right_inv := fun v ↦ Subtype.ext (hG.vertexLength_eq_zero_iff.mp v.property).symm }
  | k + 1, hk =>
    let hkl : k < l := Nat.lt_of_succ_le hk
    let f : Fin (levelCard l c k) ≃ {v : V // G.vertexLength o v = k} :=
      levelEquivBalancedTree hG hbal k (Nat.le_of_succ_le hk)
    let g (i : Fin (levelCard l c k)) : Fin (c ⟨k, hkl⟩ : ℕ) ≃ hG.children o (f i).val := by
      classical
      have := (hbal.2 ⟨k, hkl⟩ (f i).val (f i).property).1.fintype
      exact (Fintype.equivFinOfCardEq
        (Nat.card_eq_fintype_card.symm.trans (hbal.2 ⟨k, hkl⟩ (f i).val (f i).property).2)).symm
    (finCongr (levelCard_succ_of_lt hkl)).trans
      (finProdFinEquiv.symm.trans
        (((Equiv.sigmaEquivProd (Fin (levelCard l c k)) (Fin (c ⟨k, hkl⟩ : ℕ))).symm.trans
          (Equiv.sigmaCongr f g)).trans
            (sigmaChildrenLevelEquiv hG o k)))

private lemma levelEquivBalancedTree_isChild {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {k : ℕ} (hk : k + 1 ≤ l) (j : Fin (levelCard l c (k + 1))) :
    hG.IsChild o
      (levelEquivBalancedTree hG hbal k (Nat.le_of_succ_le hk)
        ⟨j.val / (c ⟨k, Nat.lt_of_succ_le hk⟩ : ℕ),
          div_lt_levelCard (Nat.lt_of_succ_le hk) j.isLt⟩).val
      (levelEquivBalancedTree hG hbal (k + 1) hk j).val := by
  dsimp only [levelEquivBalancedTree, sigmaChildrenLevelEquiv, Equiv.sigmaCongr,
    Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft, Equiv.sigmaEquivProd, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, finCongr_apply, Fin.divNat]
  exact Subtype.prop _

private lemma levelEquivBalancedTree_cast {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ l) (hk₂ : k₂ ≤ l) (heq : k₁ = k₂) (i : Fin (levelCard l c k₁)) :
    (levelEquivBalancedTree hG hbal k₁ hk₁ i).val =
      (levelEquivBalancedTree hG hbal k₂ hk₂ (Fin.cast (congrArg (levelCard l c) heq) i)).val := by
  subst heq; rfl

/-- Every balanced tree `(G, hG, o)` of height `l` and branching vector `c` is isomorphic to
the canonical balanced tree `SimpleGraph.balancedTree l c`. -/
theorem IsTree.IsBalancedTree.nonempty_iso_balancedTree {V : Type*}
    {G : SimpleGraph V} {hG : G.IsTree} {o : V} {l : ℕ} {c : Fin l → ℕ+}
    (hbal : hG.IsBalancedTree o l c) :
    Nonempty (G ≃g balancedTree l c) := by
  let f : ∀ (k : ℕ), k ≤ l → Fin (levelCard l c k) ≃ {v : V // G.vertexLength o v = k} :=
    levelEquivBalancedTree hG hbal
  let e : balancedTree l c ≃g G :=
    { toFun := fun u ↦ (f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx).val
      invFun := fun v ↦
        ⟨⟨G.vertexLength o v, Nat.lt_succ_of_le (hbal.1 v)⟩,
          (f (G.vertexLength o v) (hbal.1 v)).symm ⟨v, rfl⟩⟩
      left_inv := fun u ↦ by
        have hlen := (f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx).property
        refine BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hlen, ?_⟩
        set w := f u.level.val (Nat.lt_succ_iff.mp u.level.isLt) u.idx
        have hsub :
            f (G.vertexLength o w.val) (hbal.1 w.val)
                (Fin.cast (congrArg (levelCard l c) hlen.symm) u.idx) = ⟨w.val, rfl⟩ :=
          Subtype.ext (levelEquivBalancedTree_cast hG hbal _ _ hlen.symm u.idx).symm
        have hinj := (f (G.vertexLength o w.val) (hbal.1 w.val)).symm_apply_eq.mpr hsub.symm
        simpa using congrArg Fin.val hinj
      right_inv := fun v ↦
        congrArg Subtype.val ((f (G.vertexLength o v) (hbal.1 v)).apply_symm_apply ⟨v, rfl⟩)
      map_rel_iff' := by
        intro u v
        have hchild_iff : ∀ (a b : BalancedTreeVertex l c),
            hG.IsChild o (f a.level.val (Nat.lt_succ_iff.mp a.level.isLt) a.idx).val
              (f b.level.val (Nat.lt_succ_iff.mp b.level.isLt) b.idx).val ↔
            ∃ _ : b.level.val = a.level.val + 1,
              b.idx.val / (c ⟨a.level.val, by have := b.level.isLt; omega⟩ : ℕ) = a.idx.val := by
          intro a b
          set va := f a.level.val (Nat.lt_succ_iff.mp a.level.isLt) a.idx
          set vb := f b.level.val (Nat.lt_succ_iff.mp b.level.isLt) b.idx
          constructor
          · intro hc
            have hlen : b.level.val = a.level.val + 1 := by
              have h1 := hc.vertexLength_eq; rw [va.property, vb.property] at h1; exact h1
            refine ⟨hlen, ?_⟩
            have hlt_a : a.level.val < l := by have := b.level.isLt; omega
            let j' : Fin (levelCard l c (a.level.val + 1)) :=
              Fin.cast (congrArg (levelCard l c) hlen) b.idx
            have hc' := levelEquivBalancedTree_isChild hG hbal (by omega : a.level.val + 1 ≤ l) j'
            rw [← levelEquivBalancedTree_cast hG hbal (Nat.lt_succ_iff.mp b.level.isLt)
              (by omega : a.level.val + 1 ≤ l) hlen b.idx] at hc'
            have hinj := (f a.level.val (Nat.lt_succ_iff.mp a.level.isLt)).injective
              (Subtype.ext (hc.unique_parent hc'))
            simpa [j'] using (congrArg Fin.val hinj).symm
          · rintro ⟨hlen, hdiv⟩
            have hlt_a : a.level.val < l := by have := b.level.isLt; omega
            let j' : Fin (levelCard l c (a.level.val + 1)) :=
              Fin.cast (congrArg (levelCard l c) hlen) b.idx
            have hc' := levelEquivBalancedTree_isChild hG hbal (by omega : a.level.val + 1 ≤ l) j'
            have ha_eq : (⟨j'.val / (c ⟨a.level.val, hlt_a⟩ : ℕ),
                div_lt_levelCard hlt_a j'.isLt⟩ : Fin (levelCard l c a.level.val)) = a.idx :=
              Fin.ext (by simpa [j'] using hdiv)
            rw [ha_eq, ← levelEquivBalancedTree_cast hG hbal (Nat.lt_succ_iff.mp b.level.isLt)
              (by omega : a.level.val + 1 ≤ l) hlen b.idx] at hc'; exact hc'
        rw [hG.adj_iff_isChild_or_isChild (o := o), balancedTree_adj_iff]
        simp only [Equiv.coe_fn_mk]; rw [hchild_iff u v, hchild_iff v u] }
  exact ⟨e.symm⟩

end CanonicalBalancedTree

/-! ### 4. Rojo–Soto Characteristic Polynomial Factorization, Spectrum, and Witnesses -/

section RojoSotoFactorization

private def DownBlockIdx (l : ℕ) (c : Fin l → ℕ+) : ℕ → Type
  | 0 => Fin (levelCard l c 0)
  | d + 1 => Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d

private instance instFintypeDownBlockIdx (l : ℕ) (c : Fin l → ℕ+) :
    ∀ d : ℕ, Fintype (DownBlockIdx l c d)
  | 0 => inferInstanceAs (Fintype (Fin (levelCard l c 0)))
  | d + 1 => @instFintypeSum _ _ _ (instFintypeDownBlockIdx l c d)

private instance instDecidableEqDownBlockIdx (l : ℕ) (c : Fin l → ℕ+) :
    ∀ d : ℕ, DecidableEq (DownBlockIdx l c d)
  | 0 => inferInstanceAs (DecidableEq (Fin (levelCard l c 0)))
  | d + 1 => @instDecidableEqSum _ _ _ (instDecidableEqDownBlockIdx l c d)

private def topStepIncidence (l : ℕ) (c : Fin l → ℕ+) (R : Type*) [Zero R] [One R] :
    ∀ d : ℕ, Matrix (Fin (levelCard l c (d + 1))) (DownBlockIdx l c d) R
  | 0 => Matrix.levelIncidence (levelCard l c 1) (levelCard l c 0) R
  | d + 1 =>
    Matrix.of fun i ↦
      Sum.elim (Matrix.levelIncidence (levelCard l c (d + 2)) (levelCard l c (d + 1)) R i)
        (fun _ ↦ 0)

private def scaleTop (l : ℕ) (c : Fin l → ℕ+) {R : Type*} [CommRing R] :
    ∀ d : ℕ, R → Matrix (DownBlockIdx l c d) (DownBlockIdx l c d) R
  | 0, r => r • (1 : Matrix (DownBlockIdx l c 0) (DownBlockIdx l c 0) R)
  | _ + 1, r => Matrix.fromBlocks (r • 1) 0 0 1

private noncomputable def downCharMat (l : ℕ) (c : Fin l → ℕ+) (R : Type*) [CommRing R] :
    ∀ d : ℕ, R[X] → R[X] → Matrix (DownBlockIdx l c d) (DownBlockIdx l c d) R[X]
  | 0, r, _ => r • (1 : Matrix (DownBlockIdx l c 0) (DownBlockIdx l c 0) R[X])
  | d + 1, r, s =>
    let B := topStepIncidence l c R[X] d
    Matrix.fromBlocks (r • 1) (-s • B) (-Bᵀ) (downCharMat l c R d Polynomial.X 1)

private lemma det_smul_one {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]
    (r : R) : (r • (1 : Matrix α α R)).det = r ^ Fintype.card α := by
  have h : r • (1 : Matrix α α R) = Matrix.diagonal (fun _ ↦ r) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.det_diagonal]; simp

private lemma det_scaleTop (l : ℕ) (c : Fin l → ℕ+) {R : Type*} [CommRing R] (d : ℕ) (r : R) :
    (scaleTop l c d r).det = r ^ levelCard l c d := by
  cases d with
  | zero =>
    change (r • (1 : Matrix (Fin (levelCard l c 0)) _ R)).det = _
    rw [det_smul_one, Fintype.card_fin]
  | succ d' =>
    let e : DownBlockIdx l c (d' + 1) ≃ Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d' :=
      Equiv.refl _
    rw [← Matrix.det_reindex_self e]
    change (Matrix.fromBlocks (r • (1 : Matrix (Fin (levelCard l c (d' + 1))) _ R)) 0 0
      (1 : Matrix (DownBlockIdx l c d') _ R)).det = _
    rw [Matrix.det_fromBlocks_zero₁₂, det_smul_one, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma scaleTop_mul_transpose_topStepIncidence (l : ℕ) (c : Fin l → ℕ+)
    {R : Type*} [CommRing R] (d : ℕ) (r : R) :
    scaleTop l c d r * (topStepIncidence l c R d)ᵀ = r • (topStepIncidence l c R d)ᵀ := by
  cases d with
  | zero => rw [scaleTop, Matrix.smul_mul, Matrix.one_mul]
  | succ d' =>
    let S : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
        (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R :=
      Matrix.fromBlocks (r • 1) 0 0 1
    let T : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
        (Fin (levelCard l c (d' + 2))) R :=
      Matrix.of fun x i ↦
        Sum.elim (Matrix.levelIncidence (levelCard l c (d' + 2)) (levelCard l c (d' + 1)) R i)
          (fun _ ↦ 0) x
    change S * T = r • T
    exact Matrix.ext fun x i ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rcases x with j | y
      · rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [S, hk.symm])]; simp [S, T]
      · simp [S, T]

private lemma transpose_mul_topStepIncidence_zero (l : ℕ) (c : Fin l → ℕ+)
    {R : Type*} [CommRing R] (hd : 0 < l) :
    (topStepIncidence l c R 0)ᵀ * topStepIncidence l c R 0 =
      ((c ⟨0, hd⟩ : ℕ) : R) • (1 : Matrix (DownBlockIdx l c 0) (DownBlockIdx l c 0) R) := by
  have h0 : 0 < levelCard l c 0 := levelCard_pos (Nat.zero_le l)
  have hdvd : levelCard l c 0 ∣ levelCard l c 1 := levelCard_dvd_levelCard (by omega) hd
  have hdiv : levelCard l c 1 / levelCard l c 0 = (c ⟨0, hd⟩ : ℕ) := by
    rw [levelCard_succ_of_lt hd, Nat.mul_div_cancel_left _ h0]
  have horth := Matrix.transpose_mul_self_levelIncidence R h0 hdvd
  rw [hdiv] at horth; exact horth

private lemma transpose_mul_topStepIncidence_succ (l : ℕ) (c : Fin l → ℕ+)
    {R : Type*} [CommRing R] {d' : ℕ} (hd : d' + 1 < l) :
    (topStepIncidence l c R (d' + 1))ᵀ * topStepIncidence l c R (d' + 1) =
      Matrix.fromBlocks (((c ⟨d' + 1, hd⟩ : ℕ) : R) • 1) 0 0 0 := by
  have hpos : 0 < levelCard l c (d' + 1) := levelCard_pos (Nat.le_of_lt hd)
  have hdvd : levelCard l c (d' + 1) ∣ levelCard l c (d' + 2) :=
    levelCard_dvd_levelCard (Nat.le_succ _) (Nat.succ_le_of_lt hd)
  have hdiv : levelCard l c (d' + 2) / levelCard l c (d' + 1) = (c ⟨d' + 1, hd⟩ : ℕ) := by
    rw [levelCard_succ_of_lt hd, Nat.mul_div_cancel_left _ hpos]
  have horth := Matrix.transpose_mul_self_levelIncidence R hpos hdvd
  rw [hdiv] at horth
  let B' : Matrix (Fin (levelCard l c (d' + 2)))
      (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R :=
    Matrix.of fun i x ↦
      Sum.elim (Matrix.levelIncidence (levelCard l c (d' + 2)) (levelCard l c (d' + 1)) R i)
        (fun _ ↦ 0) x
  change B'ᵀ * B' = Matrix.fromBlocks (((c ⟨d' + 1, hd⟩ : ℕ) : R) • 1) 0 0 0
  exact Matrix.ext fun x y ↦ by
    rw [Matrix.mul_apply]
    rcases x with j₁ | y₁ <;> rcases y with j₂ | y₂
    · have h := congrFun (congrFun horth j₁) j₂
      rw [Matrix.mul_apply] at h
      simp only [Matrix.transpose_apply] at h
      simpa only [B', Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁] using h
    · simp [B']
    · simp [B']
    · simp [B']

private lemma det_downCharMat_step (l : ℕ) (c : Fin l → ℕ+) (R : Type*) [CommRing R]
    {d : ℕ} (hd : d < l) (r s : R[X]) :
    r ^ levelCard l c d * (downCharMat l c R (d + 1) r s).det =
      r ^ levelCard l c (d + 1) *
        (downCharMat l c R d
          (Polynomial.X * r - Polynomial.C ((c ⟨d, hd⟩ : ℕ) : R) * s) r).det := by
  let B := topStepIncidence l c R[X] d
  let L : Matrix (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d)
      (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d) R[X] :=
    Matrix.fromBlocks 1 0 Bᵀ (scaleTop l c d r)
  let M : Matrix (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d)
      (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d) R[X] :=
    Matrix.fromBlocks (r • 1) (-s • B) (-Bᵀ) (downCharMat l c R d Polynomial.X 1)
  let e : DownBlockIdx l c (d + 1) ≃ Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d :=
    Equiv.refl _
  have hM_det : M.det = (downCharMat l c R (d + 1) r s).det :=
    Matrix.det_reindex_self e (downCharMat l c R (d + 1) r s)
  have hprod :
      L * M =
        Matrix.fromBlocks (r • 1) (-s • B) 0
          (downCharMat l c R d (Polynomial.X * r - Polynomial.C ((c ⟨d, hd⟩ : ℕ) : R) * s) r) := by
    dsimp only [L, M]
    rw [Matrix.fromBlocks_multiply]
    refine Matrix.ext_iff_blocks.mpr ⟨by simp, by simp, ?_, ?_⟩
    · simp [B, Matrix.mul_smul, scaleTop_mul_transpose_topStepIncidence]
    · simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_smul, Matrix.mul_neg, neg_smul]
      cases d with
      | zero =>
        rw [show Bᵀ * B = _ from transpose_mul_topStepIncidence_zero l c (R := R[X]) hd]
        change -(s • (((c ⟨0, hd⟩ : ℕ) : R[X]) • 1)) +
            (r • (1 : Matrix (DownBlockIdx l c 0) _ R[X])) * ((Polynomial.X : R[X]) • 1) =
          (Polynomial.X * r - Polynomial.C ((c ⟨0, hd⟩ : ℕ) : R) * s) •
            (1 : Matrix (DownBlockIdx l c 0) _ R[X])
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul,
          ← neg_smul, ← add_smul]
        congr 1; simp only [map_natCast]; ring
      | succ d' =>
        rw [show Bᵀ * B = _ from transpose_mul_topStepIncidence_succ l c (R := R[X]) hd]
        let Z : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
            (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R[X] :=
          Matrix.fromBlocks (((c ⟨d' + 1, hd⟩ : ℕ) : R[X]) • 1) 0 0 0
        let S : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
            (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R[X] :=
          Matrix.fromBlocks (r • 1) 0 0 1
        let D₁ : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
            (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R[X] :=
          Matrix.fromBlocks ((Polynomial.X : R[X]) • 1) (-(1 : R[X]) • topStepIncidence l c R[X] d')
            (-(topStepIncidence l c R[X] d')ᵀ) (downCharMat l c R d' Polynomial.X 1)
        let D₂ : Matrix (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d')
            (Fin (levelCard l c (d' + 1)) ⊕ DownBlockIdx l c d') R[X] :=
          Matrix.fromBlocks
            ((Polynomial.X * r - Polynomial.C ((c ⟨d' + 1, hd⟩ : ℕ) : R) * s) • 1)
            (-r • topStepIncidence l c R[X] d') (-(topStepIncidence l c R[X] d')ᵀ)
            (downCharMat l c R d' Polynomial.X 1)
        change -(s • Z) + S * D₁ = D₂; dsimp only [Z, S, D₁, D₂]
        rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_add]
        refine Matrix.ext_iff_blocks.mpr
          ⟨?_, by simp [Matrix.smul_mul, smul_smul], by simp, by simp⟩
        simp only [Matrix.toBlocks_fromBlocks₁₁, smul_zero, Matrix.zero_mul, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul, ← add_smul]
        congr 1; simp only [map_natCast]; ring
  have hdetL : L.det = r ^ levelCard l c d := by
    dsimp only [L]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_scaleTop]
  have hdetR : (L * M).det = r ^ levelCard l c (d + 1) *
      (downCharMat l c R d
        (Polynomial.X * r - Polynomial.C ((c ⟨d, hd⟩ : ℕ) : R) * s) r).det := by
    rw [hprod, Matrix.det_fromBlocks_zero₂₁, det_smul_one, Fintype.card_fin]
  calc r ^ levelCard l c d * (downCharMat l c R (d + 1) r s).det
      = L.det * M.det := by rw [hdetL, hM_det]
    _ = (L * M).det := (Matrix.det_mul L M).symm
    _ = _ := hdetR

private lemma det_downCharMat_eq_prod (l : ℕ) (c : Fin l → ℕ+) (R : Type*) [CommRing R] :
    ∀ d, d ≤ l →
      (downCharMat l c R d (balancedTreePoly R l c (l - d + 1))
          (balancedTreePoly R l c (l - d))).det =
        ∏ j ∈ Finset.Icc (l + 1 - d) (l + 1),
          (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  intro d; induction d with
  | zero =>
    intro _; simp only [Nat.sub_zero]
    rw [Finset.Icc_self, Finset.prod_singleton, balancedTreeExp_succ_self, pow_one]
    change (balancedTreePoly R l c (l + 1) •
      (1 : Matrix (Fin (levelCard l c 0)) _ R[X])).det = _
    rw [det_smul_one, Fintype.card_fin, levelCard_zero, pow_one]
  | succ d ih =>
    intro hd; have hdl : d < l := Nat.lt_of_succ_le hd
    have hstep := det_downCharMat_step l c R hdl
      (balancedTreePoly R l c (l - (d + 1) + 1)) (balancedTreePoly R l c (l - (d + 1)))
    have hidx1 : l - (d + 1) + 1 = l - d := by omega
    have hidx2 : l - 1 - (l - (d + 1)) = d := by omega
    have hpoly : Polynomial.X * balancedTreePoly R l c (l - (d + 1) + 1) -
        Polynomial.C ((c ⟨d, hdl⟩ : ℕ) : R) * balancedTreePoly R l c (l - (d + 1)) =
          balancedTreePoly R l c (l - d + 1) := by
      have hrec := balancedTreePoly_add_two R l c (j := l - (d + 1)) (by omega)
      rw [show l - (d + 1) + 2 = l - d + 1 by omega] at hrec; rw [hrec]; simp_rw [hidx2]
    rw [hpoly, hidx1] at hstep
    have hle_card : levelCard l c d ≤ levelCard l c (d + 1) := levelCard_mono (Nat.le_succ d) hd
    rw [show balancedTreePoly R l c (l - d) ^ levelCard l c (d + 1) =
        balancedTreePoly R l c (l - d) ^ levelCard l c d *
          balancedTreePoly R l c (l - d) ^ (levelCard l c (d + 1) - levelCard l c d) by
        rw [← pow_add, Nat.add_sub_cancel' hle_card], mul_assoc] at hstep
    have hcancel :=
      ((monic_balancedTreePoly R l c (by omega : l - d ≤ l + 1)).pow _).isRegular.left hstep
    rw [ih (Nat.le_of_succ_le hd)] at hcancel
    have hexp : levelCard l c (d + 1) - levelCard l c d = balancedTreeExp l c (l - d) := by
      rw [balancedTreeExp_of_le (by omega : l - d ≤ l),
        show l + 1 - (l - d) = d + 1 by omega, show l - (l - d) = d by omega]
    have hIcc : Finset.Icc (l + 1 - (d + 1)) (l + 1) =
        insert (l - d) (Finset.Icc (l + 1 - d) (l + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ← hexp, hidx1]
    exact hcancel

private def downBlockToVertex {l : ℕ} {c : Fin l → ℕ+} :
    ∀ {d : ℕ}, d ≤ l → DownBlockIdx l c d → BalancedTreeVertex l c
  | 0, _, _ => balancedTreeRoot l c
  | d + 1, _, Sum.inl j => ⟨⟨d + 1, by omega⟩, j⟩
  | d + 1, hd, Sum.inr y => downBlockToVertex (Nat.le_of_succ_le hd) y

private def vertexToDownBlock {l : ℕ} {c : Fin l → ℕ+} :
    ∀ {d : ℕ}, d ≤ l → (v : BalancedTreeVertex l c) → v.level.val ≤ d → DownBlockIdx l c d
  | 0, _, _, _ => (⟨0, by simp⟩ : Fin (levelCard l c 0))
  | d + 1, hd, v, hv =>
    if h : v.level.val = d + 1 then Sum.inl (Fin.cast (congrArg (levelCard l c) h) v.idx)
    else Sum.inr (vertexToDownBlock (Nat.le_of_succ_le hd) v (by omega))

private lemma downBlockToVertex_level_le {l : ℕ} {c : Fin l → ℕ+} :
    ∀ {d : ℕ} (hd : d ≤ l) (x : DownBlockIdx l c d), (downBlockToVertex hd x).level.val ≤ d
  | 0, _, _ => by simp [downBlockToVertex]
  | _ + 1, _, Sum.inl _ => le_rfl
  | _ + 1, hd, Sum.inr y => Nat.le_succ_of_le (downBlockToVertex_level_le (Nat.le_of_succ_le hd) y)

private lemma vertexToDownBlock_downBlockToVertex {l : ℕ} {c : Fin l → ℕ+} :
    ∀ {d : ℕ} (hd : d ≤ l) (x : DownBlockIdx l c d),
      vertexToDownBlock hd (downBlockToVertex hd x) (downBlockToVertex_level_le hd x) = x
  | 0, _, j => by have hj : j.val < 1 := j.isLt; exact Fin.ext (by simp [vertexToDownBlock]; omega)
  | d + 1, _, Sum.inl j => by
    simp only [vertexToDownBlock, downBlockToVertex, Fin.val_mk, ↓reduceDIte]
    exact congrArg Sum.inl (Fin.ext rfl)
  | d + 1, hd, Sum.inr y => by
    have hne : (downBlockToVertex (Nat.le_of_succ_le hd) y).level.val ≠ d + 1 := by
      have := downBlockToVertex_level_le (Nat.le_of_succ_le hd) y; omega
    simp only [vertexToDownBlock, downBlockToVertex, hne, ↓reduceDIte]
    exact congrArg Sum.inr (vertexToDownBlock_downBlockToVertex (Nat.le_of_succ_le hd) y)

private lemma downBlockToVertex_vertexToDownBlock {l : ℕ} {c : Fin l → ℕ+} :
    ∀ {d : ℕ} (hd : d ≤ l) (v : BalancedTreeVertex l c) (hv : v.level.val ≤ d),
      downBlockToVertex hd (vertexToDownBlock hd v hv) = v
  | 0, _, v, hv => by
    have hv0 : v.level.val = 0 := Nat.eq_zero_of_le_zero hv
    have hiv : v.idx.val < 1 := by
      calc v.idx.val < levelCard l c v.level.val := v.idx.isLt
        _ = 1 := by rw [hv0, levelCard_zero]
    exact BalancedTreeVertex.ext_iff_val.mpr
      ⟨Fin.ext (by simp [downBlockToVertex]; omega), by simp [downBlockToVertex]; omega⟩
  | d + 1, hd, v, hv => by
    by_cases h : v.level.val = d + 1
    · simp only [vertexToDownBlock, h, ↓reduceDIte, downBlockToVertex]
      exact BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext h.symm, by simp⟩
    · simp only [vertexToDownBlock, h, ↓reduceDIte, downBlockToVertex]
      exact downBlockToVertex_vertexToDownBlock (Nat.le_of_succ_le hd) v (by omega)

private def downBlockEquivVertex (l : ℕ) (c : Fin l → ℕ+) :
    DownBlockIdx l c l ≃ BalancedTreeVertex l c where
  toFun := downBlockToVertex le_rfl
  invFun v := vertexToDownBlock le_rfl v (Nat.lt_succ_iff.mp v.level.isLt)
  left_inv := vertexToDownBlock_downBlockToVertex le_rfl
  right_inv v := downBlockToVertex_vertexToDownBlock le_rfl v _

private lemma downBlockToVertex_top_ne {l : ℕ} {c : Fin l → ℕ+} {d : ℕ}
    (hd : d + 1 ≤ l) (i : Fin (levelCard l c (d + 1))) (y : DownBlockIdx l c d) :
    downBlockToVertex hd (Sum.inl i) ≠ downBlockToVertex hd (Sum.inr y) := by
  intro h; have h1 := congrArg (fun v : BalancedTreeVertex l c ↦ v.level.val) h
  have := downBlockToVertex_level_le (Nat.le_of_succ_le hd) y
  change d + 1 = (downBlockToVertex (Nat.le_of_succ_le hd) y).level.val at h1; omega

private lemma levelIncidence_eq_adj_step {l : ℕ} {c : Fin l → ℕ+} (R : Type*) [CommRing R]
    {d : ℕ} (hd : d + 1 ≤ l) (i : Fin (levelCard l c (d + 1))) (j : Fin (levelCard l c d))
    (w : BalancedTreeVertex l c) (hw : w.level.val = d ∧ w.idx.val = j.val) :
    Matrix.levelIncidence (levelCard l c (d + 1)) (levelCard l c d) R[X] i j =
      if (balancedTree l c).Adj (downBlockToVertex hd (Sum.inl i)) w then 1 else 0 := by
  have hpos : 0 < levelCard l c d := levelCard_pos (by omega)
  have hcard : levelCard l c (d + 1) = (c ⟨d, hd⟩ : ℕ) * levelCard l c d := by
    rw [levelCard_succ_of_lt hd, mul_comm]
  set m := i.val
  have hdiv : (m * levelCard l c d) / levelCard l c (d + 1) = m / (c ⟨d, hd⟩ : ℕ) := by
    rw [hcard, Nat.mul_div_mul_right _ _ hpos]
  have hadj : (balancedTree l c).Adj (downBlockToVertex hd (Sum.inl i)) w ↔
      m / (c ⟨d, hd⟩ : ℕ) = j.val := by
    rw [adj_comm, balancedTree_adj_of_succ (by simp [downBlockToVertex, hw.1])]
    simp only [downBlockToVertex, Fin.val_mk, hw.1, hw.2, m]
  rw [Matrix.levelIncidence_apply]
  change (if (m * levelCard l c d) / levelCard l c (d + 1) = j.val then (1 : R[X]) else 0) = _
  rw [hdiv]; by_cases h1 : m / (c ⟨d, hd⟩ : ℕ) = j.val
  · simp only [h1, ↓reduceIte, hadj.mpr h1]
  · simp only [h1, ↓reduceIte, mt hadj.mp h1]

private lemma topStepIncidence_eq_adj {l : ℕ} {c : Fin l → ℕ+} (R : Type*) [CommRing R] :
    ∀ {d : ℕ} (hd : d + 1 ≤ l) (i : Fin (levelCard l c (d + 1))) (y : DownBlockIdx l c d),
      topStepIncidence l c R[X] d i y =
        if (balancedTree l c).Adj (downBlockToVertex hd (Sum.inl i))
            (downBlockToVertex hd (Sum.inr y)) then 1 else 0
  | 0, hd, i, j => by
    have hj : (j : Fin (levelCard l c 0)).val < 1 := j.isLt
    exact levelIncidence_eq_adj_step R hd i j _
      ⟨by simp [downBlockToVertex], by simp [downBlockToVertex]; omega⟩
  | _ + 1, hd, i, Sum.inl j => levelIncidence_eq_adj_step R hd i j _ ⟨rfl, rfl⟩
  | d' + 1, hd, i, Sum.inr z => by
    have hle := downBlockToVertex_level_le (by omega : d' ≤ l) z
    have hnot : ¬ (balancedTree l c).Adj (downBlockToVertex hd (Sum.inl i))
        (downBlockToVertex hd (Sum.inr (Sum.inr z))) := by
      rw [balancedTree_adj_iff]; rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;>
      · have hz : (downBlockToVertex hd (Sum.inr (Sum.inr z))).level.val ≤ d' := hle
        have hi : (downBlockToVertex hd (Sum.inl i)).level.val = d' + 2 := rfl; omega
    rw [ite_eq_right hnot]; rfl

private lemma downCharMat_eq_submatrix_charmatrix (l : ℕ) (c : Fin l → ℕ+) (R : Type*)
    [CommRing R] :
    ∀ {d : ℕ} (hd : d ≤ l),
      downCharMat l c R d Polynomial.X 1 =
        (((balancedTree l c).adjMatrix R).charmatrix).submatrix
          (downBlockToVertex hd) (downBlockToVertex hd)
  | 0, _ => Matrix.ext fun i j ↦ by
    have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt
    have hij : i = j := Fin.ext (by omega)
    subst hij; rw [downCharMat]; simp [Matrix.charmatrix_apply_eq, adjMatrix_apply]
  | d + 1, hd => by
    have ih := downCharMat_eq_submatrix_charmatrix l c R (Nat.le_of_succ_le hd)
    let D₁ : Matrix (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d)
        (Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d) R[X] :=
      Matrix.fromBlocks ((Polynomial.X : R[X]) • 1) (-(1 : R[X]) • topStepIncidence l c R[X] d)
        (-(topStepIncidence l c R[X] d)ᵀ) (downCharMat l c R d Polynomial.X 1)
    change D₁ = (((balancedTree l c).adjMatrix R).charmatrix).submatrix
      (fun x : Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d ↦ downBlockToVertex hd x)
      (fun x : Fin (levelCard l c (d + 1)) ⊕ DownBlockIdx l c d ↦ downBlockToVertex hd x)
    dsimp only [D₁]
    exact Matrix.ext fun u v ↦ by
      rcases u with i | x <;> rcases v with j | y
      · rw [Matrix.fromBlocks_apply₁₁]
        by_cases hij : i = j
        · subst hij; simp [Matrix.charmatrix_apply_eq, adjMatrix_apply]
        · have hne : downBlockToVertex hd (Sum.inl i) ≠ downBlockToVertex hd (Sum.inl j) :=
            fun h ↦ hij (Fin.ext (congrArg (fun v : BalancedTreeVertex l c ↦ v.idx.val) h))
          have hnadj :
              ¬ (balancedTree l c).Adj (downBlockToVertex hd (Sum.inl i))
                  (downBlockToVertex hd (Sum.inl j)) := by
            rw [balancedTree_adj_iff]
            rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;>
            · have h1 : (downBlockToVertex hd (Sum.inl i)).level.val = d + 1 := rfl
              have h2 : (downBlockToVertex hd (Sum.inl j)).level.val = d + 1 := rfl; omega
          simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Matrix.submatrix_apply,
            Matrix.charmatrix_apply_ne _ _ _ hne, adjMatrix_apply, hnadj, ↓reduceIte, map_zero,
            neg_zero]
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, neg_one_mul,
          topStepIncidence_eq_adj R hd i y, Matrix.submatrix_apply,
          Matrix.charmatrix_apply_ne _ _ _ (downBlockToVertex_top_ne hd i y), adjMatrix_apply]
        split_ifs <;> simp
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
          topStepIncidence_eq_adj R hd j x, Matrix.submatrix_apply,
          Matrix.charmatrix_apply_ne _ _ _ (downBlockToVertex_top_ne hd j x).symm, adjMatrix_apply]
        simp only [adj_comm]; split_ifs <;> simp
      · rw [Matrix.fromBlocks_apply₂₂]; exact congrFun (congrFun ih x) y

/-- **Rojo–Soto characteristic polynomial factorization** for the canonical balanced tree
`SimpleGraph.balancedTree l c` over an arbitrary commutative ring `R`. -/
theorem charpoly_adjMatrix_balancedTree (l : ℕ) (c : Fin l → ℕ+) (R : Type*) [CommRing R] :
    ((balancedTree l c).adjMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 1 (l + 1),
        (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  have hreidx :
      ((balancedTree l c).adjMatrix R).charmatrix.reindex
          (downBlockEquivVertex l c).symm (downBlockEquivVertex l c).symm =
        downCharMat l c R l Polynomial.X 1 := by
    rw [downCharMat_eq_submatrix_charmatrix l c R le_rfl]; rfl
  have hdet : ((balancedTree l c).adjMatrix R).charpoly =
      (downCharMat l c R l Polynomial.X 1).det := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self (downBlockEquivVertex l c).symm, hreidx]
  have hmain := det_downCharMat_eq_prod l c R l le_rfl
  simp only [Nat.sub_self, zero_add, balancedTreePoly_one, balancedTreePoly_zero,
    Nat.add_sub_cancel_left] at hmain
  exact hdet.trans hmain

/-- Active-level product form of `SimpleGraph.charpoly_adjMatrix_balancedTree`. -/
theorem charpoly_adjMatrix_balancedTree_eq_prod_activeLevels (l : ℕ) (c : Fin l → ℕ+)
    (R : Type*) [CommRing R] :
    ((balancedTree l c).adjMatrix R).charpoly =
      ∏ j ∈ balancedTreeActiveLevels l c,
        (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  rw [charpoly_adjMatrix_balancedTree, balancedTreeActiveLevels_def]
  refine (Finset.prod_subset (Finset.filter_subset _ _) fun j hj hjf ↦ ?_).symm
  simp only [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hjf; rw [hjf hj, pow_zero]

/-- Split Rojo–Soto characteristic polynomial factorization for `SimpleGraph.balancedTree l c`,
separating `Q_{l + 1}` from the lower factors over `Finset.Ico 1 (l + 1)`. -/
theorem charpoly_adjMatrix_balancedTree_eq_mul_prod (l : ℕ) (c : Fin l → ℕ+) (R : Type*)
    [CommRing R] :
    ((balancedTree l c).adjMatrix R).charpoly =
      balancedTreePoly R l c (l + 1) *
        ∏ j ∈ Finset.Ico 1 (l + 1),
          (balancedTreePoly R l c j) ^ (levelCard l c (l + 1 - j) - levelCard l c (l - j)) := by
  rw [charpoly_adjMatrix_balancedTree, Finset.prod_Icc_succ_top (by omega : 1 ≤ l + 1),
    balancedTreeExp_succ_self, pow_one, mul_comm, ← Finset.Ico_add_one_right_eq_Icc]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    rw [balancedTreeExp_of_le (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2)])

/-- **Rojo–Soto characteristic polynomial factorization** for any finite balanced tree `(G, hG, o)`
over an arbitrary commutative ring `R`. -/
theorem charpoly_adjMatrix_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 1 (l + 1), (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  rw [e.charpoly_adjMatrix_eq R, charpoly_adjMatrix_balancedTree]

/-- Split Rojo–Soto characteristic polynomial factorization for any finite balanced tree
`(G, hG, o)`. -/
theorem charpoly_adjMatrix_of_isBalancedTree_eq_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      balancedTreePoly R l c (l + 1) *
        ∏ j ∈ Finset.Ico 1 (l + 1),
          (balancedTreePoly R l c j) ^ (levelCard l c (l + 1 - j) - levelCard l c (l - j)) := by
  obtain ⟨e⟩ := hbal.nonempty_iso_balancedTree
  rw [e.charpoly_adjMatrix_eq R, charpoly_adjMatrix_balancedTree_eq_mul_prod]

/-- Signed adjacency characteristic polynomial factorization for any finite balanced tree
`(G, hG, o)` over an arbitrary commutative ring `R`. -/
theorem signedAdjCharpoly_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (R : Type*) [CommRing R] :
    G.signedAdjCharpoly R =
      (-1 : R[X]) ^ Fintype.card V *
        ∏ j ∈ Finset.Icc 1 (l + 1), (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  rw [signedAdjCharpoly_eq_neg_one_pow_mul_charpoly, charpoly_adjMatrix_of_isBalancedTree hG hbal R]

/-- Membership characterization for the real adjacency eigenvalues of a finite balanced tree
`(G, hG, o)`: `x` is an eigenvalue of `G` iff `x` is a root of `balancedTreePoly ℝ l c j` for some
active index `j ∈ balancedTreeActiveLevels l c`. -/
theorem mem_range_adjEigenvalues_iff_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) {x : ℝ} :
    x ∈ Set.range G.adjEigenvalues ↔
      ∃ j ∈ balancedTreeActiveLevels l c, (balancedTreePoly ℝ l c j).eval x = 0 := by
  have hmem_roots : x ∈ Set.range G.adjEigenvalues ↔ x ∈ ((G.adjMatrix ℝ).charpoly).roots := by
    rw [G.roots_charpoly_adjMatrix_real]
    simp only [Set.mem_range, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  rw [hmem_roots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
    charpoly_adjMatrix_of_isBalancedTree hG hbal ℝ, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, hj_eval⟩; rw [Finset.mem_Icc] at hj
    by_cases hexp : balancedTreeExp l c j = 0
    · rw [Polynomial.eval_pow, hexp, pow_zero] at hj_eval; exact False.elim (one_ne_zero hj_eval)
    · rw [Polynomial.eval_pow, pow_eq_zero_iff hexp] at hj_eval
      exact ⟨j, mem_balancedTreeActiveLevels_iff.mpr ⟨hj.1, hj.2, Nat.pos_of_ne_zero hexp⟩,
        hj_eval⟩
  · rintro ⟨j, hj, hj_eval⟩; rw [mem_balancedTreeActiveLevels_iff] at hj
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hj.2.1⟩, ?_⟩
    rw [Polynomial.eval_pow, hj_eval, zero_pow (Nat.ne_of_gt hj.2.2)]

/-- Exact distinct real eigenvalue set of a finite balanced tree `(G, hG, o)`: the union of real
root sets of `balancedTreePoly ℝ l c j` over the active levels `j ∈ balancedTreeActiveLevels l c`.
-/
theorem range_adjEigenvalues_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    Set.range G.adjEigenvalues =
      ⋃ j ∈ balancedTreeActiveLevels l c, {x : ℝ | (balancedTreePoly ℝ l c j).eval x = 0} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact mem_range_adjEigenvalues_iff_of_isBalancedTree hG hbal

end RojoSotoFactorization

/-! ### 5. Concrete Positive and Negative Balanced-Tree Witnesses -/

section BalancedTreeWitnesses

/-- Concrete claw witness `l = 1`, `c = ![3]` (`K_{1,3}` on `4` vertices): over every commutative
ring `R`, `((balancedTree 1 ![3]).adjMatrix R).charpoly = (X ^ 2 - 3) * X ^ 2`. -/
theorem charpoly_adjMatrix_balancedTree_one_three (R : Type*) [CommRing R] :
    ((balancedTree 1 ![3]).adjMatrix R).charpoly = (Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2 := by
  rw [charpoly_adjMatrix_balancedTree_eq_mul_prod,
    show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide, Finset.prod_singleton]
  have hQ2 : balancedTreePoly R 1 ![3] 2 = Polynomial.X ^ 2 - 3 := by
    rw [balancedTreePoly_add_two R 1 ![3] (by omega), balancedTreePoly_one, balancedTreePoly_zero]
    simp [pow_two, map_ofNat]
  have hexp : levelCard 1 ![3] (1 + 1 - 1) - levelCard 1 ![3] (1 - 1) = 2 := by
    simp [levelCard_succ_of_lt]
  rw [hQ2, balancedTreePoly_one, hexp]

/-- In the subdivided claw `l = 2`, `c = ![3, 1]`, index `1` is suppressed because `c 1 = 1`. -/
theorem one_notMem_balancedTreeActiveLevels_two_three_one :
    1 ∉ balancedTreeActiveLevels 2 ![3, 1] := by
  rw [mem_balancedTreeActiveLevels_iff_ne_one (by omega) (by omega)]; simp

/-- In the subdivided claw `l = 2`, `c = ![3, 1]`, index `2` is active because `c 0 = 3 ≠ 1`. -/
theorem two_mem_balancedTreeActiveLevels_two_three_one :
    2 ∈ balancedTreeActiveLevels 2 ![3, 1] := by
  rw [mem_balancedTreeActiveLevels_iff_ne_one (by omega) (by omega)]; simp

/-- In the subdivided claw `l = 2`, `c = ![3, 1]`, the top index `3` is active. -/
theorem three_mem_balancedTreeActiveLevels_two_three_one :
    3 ∈ balancedTreeActiveLevels 2 ![3, 1] := succ_mem_balancedTreeActiveLevels 2 ![3, 1]

/-- Concrete subdivided claw witness `l = 2`, `c = ![3, 1]` on `7` vertices: over every
commutative ring `R`,
`((balancedTree 2 ![3, 1]).adjMatrix R).charpoly = (X ^ 3 - 4 * X) * (X ^ 2 - 1) ^ 2`. -/
theorem charpoly_adjMatrix_balancedTree_two_three_one (R : Type*) [CommRing R] :
    ((balancedTree 2 ![3, 1]).adjMatrix R).charpoly =
      (Polynomial.X ^ 3 - 4 * Polynomial.X) * (Polynomial.X ^ 2 - 1) ^ 2 := by
  rw [charpoly_adjMatrix_balancedTree_eq_mul_prod,
    show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide, Finset.prod_pair (by decide)]
  have hQ2 : balancedTreePoly R 2 ![3, 1] 2 = Polynomial.X ^ 2 - 1 := by
    rw [balancedTreePoly_add_two R 2 ![3, 1] (by omega), balancedTreePoly_one,
      balancedTreePoly_zero]; simp [pow_two]
  have hQ3 : balancedTreePoly R 2 ![3, 1] 3 = Polynomial.X ^ 3 - 4 * Polynomial.X := by
    rw [balancedTreePoly_add_two R 2 ![3, 1] (by omega), hQ2, balancedTreePoly_one]
    simp only [Nat.reduceSub, Fin.reduceFinMk, Matrix.cons_val_zero, PNat.val_ofNat,
      Nat.cast_ofNat, map_ofNat]; ring
  have he1 : levelCard 2 ![3, 1] (2 + 1 - 1) - levelCard 2 ![3, 1] (2 - 1) = 0 := by
    simp [levelCard_succ_of_lt]
  have he2 : levelCard 2 ![3, 1] (2 + 1 - 2) - levelCard 2 ![3, 1] (2 - 2) = 2 := by
    simp [levelCard_succ_of_lt]
  rw [hQ3, balancedTreePoly_one, hQ2, he1, he2, pow_zero, one_mul]

/-- Negative witness: `pathGraph 4` rooted at vertex `1` is not a balanced tree of height `2` for
any branching vector `c : Fin 2 → ℕ+`, since vertices `0` and `2` both have `vertexLength = 1`
from `1` yet have `0` and `1` children respectively. -/
theorem not_isBalancedTree_pathGraph_four_one (c : Fin 2 → ℕ+) :
    ¬ (isTree_pathGraph_add_one 3).IsBalancedTree (1 : Fin 4) 2 c := by
  intro hbal
  have hlen0 : (pathGraph 4).vertexLength 1 0 = 1 := by
    rw [vertexLength_def]; exact dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have hch0 : (isTree_pathGraph_add_one 3).children (1 : Fin 4) 0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro w hw; have hadj0w : (pathGraph 4).Adj 0 w := hw.adj
    exact hw.ne_root (by fin_cases w <;> simp [pathGraph_adj] at hadj0w ⊢)
  have hcard0 := (hbal.2 1 0 hlen0).2; rw [hch0, Set.ncard_empty] at hcard0
  exact (c 1).ne_zero hcard0.symm

end BalancedTreeWitnesses

end SimpleGraph
