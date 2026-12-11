/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridDistance

/-!
# Tower Moves on Grid $3$-Colorings

Towers in proper $3$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$, following
[GMP2004, Section 5]. A tower is a straight run of cells $p_0, \dots, p_k$ with
$k \ge 1$ such that, for every $i < k$, the color of $p_{i+1}$ is unique among the colors of the
neighbors of $p_i$, and all neighbors of $p_k$ share one color. The tower move adds the start
difference $c(p_1) - c(p_0)$ to the color of every cell of the tower.

In height coordinates (`Combinatorics.Grid.IsHeightLift`) the heights along a tower change by a
constant slope $s = \pm 1$, every neighbor of $p_i$ off the tower sits at $h(p_i) - s$, and the
tower move shifts every tower height by $-2 s$. The move is therefore a walk of $k + 1$ single-site
recolorings in `ProbabilityTheory.glauberGraph` (recoloring $p_k, \dots, p_0$ in that order), and
it is undone by the reversed tower.

## Main definitions

- `ProbabilityTheory.IsTower`: a tower $p_0, \dots, p_k$ in a coloring.
- `ProbabilityTheory.towerShift`, `ProbabilityTheory.towerMove`: the colorings after recoloring the
  cells $p_j, \dots, p_k$, and the tower move.
- `ProbabilityTheory.towerWalk`, `ProbabilityTheory.length_towerWalk`: the tower move as a walk of
  single-site recolorings.

## Main results

- `ProbabilityTheory.IsTower.height_eq`, `ProbabilityTheory.IsTower.height_adj_of_mem_not_mem`:
  the height profile of a tower.
- `ProbabilityTheory.IsTower.eq_of_start`: a tower is determined by its start cell and start
  color.
- `ProbabilityTheory.IsTower.isHeightLift_towerShift`: the height picture of a partial move.
- `ProbabilityTheory.IsTower.reverse`, `ProbabilityTheory.towerMove_reverse`: the reversed tower
  undoes the move.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

namespace ProbabilityTheory

open Combinatorics.Grid

variable {m n : ℕ}

end ProbabilityTheory

namespace Combinatorics.Grid

variable {m n : ℕ}

/-! ### 1. Colors and heights at the neighbors of a cell -/

section Neighbors

/-- Two neighbors of one cell have the same color if and only if they sit at the same height. -/
theorem IsHeightLift.eq_iff_of_adj {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {u w w' : Fin m × Fin n}
    (hw : (rectGridGraph m n).Adj u w) (hw' : (rectGridGraph m n).Adj u w') :
    c w = c w' ↔ h w = h w' := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), ← hl.emod_three w, ← hl.emod_three w']
  rcases hl.isHeightFn.sub_eq_one_or hw with h1 | h1 <;>
    rcases hl.isHeightFn.sub_eq_one_or hw' with h2 | h2 <;> omega

/-- Two colorings with a common height lift are equal. -/
theorem IsHeightLift.coloring_eq {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hl' : IsHeightLift c' h) : c = c' := by
  ext u
  have h1 := hl.emod_three u
  have h2 := hl'.emod_three u
  omega

end Neighbors

end Combinatorics.Grid

namespace ProbabilityTheory

open Combinatorics.Grid

variable {m n : ℕ}

/-! ### 2. Towers and their height profile -/

section Towers

/-- A *tower* $p_0, \dots, p_k$ in a proper $3$-coloring $c$ of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ ([GMP2004, Section 5]): a straight run of
$k + 1 \ge 2$ cells along which the color of each next cell is unique among the colors of the
neighbors of the current cell, ending at a cell whose neighbors all share one color. -/
structure IsTower (c : (rectGridGraph m n).Coloring (Fin 3)) (p : ℕ → Fin m × Fin n) (k : ℕ) :
    Prop where
  /-- A tower has at least two cells. -/
  one_le : 1 ≤ k
  /-- Consecutive cells of a tower are adjacent. -/
  adj : ∀ i < k, (rectGridGraph m n).Adj (p i) (p (i + 1))
  /-- A tower runs in a straight line. -/
  straight : ∀ i, i + 1 < k →
    ((p i).fst : ℕ) + (p (i + 2)).fst = 2 * (p (i + 1)).fst ∧
      ((p i).snd : ℕ) + (p (i + 2)).snd = 2 * (p (i + 1)).snd
  /-- The color of each next cell is unique among the neighbors of the current cell. -/
  unique : ∀ i < k, ∀ w, (rectGridGraph m n).Adj (p i) w → c w = c (p (i + 1)) → w = p (i + 1)
  /-- All neighbors of the end cell share one color. -/
  last : ∀ w w', (rectGridGraph m n).Adj (p k) w → (rectGridGraph m n).Adj (p k) w' →
    c w = c w'

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- The cells two apart in a tower are distinct. -/
lemma IsTower.ne_add_two (ht : IsTower c p k) {i : ℕ} (hi : i + 1 < k) : p i ≠ p (i + 2) := by
  intro heq
  have hs := ht.straight i hi
  rw [heq] at hs
  have h1 : (p (i + 1)).fst = (p (i + 2)).fst := Fin.ext (by omega)
  have h2 : (p (i + 1)).snd = (p (i + 2)).snd := Fin.ext (by omega)
  exact (rectGridGraph m n).ne_of_adj (ht.adj (i + 1) hi) (Prod.ext h1 h2)

/-- The cells two apart in a tower have distinct colors. -/
lemma IsTower.color_ne_add_two (ht : IsTower c p k) {i : ℕ} (hi : i + 1 < k) :
    c (p i) ≠ c (p (i + 2)) := fun heq ↦
  ht.ne_add_two hi (ht.unique (i + 1) hi (p i) (ht.adj i (by omega)).symm heq)

/-- Along a tower, consecutive heights change by the start slope. -/
theorem IsTower.height_succ_sub (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) {i : ℕ} (hi : i < k) :
    h (p (i + 1)) - h (p i) = h (p 1) - h (p 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    -- restate `i + 1 + 1` as `i + 2` to match `IsTower.color_ne_add_two`
    change h (p (i + 2)) - h (p (i + 1)) = _
    have hprev := ih (by omega)
    have hne := ht.color_ne_add_two (i := i) hi
    have hadj₁ : (rectGridGraph m n).Adj (p (i + 1)) (p i) := (ht.adj i (by omega)).symm
    have hadj₂ : (rectGridGraph m n).Adj (p (i + 1)) (p (i + 2)) := ht.adj (i + 1) hi
    have hneh : h (p i) ≠ h (p (i + 2)) := fun heq ↦ hne ((hl.eq_iff_of_adj hadj₁ hadj₂).mpr heq)
    rcases hl.isHeightFn.sub_eq_one_or hadj₁ with h1 | h1 <;>
      rcases hl.isHeightFn.sub_eq_one_or hadj₂ with h2 | h2 <;> omega

/-- The start slope of a tower is $\pm 1$. -/
lemma IsTower.slope_eq (ht : IsTower c p k) {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) :
    h (p 1) - h (p 0) = 1 ∨ h (p 1) - h (p 0) = -1 := by
  have hadj : (rectGridGraph m n).Adj (p 0) (p 1) := ht.adj 0 ht.one_le
  rcases hl.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;> omega

/-- The heights along a tower: $h(p_i) = h(p_0) + i s$ with $s = h(p_1) - h(p_0)$. -/
theorem IsTower.height_eq (ht : IsTower c p k) {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h)
    {i : ℕ} (hi : i ≤ k) : h (p i) = h (p 0) + i * (h (p 1) - h (p 0)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ht.height_succ_sub hl (i := i) (by omega)
    push_cast
    linarith [ih (by omega)]

/-- A tower visits distinct cells. -/
theorem IsTower.injOn (ht : IsTower c p k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (heq : p i = p j) : i = j := by
  have hl := isHeightLift_heightLift c
  have h1 := ht.height_eq hl hi
  have h2 := ht.height_eq hl hj
  rw [heq] at h1
  rcases ht.slope_eq hl with hs | hs <;> rw [hs] at h1 h2 <;> omega

/-- Two cells of a tower are adjacent only if they are consecutive. -/
theorem IsTower.eq_add_one_or_of_adj (ht : IsTower c p k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hadj : (rectGridGraph m n).Adj (p i) (p j)) : j = i + 1 ∨ i = j + 1 := by
  have hl := isHeightLift_heightLift c
  have h1 := ht.height_eq hl hi
  have h2 := ht.height_eq hl hj
  have h3 := hl.isHeightFn.sub_eq_one_or hadj
  rcases ht.slope_eq hl with hs | hs <;> rw [hs] at h1 h2 <;> omega

/-- A neighbor of a non-final tower cell $p_i$ other than $p_{i+1}$ sits at height $h(p_i) - s$. -/
theorem IsTower.height_adj_of_lt (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) {i : ℕ} (hi : i < k) {w : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj (p i) w) (hw : w ≠ p (i + 1)) :
    h w = h (p i) - (h (p 1) - h (p 0)) := by
  have hnext := ht.adj i hi
  have hne : h w ≠ h (p (i + 1)) := fun heq ↦
    hw (ht.unique i hi w hadj ((hl.eq_iff_of_adj hadj hnext).mpr heq))
  have hsl := ht.height_succ_sub hl hi
  rcases hl.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;>
    rcases hl.isHeightFn.sub_eq_one_or hnext with h2 | h2 <;> omega

/-- Every neighbor of the end cell $p_k$ sits at height $h(p_k) - s$. -/
theorem IsTower.height_adj_last (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) {w : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj (p k) w) :
    h w = h (p k) - (h (p 1) - h (p 0)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := ht.one_le; omega⟩
  have hprev := (ht.adj j (by omega)).symm
  have heq := (hl.eq_iff_of_adj hadj hprev).mp (ht.last w (p j) hadj hprev)
  have hsl := ht.height_succ_sub hl (i := j) (by omega)
  omega

/-- The cells $p_j, \dots, p_k$ of a tower. -/
@[expose] def towerCells (p : ℕ → Fin m × Fin n) (j k : ℕ) : Finset (Fin m × Fin n) :=
  (Finset.Icc j k).image p

/-- Membership in `ProbabilityTheory.towerCells`. -/
lemma mem_towerCells {p : ℕ → Fin m × Fin n} {j k : ℕ} {u : Fin m × Fin n} :
    u ∈ towerCells p j k ↔ ∃ i, j ≤ i ∧ i ≤ k ∧ p i = u := by
  simp [towerCells, and_assoc]

/-- A neighbor $w \notin \{p_j, \dots, p_k\}$ of a cell $a \in \{p_j, \dots, p_k\}$ sits at height
$h(a) - s$. -/
theorem IsTower.height_adj_of_mem_not_mem (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) {j : ℕ} {a w : Fin m × Fin n} (ha : a ∈ towerCells p j k)
    (hadj : (rectGridGraph m n).Adj a w) (hw : w ∉ towerCells p j k) :
    h w = h a - (h (p 1) - h (p 0)) := by
  obtain ⟨i, hji, hik, rfl⟩ := mem_towerCells.mp ha
  rcases Nat.lt_or_ge i k with hlt | hge
  · refine ht.height_adj_of_lt hl hlt hadj fun hwe ↦ hw (mem_towerCells.mpr ⟨i + 1, ?_, ?_, ?_⟩)
    · omega
    · omega
    · exact hwe.symm
  · obtain rfl : i = k := le_antisymm hik hge
    exact ht.height_adj_last hl hadj

/-- **A tower is determined by its start cell and start color.** -/
theorem IsTower.eq_of_start {q : ℕ → Fin m × Fin n} {k' : ℕ} (ht : IsTower c p k)
    (ht' : IsTower c q k') (h0 : p 0 = q 0) (h1 : c (p 1) = c (q 1)) :
    k = k' ∧ ∀ i ≤ k, p i = q i := by
  have hpq1 : p 1 = q 1 :=
    (ht.unique 0 ht.one_le (q 1) (h0 ▸ ht'.adj 0 ht'.one_le) h1.symm).symm
  have key : ∀ i, i ≤ k → i ≤ k' → p i = q i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hik hik'
      match i, ih with
      | 0, _ => exact h0
      | 1, _ => exact hpq1
      | i + 2, ih =>
        have e0 := ih i (by omega) (by omega) (by omega)
        have e1 := ih (i + 1) (by omega) (by omega) (by omega)
        have hs := ht.straight i (by omega)
        have hs' := ht'.straight i (by omega)
        rw [e0, e1] at hs
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hle : ∀ {p q : ℕ → Fin m × Fin n} {k k' : ℕ}, IsTower c p k → IsTower c q k' →
      (∀ i, i ≤ k → i ≤ k' → p i = q i) → k ≤ k' := by
    intro p q k k' ht ht' key
    by_contra hlt
    push Not at hlt
    obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by have := ht'.one_le; omega⟩
    have hj := key j (by omega) (by omega)
    have hj1 := key (j + 1) (by omega) le_rfl
    have hj2 := key (j + 2) (by omega)
    have hadj₁ : (rectGridGraph m n).Adj (q (j + 1)) (q j) := (ht'.adj j (by omega)).symm
    have hadj₂ : (rectGridGraph m n).Adj (q (j + 1)) (p (j + 2)) := hj1 ▸ ht.adj (j + 1) hlt
    have hlast := ht'.last (q j) (p (j + 2)) hadj₁ hadj₂
    have hcolor : c (p j) ≠ c (p (j + 2)) := ht.color_ne_add_two (by omega)
    exact hcolor (hj ▸ hlast)
  have hkk' := hle ht ht' key
  have hk'k := hle ht' ht fun i hi hi' ↦ (key i hi' hi).symm
  exact ⟨le_antisymm hkk' hk'k, fun i hi ↦ key i hi (by omega)⟩

end Towers

/-! ### 3. Partial tower moves -/

section Moves

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- The heights after shifting the cells $p_j, \dots, p_k$ of a tower by $-2 s$. -/
@[expose] def towerShiftHeight (h : Fin m × Fin n → ℤ) (p : ℕ → Fin m × Fin n) (j k : ℕ)
    (u : Fin m × Fin n) : ℤ :=
  if u ∈ towerCells p j k then h u - 2 * (h (p 1) - h (p 0)) else h u

/-- Definitional unfolding of `ProbabilityTheory.towerShiftHeight`. -/
lemma towerShiftHeight_def (h : Fin m × Fin n → ℤ) (p : ℕ → Fin m × Fin n) (j k : ℕ)
    (u : Fin m × Fin n) :
    towerShiftHeight h p j k u =
      if u ∈ towerCells p j k then h u - 2 * (h (p 1) - h (p 0)) else h u := rfl

/-- The colors after recoloring the cells $p_j, \dots, p_k$: each gains the start difference
$c(p_1) - c(p_0)$. -/
@[expose] def towerShiftColor (c : (rectGridGraph m n).Coloring (Fin 3)) (p : ℕ → Fin m × Fin n)
    (j k : ℕ) (u : Fin m × Fin n) : Fin 3 :=
  if u ∈ towerCells p j k then c u + (c (p 1) - c (p 0)) else c u

/-- Definitional unfolding of `ProbabilityTheory.towerShiftColor`. -/
lemma towerShiftColor_def (c : (rectGridGraph m n).Coloring (Fin 3)) (p : ℕ → Fin m × Fin n)
    (j k : ℕ) (u : Fin m × Fin n) :
    towerShiftColor c p j k u =
      if u ∈ towerCells p j k then c u + (c (p 1) - c (p 0)) else c u := rfl

/-- The shifted heights form a height function. -/
theorem IsTower.isHeightFn_towerShiftHeight (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) (j : ℕ) :
    IsHeightFn (rectGridGraph m n) (towerShiftHeight h p j k) := by
  refine isHeightFn_iff.mpr fun a b hadj ↦ ?_
  have hab := isHeightFn_iff.mp hl.isHeightFn hadj
  simp only [towerShiftHeight_def]
  by_cases ha : a ∈ towerCells p j k <;> by_cases hb : b ∈ towerCells p j k
  · rw [ite_eq_left ha, ite_eq_left hb]
    rw [← hab]
    congr 1
    ring
  · rw [ite_eq_left ha, ite_eq_right hb, ht.height_adj_of_mem_not_mem hl ha hadj hb]
    rcases ht.slope_eq hl with hs | hs <;> rw [hs] <;> norm_num
  · rw [ite_eq_right ha, ite_eq_left hb, ht.height_adj_of_mem_not_mem hl hb hadj.symm ha]
    rcases ht.slope_eq hl with hs | hs <;> rw [hs] <;> norm_num
  · rw [ite_eq_right ha, ite_eq_right hb, hab]

/-- The shifted heights reduce modulo $3$ to the shifted colors. -/
theorem IsTower.towerShiftHeight_emod_three (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) (j : ℕ) (u : Fin m × Fin n) :
    towerShiftHeight h p j k u % 3 = ((towerShiftColor c p j k u : ℕ) : ℤ) := by
  simp only [towerShiftHeight_def, towerShiftColor_def]
  split_ifs
  · rw [Fin.val_add, Fin.sub_def]
    push_cast
    have hu := hl.emod_three u
    have h0 := hl.emod_three (p 0)
    have h1 := hl.emod_three (p 1)
    have := (c u).isLt
    have := (c (p 0)).isLt
    have := (c (p 1)).isLt
    rcases ht.slope_eq hl with hs | hs <;> omega
  · exact hl.emod_three u

/-- The coloring after recoloring the cells $p_j, \dots, p_k$ of a tower, $j \le k + 1$:
`ProbabilityTheory.towerShiftColor`, which is proper. -/
@[expose] def towerShift (ht : IsTower c p k) (j : ℕ) : (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (towerShiftColor c p j k) fun {u w} hadj heq ↦ by
    have hl := isHeightLift_heightLift c
    have hu := ht.towerShiftHeight_emod_three hl j u
    have hw := ht.towerShiftHeight_emod_three hl j w
    rw [heq] at hu
    rcases (ht.isHeightFn_towerShiftHeight hl j).sub_eq_one_or hadj with h1 | h1 <;> omega

/-- Pointwise evaluation of `ProbabilityTheory.towerShift`. -/
@[simp]
lemma towerShift_apply (ht : IsTower c p k) (j : ℕ) (u : Fin m × Fin n) :
    towerShift ht j u = towerShiftColor c p j k u := rfl

/-- **Height picture of a partial tower move**: shifting the heights of $p_j, \dots, p_k$ by
$-2 s$ lifts `ProbabilityTheory.towerShift`. -/
theorem IsTower.isHeightLift_towerShift (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) (j : ℕ) :
    IsHeightLift (towerShift ht j) (towerShiftHeight h p j k) :=
  ⟨ht.isHeightFn_towerShiftHeight hl j, ht.towerShiftHeight_emod_three hl j⟩

/-- The *tower move* of a tower: every tower cell gains the start difference $c(p_1) - c(p_0)$. -/
@[expose]
def towerMove (ht : IsTower c p k) : (rectGridGraph m n).Coloring (Fin 3) := towerShift ht 0

/-- Definitional unfolding of `ProbabilityTheory.towerMove`. -/
lemma towerMove_def (ht : IsTower c p k) : towerMove ht = towerShift ht 0 := rfl

/-- Recoloring no cells leaves the coloring unchanged. -/
@[simp]
theorem towerShift_succ_self (ht : IsTower c p k) : towerShift ht (k + 1) = c := by
  ext u
  have hu : u ∉ towerCells p (k + 1) k := fun hu ↦ by
    obtain ⟨i, h1, h2, -⟩ := mem_towerCells.mp hu
    omega
  rw [towerShift_apply, towerShiftColor_def, ite_eq_right hu]

/-- Recoloring one more cell $p_j$ is a single-site recoloring step. -/
theorem IsTower.glauberGraph_adj_towerShift (ht : IsTower c p k) {j : ℕ} (hj : j ≤ k) :
    (glauberGraph m n).Adj (towerShift ht (j + 1)) (towerShift ht j) := by
  have hpj : p j ∈ towerCells p j k := mem_towerCells.mpr ⟨j, le_rfl, hj, rfl⟩
  have hpj' : p j ∉ towerCells p (j + 1) k := fun hmem ↦ by
    obtain ⟨i, h1, h2, h3⟩ := mem_towerCells.mp hmem
    have := ht.injOn h2 hj h3
    omega
  have hδ : c (p 1) - c (p 0) ≠ 0 := sub_ne_zero.mpr (c.valid (ht.adj 0 ht.one_le)).symm
  refine ⟨p j, ?_, fun u hu ↦ ?_⟩
  · simp only [towerShift_apply, towerShiftColor_def, ite_eq_right hpj', ite_eq_left hpj]
    intro heq
    exact hδ (by simpa using heq.symm)
  · simp only [towerShift_apply, towerShiftColor_def]
    have hiff : u ∈ towerCells p (j + 1) k ↔ u ∈ towerCells p j k := by
      simp only [mem_towerCells]
      refine ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, (by omega), h2, h3⟩,
        fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, ?_, h2, h3⟩⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact absurd h3.symm hu
      · omega
    by_cases hmem : u ∈ towerCells p j k
    · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem]
    · rw [ite_eq_right (mt hiff.mp hmem), ite_eq_right hmem]

/-- The walk of single-site recolorings from `ProbabilityTheory.towerShift` at $j$ to the tower
move, recoloring $p_{j-1}, \dots, p_0$ in that order. -/
@[expose] def towerWalkAux (ht : IsTower c p k) :
    (j : ℕ) → j ≤ k + 1 → (glauberGraph m n).Walk (towerShift ht j) (towerMove ht)
  | 0, _ => SimpleGraph.Walk.nil
  | j + 1, hj => SimpleGraph.Walk.cons (ht.glauberGraph_adj_towerShift (by omega))
      (towerWalkAux ht j (by omega))

/-- The length of `ProbabilityTheory.towerWalkAux` at $j$ is $j$. -/
@[simp]
theorem length_towerWalkAux (ht : IsTower c p k) (j : ℕ) (hj : j ≤ k + 1) :
    (towerWalkAux ht j hj).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [towerWalkAux, ih]

/-- **A tower move is a walk of single-site recolorings**, recoloring $p_k, \dots, p_0$ in that
order ([GMP2004, remark after the definition of towers]). -/
@[expose] def towerWalk (ht : IsTower c p k) : (glauberGraph m n).Walk c (towerMove ht) :=
  (towerWalkAux ht (k + 1) le_rfl).copy (towerShift_succ_self ht) rfl

/-- The tower move walk has length $k + 1$, the number of tower cells. -/
@[simp]
theorem length_towerWalk (ht : IsTower c p k) : (towerWalk ht).length = k + 1 := by
  simp [towerWalk]

/-- The recoloring distance of a tower move is at most its length. -/
theorem dist_towerMove_le (ht : IsTower c p k) : (glauberGraph m n).dist c (towerMove ht) ≤ k + 1 :=
  (length_towerWalk ht) ▸ SimpleGraph.dist_le _

end Moves

/-! ### 4. Reversing a tower -/

section Reverse

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- The cells of the reversed tower are the cells of the tower. -/
lemma towerCells_reverse (p : ℕ → Fin m × Fin n) (k : ℕ) :
    towerCells (fun i ↦ p (k - i)) 0 k = towerCells p 0 k := by
  ext u
  simp only [mem_towerCells]
  refine ⟨fun ⟨i, _, h2, h3⟩ ↦ ⟨k - i, (by omega), (by omega), h3⟩,
    fun ⟨i, _, h2, h3⟩ ↦ ⟨k - i, (by omega), (by omega), ?_⟩⟩
  rw [show k - (k - i) = i by omega]
  exact h3

/-- After the tower move, every neighbor $w \ne p_{a-1}$ of a tower cell $p_a$ sits at height
$h'(p_a) + s$, where $h'$ is the shifted height. -/
theorem IsTower.towerShiftHeight_adj (ht : IsTower c p k) {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) {a : ℕ} (ha : a ≤ k) {w : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj (p a) w) (hw : w ≠ p (a - 1)) :
    towerShiftHeight h p 0 k w = towerShiftHeight h p 0 k (p a) + (h (p 1) - h (p 0)) := by
  have hpa : p a ∈ towerCells p 0 k := mem_towerCells.mpr ⟨a, Nat.zero_le _, ha, rfl⟩
  simp only [towerShiftHeight_def, ite_eq_left hpa]
  by_cases hwm : w ∈ towerCells p 0 k
  · rw [ite_eq_left hwm]
    obtain ⟨b, -, hb, rfl⟩ := mem_towerCells.mp hwm
    rcases ht.eq_add_one_or_of_adj ha hb hadj with rfl | rfl
    · linarith [ht.height_succ_sub hl (i := a) (by omega)]
    · exact (hw (by simp)).elim
  · rw [ite_eq_right hwm, ht.height_adj_of_mem_not_mem hl hpa hadj hwm]
    ring

/-- **The reversed tower**: after the move, $p_k, \dots, p_0$ is a tower. -/
theorem IsTower.reverse (ht : IsTower c p k) :
    IsTower (towerMove ht) (fun i ↦ p (k - i)) k := by
  have hl := isHeightLift_heightLift c
  have hl' := ht.isHeightLift_towerShift hl 0
  have hs := ht.slope_eq hl
  refine ⟨ht.one_le, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi w hadj heq ↦ ?_, fun w w' hw hw' ↦ ?_⟩
  · have := (ht.adj (k - (i + 1)) (by omega)).symm
    rwa [show k - (i + 1) + 1 = k - i by omega] at this
  · have := ht.straight (k - (i + 2)) (by omega)
    rw [show k - (i + 2) + 1 = k - (i + 1) by omega, show k - (i + 2) + 2 = k - i by omega] at this
    omega
  · by_contra hne
    have hw := ht.towerShiftHeight_adj hl (a := k - i) (by omega) hadj
      (by rwa [show k - i - 1 = k - (i + 1) by omega])
    have hprev : (rectGridGraph m n).Adj (p (k - i)) (p (k - (i + 1))) := by
      have := (ht.adj (k - (i + 1)) (by omega)).symm
      rwa [show k - (i + 1) + 1 = k - i by omega] at this
    have hp := ht.towerShiftHeight_adj hl (a := k - (i + 1)) (by omega)
      (ht.adj (k - (i + 1)) (by omega)) (by
        intro he
        have := ht.injOn (i := k - (i + 1) + 1) (j := k - (i + 1) - 1) (by omega) (by omega) he
        omega)
    rw [show k - (i + 1) + 1 = k - i by omega] at hp
    have hH := (hl'.eq_iff_of_adj hadj hprev).mp heq
    omega
  · simp only [Nat.sub_self] at hw hw'
    have h1 := ht.towerShiftHeight_adj hl (a := 0) (Nat.zero_le _) hw
      (fun he ↦ (rectGridGraph m n).ne_of_adj hw he.symm)
    have h2 := ht.towerShiftHeight_adj hl (a := 0) (Nat.zero_le _) hw'
      (fun he ↦ (rectGridGraph m n).ne_of_adj hw' he.symm)
    exact (hl'.eq_iff_of_adj hw hw').mpr (h1.trans h2.symm)

/-- **The reversed tower undoes the tower move.** -/
theorem towerMove_reverse (ht : IsTower c p k) : towerMove ht.reverse = c := by
  have hl := isHeightLift_heightLift c
  have hl' := ht.isHeightLift_towerShift hl 0
  have hl'' := ht.reverse.isHeightLift_towerShift hl' 0
  refine hl''.coloring_eq ?_
  convert hl using 1
  funext u
  have hk := ht.one_le
  have hp0 : p 0 ∈ towerCells p 0 k := mem_towerCells.mpr ⟨0, le_rfl, Nat.zero_le _, rfl⟩
  have hpk : p k ∈ towerCells p 0 k := mem_towerCells.mpr ⟨k, Nat.zero_le _, le_rfl, rfl⟩
  have hpk1 : p (k - 1) ∈ towerCells p 0 k :=
    mem_towerCells.mpr ⟨k - 1, Nat.zero_le _, by omega, rfl⟩
  have hsl := ht.height_eq hl (i := k) le_rfl
  have hsl1 := ht.height_eq hl (i := k - 1) (by omega)
  simp only [towerShiftHeight_def, towerCells_reverse, Nat.sub_zero, ite_eq_left hpk,
    ite_eq_left hpk1]
  split_ifs
  · rw [hsl, hsl1, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rfl

end Reverse

end ProbabilityTheory
