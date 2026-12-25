/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Glauber.GlauberGridDrift

/-!
# Drift Near the Disagreement

[GMP2004, Section 6.A], continued: for two proper $3$-colorings of the
$m \times n$ grid that differ exactly at the cell $v$, the coupled proposals at $v$ and at the
neighbors of $v$ together have no excess. With the far cells
(`ProbabilityTheory.auxExcess_nonpos_of_far`) this shows that the coupled chain
`ProbabilityTheory.auxMatrix` does not increase the expected distance in
`SimpleGraph.recoloringGraph`.

## Main definitions

- `ProbabilityTheory.SharesLine`: two cells lie on one common boundary row or boundary column.
- `ProbabilityTheory.gridNbrs`, `ProbabilityTheory.gridRowNbrs`, `ProbabilityTheory.gridColNbrs`:
  the neighbors of a cell, those in its row and those in its column.
- `ProbabilityTheory.nearBound`: the bound on the excess of a proposal at a neighbor of the
  disagreement.

## Main results

- `ProbabilityTheory.card_gridNbrs`: a cell of the grid with $m, n \ge 2$ has $4$, $3$ or $2$
  neighbors, according to how many boundary lines it lies on.
- `ProbabilityTheory.sum_auxExcess_nonpos`: the total excess over all proposals is nonpositive.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators
open Finset Combinatorics.Grid

namespace ProbabilityTheory

variable {m n : ℕ}

/-! ### 1. Neighbors in the grid -/

section Geometry

/-- Two cells lie on one common boundary row or boundary column of the grid. -/
private def SharesLine (w u : Fin m × Fin n) : Prop :=
  ((w.fst : ℕ) = 0 ∧ (u.fst : ℕ) = 0) ∨ ((w.fst : ℕ) + 1 = m ∧ (u.fst : ℕ) + 1 = m) ∨
    ((w.snd : ℕ) = 0 ∧ (u.snd : ℕ) = 0) ∨ ((w.snd : ℕ) + 1 = n ∧ (u.snd : ℕ) + 1 = n)

/-- Definitional unfolding of `ProbabilityTheory.SharesLine`. -/
private lemma sharesLine_def (w u : Fin m × Fin n) :
    SharesLine w u ↔
      ((w.fst : ℕ) = 0 ∧ (u.fst : ℕ) = 0) ∨ ((w.fst : ℕ) + 1 = m ∧ (u.fst : ℕ) + 1 = m) ∨
        ((w.snd : ℕ) = 0 ∧ (u.snd : ℕ) = 0) ∨ ((w.snd : ℕ) + 1 = n ∧ (u.snd : ℕ) + 1 = n) :=
  Iff.rfl

/-- `ProbabilityTheory.SharesLine` is symmetric. -/
private lemma sharesLine_comm (w u : Fin m × Fin n) : SharesLine w u ↔ SharesLine u w := by
  simp only [sharesLine_def]
  tauto

/-- A statement about all indices up to $1$. -/
private lemma forall_le_one {P : ℕ → Prop} : (∀ i ≤ 1, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0 (Nat.zero_le 1), h 1 le_rfl⟩, fun h i hi ↦ by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    exacts [h.left, h.right]⟩

/-- A two-cell run is a boundary run exactly when its cells share a boundary line. -/
private lemma isBoundaryTower_one_iff (p : ℕ → Fin m × Fin n) :
    IsBoundaryTower p 1 ↔ SharesLine (p 0) (p 1) := by
  simp only [isBoundaryTower_def, forall_le_one, sharesLine_def]

/-- The neighbors of a cell of the grid. -/
noncomputable def gridNbrs (w : Fin m × Fin n) : Finset (Fin m × Fin n) := by
  classical
  exact univ.filter fun u ↦ (rectGridGraph m n).Adj w u

/-- Membership in `ProbabilityTheory.gridNbrs`. -/
lemma mem_gridNbrs {w u : Fin m × Fin n} : u ∈ gridNbrs w ↔ (rectGridGraph m n).Adj w u := by
  classical
  simp only [gridNbrs, mem_filter, mem_univ, true_and]

/-- Number of neighbors of an index in a path of length at least $2$. -/
private lemma card_fin_adj (hn : 2 ≤ n) (j : Fin n) :
    #(univ.filter fun j' : Fin n ↦ (j' : ℕ) + 1 = j ∨ (j : ℕ) + 1 = j') =
      if (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n then 1 else 2 := by
  have hj := j.isLt
  by_cases h0 : (j : ℕ) = 0
  · rw [ite_eq_left (Or.inl h0), card_eq_one]
    refine ⟨⟨1, by omega⟩, ?_⟩
    ext j'
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  by_cases h1 : (j : ℕ) + 1 = n
  · rw [ite_eq_left (Or.inr h1), card_eq_one]
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    ext j'
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  rw [ite_eq_right (by tauto), card_eq_two]
  refine ⟨⟨j - 1, by omega⟩, ⟨j + 1, by omega⟩, ?_, ?_⟩
  · simp only [ne_eq, Fin.ext_iff]
    omega
  ext j'
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
  omega

/-- Neighbors in the same row. -/
private noncomputable def gridRowNbrs (w : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  (univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = w.snd ∨ (w.snd : ℕ) + 1 = j).image
    fun j ↦ (w.fst, j)

/-- Neighbors in the same column. -/
private noncomputable def gridColNbrs (w : Fin m × Fin n) : Finset (Fin m × Fin n) :=
  (univ.filter fun i : Fin m ↦ (i : ℕ) + 1 = w.fst ∨ (w.fst : ℕ) + 1 = i).image
    fun i ↦ (i, w.snd)

/-- Membership in `ProbabilityTheory.gridRowNbrs`. -/
private lemma mem_gridRowNbrs {w u : Fin m × Fin n} :
    u ∈ gridRowNbrs w ↔ u.fst = w.fst ∧ ((u.snd : ℕ) + 1 = w.snd ∨ (w.snd : ℕ) + 1 = u.snd) := by
  simp only [gridRowNbrs, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨h, hj⟩
    exact ⟨u.snd, hj, Prod.ext h.symm rfl⟩

/-- Membership in `ProbabilityTheory.gridColNbrs`. -/
private lemma mem_gridColNbrs {w u : Fin m × Fin n} :
    u ∈ gridColNbrs w ↔ u.snd = w.snd ∧ ((u.fst : ℕ) + 1 = w.fst ∨ (w.fst : ℕ) + 1 = u.fst) := by
  simp only [gridColNbrs, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, hi⟩
  · rintro ⟨h, hi⟩
    exact ⟨u.fst, hi, Prod.ext rfl h.symm⟩

/-- The neighbors of a cell are its row neighbors and its column neighbors. -/
private lemma gridNbrs_eq_union (w : Fin m × Fin n) :
    gridNbrs w = gridRowNbrs w ∪ gridColNbrs w := by
  ext u
  rw [mem_gridNbrs, mem_union, mem_gridRowNbrs, mem_gridColNbrs, rectGridGraph_adj_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · exact Or.inr ⟨h.symm, h'.symm⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · exact Or.inr ⟨h.symm, h'.symm⟩

/-- No cell is both a row neighbor and a column neighbor. -/
private lemma disjoint_gridRowNbrs_gridColNbrs (w : Fin m × Fin n) :
    Disjoint (gridRowNbrs w) (gridColNbrs w) := by
  rw [disjoint_left]
  intro u hr hc
  rw [mem_gridRowNbrs] at hr
  rw [mem_gridColNbrs] at hc
  have := congrArg Fin.val hr.left
  have := congrArg Fin.val hc.left
  omega

/-- Number of row neighbors. -/
private lemma card_gridRowNbrs (hn : 2 ≤ n) (w : Fin m × Fin n) :
    #(gridRowNbrs w) = if (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n then 1 else 2 := by
  rw [gridRowNbrs, card_image_of_injective _ fun j j' h ↦ (Prod.ext_iff.mp h).right,
    card_fin_adj hn]

/-- Number of column neighbors. -/
private lemma card_gridColNbrs (hm : 2 ≤ m) (w : Fin m × Fin n) :
    #(gridColNbrs w) = if (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m then 1 else 2 := by
  rw [gridColNbrs, card_image_of_injective _ fun i i' h ↦ (Prod.ext_iff.mp h).left,
    card_fin_adj hm]

/-- **Degrees in the grid.** A cell has $2$ neighbors for each of the two directions, minus one
for each boundary line it lies on. -/
theorem card_gridNbrs (hm : 2 ≤ m) (hn : 2 ≤ n) (w : Fin m × Fin n) :
    #(gridNbrs w) = (if (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m then 1 else 2) +
      (if (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n then 1 else 2) := by
  rw [gridNbrs_eq_union, card_union_of_disjoint (disjoint_gridRowNbrs_gridColNbrs w),
    card_gridRowNbrs hn, card_gridColNbrs hm, add_comm]

open Classical in
/-- **Boundary neighbors.** The neighbors of a cell that share a boundary line with it are its
row neighbors when its row is a boundary row, and its column neighbors when its column is a
boundary column. -/
private theorem card_gridNbrs_sharesLine (hm : 2 ≤ m) (hn : 2 ≤ n) (w : Fin m × Fin n) :
    #((gridNbrs w).filter (SharesLine w)) =
      (if (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m then
        (if (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n then 1 else 2) else 0) +
      (if (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n then
        (if (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m then 1 else 2) else 0) := by
  classical
  rw [gridNbrs_eq_union, filter_union,
    card_union_of_disjoint (disjoint_filter_filter (disjoint_gridRowNbrs_gridColNbrs w))]
  have hrow : ∀ u ∈ gridRowNbrs w, (SharesLine w u ↔
      (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m) := fun u hu ↦ by
    rw [mem_gridRowNbrs] at hu
    have := congrArg Fin.val hu.left
    rw [sharesLine_def]
    omega
  have hcol : ∀ u ∈ gridColNbrs w, (SharesLine w u ↔
      (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n) := fun u hu ↦ by
    rw [mem_gridColNbrs] at hu
    have := congrArg Fin.val hu.left
    rw [sharesLine_def]
    omega
  congr 1
  · by_cases h : (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m
    · rw [filter_true_of_mem fun u hu ↦ (hrow u hu).mpr h, card_gridRowNbrs hn, ite_eq_left h]
    · rw [filter_false_of_mem fun u hu ↦ fun h' ↦ h ((hrow u hu).mp h'), card_empty,
        ite_eq_right h]
  · by_cases h : (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n
    · rw [filter_true_of_mem fun u hu ↦ (hcol u hu).mpr h, card_gridColNbrs hm, ite_eq_left h]
    · rw [filter_false_of_mem fun u hu ↦ fun h' ↦ h ((hcol u hu).mp h'), card_empty,
        ite_eq_right h]

/-- Non-vacuity: two cells of the first row share a line. -/
example : SharesLine (m := 2) (n := 2) (0, 0) (0, 1) := Or.inl ⟨rfl, rfl⟩

end Geometry

/-! ### 2. Proposals that recolor or move next to the disagreement -/

section Near

variable {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)} {v w x : Fin m × Fin n} {col : Fin 3}

/-- Recoloring a cell with its own color changes nothing. -/
lemma glauberStep_self (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) :
    glauberStep c x (c x) = c :=
  glauberStep_eq_self_of_not_isGlauberMove fun h ↦ h.ne_self rfl

/-- The own color of a cell is free for it. -/
private lemma isFreeColor_self (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) :
    IsFreeColor c x (c x) := fun _ hw ↦ c.valid hw

/-- No excess if neither copy accepts. -/
private lemma coupledExcess_zero_zero (d₁₂ d₁ d₂ : ℕ) : coupledExcess 0 0 d₁₂ d₁ d₂ = 0 := by
  simp only [coupledExcess_def, min_self, Nat.cast_zero, zero_mul, sub_self, add_zero]

/-- If the first copy never accepts the proposal, the excess is the threshold of the second
copy times the length of its move. -/
private lemma auxExcess_of_auxAccept_eq_zero (h : auxAccept σ₁ x col = 0) :
    auxExcess σ₁ σ₂ x col = (auxAccept σ₂ x col : ℤ) *
      ((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ₂ (auxResult σ₂ x col) := by
  rw [auxExcess_def, coupledExcess_def, h]
  simp only [Nat.zero_min, Nat.cast_zero, zero_mul, sub_zero, zero_add]

open Classical in
/-- A tower proposal, weighted by the length of its move, is worth at most $(m + n)!$ along a
boundary line and $2 \, (m + n)!$ otherwise. -/
private theorem auxAccept_mul_dist_le {c : (rectGridGraph m n).Coloring (Fin 3)}
    {p : ℕ → Fin m × Fin n} {k : ℕ} (hfree : ¬ IsFreeColor c x col) (hp : IsTowerAt c x col p k) :
    auxAccept c x col * ((rectGridGraph m n).recoloringGraph (Fin 3)).dist c (auxResult c x col) ≤
      (if SharesLine x (p 1) then 1 else 2) * (m + n).factorial := by
  classical
  have hb : IsBoundaryTower p k ↔ SharesLine x (p 1) := by
    rw [hp.left.isBoundaryTower_iff, isBoundaryTower_one_iff, hp.right.left]
  rw [auxAccept_of_isTowerAt hfree hp, auxResult_of_isTowerAt hfree hp, if_congr hb rfl rfl]
  have hd := dist_towerMove_le hp.left
  have hdvd : (k + 1) ∣ (if SharesLine x (p 1) then 1 else 2) * (m + n).factorial :=
    Dvd.dvd.mul_left hp.left.add_one_dvd_factorial _
  calc _ ≤ (if SharesLine x (p 1) then 1 else 2) * (m + n).factorial / (k + 1) * (k + 1) :=
        Nat.mul_le_mul_left _ hd
    _ = _ := Nat.div_mul_cancel hdvd

/-- If the two copies agree at $x$ and are at distance at most $1$, recoloring $x$ with its own
color has no excess. -/
private lemma auxExcess_self_nonpos (hd : ((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ₁ σ₂ ≤
    1) (hx : σ₁ x = σ₂ x) :
    auxExcess σ₁ σ₂ x (σ₁ x) ≤ 0 := by
  have h₂ : IsFreeColor σ₂ x (σ₁ x) := hx ▸ isFreeColor_self σ₂ x
  rw [auxExcess_def, auxAccept_of_isFreeColor (isFreeColor_self σ₁ x),
    auxAccept_of_isFreeColor h₂, auxResult_of_isFreeColor (isFreeColor_self σ₁ x),
    auxResult_of_isFreeColor h₂, glauberStep_self, hx, glauberStep_self]
  exact coupledExcess_self_nonpos hd

variable (hne : σ₁ v ≠ σ₂ v) (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u)
include hne heq

omit hne in
open Classical in
/-- **The proposal at $v$ with the color of $\sigma_1$.** It is a free recoloring in both copies,
and it brings the second copy to the first one. -/
private theorem auxExcess_at_left :
    auxExcess σ₁ σ₂ v (σ₁ v) = -(((if IsGridCorner v then 3 else 4) * (m + n).factorial : ℕ) : ℤ)
    := by
  have h₂ : IsFreeColor σ₂ v (σ₁ v) := fun w hw ↦ by
    rw [← heq w hw.ne']
    exact σ₁.valid hw
  have hr : glauberStep σ₂ v (σ₁ v) = σ₁ := by
    ext u
    rw [glauberStep_apply, ite_eq_left (show ∀ w, (rectGridGraph m n).Adj v w → σ₁ v ≠ σ₂ w
      from h₂)]
    by_cases hu : u = v
    · rw [ite_eq_left hu, hu]
    · rw [ite_eq_right hu, heq u hu]
  rw [auxExcess_def, auxAccept_of_isFreeColor (isFreeColor_self σ₁ v),
    auxAccept_of_isFreeColor h₂, auxResult_of_isFreeColor (isFreeColor_self σ₁ v),
    auxResult_of_isFreeColor h₂, glauberStep_self, hr, coupledExcess_def]
  simp only [min_self, SimpleGraph.dist_self, Nat.cast_zero, zero_sub, mul_neg, mul_one, sub_self,
    zero_mul, add_zero]

/-- All neighbors of $v$ carry the color that is neither $\sigma_1(v)$ nor $\sigma_2(v)$. -/
private lemma color_nbr_eq (hw : (rectGridGraph m n).Adj v w) (h₁ : col ≠ σ₁ v) (h₂ : col ≠ σ₂ v) :
    σ₁ w = col := by
  have hw₂ : σ₁ w ≠ σ₂ v := by
    rw [heq w hw.ne']
    exact σ₂.valid hw.symm
  exact fin_three_eq_of_ne _ _ _ _ hne (σ₁.valid hw.symm) hw₂ h₁ h₂

/-- **The proposal at $v$ with the third color.** If $v$ has two neighbors, it is neither a free
recoloring nor a tower in either copy. -/
private theorem auxExcess_at_third (hm : 2 ≤ m) (hn : 2 ≤ n) (h₁ : col ≠ σ₁ v) (h₂ : col ≠ σ₂ v) :
    auxExcess σ₁ σ₂ v col = 0 := by
  have hcard : 1 < #(gridNbrs v) := by
    rw [card_gridNbrs hm hn]
    split_ifs <;> omega
  obtain ⟨w, hw, w', hw', hww'⟩ := one_lt_card.mp hcard
  rw [mem_gridNbrs] at hw hw'
  have hc : ∀ c : (rectGridGraph m n).Coloring (Fin 3), (∀ u, u ≠ v → σ₁ u = c u) →
      auxAccept c v col = 0 := fun c hc ↦ by
    have hcw : c w = col := (hc w hw.ne').symm.trans (color_nbr_eq hne heq hw h₁ h₂)
    have hcw' : c w' = col := (hc w' hw'.ne').symm.trans (color_nbr_eq hne heq hw' h₁ h₂)
    refine auxAccept_of_not (fun h ↦ h w hw hcw.symm) ?_
    rintro ⟨p, k, hp⟩
    have hp0 := hp.right.left
    have e₁ := hp.left.unique 0 hp.left.one_le w (hp0 ▸ hw) (hcw.trans hp.right.right.symm)
    have e₂ := hp.left.unique 0 hp.left.one_le w' (hp0 ▸ hw') (hcw'.trans hp.right.right.symm)
    exact hww' (e₁.trans e₂.symm)
  rw [auxExcess_def, hc σ₁ fun _ _ ↦ rfl, hc σ₂ heq, coupledExcess_zero_zero]

open Classical in
/-- **A neighbor $w$ of $v$ whose only $\sigma_1(v)$-colored neighbor is $v$.** The proposal
$(w, \sigma_1(v))$ is a tower $w, v$ in $\sigma_1$ and a free recoloring in $\sigma_2$, and both
give the same coloring. -/
private theorem auxExcess_nbr_unique (hw : (rectGridGraph m n).Adj w v)
    (hA : ∀ u, (rectGridGraph m n).Adj w u → u ≠ v → σ₁ u ≠ σ₁ v) :
    auxExcess σ₁ σ₂ w (σ₁ v) ≤ (((if IsGridCorner w then 3 else 4) * (m + n).factorial : ℕ) : ℤ) -
      (((if SharesLine w v then 1 else 2) * (m + n).factorial : ℕ) : ℤ) := by
  have hf₂ : IsFreeColor σ₂ w (σ₁ v) := fun u hu ↦ by
    by_cases huv : u = v
    · rw [huv]
      exact hne
    · rw [← heq u huv]
      exact (hA u hu huv).symm
  have hf₁ : ¬ IsFreeColor σ₁ w (σ₁ v) := fun h ↦ h v hw rfl
  set p : ℕ → Fin m × Fin n := fun i ↦ if i = 0 then w else v with hpdef
  have hp0 : p 0 = w := ite_eq_left rfl
  have hp1 : p 1 = v := ite_eq_right one_ne_zero
  have ht : IsTower σ₁ p 1 :=
    { one_le := le_rfl
      adj := fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [zero_add, hp0, hp1]
        exact hw
      straight := fun i hi ↦ absurd hi (by omega)
      unique := fun i hi u hu hc ↦ by
        obtain rfl : i = 0 := by omega
        rw [zero_add, hp1] at hc ⊢
        rw [hp0] at hu
        by_contra huv
        exact hA u hu huv hc
      last := fun u u' hu hu' ↦ by
        rw [hp1] at hu hu'
        exact color_eq_of_adj_of_adj hne heq hu hu' }
  have hp : IsTowerAt σ₁ w (σ₁ v) p 1 := ⟨ht, hp0, by rw [hp1]⟩
  have hb : IsBoundaryTower p 1 ↔ SharesLine w v := by rw [isBoundaryTower_one_iff, hp0, hp1]
  -- the two moves agree
  have hres : auxResult σ₁ w (σ₁ v) = auxResult σ₂ w (σ₁ v) := by
    rw [auxResult_of_isTowerAt hf₁ hp, auxResult_of_isFreeColor hf₂]
    ext u
    simp only [towerMove_def, towerShift_apply, towerShiftColor_def, hp0, hp1]
    rw [glauberStep_apply, ite_eq_left (show ∀ u', (rectGridGraph m n).Adj w u' → σ₁ v ≠ σ₂ u'
      from hf₂)]
    have hmem : u ∈ towerCells p 0 1 ↔ u = w ∨ u = v := by
      rw [mem_towerCells]
      constructor
      · rintro ⟨i, -, hi, rfl⟩
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        exacts [Or.inl hp0, Or.inr hp1]
      · rintro (rfl | rfl)
        exacts [⟨0, le_rfl, Nat.zero_le 1, hp0⟩, ⟨1, Nat.zero_le 1, le_rfl, hp1⟩]
    by_cases huw : u = w
    · subst huw
      rw [ite_eq_left (hmem.mpr (Or.inl rfl)), ite_eq_left rfl, add_sub_cancel]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left (hmem.mpr (Or.inr rfl)), ite_eq_right huw]
      have hwe : σ₁ w ≠ σ₂ u := by
        rw [heq w hw.ne]
        exact σ₂.valid hw
      rw [fin_three_next (σ₁ w) (σ₂ u) (σ₁ u) hwe.symm hne.symm (σ₁.valid hw).symm]
    · rw [ite_eq_right fun h ↦ (hmem.mp h).elim huw huv, ite_eq_right huw, heq u huv]
  have hF2 : 2 ∣ (m + n).factorial := ht.add_one_dvd_factorial
  have hF := Nat.factorial_pos (m + n)
  set F := (m + n).factorial with hFdef
  set b : ℕ := if SharesLine w v then 1 else 2 with hbdef
  set R : ℕ := (if IsGridCorner w then 3 else 4) * F with hRdef
  have hb12 : b = 1 ∨ b = 2 := by rw [hbdef]; split_ifs <;> simp
  have hR3 : 3 * F ≤ R := by rw [hRdef]; split_ifs <;> omega
  have ha₁ : auxAccept σ₁ w (σ₁ v) * 2 = b * F := by
    rw [auxAccept_of_isTowerAt hf₁ hp, if_congr hb rfl rfl]
    exact Nat.div_mul_cancel (Dvd.dvd.mul_left hF2 _)
  have ha₂ : auxAccept σ₂ w (σ₁ v) = R := auxAccept_of_isFreeColor hf₂
  have hle : auxAccept σ₁ w (σ₁ v) ≤ auxAccept σ₂ w (σ₁ v) := by
    rw [ha₂]
    rcases hb12 with h | h <;> rw [h] at ha₁ <;> omega
  have hd₂ : ((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ₂ (auxResult σ₂ w (σ₁ v)) ≤ 1 := by
    rw [auxResult_of_isFreeColor hf₂]
    refine dist_le_one_of_eq_off (v := w) fun u hu ↦ ?_
    rw [glauberStep_apply, ite_eq_left (show ∀ u', (rectGridGraph m n).Adj w u' → σ₁ v ≠ σ₂ u'
      from hf₂), ite_eq_right hu]
  rw [auxExcess_def, coupledExcess_def, hres, SimpleGraph.dist_self, min_eq_left hle]
  have ha₁' : (auxAccept σ₁ w (σ₁ v) : ℤ) * 2 = b * F := by exact_mod_cast ha₁
  have ha₂' : (auxAccept σ₂ w (σ₁ v) : ℤ) = R := by exact_mod_cast ha₂
  have hle' : (auxAccept σ₁ w (σ₁ v) : ℤ) ≤ auxAccept σ₂ w (σ₁ v) := by exact_mod_cast hle
  have hd₂' : (((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ₂ (auxResult σ₂ w (σ₁ v)) : ℤ) ≤
      1 := by
    exact_mod_cast hd₂
  push_cast
  simp only [mul_neg, mul_one, sub_self, zero_mul, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left hd₂' (sub_nonneg.mpr hle')]

omit hne heq in
/-- A neighbor of $w$ other than $v$ with the color $\sigma_1(v)$ means that the first copy
never accepts the proposal $(w, \sigma_1(v))$. -/
private lemma auxAccept_nbr_eq_zero (hw : (rectGridGraph m n).Adj w v) {u : Fin m × Fin n}
    (hu : (rectGridGraph m n).Adj w u) (huv : u ≠ v) (hcu : σ₁ u = σ₁ v) :
    auxAccept σ₁ w (σ₁ v) = 0 := by
  refine auxAccept_of_not (fun h ↦ h v hw rfl) ?_
  rintro ⟨p, k, hp⟩
  have hp0 := hp.right.left
  have e₁ := hp.left.unique 0 hp.left.one_le v (hp0 ▸ hw) hp.right.right.symm
  have e₂ := hp.left.unique 0 hp.left.one_le u (hp0 ▸ hu) (hcu.trans hp.right.right.symm)
  exact huv (e₂.trans e₁.symm)

open Classical in
/-- **A neighbor $w$ of $v$ with exactly one other $\sigma_1(v)$-colored neighbor $u$.** Only the
second copy can accept the proposal $(w, \sigma_1(v))$, as a tower towards $u$. -/
private theorem auxExcess_nbr_single (hw : (rectGridGraph m n).Adj w v) {u : Fin m × Fin n}
    (hu : (rectGridGraph m n).Adj w u) (huv : u ≠ v) (hcu : σ₁ u = σ₁ v)
    (huniq : ∀ u', (rectGridGraph m n).Adj w u' → u' ≠ v → σ₁ u' = σ₁ v → u' = u) :
    auxExcess σ₁ σ₂ w (σ₁ v) ≤ (((if SharesLine w u then 1 else 2) * (m + n).factorial : ℕ) : ℤ)
    := by
  rw [auxExcess_of_auxAccept_eq_zero (auxAccept_nbr_eq_zero hw hu huv hcu)]
  have hf₂ : ¬ IsFreeColor σ₂ w (σ₁ v) := fun h ↦ h u hu (by rw [← heq u huv, hcu])
  by_cases ht : HasTowerAt σ₂ w (σ₁ v)
  · obtain ⟨p, k, hp⟩ := ht
    have hp0 := hp.right.left
    have hadj : (rectGridGraph m n).Adj w (p 1) := by
      have := hp.left.adj 0 hp.left.one_le
      rwa [zero_add, hp0] at this
    have hp1v : p 1 ≠ v := fun h ↦ hne (by rw [← hp.right.right, h])
    have hp1 : p 1 = u := huniq (p 1) hadj hp1v (by rw [heq _ hp1v, hp.right.right])
    have h := auxAccept_mul_dist_le hf₂ hp
    rw [hp1] at h
    exact_mod_cast h
  · rw [auxAccept_of_not hf₂ ht, Nat.cast_zero, zero_mul]
    positivity

omit hne in
/-- **A neighbor $w$ of $v$ with two other $\sigma_1(v)$-colored neighbors.** Neither copy can
accept the proposal $(w, \sigma_1(v))$. -/
private theorem auxExcess_nbr_two (hw : (rectGridGraph m n).Adj w v) {u u' : Fin m × Fin n}
    (hu : (rectGridGraph m n).Adj w u) (hu' : (rectGridGraph m n).Adj w u') (huv : u ≠ v)
    (hu'v : u' ≠ v) (hcu : σ₁ u = σ₁ v) (hcu' : σ₁ u' = σ₁ v) (huu' : u ≠ u') :
    auxExcess σ₁ σ₂ w (σ₁ v) ≤ 0 := by
  rw [auxExcess_of_auxAccept_eq_zero (auxAccept_nbr_eq_zero hw hu huv hcu)]
  have hf₂ : ¬ IsFreeColor σ₂ w (σ₁ v) := fun h ↦ h u hu (by rw [← heq u huv, hcu])
  have ht : ¬ HasTowerAt σ₂ w (σ₁ v) := by
    rintro ⟨p, k, hp⟩
    have hp0 := hp.right.left
    have e₁ := hp.left.unique 0 hp.left.one_le u (hp0 ▸ hu)
      (by rw [← heq u huv, hcu, hp.right.right])
    have e₂ := hp.left.unique 0 hp.left.one_le u' (hp0 ▸ hu')
      (by rw [← heq u' hu'v, hcu', hp.right.right])
    exact huu' (e₁.trans e₂.symm)
  rw [auxAccept_of_not hf₂ ht, Nat.cast_zero, zero_mul]

end Near

/-! ### 3. Counting the neighbor proposals -/

section Count

open Classical in
/-- Bound on the excess of the proposal $(w, c)$ at a neighbor $w$ of $v$, in terms of the set $S$
of the other neighbors of $w$ colored $c$: the free-recoloring threshold $R$ minus the tower
weight $K_v$ towards $v$ when $S$ is empty, the tower weight towards the one cell of $S$ when
there is one, and $0$ otherwise. -/
private noncomputable def nearBound {ι : Type*} (R Kv F : ℕ) (K : ι → ℕ) (S : Finset ι) : ℤ :=
  if S = ∅ then (R : ℤ) - ((Kv * F : ℕ) : ℤ)
  else if #S = 1 then (((∑ u ∈ S, K u) * F : ℕ) : ℤ) else 0

/-- **The two colors at a neighbor together.** If the other neighbors of $w$ split into the sets
$A$ and $B$ of the two colors, the two bounds add up to at most $(4 - K_v) F$, given the degree
constraints of the grid. -/
private theorem nearBound_add_le {ι : Type*} [DecidableEq ι] {A B : Finset ι} (hAB : Disjoint A B)
    {K : ι → ℕ} (hK : ∀ u, 1 ≤ K u ∧ K u ≤ 2) {R Kv F : ℕ} (hKv : 1 ≤ Kv ∧ Kv ≤ 2)
    (hR : R ≤ 4 * F) (h0 : 1 ≤ #(A ∪ B))
    (h1 : #(A ∪ B) = 1 → R + (∑ u ∈ A ∪ B, K u) * F ≤ 4 * F)
    (h2 : #(A ∪ B) = 2 → (∑ u ∈ A ∪ B, K u) + Kv ≤ 4) :
    nearBound R Kv F K A + nearBound R Kv F K B ≤ (4 - (Kv : ℤ)) * F := by
  classical
  have hF : (0 : ℤ) ≤ F := by positivity
  rw [card_union_of_disjoint hAB] at h0 h1 h2
  rw [sum_union hAB] at h1 h2
  have hs : ∀ S : Finset ι, #S = 1 → 1 ≤ ∑ u ∈ S, K u ∧ ∑ u ∈ S, K u ≤ 2 := fun S hS ↦ by
    obtain ⟨u, rfl⟩ := card_eq_one.mp hS
    rw [sum_singleton]
    exact hK u
  have hs0 : ∀ S : Finset ι, #S = 0 → ∑ u ∈ S, K u = 0 := fun S hS ↦ by
    rw [card_eq_zero.mp hS, sum_empty]
  have hz : ∀ S : Finset ι, S = ∅ ↔ #S = 0 := fun S ↦ card_eq_zero.symm
  simp only [nearBound, hz]
  obtain ⟨hKv1, hKv2⟩ := hKv
  have hR' : (R : ℤ) ≤ 4 * F := by exact_mod_cast hR
  rcases (show #A = 0 ∨ #A = 1 ∨ 2 ≤ #A by omega) with hA | hA | hA <;>
    rcases (show #B = 0 ∨ #B = 1 ∨ 2 ≤ #B by omega) with hB | hB | hB
  · omega
  · have h := h1 (by omega)
    rw [hs0 A hA, zero_add] at h
    have h' : (R : ℤ) + (∑ u ∈ B, K u : ℕ) * F ≤ 4 * F := by exact_mod_cast h
    rw [ite_eq_left hA, ite_eq_right (show ¬ #B = 0 by omega), ite_eq_left hB]
    push_cast
    linarith
  · rw [ite_eq_left hA, ite_eq_right (show ¬ #B = 0 by omega),
      ite_eq_right (show ¬ #B = 1 by omega)]
    push_cast
    linarith
  · have h := h1 (by omega)
    rw [hs0 B hB, add_zero] at h
    have h' : (R : ℤ) + (∑ u ∈ A, K u : ℕ) * F ≤ 4 * F := by exact_mod_cast h
    rw [ite_eq_left hB, ite_eq_right (show ¬ #A = 0 by omega), ite_eq_left hA]
    push_cast
    linarith
  · have h := h2 (by omega)
    have h' : ((∑ u ∈ A, K u : ℕ) : ℤ) + (∑ u ∈ B, K u : ℕ) + Kv ≤ 4 := by exact_mod_cast h
    rw [ite_eq_right (show ¬ #A = 0 by omega), ite_eq_left hA,
      ite_eq_right (show ¬ #B = 0 by omega), ite_eq_left hB]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h' hF]
  · have h := (hs A hA).right
    have h' : ((∑ u ∈ A, K u : ℕ) : ℤ) ≤ 2 := by exact_mod_cast h
    have hKv' : (Kv : ℤ) ≤ 2 := by exact_mod_cast hKv2
    rw [ite_eq_right (show ¬ #A = 0 by omega), ite_eq_left hA,
      ite_eq_right (show ¬ #B = 0 by omega), ite_eq_right (show ¬ #B = 1 by omega)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show ((∑ u ∈ A, K u : ℕ) : ℤ) ≤ 4 - Kv by linarith) hF]
  · rw [ite_eq_left hB, ite_eq_right (show ¬ #A = 0 by omega),
      ite_eq_right (show ¬ #A = 1 by omega)]
    push_cast
    linarith
  · have h := (hs B hB).right
    have hKv' : (Kv : ℤ) ≤ 2 := by exact_mod_cast hKv2
    rw [ite_eq_right (show ¬ #B = 0 by omega), ite_eq_left hB,
      ite_eq_right (show ¬ #A = 0 by omega), ite_eq_right (show ¬ #A = 1 by omega)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show ((∑ u ∈ B, K u : ℕ) : ℤ) ≤ 4 - Kv by
      have : ((∑ u ∈ B, K u : ℕ) : ℤ) ≤ 2 := by exact_mod_cast h
      linarith) hF]
  · have hKv' : (Kv : ℤ) ≤ 2 := by exact_mod_cast hKv2
    rw [ite_eq_right (show ¬ #A = 0 by omega), ite_eq_right (show ¬ #A = 1 by omega),
      ite_eq_right (show ¬ #B = 0 by omega), ite_eq_right (show ¬ #B = 1 by omega)]
    nlinarith

open Classical in
/-- **Degrees and boundary weights in the grid.** For $m, n \ge 2$, a cell has $4$ neighbors
none of which shares a boundary line with it, or $3$ neighbors two of which do, or it is a corner
with $2$ neighbors that both do. The sum counts $1$ for a neighbor on a common boundary line and
$2$ otherwise. -/
private theorem gridNbrs_cases (hm : 2 ≤ m) (hn : 2 ≤ n) (w : Fin m × Fin n) :
    (#(gridNbrs w) = 4 ∧ ∑ u ∈ gridNbrs w, (if SharesLine w u then 1 else 2) = 8 ∧
        ¬ IsGridCorner w) ∨
      (#(gridNbrs w) = 3 ∧ ∑ u ∈ gridNbrs w, (if SharesLine w u then 1 else 2) = 4 ∧
        ¬ IsGridCorner w) ∨
      (#(gridNbrs w) = 2 ∧ ∑ u ∈ gridNbrs w, (if SharesLine w u then 1 else 2) = 2 ∧
        IsGridCorner w) := by
  have hsum : ∑ u ∈ gridNbrs w, (if SharesLine w u then 1 else 2) +
      #((gridNbrs w).filter (SharesLine w)) = 2 * #(gridNbrs w) := by
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      ← card_filter_add_card_filter_not (s := gridNbrs w) (SharesLine w)]
    ring
  have hc := card_gridNbrs hm hn w
  have hs := card_gridNbrs_sharesLine hm hn w
  rw [isGridCorner_def]
  by_cases hr : (w.fst : ℕ) = 0 ∨ (w.fst : ℕ) + 1 = m <;>
    by_cases hk : (w.snd : ℕ) = 0 ∨ (w.snd : ℕ) + 1 = n <;>
    simp only [hr, hk, ↓reduceIte] at hc hs <;> omega

end Count

/-! ### 4. The total excess -/

section Total

variable {σ₁ σ₂ : (rectGridGraph m n).Coloring (Fin 3)} {v w : Fin m × Fin n}

open Classical in
/-- The excess of $(w, \sigma_1(v))$ at a neighbor $w$ of $v$ is at most
`ProbabilityTheory.nearBound` of the other neighbors of $w$ colored $\sigma_1(v)$. -/
private theorem auxExcess_nbr_le (hne : σ₁ v ≠ σ₂ v) (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u)
    (hw : (rectGridGraph m n).Adj w v) :
    auxExcess σ₁ σ₂ w (σ₁ v) ≤
      nearBound ((if IsGridCorner w then 3 else 4) * (m + n).factorial)
        (if SharesLine w v then 1 else 2) (m + n).factorial
        (fun u ↦ if SharesLine w u then 1 else 2)
        (((gridNbrs w).erase v).filter fun u ↦ σ₁ u = σ₁ v) := by
  set A := ((gridNbrs w).erase v).filter fun u ↦ σ₁ u = σ₁ v with hAdef
  have hmem : ∀ u, u ∈ A ↔ (rectGridGraph m n).Adj w u ∧ u ≠ v ∧ σ₁ u = σ₁ v := fun u ↦ by
    rw [hAdef, mem_filter, mem_erase, mem_gridNbrs]
    tauto
  rw [nearBound]
  by_cases h0 : A = ∅
  · rw [ite_eq_left h0]
    refine auxExcess_nbr_unique hne heq hw fun u hu huv hc ↦ ?_
    have hu' : u ∈ A := (hmem u).mpr ⟨hu, huv, hc⟩
    rw [h0] at hu'
    exact absurd hu' (by simp)
  rw [ite_eq_right h0]
  by_cases h1 : #A = 1
  · rw [ite_eq_left h1]
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have hu' := (hmem u).mp (by rw [hu]; exact mem_singleton_self u)
    rw [hu, sum_singleton]
    refine auxExcess_nbr_single hne heq hw hu'.left hu'.right.left hu'.right.right
      fun u' h₁ h₂ h₃ ↦ ?_
    have : u' ∈ A := (hmem u').mpr ⟨h₁, h₂, h₃⟩
    rw [hu] at this
    exact mem_singleton.mp this
  rw [ite_eq_right h1]
  have h2 : 1 < #A := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    omega
  obtain ⟨u, hu, u', hu', huu'⟩ := one_lt_card.mp h2
  rw [hmem] at hu hu'
  exact auxExcess_nbr_two heq hw hu.left hu'.left hu.right.left hu'.right.left
    hu.right.right hu'.right.right huu'

/-- A sum over the three colors is at most its two terms at $a$ and $b$ when the third term is
nonpositive. -/
private lemma sum_fin_three_le {a b : Fin 3} (hab : a ≠ b) (g : Fin 3 → ℤ)
    (hg : ∀ c, c ≠ a → c ≠ b → g c ≤ 0) : ∑ c, g c ≤ g a + g b := by
  have h : ∀ c, g c ≤ (if c = a then g c else 0) + (if c = b then g c else 0) := fun c ↦ by
    by_cases ha : c = a
    · subst ha
      rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
    · by_cases hb : c = b
      · rw [ite_eq_right ha, ite_eq_left hb, zero_add]
      · rw [ite_eq_right ha, ite_eq_right hb, add_zero]
        exact hg c ha hb
  calc ∑ c, g c ≤ ∑ c, ((if c = a then g c else 0) + (if c = b then g c else 0)) :=
        sum_le_sum fun c _ ↦ h c
    _ = g a + g b := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ a),
          ite_eq_left (mem_univ b)]

open Classical in
/-- **[GMP2004, Section 6.A].** For two proper $3$-colorings of the grid with
$m, n \ge 2$ that differ exactly at $v$, the excesses of all proposals of the coupled chain add up
to at most $0$: the two free recolorings at $v$ that merge the copies pay for the proposals at
the neighbors of $v$, and the other proposals have no excess. -/
theorem sum_auxExcess_nonpos (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : σ₁ v ≠ σ₂ v)
    (heq : ∀ u, u ≠ v → σ₁ u = σ₂ u) : ∑ x, ∑ col, auxExcess σ₁ σ₂ x col ≤ 0 := by
  have heq' : ∀ u, u ≠ v → σ₂ u = σ₁ u := fun u hu ↦ (heq u hu).symm
  have hd : ((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ₁ σ₂ ≤ 1 := dist_le_one_of_eq_off
      heq
  have hF := Nat.factorial_pos (m + n)
  set F := (m + n).factorial with hFdef
  set f : Fin m × Fin n → ℤ := fun x ↦ ∑ col, auxExcess σ₁ σ₂ x col with hfdef
  -- the far cells contribute nothing
  have hsplit : ∑ x, f x ≤ f v + ∑ w ∈ gridNbrs v, f w := by
    have h : ∀ x, f x ≤ (if x = v then f x else 0) + (if x ∈ gridNbrs v then f x else 0) := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        rw [ite_eq_left rfl,
          ite_eq_right fun h ↦ (rectGridGraph m n).irrefl (mem_gridNbrs.mp h), add_zero]
      · by_cases hx : x ∈ gridNbrs v
        · rw [ite_eq_right hxv, ite_eq_left hx, zero_add]
        · rw [ite_eq_right hxv, ite_eq_right hx, add_zero]
          exact sum_nonpos fun col _ ↦ auxExcess_nonpos_of_far hne heq hxv
            fun h ↦ hx (mem_gridNbrs.mpr h.symm)
    calc ∑ x, f x ≤ ∑ x, ((if x = v then f x else 0) + (if x ∈ gridNbrs v then f x else 0)) :=
          sum_le_sum fun x _ ↦ h x
      _ = f v + ∑ w ∈ gridNbrs v, f w := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ v), sum_ite_mem, univ_inter]
  -- the cell `v`
  set R : ℕ := (if IsGridCorner v then 3 else 4) * F with hRdef
  have hfv : f v ≤ -(2 * (R : ℤ)) := by
    refine (sum_fin_three_le hne _ fun c h₁ h₂ ↦ (auxExcess_at_third hne heq hm hn h₁ h₂).le).trans
      ?_
    rw [auxExcess_at_left heq, auxExcess_comm σ₁ σ₂ v (σ₂ v), auxExcess_at_left heq']
    linarith
  -- the neighbors of `v`
  have hfw : ∀ w ∈ gridNbrs v,
      f w ≤ (4 - ((if SharesLine v w then 1 else 2 : ℕ) : ℤ)) * F := by
    intro w hwm
    have hvw := mem_gridNbrs.mp hwm
    have hw := hvw.symm
    have hwv : w ≠ v := hvw.ne'
    have hwmem : v ∈ gridNbrs w := mem_gridNbrs.mpr hw
    refine (sum_fin_three_le hne _ fun c h₁ h₂ ↦ ?_).trans ?_
    · rw [← color_nbr_eq hne heq hvw h₁ h₂]
      exact auxExcess_self_nonpos hd (heq w hwv)
    rw [auxExcess_comm σ₁ σ₂ w (σ₂ v)]
    refine (add_le_add (auxExcess_nbr_le hne heq hw) (auxExcess_nbr_le (Ne.symm hne) heq' hw)).trans
      ?_
    rw [if_congr (sharesLine_comm v w) rfl rfl]
    set N' := (gridNbrs w).erase v with hN'def
    set A := N'.filter fun u ↦ σ₁ u = σ₁ v with hAdef
    set B := N'.filter fun u ↦ σ₂ u = σ₂ v with hBdef
    have hAB : Disjoint A B := by
      rw [hAdef, hBdef, disjoint_filter]
      intro u hu h₁ h₂
      apply hne
      rw [← h₁, ← h₂, heq u (mem_erase.mp hu).left]
    have hunion : A ∪ B = N' := by
      rw [hAdef, hBdef, ← filter_or]
      refine filter_true_of_mem fun u hu ↦ ?_
      obtain ⟨huv, hu'⟩ := mem_erase.mp hu
      have hwu := mem_gridNbrs.mp hu'
      by_contra hc
      push Not at hc
      have hwe : σ₁ w ≠ σ₂ v := by
        rw [heq w hwv]
        exact σ₂.valid hw
      have hue : σ₁ u ≠ σ₂ v := by
        rw [heq u huv]
        exact hc.right
      exact σ₁.valid hwu (fin_three_eq_of_ne _ _ _ _ hne (σ₁.valid hw) hwe hc.left hue)
    set Kv : ℕ := if SharesLine w v then 1 else 2 with hKvdef
    have hKv : 1 ≤ Kv ∧ Kv ≤ 2 := by
      rw [hKvdef]
      split_ifs <;> omega
    set S' := ∑ u ∈ N', (if SharesLine w u then 1 else 2) with hS'def
    have hcard := card_erase_add_one hwmem
    have hsum := sum_erase_add (gridNbrs w) (fun u ↦ if SharesLine w u then 1 else 2) hwmem
    rw [← hN'def, ← hS'def] at hsum
    rw [← hN'def] at hcard
    refine nearBound_add_le hAB (fun u ↦ by split_ifs <;> omega) hKv
      (by split_ifs <;> omega) ?_ ?_ ?_ <;> rw [hunion]
    · rcases gridNbrs_cases hm hn w with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> omega
    · intro h1
      rcases gridNbrs_cases hm hn w with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ | ⟨hc, hs, hcor⟩
      · omega
      · omega
      · rw [ite_eq_left hcor, ← hS'def]
        have hS1 : S' ≤ 1 := by omega
        nlinarith
    · intro h2
      rw [← hS'def]
      rcases gridNbrs_cases hm hn w with ⟨hc, -, -⟩ | ⟨hc, hs, -⟩ | ⟨hc, -, -⟩ <;> omega
  -- adding up
  have hsumv : ∑ w ∈ gridNbrs v, (4 - ((if SharesLine v w then 1 else 2 : ℕ) : ℤ)) * F ≤
      2 * R := by
    rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, hRdef]
    rcases gridNbrs_cases hm hn v with ⟨hc, hs, hcor⟩ | ⟨hc, hs, hcor⟩ | ⟨hc, hs, hcor⟩ <;>
      rw [hc, hs]
    · rw [ite_eq_right hcor]
      push_cast
      linarith
    · rw [ite_eq_right hcor]
      push_cast
      linarith
    · rw [ite_eq_left hcor]
      push_cast
      linarith
  calc ∑ x, f x ≤ f v + ∑ w ∈ gridNbrs v, f w := hsplit
    _ ≤ -(2 * (R : ℤ)) +
        ∑ w ∈ gridNbrs v, (4 - ((if SharesLine v w then 1 else 2 : ℕ) : ℤ)) * F :=
        add_le_add hfv (sum_le_sum hfw)
    _ ≤ 0 := by linarith

/-- **No drift between neighbors.** For $m, n \ge 2$, two copies of the chain with tower moves
started at colorings joined by a Glauber move end, summed over all seeds, at total distance at
most the number of seeds. -/
private theorem sum_dist_auxStep_le_of_adj (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj σ₁ σ₂) :
    (∑ θ : AuxSeed m n, (((rectGridGraph m n).recoloringGraph (Fin 3)).dist (auxStep σ₁ θ) (auxStep
        σ₂ θ) : ℝ)) ≤
      Fintype.card (AuxSeed m n) := by
  obtain ⟨v, hne, heq⟩ := SimpleGraph.recoloringGraph_adj_iff_exists_ne.mp h
  have h₁ := sum_dist_auxStep_le (SimpleGraph.dist_eq_one_iff_adj.mpr h)
  have h₂ := sum_auxExcess_nonpos hm hn hne heq
  have h₃ : (∑ θ : AuxSeed m n, (((rectGridGraph m n).recoloringGraph (Fin 3)).dist (auxStep σ₁ θ)
      (auxStep σ₂ θ) : ℤ)) ≤
      Fintype.card (AuxSeed m n) := by linarith
  exact_mod_cast h₃

/-- **Drift bound ([GMP2004, Section 6.A]).** For $m, n \ge 2$, the coupled chain
with tower moves does not increase the expected distance in `SimpleGraph.recoloringGraph`. -/
theorem sum_dist_auxStep_le_mul (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ τ : (rectGridGraph m n).Coloring (Fin 3)) :
    (∑ θ : AuxSeed m n, (((rectGridGraph m n).recoloringGraph (Fin 3)).dist (auxStep σ θ) (auxStep τ
        θ) : ℝ)) ≤
      Fintype.card (AuxSeed m n) * ((rectGridGraph m n).recoloringGraph (Fin 3)).dist σ τ :=
  sum_dist_seed_le_of_adj recoloringGraph_rectGridGraph_connected auxStep
    (fun _ _ h ↦ sum_dist_auxStep_le_of_adj hm hn h) σ τ

end Total

end ProbabilityTheory
