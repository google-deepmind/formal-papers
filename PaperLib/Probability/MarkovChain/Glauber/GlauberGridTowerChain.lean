/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Glauber.GlauberGridTower
public import PaperLib.Probability.MarkovChain.SeedCoupling

/-!
# The Goldberg–Martin–Paterson Chain with Tower Moves

The auxiliary chain $\widetilde{M}$ of [GMP2004, Section 5] on proper
$3$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$. One step picks a cell $x$, a color
$c$ and a threshold $u$ uniformly. If no neighbor of $x$ has color $c$, the chain recolors $x$
with $c$ with probability $p_x / 4$, where $p_x = 3/4$ at a corner and $p_x = 1$ elsewhere. If
instead there is a tower with start cell $x$ and start color $c$ of length $t$, the chain performs
the tower move with probability $1 / (16 t)$ for a boundary tower and $1 / (8 t)$ otherwise. The
factor $1/4$ is the laziness of the paper's chain. All probabilities share the denominator
$16 \, (m + n)!$, and the threshold $u$ is common to all states, so the chain is seed-driven
(`ProbabilityTheory.seedMatrix`) and running two copies with the same seed is the coupling of
[GMP2004, Section 6].

## Main definitions

- `ProbabilityTheory.IsTowerAt`, `ProbabilityTheory.HasTowerAt`: towers with a given start cell and
  start color; `ProbabilityTheory.HasTowerAt.unique` shows they are unique.
- `ProbabilityTheory.towerMoveAt`: the tower move for a start cell and color, if any.
- `ProbabilityTheory.auxAccept`, `ProbabilityTheory.auxStep`: acceptance threshold and one step.
- `ProbabilityTheory.auxMatrix`: transition matrix of the chain.

## Main results

- `ProbabilityTheory.isStochasticMatrix_auxMatrix`, `ProbabilityTheory.isSymm_auxMatrix`:
  row-stochasticity and symmetry, so the uniform distribution is reversible.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators Matrix
open Finset Combinatorics.Grid

namespace ProbabilityTheory

variable {m n : ℕ}

/-! ### 1. Towers with a given start -/

section TowerAt

/-- `p` and `k` form a tower of `c` with start cell `x` and start color `col`. -/
@[expose] def IsTowerAt (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) (col : Fin 3)
    (p : ℕ → Fin m × Fin n) (k : ℕ) : Prop :=
  IsTower c p k ∧ p 0 = x ∧ c (p 1) = col

/-- Definitional unfolding of `ProbabilityTheory.IsTowerAt`. -/
lemma isTowerAt_def (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) (col : Fin 3)
    (p : ℕ → Fin m × Fin n) (k : ℕ) :
    IsTowerAt c x col p k ↔ IsTower c p k ∧ p 0 = x ∧ c (p 1) = col := Iff.rfl

/-- The coloring `c` has a tower with start cell `x` and start color `col`. -/
@[expose]
def HasTowerAt (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) (col : Fin 3) :
    Prop :=
  ∃ p k, IsTowerAt c x col p k

/-- Definitional unfolding of `ProbabilityTheory.HasTowerAt`. -/
lemma hasTowerAt_def (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : HasTowerAt c x col ↔ ∃ p k, IsTowerAt c x col p k := Iff.rfl

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {x : Fin m × Fin n} {col : Fin 3}

/-- The cells of a chosen tower with the given start. -/
noncomputable def HasTowerAt.path (h : HasTowerAt c x col) : ℕ → Fin m × Fin n :=
  Classical.choose h

/-- The index $k$ of the end cell of a chosen tower with the given start; the length is
$k + 1$. -/
noncomputable def HasTowerAt.len (h : HasTowerAt c x col) : ℕ :=
  Classical.choose (Classical.choose_spec h)

/-- The chosen tower is a tower with the given start. -/
theorem HasTowerAt.spec (h : HasTowerAt c x col) : IsTowerAt c x col h.path h.len :=
  Classical.choose_spec (Classical.choose_spec h)

/-- **Uniqueness of towers.** Every tower with the given start agrees with the chosen one. -/
theorem HasTowerAt.unique (h : HasTowerAt c x col) {q : ℕ → Fin m × Fin n} {k : ℕ}
    (hq : IsTowerAt c x col q k) : k = h.len ∧ ∀ i ≤ k, q i = h.path i := by
  obtain ⟨hk, hi⟩ := hq.left.eq_of_start h.spec.left (hq.right.left.trans h.spec.right.left.symm)
    (hq.right.right.trans h.spec.right.right.symm)
  exact ⟨hk, hi⟩

/-- Tower moves depend only on the coloring, the end index and the cells $p_0, \dots, p_k$. -/
theorem towerMove_congr {d : (rectGridGraph m n).Coloring (Fin 3)} {p q : ℕ → Fin m × Fin n}
    {k k' : ℕ} (hp : IsTower c p k) (hq : IsTower d q k') (hcd : c = d) (hk : k = k')
    (h : ∀ i ≤ k, p i = q i) : towerMove hp = towerMove hq := by
  subst hcd hk
  have hcells : towerCells p 0 k = towerCells q 0 k := by
    ext u
    simp only [mem_towerCells]
    exact ⟨fun ⟨i, h0, hik, hu⟩ ↦ ⟨i, h0, hik, (h i hik) ▸ hu⟩,
      fun ⟨i, h0, hik, hu⟩ ↦ ⟨i, h0, hik, (h i hik).symm ▸ hu⟩⟩
  ext u
  simp only [towerMove_def, towerShift_apply, towerShiftColor_def, hcells,
    h 0 (Nat.zero_le k), h 1 hp.one_le]

/-- The cells of a tower form an arithmetic progression: $p_i = p_0 + i \, (p_1 - p_0)$ in both
coordinates. -/
theorem IsTower.coord_eq {p : ℕ → Fin m × Fin n} {k : ℕ} (ht : IsTower c p k) (i : ℕ)
    (hi : i ≤ k) :
    ((p i).fst : ℤ) = (p 0).fst + i * (((p 1).fst : ℤ) - (p 0).fst) ∧
      ((p i).snd : ℤ) = (p 0).snd + i * (((p 1).snd : ℤ) - (p 0).snd) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih, hi with
    | 0, _, _ => simp
    | 1, _, _ => constructor <;> ring
    | j + 2, ih, hi =>
      obtain ⟨hs1, hs2⟩ := ht.straight j (by omega)
      obtain ⟨hj1, hj2⟩ := ih j (by omega) (by omega)
      obtain ⟨hk1, hk2⟩ := ih (j + 1) (by omega) (by omega)
      have e1 : ((p j).fst : ℤ) + (p (j + 2)).fst = 2 * (p (j + 1)).fst := by exact_mod_cast hs1
      have e2 : ((p j).snd : ℤ) + (p (j + 2)).snd = 2 * (p (j + 1)).snd := by exact_mod_cast hs2
      push_cast at hk1 hk2 ⊢
      exact ⟨by linear_combination e1 - hj1 + 2 * hk1, by linear_combination e2 - hj2 + 2 * hk2⟩

/-- **Towers are short**: a tower runs along one row or column, so its length $k + 1$ is at most
$\max(m, n)$. -/
theorem IsTower.add_one_le_max {p : ℕ → Fin m × Fin n} {k : ℕ} (ht : IsTower c p k) :
    k + 1 ≤ max m n := by
  obtain ⟨h1, h2⟩ := ht.coord_eq k le_rfl
  have hk1 := (p k).fst.isLt
  have hk2 := (p k).snd.isLt
  have h01 := (p 0).fst.isLt
  have h02 := (p 0).snd.isLt
  -- the first step of the tower, with `0 + 1` written as `1`
  have hadj : (rectGridGraph m n).Adj (p 0) (p 1) := ht.adj 0 ht.one_le
  rcases rectGridGraph_adj_iff.mp hadj with ⟨he, hs⟩ | ⟨he, hs⟩
  · have ha : ((p 1).fst : ℤ) - (p 0).fst = 0 := by rw [he]; ring
    rw [ha, mul_zero, add_zero] at h1
    rcases hs with hs | hs
    · have hb : ((p 1).snd : ℤ) - (p 0).snd = 1 := by omega
      rw [hb, mul_one] at h2
      omega
    · have hb : ((p 1).snd : ℤ) - (p 0).snd = -1 := by omega
      rw [hb, mul_neg, mul_one] at h2
      omega
  · have hb : ((p 1).snd : ℤ) - (p 0).snd = 0 := by rw [he]; ring
    rw [hb, mul_zero, add_zero] at h2
    rcases hs with hs | hs
    · have ha : ((p 1).fst : ℤ) - (p 0).fst = 1 := by omega
      rw [ha, mul_one] at h1
      omega
    · have ha : ((p 1).fst : ℤ) - (p 0).fst = -1 := by omega
      rw [ha, mul_neg, mul_one] at h1
      omega

/-- The length of a tower divides $(m + n)!$, so tower acceptance probabilities are exact. -/
theorem IsTower.add_one_dvd_factorial {p : ℕ → Fin m × Fin n} {k : ℕ} (ht : IsTower c p k) :
    k + 1 ∣ (m + n).factorial :=
  Nat.dvd_factorial (Nat.succ_pos k) (by have := ht.add_one_le_max; omega)

end TowerAt

/-! ### 2. Boundary towers, corners and the acceptance threshold -/

section Accept

/-- A tower $p_0, \dots, p_k$ is a boundary tower if all its cells lie in one boundary row or
one boundary column. -/
def IsBoundaryTower (p : ℕ → Fin m × Fin n) (k : ℕ) : Prop :=
  (∀ i ≤ k, ((p i).fst : ℕ) = 0) ∨ (∀ i ≤ k, ((p i).fst : ℕ) + 1 = m) ∨
    (∀ i ≤ k, ((p i).snd : ℕ) = 0) ∨ (∀ i ≤ k, ((p i).snd : ℕ) + 1 = n)

/-- Definitional unfolding of `ProbabilityTheory.IsBoundaryTower`. -/
lemma isBoundaryTower_def (p : ℕ → Fin m × Fin n) (k : ℕ) :
    IsBoundaryTower p k ↔ (∀ i ≤ k, ((p i).fst : ℕ) = 0) ∨ (∀ i ≤ k, ((p i).fst : ℕ) + 1 = m) ∨
      (∀ i ≤ k, ((p i).snd : ℕ) = 0) ∨ (∀ i ≤ k, ((p i).snd : ℕ) + 1 = n) := Iff.rfl

/-- Being a boundary tower depends only on the cells $p_0, \dots, p_k$. -/
lemma isBoundaryTower_congr {p q : ℕ → Fin m × Fin n} {k : ℕ} (h : ∀ i ≤ k, p i = q i) :
    IsBoundaryTower p k ↔ IsBoundaryTower q k := by
  have e : ∀ P : Fin m × Fin n → Prop, (∀ i ≤ k, P (p i)) ↔ ∀ i ≤ k, P (q i) := fun P ↦
    ⟨fun hp i hi ↦ h i hi ▸ hp i hi, fun hq i hi ↦ (h i hi).symm ▸ hq i hi⟩
  simp only [isBoundaryTower_def]
  rw [e (fun u ↦ (u.fst : ℕ) = 0), e (fun u ↦ (u.fst : ℕ) + 1 = m),
    e (fun u ↦ (u.snd : ℕ) = 0), e (fun u ↦ (u.snd : ℕ) + 1 = n)]

/-- Being a boundary tower is unchanged by reversing the tower. -/
private lemma isBoundaryTower_reverse (p : ℕ → Fin m × Fin n) (k : ℕ) :
    IsBoundaryTower (fun i ↦ p (k - i)) k ↔ IsBoundaryTower p k := by
  have e : ∀ P : Fin m × Fin n → Prop, (∀ i ≤ k, P (p (k - i))) ↔ ∀ i ≤ k, P (p i) := fun P ↦
    ⟨fun hp i hi ↦ by simpa [Nat.sub_sub_self hi] using hp (k - i) (Nat.sub_le k i),
      fun hq i hi ↦ hq (k - i) (Nat.sub_le k i)⟩
  simp only [isBoundaryTower_def]
  rw [e (fun u ↦ (u.fst : ℕ) = 0), e (fun u ↦ (u.fst : ℕ) + 1 = m),
    e (fun u ↦ (u.snd : ℕ) = 0), e (fun u ↦ (u.snd : ℕ) + 1 = n)]

/-- A corner cell of the grid. -/
def IsGridCorner (x : Fin m × Fin n) : Prop :=
  ((x.fst : ℕ) = 0 ∨ (x.fst : ℕ) + 1 = m) ∧ ((x.snd : ℕ) = 0 ∨ (x.snd : ℕ) + 1 = n)

/-- Definitional unfolding of `ProbabilityTheory.IsGridCorner`. -/
lemma isGridCorner_def (x : Fin m × Fin n) :
    IsGridCorner x ↔ ((x.fst : ℕ) = 0 ∨ (x.fst : ℕ) + 1 = m) ∧
      ((x.snd : ℕ) = 0 ∨ (x.snd : ℕ) + 1 = n) := Iff.rfl

/-- Color `col` is absent from the neighbors of `x`, so recoloring `x` with `col` is proper. -/
@[expose]
def IsFreeColor (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) (col : Fin 3) :
    Prop :=
  ∀ w, (rectGridGraph m n).Adj x w → col ≠ c w

/-- Definitional unfolding of `ProbabilityTheory.IsFreeColor`. -/
lemma isFreeColor_def (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : IsFreeColor c x col ↔ ∀ w, (rectGridGraph m n).Adj x w → col ≠ c w :=
  Iff.rfl

/-- Common denominator $16 \, (m + n)!$ of all transition probabilities. -/
@[expose] def auxDen (m n : ℕ) : ℕ := 16 * (m + n).factorial

/-- Definitional unfolding of `ProbabilityTheory.auxDen`. -/
lemma auxDen_def (m n : ℕ) : auxDen m n = 16 * (m + n).factorial := rfl

/-- The common denominator is positive. -/
lemma auxDen_pos (m n : ℕ) : 0 < auxDen m n := Nat.mul_pos (by norm_num) (Nat.factorial_pos _)

open Classical in
/-- Acceptance threshold of the proposal $(x, c)$ out of `ProbabilityTheory.auxDen` $m$ $n$:
$4 (m+n)!$ (probability $1/4$) or $3 (m+n)!$ at a corner for a recoloring, and $(m+n)!/t$ or
$2 (m+n)!/t$ for a boundary or other tower of length $t$. -/
noncomputable def auxAccept (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : ℕ :=
  if IsFreeColor c x col then
    (if IsGridCorner x then 3 else 4) * (m + n).factorial
  else if h : HasTowerAt c x col then
    (if IsBoundaryTower h.path h.len then 1 else 2) * (m + n).factorial / (h.len + 1)
  else 0

open Classical in
/-- The tower move for start cell `x` and start color `col`, or `c` if there is no such
tower. -/
noncomputable def towerMoveAt (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : (rectGridGraph m n).Coloring (Fin 3) :=
  if h : HasTowerAt c x col then towerMove h.spec.left else c

open Classical in
/-- The proposed new coloring for $(x, c)$: a recoloring if `col` is free at `x`, otherwise the
tower move, if any. -/
noncomputable def auxResult (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : (rectGridGraph m n).Coloring (Fin 3) :=
  if IsFreeColor c x col then glauberStep c x col else towerMoveAt c x col

/-- Seeds of the chain: a cell, a color and a threshold. -/
abbrev AuxSeed (m n : ℕ) : Type := (Fin m × Fin n) × Fin 3 × Fin (auxDen m n)

/-- One step of the chain with seed $(x, c, u)$: perform the proposal if $u$ is below its
acceptance threshold. -/
noncomputable def auxStep (c : (rectGridGraph m n).Coloring (Fin 3)) (θ : AuxSeed m n) :
    (rectGridGraph m n).Coloring (Fin 3) :=
  if (θ.snd.snd : ℕ) < auxAccept c θ.fst θ.snd.fst then auxResult c θ.fst θ.snd.fst else c

/-- Definitional unfolding of `ProbabilityTheory.auxStep`. -/
lemma auxStep_def (c : (rectGridGraph m n).Coloring (Fin 3)) (θ : AuxSeed m n) :
    auxStep c θ =
      if (θ.snd.snd : ℕ) < auxAccept c θ.fst θ.snd.fst then auxResult c θ.fst θ.snd.fst
      else c := by
  unfold auxStep
  rfl

/-- Transition matrix of the Goldberg–Martin–Paterson chain with tower moves. -/
@[expose] noncomputable def auxMatrix (m n : ℕ) :
    Matrix ((rectGridGraph m n).Coloring (Fin 3)) ((rectGridGraph m n).Coloring (Fin 3)) ℝ :=
  seedMatrix (auxStep (m := m) (n := n))

/-- Definitional unfolding of `ProbabilityTheory.auxMatrix`. -/
lemma auxMatrix_def (m n : ℕ) : auxMatrix m n = seedMatrix (auxStep (m := m) (n := n)) := rfl

end Accept

/-! ### 3. Stochasticity and symmetry -/

section Symmetry

/-- For grids with $m, n \ge 1$, `ProbabilityTheory.auxMatrix` is row-stochastic. -/
theorem isStochasticMatrix_auxMatrix (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsStochasticMatrix (auxMatrix m n) := by
  have : Nonempty (AuxSeed m n) :=
    ⟨((⟨0, hm⟩, ⟨0, hn⟩), 0, ⟨0, auxDen_pos m n⟩)⟩
  exact isStochasticMatrix_seedMatrix _

open Classical in
/-- The reverse seed: a recoloring of `x` is undone by recoloring `x` back, and a tower move is
undone by the reversed tower, which starts at the old end cell. -/
private noncomputable def auxReverse (c : (rectGridGraph m n).Coloring (Fin 3)) (θ : AuxSeed m n) :
    AuxSeed m n :=
  if IsFreeColor c θ.fst θ.snd.fst then (θ.fst, c θ.fst, θ.snd.snd)
  else if h : HasTowerAt c θ.fst θ.snd.fst then
    (h.path h.len, towerMoveAt c θ.fst θ.snd.fst (h.path (h.len - 1)), θ.snd.snd)
  else θ

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {x : Fin m × Fin n} {col : Fin 3}

/-- The reversed tower of a tower move is a tower of the moved coloring starting at the old end
cell with start color the new color of the cell before it. -/
lemma HasTowerAt.reverse (h : HasTowerAt c x col) :
    IsTowerAt (towerMoveAt c x col) (h.path h.len)
      (towerMoveAt c x col (h.path (h.len - 1))) (fun i ↦ h.path (h.len - i)) h.len := by
  have hmv : towerMoveAt c x col = towerMove h.spec.left := dite_eq_left h
  rw [hmv]
  exact ⟨h.spec.left.reverse, by simp, rfl⟩

/-- A recoloring of `x` with a free color is undone by recoloring `x` back with `c x`, which is
free in the new coloring. -/
private lemma isFreeColor_glauberStep (hfree : IsFreeColor c x col) :
    IsFreeColor (glauberStep c x col) x (c x) ∧ glauberStep (glauberStep c x col) x (c x) = c ∧
      glauberStep c x col x = col := by
  have happ : ∀ u, glauberStep c x col u = if u = x then col else c u := fun u ↦ by
    rw [glauberStep_apply,
      ite_eq_left (show ∀ w, (rectGridGraph m n).Adj x w → col ≠ c w from hfree)]
  have hfree' : IsFreeColor (glauberStep c x col) x (c x) := fun w hw ↦ by
    have hwx : w ≠ x := ((rectGridGraph m n).ne_of_adj hw).symm
    rw [happ, ite_eq_right hwx]
    exact c.valid hw
  refine ⟨hfree', ?_, by rw [happ, ite_eq_left rfl]⟩
  ext u
  rw [glauberStep_apply, ite_eq_left
    (show ∀ w, (rectGridGraph m n).Adj x w → c x ≠ glauberStep c x col w from hfree')]
  split_ifs with hu
  · rw [hu]
  · rw [happ, ite_eq_right hu]

open Classical in
/-- Acceptance threshold of a recoloring proposal. -/
lemma auxAccept_of_isFreeColor (hfree : IsFreeColor c x col) :
    auxAccept c x col = (if IsGridCorner x then 3 else 4) * (m + n).factorial := by
  rw [auxAccept, ite_eq_left hfree]

open Classical in
/-- Result of a recoloring proposal. -/
lemma auxResult_of_isFreeColor (hfree : IsFreeColor c x col) :
    auxResult c x col = glauberStep c x col := by
  rw [auxResult, ite_eq_left hfree]

open Classical in
/-- Acceptance threshold of a tower proposal. -/
lemma auxAccept_of_hasTowerAt (hfree : ¬ IsFreeColor c x col) (h : HasTowerAt c x col) :
    auxAccept c x col =
      (if IsBoundaryTower h.path h.len then 1 else 2) * (m + n).factorial / (h.len + 1) := by
  rw [auxAccept, ite_eq_right hfree, dite_eq_left h]

open Classical in
/-- Result of a tower proposal. -/
lemma auxResult_of_hasTowerAt (hfree : ¬ IsFreeColor c x col) (h : HasTowerAt c x col) :
    auxResult c x col = towerMove h.spec.left := by
  rw [auxResult, ite_eq_right hfree, towerMoveAt, dite_eq_left h]

open Classical in
/-- A proposal that is neither a free recoloring nor a tower leaves the coloring unchanged. -/
lemma auxResult_of_not (hfree : ¬ IsFreeColor c x col) (h : ¬ HasTowerAt c x col) :
    auxResult c x col = c := by
  rw [auxResult, ite_eq_right hfree, towerMoveAt, dite_eq_right h]

/-- The acceptance threshold is at most the common denominator. -/
lemma auxAccept_le_auxDen (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n)
    (col : Fin 3) : auxAccept c x col ≤ auxDen m n := by
  classical
  have hF := Nat.factorial_pos (m + n)
  rw [auxAccept, auxDen_def]
  split_ifs
  · nlinarith
  · nlinarith
  · exact (Nat.div_le_self _ _).trans (by nlinarith)
  · exact (Nat.div_le_self _ _).trans (by nlinarith)
  · exact Nat.zero_le _

/-- A proposal that is neither a free recoloring nor a tower is never accepted. -/
lemma auxAccept_of_not (hfree : ¬ IsFreeColor c x col) (h : ¬ HasTowerAt c x col) :
    auxAccept c x col = 0 := by
  classical
  rw [auxAccept, ite_eq_right hfree, dite_eq_right h]

/-- The tower move for a start that has a tower. -/
private lemma towerMoveAt_of_hasTowerAt (h : HasTowerAt c x col) :
    towerMoveAt c x col = towerMove h.spec.left := by
  classical
  exact dite_eq_left h

/-- A step whose threshold is below the acceptance threshold performs the proposal. -/
lemma auxStep_of_lt {u : Fin (auxDen m n)} (hu : (u : ℕ) < auxAccept c x col) :
    auxStep c (x, col, u) = auxResult c x col := by
  rw [auxStep_def]
  exact ite_eq_left hu

/-- A step whose threshold is not below the acceptance threshold stays put. -/
lemma auxStep_of_not_lt {u : Fin (auxDen m n)} (hu : ¬ (u : ℕ) < auxAccept c x col) :
    auxStep c (x, col, u) = c := by
  rw [auxStep_def]
  exact ite_eq_right hu

open Classical in
/-- Reverse seed of a recoloring proposal. -/
private lemma auxReverse_of_isFreeColor {u : Fin (auxDen m n)} (hfree : IsFreeColor c x col) :
    auxReverse c (x, col, u) = (x, c x, u) := by
  simp only [auxReverse, ite_eq_left hfree]

open Classical in
/-- Reverse seed of a tower proposal. -/
private lemma auxReverse_of_hasTowerAt {u : Fin (auxDen m n)} (hfree : ¬ IsFreeColor c x col)
    (h : HasTowerAt c x col) :
    auxReverse c (x, col, u) = (h.path h.len, towerMoveAt c x col (h.path (h.len - 1)), u) := by
  simp only [auxReverse, ite_eq_right hfree, dite_eq_left h]

/-- The start color of a tower is used by a neighbor of the start cell, so it is not free. -/
private lemma IsTowerAt.not_isFreeColor {p : ℕ → Fin m × Fin n} {k : ℕ}
    (hp : IsTowerAt c x col p k) :
    ¬ IsFreeColor c x col := fun hfree ↦
  hfree (p 1) (hp.right.left ▸ hp.left.adj 0 hp.left.one_le) hp.right.right.symm

/-- **Every move of the chain is undone by the reverse seed**, and reversing twice gives back the
original seed. -/
private theorem auxStep_auxReverse (θ : AuxSeed m n) (hθ : auxStep c θ ≠ c) :
    auxStep (auxStep c θ) (auxReverse c θ) = c ∧
      auxReverse (auxStep c θ) (auxReverse c θ) = θ := by
  obtain ⟨x, col, u⟩ := θ
  have hu : (u : ℕ) < auxAccept c x col := by
    by_contra hu
    exact hθ (auxStep_of_not_lt hu)
  rw [auxStep_of_lt hu] at hθ ⊢
  by_cases hfree : IsFreeColor c x col
  · -- recoloring move
    obtain ⟨hfree', hback, hcol⟩ := isFreeColor_glauberStep hfree
    have hacc : auxAccept (glauberStep c x col) x (c x) = auxAccept c x col := by
      rw [auxAccept_of_isFreeColor hfree', auxAccept_of_isFreeColor hfree]
    have hu' : (u : ℕ) < auxAccept (glauberStep c x col) x (c x) := hacc ▸ hu
    rw [auxResult_of_isFreeColor hfree, auxReverse_of_isFreeColor hfree, auxStep_of_lt hu',
      auxResult_of_isFreeColor hfree', hback, auxReverse_of_isFreeColor hfree', hcol]
    exact ⟨rfl, rfl⟩
  by_cases h : HasTowerAt c x col
  swap
  · exact absurd (auxResult_of_not hfree h) hθ
  -- tower move
  have hmv := towerMoveAt_of_hasTowerAt h
  rw [auxResult_of_hasTowerAt hfree h, auxReverse_of_hasTowerAt hfree h, hmv]
  set c' := towerMove h.spec.left with hc'
  have hR := h.reverse
  rw [hmv] at hR
  have h' : HasTowerAt c' (h.path h.len) (c' (h.path (h.len - 1))) := ⟨_, _, hR⟩
  have hfree' := hR.not_isFreeColor
  obtain ⟨hlen, hpath⟩ := h'.unique hR
  have hbd : IsBoundaryTower h'.path h.len ↔ IsBoundaryTower h.path h.len := by
    rw [← isBoundaryTower_congr hpath, isBoundaryTower_reverse]
  have hacc : auxAccept c' (h.path h.len) (c' (h.path (h.len - 1))) = auxAccept c x col := by
    rw [auxAccept_of_hasTowerAt hfree' h', auxAccept_of_hasTowerAt hfree h, ← hlen]
    by_cases hb : IsBoundaryTower h.path h.len
    · rw [ite_eq_left (hbd.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt hbd.mp hb), ite_eq_right hb]
  have hu' : (u : ℕ) < auxAccept c' (h.path h.len) (c' (h.path (h.len - 1))) := hacc ▸ hu
  have hmove : towerMove h'.spec.left = c := by
    rw [towerMove_congr h'.spec.left h.spec.left.reverse rfl hlen.symm
      fun i hi ↦ (hpath i (by omega)).symm]
    exact towerMove_reverse h.spec.left
  have hend : h'.path h'.len = x := by
    rw [← hlen, ← hpath h.len le_rfl, Nat.sub_self]
    exact h.spec.right.left
  have hcol : c (h'.path (h'.len - 1)) = col := by
    have h1 := h.spec.left.one_le
    rw [← hlen, ← hpath (h.len - 1) (Nat.sub_le _ _), Nat.sub_sub_self h1]
    exact h.spec.right.right
  rw [auxStep_of_lt hu', auxResult_of_hasTowerAt hfree' h', hmove,
    auxReverse_of_hasTowerAt hfree' h', towerMoveAt_of_hasTowerAt h', hmove, hend, hcol]
  exact ⟨rfl, rfl⟩

/-- **Symmetry.** `ProbabilityTheory.auxMatrix` is symmetric, so the uniform distribution is
reversible for it. -/
theorem isSymm_auxMatrix (m n : ℕ) : (auxMatrix m n).IsSymm :=
  isSymm_seedMatrix _ auxReverse (fun _ θ hθ ↦ (auxStep_auxReverse θ hθ).left)
    fun _ θ hθ ↦ (auxStep_auxReverse θ hθ).right

end Symmetry

end ProbabilityTheory
