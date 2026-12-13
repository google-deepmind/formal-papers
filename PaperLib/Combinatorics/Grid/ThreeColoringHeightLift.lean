/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.ThreeColoringHeight

/-!
# Height Lifts of Proper $\mathrm{Fin}\,3$-Colorings of Rectangular Grids

`Combinatorics.Grid.ThreeColoringHeight` lifts proper $\mathbb{Z}/3\mathbb{Z}$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ up to a cyclic shift of colors to origin-normalized
height functions `Combinatorics.Grid.RectGridHeightFn`. Glauber dynamics
(`ProbabilityTheory.glauberGridColoringMatrix`) runs on all proper $\mathrm{Fin}\,3$-colorings,
with no quotient by color shifts. This module gives the matching unquotiented lift: every proper
$\mathrm{Fin}\,3$-coloring $c$ has a graph height function `Combinatorics.Grid.IsHeightFn` $h$ with
$h(u) \equiv c(u) \pmod 3$, unique up to an additive constant in $3\mathbb{Z}$, so fixing the
corner value in $\{0, 1, 2\}$ gives a bijection. It also adds the parity and lattice facts for
height functions used by monotone couplings.

## Main definitions

- `Combinatorics.Grid.IsHeightLift`: height lifts of a proper $\mathrm{Fin}\,3$-coloring.
- `Combinatorics.Grid.heightLift`, `Combinatorics.Grid.isHeightLift_heightLift`: an explicit
  height lift of every proper $\mathrm{Fin}\,3$-coloring.
- `Combinatorics.Grid.heightColoring`, `Combinatorics.Grid.isHeightLift_heightColoring`: the proper
  $\mathrm{Fin}\,3$-coloring obtained by reducing a height function modulo $3$.
- `Combinatorics.Grid.gridColoringEquivHeight`: proper $\mathrm{Fin}\,3$-colorings of a nonempty
  grid are in bijection with height functions whose corner value lies in $\{0, 1, 2\}$.

## Main results

- `Combinatorics.Grid.eq_of_forall_adj_eq`: maps constant across every grid edge are constant.
- `Combinatorics.Grid.IsHeightFn.emod_two_sub_eq`, `Combinatorics.Grid.IsHeightFn.min`,
  `Combinatorics.Grid.IsHeightFn.max`: two grid height functions keep the parity of their
  difference everywhere, and for equal parity their pointwise minimum and maximum are again
  height functions.
- `Combinatorics.Grid.IsHeightLift.sub_eq_sub`, `Combinatorics.Grid.IsHeightLift.emod_three_sub`:
  two lifts of the same coloring differ by a constant in $3\mathbb{Z}$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

namespace Combinatorics.Grid

variable {m n : ℕ}

/-! ### 1. Height functions and lifts -/

section Defs

/-- A height lift of a proper $3$-coloring $c$: a height function $h$ with
$h(u) \equiv c(u) \pmod 3$ at every cell $u$. -/
@[expose]
def IsHeightLift (c : (rectGridGraph m n).Coloring (Fin 3)) (h : Fin m × Fin n → ℤ) : Prop :=
  IsHeightFn (rectGridGraph m n) h ∧ ∀ u, h u % 3 = ((c u : ℕ) : ℤ)

/-- Definitional unfolding of `Combinatorics.Grid.IsHeightLift`. -/
lemma isHeightLift_def (c : (rectGridGraph m n).Coloring (Fin 3)) (h : Fin m × Fin n → ℤ) :
    IsHeightLift c h ↔ IsHeightFn (rectGridGraph m n) h ∧ ∀ u, h u % 3 = ((c u : ℕ) : ℤ) := Iff.rfl

/-- A height lift is a height function. -/
lemma IsHeightLift.isHeightFn {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) : IsHeightFn (rectGridGraph m n) h :=
  hl.left

/-- A height lift has the residues of the coloring. -/
lemma IsHeightLift.emod_three {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (u : Fin m × Fin n) :
    h u % 3 = ((c u : ℕ) : ℤ) :=
  hl.right u

end Defs

/-! ### 2. Connectivity, parity and lattice operations -/

section Connectivity

/-- A map on the grid that agrees across every edge is constant. -/
theorem eq_of_forall_adj_eq {α : Type*} (f : Fin m × Fin n → α)
    (hf : ∀ u v, (rectGridGraph m n).Adj u v → f u = f v) (u v : Fin m × Fin n) :
    f u = f v := by
  obtain ⟨p⟩ := preconnected_rectGridGraph m n u v
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- Across an edge a height function changes by $+1$ or $-1$. -/
lemma IsHeightFn.sub_eq_one_or {h : Fin m × Fin n → ℤ}
    (hh : IsHeightFn (rectGridGraph m n) h) {u v : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj u v) :
    h u - h v = 1 ∨ h u - h v = -1 := by
  have h1 := isHeightFn_iff.mp hh hadj
  omega

/-- Two height functions keep the parity of their difference everywhere. -/
theorem IsHeightFn.emod_two_sub_eq {h₁ h₂ : Fin m × Fin n → ℤ}
    (hh₁ : IsHeightFn (rectGridGraph m n) h₁)
    (hh₂ : IsHeightFn (rectGridGraph m n) h₂) (u v : Fin m × Fin n) :
    (h₁ u - h₂ u) % 2 = (h₁ v - h₂ v) % 2 := by
  refine eq_of_forall_adj_eq (fun w ↦ (h₁ w - h₂ w) % 2) (fun a b hadj ↦ ?_) u v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

/-- The pointwise minimum of two height functions of the same parity class is a height
function. -/
theorem IsHeightFn.min {h₁ h₂ : Fin m × Fin n → ℤ} (hh₁ : IsHeightFn (rectGridGraph m n) h₁)
    (hh₂ : IsHeightFn (rectGridGraph m n) h₂) (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) :
    IsHeightFn (rectGridGraph m n) fun u ↦ Min.min (h₁ u) (h₂ u) := by
  rw [isHeightFn_iff]
  intro u v hadj
  have hu := hpar u
  have hv := hpar v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

/-- The pointwise maximum of two height functions of the same parity class is a height
function. -/
theorem IsHeightFn.max {h₁ h₂ : Fin m × Fin n → ℤ} (hh₁ : IsHeightFn (rectGridGraph m n) h₁)
    (hh₂ : IsHeightFn (rectGridGraph m n) h₂) (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) :
    IsHeightFn (rectGridGraph m n) fun u ↦ Max.max (h₁ u) (h₂ u) := by
  rw [isHeightFn_iff]
  intro u v hadj
  have hu := hpar u
  have hv := hpar v
  rcases hh₁.sub_eq_one_or hadj with h1 | h1 <;> rcases hh₂.sub_eq_one_or hadj with h2 | h2 <;>
    omega

end Connectivity

/-! ### 3. Lifting a proper $3$-coloring -/

section Lift

/-- The color of cell $(i, j)$ as an integer in $\{0, 1, 2\}$, and $0$ outside the grid. -/
@[expose] def colorAt (c : (rectGridGraph m n).Coloring (Fin 3)) (i j : ℕ) : ℤ :=
  if hij : i < m ∧ j < n then ((c (⟨i, hij.left⟩, ⟨j, hij.right⟩) : ℕ) : ℤ) else 0

/-- Definitional unfolding of `Combinatorics.Grid.colorAt`. -/
lemma colorAt_def (c : (rectGridGraph m n).Coloring (Fin 3)) (i j : ℕ) :
    colorAt c i j =
      if hij : i < m ∧ j < n then ((c (⟨i, hij.left⟩, ⟨j, hij.right⟩) : ℕ) : ℤ) else 0 := rfl

/-- `Combinatorics.Grid.colorAt` takes values in $\{0, 1, 2\}$. -/
lemma colorAt_bounds (c : (rectGridGraph m n).Coloring (Fin 3)) (i j : ℕ) :
    0 ≤ colorAt c i j ∧ colorAt c i j < 3 := by
  rw [colorAt_def]
  split_ifs with hij
  · exact ⟨Int.natCast_nonneg _, by exact_mod_cast (c (⟨i, hij.left⟩, ⟨j, hij.right⟩)).isLt⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- On a grid cell, `Combinatorics.Grid.colorAt` is the color of that cell. -/
lemma colorAt_coe (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    colorAt c u.fst u.snd = ((c u : ℕ) : ℤ) := by
  rw [colorAt_def, dite_eq_left ⟨u.fst.isLt, u.snd.isLt⟩]

/-- Horizontally adjacent cells receive different colors. -/
lemma colorAt_ne_succ_right (c : (rectGridGraph m n).Coloring (Fin 3)) {i j : ℕ} (hi : i < m)
    (hj : j + 1 < n) :
    colorAt c i j ≠ colorAt c i (j + 1) := by
  have hadj : (rectGridGraph m n).Adj (⟨i, hi⟩, ⟨j, by omega⟩) (⟨i, hi⟩, ⟨j + 1, hj⟩) :=
    rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  rw [colorAt_def, colorAt_def, dite_eq_left ⟨hi, by omega⟩,
    dite_eq_left ⟨hi, hj⟩]
  intro heq
  exact c.valid hadj (Fin.ext (by exact_mod_cast heq))

/-- Vertically adjacent cells receive different colors. -/
lemma colorAt_ne_succ_left (c : (rectGridGraph m n).Coloring (Fin 3)) {i j : ℕ} (hi : i + 1 < m)
    (hj : j < n) :
    colorAt c i j ≠ colorAt c (i + 1) j := by
  have hadj : (rectGridGraph m n).Adj (⟨i, by omega⟩, ⟨j, hj⟩) (⟨i + 1, hi⟩, ⟨j, hj⟩) :=
    rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  rw [colorAt_def, colorAt_def, dite_eq_left ⟨by omega, hj⟩,
    dite_eq_left ⟨hi, hj⟩]
  intro heq
  exact c.valid hadj (Fin.ext (by exact_mod_cast heq))

/-- The neighbor of height $x$ in $\{x - 1, x + 1\}$ whose residue modulo $3$ is $b$, when $b$ is
a residue different from that of $x$. -/
@[expose] def heightStepTo (x b : ℤ) : ℤ := x + if (x + 1) % 3 = b then 1 else -1

/-- Definitional unfolding of `Combinatorics.Grid.heightStepTo`. -/
lemma heightStepTo_def (x b : ℤ) : heightStepTo x b = x + if (x + 1) % 3 = b then 1 else -1 := rfl

/-- `Combinatorics.Grid.heightStepTo` moves by exactly one. -/
lemma natAbs_heightStepTo_sub (x b : ℤ) : (heightStepTo x b - x).natAbs = 1 := by
  rw [heightStepTo_def]
  split_ifs <;> omega

/-- `Combinatorics.Grid.heightStepTo` reaches residue $b$ when $b \in \{0, 1, 2\}$ differs from
the residue of $x$. -/
lemma heightStepTo_emod {x b : ℤ} (hb₀ : 0 ≤ b) (hb₃ : b < 3) (hb : b ≠ x % 3) :
    heightStepTo x b % 3 = b := by
  rw [heightStepTo_def]
  split_ifs <;> omega

/-- Heights of the first column of the explicit lift, built downward from the corner. -/
def liftCol (c : (rectGridGraph m n).Coloring (Fin 3)) : ℕ → ℤ
  | 0 => colorAt c 0 0
  | i + 1 => heightStepTo (liftCol c i) (colorAt c (i + 1) 0)

/-- Heights of row $i$ of the explicit lift, built rightward from the first column. -/
def liftRow (c : (rectGridGraph m n).Coloring (Fin 3)) (i : ℕ) : ℕ → ℤ
  | 0 => liftCol c i
  | j + 1 => heightStepTo (liftRow c i j) (colorAt c i (j + 1))

/-- The explicit height lift of a proper $3$-coloring: start at the corner with its color, walk
down the first column, then along each row, stepping by $\pm 1$ to the next color. -/
@[expose] def heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) : ℤ :=
  liftRow c u.fst u.snd

/-- Definitional unfolding of `Combinatorics.Grid.heightLift`. -/
lemma heightLift_def (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    heightLift c u = liftRow c u.fst u.snd := rfl

/-- The first column of the explicit lift has the right residues. -/
private lemma liftCol_emod (c : (rectGridGraph m n).Coloring (Fin 3)) (hn : 0 < n) :
    ∀ i, i < m → liftCol c i % 3 = colorAt c i 0
  | 0, hi => by
    have hb := colorAt_bounds c 0 0
    rw [liftCol]
    omega
  | i + 1, hi => by
    have ih := liftCol_emod c hn i (by omega)
    have hb := colorAt_bounds c (i + 1) 0
    have hne := colorAt_ne_succ_left c hi hn
    rw [liftCol]
    exact heightStepTo_emod hb.left hb.right (by omega)

/-- Each row of the explicit lift has the right residues. -/
private lemma liftRow_emod (c : (rectGridGraph m n).Coloring (Fin 3)) {i : ℕ} (hi : i < m) :
    ∀ j, j < n → liftRow c i j % 3 = colorAt c i j
  | 0, hj => liftCol_emod c hj i hi
  | j + 1, hj => by
    have ih := liftRow_emod c hi j (by omega)
    have hb := colorAt_bounds c i (j + 1)
    have hne := colorAt_ne_succ_right c hi hj
    rw [liftRow]
    exact heightStepTo_emod hb.left hb.right (by omega)

/-- Horizontal steps of the explicit lift change the height by exactly one. -/
private lemma natAbs_liftRow_succ_sub (c : (rectGridGraph m n).Coloring (Fin 3)) (i j : ℕ) :
    (liftRow c i (j + 1) - liftRow c i j).natAbs = 1 :=
  natAbs_heightStepTo_sub _ _

/-- Vertical steps of the explicit lift change the height by exactly one. -/
private lemma natAbs_liftRow_succ_left_sub (c : (rectGridGraph m n).Coloring (Fin 3)) {i : ℕ}
    (hi : i + 1 < m) :
    ∀ j, j < n → (liftRow c (i + 1) j - liftRow c i j).natAbs = 1
  | 0, _ => natAbs_heightStepTo_sub _ _
  | j + 1, hj => by
    have ih := natAbs_liftRow_succ_left_sub c hi j (by omega)
    have ha := natAbs_liftRow_succ_sub c i j
    have hb := natAbs_liftRow_succ_sub c (i + 1) j
    have hra := liftRow_emod c (i := i) (by omega) (j + 1) hj
    have hrb := liftRow_emod c hi (j + 1) hj
    have hne := colorAt_ne_succ_left c hi hj
    omega

/-- The explicit lift is a height function. -/
theorem isHeightFn_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    IsHeightFn (rectGridGraph m n) (heightLift c) := by
  rw [isHeightFn_iff]
  intro u v hadj
  rw [heightLift_def, heightLift_def]
  rcases rectGridGraph_adj_iff.mp hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have key := natAbs_liftRow_succ_sub c v.fst u.snd
    rw [h1, ← h2]
    omega
  · rw [h1, ← h2]
    exact natAbs_liftRow_succ_sub c _ _
  · have key := natAbs_liftRow_succ_left_sub c (h2 ▸ v.fst.isLt) _ v.snd.isLt
    rw [h1, ← h2]
    omega
  · rw [h1, ← h2]
    exact natAbs_liftRow_succ_left_sub c (h2 ▸ u.fst.isLt) _ v.snd.isLt

/-- The explicit lift is a height lift of $c$. -/
theorem isHeightLift_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    IsHeightLift c (heightLift c) :=
  ⟨isHeightFn_heightLift c, fun u ↦ by
    rw [heightLift_def, liftRow_emod c u.fst.isLt _ u.snd.isLt, colorAt_coe]⟩

end Lift

/-! ### 4. Uniqueness of lifts and reduction modulo $3$ -/

section Uniqueness

/-- Two lifts of the same coloring change by the same amount across every edge, so they differ
by a constant. -/
theorem IsHeightLift.sub_eq_sub {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h₁ h₂ : Fin m × Fin n → ℤ} (hl₁ : IsHeightLift c h₁) (hl₂ : IsHeightLift c h₂)
    (u v : Fin m × Fin n) :
    h₁ u - h₂ u = h₁ v - h₂ v := by
  refine eq_of_forall_adj_eq (fun w ↦ h₁ w - h₂ w) (fun a b hadj ↦ ?_) u v
  have ha₁ := hl₁.emod_three a
  have ha₂ := hl₂.emod_three a
  have hb₁ := hl₁.emod_three b
  have hb₂ := hl₂.emod_three b
  rcases hl₁.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;>
    rcases hl₂.isHeightFn.sub_eq_one_or hadj with h2 | h2 <;> omega

/-- Two lifts of the same coloring differ by a multiple of $3$. -/
theorem IsHeightLift.emod_three_sub {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h₁ h₂ : Fin m × Fin n → ℤ} (hl₁ : IsHeightLift c h₁) (hl₂ : IsHeightLift c h₂)
    (u : Fin m × Fin n) :
    (h₁ u - h₂ u) % 3 = 0 := by
  have h1 := hl₁.emod_three u
  have h2 := hl₂.emod_three u
  omega

/-- The residue of an integer modulo $3$, as an element of $\mathrm{Fin}\,3$. -/
def residueThree (x : ℤ) : Fin 3 :=
  ⟨(x % 3).toNat, by omega⟩

/-- The residue `Combinatorics.Grid.residueThree` $x$, cast back to `ℤ`, is $x \bmod 3$. -/
@[simp, grind =]
lemma residueThree_coe (x : ℤ) : (((residueThree x : Fin 3) : ℕ) : ℤ) = x % 3 := by
  simp only [residueThree]
  omega

/-- The proper $3$-coloring obtained by reducing a height function modulo $3$. -/
@[expose] def heightColoring (h : Fin m × Fin n → ℤ) (hh : IsHeightFn (rectGridGraph m n) h) :
    (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ residueThree (h u)) fun {u v} hadj heq ↦ by
    have hc := congrArg (fun k : Fin 3 ↦ ((k : ℕ) : ℤ)) heq
    simp only [residueThree_coe] at hc
    rcases hh.sub_eq_one_or hadj with h1 | h1 <;> omega

/-- Pointwise evaluation of `Combinatorics.Grid.heightColoring`. -/
@[simp, grind =]
lemma heightColoring_apply (h : Fin m × Fin n → ℤ) (hh : IsHeightFn (rectGridGraph m n) h)
    (u : Fin m × Fin n) :
    heightColoring h hh u = residueThree (h u) := rfl

/-- A height function is a lift of its reduction modulo $3$. -/
theorem isHeightLift_heightColoring (h : Fin m × Fin n → ℤ)
    (hh : IsHeightFn (rectGridGraph m n) h) :
    IsHeightLift (heightColoring h hh) h :=
  ⟨hh, fun u ↦ by rw [heightColoring_apply, residueThree_coe]⟩

/-- A coloring is the reduction modulo $3$ of any of its lifts. -/
theorem IsHeightLift.heightColoring_eq {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) :
    heightColoring h hl.isHeightFn = c := by
  ext u
  have hc := hl.emod_three u
  rw [heightColoring_apply]
  have hr := residueThree_coe (h u)
  omega

/-- Reducing the explicit lift of $c$ modulo $3$ recovers $c$. -/
@[simp]
theorem heightColoring_heightLift (c : (rectGridGraph m n).Coloring (Fin 3)) :
    heightColoring (heightLift c) (isHeightFn_heightLift c) = c :=
  (isHeightLift_heightLift c).heightColoring_eq

/-- Two neighbors of one cell have the same color if and only if they sit at the same height. -/
theorem IsHeightLift.eq_iff_of_adj {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {u w w' : Fin m × Fin n}
    (hw : (rectGridGraph m n).Adj u w) (hw' : (rectGridGraph m n).Adj u w') :
    c w = c w' ↔ h w = h w' := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), ← hl.emod_three w, ← hl.emod_three w']
  rcases hl.isHeightFn.sub_eq_one_or hw with h1 | h1 <;>
    rcases hl.isHeightFn.sub_eq_one_or hw' with h2 | h2 <;> omega

end Uniqueness

/-! ### 5. Normalized heights -/

section Normalized

/-- The corner cell $(0, 0)$ of a nonempty grid. -/
@[expose] def gridCorner (hm : 0 < m) (hn : 0 < n) : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)

/-- Definitional unfolding of `Combinatorics.Grid.gridCorner`. -/
lemma gridCorner_def (hm : 0 < m) (hn : 0 < n) : gridCorner hm hn = (⟨0, hm⟩, ⟨0, hn⟩) := rfl

/-- The explicit lift takes the corner's color at the corner. -/
lemma heightLift_gridCorner (c : (rectGridGraph m n).Coloring (Fin 3)) (hm : 0 < m)
    (hn : 0 < n) :
    heightLift c (gridCorner hm hn) = ((c (gridCorner hm hn) : ℕ) : ℤ) := by
  rw [heightLift_def, gridCorner_def]
  exact colorAt_coe c (⟨0, hm⟩, ⟨0, hn⟩)

/-- A lift whose corner value lies in $\{0, 1, 2\}$ is the explicit lift. -/
theorem IsHeightLift.eq_heightLift {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) (hm : 0 < m) (hn : 0 < n)
    (h₀ : 0 ≤ h (gridCorner hm hn)) (h₃ : h (gridCorner hm hn) < 3) :
    h = heightLift c := by
  have hcorner := hl.emod_three (gridCorner hm hn)
  have hlift := heightLift_gridCorner c hm hn
  funext u
  have hsub := hl.sub_eq_sub (isHeightLift_heightLift c) u (gridCorner hm hn)
  omega

/-- Normalized height functions on the grid: height functions whose corner value lies in
$\{0, 1, 2\}$. -/
abbrev NormalizedGridHeight (hm : 0 < m) (hn : 0 < n) : Type :=
  {h : Fin m × Fin n → ℤ //
    IsHeightFn (rectGridGraph m n) h ∧ 0 ≤ h (gridCorner hm hn) ∧ h (gridCorner hm hn) < 3}

/-- Proper $3$-colorings of a nonempty grid are in bijection with normalized height functions:
lift with `Combinatorics.Grid.heightLift`, and reduce modulo $3$ with
`Combinatorics.Grid.heightColoring`. -/
@[expose] def gridColoringEquivHeight (hm : 0 < m) (hn : 0 < n) :
    (rectGridGraph m n).Coloring (Fin 3) ≃ NormalizedGridHeight hm hn where
  toFun c := ⟨heightLift c, isHeightFn_heightLift c, by
    have hb := colorAt_bounds c 0 0
    rw [heightLift_gridCorner, ← colorAt_coe]
    exact hb⟩
  invFun h := heightColoring h.val h.property.left
  left_inv c := heightColoring_heightLift c
  right_inv h := Subtype.ext
    ((isHeightLift_heightColoring h.val h.property.left).eq_heightLift hm hn
      h.property.right.left h.property.right.right).symm

/-- The forward map of `Combinatorics.Grid.gridColoringEquivHeight` is the explicit lift. -/
@[simp]
lemma gridColoringEquivHeight_apply_coe (hm : 0 < m) (hn : 0 < n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    (gridColoringEquivHeight hm hn c).val = heightLift c := rfl

/-- The inverse map of `Combinatorics.Grid.gridColoringEquivHeight` reduces modulo $3$. -/
@[simp]
lemma gridColoringEquivHeight_symm_apply (hm : 0 < m) (hn : 0 < n)
    (h : NormalizedGridHeight hm hn) :
    (gridColoringEquivHeight hm hn).symm h = heightColoring h.val h.property.left := rfl

end Normalized

end Combinatorics.Grid
