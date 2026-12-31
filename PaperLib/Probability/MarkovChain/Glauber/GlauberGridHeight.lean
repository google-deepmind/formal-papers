/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridColoring
public import PaperLib.Combinatorics.Grid.Three.ThreeColoringHeightLift

/-!
# Glauber Dynamics on Grid $3$-Colorings in Height Coordinates

Single-site Glauber dynamics `ProbabilityTheory.glauberStep` on proper $3$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$, read through height lifts
(`Combinatorics.Grid.IsHeightLift`). A proposal $(v, k)$ changes the coloring exactly when it is a
move in the sense of `ProbabilityTheory.IsGlauberMove`. With three colors every neighbor of $v$
then carries the third color, so all neighbors of $v$ sit at one common height $h(v) \pm 1$, and
the move replaces $h(v)$ by `ProbabilityTheory.flipHeight`, its reflection $h(v) \pm 2$ through
that common neighbor height. Conversely, a cell whose neighbors all sit at one height admits such
a move. This is the height picture of the dynamics used in [GMP2004].

## Main definitions

- `ProbabilityTheory.flipHeight`, `ProbabilityTheory.IsGlauberMove`: the flipped height and the
  proposals that change the coloring.

## Main results

- `ProbabilityTheory.glauberStep_eq_self_of_not_isGlauberMove`,
  `ProbabilityTheory.glauberStep_ne_self_iff`: a proposal changes the coloring if and only if it is
  a move.
- `ProbabilityTheory.IsGlauberMove.two_mul_height_neighbor`: the neighbors of a moved cell sit at
  the midpoint of the old and new heights.
- `ProbabilityTheory.IsGlauberMove.isHeightLift_glauberStep`: updating one height by
  `ProbabilityTheory.flipHeight` lifts the new coloring.
- `ProbabilityTheory.isGlauberMove_of_forall_adj_height_eq`: a cell whose neighbors all sit at one
  height $h(v) + s$ with $s = \pm 1$ admits the move to height $h(v) + 2 s$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

namespace ProbabilityTheory

open Combinatorics.Grid

variable {m n : ℕ}

/-! ### 1. Flipped heights and moves -/

section Moves

/-- The height reached from $x$ by a move to color $k$: the one of $x - 2$ and $x + 2$ whose
residue modulo $3$ is $k$. -/
@[expose] def flipHeight (x k : ℤ) : ℤ := x + if (x + 2) % 3 = k then 2 else -2

/-- Definitional unfolding of `ProbabilityTheory.flipHeight`. -/
lemma flipHeight_def (x k : ℤ) : flipHeight x k = x + if (x + 2) % 3 = k then 2 else -2 := rfl

/-- A move changes the height by exactly two. -/
lemma abs_flipHeight_sub (x k : ℤ) : |flipHeight x k - x| = 2 := by
  rw [flipHeight_def]
  split_ifs <;> norm_num

/-- A move reaches residue $k$ when $k \in \{0, 1, 2\}$ differs from the residue of $x$. -/
lemma flipHeight_emod {x k : ℤ} (hk₀ : 0 ≤ k) (hk₃ : k < 3) (hk : k ≠ x % 3) :
    flipHeight x k % 3 = k := by
  rw [flipHeight_def]
  split_ifs <;> omega

/-- A Glauber proposal $(v, k)$ that changes the coloring $c$: color $k$ is absent from the
neighbors of $v$ and differs from the current color of $v$. -/
@[expose]
def IsGlauberMove (c : (rectGridGraph m n).Coloring (Fin 3)) (v : Fin m × Fin n) (k : Fin 3) :
    Prop :=
  (∀ w, (rectGridGraph m n).Adj v w → k ≠ c w) ∧ k ≠ c v

/-- Definitional unfolding of `ProbabilityTheory.IsGlauberMove`. -/
lemma isGlauberMove_def (c : (rectGridGraph m n).Coloring (Fin 3)) (v : Fin m × Fin n)
    (k : Fin 3) :
    IsGlauberMove c v k ↔ (∀ w, (rectGridGraph m n).Adj v w → k ≠ c w) ∧ k ≠ c v := Iff.rfl

/-- The proposed color of a move avoids every neighbor's color. -/
lemma IsGlauberMove.ne_adj {c : (rectGridGraph m n).Coloring (Fin 3)} {v : Fin m × Fin n}
    {k : Fin 3} (hmv : IsGlauberMove c v k) {w : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj v w) : k ≠ c w :=
  hmv.left w hadj

/-- The proposed color of a move differs from the current color. -/
lemma IsGlauberMove.ne_self {c : (rectGridGraph m n).Coloring (Fin 3)} {v : Fin m × Fin n}
    {k : Fin 3} (hmv : IsGlauberMove c v k) : k ≠ c v :=
  hmv.right

/-- The colors after a move: $k$ at $v$ and unchanged elsewhere. -/
lemma IsGlauberMove.glauberStep_apply {c : (rectGridGraph m n).Coloring (Fin 3)}
    {v : Fin m × Fin n} {k : Fin 3} (hmv : IsGlauberMove c v k) (u : Fin m × Fin n) :
    glauberStep c v k u = if u = v then k else c u := by
  rw [ProbabilityTheory.glauberStep_apply, ite_eq_left hmv.left]

/-- A proposal that is not a move leaves the coloring unchanged. -/
theorem glauberStep_eq_self_of_not_isGlauberMove {c : (rectGridGraph m n).Coloring (Fin 3)}
    {v : Fin m × Fin n} {k : Fin 3} (h : ¬ IsGlauberMove c v k) :
    glauberStep c v k = c := by
  ext u
  rw [ProbabilityTheory.glauberStep_apply]
  by_cases hval : ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w
  · have hk : k = c v := not_not.mp fun hk ↦ h ⟨hval, hk⟩
    rw [ite_eq_left hval]
    split_ifs with huv
    · rw [huv, hk]
    · rfl
  · rw [ite_eq_right hval]

/-- A proposal changes the coloring if and only if it is a move. -/
theorem glauberStep_ne_self_iff {c : (rectGridGraph m n).Coloring (Fin 3)} {v : Fin m × Fin n}
    {k : Fin 3} :
    glauberStep c v k ≠ c ↔ IsGlauberMove c v k := by
  refine ⟨fun h ↦ not_not.mp fun hmv ↦ h (glauberStep_eq_self_of_not_isGlauberMove hmv),
    fun hmv heq ↦ hmv.ne_self ?_⟩
  have hv := hmv.glauberStep_apply v
  rw [heq, ite_eq_left rfl] at hv
  exact hv.symm

/-- The checkerboard coloring with colors `0` and `1`, used below as a witness. -/
private def checker3 (m n : ℕ) : (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ Fin.castSucc (rectGridParity u)) fun h heq ↦
    rectGridParity_ne_of_adj h (Fin.castSucc_injective _ heq)

/-- Non-vacuity: color `2` is a Glauber move at every cell of the checkerboard coloring. -/
example (v : Fin m × Fin n) : IsGlauberMove (checker3 m n) v 2 := by
  refine ⟨fun w _ ↦ ?_, ?_⟩
  · exact (Fin.castSucc_lt_last (rectGridParity w)).ne'
  · exact (Fin.castSucc_lt_last (rectGridParity v)).ne'

end Moves

/-! ### 2. Moves in height coordinates -/

section Heights

/-- Distinct elements of $\mathrm{Fin}\,3$ have distinct integer values. -/
private lemma fin_three_coe_ne {a b : Fin 3} (h : a ≠ b) : ((a : ℕ) : ℤ) ≠ ((b : ℕ) : ℤ) :=
  fun heq ↦ h (Fin.ext (by exact_mod_cast heq))

/-- Elements of $\mathrm{Fin}\,3$ have integer values in $\{0, 1, 2\}$. -/
private lemma fin_three_coe_bounds (a : Fin 3) : 0 ≤ ((a : ℕ) : ℤ) ∧ ((a : ℕ) : ℤ) < 3 :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast a.isLt⟩

/-- Every neighbor of a moved cell sits at the midpoint of its old and new heights. -/
private theorem IsGlauberMove.two_mul_height_neighbor {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {v : Fin m × Fin n} {k : Fin 3}
    (hmv : IsGlauberMove c v k) {w : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj v w) :
    2 * h w = h v + flipHeight (h v) k := by
  have hv := hl.emod_three v
  have hw := hl.emod_three w
  have hkw := fin_three_coe_ne (hmv.ne_adj hadj)
  have hkv := fin_three_coe_ne hmv.ne_self
  have hvw := fin_three_coe_ne (c.valid hadj)
  have hbk := fin_three_coe_bounds k
  have hbv := fin_three_coe_bounds (c v)
  have hbw := fin_three_coe_bounds (c w)
  rw [flipHeight_def]
  rcases hl.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;> split_ifs <;> omega

/-- After a move, the new height at the moved cell differs by one from each neighbor. -/
private lemma IsGlauberMove.natAbs_flipHeight_sub_neighbor
    {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {v : Fin m × Fin n} {k : Fin 3}
    (hmv : IsGlauberMove c v k) {w : Fin m × Fin n} (hadj : (rectGridGraph m n).Adj v w) :
    (flipHeight (h v) k - h w).natAbs = 1 := by
  have hmid := hmv.two_mul_height_neighbor hl hadj
  rcases hl.isHeightFn.sub_eq_one_or hadj with h1 | h1 <;> omega

/-- Updating the height of the moved cell by `ProbabilityTheory.flipHeight` lifts the coloring
after the move. -/
theorem IsGlauberMove.isHeightLift_glauberStep {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {v : Fin m × Fin n} {k : Fin 3}
    (hmv : IsGlauberMove c v k) :
    IsHeightLift (glauberStep c v k) (Function.update h v (flipHeight (h v) k)) := by
  refine ⟨isHeightFn_iff.mpr fun a b hadj ↦ ?_, fun u ↦ ?_⟩
  · rcases eq_or_ne a v with rfl | hav
    · have hba : b ≠ a := ((rectGridGraph m n).ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hba]
      exact hmv.natAbs_flipHeight_sub_neighbor hl hadj
    · rcases eq_or_ne b v with rfl | hbv
      · have key := hmv.natAbs_flipHeight_sub_neighbor hl hadj.symm
        rw [Function.update_self, Function.update_of_ne hav]
        omega
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact isHeightFn_iff.mp hl.isHeightFn hadj
  · rw [hmv.glauberStep_apply u]
    rcases eq_or_ne u v with rfl | huv
    · have hv := hl.emod_three u
      have hkv := fin_three_coe_ne hmv.ne_self
      have hbk := fin_three_coe_bounds k
      rw [Function.update_self, ite_eq_left rfl]
      exact flipHeight_emod hbk.left hbk.right (by omega)
    · rw [Function.update_of_ne huv, ite_eq_right huv]
      exact hl.emod_three u

/-- A cell whose neighbors all sit at one height $h(v) + s$, with $s = \pm 1$, admits the move to
the color of height $h(v) + 2 s$, and that move reflects its height to $h(v) + 2 s$. -/
theorem isGlauberMove_of_forall_adj_height_eq {c : (rectGridGraph m n).Coloring (Fin 3)}
    {h : Fin m × Fin n → ℤ} (hl : IsHeightLift c h) {v : Fin m × Fin n} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hnb : ∀ w, (rectGridGraph m n).Adj v w → h w = h v + s) :
    IsGlauberMove c v (residueThree (h v + 2 * s)) ∧
      flipHeight (h v) (residueThree (h v + 2 * s)) = h v + 2 * s := by
  have hk := residueThree_coe (h v + 2 * s)
  have hv := hl.emod_three v
  refine ⟨⟨fun w hadj heq ↦ ?_, fun heq ↦ ?_⟩, ?_⟩
  · have hw := hl.emod_three w
    have hwv := hnb w hadj
    have hc := congrArg (fun a : Fin 3 ↦ ((a : ℕ) : ℤ)) heq
    simp only [hk] at hc
    rcases hs with rfl | rfl <;> omega
  · have hc := congrArg (fun a : Fin 3 ↦ ((a : ℕ) : ℤ)) heq
    simp only [hk] at hc
    rcases hs with rfl | rfl <;> omega
  · rw [flipHeight_def, hk]
    rcases hs with rfl | rfl <;> split_ifs <;> omega

end Heights

end ProbabilityTheory
