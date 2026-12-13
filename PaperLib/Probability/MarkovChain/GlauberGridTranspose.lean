/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridColoring

/-!
# Transposing the grid in Glauber dynamics

Swapping the two coordinates is a graph isomorphism from the $m \times n$ grid to the
$n \times m$ grid. It carries proper colorings to proper colorings and Glauber moves to Glauber
moves, so single-site Glauber dynamics on $3$-colorings has the same mixing time on both grids.

## Main results

- `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_comm`: the Glauber mixing time on the
  $m \times n$ grid equals the one on the $n \times m$ grid.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

section Transpose

open Combinatorics.Grid SimpleGraph

variable {m n q : ℕ}

/-- Transposition of colorings, `SimpleGraph.coloringCongr` along
`Combinatorics.Grid.rectGridSwapIso`, reads cell $(j, i)$ off cell $(i, j)$. -/
private lemma coloringCongr_rectGridSwapIso_apply (c : (rectGridGraph m n).Coloring (Fin q))
    (u : Fin n × Fin m) :
    coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q)) c u = c u.swap := rfl

/-- A Glauber move commutes with transposition. -/
private lemma glauberStep_coloringCongr_rectGridSwapIso (c : (rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) :
    glauberStep (coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q)) c) v.swap k =
      coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q)) (glauberStep c v k) := by
  have hcond : (∀ w, (rectGridGraph n m).Adj v.swap w → k ≠ c w.swap) ↔
      ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w := by
    constructor
    · intro h w hw
      exact h w.swap ((rectGridSwapIso m n).map_rel_iff'.mpr hw)
    · intro h w hw
      exact h w.swap ((rectGridSwapIso m n).map_rel_iff'.mp hw)
  ext u
  have hu : u = v.swap ↔ u.swap = v := by
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  simp only [glauberStep_apply, coloringCongr_rectGridSwapIso_apply, hcond, hu]

/-- The Glauber matrix of the $n \times m$ grid, relabeled by transposition, is the Glauber matrix
of the $m \times n$ grid. -/
private lemma submatrix_glauberGridColoringMatrix_rectGridSwapIso (m n q : ℕ) :
    (glauberGridColoringMatrix n m q).submatrix
        (coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q)))
        (coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q))) =
      glauberGridColoringMatrix m n q := by
  ext c c'
  set τ := coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q))
  have hcard : (univ.filter fun p : (Fin n × Fin m) × Fin q ↦
        glauberStep (τ c) p.fst p.snd = τ c').card =
      (univ.filter fun p : (Fin m × Fin n) × Fin q ↦ glauberStep c p.fst p.snd = c').card := by
    refine card_equiv ((Equiv.prodComm (Fin n) (Fin m)).prodCongr (Equiv.refl _)) ?_
    rintro ⟨v, k⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Equiv.coe_prodComm,
      Equiv.coe_refl, Prod.map_apply, id_eq]
    rw [show v = (v.swap).swap from rfl, glauberStep_coloringCongr_rectGridSwapIso]
    exact τ.injective.eq_iff
  rw [Matrix.submatrix_apply, glauberGridColoringMatrix_def, glauberGridColoringMatrix_def,
    Matrix.of_apply, Matrix.of_apply, Nat.mul_comm n m]
  exact congrArg (fun r : ℕ ↦ (1 / ((m * n * q : ℕ) : ℝ)) * (r : ℝ)) hcard

/-- The Glauber mixing time on proper colorings of the $m \times n$ grid equals the one on the
$n \times m$ grid. -/
theorem mixingTime_glauberGridColoringMatrix_comm (m n q : ℕ) (ε : ℝ) :
    (glauberGridColoringMatrix m n q).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin q))) ε =
      (glauberGridColoringMatrix n m q).mixingTime
        (uniformDist ((rectGridGraph n m).Coloring (Fin q))) ε := by
  set τ := coloringCongr (rectGridSwapIso m n) (Equiv.refl (Fin q))
  have hπ : uniformDist ((rectGridGraph n m).Coloring (Fin q)) ∘ τ =
      uniformDist ((rectGridGraph m n).Coloring (Fin q)) := by
    ext c
    simp only [Function.comp_apply, uniformDist_def, Fintype.card_congr τ]
  rw [← mixingTime_submatrix_equiv τ, hπ, submatrix_glauberGridColoringMatrix_rectGridSwapIso]

end Transpose

end ProbabilityTheory
