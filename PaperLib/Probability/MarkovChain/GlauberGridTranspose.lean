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

## Main definitions

- `ProbabilityTheory.transposeColoring`: the coloring of the $n \times m$ grid read off a coloring
  of the $m \times n$ grid.

## Main results

- `ProbabilityTheory.mixingTime_submatrix_equiv`: relabeling the states of a chain along an
  equivalence does not change its mixing time.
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

section Relabel

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Powers commute with relabeling along an equivalence. -/
lemma submatrix_pow_equiv (e : S ≃ T) (P : Matrix T T ℝ) (t : ℕ) :
    (P.submatrix e e) ^ t = (P ^ t).submatrix e e := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

omit [DecidableEq S] [DecidableEq T] in
/-- Total-variation distance does not change under relabeling. -/
lemma tvDistVec_comp_equiv (e : S ≃ T) (μ ν : T → ℝ) :
    tvDistVec (μ ∘ e) (ν ∘ e) = tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  exact Equiv.sum_comp e fun x ↦ |μ x - ν x|

omit [DecidableEq S] [DecidableEq T] in
/-- A probability vector relabeled along an equivalence is a probability vector. -/
lemma isProbDist_comp_equiv (e : S ≃ T) {ν : T → ℝ} (h : IsProbDist ν) :
    IsProbDist (ν ∘ e) := by
  rw [isProbDist_def] at h ⊢
  refine ⟨fun x ↦ h.left (e x), ?_⟩
  rw [← h.right]
  exact Equiv.sum_comp e ν

/-- The worst-case total-variation distance does not change under relabeling. -/
lemma maxTvDist_submatrix_equiv (e : S ≃ T) (P : Matrix T T ℝ) (π : T → ℝ) (t : ℕ) :
    (P.submatrix e e).maxTvDist (π ∘ e) t = P.maxTvDist π t := by
  rw [Matrix.maxTvDist_def, Matrix.maxTvDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, submatrix_pow_equiv, Matrix.submatrix_vecMul_equiv,
    tvDistVec_comp_equiv]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν ∘ e.symm, isProbDist_comp_equiv e.symm hν, rfl⟩
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν ∘ e, isProbDist_comp_equiv e hν, ?_⟩
    congr 2
    ext x
    simp

/-- Relabeling the states of a chain along an equivalence does not change its mixing time. -/
theorem mixingTime_submatrix_equiv (e : S ≃ T) (P : Matrix T T ℝ) (π : T → ℝ) (ε : ℝ) :
    (P.submatrix e e).mixingTime (π ∘ e) ε = P.mixingTime π ε := by
  simp only [Matrix.mixingTime_def, maxTvDist_submatrix_equiv]

end Relabel

section Transpose

open Combinatorics.Grid

variable {m n q : ℕ}

/-- Swapping coordinates preserves grid adjacency. -/
lemma rectGridGraph_adj_swap {u w : Fin n × Fin m} :
    (rectGridGraph n m).Adj u w ↔ (rectGridGraph m n).Adj u.swap w.swap := by
  simp only [rectGridGraph_adj, rectGridDist_def, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

/-- The coloring of the $n \times m$ grid that gives cell $(j, i)$ the color of cell $(i, j)$. -/
@[expose] def transposeColoring (c : (rectGridGraph m n).Coloring (Fin q)) :
    (rectGridGraph n m).Coloring (Fin q) :=
  SimpleGraph.Coloring.mk (fun u ↦ c u.swap) fun hadj ↦ c.valid (rectGridGraph_adj_swap.mp hadj)

/-- Pointwise value of `ProbabilityTheory.transposeColoring`. -/
@[simp]
lemma transposeColoring_apply (c : (rectGridGraph m n).Coloring (Fin q)) (u : Fin n × Fin m) :
    transposeColoring c u = c u.swap := rfl

/-- Transposing colorings is an equivalence. -/
@[expose] def transposeEquiv (m n q : ℕ) :
    (rectGridGraph m n).Coloring (Fin q) ≃ (rectGridGraph n m).Coloring (Fin q) where
  toFun := transposeColoring
  invFun := transposeColoring
  left_inv c := by ext u; rfl
  right_inv c := by ext u; rfl

/-- `ProbabilityTheory.transposeEquiv` acts as `ProbabilityTheory.transposeColoring`. -/
@[simp]
lemma transposeEquiv_apply (c : (rectGridGraph m n).Coloring (Fin q)) :
    transposeEquiv m n q c = transposeColoring c := rfl

/-- A Glauber move commutes with transposition. -/
lemma glauberStep_transposeColoring (c : (rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) :
    glauberStep (transposeColoring c) v.swap k = transposeColoring (glauberStep c v k) := by
  have hcond : (∀ w, (rectGridGraph n m).Adj v.swap w → k ≠ c w.swap) ↔
      ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w := by
    constructor
    · intro h w hw
      exact h w.swap (rectGridGraph_adj_swap.mpr hw)
    · intro h w hw
      exact h w.swap (rectGridGraph_adj_swap.mp hw)
  ext u
  have hu : u = v.swap ↔ u.swap = v := by
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  simp only [glauberStep_apply, transposeColoring_apply, hcond, hu]

/-- Glauber transition probabilities are the same on the transposed grid. -/
lemma glauberGridColoringMatrix_transposeColoring (c c' : (rectGridGraph m n).Coloring (Fin q)) :
    glauberGridColoringMatrix n m q (transposeColoring c) (transposeColoring c') =
      glauberGridColoringMatrix m n q c c' := by
  have hcard : (univ.filter fun p : (Fin n × Fin m) × Fin q ↦
        glauberStep (transposeColoring c) p.fst p.snd = transposeColoring c').card =
      (univ.filter fun p : (Fin m × Fin n) × Fin q ↦ glauberStep c p.fst p.snd = c').card := by
    refine card_equiv ((Equiv.prodComm (Fin n) (Fin m)).prodCongr (Equiv.refl _)) ?_
    rintro ⟨v, k⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Equiv.coe_prodComm,
      Equiv.coe_refl, Prod.map_apply, id_eq]
    rw [show v = (v.swap).swap from rfl, glauberStep_transposeColoring]
    exact (transposeEquiv m n q).injective.eq_iff
  rw [glauberGridColoringMatrix_def, glauberGridColoringMatrix_def, Matrix.of_apply,
    Matrix.of_apply, Nat.mul_comm n m]
  exact congrArg (fun r : ℕ ↦ (1 / ((m * n * q : ℕ) : ℝ)) * (r : ℝ)) hcard

/-- The Glauber matrix of the $n \times m$ grid, relabeled by transposition, is the Glauber matrix
of the $m \times n$ grid. -/
lemma submatrix_glauberGridColoringMatrix_transposeEquiv (m n q : ℕ) :
    (glauberGridColoringMatrix n m q).submatrix (transposeEquiv m n q) (transposeEquiv m n q) =
      glauberGridColoringMatrix m n q := by
  ext c c'
  exact glauberGridColoringMatrix_transposeColoring c c'

/-- The Glauber mixing time on proper colorings of the $m \times n$ grid equals the one on the
$n \times m$ grid. -/
theorem mixingTime_glauberGridColoringMatrix_comm (m n q : ℕ) (ε : ℝ) :
    (glauberGridColoringMatrix m n q).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin q))) ε =
      (glauberGridColoringMatrix n m q).mixingTime
        (uniformDist ((rectGridGraph n m).Coloring (Fin q))) ε := by
  have hπ : uniformDist ((rectGridGraph n m).Coloring (Fin q)) ∘ transposeEquiv m n q =
      uniformDist ((rectGridGraph m n).Coloring (Fin q)) := by
    ext c
    simp only [Function.comp_apply, uniformDist_def, Fintype.card_congr (transposeEquiv m n q)]
  rw [← mixingTime_submatrix_equiv (transposeEquiv m n q), hπ,
    submatrix_glauberGridColoringMatrix_transposeEquiv]

end Transpose

end ProbabilityTheory
