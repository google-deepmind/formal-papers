/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.PathComplex.RegularPath

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Simplicial Face and Degeneracy Operators on Path Spaces

Unsigned Curtis simplicial face maps $\delta_i$ and degeneracy maps $s_j$ on real path spaces
$\Lambda_n(V)$ over an arbitrary vertex type `V`, their complete classical simplicial identities,
and their annihilation in the Grigor'yan--Lin--Muranov--Yau regular quotient $\mathcal{R}_*(V)$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PathComplex.simplicialFaceSucc`: positive-degree unsigned $i$-th simplicial face operator
  $\delta_i \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$.
- `PathComplex.simplicialFace`: $\mathbb{N}$-indexed unsigned $i$-th simplicial face operator
  $\delta_i \colon \Lambda_n(V) \to \Lambda_{n-1}(V)$, sending $0$-paths to `emptyPath`.
- `PathComplex.simplicialDegeneracy`: $j$-th simplicial degeneracy operator
  $s_j \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$ duplicating vertex $j$.

## Main results

- `PathComplex.not_isRegularPath_degeneracy`,
  `PathComplex.simplicialDegeneracy_mem_irregularSubmodule`,
  `PathComplex.regularProj_comp_simplicialDegeneracy`: degeneracy images are irregular and vanish
  under `regularProj`.
- `PathComplex.simplicialFaceSucc_comp_simplicialFaceSucc`,
  `PathComplex.simplicialFace_comp_simplicialFace`: first simplicial identity
  $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ for $i < j$.
- `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_of_lt`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_castSucc`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_succ`,
  `PathComplex.simplicialFaceSucc_comp_simplicialDegeneracy_of_gt`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_of_lt`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_castSucc`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_succ`,
  `PathComplex.simplicialFace_comp_simplicialDegeneracy_of_gt`: second simplicial identity for
  $\delta_i \circ s_j$ across all four index regimes.
- `PathComplex.simplicialDegeneracy_comp_simplicialDegeneracy`: third simplicial identity
  $s_i \circ s_j = s_{j+1} \circ s_i$ for $i \le j$.
- `PathComplex.simplicialDegeneracy_fin_three_ne_zero`,
  `PathComplex.regularProj_simplicialDegeneracy_fin_three`,
  `PathComplex.simplicialFaceSucc_fin_three_middle`: concrete three-vertex evaluation witnesses.

## References

- E. B. Curtis, *Simplicial homotopy theory*, Adv. Math. **6** (1971), 107–209,
  doi:10.1016/0001-8708(71)90015-6.
- A. Grigor'yan, Y. Lin, Yu. V. Muranov, and S.-T. Yau, *Cohomology of digraphs and
  (undirected) graphs*, Asian J. Math. **19** (2015), 887–932,
  doi:10.4310/ajm.2015.v19.n5.a5.
- A. Grigor'yan, Y. Lin, Yu. V. Muranov, and S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. **248** (2020), 564–599, doi:10.1007/s10958-020-04897-9.
* Shiquan Ren, *Simplicial-like Identities for The Paths and The Regular Paths on Discrete
  Sets*, arXiv:2107.09868 (2021) (source licensed under CC BY 4.0).

## Tags

path complex, simplicial identities, face operator, degeneracy operator, regular path space
-/

public section

namespace PathComplex

/-! ### Unsigned simplicial face and degeneracy operators -/

/-- Positive-degree unsigned $i$-th simplicial face operator
$\delta_i \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$, sending
$e_p \mapsto e_{p \circ \mathrm{succAbove}_i}$. -/
@[expose] noncomputable def simplicialFaceSucc (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m :=
  PathHomology.simplicialFaceSucc ℝ V m i

/-- Evaluation of `PathComplex.simplicialFaceSucc` on an elementary path `elemPath p`. -/
@[simp, grind =]
theorem simplicialFaceSucc_elemPath (V : Type*) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    simplicialFaceSucc V m i (elemPath p) = elemPath (p ∘ i.succAbove) := by
  rw [simplicialFaceSucc, elemPath, PathHomology.simplicialFaceSucc_pathBasisElem,
    PathHomology.ElementaryPath.deleteAt_def]; rfl

/-- Definitional unfolding of `PathComplex.simplicialFaceSucc`. -/
theorem simplicialFaceSucc_def (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    simplicialFaceSucc V m i =
      Finsupp.llift (PathSpace V m) ℝ ℝ (Fin (m + 2) → V)
        fun p ↦ elemPath (p ∘ i.succAbove) :=
  pathSpace_linearMap_ext fun p ↦ by rw [simplicialFaceSucc_elemPath, llift_elemPath]

/-- Unsigned $i$-th simplicial face operator $\delta_i \colon \Lambda_n(V) \to \Lambda_{n-1}(V)$,
sending $e_p \mapsto e_{p \circ \mathrm{succAbove}_i}$ for $n = m + 1$ and $e_p \mapsto e_\emptyset$
for $n = 0$. -/
@[expose] noncomputable def simplicialFace (V : Type*) :
    (n : ℕ) → Fin (n + 1) → PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1)
  | 0, _ =>
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V) fun _ ↦ emptyPath V))
  | m + 1, i =>
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (simplicialFaceSucc V m i)

/-- Definitional unfolding of `PathComplex.simplicialFace` in degree `0`. -/
theorem simplicialFace_zero_def (V : Type*) (i : Fin 1) :
    simplicialFace V 0 i =
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V) fun _ ↦ emptyPath V)) := rfl

/-- Definitional unfolding of `PathComplex.simplicialFace` in positive degrees `m + 1`. -/
theorem simplicialFace_succ_def (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    simplicialFace V (m + 1) i =
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (simplicialFaceSucc V m i) := rfl

/-- In degree `0`, every elementary `0`-path maps under `PathComplex.simplicialFace` to
`emptyPath V`. -/
@[grind =]
theorem simplicialFace_zero_elemPath (V : Type*) (i : Fin 1) (p : Fin 1 → V) :
    simplicialFace V 0 i (elemPath p) = emptyPath V := by
  rw [simplicialFace_zero_def, LinearMap.comp_apply, LinearMap.comp_apply, llift_elemPath]
  rfl

/-- Evaluation of `PathComplex.simplicialFace` in degree `m + 1` on `elemPath p`. -/
@[grind =]
theorem simplicialFace_succ_elemPath (V : Type*) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    simplicialFace V (m + 1) i (elemPath p) =
      pathSpaceAtSuccSubOne V m (elemPath (p ∘ i.succAbove)) := by
  rw [simplicialFace_succ_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    simplicialFaceSucc_elemPath]

/-- Transporting `PathComplex.simplicialFace V (m + 1) i` back to `PathSpace V m` via
`pathSpaceAtSuccSubOne` recovers `PathComplex.simplicialFaceSucc V m i`. -/
@[simp↓, grind =]
theorem pathSpaceAtSuccSubOne_symm_comp_simplicialFace (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) i) =
      simplicialFaceSucc V m i := by
  ext ξ; simp [simplicialFace_succ_def]

/-- The $j$-th simplicial degeneracy operator $s_j \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$,
duplicating vertex $p_j$ via `j.castSucc.insertNth (p j) p`. -/
@[expose] noncomputable def simplicialDegeneracy (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) :=
  PathHomology.simplicialDegeneracy ℝ V n j

/-- Evaluation of `PathComplex.simplicialDegeneracy` on an elementary path `elemPath p`. -/
@[simp, grind =]
theorem simplicialDegeneracy_elemPath (V : Type*) (n : ℕ) (j : Fin (n + 1))
    (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n j (elemPath p) = elemPath (j.castSucc.insertNth (p j) p) := by
  rw [simplicialDegeneracy, elemPath, PathHomology.simplicialDegeneracy_pathBasisElem,
    PathHomology.ElementaryPath.duplicateAt_def, PathHomology.ElementaryPath.insertAt_def]; rfl

/-- Definitional unfolding of `PathComplex.simplicialDegeneracy`. -/
theorem simplicialDegeneracy_def (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    simplicialDegeneracy V n j =
      Finsupp.llift (PathSpace V (n + 1)) ℝ ℝ (Fin (n + 1) → V)
        fun p ↦ elemPath (j.castSucc.insertNth (p j) p) :=
  pathSpace_linearMap_ext fun p ↦ by rw [simplicialDegeneracy_elemPath, llift_elemPath]

/-! ### Irregularity and regular quotient annihilation -/

/-- Every degenerate path `j.castSucc.insertNth (p j) p` has equal vertices at $j$ and $j + 1$,
and hence is not regular. -/
theorem not_isRegularPath_degeneracy {V : Type*} {n : ℕ}
    (p : Fin (n + 1) → V) (j : Fin (n + 1)) :
    ¬ IsRegularPath (j.castSucc.insertNth (p j) p) := by
  rw [← PathHomology.ElementaryPath.insertAt_def,
    ← PathHomology.ElementaryPath.duplicateAt_def]
  exact PathHomology.ElementaryPath.not_isRegular_duplicateAt j p

/-- The image of `simplicialDegeneracy V n j` is contained in `irregularSubmodule V (n + 1)`. -/
theorem simplicialDegeneracy_mem_irregularSubmodule (V : Type*) (n : ℕ) (j : Fin (n + 1))
    (ξ : PathSpace V n) :
    simplicialDegeneracy V n j ξ ∈ irregularSubmodule V (n + 1) :=
  PathHomology.simplicialDegeneracy_mem_irregularSubmodule ℝ V n j ξ

/-- Every simplicial degeneracy map induces the zero map $\pi_{n+1} \circ s_j = 0$ on the regular
quotient space $\mathcal{R}_{n+1}(V)$. -/
@[simp, grind =]
theorem regularProj_comp_simplicialDegeneracy (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    (regularProj V (n + 1)).comp (simplicialDegeneracy V n j) = 0 :=
  pathSpace_linearMap_ext fun p ↦ (regularProj_eq_zero_iff _).mpr
    (simplicialDegeneracy_mem_irregularSubmodule V n j (elemPath p))

/-! ### The three classical simplicial identities -/

/-- First simplicial identity $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ in positive
target degrees (`simplicialFaceSucc`). -/
theorem simplicialFaceSucc_comp_simplicialFaceSucc (V : Type*) (m : ℕ)
    {i j : Fin (m + 3)} (hij : i < j) :
    (simplicialFaceSucc V m ⟨i.val, by omega⟩).comp (simplicialFaceSucc V (m + 1) j) =
      (simplicialFaceSucc V m ⟨j.val - 1, by omega⟩).comp (simplicialFaceSucc V (m + 1) i) :=
  PathHomology.simplicialFaceSucc_comp_simplicialFaceSucc ℝ V m hij

/-- First simplicial identity $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ for all
$m \ge 0$ and $0 \le i < j \le m + 1$. -/
theorem simplicialFace_comp_simplicialFace (V : Type*) (m : ℕ)
    {i j : Fin (m + 2)} (hij : i < j) :
    (simplicialFace V m ⟨i.val, by omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) j)) =
      (simplicialFace V m ⟨j.val - 1, by omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (simplicialFace V (m + 1) i)) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    simplicialFace_succ_elemPath, pathSpaceAtSuccSubOne_symm_self]
  rcases m with _ | k
  · rw [simplicialFace_zero_elemPath, simplicialFace_zero_elemPath]
  · have h := DFunLike.congr_fun
      (simplicialFaceSucc_comp_simplicialFaceSucc V k hij) (elemPath p)
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialFaceSucc_elemPath] at h
    simp only [simplicialFace_succ_elemPath, h]

/-- Second simplicial identity (`i < j` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_{j-1} \circ \delta_i$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_lt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    (simplicialFaceSucc V (m + 1) i).comp (simplicialDegeneracy V (m + 1) j) =
      (simplicialDegeneracy V m
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩).comp
        (simplicialFaceSucc V m
          ⟨i.val, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩) :=
  PathHomology.simplicialFaceSucc_comp_simplicialDegeneracy_of_lt ℝ V m hij

/-- Second simplicial identity (`i = j` branch, `simplicialFaceSucc`):
$\delta_j \circ s_j = \mathrm{id}$. -/
@[simp, grind =]
theorem simplicialFaceSucc_comp_simplicialDegeneracy_castSucc (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (simplicialFaceSucc V n j.castSucc).comp (simplicialDegeneracy V n j) = LinearMap.id :=
  PathHomology.simplicialFaceSucc_comp_simplicialDegeneracy_castSucc ℝ V n j

/-- Second simplicial identity (`i = j + 1` branch, `simplicialFaceSucc`):
$\delta_{j+1} \circ s_j = \mathrm{id}$. -/
@[simp, grind =]
theorem simplicialFaceSucc_comp_simplicialDegeneracy_succ (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (simplicialFaceSucc V n j.succ).comp (simplicialDegeneracy V n j) = LinearMap.id :=
  PathHomology.simplicialFaceSucc_comp_simplicialDegeneracy_succ ℝ V n j

/-- Second simplicial identity (`i > j + 1` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_j \circ \delta_{i-1}$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_gt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    (simplicialFaceSucc V (m + 1) i).comp (simplicialDegeneracy V (m + 1) j) =
      (simplicialDegeneracy V m
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩).comp
        (simplicialFaceSucc V m
          ⟨i.val - 1, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩) :=
  PathHomology.simplicialFaceSucc_comp_simplicialDegeneracy_of_gt ℝ V m hij

/-- Second simplicial identity (`i < j` branch, `simplicialFace` in positive degree $n = m + 1$):
$\delta_i \circ s_j = s_{j-1} \circ \delta_i$. -/
theorem simplicialFace_comp_simplicialDegeneracy_of_lt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    (pathSpaceAtSuccSubOne V (m + 1)).symm.toLinearMap.comp
        ((simplicialFace V (m + 2) i).comp (simplicialDegeneracy V (m + 1) j)) =
      (simplicialDegeneracy V m
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp
          (simplicialFace V (m + 1)
            ⟨i.val, by
              have := j.isLt; have h := Fin.lt_def.mp hij
              rw [Fin.val_castSucc] at h; omega⟩)) := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    pathSpaceAtSuccSubOne_symm_comp_simplicialFace]
  exact simplicialFaceSucc_comp_simplicialDegeneracy_of_lt V m hij

/-- Second simplicial identity (`i = j` branch, `simplicialFace`):
$\delta_j \circ s_j = \mathrm{id}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_castSucc (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (pathSpaceAtSuccSubOne V n).symm.toLinearMap.comp
        ((simplicialFace V (n + 1) j.castSucc).comp (simplicialDegeneracy V n j)) =
      LinearMap.id := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    simplicialFaceSucc_comp_simplicialDegeneracy_castSucc]

/-- Second simplicial identity (`i = j + 1` branch, `simplicialFace`):
$\delta_{j+1} \circ s_j = \mathrm{id}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_succ (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) :
    (pathSpaceAtSuccSubOne V n).symm.toLinearMap.comp
        ((simplicialFace V (n + 1) j.succ).comp (simplicialDegeneracy V n j)) =
      LinearMap.id := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    simplicialFaceSucc_comp_simplicialDegeneracy_succ]

/-- Second simplicial identity (`i > j + 1` branch, `simplicialFace` in positive degree
$n = m + 1$): $\delta_i \circ s_j = s_j \circ \delta_{i-1}$. -/
theorem simplicialFace_comp_simplicialDegeneracy_of_gt (V : Type*) (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    (pathSpaceAtSuccSubOne V (m + 1)).symm.toLinearMap.comp
        ((simplicialFace V (m + 2) i).comp (simplicialDegeneracy V (m + 1) j)) =
      (simplicialDegeneracy V m
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩).comp
        ((pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp
          (simplicialFace V (m + 1)
            ⟨i.val - 1, by
              have := i.isLt; have h := Fin.lt_def.mp hij
              rw [Fin.val_succ] at h; omega⟩)) := by
  rw [← LinearMap.comp_assoc, pathSpaceAtSuccSubOne_symm_comp_simplicialFace,
    pathSpaceAtSuccSubOne_symm_comp_simplicialFace]
  exact simplicialFaceSucc_comp_simplicialDegeneracy_of_gt V m hij

/-- Third simplicial identity $s_i \circ s_j = s_{j+1} \circ s_i$ for $0 \le i \le j \le n$. -/
theorem simplicialDegeneracy_comp_simplicialDegeneracy (V : Type*) (n : ℕ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    (simplicialDegeneracy V (n + 1) i.castSucc).comp (simplicialDegeneracy V n j) =
      (simplicialDegeneracy V (n + 1) j.succ).comp (simplicialDegeneracy V n i) :=
  PathHomology.simplicialDegeneracy_comp_simplicialDegeneracy ℝ V n hij

/-! ### Separating witnesses on `Fin 3` -/

/-- Separating witness: $s_0(e_{01}) \neq 0$ in $\Lambda_2(\mathrm{Fin}\, 3)$. -/
theorem simplicialDegeneracy_fin_three_ne_zero :
    simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1]) ≠ 0 := by
  rw [simplicialDegeneracy_elemPath]; exact elemPath_ne_zero _

/-- Separating witness: $\pi_2(s_0(e_{01})) = 0$ in $\mathcal{R}_2(\mathrm{Fin}\, 3)$. -/
theorem regularProj_simplicialDegeneracy_fin_three :
    regularProj (Fin 3) 2 (simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1])) = 0 :=
  DFunLike.congr_fun (regularProj_comp_simplicialDegeneracy (Fin 3) 1 0) (elemPath ![0, 1])

/-- Evaluation witness: $\delta_1(e_{012}) = e_{02}$ in $\Lambda_1(\mathrm{Fin}\, 3)$. -/
theorem simplicialFaceSucc_fin_three_middle :
    simplicialFaceSucc (Fin 3) 1 1 (elemPath ![0, 1, 2]) = elemPath ![0, 2] := by
  rw [simplicialFaceSucc_elemPath]
  congr 1; ext i; fin_cases i <;> rfl

end PathComplex

end
