module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.Ramsey.ExactValues

/-!
# Exact Clique Ramsey Upper Bounds: Computer-Assisted Pillars and Base Witnesses

This module supplies the canonical missing-pillar computer-assisted upper bounds for small two-color
and multicolor clique Ramsey numbers, their color-permutation corollaries, and unmarked base-case
and sharpness theorems proved under standard Lean axioms from
`PaperLib.Combinatorics.Ramsey.DiagonalBounds` and
`PaperLib.Combinatorics.Ramsey.ExactValues`.

1. **Base cases and threshold sharpness (standard Lean axioms)**:
   - `PaperLib.SimpleGraph.cliqueRamsey_two_five_eq`: `R(2, 5) = 5`.
   - `PaperLib.SimpleGraph.multicolorCliqueRamsey_two_three_four_eq`: `R(2, 3, 4) = 9`, showing how
     lowering the first clique requirement from `3` to `2` reduces `R(3, 3, 4) ≤ 30` to `9`.
   - `PaperLib.SimpleGraph.not_cliqueRamsey_three_four_le_eight`: `¬ cliqueRamsey 3 4 ≤ 8`
     (sharpness of `R(3, 4) = 9`).
   - `PaperLib.SimpleGraph.not_multicolorCliqueRamsey_three_three_four_le_eight`:
     `¬ multicolorCliqueRamsey ![3, 3, 4] ≤ 8`.
2. **Computer-assisted published upper-bound pillars (`megatheorem`)**:
   - `PaperLib.SimpleGraph.cliqueRamsey_four_five_le`: `cliqueRamsey 4 5 ≤ 25`
     (McKay and Radziszowski, 1995).
   - `PaperLib.SimpleGraph.multicolorCliqueRamsey_three_three_four_le`:
     `multicolorCliqueRamsey ![3, 3, 4] ≤ 30` (Codish, Frank, Itzhakov, and Miller, 2016).
   - `PaperLib.SimpleGraph.multicolorCliqueRamsey_four_three_le`:
     `multicolorCliqueRamsey (fun _ : Fin 4 ↦ 3) ≤ 62` (Fettes, Kramer, and Radziszowski, 2004).
3. **Symmetry corollaries (`@[megatheorem_corollary]`)**:
   - `PaperLib.SimpleGraph.cliqueRamsey_five_four_le`: `cliqueRamsey 5 4 ≤ 25`.
   - `PaperLib.SimpleGraph.multicolorCliqueRamsey_three_four_three_le`:
     `multicolorCliqueRamsey ![3, 4, 3] ≤ 30`.
   - `PaperLib.SimpleGraph.multicolorCliqueRamsey_four_three_three_le`:
     `multicolorCliqueRamsey ![4, 3, 3] ≤ 30`.

## Main declarations

- `PaperLib.SimpleGraph.cliqueRamsey_two_five_eq`
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_two_three_four_eq`
- `PaperLib.SimpleGraph.not_cliqueRamsey_three_four_le_eight`
- `PaperLib.SimpleGraph.not_multicolorCliqueRamsey_three_three_four_le_eight`
- `PaperLib.SimpleGraph.cliqueRamsey_four_five_le`
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_three_three_four_le`
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_four_three_le`
- `PaperLib.SimpleGraph.cliqueRamsey_five_four_le`
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_three_four_three_le`
- `PaperLib.SimpleGraph.multicolorCliqueRamsey_four_three_three_le`

## References

* Luis Boza, *New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and
  $R(3,3,6)$*, arXiv:2603.10851 (2026) (source licensed under CC BY 4.0).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Base Cases and Sharpness Witnesses (Standard Lean Axioms) -/

section BaseCaseAndSharpness

/-- Exact two-color base evaluation `R(2, 5) = 5`. -/
theorem cliqueRamsey_two_five_eq : cliqueRamsey 2 5 = 5 :=
  cliqueRamsey_two_left (by decide)

/-- Sharpness of `R(3, 4) = 9`: `K_8` is not edge-Ramsey for `(K_3, K_4)`. -/
theorem not_cliqueRamsey_three_four_le_eight : ¬ cliqueRamsey 3 4 ≤ 8 := by
  rw [cliqueRamsey_three_four]
  decide

/-- Dropping a color requirement of `2` reduces `R(2, 3, 4)` to `R(3, 4) = 9`, showing how
lowering `3` to `2` in `R(3, 3, 4) ≤ 30` drops the Ramsey threshold from `30` to `9`. -/
theorem multicolorCliqueRamsey_two_three_four_eq : multicolorCliqueRamsey ![2, 3, 4] = 9 := by
  calc
    _ = multicolorCliqueRamsey ![3, 4] := multicolorCliqueRamsey_cons_two _
    _ = cliqueRamsey 3 4 := multicolorCliqueRamsey_fin_two _
    _ = 9 := cliqueRamsey_three_four

/-- Lower-bound sharpness for `R(3, 3, 4)`: `multicolorCliqueRamsey ![3, 3, 4]` cannot be bounded
above by `8`, by monotonicity from `R(2, 3, 4) = 9`. -/
theorem not_multicolorCliqueRamsey_three_three_four_le_eight :
    ¬ multicolorCliqueRamsey ![3, 3, 4] ≤ 8 := by
  have hmono : multicolorCliqueRamsey ![2, 3, 4] ≤ multicolorCliqueRamsey ![3, 3, 4] :=
    multicolorCliqueRamsey_mono fun i ↦ by fin_cases i <;> decide
  rw [multicolorCliqueRamsey_two_three_four_eq] at hmono
  omega

end BaseCaseAndSharpness

/-! ### 2. Published Computer-Assisted Exact Ramsey Pillars and Symmetry Corollaries -/

section MegatheoremPillars

/-- **McKay–Radziszowski upper bound for `R(4, 5)`** (B. D. McKay and S. P. Radziszowski, 1995,
*J. Graph Theory* 19, 309–322): `cliqueRamsey 4 5 ≤ 25`. -/
megatheorem cliqueRamsey_four_five_le : cliqueRamsey 4 5 ≤ 25

/-- **Codish–Frank–Itzhakov–Miller upper bound for `R(3, 3, 4)`** (M. Codish, M. Frank,
A. Itzhakov, and A. Miller, 2016, *Constraints* 21, 375–393):
`multicolorCliqueRamsey ![3, 3, 4] ≤ 30`. -/
megatheorem multicolorCliqueRamsey_three_three_four_le :
  multicolorCliqueRamsey ![3, 3, 4] ≤ 30

/-- **Fettes–Kramer–Radziszowski upper bound for `R(3, 3, 3, 3)`** (S. Fettes, R. L. Kramer,
and S. P. Radziszowski, 2004, *Ars Combinatoria* 72, 41–63):
`multicolorCliqueRamsey (fun _ : Fin 4 ↦ 3) ≤ 62`. -/
megatheorem multicolorCliqueRamsey_four_three_le :
  multicolorCliqueRamsey (fun _ : Fin 4 ↦ 3) ≤ 62

/-- Color-symmetry corollary of `cliqueRamsey_four_five_le`: `cliqueRamsey 5 4 ≤ 25`. -/
@[megatheorem_corollary]
theorem cliqueRamsey_five_four_le : cliqueRamsey 5 4 ≤ 25 := by
  rw [cliqueRamsey_comm]
  exact cliqueRamsey_four_five_le

/-- Palette-permutation corollary of `multicolorCliqueRamsey_three_three_four_le`:
`multicolorCliqueRamsey ![3, 4, 3] ≤ 30`. -/
@[megatheorem_corollary]
theorem multicolorCliqueRamsey_three_four_three_le :
    multicolorCliqueRamsey ![3, 4, 3] ≤ 30 := by
  have heq : (![3, 4, 3] : Fin 3 → ℕ) = ![3, 3, 4] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [heq, multicolorCliqueRamsey_comp_equiv]
  exact multicolorCliqueRamsey_three_three_four_le

/-- Palette-permutation corollary of `multicolorCliqueRamsey_three_three_four_le`:
`multicolorCliqueRamsey ![4, 3, 3] ≤ 30`. -/
@[megatheorem_corollary]
theorem multicolorCliqueRamsey_four_three_three_le :
    multicolorCliqueRamsey ![4, 3, 3] ≤ 30 := by
  have heq : (![4, 3, 3] : Fin 3 → ℕ) = ![3, 3, 4] ∘ Equiv.swap (0 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [heq, multicolorCliqueRamsey_comp_equiv]
  exact multicolorCliqueRamsey_three_three_four_le

end MegatheoremPillars

end PaperLib.SimpleGraph
