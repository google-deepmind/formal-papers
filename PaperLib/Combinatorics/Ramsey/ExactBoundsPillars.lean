module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Fin.VecNotation

/-!
# Exact Clique Ramsey Upper Bounds: Computer-Assisted Pillars and Base Witnesses

This module supplies the canonical missing-pillar computer-assisted upper bounds for small two-color
and multicolor clique Ramsey numbers, their color-permutation corollaries, and unmarked base-case
and sharpness theorems proved under standard Lean axioms from
`PaperLib.Combinatorics.Ramsey.DiagonalBounds`.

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
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    intro C
    by_cases h0 : ∃ e : (⊤ : SimpleGraph (Fin 9)).edgeSet, C e = 0
    · rcases h0 with ⟨⟨e, he⟩, hce⟩
      induction e using Sym2.inductionOn with | mk x y =>
      have hadj : (C.labelGraph 0).Adj x y :=
        (EdgeLabeling.labelGraph_adj x y).mpr ⟨he, hce⟩
      have hne : x ≠ y := (⊤ : SimpleGraph (Fin 9)).ne_of_adj he
      have h2 : (⊤ : SimpleGraph (Fin 2)) ⊑ C.labelGraph 0 :=
        ⟨⟨⟨fun i ↦ if i = 0 then x else y, by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hij rfl).elim⟩, by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all⟩⟩
      exact ⟨0, h2⟩
    · push Not at h0
      let f : Fin 3 → Fin 2 := fun c ↦ if c = 1 then 0 else 1
      let C' : TopEdgeLabeling (Fin 9) (Fin 2) := C.compRight f
      have h0eq : C'.labelGraph 0 = C.labelGraph 1 := by
        ext x y
        simp only [EdgeLabeling.labelGraph_adj, C', EdgeLabeling.compRight_apply, f]
        constructor
        · rintro ⟨H, hH⟩
          split_ifs at hH with h1
          · exact ⟨H, h1⟩
          · exact absurd hH (by decide)
        · rintro ⟨H, hH⟩
          exact ⟨H, by simp [hH]⟩
      have h1eq : C'.labelGraph 1 = C.labelGraph 2 := by
        ext x y
        simp only [EdgeLabeling.labelGraph_adj, C', EdgeLabeling.compRight_apply, f]
        constructor
        · rintro ⟨H, hH⟩
          refine ⟨H, ?_⟩
          have hne0 : C ⟨s(x, y), H⟩ ≠ 0 := h0 ⟨s(x, y), H⟩
          have hne1 : C ⟨s(x, y), H⟩ ≠ 1 := by
            intro h1
            simp [h1] at hH
          rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (C ⟨s(x, y), H⟩) with
            hc | hc | hc <;> simp_all
        · rintro ⟨H, hH⟩
          exact ⟨H, by simp [hH]⟩
      have hR : (⊤ : SimpleGraph (Fin 9)).IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) :=
        cliqueRamsey_le_iff.mp cliqueRamsey_three_four.le
      rcases isEdgeRamsey₂_iff.mp hR C' with h3 | h4
      · exact ⟨1, h0eq ▸ h3⟩
      · exact ⟨2, h1eq ▸ h4⟩
  · suffices hlt : 8 < multicolorCliqueRamsey ![2, 3, 4] by omega
    rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff]
    have hlt34 : 8 < cliqueRamsey 3 4 := by rw [cliqueRamsey_three_four]; decide
    rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff] at hlt34
    push Not at hlt34
    rcases hlt34 with ⟨C', h3, h4⟩
    intro h
    obtain ⟨i, hi⟩ := h (C'.compRight Fin.succ)
    fin_cases i
    · have hi' : (⊤ : SimpleGraph (Fin 2)) ⊑ (C'.compRight Fin.succ).labelGraph 0 := hi
      obtain ⟨g⟩ := hi'
      have hadj : ((C'.compRight Fin.succ).labelGraph 0).Adj (g 0) (g 1) :=
        g.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
      obtain ⟨_, h0⟩ := (EdgeLabeling.labelGraph_adj (g 0) (g 1)).mp hadj
      exact Fin.succ_ne_zero _ h0
    · have hlg : (C'.compRight Fin.succ).labelGraph 1 = C'.labelGraph 0 := by
        simpa using C'.labelGraph_compRight_of_injective (Fin.succ_injective _) 0
      have hi' : (⊤ : SimpleGraph (Fin 3)) ⊑ C'.labelGraph 0 :=
        hlg ▸ (hi : (⊤ : SimpleGraph (Fin 3)) ⊑ _)
      obtain ⟨g⟩ := hi'
      exact h3.false g
    · have hlg : (C'.compRight Fin.succ).labelGraph 2 = C'.labelGraph 1 := by
        simpa using C'.labelGraph_compRight_of_injective (Fin.succ_injective _) 1
      have hi' : (⊤ : SimpleGraph (Fin 4)) ⊑ C'.labelGraph 1 :=
        hlg ▸ (hi : (⊤ : SimpleGraph (Fin 4)) ⊑ _)
      obtain ⟨g⟩ := hi'
      exact h4.false g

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
