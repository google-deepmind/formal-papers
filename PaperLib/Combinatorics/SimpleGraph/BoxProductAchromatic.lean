module

public import PaperLib.Combinatorics.SimpleGraph.AchromaticNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Colorings and Achromatic Numbers of Cartesian Products of Complete Graphs

This module develops the matrix formulation of complete proper vertex colorings of Cartesian
products of complete graphs $K_\alpha \square K_\beta$, frequency and neighborhood upper bounds
on the number of colors, a row-complete column-extension construction, and the asymptotic
limit conjecture for $\mathrm{achr}(K_p \square K_q) / q$.

## Main declarations

- **Box-matrix predicates**:
  `SimpleGraph.IsProperBoxMatrix`, `SimpleGraph.isProperBoxMatrix_def`,
  `SimpleGraph.isProperBoxMatrix_iff`, `SimpleGraph.IsCompleteBoxMatrix`,
  `SimpleGraph.isCompleteBoxMatrix_def`, `SimpleGraph.isCompleteBoxMatrix_iff`,
  `SimpleGraph.IsCompleteBoxMatrix.isProperBoxMatrix`,
  `SimpleGraph.IsCompleteBoxMatrix.surjective`,
  `SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty`,
  `SimpleGraph.IsRowCompleteBoxMatrix`, `SimpleGraph.isRowCompleteBoxMatrix_def`,
  `SimpleGraph.isRowCompleteBoxMatrix_iff`,
  `SimpleGraph.IsRowCompleteBoxMatrix.isProperBoxMatrix`,
  `SimpleGraph.IsRowCompleteBoxMatrix.isCompleteBoxMatrix`,
  `SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty`.
- **Graph coloring correspondence**:
  `SimpleGraph.Coloring.ofBoxMatrix`, `SimpleGraph.Coloring.ofBoxMatrix_apply`,
  `SimpleGraph.isProperBoxMatrix_curry_iff`, `SimpleGraph.exists_coloring_iff_isProperBoxMatrix`,
  `SimpleGraph.isCompleteBoxMatrix_curry_iff`, `SimpleGraph.isComplete_ofBoxMatrix_iff`,
  `SimpleGraph.completeColorable_completeGraph_boxProd_iff`,
  `SimpleGraph.achromaticNumber_completeGraph_boxProd_comm`.
- **Frequency and neighborhood bounds**:
  `SimpleGraph.boxMatrixFreq`, `SimpleGraph.boxMatrixFreq_def`,
  `SimpleGraph.boxMatrixFreq_eq_card`,
  `SimpleGraph.IsProperBoxMatrix.boxMatrixFreq_le_left`,
  `SimpleGraph.IsProperBoxMatrix.boxMatrixFreq_le_right`,
  `SimpleGraph.IsCompleteBoxMatrix.one_le_boxMatrixFreq`,
  `SimpleGraph.mul_card_le_of_le_boxMatrixFreq`,
  `SimpleGraph.IsCompleteBoxMatrix.card_le_boxMatrixFreq_mul_add_sub`.
- **Row-complete column extension**:
  `SimpleGraph.IsRowCompleteBoxMatrix.exists_succ_option`,
  `SimpleGraph.le_achromaticNumber_completeGraph_boxProd_succ_of_rowComplete`.
- **Asymptotic limit conjecture**:
  `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`,
  `SimpleGraph.completeBoxProductAchromaticLimitConjecture_def`,
  `SimpleGraph.completeBoxProductAchromaticLimitConjecture_iff`.

## References

* Mirko Horňák, *On the achromatic number of the Cartesian product of two complete graphs*,
  arXiv:2207.01023 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Box-Matrix Predicates -/

section BoxMatrixPredicates

variable {α β γ : Type*}

/-- A matrix `M : α → β → γ` is **proper** (`IsProperBoxMatrix M`) if every row `M i` and every
column `fun i ↦ M i j` is injective. -/
@[expose] def IsProperBoxMatrix (M : α → β → γ) : Prop :=
  (∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i ↦ M i j)

/-- Definitional expansion of `SimpleGraph.IsProperBoxMatrix`. -/
theorem isProperBoxMatrix_def (M : α → β → γ) :
    IsProperBoxMatrix M =
      ((∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i ↦ M i j)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsProperBoxMatrix`. -/
theorem isProperBoxMatrix_iff (M : α → β → γ) :
    IsProperBoxMatrix M ↔
      (∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i ↦ M i j) :=
  Iff.rfl

/-- A matrix `M : α → β → γ` is **complete** (`IsCompleteBoxMatrix M`) if it is proper,
surjective onto `γ`, and every pair of distinct colors `c₁ ≠ c₂` occurs together in some row or
in some column. -/
@[expose] def IsCompleteBoxMatrix (M : α → β → γ) : Prop :=
  IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
    ∀ c₁ c₂ : γ, c₁ ≠ c₂ →
      (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨ (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂)

/-- Definitional expansion of `SimpleGraph.IsCompleteBoxMatrix`. -/
theorem isCompleteBoxMatrix_def (M : α → β → γ) :
    IsCompleteBoxMatrix M =
      (IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
        ∀ c₁ c₂ : γ, c₁ ≠ c₂ →
          (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨ (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsCompleteBoxMatrix`. -/
theorem isCompleteBoxMatrix_iff (M : α → β → γ) :
    IsCompleteBoxMatrix M ↔
      IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
        ∀ c₁ c₂ : γ, c₁ ≠ c₂ →
          (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨ (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂) :=
  Iff.rfl

/-- A complete box matrix is proper. -/
theorem IsCompleteBoxMatrix.isProperBoxMatrix {M : α → β → γ} (hM : IsCompleteBoxMatrix M) :
    IsProperBoxMatrix M :=
  hM.1

/-- A complete box matrix is surjective onto `γ`. -/
theorem IsCompleteBoxMatrix.surjective {M : α → β → γ} (hM : IsCompleteBoxMatrix M) :
    Function.Surjective (Function.uncurry M) :=
  hM.2.1

/-- On nonempty index types, completeness of `M` reduces to properness plus pairwise row/column
coverage of distinct colors. -/
theorem isCompleteBoxMatrix_iff_forall_ne_of_nonempty [Nonempty α] [Nonempty β] (M : α → β → γ) :
    IsCompleteBoxMatrix M ↔
      IsProperBoxMatrix M ∧
        ∀ c₁ c₂ : γ, c₁ ≠ c₂ →
          (∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) ∨ (∃ j i₁ i₂, M i₁ j = c₁ ∧ M i₂ j = c₂) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hprop, hcov⟩ ↦ ⟨hprop, fun c ↦ ?_, hcov⟩⟩
  by_cases hsub : ∃ c₂ : γ, c₂ ≠ c
  · obtain ⟨c₂, hne⟩ := hsub
    rcases hcov c c₂ hne.symm with ⟨i, j₁, _, h1, _⟩ | ⟨j, i₁, _, h1, _⟩
    · exact ⟨(i, j₁), h1⟩
    · exact ⟨(i₁, j), h1⟩
  · push Not at hsub
    obtain ⟨i⟩ := ‹Nonempty α›
    obtain ⟨j⟩ := ‹Nonempty β›
    exact ⟨(i, j), hsub (M i j)⟩

/-- A matrix `M : α → β → γ` is **row-complete** (`IsRowCompleteBoxMatrix M`) if it is proper,
surjective onto `γ`, and every pair of distinct colors `c₁ ≠ c₂` occurs together in some row. -/
@[expose] def IsRowCompleteBoxMatrix (M : α → β → γ) : Prop :=
  IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
    ∀ c₁ c₂ : γ, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂

/-- Definitional expansion of `SimpleGraph.IsRowCompleteBoxMatrix`. -/
theorem isRowCompleteBoxMatrix_def (M : α → β → γ) :
    IsRowCompleteBoxMatrix M =
      (IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
        ∀ c₁ c₂ : γ, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsRowCompleteBoxMatrix`. -/
theorem isRowCompleteBoxMatrix_iff (M : α → β → γ) :
    IsRowCompleteBoxMatrix M ↔
      IsProperBoxMatrix M ∧ Function.Surjective (Function.uncurry M) ∧
        ∀ c₁ c₂ : γ, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂ :=
  Iff.rfl

/-- A row-complete box matrix is proper. -/
theorem IsRowCompleteBoxMatrix.isProperBoxMatrix {M : α → β → γ}
    (hM : IsRowCompleteBoxMatrix M) : IsProperBoxMatrix M :=
  hM.1

/-- Every row-complete box matrix is a complete box matrix. -/
theorem IsRowCompleteBoxMatrix.isCompleteBoxMatrix {M : α → β → γ}
    (hM : IsRowCompleteBoxMatrix M) : IsCompleteBoxMatrix M :=
  ⟨hM.1, hM.2.1, fun c₁ c₂ hne ↦ Or.inl (hM.2.2 c₁ c₂ hne)⟩

/-- On nonempty index types, row-completeness of `M` reduces to properness plus pairwise row
coverage of distinct colors. -/
theorem isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty [Nonempty α] [Nonempty β]
    (M : α → β → γ) :
    IsRowCompleteBoxMatrix M ↔
      IsProperBoxMatrix M ∧ ∀ c₁ c₂ : γ, c₁ ≠ c₂ → ∃ i j₁ j₂, M i j₁ = c₁ ∧ M i j₂ = c₂ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hprop, hcov⟩ ↦ ⟨hprop, fun c ↦ ?_, hcov⟩⟩
  by_cases hsub : ∃ c₂ : γ, c₂ ≠ c
  · obtain ⟨c₂, hne⟩ := hsub
    obtain ⟨i, j₁, _, h1, _⟩ := hcov c c₂ hne.symm
    exact ⟨(i, j₁), h1⟩
  · push Not at hsub
    obtain ⟨i⟩ := ‹Nonempty α›
    obtain ⟨j⟩ := ‹Nonempty β›
    exact ⟨(i, j), hsub (M i j)⟩

end BoxMatrixPredicates

/-! ### 2. Correspondence with Colorings of $K_\alpha \square K_\beta$ -/

section ColoringCorrespondence

variable {α β γ : Type*}

/-- Construct a proper vertex coloring of `completeGraph α □ completeGraph β` from a proper
box matrix `M : α → β → γ`. -/
@[expose] def Coloring.ofBoxMatrix (M : α → β → γ) (hM : IsProperBoxMatrix M) :
    (completeGraph α □ completeGraph β).Coloring γ :=
  Coloring.mk (Function.uncurry M) fun {x y} hadj ↦ by
    rcases boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · intro heq
      have hinj := hM.2 x.2 (by simpa [Function.uncurry, h2] using heq)
      exact h1 hinj
    · intro heq
      have hinj := hM.1 x.1 (by simpa [Function.uncurry, h1] using heq)
      exact h2 hinj

/-- Evaluation of `Coloring.ofBoxMatrix` at a vertex `(i, j)`. -/
@[simp]
theorem Coloring.ofBoxMatrix_apply (M : α → β → γ) (hM : IsProperBoxMatrix M) (i : α) (j : β) :
    Coloring.ofBoxMatrix M hM (i, j) = M i j :=
  rfl

/-- Currying a proper vertex coloring of `completeGraph α □ completeGraph β` always produces a
proper box matrix. -/
theorem isProperBoxMatrix_curry_iff (c : (completeGraph α □ completeGraph β).Coloring γ) :
    IsProperBoxMatrix (Function.curry c) := by
  refine ⟨fun i j₁ j₂ heq ↦ ?_, fun j i₁ i₂ heq ↦ ?_⟩
  · by_contra hne
    have hadj : (completeGraph α □ completeGraph β).Adj (i, j₁) (i, j₂) :=
      boxProd_adj_right.mpr hne
    exact c.valid hadj heq
  · by_contra hne
    have hadj : (completeGraph α □ completeGraph β).Adj (i₁, j) (i₂, j) :=
      boxProd_adj_left.mpr hne
    exact c.valid hadj heq

/-- A matrix `M : α → β → γ` underlies a proper vertex coloring of
`completeGraph α □ completeGraph β` iff `IsProperBoxMatrix M`. -/
theorem exists_coloring_iff_isProperBoxMatrix (M : α → β → γ) :
    (∃ c : (completeGraph α □ completeGraph β).Coloring γ, ⇑c = Function.uncurry M) ↔
      IsProperBoxMatrix M := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hM ↦ ⟨Coloring.ofBoxMatrix M hM, rfl⟩⟩
  have hcur : Function.curry c = M := by
    ext i j
    exact congrFun hc (i, j)
  simpa [hcur] using isProperBoxMatrix_curry_iff c

/-- A proper coloring `c` of `completeGraph α □ completeGraph β` is complete iff `Function.curry c`
is a complete box matrix. -/
theorem isCompleteBoxMatrix_curry_iff (c : (completeGraph α □ completeGraph β).Coloring γ) :
    c.IsComplete ↔ IsCompleteBoxMatrix (Function.curry c) := by
  rw [Coloring.isComplete_iff, isCompleteBoxMatrix_iff]
  refine ⟨fun ⟨hsurj, hadj⟩ ↦ ⟨isProperBoxMatrix_curry_iff c, hsurj, fun c₁ c₂ hne ↦ ?_⟩,
    fun ⟨_, hsurj, hcov⟩ ↦ ⟨hsurj, fun c₁ c₂ hne ↦ ?_⟩⟩
  · obtain ⟨u, v, huv, hu, hv⟩ := hadj c₁ c₂ hne
    rcases boxProd_adj.mp huv with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr ⟨u.2, u.1, v.1, hu, by simpa [h2] using hv⟩
    · exact Or.inl ⟨u.1, u.2, v.2, hu, by simpa [h1] using hv⟩
  · rcases hcov c₁ c₂ hne with ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
    · have hne' : j₁ ≠ j₂ := fun heq ↦ hne (by rw [← h1, ← h2, heq])
      exact ⟨(i, j₁), (i, j₂), boxProd_adj_right.mpr hne', h1, h2⟩
    · have hne' : i₁ ≠ i₂ := fun heq ↦ hne (by rw [← h1, ← h2, heq])
      exact ⟨(i₁, j), (i₂, j), boxProd_adj_left.mpr hne', h1, h2⟩

/-- `Coloring.ofBoxMatrix M hM` is a complete coloring iff `M` is a complete box matrix. -/
theorem isComplete_ofBoxMatrix_iff {M : α → β → γ} (hM : IsProperBoxMatrix M) :
    (Coloring.ofBoxMatrix M hM).IsComplete ↔ IsCompleteBoxMatrix M := by
  have hcur : Function.curry ⇑(Coloring.ofBoxMatrix M hM) = M := by
    ext i j
    rfl
  simpa [hcur] using isCompleteBoxMatrix_curry_iff (Coloring.ofBoxMatrix M hM)

/-- Complete `n`-colorability of `completeGraph α □ completeGraph β` is equivalent to the existence
of a complete box matrix `M : α → β → Fin n`. -/
theorem completeColorable_completeGraph_boxProd_iff (α β : Type*) (n : ℕ) :
    (completeGraph α □ completeGraph β).CompleteColorable n ↔
      ∃ M : α → β → Fin n, IsCompleteBoxMatrix M := by
  rw [completeColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Function.curry c, (isCompleteBoxMatrix_curry_iff c).mp hc⟩,
    fun ⟨M, hM⟩ ↦ ⟨Coloring.ofBoxMatrix M hM.isProperBoxMatrix,
      (isComplete_ofBoxMatrix_iff hM.isProperBoxMatrix).mpr hM⟩⟩

/-- Symmetry of the achromatic number of `completeGraph α □ completeGraph β`. -/
theorem achromaticNumber_completeGraph_boxProd_comm (α β : Type*) :
    (completeGraph α □ completeGraph β).achromaticNumber =
      (completeGraph β □ completeGraph α).achromaticNumber :=
  (boxProdComm (completeGraph α) (completeGraph β)).achromaticNumber_eq

end ColoringCorrespondence

/-! ### 3. Frequency and Neighborhood Upper Bounds -/

section FrequencyBounds

variable {α β γ : Type*}

/-- The number of cells `(i, j) : α × β` assigned color `c` in `M : α → β → γ`. -/
def boxMatrixFreq [Fintype α] [Fintype β] [DecidableEq γ] (M : α → β → γ) (c : γ) : ℕ :=
  (Finset.univ.filter fun x : α × β ↦ M x.1 x.2 = c).card

/-- Definitional expansion of `SimpleGraph.boxMatrixFreq`. -/
theorem boxMatrixFreq_def [Fintype α] [Fintype β] [DecidableEq γ] (M : α → β → γ) (c : γ) :
    boxMatrixFreq M c = (Finset.univ.filter fun x : α × β ↦ M x.1 x.2 = c).card := by
  rfl

/-- Explicit cardinality formula for `SimpleGraph.boxMatrixFreq`. -/
theorem boxMatrixFreq_eq_card [Fintype α] [Fintype β] [DecidableEq γ] (M : α → β → γ) (c : γ) :
    boxMatrixFreq M c = (Finset.univ.filter fun x : α × β ↦ M x.1 x.2 = c).card := by
  rfl

/-- In a proper box matrix `M : α → β → γ`, each color appears at most `Fintype.card α` times
(at most once per row). -/
theorem IsProperBoxMatrix.boxMatrixFreq_le_left [Fintype α] [Fintype β] [DecidableEq γ]
    {M : α → β → γ} (hM : IsProperBoxMatrix M) (c : γ) :
    boxMatrixFreq M c ≤ Fintype.card α := by
  rw [boxMatrixFreq_eq_card, ← Finset.card_univ (α := α)]
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
  intro x hx y hy hfst
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  have hsnd : x.2 = y.2 := hM.1 x.1 (hx.trans (hfst ▸ hy.symm))
  exact Prod.ext hfst hsnd

/-- In a proper box matrix `M : α → β → γ`, each color appears at most `Fintype.card β` times
(at most once per column). -/
theorem IsProperBoxMatrix.boxMatrixFreq_le_right [Fintype α] [Fintype β] [DecidableEq γ]
    {M : α → β → γ} (hM : IsProperBoxMatrix M) (c : γ) :
    boxMatrixFreq M c ≤ Fintype.card β := by
  rw [boxMatrixFreq_eq_card, ← Finset.card_univ (α := β)]
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
  intro x hx y hy hsnd
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  have hfst : x.1 = y.1 := hM.2 x.2 (hx.trans (hsnd ▸ hy.symm))
  exact Prod.ext hfst hsnd

/-- In a complete box matrix `M : α → β → γ`, every color appears at least once. -/
theorem IsCompleteBoxMatrix.one_le_boxMatrixFreq [Fintype α] [Fintype β] [DecidableEq γ]
    {M : α → β → γ} (hM : IsCompleteBoxMatrix M) (c : γ) :
    1 ≤ boxMatrixFreq M c := by
  obtain ⟨⟨i, j⟩, hij⟩ := hM.surjective c
  rw [boxMatrixFreq_eq_card, Finset.one_le_card]
  exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

/-- If every color in a matrix `M : α → β → γ` has frequency at least `l`, then
`l * Fintype.card γ ≤ Fintype.card α * Fintype.card β`. -/
theorem mul_card_le_of_le_boxMatrixFreq [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {M : α → β → γ} {l : ℕ}
    (hl : ∀ c : γ, l ≤ boxMatrixFreq M c) :
    l * Fintype.card γ ≤ Fintype.card α * Fintype.card β := by
  have hsum : l * Fintype.card γ ≤ ∑ c : γ, boxMatrixFreq M c := by
    calc
      l * Fintype.card γ = Fintype.card γ * l := Nat.mul_comm _ _
      _ = ∑ _c : γ, l := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
      _ ≤ ∑ c : γ, boxMatrixFreq M c := Finset.sum_le_sum fun c _ ↦ hl c
  have hfib : ∑ c : γ, boxMatrixFreq M c = Fintype.card α * Fintype.card β := by
    simp only [boxMatrixFreq_eq_card]
    rw [Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (α × β)))
      (t := (Finset.univ : Finset γ)) (g := fun x ↦ M x.1 x.2)]
    simp [Fintype.card_prod]
  exact hfib ▸ hsum

/-- Neighborhood upper bound on the number of colors in a complete box matrix `M : α → β → γ` in
terms of the frequency `boxMatrixFreq M c` of any color `c : γ`. -/
theorem IsCompleteBoxMatrix.card_le_boxMatrixFreq_mul_add_sub [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {M : α → β → γ} (hM : IsCompleteBoxMatrix M) (c : γ) :
    Fintype.card γ ≤
      boxMatrixFreq M c * (Fintype.card α + Fintype.card β - boxMatrixFreq M c - 1) + 1 := by
  classical
  set l := boxMatrixFreq M c
  set p := Fintype.card α
  set q := Fintype.card β
  have hl_pos : 1 ≤ l := hM.one_le_boxMatrixFreq c
  have hl_p : l ≤ p := hM.isProperBoxMatrix.boxMatrixFreq_le_left c
  have hl_q : l ≤ q := hM.isProperBoxMatrix.boxMatrixFreq_le_right c
  let S : Finset (α × β) := Finset.univ.filter fun x : α × β ↦ M x.1 x.2 = c
  let R : Finset α := S.image Prod.fst
  let K : Finset β := S.image Prod.snd
  have hS_card : S.card = l := (boxMatrixFreq_eq_card M c).symm
  have hR_card : R.card = l := by
    rw [← hS_card]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hfst
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext hfst (hM.isProperBoxMatrix.1 x.1 (hx.trans (hfst ▸ hy.symm)))
  have hK_card : K.card = l := by
    rw [← hS_card]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hsnd
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hM.isProperBoxMatrix.2 x.2 (hx.trans (hsnd ▸ hy.symm))) hsnd
  let U : Finset (α × β) := R ×ˢ (Finset.univ : Finset β) ∪ (Finset.univ : Finset α) ×ˢ K
  let N : Finset (α × β) := U \ S
  have hRK_eq : (R ×ˢ (Finset.univ : Finset β)) ∩ ((Finset.univ : Finset α) ×ˢ K) = R ×ˢ K := by
    rw [Finset.product_inter_product, Finset.inter_univ, Finset.univ_inter]
  have hU_card : U.card + l * l = l * q + p * l := by
    have h := Finset.card_union_add_card_inter
      (R ×ˢ (Finset.univ : Finset β)) ((Finset.univ : Finset α) ×ˢ K)
    rw [hRK_eq, Finset.card_product, Finset.card_product, Finset.card_product,
      hR_card, hK_card, Finset.card_univ, Finset.card_univ] at h
    exact h
  have hS_sub_U : S ⊆ U := by
    intro x hx
    exact Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hx, Finset.mem_univ _⟩)
  have hN_card : N.card = l * (p + q - l - 1) := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hS_sub_U
    change N.card + S.card = U.card at hsdiff
    rw [hS_card] at hsdiff
    have h_le1 : l ≤ p + q := by omega
    have h_le2 : 1 ≤ p + q - l := by omega
    have hz1 : (N.card : ℤ) + (l : ℤ) = (U.card : ℤ) := by exact_mod_cast hsdiff
    have hz2 : (U.card : ℤ) + (l : ℤ) * (l : ℤ) = (l : ℤ) * (q : ℤ) + (p : ℤ) * (l : ℤ) := by
      exact_mod_cast hU_card
    have hz_sub : ((p + q - l - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - (l : ℤ) - 1 := by
      rw [Nat.cast_sub h_le2, Nat.cast_sub h_le1, Nat.cast_add, Nat.cast_one]
    zify
    rw [hz_sub]
    nlinarith
  have hcov : ∀ c' ∈ (Finset.univ.erase c : Finset γ),
      ∃ x ∈ N, M x.1 x.2 = c' := by
    intro c' hc'
    have hne : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    rcases hM.2.2 c c' hne with ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
    · have hiR : i ∈ R :=
        Finset.mem_image.mpr ⟨(i, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      have hxU : (i, j₂) ∈ U :=
        Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hiR, Finset.mem_univ _⟩)
      have hxS : (i, j₂) ∉ S := by
        intro hmem
        have hc_eq : M i j₂ = c := (Finset.mem_filter.mp hmem).2
        exact hne (hc_eq.symm.trans h2)
      exact ⟨(i, j₂), Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, h2⟩
    · have hjK : j ∈ K :=
        Finset.mem_image.mpr ⟨(i₁, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      have hxU : (i₂, j) ∈ U :=
        Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hjK⟩)
      have hxS : (i₂, j) ∉ S := by
        intro hmem
        have hc_eq : M i₂ j = c := (Finset.mem_filter.mp hmem).2
        exact hne (hc_eq.symm.trans h2)
      exact ⟨(i₂, j), Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, h2⟩
  have hle_N : (Finset.univ.erase c : Finset γ).card ≤ N.card := by
    refine Finset.card_le_card_of_forall_subsingleton (r := fun c' x ↦ M x.1 x.2 = c') hcov ?_
    intro x _ c₁ hc₁ c₂ hc₂
    exact hc₁.2.symm.trans hc₂.2
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hN_card] at hle_N
  omega

end FrequencyBounds

/-! ### 4. Row-Complete Column Extension -/

section RowCompleteExtension

private lemma exists_rowComplete_prefix {p q : ℕ} {γ : Type*}
    (hp : 1 ≤ p) (hq : 2 * p - 1 ≤ q) {M : Fin p → Fin q → γ}
    (hM : IsRowCompleteBoxMatrix M) :
    ∀ k ≤ p, ∃ N : Fin k → Fin (q + 1) → Option γ,
      (∀ i : Fin k, Function.Injective (N i)) ∧
      (∀ j : Fin (q + 1), Function.Injective fun i : Fin k ↦ N i j) ∧
      (∀ i : Fin k, ∃ j : Fin (q + 1), N i j = none) ∧
      (∀ i : Fin k, ∀ hi : i.val < p, ∀ j : Fin q,
        N i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = none ∨
          N i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = some (M ⟨i.val, hi⟩ j)) ∧
      (∀ i : Fin k, ∀ hi : i.val < p, ∀ c : γ, (∃ j : Fin q, M ⟨i.val, hi⟩ j = c) →
        ∃ j : Fin (q + 1), N i j = some c) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hkp
    obtain ⟨N, hN_row, hN_col, hN_none, hN_match, hN_cov⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · let N' : Fin 1 → Fin (q + 1) → Option γ := fun _ j ↦
        if hj : j.val < q then some (M ⟨0, hp⟩ ⟨j.val, hj⟩) else none
      refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
      · intro i j₁ j₂ heq
        fin_cases i
        dsimp only [N'] at heq
        by_cases h1 : j₁.val < q <;> by_cases h2 : j₂.val < q
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hinj := hM.1.1 ⟨0, hp⟩ (Option.some.inj heq)
          exact Fin.ext (Fin.mk.inj hinj)
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact False.elim (Option.some_ne_none _ heq)
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact False.elim (Option.some_ne_none _ heq.symm)
        · have hj1 : j₁.val < q + 1 := j₁.isLt
          have hj2 : j₂.val < q + 1 := j₂.isLt
          exact Fin.ext (by omega)
      · intro j i₁ i₂ _
        fin_cases i₁
        fin_cases i₂
        rfl
      · intro i
        fin_cases i
        refine ⟨⟨q, Nat.lt_succ_self q⟩, ?_⟩
        simp [N']
      · intro i hi j
        fin_cases i
        right
        simp [N', j.isLt]
      · intro i hi c ⟨j, hj⟩
        fin_cases i
        refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
        simp [N', j.isLt, hj]
    · have hk_lt_p : k < p := by omega
      have h2k_lt_q : 2 * k < q := by omega
      let badNone : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦
        ∃ i : Fin k, N i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = none
      let badColQ : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦
        ∃ i : Fin k, N i ⟨q, Nat.lt_succ_self q⟩ = some (M ⟨k, hk_lt_p⟩ j)
      have hbadNone_card : badNone.card ≤ k := by
        have hle : badNone.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_forall_subsingleton
            (r := fun (j : Fin q) (i : Fin k) ↦ N i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = none) ?_ ?_
          · intro j hj
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨i, Finset.mem_univ _, hi⟩
          · intro i _ j₁ hj₁ j₂ hj₂
            have hinj := hN_row i (hj₁.2.trans hj₂.2.symm)
            exact Fin.ext (Fin.mk.inj hinj)
        simpa using hle
      have hbadColQ_card : badColQ.card ≤ k := by
        have hle : badColQ.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_forall_subsingleton
            (r := fun (j : Fin q) (i : Fin k) ↦
              N i ⟨q, Nat.lt_succ_self q⟩ = some (M ⟨k, hk_lt_p⟩ j)) ?_ ?_
          · intro j hj
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
            exact ⟨i, Finset.mem_univ _, hi⟩
          · intro i _ j₁ hj₁ j₂ hj₂
            have hsome : some (M ⟨k, hk_lt_p⟩ j₁) = some (M ⟨k, hk_lt_p⟩ j₂) :=
              hj₁.2.symm.trans hj₂.2
            exact hM.1.1 ⟨k, hk_lt_p⟩ (Option.some.inj hsome)
        simpa using hle
      have hunion_lt : (badNone ∪ badColQ).card < (Finset.univ : Finset (Fin q)).card := by
        have h1 : (badNone ∪ badColQ).card ≤ badNone.card + badColQ.card := Finset.card_union_le _ _
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₀, _, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
      have hj₀_not_none : j₀ ∉ badNone := fun h ↦ hj₀_not (Finset.mem_union_left _ h)
      have hj₀_not_colQ : j₀ ∉ badColQ := fun h ↦ hj₀_not (Finset.mem_union_right _ h)
      let N' : Fin (k + 1) → Fin (q + 1) → Option γ := fun i j ↦
        if hi : i.val < k then N ⟨i.val, hi⟩ j
        else if hj : j.val < q then
          if j.val = j₀.val then none else some (M ⟨k, hk_lt_p⟩ ⟨j.val, hj⟩)
        else some (M ⟨k, hk_lt_p⟩ j₀)
      have hcol_aux : ∀ (i₁ : Fin k) (j : Fin (q + 1)),
          N i₁ j ≠ (if hj : j.val < q then
            if j.val = j₀.val then none else some (M ⟨k, hk_lt_p⟩ ⟨j.val, hj⟩)
          else some (M ⟨k, hk_lt_p⟩ j₀)) := by
        intro i₁ j heq
        have hi₁_lt_p : i₁.val < p := Nat.lt_trans i₁.isLt hk_lt_p
        by_cases hj : j.val < q
        · simp only [hj, ↓reduceDIte] at heq
          by_cases hj0 : j.val = j₀.val
          · simp only [hj0, ↓reduceIte] at heq
            apply hj₀_not_none
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, ?_⟩
            have hj_eq : (⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩ : Fin (q + 1)) = j := Fin.ext hj0.symm
            rwa [hj_eq]
          · simp only [hj0, ↓reduceIte] at heq
            rcases hN_match i₁ hi₁_lt_p ⟨j.val, hj⟩ with hnone | hsome
            · have hj_eq : (⟨j.val, Nat.lt_succ_of_lt hj⟩ : Fin (q + 1)) = j := rfl
              rw [hj_eq] at hnone
              exact Option.some_ne_none _ (heq.symm.trans hnone)
            · have hj_eq : (⟨j.val, Nat.lt_succ_of_lt hj⟩ : Fin (q + 1)) = j := rfl
              rw [hj_eq] at hsome
              have hM_eq := Option.some.inj (hsome.symm.trans heq)
              have hinj := hM.1.2 ⟨j.val, hj⟩ hM_eq
              have hi_eq : i₁.val = k := congrArg Fin.val hinj
              exact Nat.ne_of_lt i₁.isLt hi_eq
        · simp only [hj, ↓reduceDIte] at heq
          apply hj₀_not_colQ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, ?_⟩
          have hj_lt : j.val < q + 1 := j.isLt
          have hj_eq : j = ⟨q, Nat.lt_succ_self q⟩ := by
            apply Fin.ext
            dsimp
            omega
          rwa [← hj_eq]
      refine ⟨N', ?_, ?_, ?_, ?_, ?_⟩
      · intro i j₁ j₂ heq
        by_cases hi : i.val < k
        · simp only [N', hi, ↓reduceDIte] at heq
          exact hN_row ⟨i.val, hi⟩ heq
        · simp only [N', hi, ↓reduceDIte] at heq
          by_cases hj1 : j₁.val < q <;> by_cases hj2 : j₂.val < q
          · simp only [hj1, hj2, ↓reduceDIte] at heq
            by_cases hj1_0 : j₁.val = j₀.val <;> by_cases hj2_0 : j₂.val = j₀.val
            · exact Fin.ext (hj1_0.trans hj2_0.symm)
            · simp only [hj1_0, hj2_0, ↓reduceIte] at heq
              exact False.elim (Option.some_ne_none _ heq.symm)
            · simp only [hj1_0, hj2_0, ↓reduceIte] at heq
              exact False.elim (Option.some_ne_none _ heq)
            · simp only [hj1_0, hj2_0, ↓reduceIte] at heq
              have hinj := hM.1.1 ⟨k, hk_lt_p⟩ (Option.some.inj heq)
              exact Fin.ext (Fin.mk.inj hinj)
          · simp only [hj1, hj2, ↓reduceDIte] at heq
            by_cases hj1_0 : j₁.val = j₀.val
            · simp only [hj1_0, ↓reduceIte] at heq
              exact False.elim (Option.some_ne_none _ heq.symm)
            · simp only [hj1_0, ↓reduceIte] at heq
              have hinj := hM.1.1 ⟨k, hk_lt_p⟩ (Option.some.inj heq)
              have hj1_eq : (⟨j₁.val, hj1⟩ : Fin q) = j₀ := hinj
              exact False.elim (hj1_0 (congrArg Fin.val hj1_eq))
          · simp only [hj1, hj2, ↓reduceDIte] at heq
            by_cases hj2_0 : j₂.val = j₀.val
            · simp only [hj2_0, ↓reduceIte] at heq
              exact False.elim (Option.some_ne_none _ heq)
            · simp only [hj2_0, ↓reduceIte] at heq
              have hinj := hM.1.1 ⟨k, hk_lt_p⟩ (Option.some.inj heq)
              have hj2_eq : j₀ = ⟨j₂.val, hj2⟩ := hinj
              exact False.elim (hj2_0 (congrArg Fin.val hj2_eq).symm)
          · have hj1_lt : j₁.val < q + 1 := j₁.isLt
            have hj2_lt : j₂.val < q + 1 := j₂.isLt
            exact Fin.ext (by omega)
      · intro j i₁ i₂ heq
        by_cases hi1 : i₁.val < k <;> by_cases hi2 : i₂.val < k
        · simp only [N', hi1, hi2, ↓reduceDIte] at heq
          have hinj := hN_col j heq
          exact Fin.ext (Fin.mk.inj hinj)
        · simp only [N', hi1, hi2, ↓reduceDIte] at heq
          exact False.elim (hcol_aux ⟨i₁.val, hi1⟩ j heq)
        · simp only [N', hi1, hi2, ↓reduceDIte] at heq
          exact False.elim (hcol_aux ⟨i₂.val, hi2⟩ j heq.symm)
        · have hi1_lt : i₁.val < k + 1 := i₁.isLt
          have hi2_lt : i₂.val < k + 1 := i₂.isLt
          exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.val < k
        · obtain ⟨j, hj⟩ := hN_none ⟨i.val, hi⟩
          exact ⟨j, by simp [N', hi, hj]⟩
        · refine ⟨⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩, ?_⟩
          simp [N', hi, j₀.isLt]
      · intro i hi_p j
        by_cases hi : i.val < k
        · simpa [N', hi] using hN_match ⟨i.val, hi⟩ hi_p j
        · have hi_lt : i.val < k + 1 := i.isLt
          have hi_eq : (⟨i.val, hi_p⟩ : Fin p) = ⟨k, hk_lt_p⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [hi_eq]
          by_cases hj0 : j.val = j₀.val
          · left
            simp [N', hi, hj0]
          · right
            simp [N', hi, j.isLt, hj0]
      · intro i hi_p c ⟨j, hj⟩
        by_cases hi : i.val < k
        · obtain ⟨j', hj'⟩ := hN_cov ⟨i.val, hi⟩ hi_p c ⟨j, hj⟩
          exact ⟨j', by simp [N', hi, hj']⟩
        · have hi_lt : i.val < k + 1 := i.isLt
          have hi_eq : (⟨i.val, hi_p⟩ : Fin p) = ⟨k, hk_lt_p⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [hi_eq] at hj
          by_cases hj0 : j.val = j₀.val
          · have hj_eq : j = j₀ := Fin.ext hj0
            subst hj_eq
            refine ⟨⟨q, Nat.lt_succ_self q⟩, ?_⟩
            simp [N', hi, hj]
          · refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
            simp [N', hi, j.isLt, hj0, hj]

/-- Extending a row-complete box matrix `M : Fin p → Fin q → γ` by one column and one new color
(`Option γ`) preserves row-completeness whenever `3 ≤ p` and `2 * p - 1 ≤ q`. -/
theorem IsRowCompleteBoxMatrix.exists_succ_option {p q : ℕ} {γ : Type*}
    (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q) {M : Fin p → Fin q → γ}
    (hM : IsRowCompleteBoxMatrix M) :
    ∃ M' : Fin p → Fin (q + 1) → Option γ, IsRowCompleteBoxMatrix M' := by
  obtain ⟨M', hrow, hcol, hnone, _, hcov⟩ := exists_rowComplete_prefix (by omega) hq hM p le_rfl
  refine ⟨M', ⟨hrow, hcol⟩, ?_, ?_⟩
  · rintro (_ | c)
    · obtain ⟨j, hj⟩ := hnone ⟨0, by omega⟩
      exact ⟨(⟨0, by omega⟩, j), hj⟩
    · obtain ⟨⟨i, j⟩, hij⟩ := hM.2.1 c
      obtain ⟨j', hj'⟩ := hcov i i.isLt c ⟨j, hij⟩
      exact ⟨(i, j'), hj'⟩
  · rintro (_ | c₁) (_ | c₂) hne
    · exact False.elim (hne rfl)
    · obtain ⟨⟨i, j⟩, hij⟩ := hM.2.1 c₂
      obtain ⟨j₁, hj₁⟩ := hnone i
      obtain ⟨j₂, hj₂⟩ := hcov i i.isLt c₂ ⟨j, hij⟩
      exact ⟨i, j₁, j₂, hj₁, hj₂⟩
    · obtain ⟨⟨i, j⟩, hij⟩ := hM.2.1 c₁
      obtain ⟨j₁, hj₁⟩ := hcov i i.isLt c₁ ⟨j, hij⟩
      obtain ⟨j₂, hj₂⟩ := hnone i
      exact ⟨i, j₁, j₂, hj₁, hj₂⟩
    · have hne' : c₁ ≠ c₂ := fun h ↦ hne (congrArg some h)
      obtain ⟨i, j₁, j₂, hj₁, hj₂⟩ := hM.2.2 c₁ c₂ hne'
      obtain ⟨j₁', hj₁'⟩ := hcov i i.isLt c₁ ⟨j₁, hj₁⟩
      obtain ⟨j₂', hj₂'⟩ := hcov i i.isLt c₂ ⟨j₂, hj₂⟩
      exact ⟨i, j₁', j₂', hj₁', hj₂'⟩

/-- Lower bound on the achromatic number of `completeGraph (Fin p) □ completeGraph (Fin (q + 1))`
when `completeGraph (Fin p) □ completeGraph (Fin q)` admits a row-complete box matrix. -/
theorem le_achromaticNumber_completeGraph_boxProd_succ_of_rowComplete {p q : ℕ} {γ : Type*}
    [Fintype γ] (hp : 3 ≤ p) (hq : 2 * p - 1 ≤ q) {M : Fin p → Fin q → γ}
    (hM : IsRowCompleteBoxMatrix M) :
    (Fintype.card γ + 1 : ℕ∞) ≤
      (completeGraph (Fin p) □ completeGraph (Fin (q + 1))).achromaticNumber := by
  obtain ⟨M', hM'⟩ := hM.exists_succ_option hp hq
  let e : Option γ ≃ Fin (Fintype.card γ + 1) :=
    Fintype.equivFinOfCardEq (Fintype.card_option (α := γ))
  let M'' : Fin p → Fin (q + 1) → Fin (Fintype.card γ + 1) := fun i j ↦ e (M' i j)
  have hM'' : IsCompleteBoxMatrix M'' := by
    refine ⟨⟨fun i j₁ j₂ h ↦ hM'.1.1 i (e.injective h),
      fun j i₁ i₂ h ↦ hM'.1.2 j (e.injective h)⟩, ?_, fun c₁ c₂ hne ↦ ?_⟩
    · intro c
      obtain ⟨⟨i, j⟩, hij⟩ := hM'.2.1 (e.symm c)
      have hij' : M' i j = e.symm c := hij
      exact ⟨(i, j), by simp [M'', hij']⟩
    · have hne' : e.symm c₁ ≠ e.symm c₂ := fun h ↦ hne (e.symm.injective h)
      obtain ⟨i, j₁, j₂, hj₁, hj₂⟩ := hM'.2.2 (e.symm c₁) (e.symm c₂) hne'
      exact Or.inl ⟨i, j₁, j₂, by simp [M'', hj₁], by simp [M'', hj₂]⟩
  have hcol : (completeGraph (Fin p) □ completeGraph (Fin (q + 1))).CompleteColorable
      (Fintype.card γ + 1) :=
    (completeColorable_completeGraph_boxProd_iff (Fin p) (Fin (q + 1))
      (Fintype.card γ + 1)).mpr ⟨M'', hM''⟩
  simpa using hcol.le_achromaticNumber

end RowCompleteExtension

/-! ### 5. Asymptotic Limit Conjecture -/

section LimitConjecture

/-- The **Complete Box Product Achromatic Limit Conjecture**: for every integer `p ≥ 1`, the ratio
`achr(K_p □ K_q) / q` converges as `q → ∞` to a rational limit `L : ℚ`. -/
@[expose] def CompleteBoxProductAchromaticLimitConjecture : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    ∃ L : ℚ,
      Filter.Tendsto
        (fun q : ℕ ↦
          ((completeGraph (Fin p) □ completeGraph (Fin q)).achromaticNumber.toNat : ℝ) / q)
        Filter.atTop (nhds (L : ℝ))

/-- Definitional expansion of `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`. -/
theorem completeBoxProductAchromaticLimitConjecture_def :
    CompleteBoxProductAchromaticLimitConjecture =
      (∀ p : ℕ, 1 ≤ p →
        ∃ L : ℚ,
          Filter.Tendsto
            (fun q : ℕ ↦
              ((completeGraph (Fin p) □ completeGraph (Fin q)).achromaticNumber.toNat : ℝ) / q)
            Filter.atTop (nhds (L : ℝ))) :=
  rfl

/-- Logical characterization of `SimpleGraph.CompleteBoxProductAchromaticLimitConjecture`. -/
theorem completeBoxProductAchromaticLimitConjecture_iff :
    CompleteBoxProductAchromaticLimitConjecture ↔
      ∀ p : ℕ, 1 ≤ p →
        ∃ L : ℚ,
          Filter.Tendsto
            (fun q : ℕ ↦
              ((completeGraph (Fin p) □ completeGraph (Fin q)).achromaticNumber.toNat : ℝ) / q)
            Filter.atTop (nhds (L : ℝ)) :=
  Iff.rfl

end LimitConjecture

end SimpleGraph
