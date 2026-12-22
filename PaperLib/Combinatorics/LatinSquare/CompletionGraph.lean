module

public import PaperLib.Combinatorics.LatinSquare.Completion
public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition

/-!
# Residual Tripartite Graphs and the Triangle-Decomposition Correspondence

This module connects partial Latin square completion (`PaperLib.Combinatorics.LatinSquare.Basic`,
`PaperLib.Combinatorics.LatinSquare.Completion`) with tripartite $K_3$-decompositions
(`PaperLib.Combinatorics.LatinSquare.TriangleDecomposition`) on the tagged disjoint union
`Fin 3 × α` of row, column, and symbol copies of `α`:
1. **Residual graph (`partialLatinResidualGraph`)**: tagged parts `latinRowPart`, `latinColPart`,
   `latinSymPart` on `Fin 3 × α`, filled/used sets, and `partialLatinResidualGraph P`.
2. **Cross-degrees and triangle-divisibility**: exact cross-degrees via `rowFilledCount`,
   `colFilledCount`, `symFilledCount`, and `IsTriangleDivisible` iff `IsPartialLatinSquare`.
3. **Completion--decomposition bijection and separation**: `partialLatinCompletionEquiv`,
   `latinSquareEquivResidualTriangleDecompNone`, and separation of triangle-divisibility from
   fractional and integral $K_3$-decomposability on `evansSharpPartialFinThree`.

## Main declarations

- `latinRowVertex`, `latinColVertex`, `latinSymVertex`, `latinRowPart`, `latinColPart`,
  `latinSymPart`, `filledColsInRow`, `filledRowsInCol`, `usedSymsInRow`, `usedSymsInCol`
- `partialLatinResidualGraph`, `LatinSquare.instDecidableRelPartialLatinResidualGraph`,
  `rowFilledCount`, `colFilledCount`, `symFilledCount`,
  `isTripartiteWith_partialLatinResidualGraph`,
  `IsPartialLatinSquare.isTriangleDivisible_partialLatinResidualGraph`
- `latinCellTriangle`, `partialLatinResidualTriangles`, `partialLatinCompletionTable`,
  `partialLatinCompletionEquiv`, `exists_latinSquare_extends_iff_hasTriangleDecomposition`,
  `latinSquareEquivResidualTriangleDecompNone`, `partiteMinDegree_evansSharpPartialFinThree`,
  `not_hasFractionalTriangleDecomposition_evansSharpPartialFinThree`,
  `not_hasTriangleDecomposition_evansSharpPartialFinThree`
-/

@[expose] public section

section VertexParts
variable {α : Type*}

/-- Embed a row index `r : α` as `(0, r)` in `Fin 3 × α`. -/
def latinRowVertex (r : α) : Fin 3 × α := (0, r)

/-- Definitional unfolding of `latinRowVertex`. -/
lemma latinRowVertex_def (r : α) : latinRowVertex r = (0, r) := rfl

/-- The part tag of `latinRowVertex r` is `0`. -/
@[simp, grind =] lemma latinRowVertex_fst (r : α) : (latinRowVertex r).1 = 0 := rfl

/-- The payload coordinate of `latinRowVertex r` is `r`. -/
@[simp, grind =] lemma latinRowVertex_snd (r : α) : (latinRowVertex r).2 = r := rfl

/-- `latinRowVertex` is injective. -/
theorem latinRowVertex_injective : Function.Injective (latinRowVertex (α := α)) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

/-- Equality of row vertices `latinRowVertex r₁ = latinRowVertex r₂` is equivalent to `r₁ = r₂`. -/
@[simp, grind =] lemma latinRowVertex_inj {r₁ r₂ : α} :
    latinRowVertex r₁ = latinRowVertex r₂ ↔ r₁ = r₂ := latinRowVertex_injective.eq_iff

/-- Embed a column index `c : α` as `(1, c)` in `Fin 3 × α`. -/
def latinColVertex (c : α) : Fin 3 × α := (1, c)

/-- Definitional unfolding of `latinColVertex`. -/
lemma latinColVertex_def (c : α) : latinColVertex c = (1, c) := rfl

/-- The part tag of `latinColVertex c` is `1`. -/
@[simp, grind =] lemma latinColVertex_fst (c : α) : (latinColVertex c).1 = 1 := rfl

/-- The payload coordinate of `latinColVertex c` is `c`. -/
@[simp, grind =] lemma latinColVertex_snd (c : α) : (latinColVertex c).2 = c := rfl

/-- `latinColVertex` is injective. -/
theorem latinColVertex_injective : Function.Injective (latinColVertex (α := α)) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

/-- Equality of column vertices `latinColVertex c₁ = latinColVertex c₂` is equivalent to
`c₁ = c₂`. -/
@[simp, grind =] lemma latinColVertex_inj {c₁ c₂ : α} :
    latinColVertex c₁ = latinColVertex c₂ ↔ c₁ = c₂ := latinColVertex_injective.eq_iff

/-- Embed a symbol `s : α` as `(2, s)` in `Fin 3 × α`. -/
def latinSymVertex (s : α) : Fin 3 × α := (2, s)

/-- Definitional unfolding of `latinSymVertex`. -/
lemma latinSymVertex_def (s : α) : latinSymVertex s = (2, s) := rfl

/-- The part tag of `latinSymVertex s` is `2`. -/
@[simp, grind =] lemma latinSymVertex_fst (s : α) : (latinSymVertex s).1 = 2 := rfl

/-- The payload coordinate of `latinSymVertex s` is `s`. -/
@[simp, grind =] lemma latinSymVertex_snd (s : α) : (latinSymVertex s).2 = s := rfl

/-- `latinSymVertex` is injective. -/
theorem latinSymVertex_injective : Function.Injective (latinSymVertex (α := α)) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

/-- Equality of symbol vertices `latinSymVertex s₁ = latinSymVertex s₂` is equivalent to
`s₁ = s₂`. -/
@[simp, grind =] lemma latinSymVertex_inj {s₁ s₂ : α} :
    latinSymVertex s₁ = latinSymVertex s₂ ↔ s₁ = s₂ := latinSymVertex_injective.eq_iff

/-- Every row vertex is distinct from every column vertex. -/
@[simp] lemma latinRowVertex_ne_latinColVertex (r c : α) : latinRowVertex r ≠ latinColVertex c :=
  fun h ↦ nomatch (Prod.mk.inj h).1

/-- Every row vertex is distinct from every symbol vertex. -/
@[simp] lemma latinRowVertex_ne_latinSymVertex (r s : α) : latinRowVertex r ≠ latinSymVertex s :=
  fun h ↦ nomatch (Prod.mk.inj h).1

/-- Every column vertex is distinct from every symbol vertex. -/
@[simp] lemma latinColVertex_ne_latinSymVertex (c s : α) : latinColVertex c ≠ latinSymVertex s :=
  fun h ↦ nomatch (Prod.mk.inj h).1

end VertexParts

section FiniteParts
variable (α : Type*) [Fintype α]

/-- Finite part $X_R = \{(0, r) \mid r \in \alpha\}$ of row vertices in `Fin 3 × α`. -/
def latinRowPart : Finset (Fin 3 × α) := Finset.univ.map ⟨latinRowVertex, latinRowVertex_injective⟩

/-- Definitional unfolding of `latinRowPart`. -/
lemma latinRowPart_def :
    latinRowPart α = Finset.univ.map ⟨latinRowVertex, latinRowVertex_injective⟩ := rfl

/-- Finite part $Y_C = \{(1, c) \mid c \in \alpha\}$ of column vertices in `Fin 3 × α`. -/
def latinColPart : Finset (Fin 3 × α) := Finset.univ.map ⟨latinColVertex, latinColVertex_injective⟩

/-- Definitional unfolding of `latinColPart`. -/
lemma latinColPart_def :
    latinColPart α = Finset.univ.map ⟨latinColVertex, latinColVertex_injective⟩ := rfl

/-- Finite part $Z_S = \{(2, s) \mid s \in \alpha\}$ of symbol vertices in `Fin 3 × α`. -/
def latinSymPart : Finset (Fin 3 × α) := Finset.univ.map ⟨latinSymVertex, latinSymVertex_injective⟩

/-- Definitional unfolding of `latinSymPart`. -/
lemma latinSymPart_def :
    latinSymPart α = Finset.univ.map ⟨latinSymVertex, latinSymVertex_injective⟩ := rfl

/-- `latinRowPart α` has cardinality `Fintype.card α`. -/
@[simp, grind =] theorem card_latinRowPart : (latinRowPart α).card = Fintype.card α := by
  simp [latinRowPart_def]

/-- `latinColPart α` has cardinality `Fintype.card α`. -/
@[simp, grind =] theorem card_latinColPart : (latinColPart α).card = Fintype.card α := by
  simp [latinColPart_def]

/-- `latinSymPart α` has cardinality `Fintype.card α`. -/
@[simp, grind =] theorem card_latinSymPart : (latinSymPart α).card = Fintype.card α := by
  simp [latinSymPart_def]
variable {α}

private lemma mem_part_of_map {i : Fin 3} (emb : α ↪ Fin 3 × α) (h : ∀ a, emb a = (i, a))
    {v : Fin 3 × α} : v ∈ Finset.univ.map emb ↔ v.1 = i := by
  simp only [Finset.mem_map, Finset.mem_univ, h, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha], fun hv ↦ ⟨v.2, Prod.ext hv.symm rfl⟩⟩

/-- A tagged vertex `v : Fin 3 × α` belongs to `latinRowPart α` if and only if `v.1 = 0`. -/
@[simp, grind =] lemma mem_latinRowPart_iff {v : Fin 3 × α} : v ∈ latinRowPart α ↔ v.1 = 0 :=
  mem_part_of_map ⟨latinRowVertex, latinRowVertex_injective⟩ fun _ ↦ rfl

/-- A tagged vertex `v : Fin 3 × α` belongs to `latinColPart α` if and only if `v.1 = 1`. -/
@[simp, grind =] lemma mem_latinColPart_iff {v : Fin 3 × α} : v ∈ latinColPart α ↔ v.1 = 1 :=
  mem_part_of_map ⟨latinColVertex, latinColVertex_injective⟩ fun _ ↦ rfl

/-- A tagged vertex `v : Fin 3 × α` belongs to `latinSymPart α` if and only if `v.1 = 2`. -/
@[simp, grind =] lemma mem_latinSymPart_iff {v : Fin 3 × α} : v ∈ latinSymPart α ↔ v.1 = 2 :=
  mem_part_of_map ⟨latinSymVertex, latinSymVertex_injective⟩ fun _ ↦ rfl

variable (α) in
/-- The union of row, column, and symbol parts has cardinality `3 * Fintype.card α`. -/
theorem card_union_latinParts [DecidableEq α] :
    (latinRowPart α ∪ latinColPart α ∪ latinSymPart α).card = 3 * Fintype.card α := by
  have huniv : latinRowPart α ∪ latinColPart α ∪ latinSymPart α = Finset.univ := by
    ext ⟨⟨i, hi⟩, a⟩
    simp only [Finset.mem_union, mem_latinRowPart_iff, mem_latinColPart_iff,
      mem_latinSymPart_iff, Finset.mem_univ, iff_true]
    match i with
    | 0 => exact Or.inl (Or.inl rfl)
    | 1 => exact Or.inl (Or.inr rfl)
    | 2 => exact Or.inr rfl
    | _ + 3 => omega
  rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

end FiniteParts

section DisjointParts

private lemma disjoint_parts {α : Type*} {i j : Fin 3} (hij : i ≠ j) {A B : Finset (Fin 3 × α)}
    (hA : ∀ v, v ∈ A ↔ v.1 = i) (hB : ∀ v, v ∈ B ↔ v.1 = j) : Disjoint A B :=
  Finset.disjoint_left.mpr fun v ha hb ↦ hij (((hA v).mp ha).symm.trans ((hB v).mp hb))

variable {α : Type*} [Fintype α]

/-- Row and column vertex parts are disjoint. -/
lemma disjoint_latinRowPart_latinColPart : Disjoint (latinRowPart α) (latinColPart α) :=
  disjoint_parts (by decide) (fun _ ↦ mem_latinRowPart_iff) (fun _ ↦ mem_latinColPart_iff)

/-- Row and symbol vertex parts are disjoint. -/
lemma disjoint_latinRowPart_latinSymPart : Disjoint (latinRowPart α) (latinSymPart α) :=
  disjoint_parts (by decide) (fun _ ↦ mem_latinRowPart_iff) (fun _ ↦ mem_latinSymPart_iff)

/-- Column and symbol vertex parts are disjoint. -/
lemma disjoint_latinColPart_latinSymPart : Disjoint (latinColPart α) (latinSymPart α) :=
  disjoint_parts (by decide) (fun _ ↦ mem_latinColPart_iff) (fun _ ↦ mem_latinSymPart_iff)

end DisjointParts

section FilledAndUsedSets

/-- Set $F_{\mathrm{row}}(P, r)$ of filled columns in row `r` of a partial array `P`. -/
def filledColsInRow {α β γ : Type*} [Fintype β] (P : α → β → Option γ) (r : α) : Finset β :=
  Finset.univ.filter (fun c ↦ (P r c).isSome)

/-- Definitional unfolding of `filledColsInRow`. -/
lemma filledColsInRow_def {α β γ : Type*} [Fintype β] (P : α → β → Option γ) (r : α) :
    filledColsInRow P r = Finset.univ.filter (fun c ↦ (P r c).isSome) := rfl

/-- A column `c` belongs to `filledColsInRow P r` if and only if `P r c ≠ none`. -/
@[simp, grind =] lemma mem_filledColsInRow_iff {α β γ : Type*} [Fintype β] {P : α → β → Option γ}
    {r : α} {c : β} : c ∈ filledColsInRow P r ↔ P r c ≠ none := by
  simp [filledColsInRow_def, Option.isSome_iff_ne_none]

/-- A column `c` belongs to `filledColsInRow P r` iff `P r c = some s` for some symbol `s`. -/
lemma mem_filledColsInRow_iff_exists {α β γ : Type*} [Fintype β] {P : α → β → Option γ}
    {r : α} {c : β} : c ∈ filledColsInRow P r ↔ ∃ s, P r c = some s :=
  mem_filledColsInRow_iff.trans Option.ne_none_iff_exists'

/-- Set $F_{\mathrm{col}}(P, c)$ of filled rows in column `c` of a partial array `P`. -/
def filledRowsInCol {α β γ : Type*} [Fintype α] (P : α → β → Option γ) (c : β) : Finset α :=
  Finset.univ.filter (fun r ↦ (P r c).isSome)

/-- Definitional unfolding of `filledRowsInCol`. -/
lemma filledRowsInCol_def {α β γ : Type*} [Fintype α] (P : α → β → Option γ) (c : β) :
    filledRowsInCol P c = Finset.univ.filter (fun r ↦ (P r c).isSome) := rfl

/-- A row `r` belongs to `filledRowsInCol P c` if and only if `P r c ≠ none`. -/
@[simp, grind =] lemma mem_filledRowsInCol_iff {α β γ : Type*} [Fintype α] {P : α → β → Option γ}
    {c : β} {r : α} : r ∈ filledRowsInCol P c ↔ P r c ≠ none := by
  simp [filledRowsInCol_def, Option.isSome_iff_ne_none]

/-- A row `r` belongs to `filledRowsInCol P c` iff `P r c = some s` for some symbol `s`. -/
lemma mem_filledRowsInCol_iff_exists {α β γ : Type*} [Fintype α] {P : α → β → Option γ}
    {c : β} {r : α} : r ∈ filledRowsInCol P c ↔ ∃ s, P r c = some s :=
  mem_filledRowsInCol_iff.trans Option.ne_none_iff_exists'

/-- Set $U_{\mathrm{row}}(P, r)$ of symbols occurring in row `r` of a partial array `P`. -/
def usedSymsInRow {α β γ : Type*} [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (r : α) : Finset γ := Finset.univ.biUnion (fun c ↦ (P r c).toFinset)

/-- Definitional unfolding of `usedSymsInRow`. -/
lemma usedSymsInRow_def {α β γ : Type*} [Fintype β] [DecidableEq γ]
    (P : α → β → Option γ) (r : α) :
    usedSymsInRow P r = Finset.univ.biUnion (fun c ↦ (P r c).toFinset) := rfl

/-- A symbol `s` belongs to `usedSymsInRow P r` if and only if `P r c = some s` for some `c`. -/
@[simp, grind =] lemma mem_usedSymsInRow_iff {α β γ : Type*} [Fintype β] [DecidableEq γ]
    {P : α → β → Option γ} {r : α} {s : γ} :
    s ∈ usedSymsInRow P r ↔ ∃ c, P r c = some s := by simp [usedSymsInRow_def]

/-- Set $U_{\mathrm{col}}(P, c)$ of symbols occurring in column `c` of a partial array `P`. -/
def usedSymsInCol {α β γ : Type*} [Fintype α] [DecidableEq γ]
    (P : α → β → Option γ) (c : β) : Finset γ := Finset.univ.biUnion (fun r ↦ (P r c).toFinset)

/-- Definitional unfolding of `usedSymsInCol`. -/
lemma usedSymsInCol_def {α β γ : Type*} [Fintype α] [DecidableEq γ]
    (P : α → β → Option γ) (c : β) :
    usedSymsInCol P c = Finset.univ.biUnion (fun r ↦ (P r c).toFinset) := rfl

/-- A symbol `s` belongs to `usedSymsInCol P c` if and only if `P r c = some s` for some `r`. -/
@[simp, grind =] lemma mem_usedSymsInCol_iff {α β γ : Type*} [Fintype α] [DecidableEq γ]
    {P : α → β → Option γ} {c : β} {s : γ} :
    s ∈ usedSymsInCol P c ↔ ∃ r, P r c = some s := by simp [usedSymsInCol_def]

end FilledAndUsedSets

section ResidualGraph
variable {α : Type*}

/-- Residual tripartite graph $G_{\mathrm{res}}(P)$ on `Fin 3 × α` of a partial table `P`, whose
edges record empty cells between rows and columns and unused symbols in each column and row. -/
def partialLatinResidualGraph (P : α → α → Option α) : SimpleGraph (Fin 3 × α) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ P u.2 v.2 = none) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ P v.2 u.2 = none) ∨
      (u.1 = 1 ∧ v.1 = 2 ∧ ∀ r, P r u.2 ≠ some v.2) ∨
      (u.1 = 2 ∧ v.1 = 1 ∧ ∀ r, P r v.2 ≠ some u.2) ∨
      (u.1 = 2 ∧ v.1 = 0 ∧ ∀ c, P v.2 c ≠ some u.2) ∨ (u.1 = 0 ∧ v.1 = 2 ∧ ∀ c, P u.2 c ≠ some v.2)
  symm := ⟨by rintro _ _ (⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩ |
    ⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩) <;> tauto⟩
  loopless := ⟨by rintro _ (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> omega⟩

/-- Definitional unfolding of `partialLatinResidualGraph`. -/
lemma partialLatinResidualGraph_def (P : α → α → Option α) :
    partialLatinResidualGraph P =
      { Adj := fun u v ↦ (u.1 = 0 ∧ v.1 = 1 ∧ P u.2 v.2 = none) ∨
          (u.1 = 1 ∧ v.1 = 0 ∧ P v.2 u.2 = none) ∨ (u.1 = 1 ∧ v.1 = 2 ∧ ∀ r, P r u.2 ≠ some v.2) ∨
          (u.1 = 2 ∧ v.1 = 1 ∧ ∀ r, P r v.2 ≠ some u.2) ∨
          (u.1 = 2 ∧ v.1 = 0 ∧ ∀ c, P v.2 c ≠ some u.2) ∨
          (u.1 = 0 ∧ v.1 = 2 ∧ ∀ c, P u.2 c ≠ some v.2)
        symm := (partialLatinResidualGraph P).symm
        loopless := (partialLatinResidualGraph P).loopless } := rfl

/-- Full six-case adjacency characterization for `partialLatinResidualGraph P`. -/
lemma partialLatinResidualGraph_adj_iff (P : α → α → Option α) (u v : Fin 3 × α) :
    (partialLatinResidualGraph P).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ P u.2 v.2 = none) ∨ (u.1 = 1 ∧ v.1 = 0 ∧ P v.2 u.2 = none) ∨
        (u.1 = 1 ∧ v.1 = 2 ∧ ∀ r, P r u.2 ≠ some v.2) ∨
        (u.1 = 2 ∧ v.1 = 1 ∧ ∀ r, P r v.2 ≠ some u.2) ∨
        (u.1 = 2 ∧ v.1 = 0 ∧ ∀ c, P v.2 c ≠ some u.2) ∨
        (u.1 = 0 ∧ v.1 = 2 ∧ ∀ c, P u.2 c ≠ some v.2) := Iff.rfl

/-- Row `(0, r)` and column `(1, c)` are adjacent iff cell `(r, c)` is empty in `P`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_zero_one (P : α → α → Option α) (r c : α) :
    (partialLatinResidualGraph P).Adj (0, r) (1, c) ↔ P r c = none := by
  simp [partialLatinResidualGraph_adj_iff]

/-- Column `(1, c)` and row `(0, r)` are adjacent iff cell `(r, c)` is empty in `P`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_one_zero (P : α → α → Option α) (c r : α) :
    (partialLatinResidualGraph P).Adj (1, c) (0, r) ↔ P r c = none := by
  simp [partialLatinResidualGraph_adj_iff]

/-- Column `(1, c)` and symbol `(2, s)` are adjacent iff `s` does not occur in column `c`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_one_two (P : α → α → Option α) (c s : α) :
    (partialLatinResidualGraph P).Adj (1, c) (2, s) ↔ ∀ r, P r c ≠ some s := by
  simp [partialLatinResidualGraph_adj_iff]

/-- Symbol `(2, s)` and column `(1, c)` are adjacent iff `s` does not occur in column `c`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_two_one (P : α → α → Option α) (s c : α) :
    (partialLatinResidualGraph P).Adj (2, s) (1, c) ↔ ∀ r, P r c ≠ some s := by
  simp [partialLatinResidualGraph_adj_iff]

/-- Symbol `(2, s)` and row `(0, r)` are adjacent iff `s` does not occur in row `r`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_two_zero (P : α → α → Option α) (s r : α) :
    (partialLatinResidualGraph P).Adj (2, s) (0, r) ↔ ∀ c, P r c ≠ some s := by
  simp [partialLatinResidualGraph_adj_iff]

/-- Row `(0, r)` and symbol `(2, s)` are adjacent iff `s` does not occur in row `r`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_zero_two (P : α → α → Option α) (r s : α) :
    (partialLatinResidualGraph P).Adj (0, r) (2, s) ↔ ∀ c, P r c ≠ some s := by
  simp [partialLatinResidualGraph_adj_iff]

/-- `latinRowVertex r` and `latinColVertex c` are adjacent iff `P r c = none`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_row_col (P : α → α → Option α) (r c : α) :
    (partialLatinResidualGraph P).Adj (latinRowVertex r) (latinColVertex c) ↔ P r c = none :=
  partialLatinResidualGraph_adj_zero_one P r c

/-- `latinColVertex c` and `latinSymVertex s` are adjacent iff `s` never occurs in column `c`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_col_sym (P : α → α → Option α) (c s : α) :
    (partialLatinResidualGraph P).Adj (latinColVertex c) (latinSymVertex s) ↔
      ∀ r, P r c ≠ some s := partialLatinResidualGraph_adj_one_two P c s

/-- `latinSymVertex s` and `latinRowVertex r` are adjacent iff `s` never occurs in row `r`. -/
@[simp, grind =] lemma partialLatinResidualGraph_adj_sym_row (P : α → α → Option α) (s r : α) :
    (partialLatinResidualGraph P).Adj (latinSymVertex s) (latinRowVertex r) ↔
      ∀ c, P r c ≠ some s := partialLatinResidualGraph_adj_two_zero P s r

/-- No two vertices in the same tagged part `(i, ·)` are adjacent in `partialLatinResidualGraph`. -/
@[simp] lemma partialLatinResidualGraph_adj_same_part (P : α → α → Option α)
    (i : Fin 3) (u v : α) : ¬ (partialLatinResidualGraph P).Adj (i, u) (i, v) := fun h ↦ by
  rcases (partialLatinResidualGraph_adj_iff P (i, u) (i, v)).mp h with
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
    (dsimp at h1 h2; omega)

/-- For `fun _ _ ↦ none`, `partialLatinResidualGraph` is the complete tripartite graph. -/
@[simp, grind =] theorem partialLatinResidualGraph_none_adj (u v : Fin 3 × α) :
    (partialLatinResidualGraph (fun _ _ : α ↦ none)).Adj u v ↔ u.1 ≠ v.1 := by
  rw [partialLatinResidualGraph_adj_iff]; rcases u with ⟨⟨i, hi⟩, _⟩; rcases v with ⟨⟨j, hj⟩, _⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp
  | _ + 3, _ | _, _ + 3 => omega

namespace LatinSquare

/-- Computable `DecidableRel` instance on `(partialLatinResidualGraph P).Adj`. -/
instance instDecidableRelPartialLatinResidualGraph [Fintype α] [DecidableEq α]
    (P : α → α → Option α) : DecidableRel (partialLatinResidualGraph P).Adj := fun u v ↦
  decidable_of_iff' _ (partialLatinResidualGraph_adj_iff P u v)

end LatinSquare

end ResidualGraph

section CrossDegreesAndDivisibility

/-- Transposing rows and columns of a partial Latin square preserves `IsPartialLatinSquare`. -/
theorem IsPartialLatinSquare.flip {α β γ : Type*} {P : α → β → Option γ}
    (hP : IsPartialLatinSquare P) : IsPartialLatinSquare (fun c r ↦ P r c) := by
  rw [isPartialLatinSquare_iff] at hP ⊢; exact ⟨hP.2, hP.1⟩

/-- Number $f_{\mathrm{row}}(r) = |F_{\mathrm{row}}(P, r)|$ of filled cells in row `r` of `P`. -/
def rowFilledCount {α : Type*} [Fintype α] (P : α → α → Option α) (r : α) : ℕ :=
  (filledColsInRow P r).card

/-- Definitional unfolding of `rowFilledCount`. -/
lemma rowFilledCount_def {α : Type*} [Fintype α] (P : α → α → Option α) (r : α) :
    rowFilledCount P r = (filledColsInRow P r).card := rfl

/-- `rowFilledCount P r` is bounded above by `Fintype.card α`. -/
theorem rowFilledCount_le_card {α : Type*} [Fintype α] (P : α → α → Option α) (r : α) :
    rowFilledCount P r ≤ Fintype.card α := Finset.card_le_univ (filledColsInRow P r)

/-- Number $f_{\mathrm{col}}(c) = |F_{\mathrm{col}}(P, c)|$ of filled cells in column `c` of `P`. -/
def colFilledCount {α : Type*} [Fintype α] (P : α → α → Option α) (c : α) : ℕ :=
  (filledRowsInCol P c).card

/-- Definitional unfolding of `colFilledCount`. -/
lemma colFilledCount_def {α : Type*} [Fintype α] (P : α → α → Option α) (c : α) :
    colFilledCount P c = (filledRowsInCol P c).card := rfl

/-- `colFilledCount P c` is bounded above by `Fintype.card α`. -/
theorem colFilledCount_le_card {α : Type*} [Fintype α] (P : α → α → Option α) (c : α) :
    colFilledCount P c ≤ Fintype.card α := Finset.card_le_univ (filledRowsInCol P c)

/-- Number $f_{\mathrm{sym}}(s)$ of filled cells of `P` containing symbol `s`. -/
def symFilledCount {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → Option α) (s : α) : ℕ :=
  (Finset.univ.filter (fun rc : α × α ↦ P rc.1 rc.2 = some s)).card

/-- Definitional unfolding of `symFilledCount`. -/
lemma symFilledCount_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Option α) (s : α) :
    symFilledCount P s = (Finset.univ.filter (fun rc : α × α ↦ P rc.1 rc.2 = some s)).card := rfl

section FiniteDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(latinRowPart α, latinColPart α, latinSymPart α)` is a tripartite vertex partition of
`partialLatinResidualGraph P` for every partial table `P : α → α → Option α`. -/
theorem isTripartiteWith_partialLatinResidualGraph (P : α → α → Option α) :
    (partialLatinResidualGraph P).IsTripartiteWith
      (latinRowPart α) (latinColPart α) (latinSymPart α) := by
  have hindep : ∀ (i : Fin 3) (A : Finset (Fin 3 × α)), (∀ v, v ∈ A ↔ v.1 = i) →
      ∀ u ∈ A, ∀ v ∈ A, ¬ (partialLatinResidualGraph P).Adj u v := by
    rintro i A hA ⟨i₁, u⟩ hu ⟨i₂, v⟩ hv
    have h₁ : i₁ = i := by simpa using (hA (i₁, u)).mp hu
    have h₂ : i₂ = i := by simpa using (hA (i₂, v)).mp hv
    rw [h₁, h₂]; exact partialLatinResidualGraph_adj_same_part P i u v
  rw [SimpleGraph.isTripartiteWith_iff]
  refine ⟨disjoint_latinRowPart_latinColPart, disjoint_latinRowPart_latinSymPart,
    disjoint_latinColPart_latinSymPart, ?_, hindep 0 _ (fun _ ↦ mem_latinRowPart_iff),
    hindep 1 _ (fun _ ↦ mem_latinColPart_iff), hindep 2 _ (fun _ ↦ mem_latinSymPart_iff)⟩
  ext ⟨⟨i, hi⟩, a⟩
  simp only [Finset.mem_union, mem_latinRowPart_iff, mem_latinColPart_iff,
    mem_latinSymPart_iff, Finset.mem_univ, iff_true]
  match i with
  | 0 => exact Or.inl (Or.inl rfl)
  | 1 => exact Or.inl (Or.inr rfl)
  | 2 => exact Or.inr rfl
  | _ + 3 => omega

private lemma card_usedSymsInRow_eq_rowFilledCount {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (r : α) :
    (usedSymsInRow P r).card = rowFilledCount P r := by
  symm; rw [rowFilledCount_def]
  refine Finset.card_bij (fun c _ ↦ (P r c).getD r)
    (fun c hc ↦ let ⟨s, hs⟩ := mem_filledColsInRow_iff_exists.mp hc
      mem_usedSymsInRow_iff.mpr ⟨c, by simp [hs]⟩) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
    (fun s hs ↦ let ⟨c, hc⟩ := mem_usedSymsInRow_iff.mp hs
      ⟨c, mem_filledColsInRow_iff.mpr (by simp [hc]), by simp [hc]⟩)
  rcases mem_filledColsInRow_iff_exists.mp hc₁ with ⟨s₁, hs₁⟩
  rcases mem_filledColsInRow_iff_exists.mp hc₂ with ⟨s₂, hs₂⟩
  simp only [hs₁, hs₂, Option.getD_some] at heq; subst heq
  exact (isPartialLatinSquare_iff.mp hP).1 r c₁ c₂ s₁ hs₁ hs₂

private lemma card_rows_with_sym_eq_symFilledCount {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (s : α) :
    (Finset.univ.filter (fun r : α ↦ s ∈ usedSymsInRow P r)).card = symFilledCount P s := by
  symm; rw [symFilledCount_def]
  exact Finset.card_bij (fun rc _ ↦ rc.1)
    (fun rc hrc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_usedSymsInRow_iff.mpr ⟨rc.2, (Finset.mem_filter.mp hrc).2⟩⟩)
    (fun ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ hr ↦ by
      dsimp at hr; subst hr
      exact Prod.ext rfl ((isPartialLatinSquare_iff.mp hP).1 r₁ c₁ c₂ s
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2))
    (fun r hr ↦ let ⟨c, hc⟩ := mem_usedSymsInRow_iff.mp (Finset.mem_filter.mp hr).2
      ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

private lemma card_cols_with_sym_eq_symFilledCount {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (s : α) :
    (Finset.univ.filter (fun c : α ↦ s ∈ usedSymsInCol P c)).card = symFilledCount P s := by
  refine (card_rows_with_sym_eq_symFilledCount hP.flip s).trans ?_
  simp only [symFilledCount_def]
  exact Finset.card_bij (fun cr _ ↦ (cr.2, cr.1))
    (fun cr hcr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcr).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun ⟨r, c⟩ hrc ↦ ⟨(c, r),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrc).2⟩, rfl⟩)

/-- In a partial Latin square `P`, each symbol `s` appears at most `Fintype.card α` times. -/
theorem IsPartialLatinSquare.symFilledCount_le_card {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (s : α) : symFilledCount P s ≤ Fintype.card α := by
  rw [← card_rows_with_sym_eq_symFilledCount hP s]; exact Finset.card_le_univ _

private lemma crossDegree_part_eq_card_compl (P : α → α → Option α) (j : Fin 3)
    (emb : α ↪ Fin 3 × α) (hemb : ∀ a, emb a = (j, a))
    (W : Finset (Fin 3 × α)) (hW : ∀ w, w ∈ W ↔ w.1 = j) (v : Fin 3 × α)
    (S : Finset α) (hadj : ∀ a, (partialLatinResidualGraph P).Adj v (j, a) ↔ a ∉ S) :
    (partialLatinResidualGraph P).crossDegree W v = Fintype.card α - S.card := by
  rw [SimpleGraph.crossDegree_def]
  have hnb : (partialLatinResidualGraph P).crossNeighbors W v = (Finset.univ \ S).map emb := by
    ext w
    simp only [SimpleGraph.mem_crossNeighbors_iff, hW, Finset.mem_map, Finset.mem_sdiff,
      Finset.mem_univ, hemb, true_and]
    refine ⟨fun ⟨hwj, hw_adj⟩ ↦ ⟨w.2, ?_, Prod.ext hwj.symm rfl⟩, fun ⟨a, haS, hwa⟩ ↦ ?_⟩
    · exact (hadj w.2).mp ((Prod.ext hwj.symm rfl : (j, w.2) = w).symm ▸ hw_adj)
    · subst hwa; exact ⟨rfl, (hadj a).mpr haS⟩
  rw [hnb, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- Exact column cross-degree of row `(0, r)`: `Fintype.card α - rowFilledCount P r`. -/
@[simp, grind =] theorem crossDegree_latinColPart_zero (P : α → α → Option α) (r : α) :
    (partialLatinResidualGraph P).crossDegree (latinColPart α) (0, r) =
      Fintype.card α - rowFilledCount P r :=
  crossDegree_part_eq_card_compl P 1 ⟨latinColVertex, latinColVertex_injective⟩ (fun _ ↦ rfl)
    (latinColPart α) (fun _ ↦ mem_latinColPart_iff) (0, r) (filledColsInRow P r) (by simp)

private lemma crossDegree_latinSymPart_zero_eq_sub_used (P : α → α → Option α) (r : α) :
    (partialLatinResidualGraph P).crossDegree (latinSymPart α) (0, r) =
      Fintype.card α - (usedSymsInRow P r).card :=
  crossDegree_part_eq_card_compl P 2 ⟨latinSymVertex, latinSymVertex_injective⟩ (fun _ ↦ rfl)
    (latinSymPart α) (fun _ ↦ mem_latinSymPart_iff) (0, r) (usedSymsInRow P r) (by simp)

/-- Exact symbol cross-degree of row `(0, r)` for a partial Latin square `P`. -/
theorem IsPartialLatinSquare.crossDegree_latinSymPart_zero {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (r : α) :
    (partialLatinResidualGraph P).crossDegree (latinSymPart α) (0, r) =
      Fintype.card α - rowFilledCount P r := by
  rw [crossDegree_latinSymPart_zero_eq_sub_used, card_usedSymsInRow_eq_rowFilledCount hP]

/-- Exact row cross-degree of column `(1, c)`: `Fintype.card α - colFilledCount P c`. -/
@[simp, grind =] theorem crossDegree_latinRowPart_one (P : α → α → Option α) (c : α) :
    (partialLatinResidualGraph P).crossDegree (latinRowPart α) (1, c) =
      Fintype.card α - colFilledCount P c :=
  crossDegree_part_eq_card_compl P 0 ⟨latinRowVertex, latinRowVertex_injective⟩ (fun _ ↦ rfl)
    (latinRowPart α) (fun _ ↦ mem_latinRowPart_iff) (1, c) (filledRowsInCol P c) (by simp)

private lemma crossDegree_latinSymPart_one_eq_sub_used (P : α → α → Option α) (c : α) :
    (partialLatinResidualGraph P).crossDegree (latinSymPart α) (1, c) =
      Fintype.card α - (usedSymsInCol P c).card :=
  crossDegree_part_eq_card_compl P 2 ⟨latinSymVertex, latinSymVertex_injective⟩ (fun _ ↦ rfl)
    (latinSymPart α) (fun _ ↦ mem_latinSymPart_iff) (1, c) (usedSymsInCol P c) (by simp)

/-- Exact symbol cross-degree of column `(1, c)` for a partial Latin square `P`. -/
theorem IsPartialLatinSquare.crossDegree_latinSymPart_one {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (c : α) :
    (partialLatinResidualGraph P).crossDegree (latinSymPart α) (1, c) =
      Fintype.card α - colFilledCount P c := by
  rw [crossDegree_latinSymPart_one_eq_sub_used]
  exact congrArg (Fintype.card α - ·) (card_usedSymsInRow_eq_rowFilledCount hP.flip c)

/-- Exact row cross-degree of symbol `(2, s)` for a partial Latin square `P`. -/
theorem IsPartialLatinSquare.crossDegree_latinRowPart_two {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (s : α) :
    (partialLatinResidualGraph P).crossDegree (latinRowPart α) (2, s) =
      Fintype.card α - symFilledCount P s := by
  rw [← card_rows_with_sym_eq_symFilledCount hP s]
  exact crossDegree_part_eq_card_compl P 0 ⟨latinRowVertex, latinRowVertex_injective⟩ (fun _ ↦ rfl)
    (latinRowPart α) (fun _ ↦ mem_latinRowPart_iff) (2, s)
    (Finset.univ.filter (fun r ↦ s ∈ usedSymsInRow P r)) (by simp)

/-- Exact column cross-degree of symbol `(2, s)` for a partial Latin square `P`. -/
theorem IsPartialLatinSquare.crossDegree_latinColPart_two {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (s : α) :
    (partialLatinResidualGraph P).crossDegree (latinColPart α) (2, s) =
      Fintype.card α - symFilledCount P s := by
  rw [← card_cols_with_sym_eq_symFilledCount hP s]
  exact crossDegree_part_eq_card_compl P 1 ⟨latinColVertex, latinColVertex_injective⟩ (fun _ ↦ rfl)
    (latinColPart α) (fun _ ↦ mem_latinColPart_iff) (2, s)
    (Finset.univ.filter (fun c ↦ s ∈ usedSymsInCol P c)) (by simp)

/-- Automatic triangle-divisibility: for every partial Latin square `P` on `α`,
`partialLatinResidualGraph P` is triangle-divisible on
`(latinRowPart α, latinColPart α, latinSymPart α)`. -/
theorem IsPartialLatinSquare.isTriangleDivisible_partialLatinResidualGraph {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    (partialLatinResidualGraph P).IsTriangleDivisible
      (latinRowPart α) (latinColPart α) (latinSymPart α) := by
  rw [SimpleGraph.isTriangleDivisible_iff]
  refine ⟨isTripartiteWith_partialLatinResidualGraph P, ?_, ?_, ?_⟩
  · intro ⟨i, r⟩ hr; rw [mem_latinRowPart_iff] at hr; subst hr
    rw [crossDegree_latinColPart_zero, hP.crossDegree_latinSymPart_zero]
  · intro ⟨i, c⟩ hc; rw [mem_latinColPart_iff] at hc; subst hc
    rw [crossDegree_latinRowPart_one, hP.crossDegree_latinSymPart_one]
  · intro ⟨i, s⟩ hs; rw [mem_latinSymPart_iff] at hs; subst hs
    rw [hP.crossDegree_latinRowPart_two, hP.crossDegree_latinColPart_two]

private lemma row_injective_of_card_usedSymsInRow_eq {P : α → α → Option α} {r : α}
    (hcard : (usedSymsInRow P r).card = rowFilledCount P r) {c₁ c₂ s : α}
    (h₁ : P r c₁ = some s) (h₂ : P r c₂ = some s) : c₁ = c₂ := by
  by_contra hne
  have hc₁ : c₁ ∈ filledColsInRow P r := mem_filledColsInRow_iff.mpr (by simp [h₁])
  have hc₂ : c₂ ∈ filledColsInRow P r := mem_filledColsInRow_iff.mpr (by simp [h₂])
  have hsub : usedSymsInRow P r ⊆
      ((filledColsInRow P r).erase c₂).image (fun c ↦ (P r c).getD r) := fun s' hs' ↦ by
    rcases mem_usedSymsInRow_iff.mp hs' with ⟨c, hc⟩
    by_cases hcc₂ : c = c₂
    · subst hcc₂; obtain rfl : s' = s := Option.some.inj (hc.symm.trans h₂)
      exact Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hne, hc₁⟩, by simp [h₁]⟩
    · exact Finset.mem_image.mpr
        ⟨c, Finset.mem_erase.mpr ⟨hcc₂, mem_filledColsInRow_iff.mpr (by simp [hc])⟩, by simp [hc]⟩
  exact (((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt
    (Finset.card_erase_lt_of_mem hc₂)).ne hcard

/-- `partialLatinResidualGraph P` is triangle-divisible on
`(latinRowPart α, latinColPart α, latinSymPart α)` if and only if `P` is a partial Latin square. -/
theorem isTriangleDivisible_partialLatinResidualGraph_iff {P : α → α → Option α} :
    (partialLatinResidualGraph P).IsTriangleDivisible
      (latinRowPart α) (latinColPart α) (latinSymPart α) ↔ IsPartialLatinSquare P := by
  refine ⟨fun hdiv ↦ ?_, IsPartialLatinSquare.isTriangleDivisible_partialLatinResidualGraph⟩
  rw [SimpleGraph.isTriangleDivisible_iff] at hdiv; rw [isPartialLatinSquare_iff]
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · have hdeg := hdiv.2.1 (0, r) (by simp)
    rw [crossDegree_latinColPart_zero, crossDegree_latinSymPart_zero_eq_sub_used] at hdeg
    have hle₁ := rowFilledCount_le_card P r
    have hle₂ : (usedSymsInRow P r).card ≤ Fintype.card α := Finset.card_le_univ _
    exact row_injective_of_card_usedSymsInRow_eq (by omega) h₁ h₂
  · have hdeg := hdiv.2.2.1 (1, c) (by simp)
    rw [crossDegree_latinRowPart_one, crossDegree_latinSymPart_one_eq_sub_used] at hdeg
    have hle₁ := colFilledCount_le_card P c
    have hle₂ : (usedSymsInCol P c).card ≤ Fintype.card α := Finset.card_le_univ _
    have hce : (usedSymsInCol P c).card = colFilledCount P c := by omega
    exact @row_injective_of_card_usedSymsInRow_eq α _ _ (fun c' r' ↦ P r' c') c hce r₁ r₂ s h₁ h₂

end FiniteDecidable
end CrossDegreesAndDivisibility

section CompletionEquiv

section CellTriangles
variable {α : Type*} [DecidableEq α]

/-- The $3$-element vertex set $\{\mathrm{row}(r), \mathrm{col}(c), \mathrm{sym}(s)\}$ in
`Fin 3 × α` representing placing symbol `s` in cell `(r, c)`. -/
def latinCellTriangle (r c s : α) : Finset (Fin 3 × α) :=
  {latinRowVertex r, latinColVertex c, latinSymVertex s}

/-- Definitional unfolding of `latinCellTriangle`. -/
lemma latinCellTriangle_def (r c s : α) :
    latinCellTriangle r c s = {latinRowVertex r, latinColVertex c, latinSymVertex s} := rfl

/-- Membership of `v` in `latinCellTriangle r c s` characterizes its three tagged vertices. -/
@[simp, grind =] lemma mem_latinCellTriangle_iff {r c s : α} {v : Fin 3 × α} :
    v ∈ latinCellTriangle r c s ↔
      v = latinRowVertex r ∨ v = latinColVertex c ∨ v = latinSymVertex s := by
  simp [latinCellTriangle_def]

private lemma eq_of_mem_latinCellTriangle {i : Fin 3} {a r' c' s' : α}
    (h : (i, a) ∈ latinCellTriangle r' c' s') :
    (i = 0 → a = r') ∧ (i = 1 → a = c') ∧ (i = 2 → a = s') := by
  rcases mem_latinCellTriangle_iff.mp h with hv | hv | hv <;>
    simp only [latinRowVertex_def, latinColVertex_def, latinSymVertex_def, Prod.mk.injEq] at hv <;>
    rcases hv with ⟨rfl, rfl⟩ <;> simp

/-- Equality of cell triangles `latinCellTriangle r₁ c₁ s₁ = latinCellTriangle r₂ c₂ s₂` holds if
and only if `r₁ = r₂`, `c₁ = c₂`, and `s₁ = s₂`. -/
@[simp, grind =] lemma latinCellTriangle_inj {r₁ c₁ s₁ r₂ c₂ s₂ : α} :
    latinCellTriangle r₁ c₁ s₁ = latinCellTriangle r₂ c₂ s₂ ↔ r₁ = r₂ ∧ c₁ = c₂ ∧ s₁ = s₂ :=
  ⟨fun h ↦
    have hm₀ : (0, r₁) ∈ latinCellTriangle r₂ c₂ s₂ := h ▸ by simp [latinRowVertex_def]
    have hm₁ : (1, c₁) ∈ latinCellTriangle r₂ c₂ s₂ := h ▸ by simp [latinColVertex_def]
    have hm₂ : (2, s₁) ∈ latinCellTriangle r₂ c₂ s₂ := h ▸ by simp [latinSymVertex_def]
    ⟨(eq_of_mem_latinCellTriangle hm₀).1 rfl, (eq_of_mem_latinCellTriangle hm₁).2.1 rfl,
      (eq_of_mem_latinCellTriangle hm₂).2.2 rfl⟩,
    fun ⟨hr, hc, hs⟩ ↦ by rw [hr, hc, hs]⟩

end CellTriangles

section Bijection
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Residual triangle family of `L` across empty cells `(r, c)` of `P` (`P r c = none`). -/
def partialLatinResidualTriangles (P : α → α → Option α) (L : α → α → α) :
    Finset (Finset (Fin 3 × α)) :=
  (Finset.univ.filter (fun rc : α × α ↦ P rc.1 rc.2 = none)).image
    (fun rc ↦ latinCellTriangle rc.1 rc.2 (L rc.1 rc.2))

/-- Definitional unfolding of `partialLatinResidualTriangles`. -/
lemma partialLatinResidualTriangles_def (P : α → α → Option α) (L : α → α → α) :
    partialLatinResidualTriangles P L = (Finset.univ.filter (fun rc : α × α ↦
      P rc.1 rc.2 = none)).image (fun rc ↦ latinCellTriangle rc.1 rc.2 (L rc.1 rc.2)) := rfl

/-- Membership of `T` in `partialLatinResidualTriangles P L` holds iff `T` is the cell triangle
of `L` at some empty cell `(r, c)` of `P`. -/
@[simp, grind =] lemma mem_partialLatinResidualTriangles_iff {P : α → α → Option α}
    {L : α → α → α} {T : Finset (Fin 3 × α)} : T ∈ partialLatinResidualTriangles P L ↔
      ∃ r c, P r c = none ∧ latinCellTriangle r c (L r c) = T := by
  simp [partialLatinResidualTriangles_def]

private lemma mem_cliqueFinset_three_partialLatinResidualGraph_iff {P : α → α → Option α}
    {T : Finset (Fin 3 × α)} :
    T ∈ (partialLatinResidualGraph P).cliqueFinset 3 ↔
      ∃ r c s, T = latinCellTriangle r c s ∧ P r c = none ∧
        (∀ r', P r' c ≠ some s) ∧ (∀ c', P r c' ≠ some s) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases ((isTripartiteWith_partialLatinResidualGraph P).existsUnique_mem_tripartiteTriangleFinset
      hT).exists with ⟨⟨⟨i, r⟩, ⟨j, c⟩, ⟨k, s⟩⟩, ht, rfl⟩
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht
    obtain ⟨hr, hc, hs, hrc, hcs, hsr⟩ := ht
    rw [mem_latinRowPart_iff] at hr; rw [mem_latinColPart_iff] at hc
    rw [mem_latinSymPart_iff] at hs; subst hr hc hs
    exact ⟨r, c, s, rfl, (partialLatinResidualGraph_adj_zero_one P r c).mp hrc,
      (partialLatinResidualGraph_adj_one_two P c s).mp hcs,
      (partialLatinResidualGraph_adj_two_zero P s r).mp hsr⟩
  · rintro ⟨r, c, s, rfl, hrc, hcs, hsr⟩
    rw [latinCellTriangle_def, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨(partialLatinResidualGraph_adj_row_col P r c).mpr hrc,
      (partialLatinResidualGraph P).adj_symm
        ((partialLatinResidualGraph_adj_sym_row P s r).mpr hsr),
      (partialLatinResidualGraph_adj_col_sym P c s).mpr hcs⟩

/-- For any `L : LatinSquare α` extending `P`, `partialLatinResidualTriangles P L` is an integral
triangle decomposition of `partialLatinResidualGraph P`. -/
theorem PartialExtends.isTriangleDecomposition_partialLatinResidualTriangles
    {P : α → α → Option α} {L : LatinSquare α} (hExt : PartialExtends P L) :
    (partialLatinResidualGraph P).IsTriangleDecomposition (partialLatinResidualTriangles P L) := by
  rw [partialExtends_iff] at hExt; rw [SimpleGraph.isTriangleDecomposition_iff]
  refine ⟨fun T hT ↦ ?_, fun e he ↦ ?_⟩
  · rcases mem_partialLatinResidualTriangles_iff.mp hT with ⟨r, c, hnone, rfl⟩
    refine mem_cliqueFinset_three_partialLatinResidualGraph_iff.mpr
      ⟨r, c, L r c, rfl, hnone, fun r' hr' ↦ ?_, fun c' hc' ↦ ?_⟩
    · exact Option.some_ne_none _ (hnone ▸ L.col_injective c (hExt r' c (L r c) hr') ▸ hr').symm
    · exact Option.some_ne_none _ (hnone ▸ L.row_injective r (hExt r c' (L r c) hc') ▸ hc').symm
  · rcases (isTripartiteWith_partialLatinResidualGraph P).mem_edgeFinset_cases he with
      ⟨⟨i, r⟩, hr, ⟨j, c⟩, hc, rfl⟩ | ⟨⟨j, c⟩, hc, ⟨k, s⟩, hs, rfl⟩ |
        ⟨⟨k, s⟩, hs, ⟨i, r⟩, hr, rfl⟩
    · rw [mem_latinRowPart_iff] at hr; rw [mem_latinColPart_iff] at hc; subst hr hc
      have hnone := (partialLatinResidualGraph_adj_zero_one P r c).mp
        (SimpleGraph.mem_edgeFinset.mp he)
      refine ⟨latinCellTriangle r c (L r c), ⟨mem_partialLatinResidualTriangles_iff.mpr
        ⟨r, c, hnone, rfl⟩, fun v hv ↦ ?_⟩, fun T ⟨hT, hvT⟩ ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [latinRowVertex_def, latinColVertex_def]
      · rcases mem_partialLatinResidualTriangles_iff.mp hT with ⟨r', c', _, rfl⟩
        obtain rfl := (eq_of_mem_latinCellTriangle (hvT (0, r) (Sym2.mem_mk_left _ _))).1 rfl
        obtain rfl := (eq_of_mem_latinCellTriangle (hvT (1, c) (Sym2.mem_mk_right _ _))).2.1 rfl
        rfl
    · rw [mem_latinColPart_iff] at hc; rw [mem_latinSymPart_iff] at hs; subst hc hs
      have hns := (partialLatinResidualGraph_adj_one_two P c s).mp
        (SimpleGraph.mem_edgeFinset.mp he)
      have hnone : P (L.rdiv s c) c = none := by
        cases hp : P (L.rdiv s c) c with
        | none => rfl
        | some s' => exact (hns _ ((hExt _ c s' hp).symm.trans (L.apply_rdiv s c) ▸ hp)).elim
      refine ⟨latinCellTriangle (L.rdiv s c) c s, ⟨mem_partialLatinResidualTriangles_iff.mpr
        ⟨L.rdiv s c, c, hnone, by simp⟩, fun v hv ↦ ?_⟩, fun T ⟨hT, hvT⟩ ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [latinColVertex_def, latinSymVertex_def]
      · rcases mem_partialLatinResidualTriangles_iff.mp hT with ⟨r', c', _, rfl⟩
        obtain rfl := (eq_of_mem_latinCellTriangle (hvT (1, c) (Sym2.mem_mk_left _ _))).2.1 rfl
        have hs' := (eq_of_mem_latinCellTriangle (hvT (2, s) (Sym2.mem_mk_right _ _))).2.2 rfl
        obtain rfl : L.rdiv s c = r' := L.rdiv_eq_iff.mpr hs'.symm
        exact congrArg (latinCellTriangle _ _) hs'.symm
    · rw [mem_latinSymPart_iff] at hs; rw [mem_latinRowPart_iff] at hr; subst hs hr
      have hns := (partialLatinResidualGraph_adj_two_zero P s r).mp
        (SimpleGraph.mem_edgeFinset.mp he)
      have hnone : P r (L.ldiv r s) = none := by
        cases hp : P r (L.ldiv r s) with
        | none => rfl
        | some s' => exact (hns _ ((hExt r _ s' hp).symm.trans (L.apply_ldiv r s) ▸ hp)).elim
      refine ⟨latinCellTriangle r (L.ldiv r s) s, ⟨mem_partialLatinResidualTriangles_iff.mpr
        ⟨r, L.ldiv r s, hnone, by simp⟩, fun v hv ↦ ?_⟩, fun T ⟨hT, hvT⟩ ↦ ?_⟩
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [latinSymVertex_def, latinRowVertex_def]
      · rcases mem_partialLatinResidualTriangles_iff.mp hT with ⟨r', c', _, rfl⟩
        have hs' := (eq_of_mem_latinCellTriangle (hvT (2, s) (Sym2.mem_mk_left _ _))).2.2 rfl
        obtain rfl := (eq_of_mem_latinCellTriangle (hvT (0, r) (Sym2.mem_mk_right _ _))).1 rfl
        obtain rfl : L.ldiv r s = c' := L.ldiv_eq_iff.mpr hs'.symm
        exact congrArg (latinCellTriangle _ _) hs'.symm

/-- Unique symbol `s` with `latinCellTriangle r c s ∈ 𝓣` on an empty cell `P r c = none`. -/
lemma existsUnique_sym_of_isTriangleDecomposition {P : α → α → Option α}
    {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) {r c : α}
    (hnone : P r c = none) : ∃! s : α, latinCellTriangle r c s ∈ 𝓣 := by
  have hadj : (partialLatinResidualGraph P).Adj (latinRowVertex r) (latinColVertex c) := by
    simp [hnone]
  rcases (SimpleGraph.isTriangleDecomposition_iff _ _).mp h𝓣 with ⟨hcl, hedge⟩
  rcases hedge s(latinRowVertex r, latinColVertex c) (SimpleGraph.mem_edgeFinset.mpr hadj) with
    ⟨T, ⟨hT, hvT⟩, huniq⟩
  rcases mem_cliqueFinset_three_partialLatinResidualGraph_iff.mp (hcl T hT) with
    ⟨r', c', s, rfl, _, _, _⟩
  obtain rfl := (eq_of_mem_latinCellTriangle (hvT _ (Sym2.mem_mk_left _ _))).1 rfl
  obtain rfl := (eq_of_mem_latinCellTriangle (hvT _ (Sym2.mem_mk_right _ _))).2.1 rfl
  refine ⟨s, hT, fun s' hs' ↦ ?_⟩
  have hTeq : latinCellTriangle r c s' = latinCellTriangle r c s :=
    huniq (latinCellTriangle r c s') ⟨hs', fun v hv ↦ by
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩
  exact (latinCellTriangle_inj.mp hTeq).2.2

/-- Total binary table `α → α → α` reconstructed from an integral triangle decomposition `𝓣` of
`partialLatinResidualGraph P` via the unique cell triangle on each empty cell `(r, c)`. -/
noncomputable def partialLatinCompletionTable {P : α → α → Option α}
    {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) (r c : α) : α :=
  if h : P r c = none then (existsUnique_sym_of_isTriangleDecomposition h𝓣 h).choose
  else (P r c).get (Option.isSome_iff_ne_none.mpr h)

/-- Definitional unfolding of `partialLatinCompletionTable`. -/
lemma partialLatinCompletionTable_def {P : α → α → Option α} {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) (r c : α) :
    partialLatinCompletionTable h𝓣 r c =
      if h : P r c = none then (existsUnique_sym_of_isTriangleDecomposition h𝓣 h).choose
      else (P r c).get (Option.isSome_iff_ne_none.mpr h) := rfl

/-- `partialLatinCompletionTable h𝓣 r c = s` holds iff either `P r c = some s` or `P r c = none`
and `latinCellTriangle r c s ∈ 𝓣`. -/
lemma partialLatinCompletionTable_eq_iff {P : α → α → Option α}
    {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) (r c s : α) :
    partialLatinCompletionTable h𝓣 r c = s ↔
      P r c = some s ∨ (P r c = none ∧ latinCellTriangle r c s ∈ 𝓣) := by
  rw [partialLatinCompletionTable_def]; split_ifs with h
  · have hex := existsUnique_sym_of_isTriangleDecomposition h𝓣 h
    simp only [h, reduceCtorEq, false_or, true_and]
    exact ⟨fun hs ↦ hs ▸ hex.choose_spec.1, fun hs ↦ (hex.unique hs hex.choose_spec.1).symm⟩
  · rcases Option.ne_none_iff_exists'.mp h with ⟨s₀, hs₀⟩; simp [hs₀]

/-- On any filled cell `P r c = some s`, `partialLatinCompletionTable h𝓣 r c = s`. -/
lemma partialLatinCompletionTable_of_eq_some {P : α → α → Option α}
    {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) {r c s : α}
    (h : P r c = some s) : partialLatinCompletionTable h𝓣 r c = s :=
  (partialLatinCompletionTable_eq_iff h𝓣 r c s).mpr (Or.inl h)

private lemma cellTriangle_spec_of_mem {P : α → α → Option α} {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) {r c s : α}
    (ht : latinCellTriangle r c s ∈ 𝓣) :
    P r c = none ∧ (∀ r', P r' c ≠ some s) ∧ (∀ c', P r c' ≠ some s) := by
  rcases mem_cliqueFinset_three_partialLatinResidualGraph_iff.mp
    (((SimpleGraph.isTriangleDecomposition_iff _ _).mp h𝓣).1 _ ht) with
    ⟨r', c', s', heq, hnone, hnc, hnr⟩
  obtain ⟨rfl, rfl, rfl⟩ := latinCellTriangle_inj.mp heq
  exact ⟨hnone, hnc, hnr⟩

private lemma eq_of_mem_decomp_edge {P : α → α → Option α} {𝓣 : Finset (Finset (Fin 3 × α))}
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) {u v : Fin 3 × α}
    (hadj : (partialLatinResidualGraph P).Adj u v) {T₁ T₂ : Finset (Fin 3 × α)}
    (h₁ : T₁ ∈ 𝓣) (h₂ : T₂ ∈ 𝓣) (hu₁ : u ∈ T₁) (hv₁ : v ∈ T₁) (hu₂ : u ∈ T₂) (hv₂ : v ∈ T₂) :
    T₁ = T₂ := by
  rcases ((SimpleGraph.isTriangleDecomposition_iff _ _).mp h𝓣).2 s(u, v)
    (SimpleGraph.mem_edgeFinset.mpr hadj) with ⟨T₀, _, huniq⟩
  exact (huniq T₁ ⟨h₁, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩).trans
    (huniq T₂ ⟨h₂, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩).symm

/-- `partialLatinCompletionTable h𝓣` is a Latin rectangle when `IsPartialLatinSquare P`. -/
theorem isLatinRectangle_partialLatinCompletionTable {P : α → α → Option α}
    {𝓣 : Finset (Finset (Fin 3 × α))} (hP : IsPartialLatinSquare P)
    (h𝓣 : (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣) :
    IsLatinRectangle (partialLatinCompletionTable h𝓣) := by
  rw [isLatinRectangle_iff]; refine ⟨fun r c₁ c₂ hEq ↦ ?_, fun c r₁ r₂ hEq ↦ ?_⟩
  · set s := partialLatinCompletionTable h𝓣 r c₁
    rcases (partialLatinCompletionTable_eq_iff h𝓣 r c₁ s).mp rfl with hp₁ | ⟨_, ht₁⟩ <;>
      rcases (partialLatinCompletionTable_eq_iff h𝓣 r c₂ s).mp hEq.symm with hp₂ | ⟨_, ht₂⟩
    · exact (isPartialLatinSquare_iff.mp hP).1 r c₁ c₂ s hp₁ hp₂
    · exact ((cellTriangle_spec_of_mem h𝓣 ht₂).2.2 c₁ hp₁).elim
    · exact ((cellTriangle_spec_of_mem h𝓣 ht₁).2.2 c₂ hp₂).elim
    · have hadj := (partialLatinResidualGraph_adj_sym_row P s r).mpr
        (cellTriangle_spec_of_mem h𝓣 ht₁).2.2
      exact (latinCellTriangle_inj.mp (eq_of_mem_decomp_edge h𝓣 hadj ht₁ ht₂
        (by simp) (by simp) (by simp) (by simp))).2.1
  · set s := partialLatinCompletionTable h𝓣 r₁ c
    rcases (partialLatinCompletionTable_eq_iff h𝓣 r₁ c s).mp rfl with hp₁ | ⟨_, ht₁⟩ <;>
      rcases (partialLatinCompletionTable_eq_iff h𝓣 r₂ c s).mp hEq.symm with hp₂ | ⟨_, ht₂⟩
    · exact (isPartialLatinSquare_iff.mp hP).2 c r₁ r₂ s hp₁ hp₂
    · exact ((cellTriangle_spec_of_mem h𝓣 ht₂).2.1 r₁ hp₁).elim
    · exact ((cellTriangle_spec_of_mem h𝓣 ht₁).2.1 r₂ hp₂).elim
    · have hadj := (partialLatinResidualGraph_adj_col_sym P c s).mpr
        (cellTriangle_spec_of_mem h𝓣 ht₁).2.1
      exact (latinCellTriangle_inj.mp (eq_of_mem_decomp_edge h𝓣 hadj ht₁ ht₂
        (by simp) (by simp) (by simp) (by simp))).1

/-- Explicit bijection between bundled completions `{L : LatinSquare α // PartialExtends P L}` of a
partial Latin square `P` and integral triangle decompositions of `partialLatinResidualGraph P`. -/
noncomputable def partialLatinCompletionEquiv {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    {L : LatinSquare α // PartialExtends P L} ≃
      {𝓣 : Finset (Finset (Fin 3 × α)) //
        (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣} where
  toFun L := ⟨partialLatinResidualTriangles P L.val,
    L.property.isTriangleDecomposition_partialLatinResidualTriangles⟩
  invFun 𝓣 :=
    ⟨LatinSquare.ofIsLatinRectangle (isLatinRectangle_partialLatinCompletionTable hP 𝓣.property),
      partialExtends_iff.mpr fun _ _ _ hp ↦ partialLatinCompletionTable_of_eq_some 𝓣.property hp⟩
  left_inv := fun ⟨L, hExt⟩ ↦ Subtype.ext <| LatinSquare.ext fun r c ↦ by
    simp only [LatinSquare.ofIsLatinRectangle_apply]
    refine (partialLatinCompletionTable_eq_iff _ r c (L r c)).mpr ?_
    cases hp : P r c with
    | some s => exact Or.inl (partialExtends_iff.mp hExt r c s hp ▸ rfl)
    | none => exact Or.inr ⟨rfl, mem_partialLatinResidualTriangles_iff.mpr ⟨r, c, hp, rfl⟩⟩
  right_inv := fun ⟨𝓣, h𝓣⟩ ↦ Subtype.ext <| Finset.ext fun T ↦ by
    simp only [mem_partialLatinResidualTriangles_iff, LatinSquare.ofIsLatinRectangle_apply]
    refine ⟨?_, fun hT ↦ ?_⟩
    · rintro ⟨r, c, hnone, rfl⟩
      rcases (partialLatinCompletionTable_eq_iff h𝓣 r c
        (partialLatinCompletionTable h𝓣 r c)).mp rfl with hp | ⟨_, ht⟩
      · exact (Option.some_ne_none _ (hp.symm.trans hnone)).elim
      · exact ht
    · rcases mem_cliqueFinset_three_partialLatinResidualGraph_iff.mp
        (((SimpleGraph.isTriangleDecomposition_iff _ _).mp h𝓣).1 T hT) with
        ⟨r, c, s, rfl, hnone, _, _⟩
      exact ⟨r, c, hnone, by
        rw [(partialLatinCompletionTable_eq_iff h𝓣 r c s).mpr (Or.inr ⟨hnone, hT⟩)]⟩

/-- Definitional unfolding of `partialLatinCompletionEquiv`. -/
lemma partialLatinCompletionEquiv_def {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    partialLatinCompletionEquiv hP =
      { toFun := fun L ↦ ⟨partialLatinResidualTriangles P L.val,
          L.property.isTriangleDecomposition_partialLatinResidualTriangles⟩
        invFun := fun 𝓣 ↦
          ⟨LatinSquare.ofIsLatinRectangle
              (isLatinRectangle_partialLatinCompletionTable hP 𝓣.property),
            partialExtends_iff.mpr fun _ _ _ hp ↦ partialLatinCompletionTable_of_eq_some
                𝓣.property hp⟩
        left_inv := (partialLatinCompletionEquiv hP).left_inv
        right_inv := (partialLatinCompletionEquiv hP).right_inv } := rfl

/-- Evaluating `partialLatinCompletionEquiv hP` on `L` returns
`partialLatinResidualTriangles P L.1`. -/
@[simp, grind =] lemma partialLatinCompletionEquiv_apply {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (L : {L : LatinSquare α // PartialExtends P L}) :
    ((partialLatinCompletionEquiv hP L).val : Finset (Finset (Fin 3 × α))) =
      partialLatinResidualTriangles P L.val := rfl

/-- Evaluating `(partialLatinCompletionEquiv hP).symm 𝓣` at `(r, c)` returns
`partialLatinCompletionTable 𝓣.2 r c`. -/
@[simp, grind =] lemma partialLatinCompletionEquiv_symm_apply {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (𝓣 : {𝓣 : Finset (Finset (Fin 3 × α)) //
      (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣}) (r c : α) :
    ((partialLatinCompletionEquiv hP).symm 𝓣).val r c =
        partialLatinCompletionTable 𝓣.property r c := rfl

/-- Pointwise characterization of `(partialLatinCompletionEquiv hP).symm`. -/
lemma partialLatinCompletionEquiv_symm_apply_eq_iff {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) (𝓣 : {𝓣 : Finset (Finset (Fin 3 × α)) //
      (partialLatinResidualGraph P).IsTriangleDecomposition 𝓣}) (r c s : α) :
    ((partialLatinCompletionEquiv hP).symm 𝓣).val r c = s ↔
      P r c = some s ∨ (P r c = none ∧ latinCellTriangle r c s ∈ 𝓣.val) :=
  partialLatinCompletionTable_eq_iff 𝓣.property r c s

/-- A partial table `P` extends to a `LatinSquare α` iff `partialLatinResidualGraph P` admits an
integral triangle decomposition. -/
theorem exists_latinSquare_extends_iff_hasTriangleDecomposition {P : α → α → Option α} :
    (∃ L : LatinSquare α, PartialExtends P L) ↔
      (partialLatinResidualGraph P).HasTriangleDecomposition := by
  refine ⟨fun ⟨L, hExt⟩ ↦ (SimpleGraph.hasTriangleDecomposition_iff _).mpr
    ⟨_, hExt.isTriangleDecomposition_partialLatinResidualTriangles⟩, fun hHas ↦ ?_⟩
  have hP : IsPartialLatinSquare P := isTriangleDivisible_partialLatinResidualGraph_iff.mp
    (hHas.isTriangleDivisible (isTripartiteWith_partialLatinResidualGraph P))
  rcases (SimpleGraph.hasTriangleDecomposition_iff _).mp hHas with ⟨𝓣, h𝓣⟩
  exact ⟨_, ((partialLatinCompletionEquiv hP).symm ⟨𝓣, h𝓣⟩).property⟩

/-- Bijection between `LatinSquare α` and integral triangle decompositions of
`partialLatinResidualGraph (fun _ _ : α ↦ none)`. -/
noncomputable def latinSquareEquivResidualTriangleDecompNone :
    LatinSquare α ≃ {𝓣 : Finset (Finset (Fin 3 × α)) //
      (partialLatinResidualGraph (fun _ _ : α ↦ none)).IsTriangleDecomposition 𝓣} :=
  ({ toFun := fun L ↦ ⟨L, partialExtends_none L⟩, invFun := Subtype.val,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    LatinSquare α ≃ {L : LatinSquare α // PartialExtends (fun _ _ ↦ none) L}).trans
    (partialLatinCompletionEquiv isPartialLatinSquare_none)

/-- Definitional unfolding of `latinSquareEquivResidualTriangleDecompNone`. -/
lemma latinSquareEquivResidualTriangleDecompNone_def :
    latinSquareEquivResidualTriangleDecompNone (α := α) =
      ({ toFun := fun L ↦ ⟨L, partialExtends_none L⟩, invFun := Subtype.val,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        LatinSquare α ≃ {L : LatinSquare α // PartialExtends (fun _ _ ↦ none) L}).trans
        (partialLatinCompletionEquiv isPartialLatinSquare_none) := rfl

/-- Evaluating `latinSquareEquivResidualTriangleDecompNone` on `L` returns
`partialLatinResidualTriangles (fun _ _ ↦ none) L`. -/
@[simp, grind =] lemma latinSquareEquivResidualTriangleDecompNone_apply (L : LatinSquare α) :
    ((latinSquareEquivResidualTriangleDecompNone L).val : Finset (Finset (Fin 3 × α))) =
      partialLatinResidualTriangles (fun _ _ ↦ none) L := rfl

/-- Evaluating `latinSquareEquivResidualTriangleDecompNone.symm 𝓣` at `(r, c)` returns
`partialLatinCompletionTable 𝓣.2 r c`. -/
@[simp, grind =] lemma latinSquareEquivResidualTriangleDecompNone_symm_apply
    (𝓣 : {𝓣 : Finset (Finset (Fin 3 × α)) //
      (partialLatinResidualGraph (fun _ _ : α ↦ none)).IsTriangleDecomposition 𝓣}) (r c : α) :
    latinSquareEquivResidualTriangleDecompNone.symm 𝓣 r c =
      partialLatinCompletionTable 𝓣.property r c := rfl

end Bijection
end CompletionEquiv

section SeparationWitness

/-- The residual graph of `evansSharpPartialFinThree` is tripartite on its `Fin 3` parts. -/
theorem isTripartiteWith_evansSharpPartialFinThree :
    (partialLatinResidualGraph evansSharpPartialFinThree).IsTripartiteWith
      (latinRowPart (Fin 3)) (latinColPart (Fin 3)) (latinSymPart (Fin 3)) :=
  isTripartiteWith_partialLatinResidualGraph evansSharpPartialFinThree

/-- The residual graph of `evansSharpPartialFinThree` is triangle-divisible on `Fin 3` parts. -/
theorem isTriangleDivisible_evansSharpPartialFinThree :
    (partialLatinResidualGraph evansSharpPartialFinThree).IsTriangleDivisible
      (latinRowPart (Fin 3)) (latinColPart (Fin 3)) (latinSymPart (Fin 3)) :=
  isPartialLatinSquare_evansSharpPartialFinThree.isTriangleDivisible_partialLatinResidualGraph

/-- The residual graph of `evansSharpPartialFinThree` has partite minimum degree `1`. -/
theorem partiteMinDegree_evansSharpPartialFinThree :
    (partialLatinResidualGraph evansSharpPartialFinThree).partiteMinDegree
      (latinRowPart (Fin 3)) (latinColPart (Fin 3)) (latinSymPart (Fin 3)) = 1 := by decide

/-- `partialLatinResidualGraph evansSharpPartialFinThree` admits no fractional triangle
decomposition because the edge `{(0, 0), (1, 2)}` belongs to no triangle. -/
theorem not_hasFractionalTriangleDecomposition_evansSharpPartialFinThree :
    ¬ (partialLatinResidualGraph
      evansSharpPartialFinThree).HasFractionalTriangleDecomposition := by
  intro hfrac
  rcases isTripartiteWith_evansSharpPartialFinThree
    |>.hasFractionalTriangleDecomposition_iff_exists_tripartite.mp hfrac with ⟨w, hw⟩
  rw [SimpleGraph.isTripartiteFractionalTriangleDecomp_iff] at hw
  have hsum := hw.2.2.1 (0, 0) (by simp) (1, 2) (by simp) (by decide)
  have hzero : ∑ z ∈ latinSymPart (Fin 3), w (0, 0) (1, 2) z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ hw.2.1 (0, 0) (1, 2) z <| by
      revert z hz; decide
  exact zero_ne_one (hzero.symm.trans hsum)

/-- `evansSharpPartialFinThree`'s residual graph has no integral triangle decomposition. -/
theorem not_hasTriangleDecomposition_evansSharpPartialFinThree :
    ¬ (partialLatinResidualGraph evansSharpPartialFinThree).HasTriangleDecomposition :=
  fun h ↦ not_hasFractionalTriangleDecomposition_evansSharpPartialFinThree
    h.hasFractionalTriangleDecomposition

/-- Positive `[Nontrivial]` witness via `LatinSquare.add (Fin 3)`. -/
theorem hasTriangleDecomposition_partialLatinResidualGraph_none_fin_three :
    (partialLatinResidualGraph (fun _ _ : Fin 3 ↦ none)).HasTriangleDecomposition :=
  exists_latinSquare_extends_iff_hasTriangleDecomposition.mp
    ⟨LatinSquare.add (Fin 3), partialExtends_none _⟩

example : Nontrivial (Fin 3 × Fin 3) := inferInstance

end SeparationWitness
