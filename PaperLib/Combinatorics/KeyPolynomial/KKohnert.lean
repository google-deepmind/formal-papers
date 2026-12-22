module

public import PaperLib.Combinatorics.KeyPolynomial.Kohnert

/-!
# Diagram Pairs, K-Kohnert Moves, and K-Kohnert Diagrams

This module develops the combinatorics of diagram pairs, Ross--Yong $K$-Kohnert moves,
$K$-Kohnert diagrams, the $K$-Kohnert Lascoux generating polynomial, and the column-$0$ peeling
decomposition associated to weak compositions `α : Fin n → ℕ`.

A diagram pair `D : DiagramPair n` consists of two disjoint finite cell diagrams `D.kohnert`
(the Kohnert cells) and `D.ghost` (the ghost cells) in `Fin n × ℕ`. Its weight `D.weight` counts
both Kohnert and ghost cells in each row, while its excess `D.excess` counts the total number of
ghost cells. Starting from the key diagram pair `keyDiagramPair α` with left-justified Kohnert
cells and no ghost cells, a $K$-Kohnert move selects a Kohnert cell `(r, c)` that is rightmost in
row `r` of `D.cells = D.kohnert ∪ D.ghost` and drops it to the highest unoccupied cell `(r', c)`
strictly below row `r` without jumping over any ghost cell, optionally leaving behind a ghost cell
at `(r, c)`.

## Main declarations

- `KeyPolynomial.DiagramPair`, `KeyPolynomial.DiagramPair.cells`,
  `KeyPolynomial.DiagramPair.weight`, `KeyPolynomial.DiagramPair.excess`,
  `KeyPolynomial.DiagramPair.ofDiagram`, `KeyPolynomial.keyDiagramPair`: diagram pairs, occupied
  cells, row weights, ghost excess, embedding of ordinary diagrams, and key diagram pairs.
- `KeyPolynomial.IsKKohnertTarget`, `KeyPolynomial.isKKohnertTarget_iff_isKohnertTarget_cells`,
  `KeyPolynomial.kKohnertMovePure`, `KeyPolynomial.kKohnertMoveGhost`,
  `KeyPolynomial.KKohnertStep`, `KeyPolynomial.KKohnertReach`: Ross--Yong $K$-Kohnert targets,
  pure and ghost moves, single-step and reflexive-transitive reachability, projection to ordinary
  Kohnert reachability, bounding-box invariance, strict Kohnert row-sum drop, and antisymmetry.
- `KeyPolynomial.kKohnertDiagrams`,
  `KeyPolynomial.mem_kKohnertDiagrams_iff`,
  `KeyPolynomial.kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams`,
  `KeyPolynomial.ofDiagram_mem_kKohnertDiagrams_iff`,
  `KeyPolynomial.card_kohnert_of_mem_kKohnertDiagrams`,
  `KeyPolynomial.sum_weight_of_mem_kKohnertDiagrams`,
  `KeyPolynomial.row_pos_of_mem_ghost_of_mem_kKohnertDiagrams`: computable finite set of
  $K$-Kohnert diagrams via bounded row-sum fuel and structural relations with ordinary Kohnert
  diagrams.
- `KeyPolynomial.kKohnertPolynomial`, `KeyPolynomial.kKohnertPolynomial_zero`: the $\beta$-weighted
  $K$-Kohnert generating polynomial in `MvPolynomial (Fin n) R` and its $\beta = 0$ specialization
  to `kohnertPolynomial R α`.
- `KeyPolynomial.shiftDiagramLeft`, `KeyPolynomial.consDiagramColZero`,
  `KeyPolynomial.DiagramPair.colZeroKohnert`, `KeyPolynomial.DiagramPair.colZeroGhost`,
  `KeyPolynomial.DiagramPair.shiftLeft`, `KeyPolynomial.DiagramPair.consColZero`: column-$0$
  peeling decomposition `(K, G) ↔ (K₁, G₁, d)` and its weight, excess, and skyline identities.
- `KeyPolynomial.card_kKohnertDiagrams_finThree_zero_two_one`: concrete enumeration showing
  `(kKohnertDiagrams ![0, 2, 1]).card = 11`.

## References

* Jianping Pan, Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
  tableaux*, arXiv:2206.08993 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KeyPolynomial

/-! ### Diagram Pairs, Weights, Excess, and Key Diagram Pairs -/

section DiagramPairs

variable {n : ℕ}

/-- An ordered pair of disjoint finite cell diagrams `(K, G)` in `Fin n × ℕ`, where `kohnert`
records the Kohnert cells and `ghost` records the ghost cells. -/
@[ext]
structure DiagramPair (n : ℕ) where
  /-- The diagram of Kohnert cells. -/
  kohnert : Diagram n
  /-- The diagram of ghost cells. -/
  ghost : Diagram n
  /-- The Kohnert cells and ghost cells are disjoint. -/
  disjoint : Disjoint kohnert ghost

/-- Computable decidable equality on `DiagramPair n` comparing Kohnert and ghost diagrams. -/
instance instDecidableEqDiagramPair : DecidableEq (DiagramPair n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.kohnert = D₂.kohnert ∧ D₁.ghost = D₂.ghost)
    ⟨fun ⟨h₁, h₂⟩ ↦ DiagramPair.ext h₁ h₂, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

private lemma DiagramPair.notMem_ghost_of_mem_kohnert {D : DiagramPair n} {p : Fin n × ℕ}
    (hp : p ∈ D.kohnert) : p ∉ D.ghost := Finset.disjoint_left.mp D.disjoint hp

/-- The combined diagram `D.kohnert ∪ D.ghost` of all occupied cells in a diagram pair `D`. -/
@[expose]
def DiagramPair.cells (D : DiagramPair n) : Diagram n := D.kohnert ∪ D.ghost

/-- Defining equation for `DiagramPair.cells`. -/
theorem DiagramPair.cells_def (D : DiagramPair n) : D.cells = D.kohnert ∪ D.ghost := rfl

/-- Membership in `D.cells` is membership in `D.kohnert` or `D.ghost`. -/
@[simp, grind =] theorem DiagramPair.mem_cells_iff {D : DiagramPair n} {p : Fin n × ℕ} :
    p ∈ D.cells ↔ p ∈ D.kohnert ∨ p ∈ D.ghost := Finset.mem_union

/-- Every Kohnert cell belongs to `D.cells`. -/
theorem DiagramPair.kohnert_subset_cells (D : DiagramPair n) : D.kohnert ⊆ D.cells :=
  Finset.subset_union_left

/-- Every ghost cell belongs to `D.cells`. -/
theorem DiagramPair.ghost_subset_cells (D : DiagramPair n) : D.ghost ⊆ D.cells :=
  Finset.subset_union_right

/-- The row-weight weak composition of a diagram pair `D`, counting all Kohnert and ghost cells in
each row. -/
@[expose]
def DiagramPair.weight (D : DiagramPair n) : Fin n → ℕ := diagramRowWeight (D.kohnert ∪ D.ghost)

/-- Defining equation for `DiagramPair.weight`. -/
theorem DiagramPair.weight_def (D : DiagramPair n) :
    D.weight = diagramRowWeight (D.kohnert ∪ D.ghost) := rfl

/-- Pointwise additivity of `DiagramPair.weight` across Kohnert and ghost cells. -/
theorem DiagramPair.weight_apply (D : DiagramPair n) (r : Fin n) :
    D.weight r = diagramRowWeight D.kohnert r + diagramRowWeight D.ghost r := by
  rw [DiagramPair.weight_def, diagramRowWeight_apply, diagramRowWeight_apply,
    diagramRowWeight_apply, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (D.disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- The entries of `D.weight` sum to the total number of Kohnert and ghost cells in `D`. -/
theorem DiagramPair.sum_weight (D : DiagramPair n) :
    ∑ r : Fin n, D.weight r = D.kohnert.card + D.ghost.card := by
  rw [DiagramPair.weight_def, sum_diagramRowWeight, Finset.card_union_of_disjoint D.disjoint]

/-- The excess of a diagram pair `D`, defined as the number of ghost cells `D.ghost.card`. -/
@[expose]
def DiagramPair.excess (D : DiagramPair n) : ℕ := D.ghost.card

/-- Defining equation for `DiagramPair.excess`. -/
theorem DiagramPair.excess_def (D : DiagramPair n) : D.excess = D.ghost.card := rfl

/-- Embed an ordinary diagram `K` as the ghost-free diagram pair `(K, ∅)`. -/
@[expose]
def DiagramPair.ofDiagram (K : Diagram n) : DiagramPair n := ⟨K, ∅, Finset.disjoint_empty_right K⟩

/-- Defining equation for `DiagramPair.ofDiagram`. -/
theorem DiagramPair.ofDiagram_def (K : Diagram n) :
    DiagramPair.ofDiagram K = ⟨K, ∅, Finset.disjoint_empty_right K⟩ := rfl

/-- Kohnert component of `DiagramPair.ofDiagram K`. -/
@[simp] theorem ofDiagram_kohnert (K : Diagram n) : (DiagramPair.ofDiagram K).kohnert = K := rfl

/-- Ghost component of `DiagramPair.ofDiagram K`. -/
@[simp] theorem ofDiagram_ghost (K : Diagram n) : (DiagramPair.ofDiagram K).ghost = ∅ := rfl

/-- Occupied cells of `DiagramPair.ofDiagram K`. -/
@[simp] theorem cells_ofDiagram (K : Diagram n) : (DiagramPair.ofDiagram K).cells = K := by
  simp [DiagramPair.cells_def]

/-- Embedding ordinary diagrams as ghost-free diagram pairs is injective. -/
theorem DiagramPair.ofDiagram_injective : Function.Injective (DiagramPair.ofDiagram (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg DiagramPair.kohnert h

/-- Injectivity equivalence for `DiagramPair.ofDiagram`. -/
@[simp] theorem ofDiagram_inj {K₁ K₂ : Diagram n} :
    DiagramPair.ofDiagram K₁ = DiagramPair.ofDiagram K₂ ↔ K₁ = K₂ :=
  DiagramPair.ofDiagram_injective.eq_iff

/-- Row weight of `DiagramPair.ofDiagram K`. -/
@[simp] theorem weight_ofDiagram (K : Diagram n) :
    (DiagramPair.ofDiagram K).weight = diagramRowWeight K := by simp [DiagramPair.weight_def]

/-- Excess of `DiagramPair.ofDiagram K`. -/
@[simp] theorem excess_ofDiagram (K : Diagram n) : (DiagramPair.ofDiagram K).excess = 0 := rfl

/-- A diagram pair has excess zero if and only if it equals `DiagramPair.ofDiagram D.kohnert`. -/
theorem excess_eq_zero_iff {D : DiagramPair n} :
    D.excess = 0 ↔ D = DiagramPair.ofDiagram D.kohnert := by
  rw [DiagramPair.excess_def, Finset.card_eq_zero]
  exact ⟨fun h ↦ DiagramPair.ext rfl h, fun h ↦ by simpa using congrArg DiagramPair.ghost h⟩

/-- The key diagram pair $D_\alpha = (D(\alpha), \emptyset)$ of a weak composition `α`. -/
@[expose]
def keyDiagramPair (α : Fin n → ℕ) : DiagramPair n := DiagramPair.ofDiagram (skylineDiagram α)

/-- Defining equation for `keyDiagramPair`. -/
theorem keyDiagramPair_def (α : Fin n → ℕ) :
    keyDiagramPair α = DiagramPair.ofDiagram (skylineDiagram α) := rfl

/-- Kohnert component of `keyDiagramPair α`. -/
@[simp] theorem keyDiagramPair_kohnert (α : Fin n → ℕ) :
    (keyDiagramPair α).kohnert = skylineDiagram α := rfl

/-- Ghost component of `keyDiagramPair α`. -/
@[simp] theorem keyDiagramPair_ghost (α : Fin n → ℕ) : (keyDiagramPair α).ghost = ∅ := rfl

/-- Occupied cells of `keyDiagramPair α`. -/
@[simp] theorem cells_keyDiagramPair (α : Fin n → ℕ) :
    (keyDiagramPair α).cells = skylineDiagram α := by rw [keyDiagramPair_def, cells_ofDiagram]

/-- Row weight of `keyDiagramPair α`. -/
@[simp] theorem weight_keyDiagramPair (α : Fin n → ℕ) : (keyDiagramPair α).weight = α := by
  rw [keyDiagramPair_def, weight_ofDiagram, diagramRowWeight_skylineDiagram]

/-- Excess of `keyDiagramPair α`. -/
@[simp] theorem excess_keyDiagramPair (α : Fin n → ℕ) : (keyDiagramPair α).excess = 0 := rfl

/-- The key diagram pair construction `α ↦ keyDiagramPair α` is injective. -/
theorem keyDiagramPair_injective : Function.Injective (keyDiagramPair (n := n)) :=
  DiagramPair.ofDiagram_injective.comp skylineDiagram_injective

end DiagramPairs

/-! ### Ross--Yong K-Kohnert Moves, Steps, and Reachability -/

section KKohnertMoves

variable {n : ℕ}

/-- Cell `(r, c)` of `D` can drop to row `r'` via a Ross--Yong $K$-Kohnert move: `(r, c)` is
rightmost in row `r` of `D.cells`, `(r, c)` is a Kohnert cell, `r' < r` is unoccupied in `D.cells`,
and every cell strictly between `r'` and `r` in column `c` is a Kohnert cell. -/
@[expose]
def IsKKohnertTarget (D : DiagramPair n) (r r' : Fin n) (c : ℕ) : Prop :=
  IsRightmostInRow D.cells r c ∧ (r, c) ∈ D.kohnert ∧ r' < r ∧ (r', c) ∉ D.cells ∧
    ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D.kohnert

/-- Defining equivalence for `IsKKohnertTarget`. -/
theorem isKKohnertTarget_def (D : DiagramPair n) (r r' : Fin n) (c : ℕ) :
    IsKKohnertTarget D r r' c ↔
      IsRightmostInRow D.cells r c ∧ (r, c) ∈ D.kohnert ∧ r' < r ∧ (r', c) ∉ D.cells ∧
        ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D.kohnert := Iff.rfl

/-- Computable decidability of `IsKKohnertTarget`. -/
instance instDecidableIsKKohnertTarget (D : DiagramPair n) (r r' : Fin n) (c : ℕ) :
    Decidable (IsKKohnertTarget D r r' c) :=
  inferInstanceAs (Decidable
    (IsRightmostInRow D.cells r c ∧ (r, c) ∈ D.kohnert ∧ r' < r ∧ (r', c) ∉ D.cells ∧
      ∀ s : Fin n, r' < s → s < r → (s, c) ∈ D.kohnert))

/-- Equivalence between `IsKKohnertTarget` and Ross--Yong's verbal formulation: `(r, c)` is a
Kohnert cell that is rightmost in row `r` of `D.cells`, `r'` is the Kohnert target of `(r, c)` in
`D.cells` (the highest unoccupied position below `r`), and the move jumps over no ghost cells. -/
theorem isKKohnertTarget_iff_isKohnertTarget_cells (D : DiagramPair n) (r r' : Fin n) (c : ℕ) :
    IsKKohnertTarget D r r' c ↔
      IsRightmostInRow D.cells r c ∧ (r, c) ∈ D.kohnert ∧ IsKohnertTarget D.cells r r' c ∧
        ∀ s : Fin n, r' < s → s < r → (s, c) ∉ D.ghost := by
  rw [isKKohnertTarget_def, isKohnertTarget_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hlt, hnot, hmem⟩ ↦
    ⟨⟨hlt, hnot, fun s hrs hsr ↦ D.kohnert_subset_cells (hmem s hrs hsr)⟩,
      fun s hrs hsr ↦ D.notMem_ghost_of_mem_kohnert (hmem s hrs hsr)⟩, ?_⟩
  rintro ⟨⟨hlt, hnot, hcells⟩, hnoghost⟩
  refine ⟨hlt, hnot, fun s hrs hsr ↦ ?_⟩
  rcases DiagramPair.mem_cells_iff.mp (hcells s hrs hsr) with hk | hg
  · exact hk
  · exact absurd hg (hnoghost s hrs hsr)

/-- The selected cell `(r, c)` of a $K$-Kohnert target is a Kohnert cell. -/
theorem IsKKohnertTarget.mem_kohnert {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : (r, c) ∈ D.kohnert := h.2.1

/-- The selected cell `(r, c)` of a $K$-Kohnert target is not a ghost cell. -/
theorem IsKKohnertTarget.notMem_ghost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : (r, c) ∉ D.ghost :=
  D.notMem_ghost_of_mem_kohnert h.mem_kohnert

/-- The target row `r'` of a $K$-Kohnert move lies strictly below `r`. -/
theorem IsKKohnertTarget.lt {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : r' < r := h.2.2.1

/-- The target cell `(r', c)` of a $K$-Kohnert move is unoccupied in `D.cells`. -/
theorem IsKKohnertTarget.notMem_cells {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : (r', c) ∉ D.cells := h.2.2.2.1

/-- The selected cell `(r, c)` is also rightmost in row `r` of `D.kohnert`. -/
theorem IsKKohnertTarget.isRightmostInRow_kohnert {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : IsRightmostInRow D.kohnert r c :=
  isRightmostInRow_def _ _ _ |>.mpr ⟨h.mem_kohnert,
    fun _ hc' ↦ h.1.le_of_mem (D.kohnert_subset_cells hc')⟩

/-- A valid $K$-Kohnert target on `D` restricts to an ordinary Kohnert target on `D.kohnert`. -/
theorem IsKKohnertTarget.isKohnertTarget_kohnert {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) : IsKohnertTarget D.kohnert r r' c :=
  isKohnertTarget_def _ _ _ _ |>.mpr
    ⟨h.lt, fun hk ↦ h.notMem_cells (D.kohnert_subset_cells hk), h.2.2.2.2⟩

/-- On a ghost-free diagram pair `DiagramPair.ofDiagram K`, $K$-Kohnert targets coincide with
ordinary Kohnert targets on `K`. -/
theorem isKKohnertTarget_ofDiagram_iff {K : Diagram n} {r r' : Fin n} {c : ℕ} :
    IsKKohnertTarget (DiagramPair.ofDiagram K) r r' c ↔
      IsRightmostInRow K r c ∧ IsKohnertTarget K r r' c := by
  rw [isKKohnertTarget_def, isKohnertTarget_def, cells_ofDiagram, ofDiagram_kohnert]
  exact ⟨fun ⟨hright, _, hlt, hnot, hbet⟩ ↦ ⟨hright, hlt, hnot, hbet⟩,
    fun ⟨hright, hlt, hnot, hbet⟩ ↦ ⟨hright, hright.mem, hlt, hnot, hbet⟩⟩

/-- Pure $K$-Kohnert move dropping `(r, c)` to `(r', c)` without leaving a ghost cell. -/
def kKohnertMovePure (D : DiagramPair n) (r r' : Fin n) (c : ℕ)
    (h : IsKKohnertTarget D r r' c) : DiagramPair n where
  kohnert := kohnertMove D.kohnert r r' c
  ghost := D.ghost
  disjoint := Finset.disjoint_left.mpr fun p hp hg ↦ by
    rcases mem_kohnertMove_iff.mp hp with rfl | ⟨_, hk⟩
    · exact h.notMem_cells (D.ghost_subset_cells hg)
    · exact D.notMem_ghost_of_mem_kohnert hk hg

/-- Ghost $K$-Kohnert move dropping `(r, c)` to `(r', c)` and leaving a ghost cell at `(r, c)`. -/
def kKohnertMoveGhost (D : DiagramPair n) (r r' : Fin n) (c : ℕ)
    (h : IsKKohnertTarget D r r' c) : DiagramPair n where
  kohnert := kohnertMove D.kohnert r r' c
  ghost := insert (r, c) D.ghost
  disjoint := Finset.disjoint_left.mpr fun p hp hg ↦ by
    rcases mem_kohnertMove_iff.mp hp with rfl | ⟨hne, hk⟩
    · rcases Finset.mem_insert.mp hg with heq | hg'
      · exact h.lt.ne (Prod.mk.inj heq).1
      · exact h.notMem_cells (D.ghost_subset_cells hg')
    · rcases Finset.mem_insert.mp hg with heq | hg'
      · exact hne heq
      · exact D.notMem_ghost_of_mem_kohnert hk hg'

/-- Kohnert component of `kKohnertMovePure`. -/
@[simp] theorem kKohnertMovePure_kohnert {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget D r r' c} :
    (kKohnertMovePure D r r' c h).kohnert = kohnertMove D.kohnert r r' c := by rfl

/-- Ghost component of `kKohnertMovePure`. -/
@[simp] theorem kKohnertMovePure_ghost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget D r r' c} : (kKohnertMovePure D r r' c h).ghost = D.ghost := by rfl

/-- A pure $K$-Kohnert move acts on `D.cells` as an ordinary `kohnertMove`. -/
theorem cells_kKohnertMovePure {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) :
    (kKohnertMovePure D r r' c h).cells = kohnertMove D.cells r r' c := by
  ext p
  simp only [DiagramPair.mem_cells_iff, kKohnertMovePure_kohnert, kKohnertMovePure_ghost,
    mem_kohnertMove_iff]
  exact ⟨fun hp ↦ hp.elim (fun h1 ↦ h1.elim Or.inl fun ⟨hne, hk⟩ ↦ Or.inr ⟨hne, Or.inl hk⟩)
    fun hg ↦ Or.inr ⟨fun heq ↦ h.notMem_ghost (heq ▸ hg), Or.inr hg⟩,
    fun hp ↦ hp.elim (Or.inl ∘ Or.inl) fun ⟨hne, hkg⟩ ↦
      hkg.elim (fun hk ↦ Or.inl (Or.inr ⟨hne, hk⟩)) Or.inr⟩

/-- Excess of `kKohnertMovePure`. -/
@[simp] theorem excess_kKohnertMovePure {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget D r r' c} : (kKohnertMovePure D r r' c h).excess = D.excess := by rfl

/-- Pure $K$-Kohnert move on a ghost-free diagram pair. -/
@[simp] theorem kKohnertMovePure_ofDiagram {K : Diagram n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget (DiagramPair.ofDiagram K) r r' c} :
    kKohnertMovePure (DiagramPair.ofDiagram K) r r' c h =
      DiagramPair.ofDiagram (kohnertMove K r r' c) := by exact DiagramPair.ext rfl rfl

/-- Kohnert component of `kKohnertMoveGhost`. -/
@[simp] theorem kKohnertMoveGhost_kohnert {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget D r r' c} :
    (kKohnertMoveGhost D r r' c h).kohnert = kohnertMove D.kohnert r r' c := by rfl

/-- Ghost component of `kKohnertMoveGhost`. -/
@[simp] theorem kKohnertMoveGhost_ghost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    {h : IsKKohnertTarget D r r' c} :
    (kKohnertMoveGhost D r r' c h).ghost = insert (r, c) D.ghost := by rfl

/-- A ghost $K$-Kohnert move keeps `(r, c)` occupied (as a ghost) and inserts `(r', c)` into
`D.cells`. -/
theorem cells_kKohnertMoveGhost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) :
    (kKohnertMoveGhost D r r' c h).cells = insert (r', c) D.cells := by
  ext p
  simp only [DiagramPair.mem_cells_iff, kKohnertMoveGhost_kohnert, kKohnertMoveGhost_ghost,
    mem_kohnertMove_iff, Finset.mem_insert]
  constructor
  · rintro ((rfl | ⟨_, hk⟩) | rfl | hg)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inl h.mem_kohnert)
    · exact Or.inr (Or.inr hg)
  · rintro (rfl | hk | hg)
    · exact Or.inl (Or.inl rfl)
    · exact if hp : p = (r, c) then Or.inr (Or.inl hp) else Or.inl (Or.inr ⟨hp, hk⟩)
    · exact Or.inr (Or.inr hg)

/-- A ghost $K$-Kohnert move increases excess by `1`. -/
@[simp] theorem excess_kKohnertMoveGhost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (h : IsKKohnertTarget D r r' c) :
    (kKohnertMoveGhost D r r' c h).excess = D.excess + 1 := by
  rw [DiagramPair.excess_def, kKohnertMoveGhost_ghost, Finset.card_insert_of_notMem h.notMem_ghost,
    DiagramPair.excess_def]

/-- Single Ross--Yong $K$-Kohnert step relation: `D'` is obtained from `D` by either a pure
$K$-Kohnert move or a ghost $K$-Kohnert move. -/
@[expose]
def KKohnertStep (D D' : DiagramPair n) : Prop :=
  ∃ (r r' : Fin n) (c : ℕ) (h : IsKKohnertTarget D r r' c),
    D' = kKohnertMovePure D r r' c h ∨ D' = kKohnertMoveGhost D r r' c h

/-- Defining equivalence for `KKohnertStep`. -/
theorem kKohnertStep_def (D D' : DiagramPair n) :
    KKohnertStep D D' ↔
      ∃ (r r' : Fin n) (c : ℕ) (h : IsKKohnertTarget D r r' c),
        D' = kKohnertMovePure D r r' c h ∨ D' = kKohnertMoveGhost D r r' c h := Iff.rfl

/-- Reflexive-transitive reachability under single $K$-Kohnert steps. -/
@[expose]
def KKohnertReach : DiagramPair n → DiagramPair n → Prop := Relation.ReflTransGen KKohnertStep

/-- Defining equivalence for `KKohnertReach`. -/
theorem kKohnertReach_def (D D' : DiagramPair n) :
    KKohnertReach D D' ↔ Relation.ReflTransGen KKohnertStep D D' := Iff.rfl

/-- Every diagram pair is $K$-Kohnert-reachable from itself. -/
theorem kKohnertReach_refl (D : DiagramPair n) : KKohnertReach D D := Relation.ReflTransGen.refl

/-- A single $K$-Kohnert step yields $K$-Kohnert reachability. -/
theorem KKohnertStep.kKohnertReach {D D' : DiagramPair n} (h : KKohnertStep D D') :
    KKohnertReach D D' := Relation.ReflTransGen.single h

/-- Transitivity of `KKohnertReach`. -/
theorem KKohnertReach.trans {D₁ D₂ D₃ : DiagramPair n}
    (h₁ : KKohnertReach D₁ D₂) (h₂ : KKohnertReach D₂ D₃) : KKohnertReach D₁ D₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every $K$-Kohnert step induces an ordinary Kohnert step on the underlying Kohnert diagrams. -/
theorem KKohnertStep.kohnertStep {D D' : DiagramPair n} (hstep : KKohnertStep D D') :
    KohnertStep D.kohnert D'.kohnert := by
  rcases hstep with ⟨r, r', c, h, rfl | rfl⟩ <;>
    exact kohnertStep_def _ _ |>.mpr ⟨r, r', c, h.isRightmostInRow_kohnert,
      h.isKohnertTarget_kohnert, rfl⟩

/-- $K$-Kohnert reachability induces ordinary Kohnert reachability on the underlying Kohnert
diagrams. -/
theorem KKohnertReach.kohnertReach {D D' : DiagramPair n} (hreach : KKohnertReach D D') :
    KohnertReach D.kohnert D'.kohnert := by
  induction hreach with
  | refl => exact kohnertReach_refl _
  | tail _ hstep ih => exact ih.trans hstep.kohnertStep.kohnertReach

/-- A single $K$-Kohnert step preserves any bounding box `Finset.univ ×ˢ Finset.range M` on
occupied cells. -/
theorem KKohnertStep.cells_subset {D D' : DiagramPair n} {M : ℕ}
    (hstep : KKohnertStep D D') (hD : D.cells ⊆ Finset.univ ×ˢ Finset.range M) :
    D'.cells ⊆ Finset.univ ×ˢ Finset.range M := by
  rcases hstep with ⟨r, r', c, h, rfl | rfl⟩
  · rw [cells_kKohnertMovePure h]
    intro p hp
    rcases mem_kohnertMove_iff.mp hp with rfl | ⟨_, hpD⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ r',
        (Finset.mem_product.mp (hD (D.kohnert_subset_cells h.mem_kohnert))).2⟩
    · exact hD hpD
  · rw [cells_kKohnertMoveGhost h]
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r',
      (Finset.mem_product.mp (hD (D.kohnert_subset_cells h.mem_kohnert))).2⟩, hD⟩

/-- $K$-Kohnert reachability preserves any bounding box `Finset.univ ×ˢ Finset.range M` on
occupied cells. -/
theorem KKohnertReach.cells_subset_box {D D' : DiagramPair n} {M : ℕ}
    (hreach : KKohnertReach D D') (hD : D.cells ⊆ Finset.univ ×ˢ Finset.range M) :
    D'.cells ⊆ Finset.univ ×ˢ Finset.range M := by
  induction hreach with
  | refl => exact hD
  | tail _ hstep ih => exact hstep.cells_subset ih

/-- Every single $K$-Kohnert step strictly decreases the sum of row indices of the Kohnert cells. -/
theorem KKohnertStep.rowSum_kohnert_lt {D D' : DiagramPair n} (hstep : KKohnertStep D D') :
    ∑ p ∈ D'.kohnert, p.1.val < ∑ p ∈ D.kohnert, p.1.val := hstep.kohnertStep.rowSum_lt

/-- $K$-Kohnert reachability weakly decreases the sum of row indices of the Kohnert cells. -/
theorem KKohnertReach.rowSum_kohnert_le {D D' : DiagramPair n} (hreach : KKohnertReach D D') :
    ∑ p ∈ D'.kohnert, p.1.val ≤ ∑ p ∈ D.kohnert, p.1.val := hreach.kohnertReach.rowSum_le

/-- Any nontrivial $K$-Kohnert reachability strictly decreases the sum of row indices of the
Kohnert cells. -/
theorem KKohnertReach.rowSum_kohnert_lt_of_ne {D D' : DiagramPair n}
    (hreach : KKohnertReach D D') (hne : D ≠ D') :
    ∑ p ∈ D'.kohnert, p.1.val < ∑ p ∈ D.kohnert, p.1.val := by
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, htail⟩
  · exact absurd rfl hne
  · exact lt_of_le_of_lt (KKohnertReach.rowSum_kohnert_le htail) hstep.rowSum_kohnert_lt

/-- The $K$-Kohnert reachability relation is antisymmetric. -/
theorem KKohnertReach.antisymm {D D' : DiagramPair n}
    (h₁ : KKohnertReach D D') (h₂ : KKohnertReach D' D) : D = D' := by
  by_contra hne
  exact Nat.lt_irrefl _ (lt_of_lt_of_le (h₁.rowSum_kohnert_lt_of_ne hne) h₂.rowSum_kohnert_le)

/-- Every ordinary Kohnert step lifts to a pure $K$-Kohnert step on ghost-free diagram pairs. -/
theorem KohnertStep.kKohnertStep_ofDiagram {K K' : Diagram n} (hstep : KohnertStep K K') :
    KKohnertStep (DiagramPair.ofDiagram K) (DiagramPair.ofDiagram K') := by
  rcases kohnertStep_def _ _ |>.mp hstep with ⟨r, r', c, hright, htgt, rfl⟩
  have h := isKKohnertTarget_ofDiagram_iff.mpr ⟨hright, htgt⟩
  exact ⟨r, r', c, h, Or.inl (kKohnertMovePure_ofDiagram (h := h)).symm⟩

/-- On ghost-free diagram pairs, $K$-Kohnert reachability is equivalent to ordinary Kohnert
reachability. -/
theorem kKohnertReach_ofDiagram_iff {K₀ K : Diagram n} :
    KKohnertReach (DiagramPair.ofDiagram K₀) (DiagramPair.ofDiagram K) ↔ KohnertReach K₀ K := by
  refine ⟨fun h ↦ h.kohnertReach, fun h ↦ ?_⟩
  induction h with
  | refl => exact kKohnertReach_refl _
  | tail _ hstep ih => exact ih.trans hstep.kKohnertStep_ofDiagram.kKohnertReach

end KKohnertMoves

/-! ### Computable K-Kohnert Diagrams and K-Kohnert Generating Polynomials -/

section KKohnertDiagrams

variable {n : ℕ}

private def kKohnertNext (D : DiagramPair n) : Finset (DiagramPair n) :=
  D.kohnert.biUnion fun p ↦
    Finset.univ.biUnion fun r' : Fin n ↦
      if h : IsKKohnertTarget D p.1 r' p.2 then
        {kKohnertMovePure D p.1 r' p.2 h, kKohnertMoveGhost D p.1 r' p.2 h}
      else ∅

private theorem mem_kKohnertNext_iff {D D' : DiagramPair n} :
    D' ∈ kKohnertNext D ↔ KKohnertStep D D' := by
  unfold kKohnertNext
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, c⟩, _, r', hmem⟩
    split_ifs at hmem with h
    · rw [Finset.mem_insert, Finset.mem_singleton] at hmem; exact ⟨r, r', c, h, hmem⟩
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨r, r', c, h, hD'⟩
    refine ⟨(r, c), h.mem_kohnert, r', ?_⟩
    dsimp only; split_ifs; rwa [Finset.mem_insert, Finset.mem_singleton]

private def kKohnertStepsWithin : ℕ → DiagramPair n → Finset (DiagramPair n)
  | 0, D₀ => {D₀}
  | k + 1, D₀ => (kKohnertStepsWithin k D₀).biUnion fun D ↦ insert D (kKohnertNext D)

private lemma self_mem_kKohnertStepsWithin (k : ℕ) (D₀ : DiagramPair n) :
    D₀ ∈ kKohnertStepsWithin k D₀ := by
  induction k with
  | zero => exact Finset.mem_singleton_self D₀
  | succ k ih => exact Finset.mem_biUnion.mpr ⟨D₀, ih, Finset.mem_insert_self _ _⟩

private lemma kKohnertReach_of_mem_kKohnertStepsWithin {k : ℕ} {D₀ D : DiagramPair n}
    (h : D ∈ kKohnertStepsWithin k D₀) : KKohnertReach D₀ D := by
  induction k generalizing D with
  | zero =>
    rw [kKohnertStepsWithin, Finset.mem_singleton] at h
    exact h ▸ kKohnertReach_refl D₀
  | succ k ih =>
    rcases Finset.mem_biUnion.mp h with ⟨E, hE, hDE⟩
    rcases Finset.mem_insert.mp hDE with rfl | hnext
    · exact ih hE
    · exact (ih hE).trans (mem_kKohnertNext_iff.mp hnext).kKohnertReach

private lemma mem_kKohnertStepsWithin_of_kKohnertReach {D₀ D : DiagramPair n}
    (hreach : KKohnertReach D₀ D) :
    ∀ fuel : ℕ, (∑ p ∈ D₀.kohnert, p.1.val) - (∑ p ∈ D.kohnert, p.1.val) ≤ fuel →
      D ∈ kKohnertStepsWithin fuel D₀ := by
  induction hreach with
  | refl => exact fun fuel _ ↦ self_mem_kKohnertStepsWithin fuel D₀
  | @tail E D hreachE hstep ih =>
    intro fuel hfuel
    have hle := KKohnertReach.rowSum_kohnert_le hreachE
    have hlt := hstep.rowSum_kohnert_lt
    cases fuel with
    | zero => omega
    | succ k =>
      exact Finset.mem_biUnion.mpr ⟨E, ih k (by omega),
        Finset.mem_insert_of_mem (mem_kKohnertNext_iff.mpr hstep)⟩

/-- The computable finite set $\mathrm{KKD}(\alpha)$ of all $K$-Kohnert diagrams of `α`, generated
from `keyDiagramPair α` within bounded row-sum fuel `∑ p ∈ skylineDiagram α, p.1.1`. -/
def kKohnertDiagrams (α : Fin n → ℕ) : Finset (DiagramPair n) :=
  kKohnertStepsWithin (∑ p ∈ skylineDiagram α, p.1.val) (keyDiagramPair α)

/-- A diagram pair belongs to `kKohnertDiagrams α` if and only if it is $K$-Kohnert-reachable from
`keyDiagramPair α`. -/
@[simp] theorem mem_kKohnertDiagrams_iff {α : Fin n → ℕ} {D : DiagramPair n} :
    D ∈ kKohnertDiagrams α ↔ KKohnertReach (keyDiagramPair α) D :=
  ⟨kKohnertReach_of_mem_kKohnertStepsWithin,
    fun hreach ↦ mem_kKohnertStepsWithin_of_kKohnertReach hreach _ (Nat.sub_le _ _)⟩

/-- The key diagram pair `keyDiagramPair α` belongs to `kKohnertDiagrams α`. -/
theorem keyDiagramPair_mem_kKohnertDiagrams (α : Fin n → ℕ) :
    keyDiagramPair α ∈ kKohnertDiagrams α := mem_kKohnertDiagrams_iff.mpr (kKohnertReach_refl _)

/-- `kKohnertDiagrams α` is always nonempty. -/
theorem kKohnertDiagrams_nonempty (α : Fin n → ℕ) : (kKohnertDiagrams α).Nonempty :=
  ⟨keyDiagramPair α, keyDiagramPair_mem_kKohnertDiagrams α⟩

/-- `kKohnertDiagrams α` is closed under single $K$-Kohnert steps. -/
theorem mem_kKohnertDiagrams_of_kKohnertStep {α : Fin n → ℕ} {D D' : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) (hstep : KKohnertStep D D') : D' ∈ kKohnertDiagrams α :=
  mem_kKohnertDiagrams_iff.mpr ((mem_kKohnertDiagrams_iff.mp hD).trans hstep.kKohnertReach)

/-- When `α` is weakly decreasing (antitone), `keyDiagramPair α` is its sole $K$-Kohnert
diagram. -/
theorem kKohnertDiagrams_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    kKohnertDiagrams α = {keyDiagramPair α} := by
  ext D
  simp only [mem_kKohnertDiagrams_iff, Finset.mem_singleton]
  refine ⟨fun hreach ↦ ?_, fun h ↦ h ▸ kKohnertReach_refl _⟩
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨E, hstep, _⟩
  · rfl
  · exact absurd hstep.kohnertStep (not_kohnertStep_skylineDiagram_of_antitone hα E.kohnert)

/-- For every $K$-Kohnert diagram `D ∈ kKohnertDiagrams α`, its underlying Kohnert diagram
`D.kohnert` belongs to `kohnertDiagrams α`. -/
theorem kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) : D.kohnert ∈ kohnertDiagrams α :=
  mem_kohnertDiagrams_iff.mpr (mem_kKohnertDiagrams_iff.mp hD).kohnertReach

/-- A ghost-free diagram pair `DiagramPair.ofDiagram K` belongs to `kKohnertDiagrams α` if and only
if `K` belongs to `kohnertDiagrams α`. -/
theorem ofDiagram_mem_kKohnertDiagrams_iff {α : Fin n → ℕ} {K : Diagram n} :
    DiagramPair.ofDiagram K ∈ kKohnertDiagrams α ↔ K ∈ kohnertDiagrams α := by
  rw [mem_kKohnertDiagrams_iff, keyDiagramPair_def, kKohnertReach_ofDiagram_iff,
    mem_kohnertDiagrams_iff]

/-- Every $K$-Kohnert diagram of `α` has exactly `∑ r, α r` Kohnert cells. -/
theorem card_kohnert_of_mem_kKohnertDiagrams {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) : D.kohnert.card = ∑ r, α r := by
  have hk := mem_kohnertDiagrams_iff.mp (kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD)
  rw [hk.card_eq, card_skylineDiagram]

/-- For every $K$-Kohnert diagram `D ∈ kKohnertDiagrams α`, the sum of its row weights equals
`(∑ r, α r) + D.excess`. -/
theorem sum_weight_of_mem_kKohnertDiagrams {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) : ∑ r, D.weight r = (∑ r, α r) + D.excess := by
  rw [D.sum_weight, card_kohnert_of_mem_kKohnertDiagrams hD, DiagramPair.excess_def]

/-- Every ghost cell `(r, c) ∈ D.ghost` of a $K$-Kohnert diagram `D ∈ kKohnertDiagrams α` lies
strictly above row `0` (`0 < r.1`), since ghost cells are only created by downward moves from row
`r` to some `r' < r`. -/
theorem row_pos_of_mem_ghost_of_mem_kKohnertDiagrams {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) {p : Fin n × ℕ} (hp : p ∈ D.ghost) : 0 < p.1.val := by
  have hreach := mem_kKohnertDiagrams_iff.mp hD
  clear hD
  induction hreach with
  | refl => simp at hp
  | tail _ hstep ih =>
    rcases hstep with ⟨r, r', c, htgt, rfl | rfl⟩
    · rw [kKohnertMovePure_ghost] at hp
      exact ih hp
    · rw [kKohnertMoveGhost_ghost] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Nat.lt_of_le_of_lt (Nat.zero_le r'.val) htgt.lt
      · exact ih hp'

/-- The $\beta$-weighted $K$-Kohnert generating polynomial
$\sum_{D \in \mathrm{KKD}(\alpha)} \beta^{\mathrm{ex}(D)} x^{\mathrm{wt}(D)}$ in
`MvPolynomial (Fin n) R`. -/
@[expose]
noncomputable def kKohnertPolynomial (R : Type*) [CommSemiring R] (β : R) (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ D ∈ kKohnertDiagrams α, MvPolynomial.C (β ^ D.excess) * compMonomial R D.weight

/-- Defining equation for `kKohnertPolynomial`. -/
theorem kKohnertPolynomial_def (R : Type*) [CommSemiring R] (β : R) (α : Fin n → ℕ) :
    kKohnertPolynomial R β α =
      ∑ D ∈ kKohnertDiagrams α, MvPolynomial.C (β ^ D.excess) * compMonomial R D.weight := rfl

/-- Scalar-ring homomorphisms preserve $K$-Kohnert polynomials. -/
@[simp] theorem map_kKohnertPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (β : R) (α : Fin n → ℕ) :
    MvPolynomial.map f (kKohnertPolynomial R β α) = kKohnertPolynomial S (f β) α := by
  simp only [kKohnertPolynomial_def, map_sum, map_mul, MvPolynomial.map_C, map_pow,
    map_compMonomial]

/-- For an antitone weak composition `α`, `kKohnertPolynomial R β α` is the single monomial
`compMonomial R α`. -/
theorem kKohnertPolynomial_of_antitone (R : Type*) [CommSemiring R] (β : R) {α : Fin n → ℕ}
    (hα : Antitone α) : kKohnertPolynomial R β α = compMonomial R α := by
  rw [kKohnertPolynomial_def, kKohnertDiagrams_of_antitone hα, Finset.sum_singleton,
    excess_keyDiagramPair, pow_zero, map_one, one_mul, weight_keyDiagramPair]

/-- Specializing `β = 0` in `kKohnertPolynomial R β α` recovers the ordinary Kohnert polynomial
`kohnertPolynomial R α`. -/
@[simp] theorem kKohnertPolynomial_zero (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    kKohnertPolynomial R 0 α = kohnertPolynomial R α := by
  rw [kKohnertPolynomial_def, kohnertPolynomial_def]
  have hsum :
      (∑ D ∈ kKohnertDiagrams α, MvPolynomial.C ((0 : R) ^ D.excess) * compMonomial R D.weight) =
        ∑ D ∈ (kKohnertDiagrams α).filter (fun D ↦ D.excess = 0), compMonomial R D.weight := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases hex : D.excess = 0 <;> simp [hex, zero_pow]
  have hfilter :
      (kKohnertDiagrams α).filter (fun D ↦ D.excess = 0) =
        (kohnertDiagrams α).image DiagramPair.ofDiagram := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨hD, hex⟩ ↦ ⟨D.kohnert, kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD,
      (excess_eq_zero_iff.mp hex).symm⟩,
      fun ⟨K, hK, hEq⟩ ↦ hEq ▸ ⟨ofDiagram_mem_kKohnertDiagrams_iff.mpr hK, excess_ofDiagram K⟩⟩
  rw [hsum, hfilter, Finset.sum_image (fun _ _ _ _ h ↦ DiagramPair.ofDiagram_injective h)]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [weight_ofDiagram]

end KKohnertDiagrams

/-! ### Column-0 Peeling Decomposition -/

section ColumnZeroPeeling

variable {n : ℕ}

/-- Remove column `0` of a diagram `D` and shift all cells `(r, c + 1)` left by one column to
`(r, c)`. -/
@[expose]
def shiftDiagramLeft (D : Diagram n) : Diagram n :=
  (D.filter fun p ↦ 0 < p.2).image (fun p ↦ (p.1, p.2 - 1))

/-- Defining equation for `shiftDiagramLeft`. -/
theorem shiftDiagramLeft_def (D : Diagram n) :
    shiftDiagramLeft D = (D.filter fun p ↦ 0 < p.2).image (fun p ↦ (p.1, p.2 - 1)) := rfl

/-- Membership in `shiftDiagramLeft D` shifts the column index by `+ 1`. -/
@[simp, grind =] theorem mem_shiftDiagramLeft_iff {D : Diagram n} {r : Fin n} {c : ℕ} :
    (r, c) ∈ shiftDiagramLeft D ↔ (r, c + 1) ∈ D := by
  simp only [shiftDiagramLeft_def, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r₀, c₀⟩, ⟨hmem, hpos⟩, rfl, rfl⟩
    have hc : c₀ - 1 + 1 = c₀ := by omega
    rwa [hc]
  · exact fun hmem ↦ ⟨(r, c + 1), ⟨hmem, Nat.succ_pos c⟩, rfl, rfl⟩

/-- Column `c` of `shiftDiagramLeft D` coincides with column `c + 1` of `D`. -/
@[simp] theorem diagramColSet_shiftDiagramLeft (D : Diagram n) (c : ℕ) :
    diagramColSet (shiftDiagramLeft D) c = diagramColSet D (c + 1) := by ext r; simp

/-- Prepend a column-`0` row set `K₁` to a diagram `d` shifted right by one column. -/
@[expose]
def consDiagramColZero (K₁ : Finset (Fin n)) (d : Diagram n) : Diagram n :=
  K₁.image (fun r ↦ (r, 0)) ∪ d.image (fun p ↦ (p.1, p.2 + 1))

/-- Defining equation for `consDiagramColZero`. -/
theorem consDiagramColZero_def (K₁ : Finset (Fin n)) (d : Diagram n) :
    consDiagramColZero K₁ d = K₁.image (fun r ↦ (r, 0)) ∪ d.image (fun p ↦ (p.1, p.2 + 1)) := rfl

/-- Column-`0` membership in `consDiagramColZero K₁ d`. -/
@[simp, grind =] theorem mem_consDiagramColZero_zero {K₁ : Finset (Fin n)} {d : Diagram n}
    {r : Fin n} : (r, 0) ∈ consDiagramColZero K₁ d ↔ r ∈ K₁ := by simp [consDiagramColZero_def]

/-- Shifted-column membership in `consDiagramColZero K₁ d`. -/
@[simp, grind =] theorem mem_consDiagramColZero_succ {K₁ : Finset (Fin n)} {d : Diagram n}
    {r : Fin n} {c : ℕ} : (r, c + 1) ∈ consDiagramColZero K₁ d ↔ (r, c) ∈ d := by
  simp only [consDiagramColZero_def, Finset.mem_union, Finset.mem_image, Prod.mk.injEq,
    Nat.add_right_cancel_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, _, _, h0⟩ ↦ by omega) fun ⟨⟨_, _⟩, hmem, rfl, rfl⟩ ↦ hmem,
    fun hmem ↦ Or.inr ⟨(r, c), hmem, rfl, rfl⟩⟩

/-- General cell membership characterization for `consDiagramColZero K₁ d`. -/
theorem mem_consDiagramColZero_iff {K₁ : Finset (Fin n)} {d : Diagram n} {r : Fin n} {c : ℕ} :
    (r, c) ∈ consDiagramColZero K₁ d ↔
      (c = 0 ∧ r ∈ K₁) ∨ ∃ c' : ℕ, c = c' + 1 ∧ (r, c') ∈ d := by cases c <;> simp

/-- Column `0` of `consDiagramColZero K₁ d` recovers `K₁`. -/
@[simp] theorem diagramColSet_consDiagramColZero_zero (K₁ : Finset (Fin n)) (d : Diagram n) :
    diagramColSet (consDiagramColZero K₁ d) 0 = K₁ := by ext r; simp

/-- Column `c + 1` of `consDiagramColZero K₁ d` recovers column `c` of `d`. -/
@[simp] theorem diagramColSet_consDiagramColZero_succ (K₁ : Finset (Fin n)) (d : Diagram n)
    (c : ℕ) : diagramColSet (consDiagramColZero K₁ d) (c + 1) = diagramColSet d c := by ext r; simp

/-- Shifting `consDiagramColZero K₁ d` left recovers `d`. -/
@[simp] theorem shiftDiagramLeft_consDiagramColZero (K₁ : Finset (Fin n)) (d : Diagram n) :
    shiftDiagramLeft (consDiagramColZero K₁ d) = d := by ext ⟨r, c⟩; simp

/-- Reconstructing a diagram from its column `0` and left shift recovers the diagram. -/
@[simp] theorem consDiagramColZero_diagramColSet_shiftDiagramLeft (D : Diagram n) :
    consDiagramColZero (diagramColSet D 0) (shiftDiagramLeft D) = D := by
  ext ⟨r, c⟩; cases c <;> simp

/-- `consDiagramColZero` preserves union in both arguments. -/
theorem consDiagramColZero_union (K₁ G₁ : Finset (Fin n)) (d₁ d₂ : Diagram n) :
    consDiagramColZero (K₁ ∪ G₁) (d₁ ∪ d₂) =
      consDiagramColZero K₁ d₁ ∪ consDiagramColZero G₁ d₂ := by ext ⟨r, c⟩; cases c <;> simp

/-- Disjointness of `shiftDiagramLeft` images of disjoint diagrams. -/
theorem disjoint_shiftDiagramLeft {D₁ D₂ : Diagram n} (h : Disjoint D₁ D₂) :
    Disjoint (shiftDiagramLeft D₁) (shiftDiagramLeft D₂) :=
  Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦
    Finset.disjoint_left.mp h (mem_shiftDiagramLeft_iff.mp h₁) (mem_shiftDiagramLeft_iff.mp h₂)

/-- Two `consDiagramColZero` diagrams are disjoint iff both their column-`0` sets and their
shifted tails are disjoint. -/
@[simp] theorem disjoint_consDiagramColZero_iff {K₁ G₁ : Finset (Fin n)} {d₁ d₂ : Diagram n} :
    Disjoint (consDiagramColZero K₁ d₁) (consDiagramColZero G₁ d₂) ↔
      Disjoint K₁ G₁ ∧ Disjoint d₁ d₂ := by
  simp only [Finset.disjoint_left]
  refine ⟨fun h ↦ ⟨fun r hrK hrG ↦ h (mem_consDiagramColZero_zero.mpr hrK)
    (mem_consDiagramColZero_zero.mpr hrG),
    fun ⟨r, c⟩ hd₁ hd₂ ↦ h (mem_consDiagramColZero_succ.mpr hd₁)
      (mem_consDiagramColZero_succ.mpr hd₂)⟩, fun ⟨hKG, hd⟩ ⟨r, c⟩ h₁ h₂ ↦ ?_⟩
  cases c with
  | zero => exact hKG (mem_consDiagramColZero_zero.mp h₁) (mem_consDiagramColZero_zero.mp h₂)
  | succ c => exact hd (mem_consDiagramColZero_succ.mp h₁) (mem_consDiagramColZero_succ.mp h₂)

/-- The cardinality of `consDiagramColZero K₁ d` equals `K₁.card + d.card`. -/
@[simp] theorem card_consDiagramColZero (K₁ : Finset (Fin n)) (d : Diagram n) :
    (consDiagramColZero K₁ d).card = K₁.card + d.card := by
  rw [consDiagramColZero_def]
  have hdisj : Disjoint (K₁.image fun r ↦ (r, 0)) (d.image fun p ↦ (p.1, p.2 + 1)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨_, _⟩, _, heq⟩
      have := (Prod.mk.inj heq).2; omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2))]

/-- Pointwise row-weight formula for `consDiagramColZero K₁ d`. -/
theorem diagramRowWeight_consDiagramColZero_apply (K₁ : Finset (Fin n)) (d : Diagram n)
    (r : Fin n) :
    diagramRowWeight (consDiagramColZero K₁ d) r =
      (if r ∈ K₁ then 1 else 0) + diagramRowWeight d r := by
  rw [← card_diagramRowSet, ← card_diagramRowSet]
  by_cases hr : r ∈ K₁
  · have hset : diagramRowSet (consDiagramColZero K₁ d) r =
        insert 0 ((diagramRowSet d r).image (· + 1)) := by ext c; cases c <;> simp [hr]
    rw [hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]
    simp [hr, Nat.add_comm]
  · have hset : diagramRowSet (consDiagramColZero K₁ d) r =
        (diagramRowSet d r).image (· + 1) := by ext c; cases c <;> simp [hr]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]
    simp [hr]

/-- Removing column `0` from `skylineDiagram α` and shifting left yields the skyline diagram of
`fun r ↦ α r - 1`. -/
@[simp] theorem shiftDiagramLeft_skylineDiagram (α : Fin n → ℕ) :
    shiftDiagramLeft (skylineDiagram α) = skylineDiagram (fun r ↦ α r - 1) := by
  ext ⟨r, c⟩; simp only [mem_shiftDiagramLeft_iff, mem_skylineDiagram_iff]; omega

/-- Column `0` of `skylineDiagram α` consists of the support `{r | 0 < α r}`. -/
@[simp] theorem diagramColSet_skylineDiagram_zero (α : Fin n → ℕ) :
    diagramColSet (skylineDiagram α) 0 = Finset.univ.filter (fun r ↦ 0 < α r) := by
  ext r; simp [mem_diagramColSet_iff]

/-- The set $K_1 = \{r \mid (r, 0) \in D.\mathrm{kohnert}\}$ of column-`0` Kohnert row indices. -/
@[expose]
def DiagramPair.colZeroKohnert (D : DiagramPair n) : Finset (Fin n) := diagramColSet D.kohnert 0

/-- Defining equation for `DiagramPair.colZeroKohnert`. -/
theorem DiagramPair.colZeroKohnert_def (D : DiagramPair n) :
    D.colZeroKohnert = diagramColSet D.kohnert 0 := rfl

/-- Membership in `D.colZeroKohnert` is membership of `(r, 0)` in `D.kohnert`. -/
@[simp, grind =] theorem mem_colZeroKohnert_iff {D : DiagramPair n} {r : Fin n} :
    r ∈ D.colZeroKohnert ↔ (r, 0) ∈ D.kohnert := mem_diagramColSet_iff

/-- The set $G_1 = \{r \mid (r, 0) \in D.\mathrm{ghost}\}$ of ghost row indices in column `0`. -/
@[expose]
def DiagramPair.colZeroGhost (D : DiagramPair n) : Finset (Fin n) := diagramColSet D.ghost 0

/-- Defining equation for `DiagramPair.colZeroGhost`. -/
theorem DiagramPair.colZeroGhost_def (D : DiagramPair n) :
    D.colZeroGhost = diagramColSet D.ghost 0 := rfl

/-- Membership in `D.colZeroGhost` is membership of `(r, 0)` in `D.ghost`. -/
@[simp, grind =] theorem mem_colZeroGhost_iff {D : DiagramPair n} {r : Fin n} :
    r ∈ D.colZeroGhost ↔ (r, 0) ∈ D.ghost := mem_diagramColSet_iff

/-- The column-`0` Kohnert and ghost row sets of a diagram pair are disjoint. -/
theorem DiagramPair.disjoint_colZero (D : DiagramPair n) :
    Disjoint D.colZeroKohnert D.colZeroGhost :=
  Finset.disjoint_left.mpr fun _ hk hg ↦
    D.notMem_ghost_of_mem_kohnert (mem_colZeroKohnert_iff.mp hk) (mem_colZeroGhost_iff.mp hg)

/-- Remove column `0` from both components of a diagram pair `D` and shift all remaining columns
left by `1`. -/
@[expose]
def DiagramPair.shiftLeft (D : DiagramPair n) : DiagramPair n :=
  ⟨shiftDiagramLeft D.kohnert, shiftDiagramLeft D.ghost, disjoint_shiftDiagramLeft D.disjoint⟩

/-- Kohnert component of `D.shiftLeft`. -/
@[simp] theorem shiftLeft_kohnert (D : DiagramPair n) :
    D.shiftLeft.kohnert = shiftDiagramLeft D.kohnert := rfl

/-- Ghost component of `D.shiftLeft`. -/
@[simp] theorem shiftLeft_ghost (D : DiagramPair n) :
    D.shiftLeft.ghost = shiftDiagramLeft D.ghost := rfl

/-- Occupied cells of `D.shiftLeft`. -/
@[simp] theorem cells_shiftLeft (D : DiagramPair n) :
    D.shiftLeft.cells = shiftDiagramLeft D.cells := by ext ⟨r, c⟩; simp

/-- Reconstruct a diagram pair from disjoint column-`0` Kohnert and ghost sets `K₁`, `G₁` and a
shifted tail diagram pair `d`. -/
@[expose]
def DiagramPair.consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) : DiagramPair n :=
  ⟨consDiagramColZero K₁ d.kohnert, consDiagramColZero G₁ d.ghost,
    disjoint_consDiagramColZero_iff.mpr ⟨hdisj, d.disjoint⟩⟩

/-- Kohnert component of `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem consColZero_kohnert (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).kohnert = consDiagramColZero K₁ d.kohnert := rfl

/-- Ghost component of `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem consColZero_ghost (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).ghost = consDiagramColZero G₁ d.ghost := rfl

/-- The occupied cells of `DiagramPair.consColZero K₁ G₁ hdisj d` equal
`consDiagramColZero (K₁ ∪ G₁) d.cells`. -/
theorem cells_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁) (d : DiagramPair n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).cells = consDiagramColZero (K₁ ∪ G₁) d.cells := by
  rw [DiagramPair.cells_def, consColZero_kohnert, consColZero_ghost, ← consDiagramColZero_union,
    DiagramPair.cells_def]

/-- Column-`0` Kohnert set of `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem colZeroKohnert_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) : (DiagramPair.consColZero K₁ G₁ hdisj d).colZeroKohnert = K₁ := by
  rw [DiagramPair.colZeroKohnert_def, consColZero_kohnert, diagramColSet_consDiagramColZero_zero]

/-- Column-`0` ghost set of `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem colZeroGhost_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) : (DiagramPair.consColZero K₁ G₁ hdisj d).colZeroGhost = G₁ := by
  rw [DiagramPair.colZeroGhost_def, consColZero_ghost, diagramColSet_consDiagramColZero_zero]

/-- Left shift of `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem shiftLeft_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) : (DiagramPair.consColZero K₁ G₁ hdisj d).shiftLeft = d :=
  DiagramPair.ext (shiftDiagramLeft_consDiagramColZero K₁ d.kohnert)
    (shiftDiagramLeft_consDiagramColZero G₁ d.ghost)

/-- Reconstructing `D` from `(D.colZeroKohnert, D.colZeroGhost, D.shiftLeft)` yields `D`. -/
@[simp] theorem consColZero_shiftLeft (D : DiagramPair n) :
    DiagramPair.consColZero D.colZeroKohnert D.colZeroGhost D.disjoint_colZero D.shiftLeft = D :=
  DiagramPair.ext (consDiagramColZero_diagramColSet_shiftDiagramLeft D.kohnert)
    (consDiagramColZero_diagramColSet_shiftDiagramLeft D.ghost)

/-- Pointwise row-weight decomposition for `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
theorem weight_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) (r : Fin n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).weight r =
      (if r ∈ K₁ ∪ G₁ then 1 else 0) + d.weight r := by
  rw [DiagramPair.weight_def, ← DiagramPair.cells_def, cells_consColZero,
    diagramRowWeight_consDiagramColZero_apply, DiagramPair.cells_def, ← DiagramPair.weight_def]

/-- Additive indicator form of `weight_consColZero`. -/
theorem weight_consColZero_eq_add_ite (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) (r : Fin n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).weight r =
      (if r ∈ K₁ then 1 else 0) + (if r ∈ G₁ then 1 else 0) + d.weight r := by
  rw [weight_consColZero]
  by_cases hK : r ∈ K₁
  · simp [hK, Finset.disjoint_left.mp hdisj hK]
  · simp [hK]

/-- Excess decomposition for `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
@[simp] theorem excess_consColZero (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) :
    (DiagramPair.consColZero K₁ G₁ hdisj d).excess = G₁.card + d.excess := by
  rw [DiagramPair.excess_def, consColZero_ghost, card_consDiagramColZero, DiagramPair.excess_def]

/-- Column-`0` Kohnert set of `keyDiagramPair α`. -/
@[simp] theorem colZeroKohnert_keyDiagramPair (α : Fin n → ℕ) :
    (keyDiagramPair α).colZeroKohnert = Finset.univ.filter (fun r ↦ 0 < α r) := by
  rw [DiagramPair.colZeroKohnert_def, keyDiagramPair_kohnert, diagramColSet_skylineDiagram_zero]

/-- Column-`0` ghost set of `keyDiagramPair α`. -/
@[simp] theorem colZeroGhost_keyDiagramPair (α : Fin n → ℕ) :
    (keyDiagramPair α).colZeroGhost = ∅ := by ext r; simp [DiagramPair.colZeroGhost_def]

/-- Left shift of `keyDiagramPair α`. -/
@[simp] theorem shiftLeft_keyDiagramPair (α : Fin n → ℕ) :
    (keyDiagramPair α).shiftLeft = keyDiagramPair (fun r ↦ α r - 1) :=
  DiagramPair.ext (by simp) (by ext ⟨r, c⟩; simp)

/-- A $K$-Kohnert target in column `c + 1` of `D` is equivalent to a $K$-Kohnert target in column
`c` of `D.shiftLeft`. -/
theorem isKKohnertTarget_succ_iff {D : DiagramPair n} {r r' : Fin n} {c : ℕ} :
    IsKKohnertTarget D r r' (c + 1) ↔ IsKKohnertTarget D.shiftLeft r r' c := by
  simp only [isKKohnertTarget_def, isRightmostInRow_def, cells_shiftLeft, mem_shiftDiagramLeft_iff,
    shiftLeft_kohnert]
  refine ⟨fun ⟨⟨hmem, hmax⟩, hk, hlt, hnot, hbet⟩ ↦ ⟨⟨hmem, fun c' hc' ↦ ?_⟩, hk, hlt, hnot, hbet⟩,
    fun ⟨⟨hmem, hmax⟩, hk, hlt, hnot, hbet⟩ ↦ ⟨⟨hmem, fun c' hc' ↦ ?_⟩, hk, hlt, hnot, hbet⟩⟩
  · exact Nat.le_of_succ_le_succ (hmax (c' + 1) hc')
  · cases c' with
    | zero => exact Nat.zero_le _
    | succ c' => exact Nat.succ_le_succ (hmax c' hc')

/-- Characterization of a $K$-Kohnert target in column `0` via `(colZeroKohnert, colZeroGhost,
shiftLeft)`. -/
theorem isKKohnertTarget_zero_iff {D : DiagramPair n} {r r' : Fin n} :
    IsKKohnertTarget D r r' 0 ↔
      (∀ c : ℕ, (r, c) ∉ D.shiftLeft.cells) ∧ r ∈ D.colZeroKohnert ∧ r' < r ∧
        r' ∉ D.colZeroKohnert ∧ r' ∉ D.colZeroGhost ∧
        ∀ s : Fin n, r' < s → s < r → s ∈ D.colZeroKohnert := by
  rw [isKKohnertTarget_def, isRightmostInRow_def]
  simp only [mem_colZeroKohnert_iff, mem_colZeroGhost_iff]
  constructor
  · rintro ⟨⟨_, hmax⟩, hk, hlt, hnot, hbet⟩
    refine ⟨fun c hc ↦ ?_, hk, hlt, fun h ↦ hnot (D.kohnert_subset_cells h),
      fun h ↦ hnot (D.ghost_subset_cells h), hbet⟩
    rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hc
    have := hmax (c + 1) hc; omega
  · rintro ⟨hempty, hk, hlt, hnk, hng, hbet⟩
    have hnot : (r', 0) ∉ D.cells := by
      rw [DiagramPair.mem_cells_iff]; rintro (h | h) <;> contradiction
    refine ⟨⟨D.kohnert_subset_cells hk, fun c' hc' ↦ ?_⟩, hk, hlt, hnot, hbet⟩
    cases c' with
    | zero => exact le_rfl
    | succ c' =>
      rw [← mem_shiftDiagramLeft_iff, ← cells_shiftLeft] at hc'
      exact absurd hc' (hempty c')

/-- Every $K$-Kohnert step on `d` lifts to a $K$-Kohnert step in column `c + 1` on
`DiagramPair.consColZero K₁ G₁ hdisj d`. -/
theorem KKohnertStep.consColZero {K₁ G₁ : Finset (Fin n)} (hdisj : Disjoint K₁ G₁)
    {d d' : DiagramPair n} (hstep : KKohnertStep d d') :
    KKohnertStep (DiagramPair.consColZero K₁ G₁ hdisj d)
      (DiagramPair.consColZero K₁ G₁ hdisj d') := by
  rcases hstep with ⟨r, r', c, h, rfl | rfl⟩
  · have h' : IsKKohnertTarget (DiagramPair.consColZero K₁ G₁ hdisj d) r r' (c + 1) := by
      rwa [isKKohnertTarget_succ_iff, shiftLeft_consColZero]
    refine ⟨r, r', c + 1, h', Or.inl (DiagramPair.ext ?_ rfl)⟩
    ext ⟨s, m⟩; cases m <;> simp [mem_kohnertMove_iff]
  · have h' : IsKKohnertTarget (DiagramPair.consColZero K₁ G₁ hdisj d) r r' (c + 1) := by
      rwa [isKKohnertTarget_succ_iff, shiftLeft_consColZero]
    refine ⟨r, r', c + 1, h', Or.inr (DiagramPair.ext ?_ ?_)⟩
    · ext ⟨s, m⟩; cases m <;> simp [mem_kohnertMove_iff]
    · ext ⟨s, m⟩; cases m <;> simp

/-- $K$-Kohnert reachability on `d` lifts to `DiagramPair.consColZero K₁ G₁ hdisj d`. -/
theorem KKohnertReach.consColZero {K₁ G₁ : Finset (Fin n)} (hdisj : Disjoint K₁ G₁)
    {d d' : DiagramPair n} (hreach : KKohnertReach d d') :
    KKohnertReach (DiagramPair.consColZero K₁ G₁ hdisj d)
      (DiagramPair.consColZero K₁ G₁ hdisj d') := by
  induction hreach with
  | refl => exact kKohnertReach_refl _
  | tail _ hstep ih => exact ih.trans (hstep.consColZero hdisj).kKohnertReach

end ColumnZeroPeeling

/-! ### Concrete Enumeration -/

section Examples

/-- The weak composition `![0, 2, 1]` has `11` $K$-Kohnert diagrams (`5` ordinary Kohnert diagrams
and `6` diagram pairs with at least one ghost cell). -/
theorem card_kKohnertDiagrams_finThree_zero_two_one :
    (kKohnertDiagrams ![0, 2, 1]).card = 11 := by
  decide

end Examples

end KeyPolynomial
