module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Neighborhood
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic

/-!
# Binary Nullspace Matrices and Even Dominating Sets in Grid Graphs

Foundational theory of even dominating sets in finite simple graphs and binary nullspace matrices
over $\mathbb{F}_2$, bridging closed rectangular neighborhood sums, the closed neighborhood matrix
of `Combinatorics.Grid.rectGridGraph`, second-order tridiagonal row recurrences governed by
`Polynomial.fibonacciPoly`, and rectangular reflection tilings.

## Main declarations

- **Even dominating sets**: `PaperLib.SimpleGraph.IsEvenDominatingSet`,
  `PaperLib.SimpleGraph.isEvenDominatingSet_def`, `PaperLib.SimpleGraph.isEvenDominatingSet_iff`,
  `PaperLib.SimpleGraph.isEvenDominatingSet_empty`,
  `PaperLib.SimpleGraph.instDecidableIsEvenDominatingSet`,
  `PaperLib.SimpleGraph.isEvenDominatingSet_bot_iff`,
  `PaperLib.SimpleGraph.neighborhoodMatrix_mulVec_indicator_eq_zero_iff`.
- **Nullspace matrices and grid bridges**: `PaperLib.Combinatorics.LightsOut.closedRectSum`,
  `PaperLib.Combinatorics.LightsOut.closedRectSum_def`,
  `PaperLib.Combinatorics.LightsOut.closedRectSum_transpose`,
  `PaperLib.Combinatorics.LightsOut.closedRectSum_eq_sum_closedNeighborFinset`,
  `PaperLib.Combinatorics.LightsOut.closedRectSum_eq_neighborhoodMatrix_mulVec`,
  `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_def`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_iff`,
  `PaperLib.Combinatorics.LightsOut.instDecidableIsNullspaceMatrix`,
  `PaperLib.Combinatorics.LightsOut.pos_of_isNullspaceMatrix`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_transpose_iff`,
  `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix.transpose`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_iff_isEvenDominatingSet_rectGridGraph`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero`,
  `PaperLib.Combinatorics.LightsOut.ExistsNullspaceMatrix`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_def`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_comm`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_exists_isEvenDominatingSet`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_one_one`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_two_two`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_three_three`.
- **Row recurrences and Fibonacci polynomials**: `PaperLib.Combinatorics.LightsOut.tridiagOne`,
  `PaperLib.Combinatorics.LightsOut.tridiagOne_def`,
  `PaperLib.Combinatorics.LightsOut.tridiagOne_apply`, `PaperLib.Combinatorics.LightsOut.rowSeq`,
  `PaperLib.Combinatorics.LightsOut.rowSeq_zero`, `PaperLib.Combinatorics.LightsOut.rowSeq_one`,
  `PaperLib.Combinatorics.LightsOut.rowSeq_add_two`,
  `PaperLib.Combinatorics.LightsOut.rowSeq_zero_vec`,
  `PaperLib.Combinatorics.LightsOut.rowSeq_eq_eval_fibonacciPoly`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_exists_nonzero_rowSeq_eq_zero`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_exists_nonzero_aeval_fibonacciPoly`.
- **Rectangular reflection tiling and small grid witnesses**:
  `PaperLib.Combinatorics.LightsOut.reflectIdx`,
  `PaperLib.Combinatorics.LightsOut.reflectIdx_def`,
  `PaperLib.Combinatorics.LightsOut.reflectIdx_even`,
  `PaperLib.Combinatorics.LightsOut.reflectIdx_odd`,
  `PaperLib.Combinatorics.LightsOut.reflectIdx_lt`,
  `PaperLib.Combinatorics.LightsOut.reflectTile`,
  `PaperLib.Combinatorics.LightsOut.reflectTile_def`,
  `PaperLib.Combinatorics.LightsOut.reflectTile_apply`,
  `PaperLib.Combinatorics.LightsOut.reflectTile_zero_row`,
  `PaperLib.Combinatorics.LightsOut.reflectTile_zero_col`,
  `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix.reflectTile`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_mul_of_existsNullspaceMatrix`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo_def`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo_apply`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_gridNullspaceOneTwo`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_one_two`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_one`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour_def`,
  `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour_apply`,
  `PaperLib.Combinatorics.LightsOut.isNullspaceMatrix_gridNullspaceFourFour`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_four_four`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_three_two`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_three_five`.

## References

* J. Goldwasser, W. Klostermeyer, and H. Ware, *Fibonacci polynomials and parity domination
  in grid graphs*, Graphs Combin. (2002), doi:10.1007/s003730200020.
* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11**
  (1989), 49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*, arXiv:2610.31475
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EvenDomination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex subset `D : Finset V` is an **even dominating set** of a finite simple graph `G` if
every closed neighborhood `G.closedNeighborFinset v` meets `D` in an even number of vertices. -/
@[expose] def IsEvenDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, Even (G.closedNeighborFinset v ∩ D).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsEvenDominatingSet`. -/
lemma isEvenDominatingSet_def (G : SimpleGraph V) (D : Finset V) :
    IsEvenDominatingSet G D ↔ ∀ v : V, Even (G.closedNeighborFinset v ∩ D).card :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsEvenDominatingSet`. -/
@[grind =]
lemma isEvenDominatingSet_iff (G : SimpleGraph V) (D : Finset V) :
    IsEvenDominatingSet G D ↔ ∀ v : V, Even (G.closedNeighborFinset v ∩ D).card :=
  Iff.rfl

/-- The empty set is an even dominating set of every finite simple graph. -/
lemma isEvenDominatingSet_empty (G : SimpleGraph V) : IsEvenDominatingSet G ∅ := by
  intro v
  simp

/-- Decidability of `PaperLib.SimpleGraph.IsEvenDominatingSet` for graphs with decidable
adjacency. -/
instance instDecidableIsEvenDominatingSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Decidable (IsEvenDominatingSet G D) :=
  decidable_of_iff
    (∀ v : V, Even (D.filter fun w ↦ w = v ∨ G.Adj v w).card)
    (forall_congr' fun v ↦ by
      rw [show G.closedNeighborFinset v ∩ D = D.filter fun w ↦ w = v ∨ G.Adj v w from by
        ext w
        simp [mem_closedNeighborFinset, and_comm]])

/-- On the edgeless graph `⊥`, the only even dominating set is `∅`. -/
lemma isEvenDominatingSet_bot_iff (D : Finset V) :
    IsEvenDominatingSet (⊥ : SimpleGraph V) D ↔ D = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_, ?_⟩
  · have hv' := h v
    rw [closedNeighborFinset_bot, Finset.singleton_inter_of_mem hv, Finset.card_singleton] at hv'
    exact Nat.not_even_one hv'
  · rintro rfl
    exact isEvenDominatingSet_empty ⊥

/-- A vertex subset `D : Finset V` is an even dominating set of `G` if and only if its
$\mathbb{F}_2$-indicator vector lies in the kernel of the closed neighborhood matrix
`PaperLib.SimpleGraph.neighborhoodMatrix G (ZMod 2)`. -/
theorem neighborhoodMatrix_mulVec_indicator_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) :
    neighborhoodMatrix G (ZMod 2) *ᵥ (fun v ↦ if v ∈ D then (1 : ZMod 2) else 0) = 0 ↔
      IsEvenDominatingSet G D := by
  rw [funext_iff, isEvenDominatingSet_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Pi.zero_apply, neighborhoodMatrix_mulVec_apply G]
  have hclosed : G.closedNeighborFinset v = insert v (G.neighborFinset v) := by
    ext u
    simp [mem_closedNeighborFinset]
  have hsum : (if v ∈ D then (1 : ZMod 2) else 0) +
      ∑ u ∈ G.neighborFinset v, (if u ∈ D then (1 : ZMod 2) else 0) =
      ∑ u ∈ G.closedNeighborFinset v, (if u ∈ D then (1 : ZMod 2) else 0) := by
    rw [hclosed, Finset.sum_insert (G.notMem_neighborFinset_self v)]
  rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

end EvenDomination

end PaperLib.SimpleGraph

namespace PaperLib.Combinatorics.LightsOut

open _root_.SimpleGraph PaperLib.SimpleGraph _root_.Combinatorics.Grid

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_true (by decide) rfl

private lemma sum_dite_singleton {α β : Type*} [AddCommMonoid β]
    {P : Prop} [Decidable P] (x : P → α) (f : α → β) :
    (∑ u ∈ (if h : P then ({x h} : Finset α) else ∅), f u) =
      if h : P then f (x h) else 0 := by
  split_ifs <;> simp

private lemma mem_dite_singleton {α : Type*}
    {P : Prop} [Decidable P] (x : P → α) (u : α) :
    u ∈ (if h : P then ({x h} : Finset α) else ∅) ↔ ∃ h : P, u = x h := by
  split_ifs with h <;> simp [h]

private lemma disjoint_dite_singleton {α : Type*}
    {P Q : Prop} [Decidable P] [Decidable Q] (x : P → α) (y : Q → α)
    (hxy : ∀ (hp : P) (hq : Q), x hp ≠ y hq) :
    Disjoint (if hp : P then ({x hp} : Finset α) else ∅)
      (if hq : Q then ({y hq} : Finset α) else ∅) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  rw [mem_dite_singleton] at hu hv
  obtain ⟨hp, rfl⟩ := hu
  obtain ⟨hq, h⟩ := hv
  exact hxy hp hq h

section Definitions

/-- The closed rectangular neighborhood sum of a binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)`
at cell `(i, j)`: the $\mathbb{F}_2$-sum of `A i j` and its orthogonal neighbors in
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
@[expose] def closedRectSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : Fin m) (j : Fin n) : ZMod 2 :=
  A i j +
    (if h0 : 0 < i.val then A ⟨i.val - 1, by omega⟩ j else 0) +
    (if h1 : i.val + 1 < m then A ⟨i.val + 1, h1⟩ j else 0) +
    (if h2 : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else 0) +
    (if h3 : j.val + 1 < n then A i ⟨j.val + 1, h3⟩ else 0)

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.closedRectSum`. -/
lemma closedRectSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : Fin m) (j : Fin n) :
    closedRectSum A i j =
      A i j +
        (if h0 : 0 < i.val then A ⟨i.val - 1, by omega⟩ j else 0) +
        (if h1 : i.val + 1 < m then A ⟨i.val + 1, h1⟩ j else 0) +
        (if h2 : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else 0) +
        (if h3 : j.val + 1 < n then A i ⟨j.val + 1, h3⟩ else 0) :=
  rfl

/-- Transposing `A` exchanges the row and column arguments of
`PaperLib.Combinatorics.LightsOut.closedRectSum`. -/
@[simp]
theorem closedRectSum_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin n) (i : Fin m) :
    closedRectSum Aᵀ j i = closedRectSum A i j := by
  simp only [closedRectSum_def, Matrix.transpose_apply]
  ring

private def closedRectNeighbors {m n : ℕ} (i : Fin m) (j : Fin n) :
    Finset (Fin m × Fin n) :=
  insert (i, j)
    ((if h0 : 0 < i.val then ({(⟨i.val - 1, by omega⟩, j)} : Finset (Fin m × Fin n)) else ∅) ∪
      (if h1 : i.val + 1 < m then ({(⟨i.val + 1, h1⟩, j)} : Finset (Fin m × Fin n)) else ∅) ∪
      (if h2 : 0 < j.val then ({(i, ⟨j.val - 1, by omega⟩)} : Finset (Fin m × Fin n)) else ∅) ∪
      (if h3 : j.val + 1 < n then ({(i, ⟨j.val + 1, h3⟩)} : Finset (Fin m × Fin n)) else ∅))

private lemma mem_closedRectNeighbors {m n : ℕ} (i : Fin m) (j : Fin n)
    (u : Fin m × Fin n) :
    u ∈ closedRectNeighbors i j ↔
      u = (i, j) ∨
        (∃ h0 : 0 < i.val, u = (⟨i.val - 1, by omega⟩, j)) ∨
        (∃ h1 : i.val + 1 < m, u = (⟨i.val + 1, h1⟩, j)) ∨
        (∃ h2 : 0 < j.val, u = (i, ⟨j.val - 1, by omega⟩)) ∨
        (∃ h3 : j.val + 1 < n, u = (i, ⟨j.val + 1, h3⟩)) := by
  rw [closedRectNeighbors, Finset.mem_insert, Finset.mem_union, Finset.mem_union,
    Finset.mem_union, mem_dite_singleton, mem_dite_singleton, mem_dite_singleton,
    mem_dite_singleton]
  simp only [or_assoc]

private lemma closedRectNeighbors_eq_closedNeighborFinset {m n : ℕ}
    (i : Fin m) (j : Fin n) :
    (rectGridGraph m n).closedNeighborFinset (i, j) =
      closedRectNeighbors i j := by
  ext ⟨u1, u2⟩
  rw [mem_closedNeighborFinset, rectGridGraph_adj_iff, mem_closedRectNeighbors]
  dsimp only
  constructor
  · rintro (h | ⟨hi, hj | hj⟩ | ⟨hj, hi | hi⟩)
    · exact Or.inl h
    · have h3 : j.val + 1 < n := by rw [hj]; exact u2.isLt
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, Prod.ext hi.symm (Fin.ext hj.symm)⟩)))
    · have h2 : 0 < j.val := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, Prod.ext hi.symm (Fin.ext (by dsimp; omega))⟩)))
    · have h1 : i.val + 1 < m := by rw [hi]; exact u1.isLt
      exact Or.inr (Or.inr (Or.inl ⟨h1, Prod.ext (Fin.ext hi.symm) hj.symm⟩))
    · have h0 : 0 < i.val := by omega
      exact Or.inr (Or.inl ⟨h0, Prod.ext (Fin.ext (by dsimp; omega)) hj.symm⟩)
  · rintro (h | ⟨h0, h⟩ | ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨h3, h⟩)
    · exact Or.inl h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)

private lemma sum_closedRectNeighbors {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin n) :
    ∑ u ∈ closedRectNeighbors i j, A u.1 u.2 = closedRectSum A i j := by
  let s0 : Finset (Fin m × Fin n) :=
    if h0 : 0 < i.val then {(⟨i.val - 1, by omega⟩, j)} else ∅
  let s1 : Finset (Fin m × Fin n) :=
    if h1 : i.val + 1 < m then {(⟨i.val + 1, h1⟩, j)} else ∅
  let s2 : Finset (Fin m × Fin n) :=
    if h2 : 0 < j.val then {(i, ⟨j.val - 1, by omega⟩)} else ∅
  let s3 : Finset (Fin m × Fin n) :=
    if h3 : j.val + 1 < n then {(i, ⟨j.val + 1, h3⟩)} else ∅
  have d01 : Disjoint s0 s1 :=
    disjoint_dite_singleton _ _ fun h0 h1 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h
      dsimp at this
      omega
  have d02 : Disjoint s0 s2 :=
    disjoint_dite_singleton _ _ fun h0 h2 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h
      dsimp at this
      omega
  have d12 : Disjoint s1 s2 :=
    disjoint_dite_singleton _ _ fun h1 h2 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h
      dsimp at this
      omega
  have d03 : Disjoint s0 s3 :=
    disjoint_dite_singleton _ _ fun h0 h3 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h
      dsimp at this
      omega
  have d13 : Disjoint s1 s3 :=
    disjoint_dite_singleton _ _ fun h1 h3 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h
      dsimp at this
      omega
  have d23 : Disjoint s2 s3 :=
    disjoint_dite_singleton _ _ fun h2 h3 h ↦ by
      have := congrArg (fun u : Fin m × Fin n ↦ u.2.val) h
      dsimp at this
      omega
  have hnot : (i, j) ∉ ((s0 ∪ s1) ∪ s2) ∪ s3 := by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, mem_dite_singleton,
      mem_dite_singleton, mem_dite_singleton, mem_dite_singleton]
    rintro (((⟨h0, h⟩ | ⟨h1, h⟩) | ⟨h2, h⟩) | ⟨h3, h⟩)
    · have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h; dsimp at this; omega
    · have := congrArg (fun u : Fin m × Fin n ↦ u.1.val) h; dsimp at this; omega
    · have := congrArg (fun u : Fin m × Fin n ↦ u.2.val) h; dsimp at this; omega
    · have := congrArg (fun u : Fin m × Fin n ↦ u.2.val) h; dsimp at this; omega
  change ∑ u ∈ insert (i, j) (((s0 ∪ s1) ∪ s2) ∪ s3), A u.1 u.2 = closedRectSum A i j
  have d0123 : Disjoint ((s0 ∪ s1) ∪ s2) s3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have d012 : Disjoint (s0 ∪ s1) s2 :=
    Finset.disjoint_union_left.mpr ⟨d02, d12⟩
  rw [Finset.sum_insert hnot, Finset.sum_union d0123, Finset.sum_union d012,
    Finset.sum_union d01]
  simp only [s0, s1, s2, s3, sum_dite_singleton, closedRectSum_def]
  ring

/-- The closed rectangular sum `closedRectSum A i j` equals the sum of `A` over the closed
neighborhood of `(i, j)` in `Combinatorics.Grid.rectGridGraph m n`. -/
theorem closedRectSum_eq_sum_closedNeighborFinset {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin n) :
    closedRectSum A i j =
      ∑ u ∈ (rectGridGraph m n).closedNeighborFinset (i, j), A u.1 u.2 := by
  rw [closedRectNeighbors_eq_closedNeighborFinset, sum_closedRectNeighbors]

/-- The closed rectangular sum `closedRectSum A i j` equals the `(i, j)` entry of the closed
neighborhood matrix of `Combinatorics.Grid.rectGridGraph m n` applied to `Function.uncurry A`. -/
theorem closedRectSum_eq_neighborhoodMatrix_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin n) :
    closedRectSum A i j =
      (neighborhoodMatrix (rectGridGraph m n) (ZMod 2) *ᵥ
        Function.uncurry A) (i, j) := by
  rw [closedRectSum_eq_sum_closedNeighborFinset, neighborhoodMatrix_mulVec_apply]
  have hset : (rectGridGraph m n).closedNeighborFinset (i, j) =
      insert (i, j) ((rectGridGraph m n).neighborFinset (i, j)) := by
    ext u
    simp [mem_closedNeighborFinset]
  rw [hset,
    Finset.sum_insert ((rectGridGraph m n).notMem_neighborFinset_self (i, j))]
  rfl

/-- A binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)` is a **nullspace matrix** if it is
nonzero and every closed rectangular neighborhood sum `closedRectSum A i j` vanishes over
$\mathbb{F}_2$. -/
@[expose] def IsNullspaceMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  A ≠ 0 ∧ ∀ i : Fin m, ∀ j : Fin n, closedRectSum A i j = 0

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`. -/
lemma isNullspaceMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsNullspaceMatrix A ↔ A ≠ 0 ∧ ∀ i : Fin m, ∀ j : Fin n, closedRectSum A i j = 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`. -/
@[grind =]
lemma isNullspaceMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsNullspaceMatrix A ↔ A ≠ 0 ∧ ∀ i : Fin m, ∀ j : Fin n, closedRectSum A i j = 0 :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`. -/
instance instDecidableIsNullspaceMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Decidable (IsNullspaceMatrix A) :=
  inferInstanceAs (Decidable (A ≠ 0 ∧ ∀ i : Fin m, ∀ j : Fin n, closedRectSum A i j = 0))

/-- Every nullspace matrix has positive dimensions `1 ≤ m` and `1 ≤ n`. -/
theorem pos_of_isNullspaceMatrix {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsNullspaceMatrix A) :
    1 ≤ m ∧ 1 ≤ n := by
  by_contra h
  have hzero : A = 0 := by
    ext i j
    rcases (by omega : m = 0 ∨ n = 0) with rfl | rfl
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  exact hA.1 hzero

/-- Transposition preserves and reflects `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`. -/
theorem isNullspaceMatrix_transpose_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsNullspaceMatrix Aᵀ ↔ IsNullspaceMatrix A := by
  simp only [isNullspaceMatrix_iff, ne_eq, Matrix.transpose_eq_zero, closedRectSum_transpose]
  exact and_congr_right fun _ ↦ forall_comm

/-- The transpose of a nullspace matrix is a nullspace matrix. -/
theorem IsNullspaceMatrix.transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hA : IsNullspaceMatrix A) : IsNullspaceMatrix Aᵀ :=
  (isNullspaceMatrix_transpose_iff A).mpr hA

/-- `A` is a nullspace matrix if and only if `A ≠ 0` and `Function.uncurry A` lies in the kernel
of the closed neighborhood matrix of `Combinatorics.Grid.rectGridGraph m n`. -/
theorem isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsNullspaceMatrix A ↔
      A ≠ 0 ∧
        neighborhoodMatrix (rectGridGraph m n) (ZMod 2) *ᵥ
          Function.uncurry A = 0 := by
  rw [isNullspaceMatrix_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun i j ↦ ?_
  rw [Pi.zero_apply, closedRectSum_eq_neighborhoodMatrix_mulVec]

/-- `A` is a nullspace matrix if and only if its support `{u | A u.1 u.2 = 1}` is a nonempty even
dominating set of `Combinatorics.Grid.rectGridGraph m n`. -/
theorem isNullspaceMatrix_iff_isEvenDominatingSet_rectGridGraph {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    IsNullspaceMatrix A ↔
      (Finset.univ.filter fun u : Fin m × Fin n ↦ A u.1 u.2 = 1).Nonempty ∧
        IsEvenDominatingSet (rectGridGraph m n)
          (Finset.univ.filter fun u : Fin m × Fin n ↦ A u.1 u.2 = 1) := by
  let D : Finset (Fin m × Fin n) := Finset.univ.filter fun u : Fin m × Fin n ↦ A u.1 u.2 = 1
  have hfun : Function.uncurry A = fun u : Fin m × Fin n ↦ if u ∈ D then (1 : ZMod 2) else 0 := by
    ext ⟨i, j⟩
    change A i j = if (i, j) ∈ D then (1 : ZMod 2) else 0
    have hmem : (i, j) ∈ D ↔ A i j = 1 := by simp [D]
    rcases zmod2_eq_zero_or_one (A i j) with h | h
    · have hn : (i, j) ∉ D := by rw [hmem, h]; decide
      simp [h, hn]
    · have hp : (i, j) ∈ D := hmem.mpr h
      simp [h, hp]
  have hne : A ≠ 0 ↔ D.Nonempty := by
    rw [ne_eq, ← Finset.ne_empty_iff_nonempty, ne_eq, not_iff_not,
      Finset.eq_empty_iff_forall_notMem]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]
    refine ⟨fun h i j ↦ by simp [h], fun h ↦ ?_⟩
    ext i j
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · exact h0
    · exact False.elim (h i j h1)
  rw [isNullspaceMatrix_iff_neighborhoodMatrix_mulVec_eq_zero, hne, hfun,
    neighborhoodMatrix_mulVec_indicator_eq_zero_iff]

/-- Predicate asserting that there exists an `m × n` binary nullspace matrix over $\mathbb{F}_2$. -/
@[expose] def ExistsNullspaceMatrix (m n : ℕ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), IsNullspaceMatrix A

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.ExistsNullspaceMatrix`. -/
lemma existsNullspaceMatrix_def (m n : ℕ) :
    ExistsNullspaceMatrix m n ↔ ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), IsNullspaceMatrix A :=
  Iff.rfl

/-- Characterization of `PaperLib.Combinatorics.LightsOut.ExistsNullspaceMatrix`. -/
@[grind =]
lemma existsNullspaceMatrix_iff (m n : ℕ) :
    ExistsNullspaceMatrix m n ↔ ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), IsNullspaceMatrix A :=
  Iff.rfl

/-- Existence of an `m × n` nullspace matrix is symmetric in `m` and `n`. -/
theorem existsNullspaceMatrix_comm (m n : ℕ) :
    ExistsNullspaceMatrix m n ↔ ExistsNullspaceMatrix n m :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨Aᵀ, hA.transpose⟩, fun ⟨A, hA⟩ ↦ ⟨Aᵀ, hA.transpose⟩⟩

/-- Existence of an `m × n` nullspace matrix is equivalent to existence of a nonempty even
dominating set in `Combinatorics.Grid.rectGridGraph m n`. -/
theorem existsNullspaceMatrix_iff_exists_isEvenDominatingSet (m n : ℕ) :
    ExistsNullspaceMatrix m n ↔
      ∃ D : Finset (Fin m × Fin n),
        D.Nonempty ∧ IsEvenDominatingSet (rectGridGraph m n) D := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨_, (isNullspaceMatrix_iff_isEvenDominatingSet_rectGridGraph A).mp hA⟩
  · rintro ⟨D, hne, hdom⟩
    let A : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun i j ↦ if (i, j) ∈ D then (1 : ZMod 2) else 0
    have hD : (Finset.univ.filter fun u : Fin m × Fin n ↦ A u.1 u.2 = 1) = D := by
      ext ⟨i, j⟩
      rw [Finset.mem_filter]
      simp only [A, Finset.mem_univ, Matrix.of_apply, true_and]
      by_cases h : (i, j) ∈ D <;> simp [h]
    refine ⟨A, (isNullspaceMatrix_iff_isEvenDominatingSet_rectGridGraph A).mpr ?_⟩
    rw [hD]
    exact ⟨hne, hdom⟩

/-- No `0 × n` nullspace matrix exists. -/
theorem not_existsNullspaceMatrix_zero_left (n : ℕ) : ¬ ExistsNullspaceMatrix 0 n := by
  rintro ⟨A, hne, _⟩
  apply hne
  ext i
  exact Fin.elim0 i

/-- No `m × 0` nullspace matrix exists. -/
theorem not_existsNullspaceMatrix_zero_right (m : ℕ) : ¬ ExistsNullspaceMatrix m 0 := by
  rw [existsNullspaceMatrix_comm]
  exact not_existsNullspaceMatrix_zero_left m

/-- No `1 × 1` nullspace matrix exists. -/
theorem not_existsNullspaceMatrix_one_one : ¬ ExistsNullspaceMatrix 1 1 := by
  rw [existsNullspaceMatrix_iff]
  decide

/-- No `2 × 2` nullspace matrix exists. -/
theorem not_existsNullspaceMatrix_two_two : ¬ ExistsNullspaceMatrix 2 2 := by
  rw [existsNullspaceMatrix_iff]
  decide

end Definitions

section RowRecurrence

/-- The `n × n` tridiagonal closed-neighborhood matrix
`PaperLib.SimpleGraph.neighborhoodMatrix (pathGraph n) (ZMod 2)` over $\mathbb{F}_2$, with `1`
on the main diagonal and immediate sub/super-diagonals. -/
@[expose] def tridiagOne (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  neighborhoodMatrix (pathGraph n) (ZMod 2)

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.tridiagOne`. -/
lemma tridiagOne_def (n : ℕ) :
    tridiagOne n = neighborhoodMatrix (pathGraph n) (ZMod 2) :=
  rfl

/-- Entrywise characterization of `PaperLib.Combinatorics.LightsOut.tridiagOne`. -/
@[simp, grind =]
theorem tridiagOne_apply (n : ℕ) (i j : Fin n) :
    tridiagOne n i j = if ((i : ℤ) - j).natAbs ≤ 1 then 1 else 0 := by
  rw [tridiagOne_def, neighborhoodMatrix_apply]
  have hiff : (i = j ∨ (pathGraph n).Adj i j) ↔
      ((i : ℤ) - j).natAbs ≤ 1 := by
    rw [pathGraph_adj, Fin.ext_iff]
    omega
  by_cases h1 : i = j ∨ (pathGraph n).Adj i j <;>
    by_cases h2 : ((i : ℤ) - j).natAbs ≤ 1 <;> simp_all

private def pathNeighbors {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  (if h2 : 0 < j.val then ({⟨j.val - 1, by omega⟩} : Finset (Fin n)) else ∅) ∪
    (if h3 : j.val + 1 < n then ({⟨j.val + 1, h3⟩} : Finset (Fin n)) else ∅)

private lemma tridiagOne_mulVec_apply {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (tridiagOne n *ᵥ v) j =
      v j + (if h2 : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) +
        (if h3 : j.val + 1 < n then v ⟨j.val + 1, h3⟩ else 0) := by
  rw [tridiagOne_def, neighborhoodMatrix_mulVec_apply]
  have hset : (pathGraph n).neighborFinset j = pathNeighbors j := by
    ext ⟨k, hk⟩
    rw [mem_neighborFinset, pathGraph_adj, pathNeighbors, Finset.mem_union,
      mem_dite_singleton, mem_dite_singleton]
    dsimp only
    constructor
    · rintro (h | h)
      · have h3 : j.val + 1 < n := by rw [h]; exact hk
        exact Or.inr ⟨h3, Fin.ext h.symm⟩
      · have h2 : 0 < j.val := by omega
        exact Or.inl ⟨h2, Fin.ext (by dsimp; omega)⟩
    · rintro (⟨h2, h⟩ | ⟨h3, h⟩)
      · have hk' : k = j.val - 1 := congrArg Fin.val h
        exact Or.inr (by omega)
      · have hk' : k = j.val + 1 := congrArg Fin.val h
        exact Or.inl hk'.symm
  have hdisj : Disjoint
      (if h2 : 0 < j.val then ({⟨j.val - 1, by omega⟩} : Finset (Fin n)) else ∅)
      (if h3 : j.val + 1 < n then ({⟨j.val + 1, h3⟩} : Finset (Fin n)) else ∅) :=
    disjoint_dite_singleton _ _ fun h2 h3 h ↦ by
      have := congrArg Fin.val h
      dsimp at this
      omega
  rw [hset, pathNeighbors, Finset.sum_union hdisj, sum_dite_singleton, sum_dite_singleton,
    add_assoc]

private lemma closedRectSum_eq_tridiagOne_add {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (j : Fin n) :
    closedRectSum A i j =
      (tridiagOne n *ᵥ A i) j +
        (if h0 : 0 < i.val then A ⟨i.val - 1, by omega⟩ j else 0) +
        (if h1 : i.val + 1 < m then A ⟨i.val + 1, h1⟩ j else 0) := by
  rw [closedRectSum_def, tridiagOne_mulVec_apply]
  ring

/-- Second-order row sequence generated by an initial row `w : Fin n → ZMod 2` under the
recurrence $R_0 = 0$, $R_1 = w$, $R_{k+2} = T_n R_{k+1} + R_k$ over $\mathbb{F}_2$. -/
@[expose] def rowSeq (n : ℕ) (w : Fin n → ZMod 2) : ℕ → (Fin n → ZMod 2)
  | 0 => 0
  | 1 => w
  | k + 2 => tridiagOne n *ᵥ rowSeq n w (k + 1) + rowSeq n w k

/-- The zeroth vector in `PaperLib.Combinatorics.LightsOut.rowSeq` is `0`. -/
@[simp]
theorem rowSeq_zero (n : ℕ) (w : Fin n → ZMod 2) : rowSeq n w 0 = 0 :=
  rfl

/-- The first vector in `PaperLib.Combinatorics.LightsOut.rowSeq` is `w`. -/
@[simp]
theorem rowSeq_one (n : ℕ) (w : Fin n → ZMod 2) : rowSeq n w 1 = w :=
  rfl

/-- Three-term recurrence for `PaperLib.Combinatorics.LightsOut.rowSeq`. -/
@[simp]
theorem rowSeq_add_two (n : ℕ) (w : Fin n → ZMod 2) (k : ℕ) :
    rowSeq n w (k + 2) = tridiagOne n *ᵥ rowSeq n w (k + 1) + rowSeq n w k :=
  rfl

/-- The zero initial row generates the identically zero row sequence. -/
@[simp]
lemma rowSeq_zero_vec (n k : ℕ) : rowSeq n 0 k = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [ih0, ih1]

/-- Closed-form polynomial evaluation formula for `PaperLib.Combinatorics.LightsOut.rowSeq` via
`Polynomial.fibonacciPoly`. -/
theorem rowSeq_eq_eval_fibonacciPoly (n : ℕ) (w : Fin n → ZMod 2) (k : ℕ) :
    rowSeq n w k =
      Polynomial.aeval (tridiagOne n) (Polynomial.fibonacciPoly (ZMod 2) k) *ᵥ w := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [rowSeq_add_two, ih1, ih0, Polynomial.fibonacciPoly_add_two, map_add, map_mul,
      Polynomial.aeval_X, Matrix.add_mulVec, Matrix.mulVec_mulVec]

private lemma row_eq_rowSeq_of_closedRectSum_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hsum : ∀ (i : Fin m) (j : Fin n), closedRectSum A i j = 0) :
    ∀ k : ℕ, k ≤ m →
      (if hk : k < m then A ⟨k, hk⟩ else 0) = rowSeq n (A ⟨0, hm⟩) (k + 1) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _
    split_ifs
    · rfl
    · omega
  | one =>
    intro _
    ext j
    have h0j : (tridiagOne n *ᵥ A ⟨0, hm⟩) j +
        (if h1 : 1 < m then A ⟨1, h1⟩ j else 0) = 0 := by
      simpa [closedRectSum_eq_tridiagOne_add] using hsum ⟨0, hm⟩ j
    have hj : (if h1 : 1 < m then A ⟨1, h1⟩ else 0) j =
        (if h1 : 1 < m then A ⟨1, h1⟩ j else 0) := by
      split_ifs <;> rfl
    rw [hj, rowSeq_add_two, rowSeq_one, rowSeq_zero, add_zero]
    exact (zmod2_add_eq_zero_iff.mp h0j).symm
  | more k ih0 ih1 =>
    intro hk2
    have hk : k < m := by omega
    have hk1 : k + 1 < m := by omega
    have hr0 : A ⟨k, hk⟩ = rowSeq n (A ⟨0, hm⟩) (k + 1) := by
      simpa [hk] using ih0 (by omega)
    have hr1 : A ⟨k + 1, hk1⟩ = rowSeq n (A ⟨0, hm⟩) (k + 2) := by
      simpa [hk1] using ih1 (by omega)
    ext j
    have hkj : (tridiagOne n *ᵥ A ⟨k + 1, hk1⟩) j + A ⟨k, hk⟩ j +
        (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ j else 0) = 0 := by
      simpa [closedRectSum_eq_tridiagOne_add] using hsum ⟨k + 1, hk1⟩ j
    have hj : (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ else 0) j =
        (if h2 : k + 2 < m then A ⟨k + 2, h2⟩ j else 0) := by
      split_ifs <;> rfl
    rw [hr0, hr1] at hkj
    rw [hj, rowSeq_add_two]
    exact (zmod2_add_eq_zero_iff.mp hkj).symm

/-- For `m ≥ 1`, an `m × n` nullspace matrix exists if and only if some nonzero initial row `w`
satisfies `rowSeq n w (m + 1) = 0`. -/
theorem existsNullspaceMatrix_iff_exists_nonzero_rowSeq_eq_zero {m n : ℕ} (hm : 1 ≤ m) :
    ExistsNullspaceMatrix m n ↔
      ∃ w : Fin n → ZMod 2, w ≠ 0 ∧ rowSeq n w (m + 1) = 0 := by
  constructor
  · rintro ⟨A, hne, hsum⟩
    refine ⟨A ⟨0, hm⟩, ?_, ?_⟩
    · intro hw0
      apply hne
      ext i j
      have hi := row_eq_rowSeq_of_closedRectSum_eq_zero hm hsum i.val i.isLt.le
      simp only [i.isLt, ↓reduceDIte, hw0, rowSeq_zero_vec] at hi
      simp [hi]
    · have hm_eq := row_eq_rowSeq_of_closedRectSum_eq_zero hm hsum m le_rfl
      simp only [lt_irrefl, ↓reduceDIte] at hm_eq
      exact hm_eq.symm
  · rintro ⟨w, hw0, hrow⟩
    let A : Matrix (Fin m) (Fin n) (ZMod 2) :=
      Matrix.of fun i j ↦ rowSeq n w (i.val + 1) j
    refine ⟨A, ?_, ?_⟩
    · intro hA0
      apply hw0
      ext j
      have h0 : A ⟨0, hm⟩ j = 0 := by rw [hA0]; rfl
      simpa [A] using h0
    · intro i j
      have hprev : (if h0 : 0 < i.val then A ⟨i.val - 1, by omega⟩ j else 0) =
          rowSeq n w i.val j := by
        split_ifs with h0
        · simp [A, Nat.sub_add_cancel h0]
        · have hi0 : i.val = 0 := by omega
          rw [hi0, rowSeq_zero, Pi.zero_apply]
      have hnext : (if h1 : i.val + 1 < m then A ⟨i.val + 1, h1⟩ j else 0) =
          rowSeq n w (i.val + 2) j := by
        split_ifs with h1
        · rfl
        · have him : i.val + 2 = m + 1 := by omega
          rw [him, hrow, Pi.zero_apply]
      have hcur : A i = rowSeq n w (i.val + 1) := rfl
      rw [closedRectSum_eq_tridiagOne_add, hprev, hnext, hcur,
        show (tridiagOne n *ᵥ rowSeq n w (i.val + 1)) j + rowSeq n w i.val j =
          rowSeq n w (i.val + 2) j from rfl]
      exact zmod2_add_self _

/-- For `m ≥ 1`, an `m × n` nullspace matrix exists if and only if
`Polynomial.aeval (tridiagOne n) (Polynomial.fibonacciPoly (ZMod 2) (m + 1))` has a nontrivial
kernel. -/
theorem existsNullspaceMatrix_iff_exists_nonzero_aeval_fibonacciPoly {m n : ℕ} (hm : 1 ≤ m) :
    ExistsNullspaceMatrix m n ↔
      ∃ w : Fin n → ZMod 2,
        w ≠ 0 ∧
          Polynomial.aeval (tridiagOne n) (Polynomial.fibonacciPoly (ZMod 2) (m + 1)) *ᵥ w = 0 := by
  rw [existsNullspaceMatrix_iff_exists_nonzero_rowSeq_eq_zero hm]
  simp only [rowSeq_eq_eval_fibonacciPoly]

end RowRecurrence

section ReflectionTiling

/-- Reflected index within `0 .. m - 1` for tile coordinate `a` and remainder `r`: equal to `r`
when `a` is even and `m - 1 - r` when `a` is odd. -/
@[expose] def reflectIdx (m a r : ℕ) : ℕ :=
  if Even a then r else m - 1 - r

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.reflectIdx`. -/
lemma reflectIdx_def (m a r : ℕ) :
    reflectIdx m a r = if Even a then r else m - 1 - r :=
  rfl

/-- Evaluation of `PaperLib.Combinatorics.LightsOut.reflectIdx` on even tiles. -/
@[simp, grind =]
lemma reflectIdx_even {m a r : ℕ} (ha : Even a) : reflectIdx m a r = r := by
  rw [reflectIdx_def]
  split_ifs
  rfl

/-- Evaluation of `PaperLib.Combinatorics.LightsOut.reflectIdx` on odd tiles. -/
@[simp, grind =]
lemma reflectIdx_odd {m a r : ℕ} (ha : ¬ Even a) : reflectIdx m a r = m - 1 - r := by
  rw [reflectIdx_def]
  split_ifs
  rfl

/-- Whenever `r < m`, `reflectIdx m a r < m`. -/
lemma reflectIdx_lt {m a r : ℕ} (hr : r < m) : reflectIdx m a r < m := by
  rw [reflectIdx_def]
  split_ifs <;> omega

/-- Rectangular reflection tiling of `A : Matrix (Fin m) (Fin n) (ZMod 2)` into a
`(p * (m + 1) - 1) × (q * (n + 1) - 1)` matrix over $\mathbb{F}_2$, placing reflected copies of
`A` in `m × n` blocks separated by zero rows and columns. -/
@[expose] def reflectTile {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (p q : ℕ) :
    Matrix (Fin (p * (m + 1) - 1)) (Fin (q * (n + 1) - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦
    let a := i.val / (m + 1)
    let r := i.val % (m + 1)
    let b := j.val / (n + 1)
    let s := j.val % (n + 1)
    if hr : r < m then
      if hs : s < n then
        A ⟨reflectIdx m a r, reflectIdx_lt hr⟩ ⟨reflectIdx n b s, reflectIdx_lt hs⟩
      else 0
    else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.reflectTile`. -/
lemma reflectTile_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (p q : ℕ) :
    reflectTile A p q =
      Matrix.of fun i j ↦
        let a := i.val / (m + 1)
        let r := i.val % (m + 1)
        let b := j.val / (n + 1)
        let s := j.val % (n + 1)
        if hr : r < m then
          if hs : s < n then
            A ⟨reflectIdx m a r, reflectIdx_lt hr⟩ ⟨reflectIdx n b s, reflectIdx_lt hs⟩
          else 0
        else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Combinatorics.LightsOut.reflectTile`. -/
lemma reflectTile_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (p q : ℕ)
    (i : Fin (p * (m + 1) - 1)) (j : Fin (q * (n + 1) - 1)) :
    reflectTile A p q i j =
      if hr : i.val % (m + 1) < m then
        if hs : j.val % (n + 1) < n then
          A ⟨reflectIdx m (i.val / (m + 1)) (i.val % (m + 1)), reflectIdx_lt hr⟩
            ⟨reflectIdx n (j.val / (n + 1)) (j.val % (n + 1)), reflectIdx_lt hs⟩
        else 0
      else 0 :=
  rfl

/-- For `p ≥ 2`, `reflectTile A p q` has an identically zero separator row. -/
theorem reflectTile_zero_row {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hp : 2 ≤ p) :
    ∃ i : Fin (p * (m + 1) - 1), ∀ j, reflectTile A p q i j = 0 := by
  have hm : m < p * (m + 1) - 1 :=
    lt_of_lt_of_le (by omega) (Nat.sub_le_sub_right (Nat.mul_le_mul_right (m + 1) hp) 1)
  refine ⟨⟨m, hm⟩, fun j ↦ ?_⟩
  have hmod : m % (m + 1) = m := Nat.mod_eq_of_lt (Nat.lt_succ_self m)
  simp [reflectTile_apply, hmod]

/-- For `q ≥ 2`, `reflectTile A p q` has an identically zero separator column. -/
theorem reflectTile_zero_col {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hq : 2 ≤ q) :
    ∃ j : Fin (q * (n + 1) - 1), ∀ i, reflectTile A p q i j = 0 := by
  have hn : n < q * (n + 1) - 1 :=
    lt_of_lt_of_le (by omega) (Nat.sub_le_sub_right (Nat.mul_le_mul_right (n + 1) hq) 1)
  refine ⟨⟨n, hn⟩, fun i ↦ ?_⟩
  have hmod : n % (n + 1) = n := Nat.mod_eq_of_lt (Nat.lt_succ_self n)
  simp [reflectTile_apply, hmod]

private def foldCoord (m : ℕ) (x : ℤ) : Option (Fin m) :=
  let q := x / (m + 1 : ℤ)
  let r := (x % (m + 1 : ℤ)).toNat
  if hr : r < m then
    some ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩
  else none

private lemma foldCoord_of_eq (m : ℕ) (q : ℤ) {r : ℕ} (hrm : r ≤ m) :
    foldCoord m ((m + 1 : ℤ) * q + r) =
      if hr : r < m then
        some ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩
      else none := by
  have hd : (m + 1 : ℤ) ≠ 0 := by omega
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hrd : (r : ℤ) < m + 1 := by omega
  have hdiv : ((m + 1 : ℤ) * q + r) / (m + 1 : ℤ) = q := by
    rw [Int.mul_add_ediv_left q r hd, Int.ediv_eq_zero_of_lt hr0 hrd, add_zero]
  have hmod : (((m + 1 : ℤ) * q + r) % (m + 1 : ℤ)).toNat = r := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrd, Int.toNat_natCast]
  simp only [foldCoord, hdiv, hmod]

private lemma foldCoord_some_of_lt {m : ℕ} (q : ℤ) {r : ℕ} (hr : r < m) :
    foldCoord m ((m + 1 : ℤ) * q + r) =
      some ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩ := by
  simp only [foldCoord_of_eq m q hr.le, hr, ↓reduceDIte]

private lemma foldCoord_none_of_eq (m : ℕ) (q : ℤ) :
    foldCoord m ((m + 1 : ℤ) * q + (m : ℕ)) = none := by
  have hnot : ¬ (m < m) := lt_irrefl m
  simp only [foldCoord_of_eq m q le_rfl, hnot, ↓reduceDIte]

private lemma foldCoord_eq_some_iff (m : ℕ) (x : ℤ) (u : Fin m) :
    foldCoord m x = some u ↔
      ∃ (q : ℤ) (r : ℕ), r < m ∧ x = (m + 1 : ℤ) * q + r ∧
        u.val = if Even q then r else m - 1 - r := by
  constructor
  · intro hx
    set q := x / (m + 1 : ℤ)
    set r := (x % (m + 1 : ℤ)).toNat
    have hmod0 : 0 ≤ x % (m + 1 : ℤ) := Int.emod_nonneg x (by omega)
    have hmodlt : x % (m + 1 : ℤ) < m + 1 := Int.emod_lt_of_pos x (by omega)
    have hrm : r < m := by
      by_contra hnot
      have hnone : foldCoord m x = none := by
        simp only [foldCoord, r, hnot, ↓reduceDIte]
      rw [hnone] at hx
      cases hx
    have hu : u = ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩ := by
      have hrm' : (x % (m + 1 : ℤ)).toNat < m := hrm
      have hsome : foldCoord m x =
          some ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩ := by
        simp only [foldCoord, hrm', ↓reduceDIte]
        rfl
      exact Option.some.inj (hx.symm.trans hsome)
    have hx_eq : x = (m + 1 : ℤ) * q + (r : ℕ) := by
      have hdiv := (Int.mul_ediv_add_emod x (m + 1 : ℤ)).symm
      rw [← Int.toNat_of_nonneg hmod0] at hdiv
      exact hdiv
    exact ⟨q, r, hrm, hx_eq, congrArg Fin.val hu⟩
  · rintro ⟨q, r, hrm, rfl, hu⟩
    rw [foldCoord_some_of_lt q hrm]
    congr 1
    exact Fin.ext hu.symm

private lemma foldCoord_eq_none_iff (m : ℕ) (x : ℤ) :
    foldCoord m x = none ↔ ∃ q : ℤ, x = (m + 1 : ℤ) * q + (m : ℕ) := by
  constructor
  · intro hx
    set q := x / (m + 1 : ℤ)
    set r := (x % (m + 1 : ℤ)).toNat
    have hmod0 : 0 ≤ x % (m + 1 : ℤ) := Int.emod_nonneg x (by omega)
    have hmodlt : x % (m + 1 : ℤ) < m + 1 := Int.emod_lt_of_pos x (by omega)
    have hr_not : ¬ r < m := by
      intro hlt
      have hlt' : (x % (m + 1 : ℤ)).toNat < m := hlt
      have hsome : foldCoord m x =
          some ⟨if Even q then r else m - 1 - r, by split_ifs <;> omega⟩ := by
        simp only [foldCoord, hlt', ↓reduceDIte]
        rfl
      rw [hsome] at hx
      cases hx
    have hr_eq : (x % (m + 1 : ℤ)).toNat = m := by omega
    have hmod_eq : x % (m + 1 : ℤ) = (m : ℤ) := by
      rw [← Int.toNat_of_nonneg hmod0, hr_eq]
    have hx_eq : x = (m + 1 : ℤ) * q + (m : ℕ) := by
      have hdiv := (Int.mul_ediv_add_emod x (m + 1 : ℤ)).symm
      rw [hmod_eq] at hdiv
      exact hdiv
    exact ⟨q, hx_eq⟩
  · rintro ⟨q, rfl⟩
    exact foldCoord_none_of_eq m q

private lemma foldCoord_natCast (m k : ℕ) :
    foldCoord m (k : ℤ) =
      if hr : k % (m + 1) < m then
        some ⟨reflectIdx m (k / (m + 1)) (k % (m + 1)), reflectIdx_lt hr⟩
      else none := by
  have hk : (k : ℤ) = (m + 1 : ℤ) * ((k / (m + 1) : ℕ) : ℤ) + ((k % (m + 1) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod k (m + 1)).symm
  rw [hk, foldCoord_of_eq m _ (Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos m)))]
  simp only [Int.even_natCast, reflectIdx_def]

private lemma foldCoord_neg_one (m : ℕ) : foldCoord m (-1 : ℤ) = none :=
  (foldCoord_eq_none_iff m (-1 : ℤ)).mpr ⟨-1, by ring⟩

private lemma foldCoord_block_end {m p : ℕ} (hp : 1 ≤ p) :
    foldCoord m ((p * (m + 1) - 1 : ℕ) : ℤ) = none := by
  refine (foldCoord_eq_none_iff m _).mpr ⟨((p - 1 : ℕ) : ℤ), ?_⟩
  have hnat : p * (m + 1) - 1 = (p - 1) * (m + 1) + m := by
    have h1 : p * (m + 1) = (p - 1) * (m + 1) + (m + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, Nat.add_mul, Nat.one_mul]
    omega
  rw [hnat]
  push_cast
  ring

private lemma foldCoord_wall {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : foldCoord m x = none) :
    foldCoord m (x - 1) = foldCoord m (x + 1) := by
  obtain ⟨q, rfl⟩ := (foldCoord_eq_none_iff m x).mp hx
  have hx_sub : ((m + 1 : ℤ) * q + (m : ℕ)) - 1 =
      (m + 1 : ℤ) * q + ((m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hm]
    ring
  have hx_add : ((m + 1 : ℤ) * q + (m : ℕ)) + 1 =
      (m + 1 : ℤ) * (q + 1) + ((0 : ℕ) : ℤ) := by
    ring
  rw [hx_sub, foldCoord_some_of_lt q (by omega), hx_add, foldCoord_some_of_lt (q + 1) (by omega)]
  congr 1
  apply Fin.ext
  dsimp only
  by_cases hq : Even q
  · have hq1 : ¬ Even (q + 1) := by rw [Int.even_add_one]; exact not_not.mpr hq
    simp only [hq, hq1, ↓reduceIte, Nat.sub_zero]
  · have hq1 : Even (q + 1) := by rw [Int.even_add_one]; exact hq
    simp only [hq, hq1, ↓reduceIte, Nat.sub_self]

private lemma foldCoord_some_neighbors {m : ℕ} {x : ℤ} {u : Fin m}
    (hx : foldCoord m x = some u) (g : Fin m → ZMod 2) :
    (foldCoord m (x - 1)).elim 0 g + (foldCoord m (x + 1)).elim 0 g =
      (if h0 : 0 < u.val then g ⟨u.val - 1, by omega⟩ else 0) +
        (if h1 : u.val + 1 < m then g ⟨u.val + 1, h1⟩ else 0) := by
  obtain ⟨q, r, hrm, rfl, hu⟩ := (foldCoord_eq_some_iff m x u).mp hx
  have hsub : (foldCoord m (((m + 1 : ℤ) * q + r) - 1)).elim 0 g =
      if hr0 : 0 < r then
        g ⟨if Even q then r - 1 else m - 1 - (r - 1), by split_ifs <;> omega⟩
      else 0 := by
    by_cases hr0 : 0 < r
    · have hx_sub : ((m + 1 : ℤ) * q + r) - 1 =
          (m + 1 : ℤ) * q + ((r - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hr0]
        ring
      simp only [hr0, ↓reduceDIte]
      rw [hx_sub, foldCoord_some_of_lt q (by omega)]
      rfl
    · have hr_zero : r = 0 := by omega
      have hx_sub : ((m + 1 : ℤ) * q + r) - 1 = (m + 1 : ℤ) * (q - 1) + (m : ℕ) := by
        rw [hr_zero]
        ring
      simp only [hr0, ↓reduceDIte]
      rw [hx_sub, foldCoord_none_of_eq m (q - 1)]
      rfl
  have hadd : (foldCoord m (((m + 1 : ℤ) * q + r) + 1)).elim 0 g =
      if hr1 : r + 1 < m then
        g ⟨if Even q then r + 1 else m - 1 - (r + 1), by split_ifs <;> omega⟩
      else 0 := by
    by_cases hr1 : r + 1 < m
    · have hx_add : ((m + 1 : ℤ) * q + r) + 1 =
          (m + 1 : ℤ) * q + ((r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      simp only [hr1, ↓reduceDIte]
      rw [hx_add, foldCoord_some_of_lt q (by omega)]
      rfl
    · have hrm1 : r + 1 = m := by omega
      have hx_add : ((m + 1 : ℤ) * q + r) + 1 = (m + 1 : ℤ) * q + (m : ℕ) := by
        rw [← hrm1]
        push_cast
        ring
      simp only [hr1, ↓reduceDIte]
      rw [hx_add, foldCoord_none_of_eq m q]
      rfl
  rw [hsub, hadd]
  rcases u with ⟨u, hu_lt⟩
  dsimp only at hu ⊢
  by_cases hq : Even q
  · have hur : u = r := by simp [hu, hq]
    subst hur
    simp only [hq, ↓reduceIte]
  · have hur : u = m - 1 - r := by simp [hu, hq]
    subst hur
    simp only [hq, ↓reduceIte]
    rw [add_comm]
    congr 1
    · by_cases h1 : r + 1 < m
      · have h2 : 0 < m - 1 - r := by omega
        simp only [h1, h2, ↓reduceDIte]
        rw [show (⟨m - 1 - (r + 1), by omega⟩ : Fin m) = ⟨(m - 1 - r) - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      · have h2 : ¬ (0 < m - 1 - r) := by omega
        simp only [h1, h2, ↓reduceDIte]
    · by_cases h1 : 0 < r
      · have h2 : (m - 1 - r) + 1 < m := by omega
        simp only [h1, h2, ↓reduceDIte]
        rw [show (⟨m - 1 - (r - 1), by omega⟩ : Fin m) = ⟨(m - 1 - r) + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      · have h2 : ¬ ((m - 1 - r) + 1 < m) := by omega
        simp only [h1, h2, ↓reduceDIte]

private def foldEval {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x y : ℤ) : ZMod 2 :=
  match foldCoord m x, foldCoord n y with
  | some u, some v => A u v
  | _, _ => 0

private lemma foldEval_some_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {x y : ℤ} {v : Fin n} (hy : foldCoord n y = some v) :
    foldEval A x y = (foldCoord m x).elim 0 (fun u ↦ A u v) := by
  cases h : foldCoord m x <;> simp [foldEval, h, hy]

private lemma foldEval_some_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {x y : ℤ} {u : Fin m} (hx : foldCoord m x = some u) :
    foldEval A x y = (foldCoord n y).elim 0 (fun v ↦ A u v) := by
  cases h : foldCoord n y <;> simp [foldEval, h, hx]

private lemma foldEval_closedSum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hsum : ∀ (i : Fin m) (j : Fin n), closedRectSum A i j = 0) (x y : ℤ) :
    foldEval A x y + foldEval A (x - 1) y + foldEval A (x + 1) y +
      foldEval A x (y - 1) + foldEval A x (y + 1) = 0 := by
  cases hx : foldCoord m x with
  | none =>
    cases hy : foldCoord n y with
    | none => simp [foldEval, hx, hy]
    | some v =>
      have hwall : foldCoord m (x - 1) = foldCoord m (x + 1) := foldCoord_wall hm hx
      have h1 : foldEval A x y = 0 := by simp [foldEval, hx]
      have h2 : foldEval A x (y - 1) = 0 := by simp [foldEval, hx]
      have h3 : foldEval A x (y + 1) = 0 := by simp [foldEval, hx]
      have h4 : foldEval A (x - 1) y = foldEval A (x + 1) y := by simp [foldEval, hwall]
      rw [h1, h2, h3, h4, zero_add, add_zero, add_zero]
      exact zmod2_add_self _
  | some u =>
    cases hy : foldCoord n y with
    | none =>
      have hwall : foldCoord n (y - 1) = foldCoord n (y + 1) := foldCoord_wall hn hy
      have h1 : foldEval A x y = 0 := by simp [foldEval, hy]
      have h2 : foldEval A (x - 1) y = 0 := by simp [foldEval, hy]
      have h3 : foldEval A (x + 1) y = 0 := by simp [foldEval, hy]
      have h4 : foldEval A x (y - 1) = foldEval A x (y + 1) := by simp [foldEval, hwall]
      rw [h1, h2, h3, h4, zero_add, zero_add, zero_add]
      exact zmod2_add_self _
    | some v =>
      have hxy : foldEval A x y = A u v := by simp [foldEval, hx, hy]
      have hx_nbr : foldEval A (x - 1) y + foldEval A (x + 1) y =
          (if h0 : 0 < u.val then A ⟨u.val - 1, by omega⟩ v else 0) +
            (if h1 : u.val + 1 < m then A ⟨u.val + 1, h1⟩ v else 0) := by
        rw [foldEval_some_right A hy, foldEval_some_right A hy]
        exact foldCoord_some_neighbors hx (fun u' ↦ A u' v)
      have hy_nbr : foldEval A x (y - 1) + foldEval A x (y + 1) =
          (if h2 : 0 < v.val then A u ⟨v.val - 1, by omega⟩ else 0) +
            (if h3 : v.val + 1 < n then A u ⟨v.val + 1, h3⟩ else 0) := by
        rw [foldEval_some_left A hx, foldEval_some_left A hx]
        exact foldCoord_some_neighbors hy (fun v' ↦ A u v')
      calc
        foldEval A x y + foldEval A (x - 1) y + foldEval A (x + 1) y +
            foldEval A x (y - 1) + foldEval A x (y + 1)
            = foldEval A x y + (foldEval A (x - 1) y + foldEval A (x + 1) y) +
                (foldEval A x (y - 1) + foldEval A x (y + 1)) := by ring
        _ = closedRectSum A u v := by
              rw [hxy, hx_nbr, hy_nbr, closedRectSum_def]
              ring
        _ = 0 := hsum u v

private lemma foldEval_natCast {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (i : Fin (p * (m + 1) - 1)) (j : Fin (q * (n + 1) - 1)) :
    foldEval A (i.val : ℤ) (j.val : ℤ) = reflectTile A p q i j := by
  rw [foldEval, foldCoord_natCast, foldCoord_natCast, reflectTile_apply]
  split_ifs with hr hs <;> rfl

/-- Rectangular reflection tiling preserves `PaperLib.Combinatorics.LightsOut.IsNullspaceMatrix`
for all `p, q ≥ 1`. -/
theorem IsNullspaceMatrix.reflectTile {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod 2)} (hA : IsNullspaceMatrix A)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsNullspaceMatrix (_root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q) := by
  obtain ⟨hm, hn⟩ := pos_of_isNullspaceMatrix hA
  refine ⟨?_, ?_⟩
  · intro hzero
    apply hA.1
    ext i₀ j₀
    have hi₀ : i₀.val < p * (m + 1) - 1 := by
      have h1 : m ≤ p * (m + 1) - 1 := by
        have hpm : m + 1 ≤ p * (m + 1) := by simpa using Nat.mul_le_mul_right (m + 1) hp
        omega
      omega
    have hj₀ : j₀.val < q * (n + 1) - 1 := by
      have h1 : n ≤ q * (n + 1) - 1 := by
        have hqn : n + 1 ≤ q * (n + 1) := by simpa using Nat.mul_le_mul_right (n + 1) hq
        omega
      omega
    have hentry :
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q ⟨i₀.val, hi₀⟩ ⟨j₀.val, hj₀⟩ =
            0 := by
      rw [hzero]
      rfl
    have hdiv_i : i₀.val / (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod_i : i₀.val % (m + 1) = i₀.val := Nat.mod_eq_of_lt (by omega)
    have hdiv_j : j₀.val / (n + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod_j : j₀.val % (n + 1) = j₀.val := Nat.mod_eq_of_lt (by omega)
    rw [reflectTile_apply] at hentry
    simp only [hdiv_i, hmod_i, i₀.isLt, hdiv_j, hmod_j, j₀.isLt, ↓reduceDIte] at hentry
    simp only [reflectIdx_even (by decide : Even 0)] at hentry
    exact hentry
  · intro i j
    have hcur :
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q i j =
          foldEval A (i.val : ℤ) (j.val : ℤ) :=
      (foldEval_natCast A i j).symm
    have hup : (if h0 : 0 < i.val then
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q ⟨i.val - 1, by omega⟩ j else 0) =
        foldEval A ((i.val : ℤ) - 1) (j.val : ℤ) := by
      split_ifs with h0
      · have hcast : (((⟨i.val - 1, by omega⟩ : Fin (p * (m + 1) - 1)).val : ℤ)) =
            (i.val : ℤ) - 1 := by
          dsimp
          omega
        rw [← foldEval_natCast, hcast]
      · have hi0 : i.val = 0 := by omega
        rw [hi0]
        simp [foldEval, foldCoord_neg_one]
    have hdown : (if h1 : i.val + 1 < p * (m + 1) - 1 then
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q ⟨i.val + 1, h1⟩ j else 0) =
        foldEval A ((i.val : ℤ) + 1) (j.val : ℤ) := by
      split_ifs with h1
      · have hcast : (((⟨i.val + 1, h1⟩ : Fin (p * (m + 1) - 1)).val : ℤ)) =
            (i.val : ℤ) + 1 := rfl
        rw [← foldEval_natCast, hcast]
      · have hcast : (i.val : ℤ) + 1 = ((p * (m + 1) - 1 : ℕ) : ℤ) := by omega
        rw [hcast, foldEval, foldCoord_block_end hp]
    have hleft : (if h2 : 0 < j.val then
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q i ⟨j.val - 1, by omega⟩ else 0) =
        foldEval A (i.val : ℤ) ((j.val : ℤ) - 1) := by
      split_ifs with h2
      · have hcast : (((⟨j.val - 1, by omega⟩ : Fin (q * (n + 1) - 1)).val : ℤ)) =
            (j.val : ℤ) - 1 := by
          dsimp
          omega
        rw [← foldEval_natCast, hcast]
      · have hj0 : j.val = 0 := by omega
        rw [hj0]
        simp [foldEval, foldCoord_neg_one]
    have hright : (if h3 : j.val + 1 < q * (n + 1) - 1 then
        _root_.PaperLib.Combinatorics.LightsOut.reflectTile A p q i ⟨j.val + 1, h3⟩ else 0) =
        foldEval A (i.val : ℤ) ((j.val : ℤ) + 1) := by
      split_ifs with h3
      · have hcast : (((⟨j.val + 1, h3⟩ : Fin (q * (n + 1) - 1)).val : ℤ)) =
            (j.val : ℤ) + 1 := rfl
        rw [← foldEval_natCast, hcast]
      · have hcast : (j.val : ℤ) + 1 = ((q * (n + 1) - 1 : ℕ) : ℤ) := by omega
        rw [hcast, foldEval, foldCoord_block_end hq]
        cases foldCoord m (i.val : ℤ) <;> rfl
    rw [closedRectSum_def, hcur, hup, hdown, hleft, hright]
    exact foldEval_closedSum hm hn hA.2 (i.val : ℤ) (j.val : ℤ)

/-- Rectangular reflection tiling preserves
`PaperLib.Combinatorics.LightsOut.ExistsNullspaceMatrix` for all `p, q ≥ 1`. -/
theorem existsNullspaceMatrix_mul_of_existsNullspaceMatrix {m n p q : ℕ}
    (h : ExistsNullspaceMatrix m n) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ExistsNullspaceMatrix (p * (m + 1) - 1) (q * (n + 1) - 1) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨reflectTile A p q, hA.reflectTile hp hq⟩

end ReflectionTiling

section SmallGrids

private def tridiagMulVecComp (n : ℕ) (v : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ ∑ j : Fin n, (if ((i : ℤ) - j).natAbs ≤ 1 then (1 : ZMod 2) else 0) * v j

private lemma tridiagOne_mulVec_eq_comp (n : ℕ) (v : Fin n → ZMod 2) :
    tridiagOne n *ᵥ v = tridiagMulVecComp n v := by
  ext i
  simp [Matrix.mulVec, dotProduct, tridiagOne_apply, tridiagMulVecComp]

private def rowSeqComp (n : ℕ) (w : Fin n → ZMod 2) : ℕ → (Fin n → ZMod 2)
  | 0 => 0
  | 1 => w
  | k + 2 => tridiagMulVecComp n (rowSeqComp n w (k + 1)) + rowSeqComp n w k

private lemma rowSeq_eq_comp (n : ℕ) (w : Fin n → ZMod 2) (k : ℕ) :
    rowSeq n w k = rowSeqComp n w k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [rowSeq_add_two, rowSeqComp, ih1, ih0, tridiagOne_mulVec_eq_comp]

/-- Concrete `1 × 2` binary nullspace matrix `![![1, 1]]` over $\mathbb{F}_2$. -/
@[expose] def gridNullspaceOneTwo : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 1]]

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo`. -/
lemma gridNullspaceOneTwo_def :
    gridNullspaceOneTwo = Matrix.of ![![1, 1]] :=
  rfl

/-- Entrywise evaluation of `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo`. -/
@[simp, grind =]
lemma gridNullspaceOneTwo_apply (i : Fin 1) (j : Fin 2) :
    gridNullspaceOneTwo i j = ![![1, 1]] i j :=
  rfl

/-- `PaperLib.Combinatorics.LightsOut.gridNullspaceOneTwo` is a `1 × 2` nullspace matrix. -/
theorem isNullspaceMatrix_gridNullspaceOneTwo : IsNullspaceMatrix gridNullspaceOneTwo := by
  decide

/-- Positive witness: `ExistsNullspaceMatrix 1 2`. -/
theorem existsNullspaceMatrix_one_two : ExistsNullspaceMatrix 1 2 :=
  ⟨gridNullspaceOneTwo, isNullspaceMatrix_gridNullspaceOneTwo⟩

/-- Positive witness: `ExistsNullspaceMatrix 2 1`. -/
theorem existsNullspaceMatrix_two_one : ExistsNullspaceMatrix 2 1 :=
  (existsNullspaceMatrix_comm 1 2).mp existsNullspaceMatrix_one_two

/-- Concrete `4 × 4` binary nullspace matrix over $\mathbb{F}_2$. -/
@[expose] def gridNullspaceFourFour : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1]]

/-- Definitional unfolding of `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour`. -/
lemma gridNullspaceFourFour_def :
    gridNullspaceFourFour =
      Matrix.of ![![0, 1, 0, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1]] :=
  rfl

/-- Entrywise evaluation of `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour`. -/
@[simp, grind =]
lemma gridNullspaceFourFour_apply (i j : Fin 4) :
    gridNullspaceFourFour i j =
      ![![0, 1, 0, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 1]] i j :=
  rfl

/-- `PaperLib.Combinatorics.LightsOut.gridNullspaceFourFour` is a `4 × 4` nullspace matrix. -/
theorem isNullspaceMatrix_gridNullspaceFourFour : IsNullspaceMatrix gridNullspaceFourFour := by
  decide

/-- Positive witness: `ExistsNullspaceMatrix 4 4`. -/
theorem existsNullspaceMatrix_four_four : ExistsNullspaceMatrix 4 4 :=
  ⟨gridNullspaceFourFour, isNullspaceMatrix_gridNullspaceFourFour⟩

/-- Positive witness by reflection tiling: `ExistsNullspaceMatrix 3 2`. -/
theorem existsNullspaceMatrix_three_two : ExistsNullspaceMatrix 3 2 :=
  existsNullspaceMatrix_mul_of_existsNullspaceMatrix existsNullspaceMatrix_one_two
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)

/-- Positive witness by reflection tiling: `ExistsNullspaceMatrix 3 5`. -/
theorem existsNullspaceMatrix_three_five : ExistsNullspaceMatrix 3 5 :=
  existsNullspaceMatrix_mul_of_existsNullspaceMatrix existsNullspaceMatrix_one_two
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)

/-- Negative witness: no `3 × 3` nullspace matrix exists. -/
theorem not_existsNullspaceMatrix_three_three : ¬ ExistsNullspaceMatrix 3 3 := by
  rw [existsNullspaceMatrix_iff_exists_nonzero_rowSeq_eq_zero (by decide)]
  simp only [rowSeq_eq_comp]
  decide

end SmallGrids

end PaperLib.Combinatorics.LightsOut
