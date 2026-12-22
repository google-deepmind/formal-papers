module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.NeighborClosure
import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.ForbiddenSubgraph
public import PaperLib.Combinatorics.Grid.RectGrid

/-!
# Grid Degrees, Boundaries, Corners, Fibers, and Reflections for Bootstrap Percolation

Structural foundations on finite rectangular grid graphs $\Gamma_{n, m} = P_n \mathbin{\square} P_m$
(`Combinatorics.Grid.rectGridGraph`): exact vertex degree formulas, boundary and corner
characterizations, forced membership of corners in $3$-percolating sets, row and column fibers,
column cardinality decomposition, and grid reflection symmetries.

## Main definitions

- `PaperLib.Combinatorics.Grid.isGridBoundary`, `PaperLib.Combinatorics.Grid.isGridCorner`:
  boundary ($\deg \le 3$) and corner ($\deg \le 2$) vertex predicates on
  `Combinatorics.Grid.rectGridGraph n m`.
- `PaperLib.Combinatorics.Grid.gridRow`, `PaperLib.Combinatorics.Grid.gridCol`,
  `PaperLib.Combinatorics.Grid.gridRowFinset`, `PaperLib.Combinatorics.Grid.gridColFinset`:
  row and column fibers as sets and finsets.
- `PaperLib.Combinatorics.Grid.rectGridRevRowIso`,
  `PaperLib.Combinatorics.Grid.rectGridRevColIso`:
  vertical and horizontal reflection graph automorphisms of `Combinatorics.Grid.rectGridGraph n m`.

## Main results

- `PaperLib.Combinatorics.Grid.degree_pathGraph`,
  `PaperLib.Combinatorics.Grid.degree_rectGridGraph`,
  `PaperLib.Combinatorics.Grid.degree_rectGridGraph_le_four`:
  exact vertex degree formulas on path graphs and finite rectangular grids.
- `PaperLib.Combinatorics.Grid.isGridBoundary_iff`,
  `PaperLib.Combinatorics.Grid.degree_rectGridGraph_eq_four_iff`,
  `PaperLib.Combinatorics.Grid.isGridCorner_iff_of_two_le`,
  `PaperLib.Combinatorics.Grid.isGridCorner_mem_of_isPercolatingSet`:
  coordinate characterizations of boundary and corner vertices and forced membership of corners in
  every $3$-percolating set.
- `PaperLib.Combinatorics.Grid.card_eq_sum_inter_gridColFinset`:
  column cardinality decomposition for finite vertex subsets.
- `PaperLib.Combinatorics.Grid.isGridBoundary_revRow_iff`,
  `PaperLib.Combinatorics.Grid.isGridBoundary_revCol_iff`:
  invariance of grid boundary membership under reflection automorphisms.

## References

- A. E. Holroyd, *Sharp metastability threshold for two-dimensional bootstrap percolation*,
  Probab. Theory Related Fields (2003), DOI: `10.1007/s00440-002-0239-x`.
- R. Morris, *Minimal Percolating Sets in Bootstrap Percolation*,
  Electron. J. Combin. (2009), DOI: `10.37236/91`.
- F. Benevides, M. Przykucki, *Maximum Percolation Time in Two-Dimensional Bootstrap Percolation*,
  SIAM J. Discrete Math. (2015), DOI: `10.1137/130941584`.
- B. Bollobás, *Modern Graph Theory*, Springer (1998), DOI: `10.1007/978-1-4612-0619-4`.
- B. Bollobás, O. Riordan, *Percolation*, Cambridge University Press (2006),
  DOI: `10.1017/cbo9781139167383`.
- J. A. Bondy, U. S. R. Murty, *Graph Theory*, Springer (2007),
  DOI: `10.1007/978-1-84628-970-5`.
* Jaka Hedžet, Michael A. Henning, *$3$-Neighbor bootstrap percolation on grids*,
  arXiv:2307.14033 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.Grid

open _root_.Combinatorics.Grid _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Grid Degrees, Boundaries, Corners, Fibers, and Reflections -/

section GridBoundary

/-- Explicit formula for the degree of a vertex `x : Fin n` in `SimpleGraph.pathGraph n`. -/
theorem degree_pathGraph (n : ℕ) (x : Fin n) :
    (pathGraph n).degree x =
      (if 0 < x.val then 1 else 0) + (if x.val + 1 < n then 1 else 0) := by
  classical
  let s₁ : Finset (Fin n) := if h : 0 < x.val then {⟨x.val - 1, by omega⟩} else ∅
  let s₂ : Finset (Fin n) := if h : x.val + 1 < n then {⟨x.val + 1, h⟩} else ∅
  have hdisj : Disjoint s₁ s₂ := by
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    dsimp only [s₁, s₂] at hy₁ hy₂
    split_ifs at hy₁ hy₂ with h1 h2
    · rw [Finset.mem_singleton] at hy₁ hy₂
      have := congrArg Fin.val (hy₁.symm.trans hy₂)
      dsimp at this
      omega
    all_goals simp at hy₁ hy₂
  have hnf : (pathGraph n).neighborFinset x = s₁ ∪ s₂ := by
    ext y
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union, s₁, s₂]
    by_cases h1 : 0 < x.val <;> by_cases h2 : x.val + 1 < n <;> simp only [h1, h2, ↓reduceDIte,
      Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
    · constructor
      · rintro (h | h)
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · exact Or.inl (Fin.ext (by dsimp; omega))
      · rintro (hy | hy)
        · right; have := congrArg Fin.val hy; dsimp at this; omega
        · left; have := congrArg Fin.val hy; dsimp at this; omega
    · constructor
      · rintro (h | h)
        · exfalso; exact h2 (h ▸ y.isLt)
        · exact Fin.ext (by dsimp; omega)
      · intro hy; right; have := congrArg Fin.val hy; dsimp at this; omega
    · constructor
      · rintro (h | h)
        · exact Fin.ext (by dsimp; omega)
        · omega
      · intro hy; left; have := congrArg Fin.val hy; dsimp at this; omega
    · constructor
      · rintro (h | h)
        · exact False.elim (h2 (h ▸ y.isLt))
        · omega
      · exact False.elim
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj]
  congr 1
  · dsimp only [s₁]; split_ifs <;> simp
  · dsimp only [s₂]; split_ifs <;> simp

/-- Explicit degree formula for `Combinatorics.Grid.rectGridGraph n m`. -/
theorem degree_rectGridGraph (n m : ℕ) (v : Fin n × Fin m) :
    (rectGridGraph n m).degree v =
      (if 0 < v.1.val then 1 else 0) + (if v.1.val + 1 < n then 1 else 0) +
        (if 0 < v.2.val then 1 else 0) + (if v.2.val + 1 < m then 1 else 0) := by
  classical
  have hset : (rectGridGraph n m).neighborSet v = (pathGraph n □ pathGraph m).neighborSet v := by
    ext w; simp [rectGridGraph_eq_boxProd]
  have heq : ↑((rectGridGraph n m).neighborSet v) ≃ ↑((pathGraph n □ pathGraph m).neighborSet v) :=
    { toFun := fun z ↦ ⟨z.val, hset ▸ z.property⟩
      invFun := fun z ↦ ⟨z.val, hset.symm ▸ z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdeg : (rectGridGraph n m).degree v = (pathGraph n □ pathGraph m).degree v := by
    simp only [← _root_.SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr heq
  rw [hdeg, _root_.SimpleGraph.degree_boxProd, degree_pathGraph, degree_pathGraph]
  omega

/-- Every vertex of `Combinatorics.Grid.rectGridGraph n m` has degree at most `4`. -/
theorem degree_rectGridGraph_le_four (n m : ℕ) (v : Fin n × Fin m) :
    (rectGridGraph n m).degree v ≤ 4 := by
  rw [degree_rectGridGraph]
  split_ifs <;> omega

/-- A vertex `v` of `rectGridGraph n m` is a **boundary vertex** if
`(rectGridGraph n m).degree v ≤ 3`. -/
def isGridBoundary {n m : ℕ} (v : Fin n × Fin m) : Prop :=
  (rectGridGraph n m).degree v ≤ 3

lemma isGridBoundary_def {n m : ℕ} (v : Fin n × Fin m) :
    isGridBoundary v = ((rectGridGraph n m).degree v ≤ 3) := by rfl

/-- Coordinate characterization of boundary vertices in `Combinatorics.Grid.rectGridGraph n m`. -/
@[simp, grind =]
lemma isGridBoundary_iff {n m : ℕ} {v : Fin n × Fin m} :
    isGridBoundary v ↔ v.1.val = 0 ∨ v.1.val + 1 = n ∨ v.2.val = 0 ∨ v.2.val + 1 = m := by
  rw [isGridBoundary_def, degree_rectGridGraph]
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  split_ifs <;> omega

/-- Decidability of `PaperLib.Combinatorics.Grid.isGridBoundary` via its coordinate
characterization. -/
instance instDecidableIsGridBoundary {n m : ℕ} (v : Fin n × Fin m) :
    Decidable (isGridBoundary v) :=
  decidable_of_iff' (v.1.val = 0 ∨ v.1.val + 1 = n ∨ v.2.val = 0 ∨ v.2.val + 1 = m)
    isGridBoundary_iff

/-- A vertex of `rectGridGraph n m` has degree `4` if and only if it is not a boundary vertex. -/
lemma degree_rectGridGraph_eq_four_iff {n m : ℕ} {v : Fin n × Fin m} :
    (rectGridGraph n m).degree v = 4 ↔ ¬ isGridBoundary v := by
  have hle := degree_rectGridGraph_le_four n m v
  rw [isGridBoundary_def]
  omega

/-- A vertex `v` of `rectGridGraph n m` is a **corner vertex** if
`(rectGridGraph n m).degree v ≤ 2`. -/
def isGridCorner {n m : ℕ} (v : Fin n × Fin m) : Prop :=
  (rectGridGraph n m).degree v ≤ 2

lemma isGridCorner_def {n m : ℕ} (v : Fin n × Fin m) :
    isGridCorner v = ((rectGridGraph n m).degree v ≤ 2) := by rfl

lemma isGridCorner.isGridBoundary {n m : ℕ} {v : Fin n × Fin m} (hv : isGridCorner v) :
    isGridBoundary v :=
  le_trans hv (by decide)

/-- When `2 ≤ n` and `2 ≤ m`, a vertex is a corner iff both coordinates are extremal. -/
lemma isGridCorner_iff_of_two_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {v : Fin n × Fin m} :
    isGridCorner v ↔ (v.1.val = 0 ∨ v.1.val + 1 = n) ∧ (v.2.val = 0 ∨ v.2.val + 1 = m) := by
  rw [isGridCorner_def, degree_rectGridGraph]
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  split_ifs <;> omega

/-- Every corner vertex belongs to every $3$-percolating set of `rectGridGraph n m`. -/
theorem isGridCorner_mem_of_isPercolatingSet {n m : ℕ} {v : Fin n × Fin m} {A : Set (Fin n × Fin m)}
    (hv : isGridCorner v) (hA : IsPercolatingSet (rectGridGraph n m) 3 A) : v ∈ A :=
  mem_of_degree_lt_of_isPercolatingSet (Nat.lt_succ_of_le hv) hA

/-- Row fiber $\{i\} \times \mathrm{Fin}\,m$ as a vertex set in `rectGridGraph n m`. -/
def gridRow {n m : ℕ} (i : Fin n) : Set (Fin n × Fin m) := {v | v.1 = i}

lemma gridRow_def {n m : ℕ} (i : Fin n) : gridRow (m := m) i = {v | v.1 = i} := by rfl

/-- Column fiber $\mathrm{Fin}\,n \times \{j\}$ as a vertex set in `rectGridGraph n m`. -/
def gridCol {n m : ℕ} (j : Fin m) : Set (Fin n × Fin m) := {v | v.2 = j}

lemma gridCol_def {n m : ℕ} (j : Fin m) : gridCol (n := n) j = {v | v.2 = j} := by rfl

@[simp, grind =]
lemma mem_gridRow {n m : ℕ} {i : Fin n} {v : Fin n × Fin m} : v ∈ gridRow (m := m) i ↔ v.1 = i :=
  Iff.rfl

@[simp, grind =]
lemma mem_gridCol {n m : ℕ} {j : Fin m} {v : Fin n × Fin m} : v ∈ gridCol (n := n) j ↔ v.2 = j :=
  Iff.rfl

/-- Row fiber $\{i\} \times \mathrm{Fin}\,m$ as a finset in `Fin n × Fin m`. -/
def gridRowFinset {n m : ℕ} (i : Fin n) : Finset (Fin n × Fin m) :=
  Finset.univ.map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩

lemma gridRowFinset_def {n m : ℕ} (i : Fin n) :
    gridRowFinset (m := m) i =
      Finset.univ.map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Column fiber $\mathrm{Fin}\,n \times \{j\}$ as a finset in `Fin n × Fin m`. -/
def gridColFinset {n m : ℕ} (j : Fin m) : Finset (Fin n × Fin m) :=
  Finset.univ.map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩

lemma gridColFinset_def {n m : ℕ} (j : Fin m) :
    gridColFinset (n := n) j =
      Finset.univ.map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by rfl

@[simp, norm_cast]
lemma coe_gridRowFinset {n m : ℕ} (i : Fin n) :
    (gridRowFinset (m := m) i : Set (Fin n × Fin m)) = gridRow i := by
  ext ⟨a, b⟩
  simp only [gridRowFinset, Finset.coe_map, Set.mem_image,
    Finset.coe_univ, Set.mem_univ, true_and, mem_gridRow]
  exact ⟨fun ⟨j, hj⟩ ↦ (Prod.mk.inj hj).1.symm, fun h ↦ ⟨b, Prod.ext h.symm rfl⟩⟩

@[simp, norm_cast]
lemma coe_gridColFinset {n m : ℕ} (j : Fin m) :
    (gridColFinset (n := n) j : Set (Fin n × Fin m)) = gridCol j := by
  ext ⟨a, b⟩
  simp only [gridColFinset, Finset.coe_map, Set.mem_image,
    Finset.coe_univ, Set.mem_univ, true_and, mem_gridCol]
  exact ⟨fun ⟨i, hi⟩ ↦ (Prod.mk.inj hi).2.symm, fun h ↦ ⟨a, Prod.ext rfl h.symm⟩⟩

@[simp, grind =]
lemma mem_gridRowFinset {n m : ℕ} {i : Fin n} {v : Fin n × Fin m} :
    v ∈ gridRowFinset (m := m) i ↔ v.1 = i := by
  rw [← Finset.mem_coe, coe_gridRowFinset, mem_gridRow]

@[simp, grind =]
lemma mem_gridColFinset {n m : ℕ} {j : Fin m} {v : Fin n × Fin m} :
    v ∈ gridColFinset (n := n) j ↔ v.2 = j := by
  rw [← Finset.mem_coe, coe_gridColFinset, mem_gridCol]

@[simp]
lemma card_gridRowFinset {n m : ℕ} (i : Fin n) : (gridRowFinset (m := m) i).card = m := by
  simp [gridRowFinset]

@[simp]
lemma card_gridColFinset {n m : ℕ} (j : Fin m) : (gridColFinset (n := n) j).card = n := by
  simp [gridColFinset]

lemma disjoint_gridColFinset {n m : ℕ} {j₁ j₂ : Fin m} (h : j₁ ≠ j₂) :
    Disjoint (gridColFinset (n := n) j₁) (gridColFinset (n := n) j₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_gridColFinset] at hv₁ hv₂
  exact h (hv₁.symm.trans hv₂)

/-- Column decomposition of the cardinality of a subset `S : Finset (Fin n × Fin m)`. -/
theorem card_eq_sum_inter_gridColFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    S.card = ∑ j : Fin m, (S ∩ gridColFinset j).card := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      fun j ↦ S ∩ gridColFinset j :=
    fun j₁ _ j₂ _ hne ↦
      (disjoint_gridColFinset hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext v
  simp

/-- Vertical reflection graph automorphism `(i, j) ↦ (Fin.rev i, j)` on `rectGridGraph n m`. -/
def rectGridRevRowIso (n m : ℕ) : rectGridGraph n m ≃g rectGridGraph n m where
  toFun v := (Fin.rev v.1, v.2)
  invFun v := (Fin.rev v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj_iff, Fin.rev_inj, Fin.val_rev]
    have hu := u.1.isLt
    have hv := v.1.isLt
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact Or.inl ⟨h1, h2⟩
    · right; refine ⟨h2, ?_⟩; omega
    · exact Or.inl ⟨h1, h2⟩
    · right; refine ⟨h2, ?_⟩; omega

lemma rectGridRevRowIso_def (n m : ℕ) :
    (rectGridRevRowIso n m).toFun = fun v ↦ (Fin.rev v.1, v.2) := by rfl

@[simp, grind =]
lemma rectGridRevRowIso_apply {n m : ℕ} (v : Fin n × Fin m) :
    rectGridRevRowIso n m v = (Fin.rev v.1, v.2) := by rfl

@[grind =]
lemma rectGridRevRowIso_symm_apply {n m : ℕ} (v : Fin n × Fin m) :
    (rectGridRevRowIso n m).symm v = (Fin.rev v.1, v.2) := by rfl

@[simp]
lemma rectGridRevRowIso_symm (n m : ℕ) :
    (rectGridRevRowIso n m).symm = rectGridRevRowIso n m := by rfl

lemma isGridBoundary_revRow_iff {n m : ℕ} (v : Fin n × Fin m) :
    isGridBoundary (rectGridRevRowIso n m v) ↔ isGridBoundary v := by
  simp only [isGridBoundary_def, rectGridRevRowIso_apply]
  change (rectGridGraph n m).degree (rectGridRevRowIso n m v) ≤ 3 ↔ _
  rw [(rectGridRevRowIso n m).degree_eq v]

/-- Horizontal reflection graph automorphism `(i, j) ↦ (i, Fin.rev j)` on `rectGridGraph n m`. -/
def rectGridRevColIso (n m : ℕ) : rectGridGraph n m ≃g rectGridGraph n m where
  toFun v := (v.1, Fin.rev v.2)
  invFun v := (v.1, Fin.rev v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, rectGridGraph_adj_iff, Fin.rev_inj, Fin.val_rev]
    have hu := u.2.isLt
    have hv := v.2.isLt
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · left; refine ⟨h1, ?_⟩; omega
    · exact Or.inr ⟨h2, h1⟩
    · left; refine ⟨h1, ?_⟩; omega
    · exact Or.inr ⟨h2, h1⟩

lemma rectGridRevColIso_def (n m : ℕ) :
    (rectGridRevColIso n m).toFun = fun v ↦ (v.1, Fin.rev v.2) := by rfl

@[simp, grind =]
lemma rectGridRevColIso_apply {n m : ℕ} (v : Fin n × Fin m) :
    rectGridRevColIso n m v = (v.1, Fin.rev v.2) := by rfl

@[grind =]
lemma rectGridRevColIso_symm_apply {n m : ℕ} (v : Fin n × Fin m) :
    (rectGridRevColIso n m).symm v = (v.1, Fin.rev v.2) := by rfl

@[simp]
lemma rectGridRevColIso_symm (n m : ℕ) :
    (rectGridRevColIso n m).symm = rectGridRevColIso n m := by rfl

lemma isGridBoundary_revCol_iff {n m : ℕ} (v : Fin n × Fin m) :
    isGridBoundary (rectGridRevColIso n m v) ↔ isGridBoundary v := by
  simp only [isGridBoundary_def, rectGridRevColIso_apply]
  change (rectGridGraph n m).degree (rectGridRevColIso n m v) ≤ 3 ↔ _
  rw [(rectGridRevColIso n m).degree_eq v]

end GridBoundary

end PaperLib.Combinatorics.Grid
