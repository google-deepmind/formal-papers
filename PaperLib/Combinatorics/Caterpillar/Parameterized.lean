module

public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Parameterized Caterpillars

Reusable Layer-3 construction and structural API for **parameterized caterpillars**
$\mathrm{Cat}(p_0, \dots, p_{r-1})$ on canonical Mathlib `SimpleGraph` carriers: a spine path
`pathGraph r` on `Fin r` with `p i` pendant leaves attached to each spine vertex `i : Fin r`.
This unifies stars (`r = 1`), double stars (`r = 2`), uniform path coronas `P_r ∘ K̄_n` (`p`
constant), and arbitrary finite caterpillars with prescribed leaf counts along the spine.

## Main declarations

- **Construction & adjacency API**: `SimpleGraph.caterpillarGraph`,
  `SimpleGraph.caterpillarGraph_def`, `SimpleGraph.caterpillarGraph_adj_inl_inl`,
  `SimpleGraph.caterpillarGraph_adj_inl_inr`, `SimpleGraph.caterpillarGraph_adj_inr_inl`,
  `SimpleGraph.caterpillarGraph_adj_inr_inr`, `SimpleGraph.instDecidableRelCaterpillarGraphAdj`.
- **Degrees, leaves, and non-leaves**: `SimpleGraph.isLeaf_caterpillarGraph_inr`,
  `SimpleGraph.degree_caterpillarGraph_inr`, `SimpleGraph.degree_caterpillarGraph_inl`,
  `SimpleGraph.degree_caterpillarGraph_inl_of_eq_one`,
  `SimpleGraph.degree_caterpillarGraph_inl_of_endpoint`,
  `SimpleGraph.degree_caterpillarGraph_inl_of_interior`,
  `SimpleGraph.isLeaf_caterpillarGraph_inl_iff`,
  `SimpleGraph.isNonLeaf_caterpillarGraph_inl_iff`,
  `SimpleGraph.isNonLeaf_caterpillarGraph_inl`.
- **Connectivity, acyclicity, and caterpillar structure**:
  `SimpleGraph.connected_caterpillarGraph`, `SimpleGraph.isAcyclic_caterpillarGraph`,
  `SimpleGraph.isTree_caterpillarGraph`, `SimpleGraph.isCaterpillarForest_caterpillarGraph`,
  `SimpleGraph.isCaterpillar_caterpillarGraph`,
  `SimpleGraph.isCompleteCaterpillar_caterpillarGraph`.
- **Cardinalities, leaf/non-leaf counts, and spine degree sum**:
  `SimpleGraph.card_caterpillarGraph_vertex`, `SimpleGraph.card_edgeFinset_caterpillarGraph`,
  `SimpleGraph.ncard_edgeSet_caterpillarGraph`, `SimpleGraph.leafSet_caterpillarGraph`,
  `SimpleGraph.setOf_isNonLeaf_caterpillarGraph`, `SimpleGraph.leafNeighbors_caterpillarGraph_inl`,
  `SimpleGraph.ncard_leafNeighbors_caterpillarGraph_inl`,
  `SimpleGraph.ncard_leafSet_caterpillarGraph`, `SimpleGraph.ncard_isNonLeaf_caterpillarGraph`,
  `SimpleGraph.sum_degree_inl_caterpillarGraph`.
- **Bridges to stars, double stars, and coronas**:
  `SimpleGraph.caterpillarGraphOneIsoStarGraph`,
  `SimpleGraph.caterpillarGraphTwoIsoDoubleStar`,
  `SimpleGraph.caterpillarGraphConstIsoCoronaBot`.
- **Nontrivial positive, negative, and sharpness witnesses**:
  `SimpleGraph.exists_caterpillarGraph_adj_nontrivial`,
  `SimpleGraph.exists_not_caterpillarGraph_adj_nontrivial`,
  `SimpleGraph.isCompleteCaterpillar_caterpillarGraph_one_one`,
  `SimpleGraph.not_isCompleteCaterpillar_caterpillarGraph_one_zero`,
  `SimpleGraph.not_isCompleteCaterpillar_caterpillarGraph_one_zero_one`,
  `SimpleGraph.isLeaf_caterpillarGraph_one_one_inl`,
  `SimpleGraph.isLeaf_caterpillarGraph_zero_one_inl`.

## References

* Devsi Bantva, Samir Vaidya, *Hamiltonian chromatic number of trees*, arXiv:2012.07375 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Construction and Adjacency API -/

section Definition

/-- The **parameterized caterpillar** $\mathrm{Cat}(p_0, \dots, p_{r-1})$ on
`Fin r ⊕ (Σ i : Fin r, Fin (p i))`: the spine `Sum.inl '' Set.univ` carries `pathGraph r`, each
pendant vertex `Sum.inr ⟨i, k⟩` is adjacent solely to its spine vertex `Sum.inl i`, and pendant
vertices are pairwise non-adjacent. -/
def caterpillarGraph {r : ℕ} (p : Fin r → ℕ) :
    SimpleGraph (Fin r ⊕ (Σ i : Fin r, Fin (p i))) where
  Adj
    | .inl i, .inl j => (pathGraph r).Adj i j
    | .inl i, .inr x => i = x.1
    | .inr x, .inl j => x.1 = j
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ => fun h ↦ h.symm
    | .inr _, .inl _ => fun h ↦ h.symm
    | .inr _, .inr _ => fun h ↦ h
  loopless.irrefl
    | .inl i => (pathGraph r).loopless.irrefl i
    | .inr _ => False.elim

lemma caterpillarGraph_def {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).Adj = fun u v ↦ match u, v with
      | .inl i, .inl j => (pathGraph r).Adj i j
      | .inl i, .inr x => i = x.1
      | .inr x, .inl j => x.1 = j
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma caterpillarGraph_adj_inl_inl {r : ℕ} {p : Fin r → ℕ} {i j : Fin r} :
    (caterpillarGraph p).Adj (.inl i) (.inl j) ↔ (pathGraph r).Adj i j := Iff.rfl

@[simp, grind =] lemma caterpillarGraph_adj_inl_inr {r : ℕ} {p : Fin r → ℕ}
    {i : Fin r} {x : Σ j : Fin r, Fin (p j)} :
    (caterpillarGraph p).Adj (.inl i) (.inr x) ↔ i = x.1 := Iff.rfl

@[simp, grind =] lemma caterpillarGraph_adj_inr_inl {r : ℕ} {p : Fin r → ℕ}
    {x : Σ i : Fin r, Fin (p i)} {j : Fin r} :
    (caterpillarGraph p).Adj (.inr x) (.inl j) ↔ x.1 = j := Iff.rfl

@[simp, grind =] lemma caterpillarGraph_adj_inr_inr {r : ℕ} {p : Fin r → ℕ}
    {x y : Σ i : Fin r, Fin (p i)} :
    (caterpillarGraph p).Adj (.inr x) (.inr y) ↔ False := Iff.rfl

/-- Adjacency in `caterpillarGraph p` is decidable. -/
instance instDecidableRelCaterpillarGraphAdj {r : ℕ} (p : Fin r → ℕ) :
    DecidableRel (caterpillarGraph p).Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph r).Adj i j)
  | .inl i, .inr x => inferInstanceAs <| Decidable (i = x.1)
  | .inr x, .inl j => inferInstanceAs <| Decidable (x.1 = j)
  | .inr _, .inr _ => isFalse False.elim

end Definition

/-! ### 2. Degrees, Leaves, and Non-Leaves -/

section DegreesAndLeaves

private lemma degree_pathGraph_of_eq_one {r : ℕ} (hr : r = 1) (i : Fin r) :
    (pathGraph r).degree i = 0 := by
  subst hr
  have hempty : (pathGraph 1).neighborSet i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (pathGraph 1).ne_of_adj hj (Subsingleton.elim i j)
  rw [← ncard_neighborSet, hempty, Set.ncard_empty]

private lemma degree_pathGraph_of_endpoint {r : ℕ} (hr : 2 ≤ r) {i : Fin r}
    (hi : i.val = 0 ∨ i.val + 1 = r) : (pathGraph r).degree i = 1 := by
  rcases hi with h0 | hlast
  · have hset : (pathGraph r).neighborSet i = {⟨1, by omega⟩} := by
      ext j; simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]
  · have hset : (pathGraph r).neighborSet i = {⟨r - 2, by omega⟩} := by
      ext j; simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]

private lemma degree_pathGraph_of_interior {r : ℕ} {i : Fin r}
    (hi0 : 0 < i.val) (hir : i.val + 1 < r) : (pathGraph r).degree i = 2 := by
  have hset : (pathGraph r).neighborSet i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext j
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff]
    omega
  rw [← ncard_neighborSet, hset, Set.ncard_pair (by intro h; simp [Fin.ext_iff] at h)]

/-- Every pendant vertex `Sum.inr ⟨i, k⟩` in `caterpillarGraph p` is a leaf with unique neighbor
`Sum.inl i`. -/
theorem isLeaf_caterpillarGraph_inr {r : ℕ} (p : Fin r → ℕ) (i : Fin r) (k : Fin (p i)) :
    (caterpillarGraph p).IsLeaf (.inr ⟨i, k⟩) :=
  ⟨.inl i, rfl, fun w hw ↦ by rcases w with j | y <;> simp_all⟩

/-- Every pendant vertex `Sum.inr ⟨i, k⟩` in `caterpillarGraph p` has degree `1`. -/
theorem degree_caterpillarGraph_inr {r : ℕ} (p : Fin r → ℕ) (i : Fin r) (k : Fin (p i)) :
    (caterpillarGraph p).degree (.inr ⟨i, k⟩) = 1 :=
  isLeaf_iff_degree_eq_one.mp (isLeaf_caterpillarGraph_inr p i k)

/-- The degree of a spine vertex `Sum.inl i` in `caterpillarGraph p` equals its spine degree in
`pathGraph r` plus its attached leaf count `p i`. -/
theorem degree_caterpillarGraph_inl {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (caterpillarGraph p).degree (.inl i) = (pathGraph r).degree i + p i := by
  have hset : (caterpillarGraph p).neighborSet (.inl i) =
      (Sum.inl '' (pathGraph r).neighborSet i) ∪
        Set.range (fun k : Fin (p i) ↦ (Sum.inr ⟨i, k⟩ : Fin r ⊕ (Σ j : Fin r, Fin (p j)))) := by
    ext (j | ⟨j, k⟩)
    · simp [mem_neighborSet]
    · simp only [mem_neighborSet, caterpillarGraph_adj_inl_inr, Set.mem_union, Set.mem_image,
        reduceCtorEq, and_false, exists_false, Set.mem_range, Sum.inr.injEq, false_or]
      exact ⟨fun h ↦ by subst h; exact ⟨k, rfl⟩,
        fun ⟨k', hk'⟩ ↦ (Sigma.mk.inj_iff.mp hk').1⟩
  have hdisj : Disjoint (Sum.inl '' (pathGraph r).neighborSet i)
      (Set.range (fun k : Fin (p i) ↦ (Sum.inr ⟨i, k⟩ : Fin r ⊕ (Σ j : Fin r, Fin (p j))))) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  have hinj : Function.Injective
      (fun k : Fin (p i) ↦ (Sum.inr ⟨i, k⟩ : Fin r ⊕ (Σ j : Fin r, Fin (p j)))) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  rw [← ncard_neighborSet, hset,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- When `r = 1`, the unique spine vertex `Sum.inl i` of `caterpillarGraph p` has degree `p i`. -/
theorem degree_caterpillarGraph_inl_of_eq_one {r : ℕ} (p : Fin r → ℕ) (hr : r = 1) (i : Fin r) :
    (caterpillarGraph p).degree (.inl i) = p i := by
  rw [degree_caterpillarGraph_inl, degree_pathGraph_of_eq_one hr i, zero_add]

/-- When `2 ≤ r`, an endpoint spine vertex (`i.val = 0` or `i.val + 1 = r`) of `caterpillarGraph p`
has degree `p i + 1`. -/
theorem degree_caterpillarGraph_inl_of_endpoint {r : ℕ} (p : Fin r → ℕ) (hr : 2 ≤ r) {i : Fin r}
    (hi : i.val = 0 ∨ i.val + 1 = r) :
    (caterpillarGraph p).degree (.inl i) = p i + 1 := by
  rw [degree_caterpillarGraph_inl, degree_pathGraph_of_endpoint hr hi, add_comm]

/-- An interior spine vertex (`0 < i.val` and `i.val + 1 < r`) of `caterpillarGraph p` has degree
`p i + 2`. -/
theorem degree_caterpillarGraph_inl_of_interior {r : ℕ} (p : Fin r → ℕ) {i : Fin r}
    (hi0 : 0 < i.val) (hir : i.val + 1 < r) :
    (caterpillarGraph p).degree (.inl i) = p i + 2 := by
  rw [degree_caterpillarGraph_inl, degree_pathGraph_of_interior hi0 hir, add_comm]

/-- Exact characterization of when a spine vertex `Sum.inl i` is a leaf in `caterpillarGraph p`:
either `r = 1` with `p i = 1`, or `2 ≤ r` with `i` a spine endpoint and `p i = 0`. -/
theorem isLeaf_caterpillarGraph_inl_iff {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (caterpillarGraph p).IsLeaf (.inl i) ↔
      (r = 1 ∧ p i = 1) ∨ (2 ≤ r ∧ (i.val = 0 ∨ i.val + 1 = r) ∧ p i = 0) := by
  rw [isLeaf_iff_degree_eq_one]
  by_cases hr1 : r = 1
  · rw [degree_caterpillarGraph_inl_of_eq_one p hr1 i]; omega
  · have hr2 : 2 ≤ r := by have := i.isLt; omega
    by_cases hend : i.val = 0 ∨ i.val + 1 = r
    · rw [degree_caterpillarGraph_inl_of_endpoint p hr2 hend]
      simp [hr1, hr2, hend]
    · have hi0 : 0 < i.val := by omega
      have hir : i.val + 1 < r := by have := i.isLt; omega
      rw [degree_caterpillarGraph_inl_of_interior p hi0 hir]
      simp [hr1, hend]

/-- Exact characterization of when a spine vertex `Sum.inl i` is a non-leaf in
`caterpillarGraph p`. -/
theorem isNonLeaf_caterpillarGraph_inl_iff {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (caterpillarGraph p).IsNonLeaf (.inl i) ↔
      (r = 1 ∧ 2 ≤ p i) ∨ (2 ≤ r ∧ ((i.val = 0 ∨ i.val + 1 = r) → 1 ≤ p i)) := by
  rw [isNonLeaf_iff_two_le_degree]
  by_cases hr1 : r = 1
  · rw [degree_caterpillarGraph_inl_of_eq_one p hr1 i]; omega
  · have hr2 : 2 ≤ r := by have := i.isLt; omega
    by_cases hend : i.val = 0 ∨ i.val + 1 = r
    · rw [degree_caterpillarGraph_inl_of_endpoint p hr2 hend]
      simp only [hr1, false_and, hr2, hend, forall_const, true_and, false_or]
      omega
    · have hi0 : 0 < i.val := by omega
      have hir : i.val + 1 < r := by have := i.isLt; omega
      rw [degree_caterpillarGraph_inl_of_interior p hi0 hir]
      simp only [hr1, false_and, hr2, hend, IsEmpty.forall_iff, and_self, or_true, iff_true]
      omega

/-- Under the sharp endpoint-leaf guards (`r = 1 → 2 ≤ p 0` and
`2 ≤ r → 1 ≤ p 0 ∧ 1 ≤ p (r - 1)`), every spine vertex `Sum.inl i` is a non-leaf of
`caterpillarGraph p`. -/
theorem isNonLeaf_caterpillarGraph_inl {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) (i : Fin r) :
    (caterpillarGraph p).IsNonLeaf (.inl i) := by
  rw [isNonLeaf_caterpillarGraph_inl_iff]
  by_cases h1 : r = 1
  · left
    refine ⟨h1, ?_⟩
    have hi : i = ⟨0, hr⟩ := Fin.ext (by have := i.isLt; omega)
    exact hi ▸ hr1 h1
  · right
    have h2 : 2 ≤ r := by omega
    refine ⟨h2, fun hend ↦ ?_⟩
    rcases hend with h0 | hlast
    · exact (Fin.ext h0 : i = ⟨0, hr⟩) ▸ (hr2 h2).1
    · have hi' : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hi' ▸ (hr2 h2).2

end DegreesAndLeaves

/-! ### 3. Connectivity, Acyclicity, Trees, and Caterpillars -/

section Structure

private lemma isBridge_of_adj_isLeaf {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hv : G.IsLeaf v) : G.IsBridge s(u, v) :=
  isBridge_iff.mpr <| not_reachable_of_neighborSet_right_eq_empty (G.ne_of_adj huv) <| by
    ext w
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hvw
    have : w = u := hv.eq_of_adj hvw huv.symm
    subst this
    exact Sym2.eq_swap

/-- For `1 ≤ r`, `caterpillarGraph p` is connected. -/
theorem connected_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (caterpillarGraph p).Connected := by
  have : Nonempty (Fin r ⊕ (Σ i : Fin r, Fin (p i))) := ⟨.inl ⟨0, hr⟩⟩
  have hspine : ∀ i j : Fin r, (caterpillarGraph p).Reachable (.inl i) (.inl j) := fun i j ↦ by
    obtain ⟨w⟩ := preconnected_pathGraph r i j
    exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
  have hto : ∀ v : Fin r ⊕ (Σ i : Fin r, Fin (p i)),
      (caterpillarGraph p).Reachable v (.inl ⟨0, hr⟩)
    | .inl i => hspine i ⟨0, hr⟩
    | .inr ⟨i, k⟩ =>
      (Adj.reachable (by simp : (caterpillarGraph p).Adj (.inr ⟨i, k⟩) (.inl i))).trans
        (hspine i ⟨0, hr⟩)
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- `caterpillarGraph p` is acyclic for all `r : ℕ` and `p : Fin r → ℕ`. -/
theorem isAcyclic_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (i | ⟨i, k⟩) (j | ⟨j, l⟩) huv
  · have hbr : (pathGraph r).IsBridge s(i, j) :=
      isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph r) huv
    refine isBridge_iff.mpr fun ⟨w⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {a b : Fin r ⊕ (Σ m : Fin r, Fin (p m))},
        ((caterpillarGraph p).deleteEdges {s(Sum.inl i, Sum.inl j)}).Walk a b →
        ((pathGraph r).deleteEdges {s(i, j)}).Reachable
          (Sum.elim id Sigma.fst a) (Sum.elim id Sigma.fst b) := fun q ↦ by
      induction q with
      | nil => exact .refl _
      | @cons x y _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases x with a₁ | ⟨a₁, k₁⟩ <;> rcases y with a₂ | ⟨a₂, k₂⟩
        · have hne' : s(a₁, a₂) ∉ ({s(i, j)} : Set (Sym2 (Fin r))) := fun heq ↦ hne <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Adj.reachable
            (deleteEdges_adj.mpr ⟨caterpillarGraph_adj_inl_inl.mp hadj, hne'⟩)).trans ih
        · obtain rfl : a₁ = a₂ := hadj; exact ih
        · obtain rfl : a₁ = a₂ := hadj; exact ih
        · exact False.elim hadj
    exact hproj w
  · exact isBridge_of_adj_isLeaf huv (isLeaf_caterpillarGraph_inr p j l)
  · rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm (isLeaf_caterpillarGraph_inr p i k)
  · exact False.elim huv

/-- For `1 ≤ r`, `caterpillarGraph p` is a tree. -/
theorem isTree_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (caterpillarGraph p).IsTree :=
  ⟨connected_caterpillarGraph p hr, isAcyclic_caterpillarGraph p⟩

/-- `caterpillarGraph p` is a caterpillar forest for all `r : ℕ` and `p : Fin r → ℕ`. -/
theorem isCaterpillarForest_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).IsCaterpillarForest := by
  rw [isCaterpillarForest_iff]
  refine ⟨isAcyclic_caterpillarGraph p, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  have hinr : ∀ {x : Σ i : Fin r, Fin (p i)}, ¬ (caterpillarGraph p).IsNonLeaf (.inr x) :=
    fun {x} h ↦ h.not_isLeaf (isLeaf_caterpillarGraph_inr p x.1 x.2)
  rcases u₁ with i₁ | x₁; swap; · exact absurd hn1 hinr
  rcases u₂ with i₂ | x₂; swap; · exact absurd hn2 hinr
  rcases u₃ with i₃ | x₃; swap; · exact absurd hn3 hinr
  rcases v with i | x
  · rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at h1 h2 h3
    by_cases h12 : i₁ = i₂; · exact Or.inl (congrArg Sum.inl h12)
    by_cases h13 : i₁ = i₃; · exact Or.inr (Or.inl (congrArg Sum.inl h13))
    exact Or.inr (Or.inr (congrArg Sum.inl (Fin.ext (by omega))))
  · exact Or.inl (congrArg Sum.inl ((h1 : x.1 = i₁).symm.trans (h2 : x.1 = i₂)))

/-- For `1 ≤ r`, `caterpillarGraph p` is a caterpillar. -/
theorem isCaterpillar_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (caterpillarGraph p).IsCaterpillar :=
  ⟨isTree_caterpillarGraph p hr, isCaterpillarForest_caterpillarGraph p⟩

/-- If `1 ≤ r` and every spine vertex supports at least one pendant leaf (`∀ i, 1 ≤ p i`), then
`caterpillarGraph p` is a complete caterpillar (including `r = 1, p 0 = 1`, which is $K_2$). -/
theorem isCompleteCaterpillar_caterpillarGraph {r : ℕ} {p : Fin r → ℕ}
    (hr : 1 ≤ r) (hp : ∀ i : Fin r, 1 ≤ p i) :
    (caterpillarGraph p).IsCompleteCaterpillar := by
  have hsup : ∀ i : Fin r, (caterpillarGraph p).IsSupportVertex (.inl i) := fun i ↦
    ⟨.inr ⟨i, ⟨0, hp i⟩⟩, rfl, isLeaf_caterpillarGraph_inr p i ⟨0, hp i⟩⟩
  refine ⟨isCaterpillar_caterpillarGraph p hr, ⟨.inl ⟨0, hr⟩, hsup ⟨0, hr⟩⟩, fun v hv ↦ ?_⟩
  rcases v with i | ⟨i, k⟩
  · exact hsup i
  · exact absurd (isLeaf_caterpillarGraph_inr p i k) hv.not_isLeaf

end Structure

/-! ### 4. Cardinalities, Leaf and Non-Leaf Counts, and Spine Degree Sum -/

section Counting

/-- The vertex count of `caterpillarGraph p` is `r + ∑ i : Fin r, p i`. -/
theorem card_caterpillarGraph_vertex {r : ℕ} (p : Fin r → ℕ) :
    Fintype.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) = r + ∑ i : Fin r, p i := by
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]

/-- For `1 ≤ r`, `caterpillarGraph p` has `(r - 1) + ∑ i : Fin r, p i` edges. -/
theorem card_edgeFinset_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (caterpillarGraph p).edgeFinset.card = (r - 1) + ∑ i : Fin r, p i := by
  have htree := (isTree_caterpillarGraph p hr).card_edgeFinset
  rw [card_caterpillarGraph_vertex] at htree
  omega

/-- For `1 ≤ r`, the edge set of `caterpillarGraph p` has `ncard` equal to
`(r - 1) + ∑ i : Fin r, p i`. -/
theorem ncard_edgeSet_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (caterpillarGraph p).edgeSet.ncard = (r - 1) + ∑ i : Fin r, p i := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_caterpillarGraph p hr]

/-- Under the sharp endpoint-leaf guards, the leaf set of `caterpillarGraph p` is precisely the
range of `Sum.inr`. -/
theorem leafSet_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    (caterpillarGraph p).leafSet = Set.range Sum.inr := by
  ext (i | ⟨i, k⟩)
  · simp only [mem_leafSet_iff, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    exact (isNonLeaf_caterpillarGraph_inl p hr hr1 hr2 i).not_isLeaf
  · exact iff_of_true (isLeaf_caterpillarGraph_inr p i k) ⟨⟨i, k⟩, rfl⟩

/-- Under the sharp endpoint-leaf guards, the non-leaf set of `caterpillarGraph p` is precisely
the spine `Set.range Sum.inl`. -/
theorem setOf_isNonLeaf_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    {v | (caterpillarGraph p).IsNonLeaf v} = Set.range Sum.inl := by
  ext (i | ⟨i, k⟩)
  · exact iff_of_true (isNonLeaf_caterpillarGraph_inl p hr hr1 hr2 i) ⟨i, rfl⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    exact fun h ↦ h.not_isLeaf (isLeaf_caterpillarGraph_inr p i k)

/-- Under the sharp endpoint-leaf guards, the leaf neighbors of a spine vertex `Sum.inl i` are
precisely its attached pendant vertices `Sum.inr ⟨i, k⟩`. -/
theorem leafNeighbors_caterpillarGraph_inl {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) (i : Fin r) :
    (caterpillarGraph p).leafNeighbors (.inl i) =
      Set.range (fun k : Fin (p i) ↦ (Sum.inr ⟨i, k⟩ : Fin r ⊕ (Σ j : Fin r, Fin (p j)))) := by
  ext (j | ⟨j, k⟩)
  · simp only [mem_leafNeighbors_iff, Set.mem_range, reduceCtorEq, exists_false, iff_false,
      not_and]
    intro _
    exact (isNonLeaf_caterpillarGraph_inl p hr hr1 hr2 j).not_isLeaf
  · simp only [mem_leafNeighbors_iff, caterpillarGraph_adj_inl_inr, Set.mem_range, Sum.inr.injEq]
    exact ⟨fun ⟨h, _⟩ ↦ by subst h; exact ⟨k, rfl⟩,
      fun ⟨k', hk'⟩ ↦ by
        obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp hk'
        exact ⟨rfl, isLeaf_caterpillarGraph_inr p i k⟩⟩

/-- Under the sharp endpoint-leaf guards, each spine vertex `Sum.inl i` has `p i` leaf neighbors. -/
theorem ncard_leafNeighbors_caterpillarGraph_inl {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) (i : Fin r) :
    ((caterpillarGraph p).leafNeighbors (.inl i)).ncard = p i := by
  have hinj : Function.Injective
      (fun k : Fin (p i) ↦ (Sum.inr ⟨i, k⟩ : Fin r ⊕ (Σ j : Fin r, Fin (p j)))) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  rw [leafNeighbors_caterpillarGraph_inl p hr hr1 hr2 i, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Under the sharp endpoint-leaf guards, `caterpillarGraph p` has `∑ i : Fin r, p i` leaves. -/
theorem ncard_leafSet_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    (caterpillarGraph p).leafSet.ncard = ∑ i : Fin r, p i := by
  rw [leafSet_caterpillarGraph p hr hr1 hr2, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp [Fintype.card_fin]

/-- Under the sharp endpoint-leaf guards, `caterpillarGraph p` has `r` non-leaf vertices. -/
theorem ncard_isNonLeaf_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    {v | (caterpillarGraph p).IsNonLeaf v}.ncard = r := by
  rw [setOf_isNonLeaf_caterpillarGraph p hr hr1 hr2, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Spine degree sum identity**: for `1 ≤ r` and any `p : Fin r → ℕ`, the sum of degrees of the
spine vertices of `caterpillarGraph p` equals `|E| + (r - 1)`. -/
theorem sum_degree_inl_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    ∑ i : Fin r, (caterpillarGraph p).degree (.inl i) =
      (caterpillarGraph p).edgeFinset.card + (r - 1) := by
  have hshake := (caterpillarGraph p).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hshake
  have hpendant : ∑ i : Fin r, ∑ k : Fin (p i), (caterpillarGraph p).degree (.inr ⟨i, k⟩) =
      ∑ i : Fin r, p i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [degree_caterpillarGraph_inr]
  rw [hpendant] at hshake
  have hedge := card_edgeFinset_caterpillarGraph p hr
  omega

end Counting

/-! ### 5. Bridges to Stars, Double Stars, and Path Coronas -/

section Bridges

/-- A single-spine parameterized caterpillar `caterpillarGraph p` (`p : Fin 1 → ℕ`) is isomorphic
to the star graph `starGraph (none : Option (Fin (p 0)))`. -/
def caterpillarGraphOneIsoStarGraph (p : Fin 1 → ℕ) :
    caterpillarGraph p ≃g starGraph (none : Option (Fin (p 0))) where
  toFun
    | .inl _ => none
    | .inr ⟨i, k⟩ => some (Fin.cast (congrArg p (Subsingleton.elim i 0)) k)
  invFun
    | none => .inl 0
    | some k => .inr ⟨0, k⟩
  left_inv
    | .inl i => by rw [Subsingleton.elim i 0]
    | .inr ⟨i, k⟩ => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp
    · simp

@[simp] lemma caterpillarGraphOneIsoStarGraph_apply_inl (p : Fin 1 → ℕ) (i : Fin 1) :
    caterpillarGraphOneIsoStarGraph p (.inl i) = none := rfl

@[simp] lemma caterpillarGraphOneIsoStarGraph_apply_inr (p : Fin 1 → ℕ) (k : Fin (p 0)) :
    caterpillarGraphOneIsoStarGraph p (.inr ⟨0, k⟩) = some k := rfl

@[simp] lemma caterpillarGraphOneIsoStarGraph_symm_apply_none (p : Fin 1 → ℕ) :
    (caterpillarGraphOneIsoStarGraph p).symm none = .inl 0 := rfl

@[simp] lemma caterpillarGraphOneIsoStarGraph_symm_apply_some (p : Fin 1 → ℕ) (k : Fin (p 0)) :
    (caterpillarGraphOneIsoStarGraph p).symm (some k) = .inr ⟨0, k⟩ := rfl

/-- A two-spine parameterized caterpillar `caterpillarGraph p` (`p : Fin 2 → ℕ`) is isomorphic to
the double star `doubleStar (p 0) (p 1)`. -/
def caterpillarGraphTwoIsoDoubleStar (p : Fin 2 → ℕ) :
    caterpillarGraph p ≃g doubleStar (p 0) (p 1) where
  toFun
    | .inl 0 => .inl none
    | .inl 1 => .inr none
    | .inr ⟨0, k⟩ => .inl (some k)
    | .inr ⟨1, k⟩ => .inr (some k)
  invFun
    | .inl none => .inl 0
    | .inl (some k) => .inr ⟨0, k⟩
    | .inr none => .inl 1
    | .inr (some k) => .inr ⟨1, k⟩
  left_inv
    | .inl 0 | .inl 1 | .inr ⟨0, _⟩ | .inr ⟨1, _⟩ => rfl
  right_inv
    | .inl none | .inl (some _) | .inr none | .inr (some _) => rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩ <;>
      fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_apply_inl_zero (p : Fin 2 → ℕ) :
    caterpillarGraphTwoIsoDoubleStar p (.inl 0) = .inl none := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_apply_inl_one (p : Fin 2 → ℕ) :
    caterpillarGraphTwoIsoDoubleStar p (.inl 1) = .inr none := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_apply_inr_zero (p : Fin 2 → ℕ) (k : Fin (p 0)) :
    caterpillarGraphTwoIsoDoubleStar p (.inr ⟨0, k⟩) = .inl (some k) := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_apply_inr_one (p : Fin 2 → ℕ) (k : Fin (p 1)) :
    caterpillarGraphTwoIsoDoubleStar p (.inr ⟨1, k⟩) = .inr (some k) := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_symm_apply_inl_none (p : Fin 2 → ℕ) :
    (caterpillarGraphTwoIsoDoubleStar p).symm (.inl none) = .inl 0 := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_symm_apply_inr_none (p : Fin 2 → ℕ) :
    (caterpillarGraphTwoIsoDoubleStar p).symm (.inr none) = .inl 1 := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_symm_apply_inl_some (p : Fin 2 → ℕ) (k : Fin (p 0)) :
    (caterpillarGraphTwoIsoDoubleStar p).symm (.inl (some k)) = .inr ⟨0, k⟩ := rfl

@[simp] lemma caterpillarGraphTwoIsoDoubleStar_symm_apply_inr_some (p : Fin 2 → ℕ) (k : Fin (p 1)) :
    (caterpillarGraphTwoIsoDoubleStar p).symm (.inr (some k)) = .inr ⟨1, k⟩ := rfl

/-- A uniform parameterized caterpillar with constant leaf count `n` along a spine of length `r`
is isomorphic to the Frucht--Harary corona `(pathGraph r).corona (⊥ : SimpleGraph (Fin n))`. -/
def caterpillarGraphConstIsoCoronaBot (r n : ℕ) :
    caterpillarGraph (fun _ : Fin r ↦ n) ≃g (pathGraph r).corona (⊥ : SimpleGraph (Fin n)) where
  toFun
    | .inl i => .inl i
    | .inr ⟨i, k⟩ => .inr (i, k)
  invFun
    | .inl i => .inl i
    | .inr (i, k) => .inr ⟨i, k⟩
  left_inv
    | .inl _ | .inr ⟨_, _⟩ => rfl
  right_inv
    | .inl _ | .inr (_, _) => rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩ <;> simp

@[simp] lemma caterpillarGraphConstIsoCoronaBot_apply_inl (r n : ℕ) (i : Fin r) :
    caterpillarGraphConstIsoCoronaBot r n (.inl i) = .inl i := rfl

@[simp] lemma caterpillarGraphConstIsoCoronaBot_apply_inr (r n : ℕ) (i : Fin r) (k : Fin n) :
    caterpillarGraphConstIsoCoronaBot r n (.inr ⟨i, k⟩) = .inr (i, k) := rfl

@[simp] lemma caterpillarGraphConstIsoCoronaBot_symm_apply_inl (r n : ℕ) (i : Fin r) :
    (caterpillarGraphConstIsoCoronaBot r n).symm (.inl i) = .inl i := rfl

@[simp] lemma caterpillarGraphConstIsoCoronaBot_symm_apply_inr (r n : ℕ) (i : Fin r) (k : Fin n) :
    (caterpillarGraphConstIsoCoronaBot r n).symm (.inr (i, k)) = .inr ⟨i, k⟩ := rfl

end Bridges

/-! ### 6. Concrete Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Positive adjacency witness for `caterpillarGraph` on the nontrivial carrier
`caterpillarGraph ![1, 2]`. -/
theorem exists_caterpillarGraph_adj_nontrivial :
    ∃ u v : Fin 2 ⊕ (Σ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i)),
      (caterpillarGraph (![1, 2] : Fin 2 → ℕ)).Adj u v :=
  ⟨.inl 0, .inr ⟨0, ⟨0, by decide⟩⟩, rfl⟩

/-- Negative adjacency witness for `caterpillarGraph` on distinct vertices of the nontrivial carrier
`caterpillarGraph ![1, 2]`: a spine vertex is not adjacent to a leaf attached to another spine
vertex. -/
theorem exists_not_caterpillarGraph_adj_nontrivial :
    ∃ u v : Fin 2 ⊕ (Σ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i)),
      u ≠ v ∧ ¬ (caterpillarGraph (![1, 2] : Fin 2 → ℕ)).Adj u v :=
  ⟨.inl 0, .inr ⟨1, ⟨0, by decide⟩⟩, Sum.inl_ne_inr, by simp⟩

/-- Positive complete-caterpillar witness at the boundary `r = 1, p 0 = 1` ($K_2$). -/
theorem isCompleteCaterpillar_caterpillarGraph_one_one :
    (caterpillarGraph (![1] : Fin 1 → ℕ)).IsCompleteCaterpillar :=
  isCompleteCaterpillar_caterpillarGraph (by decide) fun i ↦ by fin_cases i; decide

/-- Negative complete-caterpillar witness at `r = 1, p 0 = 0` ($K_1$ has no support vertex). -/
theorem not_isCompleteCaterpillar_caterpillarGraph_one_zero :
    ¬ (caterpillarGraph (![0] : Fin 1 → ℕ)).IsCompleteCaterpillar := by
  intro ⟨_, ⟨v, w, hvw, _⟩, _⟩
  rcases v with i | ⟨i, k⟩
  · rcases w with j | ⟨j, l⟩
    · exact (pathGraph 1).ne_of_adj hvw (Subsingleton.elim i j)
    · fin_cases j; exact l.elim0
  · fin_cases i; exact k.elim0

/-- Negative complete-caterpillar witness on a nontrivial spine: `caterpillarGraph ![1, 0, 1]`
($\cong P_5$) is not a complete caterpillar because its middle spine vertex `Sum.inl 1` is a
non-leaf with no leaf neighbor. -/
theorem not_isCompleteCaterpillar_caterpillarGraph_one_zero_one :
    ¬ (caterpillarGraph (![1, 0, 1] : Fin 3 → ℕ)).IsCompleteCaterpillar := by
  intro h
  have hnl : (caterpillarGraph (![1, 0, 1] : Fin 3 → ℕ)).IsNonLeaf (.inl 1) :=
    (isNonLeaf_caterpillarGraph_inl_iff _ 1).mpr (Or.inr ⟨by decide, by decide⟩)
  obtain ⟨w, h1w, hlw⟩ := h.isSupportVertex_of_isNonLeaf hnl
  rcases w with j | ⟨j, l⟩
  · fin_cases j
    · exact ((isNonLeaf_caterpillarGraph_inl_iff _ 0).mpr
        (Or.inr ⟨by decide, by decide⟩)).not_isLeaf hlw
    · exact (pathGraph 3).loopless.irrefl 1 h1w
    · exact ((isNonLeaf_caterpillarGraph_inl_iff _ 2).mpr
        (Or.inr ⟨by decide, by decide⟩)).not_isLeaf hlw
  · have h1j : (1 : Fin 3) = j := h1w
    subst h1j
    exact l.elim0

/-- Sharpness of `r = 1 → 2 ≤ p 0` in `isNonLeaf_caterpillarGraph_inl`: when `r = 1` and
`p 0 = 1`, the spine vertex `Sum.inl 0` is a leaf. -/
theorem isLeaf_caterpillarGraph_one_one_inl :
    (caterpillarGraph (![1] : Fin 1 → ℕ)).IsLeaf (.inl 0) :=
  (isLeaf_caterpillarGraph_inl_iff _ 0).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Sharpness of `2 ≤ r → 1 ≤ p 0 ∧ 1 ≤ p (r - 1)` in `isNonLeaf_caterpillarGraph_inl`: when
`r = 2` and `p 0 = 0`, the endpoint spine vertex `Sum.inl 0` is a leaf. -/
theorem isLeaf_caterpillarGraph_zero_one_inl :
    (caterpillarGraph (![0, 1] : Fin 2 → ℕ)).IsLeaf (.inl 0) :=
  (isLeaf_caterpillarGraph_inl_iff _ 0).mpr (Or.inr ⟨by decide, Or.inl rfl, rfl⟩)

end Witnesses

end SimpleGraph
