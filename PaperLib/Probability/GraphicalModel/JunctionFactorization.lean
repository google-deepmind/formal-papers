module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.GraphicalModel.HammersleyClifford

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Junction-Tree Factorization for Chordal and Distance-Chordal Markov Fields

This module develops decomposable joint-distribution factorizations over junction trees of chordal
and distance-chordal undirected Markov fields on discrete product spaces:

1. **Edge-bag separators and `d`-chordality (`SimpleGraph.edgeBagSep`,
   `SimpleGraph.IsDistChordal`)**: lifting unordered tree edges `s(i, j)` to bag intersections
   `bag i ∩ bag j`, and defining `d`-chordality of `G : SimpleGraph V` as chordality of the
   `d`-th distance power `G.graphPower d`.
2. **Rooted sector separation and tree edge bijection**: arbitrary-root sector-crossing
   characterization `SimpleGraph.IsTree.eq_of_adj_sector_notMem_root`, tree-decomposition sector
   separation `SimpleGraph.IsTreeDecomposition.separates_biUnion_sector`, and the rooted
   child-edge bijection `SimpleGraph.IsTree.prod_edgeFinset_eq_prod_erase_treeParent`.
3. **Unconditional and rooted junction-tree factorizations**: proving
   `(∏ e ∈ T.edgeFinset, cylinderMarginal p (edgeBagSep bag e) x) * p x =`
   `∏ i, cylinderMarginal p (bag i) x` for every global Markov distribution `p` on a finite tree
   decomposition `(T, bag)` without strict positivity, together with quotient factorizations under
   nonzero separator marginals or strict positivity, and specialization to maximal-clique junction
   trees of chordal and `d`-chordal graphs.
4. **Concrete non-vacuity and sharpness witnesses**: distance-chordality separations on
   `cycleGraph 4` and `cycleGraph 8`, positive Markov factorizations on `pathGraph 3` and
   `diamondGraph`, and the non-chordal `cycleGraph 4` ring distribution
   `ProbabilityTheory.c4RingDist` failing every single-vertex separator tree factorization despite
   strict positivity and the global Markov property.

## Main declarations

- `SimpleGraph.edgeBagSep`, `SimpleGraph.edgeBagSep_mk`, `SimpleGraph.mem_edgeBagSep_iff`,
  `SimpleGraph.edgeBagSep_subset_of_mem`
- `SimpleGraph.IsDistChordal`, `SimpleGraph.isDistChordal_one_iff`,
  `SimpleGraph.isDistChordal_zero`, `SimpleGraph.isDistChordal_bot`,
  `SimpleGraph.isDistChordal_top`, `SimpleGraph.Iso.isDistChordal_iff`,
  `SimpleGraph.IsDistChordal.exists_isJunctionTree_on_maximalCliques`,
  `SimpleGraph.IsDistChordal.exists_isJunctionTree`
- `SimpleGraph.IsTree.eq_of_adj_sector_notMem_root`, `SimpleGraph.IsTree.separates_sector_compl`,
  `SimpleGraph.IsTreeDecomposition.biUnion_sector_inter_compl`,
  `SimpleGraph.IsTreeDecomposition.separates_biUnion_sector`,
  `SimpleGraph.IsTreeDecomposition.separates_bag_erase`,
  `SimpleGraph.IsTree.prod_edgeFinset_eq_prod_erase_treeParent`
- `ProbabilityTheory.cylinderMarginal_pos_of_pos`,
  `ProbabilityTheory.IsGlobalMarkov.prod_edgeBagSep_mul_eq_prod_bag_of_isTreeDecomposition`,
  `ProbabilityTheory.IsGlobalMarkov.prod_erase_treeParent_mul_eq_prod_bag_of_isTreeDecomposition`,
  `ProbabilityTheory.IsGlobalMarkov.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition`,
  `ProbabilityTheory.IsGlobalMarkov.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition_of_pos`,
  `ProbabilityTheory.IsGlobalMarkov.eq_mul_prod_div_treeParent_of_isTreeDecomposition`,
  `ProbabilityTheory.IsGlobalMarkov.eq_mul_prod_div_treeParent_of_isTreeDecomposition_of_pos`,
  `ProbabilityTheory.IsGlobalMarkov.exists_junctionTree_factorization_of_isChordal`,
  `ProbabilityTheory.IsGlobalMarkov.exists_junctionTree_div_factorization_of_isChordal`,
  `ProbabilityTheory.IsPairwiseMarkov.exists_junctionTree_factorization_of_isChordal_of_pos`,
  `ProbabilityTheory.HasPosCliqueFactorization.exists_junctionTree_factorization_of_isChordal`,
  `ProbabilityTheory.IsGlobalMarkov.exists_distChordal_junctionTree_factorization`,
  `ProbabilityTheory.IsGlobalMarkov.exists_distChordal_junctionTree_div_factorization`
- `ProbabilityTheory.pathThreeChainDist`, `ProbabilityTheory.diamondMarkovDist`,
  `ProbabilityTheory.c4RingDist`,
  `ProbabilityTheory.not_exists_tree_singleton_factorization_c4RingDist`

## References

* Bert Wuyts, Jan Sieber, *Mean-field models of dynamics on networks via moment closure: an
  automated procedure*, arXiv:2111.07643 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### 1. Edge-Bag Separators and `d`-Chordal Graphs -/

namespace SimpleGraph

section EdgeBagSepAndDistChordal

variable {V W I : Type*}

/-- The *edge-bag separator* associated to an unordered pair `e : Sym2 I` under a bag family
`bag : I → Set V`, mapping `s(i, j)` to `bag i ∩ bag j`. -/
def edgeBagSep (bag : I → Set V) (e : Sym2 I) : Set V :=
  Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Set.inter_comm _ _⟩ e

/-- Definitional expansion of `SimpleGraph.edgeBagSep`. -/
lemma edgeBagSep_def (bag : I → Set V) (e : Sym2 I) :
    edgeBagSep bag e = Sym2.lift ⟨fun i j ↦ bag i ∩ bag j, fun _ _ ↦ Set.inter_comm _ _⟩ e :=
  rfl

/-- Evaluation of `SimpleGraph.edgeBagSep` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
lemma edgeBagSep_mk (bag : I → Set V) (i j : I) : edgeBagSep bag s(i, j) = bag i ∩ bag j :=
  rfl

/-- Membership characterization of `SimpleGraph.edgeBagSep`: a vertex lies in `edgeBagSep bag e`
iff it belongs to `bag i` for both endpoints `i ∈ e`. -/
lemma mem_edgeBagSep_iff {bag : I → Set V} {e : Sym2 I} {v : V} :
    v ∈ edgeBagSep bag e ↔ ∀ i ∈ e, v ∈ bag i := by
  induction e using Sym2.ind with | _ i j =>
  simp only [edgeBagSep_mk, Set.mem_inter_iff, Sym2.mem_iff]
  exact ⟨fun ⟨hi, hj⟩ _ h ↦ h.elim (fun h1 ↦ h1 ▸ hi) (fun h2 ↦ h2 ▸ hj),
    fun h ↦ ⟨h i (.inl rfl), h j (.inr rfl)⟩⟩

/-- For any endpoint `i ∈ e`, `edgeBagSep bag e ⊆ bag i`. -/
lemma edgeBagSep_subset_of_mem {bag : I → Set V} {e : Sym2 I} {i : I} (hi : i ∈ e) :
    edgeBagSep bag e ⊆ bag i := fun _ hv ↦ mem_edgeBagSep_iff.mp hv i hi

/-- A simple graph `G` is *`d`-chordal* if its `d`-th distance power `G.graphPower d` is
chordal. -/
def IsDistChordal (G : SimpleGraph V) (d : ℕ) : Prop :=
  (G.graphPower d).IsChordal

/-- Definitional expansion of `SimpleGraph.IsDistChordal`. -/
lemma isDistChordal_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDistChordal d = (G.graphPower d).IsChordal := rfl

/-- Characterization of `SimpleGraph.IsDistChordal` as chordality of `G.graphPower d`. -/
@[grind =]
theorem isDistChordal_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsDistChordal d ↔ (G.graphPower d).IsChordal := Iff.rfl

/-- `1`-chordality coincides with ordinary chordality. -/
@[simp]
theorem isDistChordal_one_iff (G : SimpleGraph V) : G.IsDistChordal 1 ↔ G.IsChordal := by
  rw [isDistChordal_iff, G.graphPower_one]

/-- Every simple graph is `0`-chordal because its `0`-th distance power is `⊥`. -/
@[simp]
theorem isDistChordal_zero (G : SimpleGraph V) : G.IsDistChordal 0 := by
  rw [isDistChordal_iff, G.graphPower_zero]; exact isChordal_bot

/-- The edgeless graph `⊥` is `d`-chordal for every `d : ℕ`. -/
@[simp]
theorem isDistChordal_bot (d : ℕ) : (⊥ : SimpleGraph V).IsDistChordal d := by
  rw [isDistChordal_iff, graphPower_bot]; exact isChordal_bot

/-- The complete graph `⊤` is `d`-chordal for every `d : ℕ`. -/
@[simp]
theorem isDistChordal_top (d : ℕ) : (⊤ : SimpleGraph V).IsDistChordal d := by
  cases d with
  | zero => exact isDistChordal_zero _
  | succ k => rw [isDistChordal_iff, graphPower_top (Nat.succ_pos k)]; exact isChordal_top

/-- Graph isomorphism invariance of `SimpleGraph.IsDistChordal`. -/
theorem Iso.isDistChordal_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    G.IsDistChordal d ↔ H.IsDistChordal d :=
  (e.graphPower d).isChordal_iff

/-- Every finite `d`-chordal graph admits a junction tree for `G.graphPower d` indexed canonically
by the maximal `d`-cliques `(G.graphPower d).maximalCliquesFinset`. -/
theorem IsDistChordal.exists_isJunctionTree_on_maximalCliques [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (h : G.IsDistChordal d) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset},
      (G.graphPower d).IsJunctionTree T (fun C ↦ (C.val : Set V)) :=
  (isDistChordal_iff.mp h).exists_isJunctionTree_on_maximalCliques

/-- Every finite `d`-chordal graph admits a finite junction tree for `G.graphPower d`. -/
theorem IsDistChordal.exists_isJunctionTree [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDistChordal d) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Set V),
      (G.graphPower d).IsJunctionTree T bag :=
  (isDistChordal_iff.mp h).exists_isJunctionTree

end EdgeBagSepAndDistChordal

/-! ### 2. Rooted Sector Separation and Edge-Parent Bijection in Trees -/

section RootedSectorSeparation

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

private lemma exists_adj_mem_notMem_walk {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, H.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons _ v _ hadj _ ih => by_cases hv : v ∈ S; exacts [ih hv hb, ⟨_, v, hadj, ha, hv⟩]

private lemma exists_adj_mem_notMem_support {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, H.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, hx, y, hy, hxy, hxS, hyS⟩ := ih hv hb
      exact ⟨x, List.mem_cons_of_mem u hx, y, List.mem_cons_of_mem u hy, hxy, hxS, hyS⟩
    · exact ⟨u, Walk.start_mem_support _, v, List.mem_cons_of_mem u q.start_mem_support, hadj,
        ha, hv⟩

/-- In any rooted tree `(T, o)`, if `T.Adj a b` crosses out of `hT.sector o l`
(`a ∈ sector o l` and `b ∉ sector o l`), then `a = l` and `b = hT.treeParent o l`. -/
theorem IsTree.eq_of_adj_sector_notMem_root (hT : T.IsTree) {o l a b : I}
    (hab : T.Adj a b) (ha : a ∈ hT.sector o l) (hb : b ∉ hT.sector o l) :
    a = l ∧ b = hT.treeParent o l := by
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hab with hchild | hpar
  · exact (hb (hT.isAncestor_trans ha hchild.isAncestor)).elim
  · have hparent : hT.treeParent o a = b := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hpar.ne_root).mp ha with rfl | hanc
    · exact ⟨rfl, hparent.symm⟩
    · exact (hb (hparent ▸ hanc)).elim

/-- In any rooted tree `(T, o)`, for every node `l`, the singleton `{hT.treeParent o l}` separates
`hT.sector o l` from its complement `(hT.sector o l)ᶜ`. -/
theorem IsTree.separates_sector_compl (hT : T.IsTree) (o l : I) :
    T.SetSeparates (hT.sector o l) (hT.sector o l)ᶜ {hT.treeParent o l} := by
  rw [setSeparates_iff]; intro a ha b hb p
  obtain ⟨x, hx, y, hy, hxy, hxS, hyS⟩ := exists_adj_mem_notMem_support p ha hb
  obtain ⟨_, rfl⟩ := hT.eq_of_adj_sector_notMem_root hxy hxS hyS
  exact ⟨_, hy, rfl⟩

/-- **Exact sector-complement bag overlap**: in a tree decomposition `(T, bag)` of `G` with root
`o` and non-root `l ≠ o`, the overlap `(⋃ s ∈ sector o l, bag s) ∩ (⋃ s ∈ (sector o l)ᶜ, bag s)`
equals the parent-edge separator `bag (hT.treeParent o l) ∩ bag l`. -/
theorem IsTreeDecomposition.biUnion_sector_inter_compl (hTD : G.IsTreeDecomposition T bag)
    {o l : I} (hl : l ≠ o) :
    (⋃ s ∈ hTD.isTree.sector o l, bag s) ∩ (⋃ s ∈ (hTD.isTree.sector o l)ᶜ, bag s) =
      bag (hTD.isTree.treeParent o l) ∩ bag l := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (fun z ⟨hp, hlz⟩ ↦ ?_)
  · rcases hz with ⟨hz₁, hz₂⟩
    rcases Set.mem_iUnion₂.mp hz₁ with ⟨a, haS, hza⟩
    rcases Set.mem_iUnion₂.mp hz₂ with ⟨b, hbS, hzb⟩
    obtain ⟨p⟩ := hTD.preconnected_fiber z ⟨a, hza⟩ ⟨b, hzb⟩
    obtain ⟨x, y, hxy, hxS, hyS⟩ := exists_adj_mem_notMem_walk
      (S := {t : {t : I | z ∈ bag t} | t.val ∈ hTD.isTree.sector o l}) p haS hbS
    obtain ⟨hxl, hypar⟩ := hTD.isTree.eq_of_adj_sector_notMem_root hxy hxS hyS
    exact ⟨hypar ▸ y.property, hxl ▸ x.property⟩
  · exact ⟨Set.mem_biUnion (hTD.isTree.self_mem_sector o l) hlz,
      Set.mem_biUnion (hTD.isTree.notMem_sector_of_isChild (hTD.isTree.isChild_treeParent hl)) hp⟩

/-- **Sector-edge separation in `G`**: in a tree decomposition `(T, bag)` of `G` with root `o`
and non-root `l ≠ o`, the parent-edge separator `bag (hT.treeParent o l) ∩ bag l` separates
`⋃ s ∈ sector o l, bag s` from `⋃ s ∈ (sector o l)ᶜ, bag s` in `G`. -/
theorem IsTreeDecomposition.separates_biUnion_sector (hTD : G.IsTreeDecomposition T bag)
    {o l : I} (hl : l ≠ o) :
    G.SetSeparates (⋃ s ∈ hTD.isTree.sector o l, bag s) (⋃ s ∈ (hTD.isTree.sector o l)ᶜ, bag s)
      (bag (hTD.isTree.treeParent o l) ∩ bag l) := by
  let U₁ : Set V := ⋃ s ∈ hTD.isTree.sector o l, bag s
  let U₂ : Set V := ⋃ s ∈ (hTD.isTree.sector o l)ᶜ, bag s
  have hinter : U₁ ∩ U₂ ⊆ bag (hTD.isTree.treeParent o l) ∩ bag l :=
    (hTD.biUnion_sector_inter_compl hl).subset
  rw [setSeparates_iff]; intro a ha b hb p
  by_cases ha₂ : a ∈ U₂
  · exact ⟨a, p.start_mem_support, hinter ⟨ha, ha₂⟩⟩
  · obtain ⟨_, _, y, hy, hadj, hx₂, hy₂⟩ := exists_adj_mem_notMem_support (S := U₂ᶜ) p ha₂
      (Classical.not_not.mpr hb)
    obtain ⟨t, hxt, hyt⟩ := hTD.exists_bag_of_adj hadj
    have htS : t ∈ hTD.isTree.sector o l := by
      by_contra hnt; exact hx₂ (Set.mem_biUnion hnt hxt)
    exact ⟨y, hy, hinter ⟨Set.mem_biUnion htS hyt, Classical.not_not.mp hy₂⟩⟩

/-- **Leaf-peeling separation**: if `K : Finset I` has `l ∈ K` maximizing `T.vertexLength o l` with
`l ≠ o`, then `bag (treeParent o l) ∩ bag l` separates `bag l` from `⋃ k ∈ K.erase l, bag k` in
`G`. -/
theorem IsTreeDecomposition.separates_bag_erase [DecidableEq I]
    (hTD : G.IsTreeDecomposition T bag) {o l : I} (hl : l ≠ o) {K : Finset I}
    (hmax : ∀ k ∈ K, T.vertexLength o k ≤ T.vertexLength o l) :
    G.SetSeparates (bag l) (⋃ k ∈ K.erase l, bag k) (bag (hTD.isTree.treeParent o l) ∩ bag l) := by
  refine ((hTD.separates_biUnion_sector hl).mono_left
    (Set.subset_biUnion_of_mem (hTD.isTree.self_mem_sector o l))).mono_right ?_
  refine Set.iUnion₂_subset fun k hk ↦ ?_
  have hk_ne : k ≠ l := (Finset.mem_erase.mp hk).1
  have hk_notMem : k ∉ hTD.isTree.sector o l := fun hkS ↦ by
    have hlt := hTD.isTree.vertexLength_lt_of_isAncestor_ne hkS hk_ne.symm
    have hle := hmax k (Finset.erase_subset l K hk)
    omega
  exact Set.subset_biUnion_of_mem (u := bag) hk_notMem

/-- **Tree edge-parent product bijection**: over a finite tree `(T, o)`, indexing `T.edgeFinset`
via `i ↦ s(hT.treeParent o i, i)` gives a bijection with `Finset.univ.erase o`. -/
theorem IsTree.prod_edgeFinset_eq_prod_erase_treeParent {M : Type*} [CommMonoid M]
    [Fintype I] [DecidableEq I] {T : SimpleGraph I} [Fintype T.edgeSet] (hT : T.IsTree) (o : I)
    (f : Sym2 I → M) :
    ∏ e ∈ T.edgeFinset, f e = ∏ i ∈ Finset.univ.erase o, f s(hT.treeParent o i, i) := by
  symm
  refine Finset.prod_bij (fun i _ ↦ s(hT.treeParent o i, i)) (fun i hi ↦ ?_)
    (fun i hi j hj heq ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · exact T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr (hT.adj_treeParent (Finset.ne_of_mem_erase hi)))
  · have hi_ne : i ≠ o := Finset.ne_of_mem_erase hi
    have hj_ne : j ≠ o := Finset.ne_of_mem_erase hj
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · have hli := hT.vertexLength_treeParent_add_one hi_ne
      have hlj := hT.vertexLength_treeParent_add_one hj_ne
      rw [h1, h2] at hli; omega
  · induction e using Sym2.ind with | _ u v =>
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp
        (T.mem_edgeSet.mp (T.mem_edgeFinset.mp he)) with huv | hvu
    · exact ⟨v, Finset.mem_erase.mpr ⟨huv.ne_root, Finset.mem_univ v⟩,
        congrArg (s(·, v)) (hT.isAncestor_treeParent_of_isChild huv)⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨hvu.ne_root, Finset.mem_univ u⟩,
        by rw [hT.isAncestor_treeParent_of_isChild hvu, Sym2.eq_swap]⟩

end RootedSectorSeparation

end SimpleGraph

/-! ### 3. Decomposable Junction-Tree Factorizations for Discrete Markov Fields -/

namespace ProbabilityTheory

section FactorizationTheorems

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]

omit [Fintype (∀ v, α v)] in
/-- Strict positivity of `p` is inherited by every cylinder marginal `cylinderMarginal p S x`. -/
lemma cylinderMarginal_pos_of_pos {p : (∀ v, α v) → ℝ} (hpos : ∀ y, 0 < p y) (S : Set V)
    (x : ∀ v, α v) : 0 < cylinderMarginal p S x :=
  (hpos x).trans_le
    (cylinderMarginal_univ p x ▸ cylinderMarginal_mono_subset (fun y ↦ (hpos y).le)
      (Set.subset_univ S) x)

private lemma cylinderMarginal_biUnion_erase_root {I : Type*} [DecidableEq I]
    {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (o : I) :
    ∀ (n : ℕ) (K : Finset I), K.card = n → o ∈ K →
      (∀ ⦃a u : I⦄, a ∈ K → hTD.isTree.IsAncestor o u a → u ∈ K) → ∀ x : ∀ v, α v,
      (∏ k ∈ K.erase o,
          cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) *
          cylinderMarginal p (⋃ k ∈ K, bag k) x =
        ∏ k ∈ K, cylinderMarginal p (bag k) x := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K hnK hoK hclosed x
    by_cases hsingle : ∀ k ∈ K, k = o
    · have hK_eq : K = {o} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hoK, hsingle⟩
      subst hK_eq; simp
    · obtain ⟨l, hlK, hlmax⟩ := K.exists_max_image (fun k ↦ T.vertexLength o k) ⟨o, hoK⟩
      have hl_ne : l ≠ o := by
        rintro rfl; push Not at hsingle; obtain ⟨k, hkK, hk_ne⟩ := hsingle
        have hpos := hTD.isTree.vertexLength_pos_of_ne hk_ne
        have hle := hlmax k hkK; rw [SimpleGraph.vertexLength_self] at hle; omega
      let K' : Finset I := K.erase l
      have hcardK' : K'.card < n := hnK ▸ Finset.card_erase_lt_of_mem hlK
      have hoK' : o ∈ K' := Finset.mem_erase.mpr ⟨hl_ne.symm, hoK⟩
      have hclosed' : ∀ ⦃a u : I⦄, a ∈ K' → hTD.isTree.IsAncestor o u a → u ∈ K' := by
        intro a u haK' hua
        refine Finset.mem_erase.mpr ⟨fun hu_eq ↦ ?_, hclosed (Finset.erase_subset l K haK') hua⟩
        rw [hu_eq] at hua
        have hlt := hTD.isTree.vertexLength_lt_of_isAncestor_ne hua
          (Finset.ne_of_mem_erase haK').symm
        have hle := hlmax a (Finset.erase_subset l K haK')
        omega
      have hih := ih K'.card hcardK' K' rfl hoK' hclosed' x
      have hparK' : hTD.isTree.treeParent o l ∈ K' := Finset.mem_erase.mpr
        ⟨(hTD.isTree.isChild_treeParent hl_ne).ne,
          hclosed hlK (hTD.isTree.treeParent_isAncestor hl_ne)⟩
      let A : Set V := bag l
      let B : Set V := ⋃ k ∈ K', bag k
      let C : Set V := bag (hTD.isTree.treeParent o l) ∩ bag l
      have hsep : G.SetSeparates A B C := hTD.separates_bag_erase hl_ne hlmax
      have hAB_sub : A ∩ B ⊆ C := fun z ⟨hzA, hzB⟩ ↦ by
        have hz_l : z ∈ ⋃ s ∈ hTD.isTree.sector o l, bag s :=
          Set.mem_biUnion (hTD.isTree.self_mem_sector o l) hzA
        rcases Set.mem_iUnion₂.mp hzB with ⟨k, hkK', hzk⟩
        have hk_not : k ∉ hTD.isTree.sector o l := fun hkS ↦ by
          have hlt := hTD.isTree.vertexLength_lt_of_isAncestor_ne hkS
            (Finset.ne_of_mem_erase hkK').symm
          have hle := hlmax k (Finset.erase_subset l K hkK'); omega
        exact (hTD.biUnion_sector_inter_compl hl_ne).subset
          ⟨hz_l, Set.mem_biUnion hk_not hzk⟩
      have hdisj : Disjoint (A \ C) (B \ C) := Set.disjoint_left.mpr fun z hzA hzB ↦
        hzA.2 (hAB_sub ⟨hzA.1, hzB.1⟩)
      have hCA : C ⊆ A := Set.inter_subset_right
      have hCB : C ⊆ B := Set.inter_subset_left.trans (Set.subset_biUnion_of_mem hparK')
      have hci : configCondIndep hp A B C :=
        (isGlobalMarkov_configCondIndep_iff_forall_separates hp G).mp hGM hsep
      have hstep := (configCondIndep_iff_cylinderMarginal hp hdisj).mp hci x
      have hAC : (A \ C) ∪ C = A := Set.sdiff_union_of_subset hCA
      have hBC : (B \ C) ∪ C = B := Set.sdiff_union_of_subset hCB
      have hABC : (A \ C) ∪ (B \ C) ∪ C = A ∪ B := by
        calc (A \ C) ∪ (B \ C) ∪ C = (A \ C) ∪ ((B \ C) ∪ C) := Set.union_assoc _ _ _
          _ = (A \ C) ∪ B := by rw [hBC]
          _ = (A \ C) ∪ (C ∪ B) := by rw [Set.union_eq_self_of_subset_left hCB]
          _ = ((A \ C) ∪ C) ∪ B := (Set.union_assoc _ _ _).symm
          _ = A ∪ B := by rw [hAC]
      rw [hABC, hAC, hBC] at hstep
      have hU_eq : A ∪ B = ⋃ k ∈ K, bag k := by
        have hK_eq : K = insert l K' := (Finset.insert_erase hlK).symm
        conv_rhs => rw [hK_eq]
        exact (Finset.set_biUnion_insert l K' bag).symm
      rw [hU_eq] at hstep
      have hl_er : l ∈ K.erase o := Finset.mem_erase.mpr ⟨hl_ne, hlK⟩
      have her_eq : (K.erase o).erase l = K'.erase o := by
        ext y; simp only [Finset.mem_erase, K']; tauto
      have hprod_sep : (∏ k ∈ K.erase o,
            cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) =
          cylinderMarginal p C x * ∏ k ∈ K'.erase o,
            cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x := by
        rw [← Finset.mul_prod_erase (K.erase o) _ hl_er, her_eq, SimpleGraph.edgeBagSep_mk]
      have hprod_bag : (∏ k ∈ K, cylinderMarginal p (bag k) x) =
          cylinderMarginal p A x * ∏ k ∈ K', cylinderMarginal p (bag k) x :=
        (Finset.mul_prod_erase K _ hlK).symm
      rw [hprod_sep, hprod_bag]
      calc (cylinderMarginal p C x * ∏ k ∈ K'.erase o,
              cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) *
            cylinderMarginal p (⋃ k ∈ K, bag k) x
          = (∏ k ∈ K'.erase o,
              cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) *
            (cylinderMarginal p (⋃ k ∈ K, bag k) x * cylinderMarginal p C x) := by ring
        _ = (∏ k ∈ K'.erase o,
              cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) *
            (cylinderMarginal p A x * cylinderMarginal p B x) := by rw [hstep]
        _ = cylinderMarginal p A x * ((∏ k ∈ K'.erase o,
              cylinderMarginal p (SimpleGraph.edgeBagSep bag s(hTD.isTree.treeParent o k, k)) x) *
            cylinderMarginal p B x) := by ring
        _ = cylinderMarginal p A x * ∏ k ∈ K', cylinderMarginal p (bag k) x := by rw [hih]

/-- **Rooted multiplicative junction-tree factorization without positivity**: for any global Markov
probability distribution `p` over `G`, finite tree decomposition `(T, bag)`, and root `o : I`,
multiplying `p x` by the product of parent-edge separator marginals yields the product of bag
marginals. -/
theorem IsGlobalMarkov.prod_erase_treeParent_mul_eq_prod_bag_of_isTreeDecomposition {I : Type*}
    [Fintype I] [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (o : I) (x : ∀ v, α v) :
    (∏ i ∈ Finset.univ.erase o, cylinderMarginal p (bag (hTD.isTree.treeParent o i) ∩ bag i) x) *
        p x =
      ∏ i : I, cylinderMarginal p (bag i) x := by
  have hmain := cylinderMarginal_biUnion_erase_root hTD hp hGM o (Finset.univ : Finset I).card
    Finset.univ rfl (Finset.mem_univ o) (fun _ _ _ _ ↦ Finset.mem_univ _) x
  have hcov : (⋃ k ∈ (Finset.univ : Finset I), bag k) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hTD.iUnion_eq_univ
  rwa [hcov, cylinderMarginal_univ] at hmain

/-- **Unrooted multiplicative junction-tree factorization without positivity**: for any global
Markov probability distribution `p` over `G` and finite tree decomposition `(T, bag)`,
`(∏ e ∈ T.edgeFinset, cylinderMarginal p (edgeBagSep bag e) x) * p x =`
`∏ i, cylinderMarginal p (bag i) x`. -/
theorem IsGlobalMarkov.prod_edgeBagSep_mul_eq_prod_bag_of_isTreeDecomposition {I : Type*}
    [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I} [Fintype T.edgeSet] {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (x : ∀ v, α v) :
    (∏ e ∈ T.edgeFinset, cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x) * p x =
      ∏ i : I, cylinderMarginal p (bag i) x := by
  classical
  obtain ⟨o⟩ := hTD.isTree.connected.nonempty
  have hbij := hTD.isTree.prod_edgeFinset_eq_prod_erase_treeParent o
    (fun e ↦ cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x)
  rw [hbij]
  simp only [SimpleGraph.edgeBagSep_mk]
  exact hGM.prod_erase_treeParent_mul_eq_prod_bag_of_isTreeDecomposition hTD hp o x

/-- **Unrooted quotient junction-tree factorization** under explicit nonzero separator marginals.
-/
theorem IsGlobalMarkov.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition {I : Type*}
    [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I} [Fintype T.edgeSet] {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) {x : ∀ v, α v}
    (hne : ∀ e ∈ T.edgeFinset, cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x ≠ 0) :
    p x = (∏ i : I, cylinderMarginal p (bag i) x) /
      ∏ e ∈ T.edgeFinset, cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x := by
  have hprod : (∏ e ∈ T.edgeFinset, cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  exact (eq_div_iff hprod).mpr
    ((mul_comm _ _).trans (hGM.prod_edgeBagSep_mul_eq_prod_bag_of_isTreeDecomposition hTD hp x))

/-- **Unrooted quotient junction-tree factorization** for strictly positive global Markov laws. -/
theorem IsGlobalMarkov.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition_of_pos {I : Type*}
    [Fintype I] {G : SimpleGraph V} {T : SimpleGraph I} [Fintype T.edgeSet] {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ y, 0 < p y) (hGM : IsGlobalMarkov G (configCondIndep hp)) (x : ∀ v, α v) :
    p x = (∏ i : I, cylinderMarginal p (bag i) x) /
      ∏ e ∈ T.edgeFinset, cylinderMarginal p (SimpleGraph.edgeBagSep bag e) x :=
  hGM.eq_prod_bag_div_prod_edgeBagSep_of_isTreeDecomposition hTD hp fun _ _ ↦
    (cylinderMarginal_pos_of_pos hpos _ x).ne'

/-- **Rooted quotient junction-tree factorization**
(`P(X_{C_o}) * ∏_{i ≠ o} P(X_{C_i}) / P(X_{pa(i) ∩ i})`) under explicit nonzero separator
marginals. -/
theorem IsGlobalMarkov.eq_mul_prod_div_treeParent_of_isTreeDecomposition {I : Type*}
    [Fintype I] [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) (o : I) {x : ∀ v, α v}
    (hne : ∀ i ∈ Finset.univ.erase o,
      cylinderMarginal p (bag (hTD.isTree.treeParent o i) ∩ bag i) x ≠ 0) :
    p x = cylinderMarginal p (bag o) x * ∏ i ∈ Finset.univ.erase o,
      cylinderMarginal p (bag i) x /
        cylinderMarginal p (bag (hTD.isTree.treeParent o i) ∩ bag i) x := by
  have hmul := hGM.prod_erase_treeParent_mul_eq_prod_bag_of_isTreeDecomposition hTD hp o x
  have hden : (∏ i ∈ Finset.univ.erase o,
      cylinderMarginal p (bag (hTD.isTree.treeParent o i) ∩ bag i) x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  rw [← Finset.mul_prod_erase (Finset.univ : Finset I) _ (Finset.mem_univ o)] at hmul
  rw [(eq_div_iff hden).mpr ((mul_comm _ _).trans hmul), mul_div_assoc, ← Finset.prod_div_distrib]

/-- **Rooted quotient junction-tree factorization** for strictly positive global Markov laws. -/
theorem IsGlobalMarkov.eq_mul_prod_div_treeParent_of_isTreeDecomposition_of_pos {I : Type*}
    [Fintype I] [DecidableEq I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ y, 0 < p y) (hGM : IsGlobalMarkov G (configCondIndep hp)) (o : I)
    (x : ∀ v, α v) :
    p x = cylinderMarginal p (bag o) x * ∏ i ∈ Finset.univ.erase o,
      cylinderMarginal p (bag i) x /
        cylinderMarginal p (bag (hTD.isTree.treeParent o i) ∩ bag i) x :=
  hGM.eq_mul_prod_div_treeParent_of_isTreeDecomposition hTD hp o fun _ _ ↦
    (cylinderMarginal_pos_of_pos hpos _ x).ne'

/-- **Chordal global-Markov junction-tree factorization (multiplicative, no positivity)**: if `G`
is chordal and `p` satisfies the global Markov property over `G`, then `G` admits a canonical
junction tree `T` on `G.maximalCliquesFinset` satisfying
`(∏ e ∈ T.edgeFinset, P(X_{sep(e)} = x_{sep(e)})) * p(x) =`
`∏ C ∈ G.maximalCliquesFinset, P(X_C = x_C)`. -/
theorem IsGlobalMarkov.exists_junctionTree_factorization_of_isChordal {G : SimpleGraph V}
    (hchord : G.IsChordal) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          (∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x) *
            p x =
          ∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x := by
  obtain ⟨T, hJT⟩ := hchord.exists_isJunctionTree_on_maximalCliques
  refine ⟨T, hJT, fun [Fintype T.edgeSet] x ↦ ?_⟩
  have hfac :=
    hGM.prod_edgeBagSep_mul_eq_prod_bag_of_isTreeDecomposition hJT.isTreeDecomposition hp x
  rwa [Finset.prod_coe_sort G.maximalCliquesFinset (fun C ↦ cylinderMarginal p (C : Set V) x)]
    at hfac

/-- **Chordal global-Markov quotient factorization**: strictly positive global Markov laws on a
chordal graph factorize as
`(∏_{C ∈ maximalCliques} P(X_C = x_C)) / (∏_{e ∈ E(T)} P(X_{sep(e)} = x_{sep(e)}))`. -/
theorem IsGlobalMarkov.exists_junctionTree_div_factorization_of_isChordal {G : SimpleGraph V}
    (hchord : G.IsChordal) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ y, 0 < p y)
    (hGM : IsGlobalMarkov G (configCondIndep hp)) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          p x = (∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
            ∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x := by
  obtain ⟨T, hJT, hmul⟩ := hGM.exists_junctionTree_factorization_of_isChordal hchord hp
  refine ⟨T, hJT, fun [Fintype T.edgeSet] x ↦ (eq_div_iff ?_).mpr ((mul_comm _ _).trans (hmul x))⟩
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (cylinderMarginal_pos_of_pos hpos _ x).ne'

/-- **Chordal pairwise-Markov junction-tree factorization**: under strict positivity, the pairwise
Markov property on a chordal graph `G` yields exact junction-tree factorization. -/
theorem IsPairwiseMarkov.exists_junctionTree_factorization_of_isChordal_of_pos
    {G : SimpleGraph V} (hchord : G.IsChordal) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ y, 0 < p y) (hPM : IsPairwiseMarkov G (configCondIndep hp)) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          (∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x) *
            p x =
          ∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x :=
  ((isGlobalMarkov_configCondIndep_iff_isPairwiseMarkov_of_pos G hp hpos).mpr
    hPM).exists_junctionTree_factorization_of_isChordal hchord hp

/-- **Clique-factorization to junction-tree marginal factorization** on chordal graphs. -/
theorem HasPosCliqueFactorization.exists_junctionTree_factorization_of_isChordal
    {G : SimpleGraph V} (hchord : G.IsChordal) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hfac : HasPosCliqueFactorization G p) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          (∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x) *
            p x =
          ∏ C ∈ G.maximalCliquesFinset, cylinderMarginal p (C : Set V) x :=
  (hfac.isGlobalMarkov hp).exists_junctionTree_factorization_of_isChordal hchord hp

/-- **`d`-chordal junction-tree factorization (multiplicative)**: if `G` is `d`-chordal and `p`
satisfies the global Markov property over `G.graphPower d` (independence beyond distance `d`), then
`p` factorizes over a junction tree of maximal `d`-cliques `(G.graphPower d).maximalCliquesFinset`.
-/
theorem IsGlobalMarkov.exists_distChordal_junctionTree_factorization {G : SimpleGraph V} {d : ℕ}
    (hchord : G.IsDistChordal d) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep hp)) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset},
      (G.graphPower d).IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          (∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x) *
            p x =
          ∏ C ∈ (G.graphPower d).maximalCliquesFinset, cylinderMarginal p (C : Set V) x :=
  hGM.exists_junctionTree_factorization_of_isChordal (SimpleGraph.isDistChordal_iff.mp hchord) hp

/-- **`d`-chordal junction-tree quotient factorization** for strictly positive global Markov laws
with independence beyond distance `d`. -/
theorem IsGlobalMarkov.exists_distChordal_junctionTree_div_factorization {G : SimpleGraph V}
    {d : ℕ} (hchord : G.IsDistChordal d) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ y, 0 < p y) (hGM : IsGlobalMarkov (G.graphPower d) (configCondIndep hp)) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ (G.graphPower d).maximalCliquesFinset},
      (G.graphPower d).IsJunctionTree T (fun C ↦ (C.val : Set V)) ∧
        ∀ [Fintype T.edgeSet] (x : ∀ v, α v),
          p x = (∏ C ∈ (G.graphPower d).maximalCliquesFinset, cylinderMarginal p (C : Set V) x) /
            ∏ e ∈ T.edgeFinset,
              cylinderMarginal p (SimpleGraph.edgeBagSep (fun C ↦ (C.val : Set V)) e) x :=
  hGM.exists_junctionTree_div_factorization_of_isChordal
    (SimpleGraph.isDistChordal_iff.mp hchord) hp hpos

end FactorizationTheorems

end ProbabilityTheory

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section DistanceChordalWitnesses

namespace SimpleGraph

/-- The maximal cliques of `cycleGraph 4` are its four edges `{0, 1}, {1, 2}, {2, 3}, {3, 0}`. -/
theorem maximalCliquesFinset_cycleGraph_four :
    (cycleGraph 4).maximalCliquesFinset = {{0, 1}, {1, 2}, {2, 3}, {3, 0}} := by
  have hdec : ∀ C : Finset (Fin 4),
      ((cycleGraph 4).IsClique (C : Set (Fin 4)) ∧
        ∀ x : Fin 4, x ∉ C → ∃ y ∈ C, ¬ (cycleGraph 4).Adj x y) ↔
      C ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) := by decide
  ext C; rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

/-- `cycleGraph 4` is not `1`-chordal. -/
theorem not_isDistChordal_one_cycleGraph_four : ¬ (cycleGraph 4).IsDistChordal 1 := by
  rw [isDistChordal_one_iff]; exact not_isChordal_cycleGraph_four

/-- The second distance power `(cycleGraph 4).graphPower 2` is complete, so `cycleGraph 4` is
`2`-chordal. -/
theorem isDistChordal_two_cycleGraph_four : (cycleGraph 4).IsDistChordal 2 := by
  have htop : (cycleGraph 4).graphPower 2 = ⊤ := by
    ext u v
    simp only [graphPower_adj, top_adj]
    refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
    have hstep {a b : Fin 4} (hadj : (cycleGraph 4).Adj a b) : (cycleGraph 4).edist a b ≤ 2 :=
      (edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
    have htwo {a m b : Fin 4} (h₁ : (cycleGraph 4).Adj a m) (h₂ : (cycleGraph 4).Adj m b) :
        (cycleGraph 4).edist a b ≤ 2 :=
      edist_le (.cons h₁ (.cons h₂ .nil))
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact hstep (by decide)
    · exact htwo (m := 1) (by decide) (by decide)
    · exact hstep (by decide)
    · exact hstep (by decide)
    · exact (huv rfl).elim
    · exact hstep (by decide)
    · exact htwo (m := 2) (by decide) (by decide)
    · exact htwo (m := 1) (by decide) (by decide)
    · exact hstep (by decide)
    · exact (huv rfl).elim
    · exact hstep (by decide)
    · exact hstep (by decide)
    · exact htwo (m := 2) (by decide) (by decide)
    · exact hstep (by decide)
    · exact (huv rfl).elim
  rw [isDistChordal_iff, htop]; exact isChordal_top

private lemma not_graphPower_two_cycleGraph_eight_adj_0_4 :
    ¬ ((cycleGraph 8).graphPower 2).Adj 0 4 := by
  rw [graphPower_adj]; rintro ⟨-, hed⟩
  have hle : ∀ {u v : Fin 8} (p : (cycleGraph 8).Walk u v),
      u = 0 → v = 4 → ¬ p.length ≤ 2 := by
    intro u v p hu hv hlen
    subst hu hv
    cases p with
    | @cons _ w _ hadj q =>
      cases q with
      | nil => exact absurd hadj (by decide)
      | @cons _ z _ hadj₂ r =>
        cases r with
        | nil =>
          fin_cases w
          · exact absurd hadj (by decide)
          · exact absurd hadj₂ (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj₂ (by decide)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
  have hplen : p.length ≤ 2 := by exact_mod_cast (hp ▸ hed)
  exact hle p rfl rfl hplen

private lemma not_graphPower_two_cycleGraph_eight_adj_2_6 :
    ¬ ((cycleGraph 8).graphPower 2).Adj 2 6 := by
  rw [graphPower_adj]; rintro ⟨-, hed⟩
  have hle : ∀ {u v : Fin 8} (p : (cycleGraph 8).Walk u v),
      u = 2 → v = 6 → ¬ p.length ≤ 2 := by
    intro u v p hu hv hlen
    subst hu hv
    cases p with
    | @cons _ w _ hadj q =>
      cases q with
      | nil => exact absurd hadj (by decide)
      | @cons _ z _ hadj₂ r =>
        cases r with
        | nil =>
          fin_cases w
          · exact absurd hadj (by decide)
          · exact absurd hadj₂ (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj₂ (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
  have hplen : p.length ≤ 2 := by exact_mod_cast (hp ▸ hed)
  exact hle p rfl rfl hplen

/-- `cycleGraph 8` is not `2`-chordal because `0 - 2 - 4 - 6 - 0` forms a chordless `4`-cycle
in `(cycleGraph 8).graphPower 2`. -/
theorem not_isDistChordal_two_cycleGraph_eight : ¬ (cycleGraph 8).IsDistChordal 2 := by
  rw [isDistChordal_iff, isChordal_iff]; push Not
  have hstep (a m b : Fin 8) (h₁ : (cycleGraph 8).Adj a m) (h₂ : (cycleGraph 8).Adj m b)
      (hab : a ≠ b) : ((cycleGraph 8).graphPower 2).Adj a b :=
    graphPower_adj.mpr ⟨hab, edist_le (.cons h₁ (.cons h₂ .nil))⟩
  have a02 := hstep 0 1 2 (by decide) (by decide) (by decide)
  have a24 := hstep 2 3 4 (by decide) (by decide) (by decide)
  have a46 := hstep 4 5 6 (by decide) (by decide) (by decide)
  have a60 := hstep 6 7 0 (by decide) (by decide) (by decide)
  let c : ((cycleGraph 8).graphPower 2).Walk 0 0 :=
    .cons a02 (.cons a24 (.cons a46 (.cons a60 .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩
  have hcl : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hadj
    simp only [c, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    have hadj' : ∀ {u v : Fin 8},
        ((cycleGraph 8).graphPower 2).Adj u v → (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
          (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) → False := by
      rintro u v huv (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact not_graphPower_two_cycleGraph_eight_adj_0_4 huv
      · exact not_graphPower_two_cycleGraph_eight_adj_0_4 huv.symm
      · exact not_graphPower_two_cycleGraph_eight_adj_2_6 huv
      · exact not_graphPower_two_cycleGraph_eight_adj_2_6 huv.symm
    have hx' : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> tauto
    have hy' : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 := by
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> tauto
    rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact List.mem_cons_self
    · exact (hadj' hadj (Or.inl ⟨rfl, rfl⟩)).elim
    · rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [Sym2.eq_swap]; exact List.mem_cons_self
    · exact (hadj.ne rfl).elim
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact (hadj' hadj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
    · exact (hadj' hadj (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
    · rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact (hadj.ne rfl).elim
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact (hadj' hadj (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim
    · rw [Sym2.eq_swap]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact (hadj.ne rfl).elim
  exact ⟨0, c, hc, by simp [c], hcl⟩

end SimpleGraph

end DistanceChordalWitnesses

namespace ProbabilityTheory

section FactorizationWitnesses

private def finThreeBitEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
  finThreeBoolEquiv

private def finFourBitEquiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
  ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2,
    fun x ↦ (x 0, x 1, x 2, x 3), fun ⟨_, _, _, _⟩ ↦ rfl,
    fun x ↦ by funext i; fin_cases i <;> rfl⟩

private lemma sum_fin_four_bit (f : (Fin 4 → Bool) → ℝ) :
    (∑ x : Fin 4 → Bool, f x) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f (finFourBitEquiv (a, b, c, d)) :=
  (finFourBitEquiv.sum_comp f).symm.trans <|
    (Fintype.sum_prod_type _).trans <| Finset.sum_congr rfl fun _ _ ↦
      (Fintype.sum_prod_type _).trans <| Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma cylinderMarginal_fin_four_bit (p : (Fin 4 → Bool) → ℝ) (S : Set (Fin 4))
    [DecidablePred (· ∈ S)] (x : Fin 4 → Bool) :
    cylinderMarginal p S x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        if ((0 : Fin 4) ∈ S → a = x 0) ∧ ((1 : Fin 4) ∈ S → b = x 1) ∧
            ((2 : Fin 4) ∈ S → c = x 2) ∧ ((3 : Fin 4) ∈ S → d = x 3) then
          p (finFourBitEquiv (a, b, c, d)) else 0 := by
  rw [cylinderMarginal_eq_sum, sum_fin_four_bit]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [finFourBitEquiv]

/-- Strictly positive Markov chain distribution on `Fin 3 → Bool` along `SimpleGraph.pathGraph 3`,
weighting matching adjacent bits by `2` and mismatches by `1`. -/
noncomputable def pathThreeChainDist (x : Fin 3 → Bool) : ℝ :=
  (if x 0 = x 1 then (2 : ℝ) else 1) * (if x 1 = x 2 then 2 else 1) / 18

/-- Evaluation formula for `ProbabilityTheory.pathThreeChainDist`. -/
@[simp, grind =]
lemma pathThreeChainDist_apply (x : Fin 3 → Bool) :
    pathThreeChainDist x =
      (if x 0 = x 1 then (2 : ℝ) else 1) * (if x 1 = x 2 then 2 else 1) / 18 := rfl

/-- `pathThreeChainDist` is a strictly positive probability distribution on `Fin 3 → Bool`. -/
theorem isProbDist_pathThreeChainDist : IsProbDist pathThreeChainDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · rw [pathThreeChainDist_apply]; positivity
  · rw [sum_fin_three_bool]
    simp only [Fintype.sum_bool, pathThreeChainDist_apply, finThreeBoolEquiv_apply]
    norm_num

/-- `pathThreeChainDist` admits a positive clique factorization over `SimpleGraph.pathGraph 3`. -/
theorem hasPosCliqueFactorization_pathThreeChainDist :
    HasPosCliqueFactorization (SimpleGraph.pathGraph 3) pathThreeChainDist := by
  refine HasPosCliqueFactorization.of_prod_cliques (ι := Fin 2)
    (fun | 0 => {0, 1} | 1 => {1, 2})
    (fun | 0 => fun x ↦ (if x 0 = x 1 then (2 : ℝ) else 1) / 18
         | 1 => fun x ↦ if x 1 = x 2 then (2 : ℝ) else 1)
    (fun i x ↦ by fin_cases i <;> positivity)
    (fun i x y hxy ↦ by
      fin_cases i
      · simp [hxy 0 (by simp), hxy 1 (by simp)]
      · simp [hxy 1 (by simp), hxy 2 (by simp)])
    (fun i ↦ by
      fin_cases i
      · intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp_all [SimpleGraph.pathGraph_adj]
      · intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp_all [SimpleGraph.pathGraph_adj])
    fun x ↦ by rw [Fin.prod_univ_two, pathThreeChainDist_apply]; ring

/-- `pathThreeChainDist` satisfies the global Markov property over `SimpleGraph.pathGraph 3`. -/
theorem isGlobalMarkov_pathThreeChainDist :
    IsGlobalMarkov (SimpleGraph.pathGraph 3) (configCondIndep isProbDist_pathThreeChainDist) :=
  hasPosCliqueFactorization_pathThreeChainDist.isGlobalMarkov isProbDist_pathThreeChainDist

/-- Strictly positive chordal Markov distribution on `Fin 4 → Bool` over
`SimpleGraph.diamondGraph`, with triangle factors on `{0, 1, 2}` and `{1, 2, 3}`. -/
noncomputable def diamondMarkovDist (x : Fin 4 → Bool) : ℝ :=
  (if x 0 = x 1 ∧ x 1 = x 2 then (2 : ℝ) else 1) *
    (if x 1 = x 2 ∧ x 2 = x 3 then 2 else 1) / 26

/-- Evaluation formula for `ProbabilityTheory.diamondMarkovDist`. -/
@[simp, grind =]
lemma diamondMarkovDist_apply (x : Fin 4 → Bool) :
    diamondMarkovDist x = (if x 0 = x 1 ∧ x 1 = x 2 then (2 : ℝ) else 1) *
      (if x 1 = x 2 ∧ x 2 = x 3 then 2 else 1) / 26 := rfl

/-- `diamondMarkovDist` is a strictly positive probability distribution on `Fin 4 → Bool`. -/
theorem isProbDist_diamondMarkovDist : IsProbDist diamondMarkovDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · rw [diamondMarkovDist_apply]; positivity
  · rw [sum_fin_four_bit]
    simp only [Fintype.sum_bool, diamondMarkovDist_apply, finFourBitEquiv, Equiv.coe_fn_mk]
    norm_num

/-- `diamondMarkovDist` admits a positive clique factorization over `SimpleGraph.diamondGraph`. -/
theorem hasPosCliqueFactorization_diamondMarkovDist :
    HasPosCliqueFactorization SimpleGraph.diamondGraph diamondMarkovDist := by
  refine HasPosCliqueFactorization.of_prod_cliques (ι := Fin 2)
    (fun | 0 => {0, 1, 2} | 1 => {1, 2, 3})
    (fun | 0 => fun x ↦ (if x 0 = x 1 ∧ x 1 = x 2 then (2 : ℝ) else 1) / 26
         | 1 => fun x ↦ if x 1 = x 2 ∧ x 2 = x 3 then (2 : ℝ) else 1)
    (fun i x ↦ by fin_cases i <;> positivity)
    (fun i x y hxy ↦ by
      fin_cases i
      · simp [hxy 0 (by simp), hxy 1 (by simp), hxy 2 (by simp)]
      · simp [hxy 1 (by simp), hxy 2 (by simp), hxy 3 (by simp)])
    (fun i ↦ by
      fin_cases i
      · intro a ha b hb hne; fin_cases a <;> fin_cases b <;> simp_all
      · intro a ha b hb hne; fin_cases a <;> fin_cases b <;> simp_all)
    fun x ↦ by rw [Fin.prod_univ_two, diamondMarkovDist_apply]; ring

/-- `diamondMarkovDist` satisfies the global Markov property over `SimpleGraph.diamondGraph`,
realizing chordal junction-tree factorization on a cyclic graph with non-singleton separator
`{1, 2}`. -/
theorem isGlobalMarkov_diamondMarkovDist :
    IsGlobalMarkov SimpleGraph.diamondGraph (configCondIndep isProbDist_diamondMarkovDist) :=
  hasPosCliqueFactorization_diamondMarkovDist.isGlobalMarkov isProbDist_diamondMarkovDist

/-- Strictly positive four-cycle Ising distribution on `Fin 4 → Bool`:
`(∏ i : Fin 4, if x i = x (i + 1) then 2 else 1) / 82`. -/
noncomputable def c4RingDist (x : Fin 4 → Bool) : ℝ :=
  (∏ i : Fin 4, if x i = x (i + 1) then (2 : ℝ) else 1) / 82

/-- Evaluation formula for `ProbabilityTheory.c4RingDist`. -/
@[simp, grind =]
lemma c4RingDist_apply (x : Fin 4 → Bool) :
    c4RingDist x = (∏ i : Fin 4, if x i = x (i + 1) then (2 : ℝ) else 1) / 82 := rfl

/-- `c4RingDist` is strictly positive on every configuration `Fin 4 → Bool`. -/
lemma c4RingDist_pos (x : Fin 4 → Bool) : 0 < c4RingDist x := by
  rw [c4RingDist_apply]; positivity

/-- `c4RingDist` is a valid probability distribution on `Fin 4 → Bool`. -/
theorem isProbDist_c4RingDist : IsProbDist c4RingDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ (c4RingDist_pos x).le, ?_⟩
  rw [sum_fin_four_bit]
  simp only [Fintype.sum_bool, c4RingDist_apply, Fin.prod_univ_four, finFourBitEquiv,
    Equiv.coe_fn_mk]
  norm_num

/-- `c4RingDist` admits a positive clique factorization over `SimpleGraph.cycleGraph 4`. -/
theorem hasPosCliqueFactorization_c4RingDist :
    HasPosCliqueFactorization (SimpleGraph.cycleGraph 4) c4RingDist := by
  refine HasPosCliqueFactorization.of_prod_cliques (ι := Fin 4)
    (fun i ↦ {i, i + 1})
    (fun i x ↦ (if x i = x (i + 1) then (2 : ℝ) else 1) / if i = 0 then 82 else 1)
    (fun i x ↦ by fin_cases i <;> positivity)
    (fun i x y hxy ↦ by
      have h1 := hxy i (by simp)
      have h2 := hxy (i + 1) (by simp)
      simp [h1, h2])
    (fun i a ha b hb hne ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      have hadj : (SimpleGraph.cycleGraph 4).Adj i (i + 1) :=
        TauCeti.cycleGraph_adj_add_one (by decide) i
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hne rfl).elim, hadj, hadj.symm, (hne rfl).elim])
    fun x ↦ by
      rw [c4RingDist_apply, Finset.prod_div_distrib,
        show (∏ i : Fin 4, if i = (0 : Fin 4) then (82 : ℝ) else 1) = 82 by
          rw [Fin.prod_univ_four]; norm_num]

/-- `c4RingDist` satisfies the global Markov property over `SimpleGraph.cycleGraph 4`. -/
theorem isGlobalMarkov_c4RingDist :
    IsGlobalMarkov (SimpleGraph.cycleGraph 4) (configCondIndep isProbDist_c4RingDist) :=
  hasPosCliqueFactorization_c4RingDist.isGlobalMarkov isProbDist_c4RingDist

private lemma cylinderMarginal_c4RingDist_zero_one :
    cylinderMarginal c4RingDist ({0, 1} : Set (Fin 4)) (fun _ ↦ false) = 14 / 41 := by
  classical
  rw [cylinderMarginal_fin_four_bit]
  simp only [Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff, c4RingDist_apply,
    Fin.prod_univ_four, finFourBitEquiv, Equiv.coe_fn_mk]
  norm_num

private lemma cylinderMarginal_c4RingDist_one_two :
    cylinderMarginal c4RingDist ({1, 2} : Set (Fin 4)) (fun _ ↦ false) = 14 / 41 := by
  classical
  rw [cylinderMarginal_fin_four_bit]
  simp only [Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff, c4RingDist_apply,
    Fin.prod_univ_four, finFourBitEquiv, Equiv.coe_fn_mk]
  norm_num

private lemma cylinderMarginal_c4RingDist_two_three :
    cylinderMarginal c4RingDist ({2, 3} : Set (Fin 4)) (fun _ ↦ false) = 14 / 41 := by
  classical
  rw [cylinderMarginal_fin_four_bit]
  simp only [Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff, c4RingDist_apply,
    Fin.prod_univ_four, finFourBitEquiv, Equiv.coe_fn_mk]
  norm_num

private lemma cylinderMarginal_c4RingDist_three_zero :
    cylinderMarginal c4RingDist ({3, 0} : Set (Fin 4)) (fun _ ↦ false) = 14 / 41 := by
  classical
  rw [cylinderMarginal_fin_four_bit]
  simp only [Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff, c4RingDist_apply,
    Fin.prod_univ_four, finFourBitEquiv, Equiv.coe_fn_mk]
  norm_num

private lemma cylinderMarginal_c4RingDist_subsingleton {S : Finset (Fin 4)} (hS : S.card ≤ 1) :
    ∃ e : ℕ, e ≤ 1 ∧
      cylinderMarginal c4RingDist (S : Set (Fin 4)) (fun _ ↦ false) = (1 / 2 : ℝ) ^ e := by
  classical
  have hsingle (v : Fin 4) :
      cylinderMarginal c4RingDist ({v} : Set (Fin 4)) (fun _ ↦ false) = 1 / 2 := by
    rw [cylinderMarginal_fin_four_bit]
    fin_cases v <;> (
      simp only [Fintype.sum_bool, Set.mem_singleton_iff, c4RingDist_apply,
        Fin.prod_univ_four, finFourBitEquiv, Equiv.coe_fn_mk]
      norm_num)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, cylinderMarginal_empty,
      isProbDist_c4RingDist.sum_eq_one]
    exact ⟨0, by omega, by norm_num⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, hsingle v]
    exact ⟨1, le_rfl, by norm_num⟩

/-- **Necessity of chordality for junction-tree factorization**: although `c4RingDist` is strictly
positive and globally Markov over `SimpleGraph.cycleGraph 4`, no finite family `S` of vertex
subsets of cardinality `≤ 1` can balance its maximal-clique marginal product at `fun _ ↦ false`. -/
theorem not_exists_tree_singleton_factorization_c4RingDist :
    ¬ ∃ (r : ℕ) (S : Fin r → Finset (Fin 4)), (∀ i, (S i).card ≤ 1) ∧
      (∏ i, cylinderMarginal c4RingDist (S i : Set (Fin 4)) (fun _ ↦ false)) *
          c4RingDist (fun _ ↦ false) =
        ∏ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset,
          cylinderMarginal c4RingDist (C : Set (Fin 4)) (fun _ ↦ false) := by
  rintro ⟨r, S, hcard, heq⟩
  have hpow : ∀ i : Fin r, ∃ e : ℕ,
      cylinderMarginal c4RingDist (S i : Set (Fin 4)) (fun _ ↦ false) = (1 / 2 : ℝ) ^ e := by
    intro i; obtain ⟨e, _, he⟩ := cylinderMarginal_c4RingDist_subsingleton (hcard i); exact ⟨e, he⟩
  choose e he using hpow
  have hLHS : (∏ i : Fin r, cylinderMarginal c4RingDist (S i : Set (Fin 4)) (fun _ ↦ false)) *
      c4RingDist (fun _ ↦ false) = (1 / 2 : ℝ) ^ (∑ i : Fin r, e i) * (8 / 41) := by
    have hp : (∏ i : Fin r, (1 / 2 : ℝ) ^ e i) = (1 / 2 : ℝ) ^ (∑ i : Fin r, e i) :=
      Finset.prod_pow_eq_pow_sum Finset.univ e (1 / 2 : ℝ)
    have hc : c4RingDist (fun _ ↦ false) = 8 / 41 := by
      rw [c4RingDist_apply, Fin.prod_univ_four]; norm_num
    rw [Finset.prod_congr rfl fun i _ ↦ he i, hp, hc]
  have hRHS : (∏ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset,
      cylinderMarginal c4RingDist (C : Set (Fin 4)) (fun _ ↦ false)) = (14 / 41 : ℝ) ^ 4 := by
    rw [SimpleGraph.maximalCliquesFinset_cycleGraph_four]
    have h01 : ({0, 1} : Finset (Fin 4)) ∉
        ({({1, 2} : Finset (Fin 4)), {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) := by decide
    have h12 : ({1, 2} : Finset (Fin 4)) ∉
        ({({2, 3} : Finset (Fin 4)), {3, 0}} : Finset (Finset (Fin 4))) := by decide
    have h23 : ({2, 3} : Finset (Fin 4)) ≠ ({3, 0} : Finset (Fin 4)) := by decide
    rw [Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_pair h23]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [cylinderMarginal_c4RingDist_zero_one, cylinderMarginal_c4RingDist_one_two,
      cylinderMarginal_c4RingDist_two_three, cylinderMarginal_c4RingDist_three_zero]
    ring
  rw [hLHS, hRHS] at heq
  set k : ℕ := ∑ i : Fin r, e i
  by_cases hk : k ≤ 3
  · have hge : (1 / 2 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  · have h4 : 4 ≤ k := by omega
    have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
    linarith

end FactorizationWitnesses

end ProbabilityTheory
