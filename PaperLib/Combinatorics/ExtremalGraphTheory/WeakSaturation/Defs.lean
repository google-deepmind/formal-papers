module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Weak Saturation of Simple Graphs

Weak saturation (graph bootstrap percolation, Bollobás 1968) of a host simple graph `G` with
respect to a pattern simple graph `F`: `G` is weakly `F`-saturated
(`PaperLib.SimpleGraph.IsWeaklySaturated`) if `⊤` can be reached from `G` by a finite sequence of
missing-edge additions each of which participates in a copy of `F`.

This module develops the inductive weak saturation predicate, monotonicity, pattern and host
isomorphism invariance, sequential (`List (Sym2 V)`), parallel batch (`Set (Sym2 V)` /
`Finset (Sym2 V)`), and induced-clique gluing closure criteria, first-edge deletion containment and
the `|E(F)| - 1` edge-count lower bound, the finite-order and asymptotic weak saturation numbers
`PaperLib.SimpleGraph.wsatAt` ($\mathrm{wsat}(n, F)$) and `PaperLib.SimpleGraph.wsat`
($\mathrm{wsat}(F)$), good trees (`PaperLib.SimpleGraph.IsGoodTree`, trees satisfying
$\mathrm{wsat}(n, T) = |E(T)| - 1$ eventually), and concrete positive and negative evaluations on
path graphs.

## Main definitions

- `PaperLib.SimpleGraph.IsWeaklySaturated`: inductive weak `F`-saturation predicate on simple
  graphs.
- `PaperLib.SimpleGraph.wsatSet`: set of edge counts of weakly `F`-saturated graphs on `Fin n`.
- `PaperLib.SimpleGraph.wsatAt`: finite-order weak saturation number $\mathrm{wsat}(n, F)$.
- `PaperLib.SimpleGraph.wsat`: asymptotic weak saturation number $\mathrm{wsat}(F)$.
- `PaperLib.SimpleGraph.IsGoodTree`: predicate for trees attaining
  $\mathrm{wsat}(n, T) = |E(T)| - 1$ eventually.

## Main results

- `PaperLib.SimpleGraph.isWeaklySaturated_def`, `PaperLib.SimpleGraph.isWeaklySaturated_iff`,
  `PaperLib.SimpleGraph.isWeaklySaturated_top`, `PaperLib.SimpleGraph.bot_isWeaklySaturated_iff`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.mono`,
  `PaperLib.SimpleGraph.Iso.isWeaklySaturated_iff_left`,
  `PaperLib.SimpleGraph.Iso.isWeaklySaturated_iff_right`,
  `PaperLib.SimpleGraph.Iso.isWeaklySaturated_iff`
- `PaperLib.SimpleGraph.exists_copy_sup_edge_of_copy_deleteEdges`,
  `PaperLib.SimpleGraph.exists_copy_sup_edge_of_forall_adj_ne`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_sup_edge`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_sup_fromEdgeSet_singleton`,
  `PaperLib.SimpleGraph.isWeaklySaturated_of_edgeSeq`,
  `PaperLib.SimpleGraph.isWeaklySaturated_iff_exists_list`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_sup_fromEdgeSet_batch`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_sup_fromEdgeSet_finset`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_le_of_forall_adj`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_forall_not_adj`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.of_induce`
- `PaperLib.SimpleGraph.IsWeaklySaturated.exists_copy_deleteEdges_of_ne_top`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.exists_copy_deleteEdges`,
  `PaperLib.SimpleGraph.IsWeaklySaturated.card_edgeSet_ge_deleteEdges`
- `PaperLib.SimpleGraph.wsatSet_nonempty`,
  `PaperLib.SimpleGraph.exists_isWeaklySaturated_ncard_eq`,
  `PaperLib.SimpleGraph.wsatAt_le_of_isWeaklySaturated`,
  `PaperLib.SimpleGraph.wsatAt_le_of_isWeaklySaturated_of_card_eq`,
  `PaperLib.SimpleGraph.le_wsatAt_iff`, `PaperLib.SimpleGraph.Iso.wsatAt_eq`,
  `PaperLib.SimpleGraph.wsatAt_le_choose_two`, `PaperLib.SimpleGraph.sub_one_le_wsatAt`
- `PaperLib.SimpleGraph.wsat_eq_of_eventually`, `PaperLib.SimpleGraph.wsat_eq_iff_of_eventually`,
  `PaperLib.SimpleGraph.eventually_wsatAt_eq_wsat_of_antitone`,
  `PaperLib.SimpleGraph.wsat_le_of_eventually`, `PaperLib.SimpleGraph.le_wsat_of_eventually`,
  `PaperLib.SimpleGraph.Iso.wsat_eq`, `PaperLib.SimpleGraph.sub_one_le_wsat`
- `PaperLib.SimpleGraph.isGoodTree_def`, `PaperLib.SimpleGraph.isGoodTree_iff`,
  `PaperLib.SimpleGraph.IsGoodTree.isTree`, `PaperLib.SimpleGraph.IsGoodTree.wsat_eq`,
  `PaperLib.SimpleGraph.Iso.isGoodTree_iff`, `PaperLib.SimpleGraph.isGoodTree_iff_wsat_le`
- `PaperLib.SimpleGraph.isWeaklySaturated_pathGraph_three_self`,
  `PaperLib.SimpleGraph.not_isWeaklySaturated_pathGraph_three_bot`,
  `PaperLib.SimpleGraph.wsatAt_pathGraph_two`, `PaperLib.SimpleGraph.wsat_pathGraph_two`,
  `PaperLib.SimpleGraph.isGoodTree_pathGraph_two`, `PaperLib.SimpleGraph.wsatAt_pathGraph_one`,
  `PaperLib.SimpleGraph.not_isGoodTree_pathGraph_one`

## References

- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  DOI: `10.1007/978-1-4612-0619-4`.
- Stasys Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer, Berlin,
  2011, DOI: `10.1007/978-3-642-17364-6`.
- József Balogh, Béla Bollobás, and Robert Morris, *Graph bootstrap percolation*, Random
  Structures & Algorithms (2012), DOI: `10.1002/rsa.20458`.
- Gil Kalai, *Weakly Saturated Graphs are Rigid*, North-Holland Mathematics Studies (1984),
  DOI: `10.1016/s0304-0208(08)72824-x`.
- Gil Kalai, *Hyperconnectivity of graphs*, Graphs and Combinatorics (1985),
  DOI: `10.1007/bf02582930`.
- Oleg Pikhurko, *Weakly Saturated Hypergraphs and Exterior Algebra*, Combinatorics, Probability
  and Computing (2001), DOI: `10.1017/s0963548301004746`.
* Wenchong Chen, Xiao-Chuan Liu, Xu Yang, *A Note on Weak Saturation Number of Trees*,
  arXiv:2502.15626 (2025) (source licensed under CC0 1.0).

## Tags

weak saturation, graph bootstrap percolation, extremal graph theory, good tree
-/

public section

open Filter Finset Function _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section WeakSaturationPredicate
variable {W W' V V' : Type*}

/-- A simple graph `G` on `V` is weakly `F`-saturated if `⊤` can be reached from `G` by a finite
sequence of missing-edge additions each of which participates in a copy of `F`. -/
inductive IsWeaklySaturated (F : SimpleGraph W) : SimpleGraph V → Prop
  | top : IsWeaklySaturated F ⊤
  | step {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
      (hcopy : ∃ f : F.Copy (G ⊔ edge u v),
        ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v)
      (hrest : IsWeaklySaturated F (G ⊔ edge u v)) :
      IsWeaklySaturated F G

/-- One-step unfolding characterization of `PaperLib.SimpleGraph.IsWeaklySaturated`. -/
lemma isWeaklySaturated_def (F : SimpleGraph W) (G : SimpleGraph V) :
    IsWeaklySaturated F G ↔
      G = ⊤ ∨ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        (∃ f : F.Copy (G ⊔ edge u v), ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v) ∧
        IsWeaklySaturated F (G ⊔ edge u v) := by
  constructor
  · rintro (_ | @⟨G, u, v, hne, hnadj, hcopy, hrest⟩)
    · exact .inl rfl
    · exact .inr ⟨u, v, hne, hnadj, hcopy, hrest⟩
  · rintro (rfl | ⟨u, v, hne, hnadj, hcopy, hrest⟩)
    · exact .top
    · exact .step hne hnadj hcopy hrest

@[grind =] theorem isWeaklySaturated_iff {F : SimpleGraph W} {G : SimpleGraph V} :
    IsWeaklySaturated F G ↔
      G = ⊤ ∨ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
        (∃ f : F.Copy (G ⊔ edge u v), ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v) ∧
        IsWeaklySaturated F (G ⊔ edge u v) :=
  isWeaklySaturated_def F G

/-- The complete graph `⊤` on `V` is weakly `F`-saturated for every pattern `F`. -/
@[simp, grind .] theorem isWeaklySaturated_top (F : SimpleGraph W) :
    IsWeaklySaturated F (⊤ : SimpleGraph V) := .top

/-- On a subsingleton vertex type, every graph equals `⊤` and is therefore weakly `F`-saturated. -/
theorem isWeaklySaturated_of_subsingleton [Subsingleton V] (F : SimpleGraph W)
    (G : SimpleGraph V) : IsWeaklySaturated F G := by
  have htop : G = ⊤ := by
    ext u v
    simp [Subsingleton.elim u v]
  exact htop ▸ .top

/-- With respect to an edgeless pattern `⊥`, only `⊤` is weakly saturated. -/
@[simp, grind =] theorem bot_isWeaklySaturated_iff {G : SimpleGraph V} :
    IsWeaklySaturated (⊥ : SimpleGraph W) G ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .top⟩
  cases h with
  | top => rfl
  | step _ _ hcopy _ =>
    obtain ⟨_, _, _, hxy, _⟩ := hcopy
    exact False.elim hxy

/-- Weak `F`-saturation is upward closed under spanning supergraphs. -/
theorem IsWeaklySaturated.mono {F : SimpleGraph W} {G G' : SimpleGraph V}
    (hle : G ≤ G') (h : IsWeaklySaturated F G) : IsWeaklySaturated F G' := by
  induction h generalizing G' with
  | top => exact (eq_top_iff.mpr hle) ▸ .top
  | @step G₀ u v hne _ hcopy _ ih =>
    by_cases hadj : G'.Adj u v
    · exact ih (sup_le hle (G'.edge_le_iff.mpr (.inr hadj)))
    · have hle' : G₀ ⊔ edge u v ≤ G' ⊔ edge u v := sup_le_sup_right hle _
      obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
      exact .step hne hadj ⟨(Copy.ofLE _ _ hle').comp f, x, y, hxy, hx, hy⟩ (ih hle')

private def isoSupEdge {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (u v : V) :
    (G ⊔ edge u v) ≃g (G' ⊔ edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp [sup_adj, edge_adj, e.map_rel_iff, e.injective.eq_iff]

private theorem isWeaklySaturated_of_iso_left {F : SimpleGraph W} {F' : SimpleGraph W'}
    {G : SimpleGraph V} (e : F ≃g F') (h : IsWeaklySaturated F G) :
    IsWeaklySaturated F' G := by
  induction h with
  | top => exact .top
  | step hne hnadj hcopy _ ih =>
    obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
    refine .step hne hnadj ⟨f.comp e.symm.toCopy, e x, e y, e.map_rel_iff.mpr hxy, ?_, ?_⟩ ih
    · simpa using hx
    · simpa using hy

/-- Isomorphic pattern graphs have the same weakly saturated host graphs. -/
theorem Iso.isWeaklySaturated_iff_left {F : SimpleGraph W} {F' : SimpleGraph W'}
    {G : SimpleGraph V} (e : F ≃g F') :
    IsWeaklySaturated F G ↔ IsWeaklySaturated F' G :=
  ⟨isWeaklySaturated_of_iso_left e, isWeaklySaturated_of_iso_left e.symm⟩

private theorem isWeaklySaturated_of_iso_right {F : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (h : IsWeaklySaturated F G) (e : G ≃g G') :
    IsWeaklySaturated F G' := by
  induction h generalizing V' with
  | top =>
    have htop : G' = ⊤ := by
      ext a b
      rw [← e.symm.map_rel_iff]
      simp [e.symm.injective.eq_iff]
    exact htop ▸ .top
  | @step H₀ u v hne hnadj hcopy _ ih =>
    have hne' : e u ≠ e v := e.injective.ne hne
    have hnadj' : ¬ G'.Adj (e u) (e v) := fun hadj ↦ hnadj (e.map_rel_iff.mp hadj)
    obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
    refine .step hne' hnadj' ⟨(isoSupEdge e u v).toCopy.comp f, x, y, hxy, ?_, ?_⟩
      (ih (isoSupEdge e u v))
    · change e (f x) = e u; rw [hx]
    · change e (f y) = e v; rw [hy]

/-- Weak `F`-saturation is invariant under isomorphism of host graphs. -/
theorem Iso.isWeaklySaturated_iff_right {F : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    IsWeaklySaturated F G ↔ IsWeaklySaturated F G' :=
  ⟨fun h ↦ isWeaklySaturated_of_iso_right h e, fun h ↦ isWeaklySaturated_of_iso_right h e.symm⟩

/-- Simultaneous pattern and host isomorphism invariance for
`PaperLib.SimpleGraph.IsWeaklySaturated`. -/
theorem Iso.isWeaklySaturated_iff {F : SimpleGraph W} {F' : SimpleGraph W'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (eF : F ≃g F') (eG : G ≃g G') :
    IsWeaklySaturated F G ↔ IsWeaklySaturated F' G' :=
  (Iso.isWeaklySaturated_iff_left eF).trans (Iso.isWeaklySaturated_iff_right eG)

/-- An injective map sending all edges of `F` other than `s(x₀, y₀)` into `G` and mapping
`x₀ ↦ u`, `y₀ ↦ v` yields a copy of `F` in `G ⊔ edge u v` using `u-v`. -/
theorem exists_copy_sup_edge_of_forall_adj_ne {F : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (hf : Injective f) {x₀ y₀ : W} {u v : V}
    (hxy₀ : F.Adj x₀ y₀) (hx₀ : f x₀ = u) (hy₀ : f y₀ = v)
    (hall : ∀ ⦃x y : W⦄, F.Adj x y → s(x, y) ≠ s(x₀, y₀) → G.Adj (f x) (f y)) :
    ∃ f' : F.Copy (G ⊔ edge u v),
      ∃ x y : W, F.Adj x y ∧ f' x = u ∧ f' y = v := by
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf⟩, x₀, y₀, hxy₀, hx₀, hy₀⟩
  by_cases hsame : s(x, y) = s(x₀, y₀)
  · refine .inr ((edge_adj _ _ _ _).mpr ⟨?_, hf.ne (F.ne_of_adj hxy)⟩)
    rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hx₀, hy₀⟩
    · exact .inr ⟨hy₀, hx₀⟩
  · exact .inl (hall hxy hsame)

/-- A copy of `F.deleteEdges {s(x₀, y₀)}` in `G` mapping `x₀ ↦ u` and `y₀ ↦ v` extends to a copy of
`F` in `G ⊔ edge u v` using `u-v`. -/
theorem exists_copy_sup_edge_of_copy_deleteEdges {F : SimpleGraph W} {G : SimpleGraph V}
    {x₀ y₀ : W} {u v : V} (hxy₀ : F.Adj x₀ y₀)
    (f : (F.deleteEdges {s(x₀, y₀)}).Copy G) (hx₀ : f x₀ = u) (hy₀ : f y₀ = v) :
    ∃ f' : F.Copy (G ⊔ edge u v),
      ∃ x y : W, F.Adj x y ∧ f' x = u ∧ f' y = v :=
  exists_copy_sup_edge_of_forall_adj_ne f.injective hxy₀ hx₀ hy₀ fun _ _ hxy hne ↦
    f.toHom.map_adj (deleteEdges_adj.mpr ⟨hxy, Set.mem_singleton_iff.not.mpr hne⟩)

/-- Single-edge weak saturation step without requiring `u ≠ v` or `¬ G.Adj u v` a priori: if `u-v`
is already present in `G`, `G ⊔ edge u v = G`, and `u ≠ v` follows from injectivity of the copy. -/
theorem IsWeaklySaturated.of_sup_edge {F : SimpleGraph W} {G : SimpleGraph V} {u v : V}
    (hcopy : ∃ f : F.Copy (G ⊔ edge u v),
      ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v)
    (hrest : IsWeaklySaturated F (G ⊔ edge u v)) :
    IsWeaklySaturated F G := by
  by_cases hadj : G.Adj u v
  · rwa [G.sup_edge_of_adj hadj] at hrest
  · obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
    have huv : u ≠ v := fun huv ↦
      f.injective.ne (F.ne_of_adj hxy) (hx.trans (huv.trans hy.symm))
    exact .step huv hadj ⟨f, x, y, hxy, hx, hy⟩ hrest

/-- Unordered single-edge weak saturation step for `e : Sym2 V`. -/
theorem IsWeaklySaturated.of_sup_fromEdgeSet_singleton {F : SimpleGraph W} {G : SimpleGraph V}
    {e : Sym2 V}
    (hcopy : ∃ f : F.Copy (G ⊔ fromEdgeSet {e}),
      ∃ x y : W, F.Adj x y ∧ s(f x, f y) = e)
    (hrest : IsWeaklySaturated F (G ⊔ fromEdgeSet {e})) :
    IsWeaklySaturated F G := by
  induction e using Sym2.ind with
  | _ u v =>
    refine IsWeaklySaturated.of_sup_edge ?_ hrest
    obtain ⟨f, x, y, hxy, heq⟩ := hcopy
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨f, x, y, hxy, hx, hy⟩
    · exact ⟨f, y, x, hxy.symm, hy, hx⟩

/-- Single-edge weak saturation step driven directly by a copy of `F.deleteEdges {s(x₀, y₀)}` in
`G`. -/
theorem IsWeaklySaturated.step_of_copy_deleteEdges {F : SimpleGraph W} {G : SimpleGraph V}
    {x₀ y₀ : W} {u v : V} (hxy₀ : F.Adj x₀ y₀)
    (f : (F.deleteEdges {s(x₀, y₀)}).Copy G) (hx₀ : f x₀ = u) (hy₀ : f y₀ = v)
    (hrest : IsWeaklySaturated F (G ⊔ edge u v)) :
    IsWeaklySaturated F G :=
  IsWeaklySaturated.of_sup_edge (exists_copy_sup_edge_of_copy_deleteEdges hxy₀ f hx₀ hy₀) hrest

/-- Sequential multi-edge step composition: if `L : List (Sym2 V)` is a sequence of pairs each of
which creates a copy of `F` containing it over the preceding prefix, and adding `L` yields a weakly
`F`-saturated graph, then `G` is weakly `F`-saturated. -/
theorem isWeaklySaturated_of_edgeSeq {F : SimpleGraph W} {G : SimpleGraph V}
    (L : List (Sym2 V))
    (hstep : ∀ i : Fin L.length,
      ∃ f : F.Copy (G ⊔ fromEdgeSet {e | e ∈ L.take (i + 1)}),
        ∃ x y : W, F.Adj x y ∧ s(f x, f y) = L[i])
    (hrest : IsWeaklySaturated F (G ⊔ fromEdgeSet {e | e ∈ L})) :
    IsWeaklySaturated F G := by
  induction L generalizing G with
  | nil =>
    have hempty : ({e : Sym2 V | e ∈ ([] : List (Sym2 V))} : Set (Sym2 V)) = ∅ := by ext; simp
    simpa [hempty, fromEdgeSet_empty] using hrest
  | cons e₀ L' ih =>
    have hcons_set : ∀ l : List (Sym2 V),
        G ⊔ fromEdgeSet {e | e ∈ e₀ :: l} = (G ⊔ fromEdgeSet {e₀}) ⊔ fromEdgeSet {e | e ∈ l} := by
      intro l
      have hset : ({e | e ∈ e₀ :: l} : Set (Sym2 V)) = {e₀} ∪ {e | e ∈ l} := by ext; simp
      rw [hset, fromEdgeSet_union, sup_assoc]
    have hrest' : IsWeaklySaturated F ((G ⊔ fromEdgeSet {e₀}) ⊔ fromEdgeSet {e | e ∈ L'}) := by
      rwa [← hcons_set L']
    have htail : IsWeaklySaturated F (G ⊔ fromEdgeSet {e₀}) := by
      refine ih (G := G ⊔ fromEdgeSet {e₀}) (fun j ↦ ?_) hrest'
      obtain ⟨f, x, y, hxy, heq⟩ := hstep j.succ
      have heq_graph : G ⊔ fromEdgeSet {e | e ∈ (e₀ :: L').take (j.succ + 1)} =
          (G ⊔ fromEdgeSet {e₀}) ⊔ fromEdgeSet {e | e ∈ L'.take (j + 1)} := by
        rw [List.take_succ_cons, Fin.val_succ, hcons_set (L'.take (j + 1))]
      refine ⟨(Copy.ofLE _ _ heq_graph.le).comp f, x, y, hxy, ?_⟩
      simp only [Copy.comp_apply, Copy.coe_ofLE, id_eq]
      exact heq
    have h0 := hstep ⟨0, List.length_pos_of_ne_nil (List.cons_ne_nil e₀ L')⟩
    have htake1 : ({e | e ∈ (e₀ :: L').take 1} : Set (Sym2 V)) = {e₀} := by ext; simp
    rw [htake1] at h0
    exact IsWeaklySaturated.of_sup_fromEdgeSet_singleton (by simpa using h0) htail

/-- Equivalence of `IsWeaklySaturated F G` with the existence of a duplicate-free finite list of
non-diagonal missing edges of `G` reaching `⊤` such that each added edge participates in a copy of
`F` in the intermediate graph. -/
theorem isWeaklySaturated_iff_exists_list {F : SimpleGraph W} {G : SimpleGraph V} :
    IsWeaklySaturated F G ↔
      ∃ L : List (Sym2 V), L.Nodup ∧ (∀ e ∈ L, ¬ e.IsDiag ∧ e ∉ G.edgeSet) ∧
        G ⊔ fromEdgeSet {e | e ∈ L} = ⊤ ∧
        ∀ i : Fin L.length,
          ∃ f : F.Copy (G ⊔ fromEdgeSet {e | e ∈ L.take (i + 1)}),
            ∃ x y : W, F.Adj x y ∧ s(f x, f y) = L[i] := by
  refine ⟨fun h ↦ ?_, fun ⟨L, _, _, htop, hstep⟩ ↦
    isWeaklySaturated_of_edgeSeq L hstep (htop ▸ .top)⟩
  induction h with
  | top =>
    refine ⟨[], List.nodup_nil, by simp, ?_, fun i ↦ Fin.elim0 i⟩
    simp
  | @step H u v hne hnadj hcopy _ ih =>
    obtain ⟨L', hnodup, hmem, htop, hstep⟩ := ih
    have huv_mem_sup : s(u, v) ∈ (H ⊔ edge u v).edgeSet :=
      (H ⊔ edge u v).mem_edgeSet.mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩))
    have hnotL' : s(u, v) ∉ L' := fun h ↦ (hmem _ h).2 huv_mem_sup
    have hcons_set : ∀ l : List (Sym2 V),
        H ⊔ fromEdgeSet {e | e ∈ s(u, v) :: l} = (H ⊔ edge u v) ⊔ fromEdgeSet {e | e ∈ l} := by
      intro l
      have hset : ({e | e ∈ s(u, v) :: l} : Set (Sym2 V)) = {s(u, v)} ∪ {e | e ∈ l} := by
        ext; simp
      rw [hset, fromEdgeSet_union, ← edge, sup_assoc]
    refine ⟨s(u, v) :: L', List.nodup_cons.mpr ⟨hnotL', hnodup⟩, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨Sym2.mk_isDiag_iff.not.mpr hne, H.mem_edgeSet.not.mpr hnadj⟩
      · exact ⟨(hmem e he').1, fun hH ↦ (hmem e he').2 (edgeSet_mono le_sup_left hH)⟩
    · rw [hcons_set L', htop]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
        have htake1 : H ⊔ fromEdgeSet {e | e ∈ (s(u, v) :: L').take 1} = H ⊔ edge u v := by
          have hset : ({e | e ∈ (s(u, v) :: L').take 1} : Set (Sym2 V)) = {s(u, v)} := by
            ext; simp
          rw [hset, ← edge]
        refine ⟨(Copy.ofLE _ _ htake1.symm.le).comp f, x, y, hxy, ?_⟩
        change s(f x, f y) = s(u, v)
        rw [hx, hy]
      · obtain ⟨f, x, y, hxy, heq⟩ := hstep j
        have heq_graph : (H ⊔ edge u v) ⊔ fromEdgeSet {e | e ∈ L'.take (j + 1)} =
            H ⊔ fromEdgeSet {e | e ∈ (s(u, v) :: L').take (j.succ + 1)} := by
          rw [List.take_succ_cons, Fin.val_succ, hcons_set (L'.take (j + 1))]
        refine ⟨(Copy.ofLE _ _ heq_graph.le).comp f, x, y, hxy, ?_⟩
        simp only [Copy.comp_apply, Copy.coe_ofLE, id_eq]
        exact heq

/-- Parallel batch edge addition: if `E : Set (Sym2 V)` is finite, each `e ∈ E` individually creates
a copy of `F` in `G ⊔ fromEdgeSet {e}` using `e`, and `G ⊔ fromEdgeSet E` is weakly `F`-saturated,
then `G` is weakly `F`-saturated. -/
theorem IsWeaklySaturated.of_sup_fromEdgeSet_batch {F : SimpleGraph W} {G : SimpleGraph V}
    {E : Set (Sym2 V)} (hE : E.Finite)
    (hcopy : ∀ e ∈ E, ∃ f : F.Copy (G ⊔ fromEdgeSet {e}),
      ∃ x y : W, F.Adj x y ∧ s(f x, f y) = e)
    (hrest : IsWeaklySaturated F (G ⊔ fromEdgeSet E)) :
    IsWeaklySaturated F G := by
  classical
  let L : List (Sym2 V) := hE.toFinset.toList
  have hL_set : ({e | e ∈ L} : Set (Sym2 V)) = E := by
    ext e
    simp [L]
  refine isWeaklySaturated_of_edgeSeq L (fun i ↦ ?_) (hL_set.symm ▸ hrest)
  have hiE : L[i] ∈ E := hE.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
  obtain ⟨f, x, y, hxy, heq⟩ := hcopy L[i] hiE
  have hsub : ({L[i]} : Set (Sym2 V)) ⊆ {e | e ∈ L.take (i + 1)} := by
    intro e he
    rw [Set.mem_singleton_iff.mp he]
    exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
  have hle : G ⊔ fromEdgeSet {L[i]} ≤ G ⊔ fromEdgeSet {e | e ∈ L.take (i + 1)} :=
    sup_le_sup_left (fromEdgeSet_mono hsub) G
  exact ⟨(Copy.ofLE _ _ hle).comp f, x, y, hxy, heq⟩

/-- Finset form of parallel batch edge addition (`IsWeaklySaturated.of_sup_fromEdgeSet_batch`). -/
theorem IsWeaklySaturated.of_sup_fromEdgeSet_finset {F : SimpleGraph W} {G : SimpleGraph V}
    (E : Finset (Sym2 V))
    (hcopy : ∀ e ∈ E, ∃ f : F.Copy (G ⊔ fromEdgeSet {e}),
      ∃ x y : W, F.Adj x y ∧ s(f x, f y) = e)
    (hrest : IsWeaklySaturated F (G ⊔ fromEdgeSet (E : Set (Sym2 V)))) :
    IsWeaklySaturated F G :=
  IsWeaklySaturated.of_sup_fromEdgeSet_batch E.finite_toSet (by simpa using hcopy) hrest

/-- Parallel stage extension on a finite vertex set: if `G ≤ G'`, every edge of `G'` missing from
`G` creates a copy of `F` upon single-edge addition to `G`, and `G'` is weakly `F`-saturated, then
`G` is weakly `F`-saturated. -/
theorem IsWeaklySaturated.of_le_of_forall_adj [Finite V] {F : SimpleGraph W}
    {G G' : SimpleGraph V} (hle : G ≤ G')
    (hcopy : ∀ ⦃u v : V⦄, ¬ G.Adj u v → G'.Adj u v →
      ∃ f : F.Copy (G ⊔ edge u v), ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v)
    (hrest : IsWeaklySaturated F G') :
    IsWeaklySaturated F G := by
  refine IsWeaklySaturated.of_sup_fromEdgeSet_batch (E := G'.edgeSet \ G.edgeSet)
    (Set.toFinite _) (fun e he ↦ ?_) ?_
  · induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hG', hnG⟩ := he
      obtain ⟨f, x, y, hxy, hx, hy⟩ :=
        hcopy (G.mem_edgeSet.not.mp hnG) (G'.mem_edgeSet.mp hG')
      exact ⟨f, x, y, hxy, congrArg₂ (fun a b ↦ s(a, b)) hx hy⟩
  · have hsup : G ⊔ fromEdgeSet (G'.edgeSet \ G.edgeSet) = G' := by
      ext u v
      by_cases hG : G.Adj u v
      · simp [hG, hle hG]
      · simp only [sup_adj, fromEdgeSet_adj, Set.mem_sdiff, mem_edgeSet, hG, not_false_eq_true,
          and_true, false_or]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G'.ne_of_adj h⟩⟩
    rwa [hsup]

/-- One-stage semisaturation criterion on a finite vertex set: if adding any missing edge `u-v` to
`G` creates a copy of `F` containing `u-v`, then `G` is weakly `F`-saturated. -/
theorem IsWeaklySaturated.of_forall_not_adj [Finite V] {F : SimpleGraph W} {G : SimpleGraph V}
    (hcopy : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ∃ f : F.Copy (G ⊔ edge u v), ∃ x y : W, F.Adj x y ∧ f x = u ∧ f y = v) :
    IsWeaklySaturated F G :=
  IsWeaklySaturated.of_le_of_forall_adj le_top
    (fun u v hnG htop ↦ hcopy ((top_adj u v).mp htop) hnG) .top

/-- Induced-clique bootstrap gluing: if the induced subgraph `G.induce S` is weakly `F`-saturated
(so `S` percolates internally to a clique) and adding all edges internal to `S` makes `G` weakly
`F`-saturated, then `G` itself is weakly `F`-saturated. -/
theorem IsWeaklySaturated.of_induce {F : SimpleGraph W} {G : SimpleGraph V} {S : Set V}
    (hS : IsWeaklySaturated F (G.induce S))
    (hrest : IsWeaklySaturated F (G ⊔ fromEdgeSet {e : Sym2 V | ∀ z ∈ e, z ∈ S})) :
    IsWeaklySaturated F G := by
  have aux : ∀ (H : SimpleGraph S) (G₀ : SimpleGraph V),
      H = G₀.induce S → IsWeaklySaturated F H →
      IsWeaklySaturated F (G₀ ⊔ fromEdgeSet {e : Sym2 V | ∀ z ∈ e, z ∈ S}) →
      IsWeaklySaturated F G₀ := by
    intro H G₀ hHG₀ hH
    induction hH generalizing G₀ with
    | top =>
      intro hrest₀
      have hle : fromEdgeSet {e : Sym2 V | ∀ z ∈ e, z ∈ S} ≤ G₀ := by
        intro u v huv
        rw [fromEdgeSet_adj] at huv
        obtain ⟨hmem, hne⟩ := huv
        have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
        have htop : (⊤ : SimpleGraph S).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          (top_adj _ _).mpr (Subtype.coe_ne_coe.mp hne)
        rwa [hHG₀] at htop
      rwa [sup_of_le_left hle] at hrest₀
    | @step H₀ u v hne hnadj hcopy _ ih =>
      intro hrest₀
      have huv_val : (u : V) ≠ (v : V) := Subtype.coe_ne_coe.mpr hne
      have hnadj_val : ¬ G₀.Adj u v := fun hadj ↦ hnadj (hHG₀ ▸ hadj)
      have hind_eq : H₀ ⊔ edge u v = (G₀ ⊔ edge (u : V) (v : V)).induce S := by
        ext a b
        simp [hHG₀, sup_adj, edge_adj, Subtype.ext_iff]
      have hsup_eq : (G₀ ⊔ edge (u : V) (v : V)) ⊔ fromEdgeSet {e : Sym2 V | ∀ z ∈ e, z ∈ S} =
          G₀ ⊔ fromEdgeSet {e : Sym2 V | ∀ z ∈ e, z ∈ S} := by
        rw [sup_assoc]
        congr 1
        refine sup_of_le_right (fromEdgeSet_mono ?_)
        rw [Set.singleton_subset_iff]
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact u.property
        · exact v.property
      have hnext : IsWeaklySaturated F (G₀ ⊔ edge (u : V) (v : V)) :=
        ih (G₀ ⊔ edge (u : V) (v : V)) hind_eq (hsup_eq.symm ▸ hrest₀)
      obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
      let emb : (H₀ ⊔ edge u v).Copy (G₀ ⊔ edge (u : V) (v : V)) :=
        (Embedding.induce S).toCopy.comp (Copy.ofLE _ _ hind_eq.le)
      refine .step huv_val hnadj_val ⟨emb.comp f, x, y, hxy, ?_, ?_⟩ hnext
      · change ((f x : S) : V) = (u : V); rw [hx]
      · change ((f y : S) : V) = (v : V); rw [hy]
  exact aux (G.induce S) G rfl hS hrest

end WeakSaturationPredicate

section DeletionLowerBound
variable {W V : Type*}

/-- First-edge deletion containment for a non-complete weakly `F`-saturated graph `G ≠ ⊤`: the very
first added missing edge `u-v` witnesses an edge `e ∈ F.edgeSet` with `(F.deleteEdges {e}) ⊑ G` and
`IsWeaklySaturated F (G ⊔ edge u v)`. -/
theorem IsWeaklySaturated.exists_copy_deleteEdges_of_ne_top {F : SimpleGraph W}
    {G : SimpleGraph V} (h : IsWeaklySaturated F G) (hne_top : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      (∃ e ∈ F.edgeSet, (F.deleteEdges {e}) ⊑ G) ∧
      IsWeaklySaturated F (G ⊔ edge u v) := by
  cases h with
  | top => exact (hne_top rfl).elim
  | @step _ u v hne hnadj hcopy hrest =>
    obtain ⟨f, x, y, hxy, hx, hy⟩ := hcopy
    refine ⟨u, v, hne, hnadj, ⟨s(x, y), F.mem_edgeSet.mpr hxy, ?_⟩, hrest⟩
    refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
    rcases f.toHom.map_adj hab.1 with hG | hedge
    · exact hG
    · exfalso
      rw [edge_adj] at hedge
      rcases hedge.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hax : a = x := f.injective (ha.trans hx.symm)
        have hby : b = y := f.injective (hb.trans hy.symm)
        exact hab.2 (by rw [hax, hby])
      · have hay : a = y := f.injective (ha.trans hy.symm)
        have hbx : b = x := f.injective (hb.trans hx.symm)
        exact hab.2 (by rw [hay, hbx, Sym2.eq_swap])

/-- Every finite weakly `F`-saturated graph `G` with `Nat.card W ≤ Nat.card V` and `F ≠ ⊥` contains
`F.deleteEdges {e}` for some `e ∈ F.edgeSet`. -/
theorem IsWeaklySaturated.exists_copy_deleteEdges [Finite W] [Finite V] {F : SimpleGraph W}
    {G : SimpleGraph V} (hF : F ≠ ⊥) (hcard : Nat.card W ≤ Nat.card V)
    (h : IsWeaklySaturated F G) :
    ∃ e ∈ F.edgeSet, (F.deleteEdges {e}) ⊑ G := by
  by_cases htop : G = ⊤
  · subst htop
    obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hF
    have : Fintype W := Fintype.ofFinite W
    have : Fintype V := Fintype.ofFinite V
    have hcard' : Fintype.card W ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hcard
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard'
    refine ⟨e, he, ⟨⟨⟨ι, fun {a b} hab ↦ ?_⟩, ι.injective⟩⟩⟩
    exact (top_adj _ _).mpr (ι.injective.ne ((F.deleteEdges {e}).ne_of_adj hab))
  · obtain ⟨_, _, _, _, hdel, _⟩ := h.exists_copy_deleteEdges_of_ne_top htop
    exact hdel

/-- Universal deletion lower bound: every finite weakly `F`-saturated graph `G` on at least
`Nat.card W` vertices with `F ≠ ⊥` has at least `F.edgeSet.ncard - 1` edges. -/
theorem IsWeaklySaturated.card_edgeSet_ge_deleteEdges [Finite W] [Finite V] {F : SimpleGraph W}
    {G : SimpleGraph V} (hF : F ≠ ⊥) (hcard : Nat.card W ≤ Nat.card V)
    (h : IsWeaklySaturated F G) :
    F.edgeSet.ncard - 1 ≤ G.edgeSet.ncard := by
  obtain ⟨e, he, ⟨f⟩⟩ := h.exists_copy_deleteEdges hF hcard
  have hsub : Sym2.map f '' (F.deleteEdges {e}).edgeSet ⊆ G.edgeSet := by
    rintro _ ⟨e', he', rfl⟩
    exact f.toHom.map_mem_edgeSet he'
  calc F.edgeSet.ncard - 1
      = (F.edgeSet \ {e}).ncard := (Set.ncard_sdiff_singleton_of_mem he).symm
    _ = (F.deleteEdges {e}).edgeSet.ncard := by rw [edgeSet_deleteEdges]
    _ = (Sym2.map f '' (F.deleteEdges {e}).edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)).symm
    _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

end DeletionLowerBound

section WeakSaturationNumbers
variable {W W' V : Type*}

private theorem ncard_edgeSet_congr {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- The set of edge counts of weakly `F`-saturated simple graphs on `Fin n`. -/
def wsatSet (n : ℕ) (F : SimpleGraph W) : Set ℕ :=
  {m : ℕ | ∃ G : SimpleGraph (Fin n), IsWeaklySaturated F G ∧ G.edgeSet.ncard = m}

/-- Definitional unfolding of `PaperLib.SimpleGraph.wsatSet`. -/
lemma wsatSet_def (n : ℕ) (F : SimpleGraph W) :
    wsatSet n F =
      {m : ℕ | ∃ G : SimpleGraph (Fin n), IsWeaklySaturated F G ∧ G.edgeSet.ncard = m} := by rfl

@[grind =] theorem mem_wsatSet_iff {n : ℕ} {F : SimpleGraph W} {m : ℕ} :
    m ∈ wsatSet n F ↔
      ∃ G : SimpleGraph (Fin n), IsWeaklySaturated F G ∧ G.edgeSet.ncard = m := .rfl

/-- The weak saturation number $\mathrm{wsat}(n, F)$ of `F` on `n` vertices. -/
noncomputable def wsatAt (n : ℕ) (F : SimpleGraph W) : ℕ := sInf (wsatSet n F)

/-- Definitional unfolding of `PaperLib.SimpleGraph.wsatAt`. -/
lemma wsatAt_def (n : ℕ) (F : SimpleGraph W) : wsatAt n F = sInf (wsatSet n F) := by rfl

/-- `wsatSet n F` is unconditionally nonempty, witnessed by `⊤ : SimpleGraph (Fin n)`. -/
theorem wsatSet_nonempty (n : ℕ) (F : SimpleGraph W) : (wsatSet n F).Nonempty :=
  ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ⊤, .top, rfl⟩

/-- For every `n : ℕ` and `F`, `wsatAt n F` is attained by a weakly `F`-saturated graph on
`Fin n`. -/
theorem exists_isWeaklySaturated_ncard_eq (n : ℕ) (F : SimpleGraph W) :
    ∃ G : SimpleGraph (Fin n), IsWeaklySaturated F G ∧ G.edgeSet.ncard = wsatAt n F :=
  Nat.sInf_mem (wsatSet_nonempty n F)

/-- Every weakly `F`-saturated graph `G` on `Fin n` upper-bounds `wsatAt n F`. -/
theorem wsatAt_le_of_isWeaklySaturated {n : ℕ} {F : SimpleGraph W} {G : SimpleGraph (Fin n)}
    (h : IsWeaklySaturated F G) : wsatAt n F ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨G, h, rfl⟩

/-- Every weakly `F`-saturated graph `G` on a finite vertex type `V` with `Nat.card V = n`
satisfies `wsatAt n F ≤ G.edgeSet.ncard`. -/
theorem wsatAt_le_of_isWeaklySaturated_of_card_eq [Finite V] {n : ℕ} {F : SimpleGraph W}
    {G : SimpleGraph V} (hcard : Nat.card V = n) (h : IsWeaklySaturated F G) :
    wsatAt n F ≤ G.edgeSet.ncard := by
  have : Fintype V := Fintype.ofFinite V
  have hc : Fintype.card V = n := Nat.card_eq_fintype_card.symm.trans hcard
  have hfin : IsWeaklySaturated F (G.overFin hc) :=
    (Iso.isWeaklySaturated_iff_right (G.overFinIso hc)).mp h
  simpa [ncard_edgeSet_congr (G.overFinIso hc)] using wsatAt_le_of_isWeaklySaturated hfin

/-- Universal lower-bound characterization for `wsatAt n F`. -/
theorem le_wsatAt_iff {n k : ℕ} {F : SimpleGraph W} :
    k ≤ wsatAt n F ↔ ∀ G : SimpleGraph (Fin n), IsWeaklySaturated F G → k ≤ G.edgeSet.ncard :=
  ⟨fun h _ hG ↦ h.trans (wsatAt_le_of_isWeaklySaturated hG), fun hall ↦
    let ⟨G, hG, hc⟩ := exists_isWeaklySaturated_ncard_eq n F
    hc ▸ hall G hG⟩

/-- Isomorphic pattern graphs have equal weak saturation numbers at every order `n`. -/
theorem Iso.wsatAt_eq {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') (n : ℕ) :
    wsatAt n F = wsatAt n F' := by
  have hset : wsatSet n F = wsatSet n F' := by
    ext m
    simp [wsatSet_def, Iso.isWeaklySaturated_iff_left e]
  rw [wsatAt_def, wsatAt_def, hset]

private theorem ncard_edgeSet_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [← coe_edgeFinset (⊤ : SimpleGraph (Fin n)), Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Trivial complete-graph upper bound $\mathrm{wsat}(n, F) \le \binom{n}{2}$. -/
theorem wsatAt_le_choose_two (n : ℕ) (F : SimpleGraph W) : wsatAt n F ≤ n.choose 2 :=
  (wsatAt_le_of_isWeaklySaturated (isWeaklySaturated_top F)).trans_eq (ncard_edgeSet_top_fin n)

@[simp] theorem wsatAt_zero (F : SimpleGraph W) : wsatAt 0 F = 0 :=
  Nat.eq_zero_of_le_zero (wsatAt_le_choose_two 0 F)

@[simp] theorem wsatAt_one (F : SimpleGraph W) : wsatAt 1 F = 0 :=
  Nat.eq_zero_of_le_zero (wsatAt_le_choose_two 1 F)

/-- For an edgeless pattern `⊥`, only `⊤` is weakly saturated, so
$\mathrm{wsat}(n, \bot) = \binom{n}{2}$. -/
@[simp] theorem wsatAt_bot (n : ℕ) : wsatAt n (⊥ : SimpleGraph W) = n.choose 2 := by
  refine le_antisymm (wsatAt_le_choose_two n _) (le_wsatAt_iff.mpr fun G hG ↦ ?_)
  rw [bot_isWeaklySaturated_iff.mp hG, ncard_edgeSet_top_fin]

/-- Deletion lower bound $\mathrm{wsat}(n, F) \ge |E(F)| - 1$ for `F ≠ ⊥` and `Nat.card W ≤ n`. -/
theorem sub_one_le_wsatAt [Finite W] {n : ℕ} {F : SimpleGraph W} (hF : F ≠ ⊥)
    (hn : Nat.card W ≤ n) : F.edgeSet.ncard - 1 ≤ wsatAt n F :=
  le_wsatAt_iff.mpr fun _ hG ↦
    hG.card_edgeSet_ge_deleteEdges hF (by simpa [Nat.card_fin] using hn)

/-- The asymptotic weak saturation number $\mathrm{wsat}(F)$, defined as the eventual constant value
of $\mathrm{wsat}(n, F)$ as $n \to \infty$ when `wsatAt` eventually stabilizes. -/
noncomputable def wsat (F : SimpleGraph W) : ℕ :=
  sInf {L : ℕ | ∀ᶠ n in Filter.atTop, wsatAt n F = L}

/-- Definitional unfolding of `PaperLib.SimpleGraph.wsat`. -/
lemma wsat_def (F : SimpleGraph W) :
    wsat F = sInf {L : ℕ | ∀ᶠ n in Filter.atTop, wsatAt n F = L} := by rfl

/-- If `wsatAt n F = L` eventually as `n → ∞`, then `wsat F = L`. -/
theorem wsat_eq_of_eventually {F : SimpleGraph W} {L : ℕ}
    (h : ∀ᶠ n in Filter.atTop, wsatAt n F = L) : wsat F = L := by
  have hset : {L' : ℕ | ∀ᶠ n in Filter.atTop, wsatAt n F = L'} = {L} := by
    ext L'
    refine ⟨fun h' ↦ ?_, fun hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ h⟩
    obtain ⟨_, h1, h2⟩ := (h'.and h).exists
    exact Set.mem_singleton_iff.mpr (h1.symm.trans h2)
  rw [wsat_def, hset, csInf_singleton]

/-- When `wsatAt · F` eventually stabilizes, `wsat F = M` iff `wsatAt n F = M` eventually. -/
theorem wsat_eq_iff_of_eventually {F : SimpleGraph W} {M : ℕ}
    (hex : ∃ L, ∀ᶠ n in Filter.atTop, wsatAt n F = L) :
    wsat F = M ↔ ∀ᶠ n in Filter.atTop, wsatAt n F = M := by
  refine ⟨fun hM ↦ ?_, wsat_eq_of_eventually⟩
  obtain ⟨L, hL⟩ := hex
  have hLM : L = M := (wsat_eq_of_eventually hL).symm.trans hM
  exact hLM ▸ hL

/-- Any eventually non-increasing sequence `n ↦ wsatAt n F` in `ℕ` eventually stabilizes at
`wsat F`. -/
theorem eventually_wsatAt_eq_wsat_of_antitone {F : SimpleGraph W}
    (hanti : ∃ N, ∀ m n, N ≤ m → m ≤ n → wsatAt n F ≤ wsatAt m F) :
    ∀ᶠ n in Filter.atTop, wsatAt n F = wsat F := by
  obtain ⟨N, hN⟩ := hanti
  let S : Set ℕ := {k : ℕ | ∃ n ≥ N, wsatAt n F = k}
  have hS_ne : S.Nonempty := ⟨wsatAt N F, N, le_rfl, rfl⟩
  obtain ⟨n₀, hn₀, hmin⟩ := Nat.sInf_mem hS_ne
  have hev : ∀ᶠ n in Filter.atTop, wsatAt n F = sInf S := by
    refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ le_antisymm ?_ ?_⟩
    · exact (hN n₀ n hn₀ hn).trans_eq hmin
    · exact Nat.sInf_le ⟨n, hn₀.trans hn, rfl⟩
  rwa [wsat_eq_of_eventually hev]

/-- An eventual upper bound `wsatAt n F ≤ k` implies `wsat F ≤ k`. -/
theorem wsat_le_of_eventually {F : SimpleGraph W} {k : ℕ}
    (h : ∀ᶠ n in Filter.atTop, wsatAt n F ≤ k) : wsat F ≤ k := by
  by_cases hex : ∃ L, ∀ᶠ n in Filter.atTop, wsatAt n F = L
  · obtain ⟨L, hL⟩ := hex
    rw [wsat_eq_of_eventually hL]
    obtain ⟨_, rfl, hk⟩ := (hL.and h).exists
    exact hk
  · have hempty : {L : ℕ | ∀ᶠ n in Filter.atTop, wsatAt n F = L} = ∅ := by
      ext L
      exact ⟨fun hL ↦ hex ⟨L, hL⟩, False.elim⟩
    rw [wsat_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le k

/-- When `wsatAt · F` eventually stabilizes, an eventual lower bound `k ≤ wsatAt n F` implies
`k ≤ wsat F`. -/
theorem le_wsat_of_eventually {F : SimpleGraph W} {k : ℕ}
    (hex : ∃ L, ∀ᶠ n in Filter.atTop, wsatAt n F = L)
    (h : ∀ᶠ n in Filter.atTop, k ≤ wsatAt n F) : k ≤ wsat F := by
  obtain ⟨L, hL⟩ := hex
  rw [wsat_eq_of_eventually hL]
  obtain ⟨_, rfl, hk⟩ := (hL.and h).exists
  exact hk

/-- Isomorphic pattern graphs have equal asymptotic weak saturation numbers. -/
theorem Iso.wsat_eq {F : SimpleGraph W} {F' : SimpleGraph W'} (e : F ≃g F') :
    wsat F = wsat F' := by
  simp_rw [wsat_def, Iso.wsatAt_eq e]

/-- Deletion lower bound `F.edgeSet.ncard - 1 ≤ wsat F` when `F ≠ ⊥`, `[Finite W]`, and
`wsatAt · F` eventually stabilizes. -/
theorem sub_one_le_wsat [Finite W] {F : SimpleGraph W} (hF : F ≠ ⊥)
    (hex : ∃ L, ∀ᶠ n in Filter.atTop, wsatAt n F = L) :
    F.edgeSet.ncard - 1 ≤ wsat F :=
  le_wsat_of_eventually hex (eventually_atTop.mpr ⟨Nat.card W, fun _ hn ↦ sub_one_le_wsatAt hF hn⟩)

end WeakSaturationNumbers

section GoodTrees
variable {W W' : Type*}

/-- A tree `T` is a good tree if its weak saturation numbers eventually attain the deletion lower
bound `T.edgeSet.ncard - 1`. -/
def IsGoodTree (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ ∀ᶠ n in Filter.atTop, wsatAt n T = T.edgeSet.ncard - 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsGoodTree`. -/
lemma isGoodTree_def (T : SimpleGraph W) :
    IsGoodTree T = (T.IsTree ∧ ∀ᶠ n in Filter.atTop, wsatAt n T = T.edgeSet.ncard - 1) := by rfl

@[grind =] theorem isGoodTree_iff {T : SimpleGraph W} :
    IsGoodTree T ↔ T.IsTree ∧ ∀ᶠ n in Filter.atTop, wsatAt n T = T.edgeSet.ncard - 1 := .rfl

/-- Every good tree is a tree. -/
theorem IsGoodTree.isTree {T : SimpleGraph W} (h : IsGoodTree T) : T.IsTree := h.1

/-- For a good tree `T`, `wsatAt n T = T.edgeSet.ncard - 1` eventually as `n → ∞`. -/
theorem IsGoodTree.eventually_wsatAt_eq {T : SimpleGraph W} (h : IsGoodTree T) :
    ∀ᶠ n in Filter.atTop, wsatAt n T = T.edgeSet.ncard - 1 := h.2

/-- Every good tree `T` has asymptotic weak saturation number `wsat T = T.edgeSet.ncard - 1`. -/
theorem IsGoodTree.wsat_eq {T : SimpleGraph W} (h : IsGoodTree T) :
    wsat T = T.edgeSet.ncard - 1 :=
  wsat_eq_of_eventually h.2

/-- Being a good tree is invariant under graph isomorphism. -/
theorem Iso.isGoodTree_iff {T : SimpleGraph W} {T' : SimpleGraph W'} (e : T ≃g T') :
    IsGoodTree T ↔ IsGoodTree T' := by
  rw [isGoodTree_def, isGoodTree_def, e.isTree_iff, ncard_edgeSet_congr e]
  simp_rw [Iso.wsatAt_eq e]

/-- For a finite nontrivial tree `T` whose weak saturation sequence `wsatAt · T` eventually
stabilizes, `T` is a good tree if and only if `wsat T ≤ T.edgeSet.ncard - 1`. -/
theorem isGoodTree_iff_wsat_le [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) (hex : ∃ L, ∀ᶠ n in Filter.atTop, wsatAt n T = L) :
    IsGoodTree T ↔ wsat T ≤ T.edgeSet.ncard - 1 := by
  refine ⟨fun h ↦ h.wsat_eq.le, fun hle ↦ ⟨hT, ?_⟩⟩
  have hne_bot : T ≠ ⊥ := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne W
    obtain ⟨p, _⟩ := hT.connected.exists_isPath u v
    obtain ⟨w, hw⟩ : ∃ w, T.Adj u w := ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne huv)⟩
    intro hbot
    rw [hbot] at hw
    exact hw
  have hge : T.edgeSet.ncard - 1 ≤ wsat T := sub_one_le_wsat hne_bot hex
  exact (wsat_eq_iff_of_eventually hex).mp (le_antisymm hle hge)

end GoodTrees

section Witnesses

private theorem ncard_edgeSet_pathGraph_succ (n : ℕ) :
    (pathGraph (n + 1)).edgeSet.ncard = n := by
  have h := (isTree_pathGraph_add_one n).ncard_edgeSet_add_one
  rw [Nat.card_fin] at h
  omega

private theorem pathGraph_one_eq_bot : pathGraph 1 = ⊥ := by
  ext u v
  fin_cases u; fin_cases v; simp

/-- The 3-vertex path graph `pathGraph 3` is weakly saturated with respect to itself. -/
theorem isWeaklySaturated_pathGraph_three_self :
    IsWeaklySaturated (pathGraph 3) (pathGraph 3) := by
  have h02_ne : (0 : Fin 3) ≠ 2 := by decide
  have h02_nadj : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  have hsup_top : pathGraph 3 ⊔ edge (0 : Fin 3) 2 = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, edge_adj]
  let swap01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hcopy : ∃ f : (pathGraph 3).Copy (pathGraph 3 ⊔ edge 0 2),
      ∃ x y : Fin 3, (pathGraph 3).Adj x y ∧ f x = 0 ∧ f y = 2 := by
    refine ⟨⟨⟨swap01, fun {a b} hab ↦ ?_⟩, swap01.injective⟩, 1, 2, ?_, ?_, ?_⟩
    · rw [hsup_top]
      exact (top_adj _ _).mpr (swap01.injective.ne ((pathGraph 3).ne_of_adj hab))
    · simp [pathGraph_adj]
    · exact Equiv.swap_apply_right (0 : Fin 3) 1
    · exact Equiv.swap_apply_of_ne_of_ne (a := (0 : Fin 3)) (b := 1) (x := 2)
        (by decide) (by decide)
  exact .step h02_ne h02_nadj hcopy (hsup_top ▸ .top)

/-- The edgeless graph on 3 vertices is not weakly `(pathGraph 3)`-saturated. -/
theorem not_isWeaklySaturated_pathGraph_three_bot :
    ¬ IsWeaklySaturated (pathGraph 3) (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  have hne : pathGraph 3 ≠ ⊥ := by
    intro hbot
    have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rw [hbot] at hadj
    exact hadj
  have hle := h.card_edgeSet_ge_deleteEdges hne le_rfl
  rw [ncard_edgeSet_pathGraph_succ 2, edgeSet_bot, Set.ncard_empty] at hle
  omega

/-- Combined nontrivial positive and negative weak saturation witness for `pathGraph 3` on 3
vertices. -/
private theorem isWeaklySaturated_pathGraph_three_witness :
    IsWeaklySaturated (pathGraph 3) (pathGraph 3) ∧
      ¬ IsWeaklySaturated (pathGraph 3) (⊥ : SimpleGraph (Fin 3)) :=
  ⟨isWeaklySaturated_pathGraph_three_self, not_isWeaklySaturated_pathGraph_three_bot⟩

/-- Every edgeless graph is weakly `(pathGraph 2)`-saturated, so
$\mathrm{wsat}(n, P_2) = 0$ for all `n : ℕ`. -/
@[simp] theorem wsatAt_pathGraph_two (n : ℕ) : wsatAt n (pathGraph 2) = 0 := by
  have hbot : IsWeaklySaturated (pathGraph 2) (⊥ : SimpleGraph (Fin n)) := by
    refine IsWeaklySaturated.of_forall_not_adj fun u v huv _ ↦ ?_
    let f : Fin 2 → Fin n := fun i ↦ if i = 0 then u else v
    have hf : Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    refine exists_copy_sup_edge_of_forall_adj_ne hf (x₀ := 0) (y₀ := 1)
      (by simp [pathGraph_adj]) rfl rfl fun x y hxy hne ↦ ?_
    exfalso
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
  have hle := wsatAt_le_of_isWeaklySaturated hbot
  rw [edgeSet_bot, Set.ncard_empty] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The 2-vertex path graph `pathGraph 2` ($K_2$) has asymptotic weak saturation number `0`. -/
@[simp] theorem wsat_pathGraph_two : wsat (pathGraph 2) = 0 :=
  wsat_eq_of_eventually (Eventually.of_forall wsatAt_pathGraph_two)

/-- The 2-vertex path graph `pathGraph 2` is a good tree. -/
@[simp] theorem isGoodTree_pathGraph_two : IsGoodTree (pathGraph 2) := by
  rw [isGoodTree_iff, ncard_edgeSet_pathGraph_succ 1]
  exact ⟨isTree_pathGraph_add_one 1, Eventually.of_forall wsatAt_pathGraph_two⟩

/-- The 1-vertex path graph `pathGraph 1` is edgeless, so $\mathrm{wsat}(n, P_1) = \binom{n}{2}$. -/
@[simp] theorem wsatAt_pathGraph_one (n : ℕ) : wsatAt n (pathGraph 1) = n.choose 2 := by
  rw [pathGraph_one_eq_bot, wsatAt_bot]

/-- The 1-vertex tree `pathGraph 1` is not a good tree because
$\mathrm{wsat}(n, P_1) = \binom{n}{2} \neq 0$ for all $n \ge 2$. -/
@[simp] theorem not_isGoodTree_pathGraph_one : ¬ IsGoodTree (pathGraph 1) := by
  rw [isGoodTree_iff]
  rintro ⟨_, hev⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hEq := hN (max N 2) (le_max_left N 2)
  rw [wsatAt_pathGraph_one, pathGraph_one_eq_bot, edgeSet_bot, Set.ncard_empty] at hEq
  have hpos : 0 < (max N 2).choose 2 := Nat.choose_pos (le_max_right N 2)
  omega

end Witnesses

end PaperLib.SimpleGraph
