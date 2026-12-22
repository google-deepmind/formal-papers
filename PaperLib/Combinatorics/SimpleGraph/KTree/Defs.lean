module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.KTree

/-!
# k-Trees: Definitions, Simplicial Vertices, and Hereditary Properties

This module bridges the inductive $k$-tree formulation (`IsInductiveKTree`, starting from $K_k$
for $k \ge 1$) with the canonical carrier `SimpleGraph.IsKTree` (starting from $K_{k+1}$) and
develops spanning and non-spanning sub-$k$-trees (`Subgraph.IsSubKTree`), simplicial $k$-leaves
(`IsKLeaf`), $k$-clique degrees (`kCliqueDegree`), simplicial $k$-cliques (`IsSimplicialKClique`),
stems (`kTreeStem`), and distinguished subclasses including path-type $k$-trees
(`IsPathTypeKTree`), $k$-stars (`IsKStar`), and $k$-brooms (`IsKBroom`).

## Main declarations

- `SimpleGraph.IsInductiveKTree`, `SimpleGraph.isInductiveKTree_def`,
  `SimpleGraph.isInductiveKTree_iff`, `SimpleGraph.IsKTree.isInductiveKTree`,
  `SimpleGraph.IsInductiveKTree.isKTree`, `SimpleGraph.isInductiveKTree_iff_isKTree`,
  `SimpleGraph.IsInductiveKTree.top`, `SimpleGraph.IsInductiveKTree.addVertex`,
  `SimpleGraph.IsInductiveKTree.rec`: inductive characterization of $k$-trees built from $K_k$
  and equivalence with `SimpleGraph.IsKTree` for $k \ge 1$ and $|V| \ge k + 1$.
- `SimpleGraph.IsInductiveKTree.one_le`, `SimpleGraph.IsInductiveKTree.finite`,
  `SimpleGraph.IsInductiveKTree.le_card`, `SimpleGraph.IsInductiveKTree.connected`,
  `SimpleGraph.IsInductiveKTree.isChordal`, `SimpleGraph.IsInductiveKTree.cliqueNum_le`: basic
  structural invariants of $k$-trees.
- `SimpleGraph.Iso.isInductiveKTree_iff`: isomorphism invariance across universes.
- `SimpleGraph.isKTree_one_iff`: coincidence of $1$-trees with finite trees.
- `SimpleGraph.IsInductiveKTree.eq_top_of_card_eq`,
  `SimpleGraph.IsInductiveKTree.eq_top_of_card_eq_add_one`: uniqueness of $k$-trees of orders $k$
  and $k + 1$.
- `SimpleGraph.IsKLeaf`, `SimpleGraph.IsInductiveKTree.isKLeaf_iff_existsUnique_clique`,
  `SimpleGraph.IsInductiveKTree.k_le_ncard_neighborSet`,
  `SimpleGraph.IsInductiveKTree.ncard_neighborSet_eq_iff_isKLeaf`,
  `SimpleGraph.IsInductiveKTree.induce_compl_isKTree_of_isKLeaf`,
  `SimpleGraph.IsInductiveKTree.exists_isKLeaf_notMem_clique`,
  `SimpleGraph.IsInductiveKTree.exists_two_isKLeaf`: simplicial $k$-leaf theory.
- `SimpleGraph.Subgraph.IsSubKTree`, `SimpleGraph.Subgraph.IsSubKTree.isInduced`: hereditary
  inducedness of sub-$k$-trees.
- `SimpleGraph.kCliqueDegree`, `SimpleGraph.IsSimplicialKClique`, `SimpleGraph.kTreeStem`,
  `SimpleGraph.IsPathTypeKTree`, `SimpleGraph.IsKStar`, `SimpleGraph.IsKBroom`: clique-degree,
  stem, and structural subclass definitions.

## References

* Stijn Cambie, Bradley McCoy, Stephan Wagner, Corrine Yap, *Bounding Mean Orders of
  Sub-$k$-Trees of $k$-Trees*, arXiv:2309.16545 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v

/-! ### Recursive definition, bridge to `SimpleGraph.IsKTree`, and basic structural properties -/

private lemma insert_compl_singleton_eq_univ {U : Type*} (v : U) :
    insert v ({v}ᶜ : Set U) = Set.univ := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact Classical.em (x = v)

private lemma ncard_compl_singleton_add_one {U : Type*} [Finite U] (v : U) :
    ({v}ᶜ : Set U).ncard + 1 = Nat.card U := by
  rw [← Set.ncard_insert_of_notMem (Set.notMem_compl_iff.mpr rfl) (Set.toFinite _),
    insert_compl_singleton_eq_univ, Set.ncard_univ]

/-- A simple graph `G` on `V` is a `k`-tree (`1 ≤ k`) in the inductive sense starting from `K_k`
if `1 ≤ k`, `V` is finite, and either `G` is complete on `k` vertices or `G.IsKTree k` holds
(iteratively built from `K_{k+1}` by attaching vertices whose neighborhoods are `k`-cliques). -/
def IsInductiveKTree (k : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  1 ≤ k ∧ ∃ _ : Finite V, (Nat.card V = k ∧ G = ⊤) ∨ G.IsKTree k

/-- Logical characterization of `SimpleGraph.IsInductiveKTree` in terms of
`SimpleGraph.IsKTree`. -/
theorem isInductiveKTree_iff {k : ℕ} {V : Type u} {G : SimpleGraph V} :
    G.IsInductiveKTree k ↔
      1 ≤ k ∧ ∃ _ : Finite V, (Nat.card V = k ∧ G = ⊤) ∨ G.IsKTree k := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsInductiveKTree`. -/
theorem isInductiveKTree_def (k : ℕ) {V : Type u} (G : SimpleGraph V) :
    G.IsInductiveKTree k =
      (1 ≤ k ∧ ∃ _ : Finite V, (Nat.card V = k ∧ G = ⊤) ∨ G.IsKTree k) :=
  propext isInductiveKTree_iff

/-- Every `k`-tree in the sense of `SimpleGraph.IsKTree` with `1 ≤ k` satisfies
`SimpleGraph.IsInductiveKTree`. -/
theorem IsKTree.isInductiveKTree {k : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (hk : 1 ≤ k) (hG : G.IsKTree k) : G.IsInductiveKTree k :=
  ⟨hk, ‹Finite V›, .inr hG⟩

/-- Every `SimpleGraph.IsInductiveKTree` on at least `k + 1` vertices satisfies
`SimpleGraph.IsKTree`. -/
theorem IsInductiveKTree.isKTree {k : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V) : G.IsKTree k := by
  rcases hG with ⟨_, _, ⟨hV, _⟩ | hK⟩
  · omega
  · exact hK

/-- For `1 ≤ k` and `k + 1 ≤ Nat.card V`, `SimpleGraph.IsInductiveKTree` and
`SimpleGraph.IsKTree` coincide. -/
theorem isInductiveKTree_iff_isKTree {k : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (hk : 1 ≤ k) (hcard : k + 1 ≤ Nat.card V) :
    G.IsInductiveKTree k ↔ G.IsKTree k :=
  ⟨fun h ↦ h.isKTree hcard, fun h ↦ h.isInductiveKTree hk⟩

/-- Base case constructor for `SimpleGraph.IsInductiveKTree`: every complete graph `⊤` on `k`
vertices (`1 ≤ k`) is an inductive `k`-tree. -/
theorem IsInductiveKTree.top {k : ℕ} {V : Type u} (hk : 1 ≤ k) [Finite V]
    (hcard : Nat.card V = k) :
    IsInductiveKTree k (⊤ : SimpleGraph V) :=
  ⟨hk, ‹Finite V›, .inl ⟨hcard, rfl⟩⟩

/-- Recursive vertex-attachment constructor for `SimpleGraph.IsInductiveKTree`: attaching a vertex
`v` whose neighborhood is a finite `k`-clique `C` to an inductive `k`-tree on `{v}ᶜ` yields an
inductive `k`-tree. -/
theorem IsInductiveKTree.addVertex {k : ℕ} {V : Type u} {G : SimpleGraph V}
    (v : V) (C : Set V) (hC : G.IsClique C) (hfin : C.Finite) (hcard : C.ncard = k)
    (hnb : G.neighborSet v = C) (hG : IsInductiveKTree k (G.induce ({v}ᶜ : Set V))) :
    IsInductiveKTree k G := by
  rcases hG with ⟨hk, hfinCompl, hcase⟩
  have hfinComplSet : ({v}ᶜ : Set V).Finite := Set.finite_coe_iff.mp hfinCompl
  have hV : Finite V := Set.finite_univ_iff.mp (by
    rw [← insert_compl_singleton_eq_univ v]
    exact hfinComplSet.insert v)
  refine ⟨hk, hV, .inr ?_⟩
  have hcardCompl : Nat.card ↥({v}ᶜ : Set V) + 1 = Nat.card V := by
    rw [Nat.card_coe_set_eq]
    exact ncard_compl_singleton_add_one v
  rcases hcase with ⟨hcard_k, htop⟩ | hKTree
  · have hVcard : Nat.card V = k + 1 := by omega
    have hCsub : C ⊆ ({v}ᶜ : Set V) := by
      intro x hx hxv
      subst hxv
      rw [← hnb] at hx
      exact G.loopless.irrefl x hx
    have hCeq : C = ({v}ᶜ : Set V) :=
      Set.eq_of_subset_of_ncard_le hCsub
        (by rw [hcard, ← Nat.card_coe_set_eq, hcard_k]) hfinComplSet
    have hGtop : G = ⊤ := by
      ext a b
      simp only [top_adj]
      by_cases hav : a = v
      · subst hav
        rw [← mem_neighborSet, hnb, hCeq, Set.mem_compl_iff, Set.mem_singleton_iff, eq_comm]
      · by_cases hbv : b = v
        · subst hbv
          rw [adj_comm, ← mem_neighborSet, hnb, hCeq, Set.mem_compl_iff, Set.mem_singleton_iff]
        · have hadj' : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, hav⟩ ⟨b, hbv⟩ ↔ a ≠ b := by
            rw [htop, top_adj]
            exact ⟨fun h hab ↦ h (Subtype.ext hab), fun h heq ↦ h (congrArg Subtype.val heq)⟩
          exact hadj'
    subst hGtop
    exact isKTree_top_of_card hVcard
  · have hle : k + 1 ≤ Nat.card ↥({v}ᶜ : Set V) := hKTree.card_ge
    have hlt : k + 1 < Nat.card V := by omega
    let U : Finset V := hfin.toFinset
    have hUmem : ∀ u : V, G.Adj v u ↔ u ∈ U := by
      intro u
      rw [← mem_neighborSet, hnb]
      exact (Set.Finite.mem_toFinset hfin).symm
    have hUcard : U.card = k := by
      rw [← Set.ncard_coe_finset]
      simpa [U] using hcard
    have hUcl : G.IsClique (U : Set V) := by
      simpa [U] using hC
    exact isKTree_iff.mpr (.inr ⟨hlt, v, U, hUmem, hUcard, hUcl, hKTree⟩)

/-- Structural induction principle for `SimpleGraph.IsInductiveKTree`, matching the base `K_k`
case (`top`) and single-vertex attachment (`addVertex`). -/
@[elab_as_elim]
theorem IsInductiveKTree.rec {k : ℕ}
    {motive : ∀ {V : Type u} (G : SimpleGraph V), G.IsInductiveKTree k → Prop}
    (top : ∀ {V : Type u} (hk : 1 ≤ k) [Finite V] (hcard : Nat.card V = k),
      motive (⊤ : SimpleGraph V) (IsInductiveKTree.top hk hcard))
    (addVertex : ∀ {V : Type u} {G : SimpleGraph V} (v : V) (C : Set V)
      (hC : G.IsClique C) (hfin : C.Finite) (hcard : C.ncard = k)
      (hnb : G.neighborSet v = C) (hG : IsInductiveKTree k (G.induce ({v}ᶜ : Set V))),
      motive (G.induce ({v}ᶜ : Set V)) hG →
      motive G (IsInductiveKTree.addVertex v C hC hfin hcard hnb hG))
    {V : Type u} {G : SimpleGraph V} (h : G.IsInductiveKTree k) :
    motive G h := by
  suffices aux : ∀ (n : ℕ) {U : Type u} (H : SimpleGraph U) (hH : H.IsInductiveKTree k),
      Nat.card U = n → motive H hH from
    aux (Nat.card V) G h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U H hH hn
    rcases hH with ⟨hk, hfin, ⟨hUcard, rfl⟩ | hKTree⟩
    · exact top hk hUcard
    · have hge : k + 1 ≤ Nat.card U := hKTree.card_ge
      rcases isKTree_iff.mp hKTree with ⟨hUcard, rfl⟩ | ⟨hlt, v, Uf, hN, hUcard, hUcl, hInd⟩
      · obtain ⟨v⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card U)).1
        have hcardCompl : Nat.card ↥({v}ᶜ : Set U) = k := by
          have hc := ncard_compl_singleton_add_one v; rw [Nat.card_coe_set_eq]; omega
        have htopCompl : ((⊤ : SimpleGraph U).induce ({v}ᶜ : Set U)) = ⊤ := by
          ext a b; simp [Subtype.ext_iff]
        have hComplInd : ((⊤ : SimpleGraph U).induce ({v}ᶜ : Set U)).IsInductiveKTree k := by
          rw [htopCompl]; exact IsInductiveKTree.top hk hcardCompl
        have hmCompl := ih k (by omega) _ hComplInd hcardCompl
        exact addVertex v ({v}ᶜ : Set U) (fun _ _ _ _ hab ↦ hab) (Set.toFinite _)
          (by rw [← Nat.card_coe_set_eq, hcardCompl]) (by ext x; simp [ne_comm])
          hComplInd hmCompl
      · have hcardCompl : Nat.card ↥({v}ᶜ : Set U) + 1 = Nat.card U := by
          rw [Nat.card_coe_set_eq]; exact ncard_compl_singleton_add_one v
        have hComplInd : (H.induce ({v}ᶜ : Set U)).IsInductiveKTree k :=
          ⟨hk, inferInstance, .inr hInd⟩
        have hmCompl := ih (Nat.card ↥({v}ᶜ : Set U)) (by omega) _ hComplInd rfl
        exact addVertex v (Uf : Set U) hUcl Uf.finite_toSet
          (by rw [Set.ncard_coe_finset, hUcard])
          (by ext x; rw [mem_neighborSet, Finset.mem_coe, hN x]) hComplInd hmCompl

section BasicProperties

variable {k : ℕ} {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every `k`-tree satisfies `1 ≤ k`. -/
theorem IsInductiveKTree.one_le (hG : G.IsInductiveKTree k) : 1 ≤ k :=
  hG.1

/-- Every `k`-tree has a finite vertex set. -/
theorem IsInductiveKTree.finite (hG : G.IsInductiveKTree k) : Finite V :=
  hG.2.1

/-- Every `k`-tree has at least `k` vertices. -/
theorem IsInductiveKTree.le_card (hG : G.IsInductiveKTree k) : k ≤ Nat.card V := by
  rcases hG with ⟨_, _, ⟨hcard, _⟩ | hK⟩
  · omega
  · exact Nat.le_trans (Nat.le_succ k) hK.card_ge

/-- Every `k`-tree has a nonempty vertex set. -/
theorem IsInductiveKTree.nonempty (hG : G.IsInductiveKTree k) : Nonempty V := by
  have hpos : 0 < Nat.card V := lt_of_lt_of_le (Nat.succ_le_of_lt hG.one_le) hG.le_card
  exact (Nat.card_pos_iff.mp hpos).1

/-- The complete graph `⊤` on `k` vertices (`1 ≤ k`) is a `k`-tree. -/
theorem isKTree_top (hk : 1 ≤ k) [Finite V] (hcard : Nat.card V = k) :
    (⊤ : SimpleGraph V).IsInductiveKTree k :=
  IsInductiveKTree.top hk hcard

/-- Every `k`-tree is connected. -/
theorem IsInductiveKTree.connected (hG : G.IsInductiveKTree k) : G.Connected := by
  induction hG using IsInductiveKTree.rec with
  | @top U hk hfin hcard =>
    have hpos : 0 < Nat.card U := by omega
    have : Nonempty U := (Nat.card_pos_iff.mp hpos).1
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact ((top_adj _ _).mpr huv).reachable
  | @addVertex V G v C _ _ hcard hnb hG' ih =>
    have : Nonempty V := ⟨v⟩
    have hCne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hG'.one_le; omega)
    obtain ⟨w₀, hw₀⟩ := hCne
    have hvw₀ : G.Adj v w₀ := by
      rw [← mem_neighborSet, hnb]
      exact hw₀
    have hw₀ne : w₀ ∈ ({v}ᶜ : Set V) := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hvw₀.ne'
    have hreach_v : ∀ x : V, G.Reachable v x := by
      intro x
      by_cases hxv : x = v
      · subst hxv; exact Reachable.refl _
      · have hxmem : x ∈ ({v}ᶜ : Set V) := hxv
        have h1 : (G.induce ({v}ᶜ : Set V)).Reachable ⟨w₀, hw₀ne⟩ ⟨x, hxmem⟩ := ih _ _
        have h2 : G.Reachable w₀ x := h1.map (Embedding.induce _).toHom
        exact hvw₀.reachable.trans h2
    exact ⟨fun x y ↦ (hreach_v x).symm.trans (hreach_v y)⟩

private lemma isCycle_getVert_one_penultimate_notMem_edges {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    c.getVert 1 ≠ c.getVert (c.length - 1) ∧
      s(c.getVert 1, c.getVert (c.length - 1)) ∉ c.edges := by
  refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
  · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
  · obtain ⟨j, hj, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hj1 : j = 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) h1
      subst hj1
      exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) h2) (by omega)
    · have hjp : j + 1 = 1 := by
        by_cases hlast : j + 1 = c.length
        · rw [hlast, c.getVert_length] at h2
          exact absurd
            (hc.getVert_injOn' (by simp; omega) (by simp; omega) (c.getVert_zero.trans h2))
            (by omega)
        · exact hc.getVert_injOn' (by simp; omega) (by simp; omega) h2
      have hj0 : j = 0 := by omega
      subst hj0
      exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) h1) (by omega)

/-- Every `k`-tree is chordal. -/
theorem IsInductiveKTree.isChordal (hG : G.IsInductiveKTree k) : G.IsChordal := by
  induction hG using IsInductiveKTree.rec with
  | top _ _ => exact isChordal_top
  | @addVertex V G v C hC _ _ hnb _ ih =>
    intro u c hc hlen hcl
    by_cases hv : v ∈ c.support
    · obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      by_cases hi0 : i = 0 ∨ i = c.length
      · have huv : u = v := by
          rcases hi0 with rfl | rfl
          · exact (Walk.getVert_zero c).symm.trans hget
          · exact (Walk.getVert_length c).symm.trans hget
        subst huv
        have hadj1 : G.Adj u (c.getVert 1) := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        have hmem1 : c.getVert 1 ∈ C := hnb ▸ (mem_neighborSet _ _ _).mpr hadj1
        have hadj2 : G.Adj (c.getVert (c.length - 1)) u := c.adj_penultimate hc.not_nil
        have hmem2 : c.getVert (c.length - 1) ∈ C :=
          hnb ▸ (mem_neighborSet _ _ _).mpr hadj2.symm
        obtain ⟨hne, hnotMem⟩ := isCycle_getVert_one_penultimate_notMem_edges hc hlen
        have hadj12 : G.Adj (c.getVert 1) (c.getVert (c.length - 1)) := hC hmem1 hmem2 hne
        exact hnotMem (hcl.mem_edges (c.getVert_mem_support 1)
          (c.getVert_mem_support (c.length - 1)) hadj12)
      · have hi0' : i ≠ 0 := fun h ↦ hi0 (Or.inl h)
        have hil' : i ≠ c.length := fun h ↦ hi0 (Or.inr h)
        have hadj_prev : G.Adj (c.getVert (i - 1)) v := by
            have h1 := c.adj_getVert_succ (i := i - 1) (by omega)
            rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0'), hget] at h1
        have hadj_next : G.Adj v (c.getVert (i + 1)) := by
            have h1 := c.adj_getVert_succ (i := i) (by omega)
            rwa [hget] at h1
        have hmem_prev : c.getVert (i - 1) ∈ C :=
            hnb ▸ (mem_neighborSet _ _ _).mpr hadj_prev.symm
        have hmem_next : c.getVert (i + 1) ∈ C :=
            hnb ▸ (mem_neighborSet _ _ _).mpr hadj_next
        have hne : c.getVert (i - 1) ≠ c.getVert (i + 1) := by
            intro heq
            by_cases hip1 : i + 1 = c.length
            · rw [hip1, c.getVert_length] at heq
              exact absurd
                (hc.getVert_injOn' (by simp; omega) (by simp; omega)
                  (heq.trans c.getVert_zero.symm))
                (by omega)
            · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
        have hadj_pn : G.Adj (c.getVert (i - 1)) (c.getVert (i + 1)) :=
            hC hmem_prev hmem_next hne
        have hmem_edge : s(c.getVert (i - 1), c.getVert (i + 1)) ∈ c.edges :=
            hcl.mem_edges (c.getVert_mem_support (i - 1)) (c.getVert_mem_support (i + 1)) hadj_pn
        obtain ⟨j, hj, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem_edge
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hj_prev : j = i - 1 := hc.getVert_injOn' (by simp; omega) (by simp; omega) h1
          by_cases hip1 : i + 1 = c.length
          · rw [hip1, c.getVert_length] at h2
            by_cases hlast : j + 1 = c.length
            · omega
            · exact absurd
                (hc.getVert_injOn' (by simp; omega) (by simp; omega)
                  (h2.trans c.getVert_zero.symm))
                (by omega)
          · by_cases hlast : j + 1 = c.length
            · rw [hlast, c.getVert_length] at h2
              exact absurd
                (hc.getVert_injOn' (by simp; omega) (by simp; omega) (c.getVert_zero.trans h2))
                (by omega)
            · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) h2) (by omega)
        · by_cases hlast : j + 1 = c.length
          · rw [hlast, c.getVert_length] at h2
            have hip_zero : 0 = i - 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) (c.getVert_zero.trans h2)
            have hi1 : i = 1 := by omega
            subst hi1
            have hj_val : j = c.length - 1 := by omega
            rw [hj_val] at h1
            exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) h1) (by omega)
          · have hjp_prev : j + 1 = i - 1 :=
              hc.getVert_injOn' (by simp; omega) (by simp; omega) h2
            by_cases hip1 : i + 1 = c.length
            · rw [hip1, c.getVert_length] at h1
              have hj0 : j = 0 :=
                hc.getVert_injOn' (by simp; omega) (by simp; omega) (h1.trans c.getVert_zero.symm)
              omega
            · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) h1) (by omega)
    · have hsub : ∀ z ∈ c.support, z ∈ ({v}ᶜ : Set V) := by
        intro z hz hzv
        exact hv (hzv ▸ hz)
      let cS := c.induce ({v}ᶜ : Set V) hsub
      have hmap : cS.map (Embedding.induce ({v}ᶜ : Set V)).toHom = c := Walk.map_induce c hsub
      have hcS : cS.IsCycle := Walk.IsCycle.of_map (by rwa [hmap])
      have hlenS : 4 ≤ cS.length := by
        have h1 : (cS.map (Embedding.induce ({v}ᶜ : Set V)).toHom).length = c.length :=
          congrArg Walk.length hmap
        rw [Walk.length_map] at h1
        omega
      have hsupp : (cS.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support = c.support :=
        congrArg Walk.support hmap
      have hedges : (cS.map (Embedding.induce ({v}ᶜ : Set V)).toHom).edges = c.edges :=
        congrArg Walk.edges hmap
      have hclS : cS.IsChordless := by
        rw [Walk.isChordless_iff_forall_mem_edges]
        intro a b ha hb hadj
        have ha' : a.val ∈ c.support := by
          rw [← hsupp, Walk.support_map, List.mem_map]
          exact ⟨a, ha, rfl⟩
        have hb' : b.val ∈ c.support := by
          rw [← hsupp, Walk.support_map, List.mem_map]
          exact ⟨b, hb, rfl⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (by
          rw [← Walk.edges_map, hedges]
          exact hcl.mem_edges ha' hb' hadj)
        induction e with | mk x y =>
        have hxy : s(x, y) = s(a, b) :=
          Sym2.map.injective Subtype.val_injective heq
        exact hxy ▸ he
      exact ih hcS hlenS hclS

/-- Any clique in a `k`-tree has cardinality at most `k + 1`. -/
theorem IsInductiveKTree.ncard_le_of_isClique (hG : G.IsInductiveKTree k) {S : Set V}
    (hS : G.IsClique S) :
    S.ncard ≤ k + 1 := by
  induction hG using IsInductiveKTree.rec with
  | top _ hcard =>
    calc S.ncard ≤ Nat.card _ := Set.ncard_le_ncard (Set.subset_univ S) |>.trans_eq
          (Nat.card_coe_set_eq _).symm |>.trans (by simp)
      _ = k := hcard
      _ ≤ k + 1 := Nat.le_succ k
  | @addVertex V G v C hC hfin hcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex v C hC hfin hcard hnb hG')
    by_cases hv : v ∈ S
    · have hsub : S \ {v} ⊆ C := by
        intro x hx
        rw [← hnb, mem_neighborSet]
        exact hS hv hx.1 (Ne.symm hx.2)
      have hle : (S \ {v}).ncard ≤ k := (Set.ncard_le_ncard hsub hfin).trans_eq hcard
      rw [← Set.ncard_sdiff_singleton_add_one hv (Set.toFinite S)]
      omega
    · have hsub : S ⊆ ({v}ᶜ : Set V) := fun x hx hxv ↦ hv (hxv ▸ hx)
      let S' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' S
      have hS' : (G.induce ({v}ᶜ : Set V)).IsClique S' :=
        fun a ha b hb hab ↦ hS ha hb (Subtype.val_injective.ne_iff.mpr hab)
      have hcard' : S'.ncard = S.ncard := by
        have himg : Subtype.val '' S' = S :=
          Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hsub hx⟩, rfl⟩)
        have h1 : (Subtype.val '' S').ncard = S.ncard := congrArg Set.ncard himg
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1
      rw [← hcard']
      exact ih hS'

/-- The clique number of a `k`-tree is at most `k + 1`. -/
theorem IsInductiveKTree.cliqueNum_le (hG : G.IsInductiveKTree k) : G.cliqueNum ≤ k + 1 := by
  refine csSup_le' fun n ⟨s, hs⟩ ↦ ?_
  rw [← hs.card_eq, ← Set.ncard_coe_finset]
  exact hG.ncard_le_of_isClique hs.isClique

/-- When a `k`-tree has at least `k + 1` vertices, its clique number equals `k + 1`. -/
theorem IsInductiveKTree.cliqueNum_eq (hG : G.IsInductiveKTree k) (hk : k + 1 ≤ Nat.card V) :
    G.cliqueNum = k + 1 := by
  classical
  refine le_antisymm hG.cliqueNum_le ?_
  have := hG.finite
  have hK := hG.isKTree hk
  rcases isKTree_iff.mp hK with ⟨hcard, rfl⟩ | ⟨_, v, U, hN, hUcard, hUcl, _⟩
  · let _ : Fintype V := Fintype.ofFinite V
    have hs : (⊤ : SimpleGraph V).IsClique (Finset.univ : Finset V) :=
      fun _ _ _ _ h ↦ h
    have hscard : (Finset.univ : Finset V).card = k + 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    exact hscard ▸ hs.card_le_cliqueNum
  · have hvU : v ∉ U := fun h ↦ G.loopless.irrefl v ((hN v).mpr h)
    have hS : G.IsClique (insert v (U : Set V)) :=
      hUcl.insert fun w hw _ ↦ (hN w).mpr hw
    have hs : G.IsClique ((insert v U : Finset V) : Set V) := by simpa using hS
    have hscard : (insert v U : Finset V).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hvU, hUcard]
    exact hscard ▸ hs.card_le_cliqueNum

private lemma isInductiveKTree_of_iso {U₁ : Type*} {U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) {k : ℕ} (hG₁ : G₁.IsInductiveKTree k) :
    G₂.IsInductiveKTree k := by
  rcases hG₁ with ⟨hk, hfin₁, ⟨hcard, rfl⟩ | hK⟩
  · have : Finite U₂ := Finite.of_equiv U₁ e.toEquiv
    refine ⟨hk, ‹Finite U₂›, .inl ⟨by rw [Nat.card_congr e.toEquiv.symm, hcard], ?_⟩⟩
    ext a b
    simp only [top_adj]
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, e.map_adj_iff, top_adj]
    simp
  · have : Finite U₂ := Finite.of_equiv U₁ e.toEquiv
    exact (e.isKTree_iff.mp hK).isInductiveKTree hk

/-- Being a `k`-tree is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isInductiveKTree_iff (e : G ≃g H) (k : ℕ) : G.IsInductiveKTree k ↔
    H.IsInductiveKTree k :=
  ⟨isInductiveKTree_of_iso e, isInductiveKTree_of_iso e.symm⟩

/-- Every `1`-tree is acyclic. -/
theorem IsInductiveKTree.isAcyclic_one (hG : G.IsInductiveKTree 1) : G.IsAcyclic := by
  suffices aux : ∀ {m : ℕ} {U : Type u} {H : SimpleGraph U},
      H.IsInductiveKTree m → m = 1 → H.IsAcyclic from
    aux hG rfl
  intro m U H hH hm
  induction hH using IsInductiveKTree.rec with
  | @top U' _ hfin hcard =>
    subst hm
    have : Subsingleton U' := Finite.card_le_one_iff_subsingleton.mp (by omega)
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hne : c.getVert 0 ≠ c.getVert 1 := fun heq ↦
      absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
    exact hne (Subsingleton.elim _ _)
  | @addVertex U' H' v C _ _ hcard hnb hG' ih =>
    subst hm
    obtain ⟨w, rfl⟩ := Set.ncard_eq_one.mp hcard
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    by_cases hv : v ∈ c.support
    · obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      by_cases hi0 : i = 0 ∨ i = c.length
      · have huv : u = v := by
          rcases hi0 with rfl | rfl
          · exact (Walk.getVert_zero c).symm.trans hget
          · exact (Walk.getVert_length c).symm.trans hget
        subst huv
        have hadj1 : H'.Adj u (c.getVert 1) := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        have h1 : c.getVert 1 = w :=
          Set.mem_singleton_iff.mp (hnb ▸ (mem_neighborSet _ _ _).mpr hadj1)
        have hadj2 : H'.Adj (c.getVert (c.length - 1)) u := c.adj_penultimate hc.not_nil
        have h2 : c.getVert (c.length - 1) = w :=
          Set.mem_singleton_iff.mp (hnb ▸ (mem_neighborSet _ _ _).mpr hadj2.symm)
        have hne : c.getVert 1 ≠ c.getVert (c.length - 1) := fun heq ↦
          absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
        exact hne (h1.trans h2.symm)
      · have hi0' : i ≠ 0 := fun h ↦ hi0 (Or.inl h)
        have hil' : i ≠ c.length := fun h ↦ hi0 (Or.inr h)
        have hadj_prev : H'.Adj (c.getVert (i - 1)) v := by
            have h1 := c.adj_getVert_succ (i := i - 1) (by omega)
            rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0'), hget] at h1
        have hadj_next : H'.Adj v (c.getVert (i + 1)) := by
            have h1 := c.adj_getVert_succ (i := i) (by omega)
            rwa [hget] at h1
        have h1 : c.getVert (i - 1) = w :=
            Set.mem_singleton_iff.mp (hnb ▸ (mem_neighborSet _ _ _).mpr hadj_prev.symm)
        have h2 : c.getVert (i + 1) = w :=
            Set.mem_singleton_iff.mp (hnb ▸ (mem_neighborSet _ _ _).mpr hadj_next)
        have hne : c.getVert (i - 1) ≠ c.getVert (i + 1) := by
            intro heq
            by_cases hip1 : i + 1 = c.length
            · rw [hip1, c.getVert_length] at heq
              exact absurd
                (hc.getVert_injOn' (by simp; omega) (by simp; omega)
                  (heq.trans c.getVert_zero.symm))
                (by omega)
            · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
        exact hne (h1.trans h2.symm)
    · have hsub : ∀ z ∈ c.support, z ∈ ({v}ᶜ : Set U') := fun z hz hzv ↦ hv (hzv ▸ hz)
      let cS := c.induce ({v}ᶜ : Set U') hsub
      have hmap : cS.map (Embedding.induce ({v}ᶜ : Set U')).toHom = c := Walk.map_induce c hsub
      exact ih cS (Walk.IsCycle.of_map (by rwa [hmap]))

private lemma isTree_induce_compl_of_neighborSet_eq_singleton (hT : G.IsTree)
    {v w : V} (hnb : G.neighborSet v = {w}) :
    (G.induce ({v}ᶜ : Set V)).IsTree := by
  have hwv : w ≠ v := by
    intro h
    subst h
    have : w ∈ G.neighborSet w := hnb ▸ Set.mem_singleton w
    exact G.loopless.irrefl w this
  have : Nonempty ↥({v}ᶜ : Set V) := ⟨⟨w, hwv⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, hT.isAcyclic.induce _⟩
  obtain ⟨p, hp⟩ := hT.existsUnique_path x.val y.val
  have hv_notMem : v ∉ p.support := by
    intro hv
    obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [Walk.getVert_zero] at hget
      exact x.property hget
    have hip : i ≠ p.length := by
      rintro rfl
      rw [Walk.getVert_length] at hget
      exact y.property hget
    have hadj_prev : G.Adj (p.getVert (i - 1)) v := by
      have h1 := p.adj_getVert_succ (i := i - 1) (by omega)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0), hget] at h1
    have hadj_next : G.Adj v (p.getVert (i + 1)) := by
      have h1 := p.adj_getVert_succ (i := i) (by omega)
      rwa [hget] at h1
    have hprev_w : p.getVert (i - 1) = w := by
      have : p.getVert (i - 1) ∈ ({w} : Set V) :=
        hnb ▸ (mem_neighborSet _ _ _).mpr hadj_prev.symm
      exact Set.mem_singleton_iff.mp this
    have hnext_w : p.getVert (i + 1) = w := by
      have : p.getVert (i + 1) ∈ ({w} : Set V) := hnb ▸ (mem_neighborSet _ _ _).mpr hadj_next
      exact Set.mem_singleton_iff.mp this
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
      intro heq
      have := hp.1.getVert_injOn (by simp; omega) (by simp; omega) heq
      omega
    exact hne (hprev_w.trans hnext_w.symm)
  have hsub : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hv_notMem (hzv ▸ hz)
  exact (p.induce ({v}ᶜ : Set V) hsub).reachable

/-- On a finite vertex set, `1`-trees coincide with trees. -/
theorem isKTree_one_iff [Finite V] : G.IsInductiveKTree 1 ↔ G.IsTree := by
  refine ⟨fun hG ↦ ⟨hG.connected, hG.isAcyclic_one⟩, fun hT ↦ ?_⟩
  suffices h : ∀ (n : ℕ) {U : Type u} [Finite U] (T : SimpleGraph U),
      Nat.card U = n → T.IsTree → T.IsInductiveKTree 1 from
    h (Nat.card V) G rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ T hcard hT'
    have : Nonempty U := hT'.connected.nonempty
    have hpos : 0 < n := hcard ▸ Nat.card_pos
    by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton U := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have htop : T = ⊤ := Subsingleton.elim _ _
      subst htop
      exact IsInductiveKTree.top le_rfl hcard
    · have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      cases nonempty_fintype U with
      | intro _ =>
        obtain ⟨v, _, _, hvdeg, _⟩ := hT'.exists_ne_and_degree_eq_one
        have hnb_card : (T.neighborSet v).ncard = 1 := by
          have heq : (T.neighborSet v).toFinset = T.neighborFinset v := by
            ext x
            simp
          rw [Set.ncard_eq_toFinset_card', heq, card_neighborFinset_eq_degree]
          exact hvdeg
        obtain ⟨w, hnb⟩ := Set.ncard_eq_one.mp hnb_card
        have hsubT : (T.induce ({v}ᶜ : Set U)).IsTree :=
          isTree_induce_compl_of_neighborSet_eq_singleton hT' hnb
        have hcard' : Nat.card ↥({v}ᶜ : Set U) = n - 1 := by
          have hc := ncard_compl_singleton_add_one v
          rw [Nat.card_coe_set_eq]
          omega
        have hsubK : (T.induce ({v}ᶜ : Set U)).IsInductiveKTree 1 :=
          ih (n - 1) (by omega) _ hcard' hsubT
        exact IsInductiveKTree.addVertex v {w} (isClique_singleton w) (Set.finite_singleton w)
          (Set.ncard_singleton w) hnb hsubK

/-- Every `k`-tree on `k` vertices is the complete graph `⊤`. -/
theorem IsInductiveKTree.eq_top_of_card_eq (hG : G.IsInductiveKTree k) (hcard : Nat.card V =
    k) : G = ⊤ := by
  rcases hG with ⟨_, _, ⟨_, htop⟩ | hK⟩
  · exact htop
  · have := hK.card_ge; omega

/-- Every `k`-tree on `k + 1` vertices is the complete graph `⊤`. -/
theorem IsInductiveKTree.eq_top_of_card_eq_add_one (hG : G.IsInductiveKTree k) (hcard : Nat.card V =
    k + 1) :
    G = ⊤ := by
  rcases hG with ⟨_, _, ⟨hV, _⟩ | hK⟩
  · omega
  · rcases isKTree_iff.mp hK with ⟨_, htop⟩ | ⟨hlt, _⟩
    · exact htop
    · omega

/-! ### Sub-$k$-trees, $k$-leaves, clique degrees, stems, and special subclasses -/

/-- A subgraph `H` of `G` is a sub-`k`-tree if its coerced simple graph `H.coe` is a `k`-tree. -/
@[expose]
def Subgraph.IsSubKTree {V : Type u} {G : SimpleGraph V} (k : ℕ) (H : G.Subgraph) : Prop :=
  H.coe.IsInductiveKTree k

/-- Logical characterization of `SimpleGraph.Subgraph.IsSubKTree`. -/
@[simp, grind =]
theorem Subgraph.isSubKTree_iff {H : G.Subgraph} :
    H.IsSubKTree k ↔ H.coe.IsInductiveKTree k := Iff.rfl

/-- Definitional expansion of `SimpleGraph.Subgraph.IsSubKTree`. -/
theorem Subgraph.isSubKTree_def (k : ℕ) (H : G.Subgraph) :
    H.IsSubKTree k = H.coe.IsInductiveKTree k :=
  propext Subgraph.isSubKTree_iff

/-- The top subgraph `⊤ : G.Subgraph` is a sub-`k`-tree if and only if `G` is a `k`-tree. -/
theorem Subgraph.isSubKTree_top_iff : (⊤ : G.Subgraph).IsSubKTree k ↔ G.IsInductiveKTree k :=
  (Subgraph.topIso (G := G)).isInductiveKTree_iff k

/-- A vertex `v` in `G` is a `k`-leaf (simplicial vertex of degree `k`) if its neighborhood
`G.neighborSet v` is a clique of cardinality `k`. -/
@[expose]
def IsKLeaf {V : Type u} (G : SimpleGraph V) (k : ℕ) (v : V) : Prop :=
  G.IsClique (G.neighborSet v) ∧ (G.neighborSet v).ncard = k

/-- Logical characterization of `SimpleGraph.IsKLeaf`. -/
@[simp, grind =]
theorem isKLeaf_iff {v : V} :
    G.IsKLeaf k v ↔ G.IsClique (G.neighborSet v) ∧ (G.neighborSet v).ncard = k := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsKLeaf`. -/
theorem isKLeaf_def (G : SimpleGraph V) (k : ℕ) (v : V) :
    G.IsKLeaf k v = (G.IsClique (G.neighborSet v) ∧ (G.neighborSet v).ncard = k) :=
  propext isKLeaf_iff

/-- Every `k`-leaf is simplicial. -/
theorem IsKLeaf.isSimplicial {v : V} (hv : G.IsKLeaf k v) : G.IsSimplicial v := hv.1

/-- The neighborhood of a `k`-leaf has cardinality `k`. -/
theorem IsKLeaf.ncard_neighborSet {v : V} (hv : G.IsKLeaf k v) : (G.neighborSet v).ncard = k := hv.2

/-- Being a `k`-leaf is invariant under graph isomorphism. -/
theorem Iso.isKLeaf_iff (e : G ≃g H) (k : ℕ) (v : V) :
    H.IsKLeaf k (e v) ↔ G.IsKLeaf k v := by
  have hnb : H.neighborSet (e v) = e '' G.neighborSet v := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact hadj
    · rintro ⟨a, ha, rfl⟩
      exact e.map_adj_iff.mpr ha
  refine ⟨fun ⟨hcl, hcard⟩ ↦ ⟨fun a ha b hb hab ↦ ?_, ?_⟩,
    fun ⟨hcl, hcard⟩ ↦ ⟨?_, ?_⟩⟩
  · have hcl' : H.IsClique (e '' G.neighborSet v) := hnb ▸ hcl
    exact e.map_adj_iff.mp (hcl' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne_iff.mpr hab))
  · rw [← Set.ncard_image_of_injective _ e.injective, ← hnb, hcard]
  · rw [hnb]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact e.map_adj_iff.mpr (hcl ha hb (e.injective.ne_iff.mp hab))
  · rw [hnb, Set.ncard_image_of_injective _ e.injective, hcard]

/-- The `k`-clique degree of a vertex set `C` in `G` is the number of common neighbors outside `C`
forming a clique with `C`. -/
noncomputable def kCliqueDegree {V : Type u} (G : SimpleGraph V) (C : Set V) : ℕ :=
  Nat.card {v : V // v ∉ C ∧ G.IsClique (insert v C)}

/-- Definitional expansion of `SimpleGraph.kCliqueDegree`. -/
theorem kCliqueDegree_def (G : SimpleGraph V) (C : Set V) :
    G.kCliqueDegree C = Nat.card {v : V // v ∉ C ∧ G.IsClique (insert v C)} := by
  unfold kCliqueDegree; rfl

/-- Graph isomorphisms preserve `k`-clique degrees. -/
theorem Iso.kCliqueDegree_congr (e : G ≃g H) (C : Set V) :
    G.kCliqueDegree C = H.kCliqueDegree (e '' C) := by
  simp only [kCliqueDegree_def]
  refine Nat.card_congr
    { toFun := fun ⟨v, hvC, hcl⟩ ↦ ⟨e v, ?_, ?_⟩
      invFun := fun ⟨w, hwC, hcl⟩ ↦ ⟨e.symm w, ?_, ?_⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  · rintro ⟨x, hx, hxeq⟩
    exact hvC (e.injective hxeq ▸ hx)
  · rw [← Set.image_insert_eq]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact e.map_adj_iff.mpr (hcl ha hb (e.injective.ne_iff.mp hab))
  · intro hmem
    exact hwC ⟨e.symm w, hmem, e.apply_symm_apply w⟩
  · intro a ha b hb hab
    have ha' : e a ∈ insert w (e '' C) := by
      rcases ha with rfl | ha
      · rw [e.apply_symm_apply]; exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
    have hb' : e b ∈ insert w (e '' C) := by
      rcases hb with rfl | hb
      · rw [e.apply_symm_apply]; exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    exact e.map_adj_iff.mp (hcl ha' hb' (e.injective.ne hab))

/-- A vertex set `C` in `G` is a simplicial `k`-clique if `C` is a `k`-clique containing at least
one `k`-leaf of `G`. -/
@[expose]
def IsSimplicialKClique {V : Type u} (G : SimpleGraph V) (k : ℕ) (C : Set V) : Prop :=
  G.IsClique C ∧ C.ncard = k ∧ ∃ v ∈ C, G.IsKLeaf k v

/-- Logical characterization of `SimpleGraph.IsSimplicialKClique`. -/
@[simp, grind =]
theorem isSimplicialKClique_iff {C : Set V} :
    G.IsSimplicialKClique k C ↔ G.IsClique C ∧ C.ncard = k ∧ ∃ v ∈ C, G.IsKLeaf k v := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsSimplicialKClique`. -/
theorem isSimplicialKClique_def (G : SimpleGraph V) (k : ℕ) (C : Set V) :
    G.IsSimplicialKClique k C =
      (G.IsClique C ∧ C.ncard = k ∧ ∃ v ∈ C, G.IsKLeaf k v) :=
  propext isSimplicialKClique_iff

/-- Being a simplicial `k`-clique is invariant under graph isomorphism. -/
theorem Iso.isSimplicialKClique_iff (e : G ≃g H) (k : ℕ) (C : Set V) :
    H.IsSimplicialKClique k (e '' C) ↔ G.IsSimplicialKClique k C := by
  refine ⟨fun ⟨hcl, hcard, _, ⟨v, hv, rfl⟩, hleaf⟩ ↦ ⟨fun a ha b hb hab ↦ ?_, ?_,
      v, hv, (e.isKLeaf_iff k v).mp hleaf⟩,
    fun ⟨hcl, hcard, v, hv, hleaf⟩ ↦ ⟨?_, ?_, e v, ⟨v, hv, rfl⟩,
      (e.isKLeaf_iff k v).mpr hleaf⟩⟩
  · exact e.map_adj_iff.mp (hcl ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne_iff.mpr hab))
  · rwa [Set.ncard_image_of_injective _ e.injective] at hcard
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact e.map_adj_iff.mpr (hcl ha hb (e.injective.ne_iff.mp hab))
  · rw [Set.ncard_image_of_injective _ e.injective, hcard]

/-- The `k`-stem of `G` is the induced subgraph obtained by deleting all `k`-leaves of `G`. -/
@[expose]
def kTreeStem {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {v : V // ¬ G.IsKLeaf k v} :=
  G.induce {v : V | ¬ G.IsKLeaf k v}

/-- Definitional expansion of `SimpleGraph.kTreeStem`. -/
theorem kTreeStem_def (G : SimpleGraph V) (k : ℕ) :
    G.kTreeStem k = G.induce {v : V | ¬ G.IsKLeaf k v} := by
  unfold kTreeStem; rfl

/-- Adjacency in `SimpleGraph.kTreeStem`. -/
@[simp, grind =]
theorem kTreeStem_adj {u v : {v : V // ¬ G.IsKLeaf k v}} :
    (G.kTreeStem k).Adj u v ↔ G.Adj u.val v.val := Iff.rfl

/-- A `k`-tree `G` is of path type if either `Nat.card V ≤ k + 1` or `G` has exactly two
`k`-leaves. -/
@[expose]
def IsPathTypeKTree {V : Type u} (k : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsInductiveKTree k ∧ (Nat.card V ≤ k + 1 ∨ {v : V | G.IsKLeaf k v}.ncard = 2)

/-- Logical characterization of `SimpleGraph.IsPathTypeKTree`. -/
@[simp, grind =]
theorem isPathTypeKTree_iff :
    G.IsPathTypeKTree k ↔
      G.IsInductiveKTree k ∧ (Nat.card V ≤ k + 1 ∨ {v : V | G.IsKLeaf k v}.ncard = 2) := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsPathTypeKTree`. -/
theorem isPathTypeKTree_def (k : ℕ) (G : SimpleGraph V) :
    G.IsPathTypeKTree k =
      (G.IsInductiveKTree k ∧ (Nat.card V ≤ k + 1 ∨ {v : V | G.IsKLeaf k v}.ncard = 2)) :=
  propext isPathTypeKTree_iff

/-- Being a path-type `k`-tree is invariant under graph isomorphism. -/
theorem Iso.isPathTypeKTree_iff (e : G ≃g H) (k : ℕ) :
    G.IsPathTypeKTree k ↔ H.IsPathTypeKTree k := by
  have himg : e '' {v : V | G.IsKLeaf k v} = {w : W | H.IsKLeaf k w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (e.isKLeaf_iff k v).mpr hv
    · intro hw
      refine ⟨e.symm w, (e.isKLeaf_iff k (e.symm w)).mp ?_, e.apply_symm_apply w⟩
      rwa [e.apply_symm_apply]
  refine ⟨fun ⟨hG, h⟩ ↦ ⟨(e.isInductiveKTree_iff k).mp hG, ?_⟩,
    fun ⟨hH, h⟩ ↦ ⟨(e.isInductiveKTree_iff k).mpr hH, ?_⟩⟩
  · rwa [← Nat.card_congr e.toEquiv, ← himg, Set.ncard_image_of_injective _ e.injective]
  · have himg' : e '' {v : V | G.IsKLeaf k v} = {v : W | H.IsKLeaf k v} := himg
    rw [← himg', Set.ncard_image_of_injective _ e.injective] at h
    rwa [Nat.card_congr e.toEquiv]

/-- A `k`-tree `G` is a `k`-star if either `Nat.card V ≤ k + 1` or there is a central `k`-clique
`C` such that every vertex outside `C` has neighborhood equal to `C`. -/
@[expose]
def IsKStar {V : Type u} (k : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsInductiveKTree k ∧
    (Nat.card V ≤ k + 1 ∨
      ∃ C : Set V, G.IsClique C ∧ C.ncard = k ∧ ∀ v ∉ C, G.neighborSet v = C)

/-- Logical characterization of `SimpleGraph.IsKStar`. -/
@[simp, grind =]
theorem isKStar_iff :
    G.IsKStar k ↔
      G.IsInductiveKTree k ∧
        (Nat.card V ≤ k + 1 ∨
          ∃ C : Set V, G.IsClique C ∧ C.ncard = k ∧ ∀ v ∉ C, G.neighborSet v = C) := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsKStar`. -/
theorem isKStar_def (k : ℕ) (G : SimpleGraph V) :
    G.IsKStar k =
      (G.IsInductiveKTree k ∧
        (Nat.card V ≤ k + 1 ∨
          ∃ C : Set V, G.IsClique C ∧ C.ncard = k ∧ ∀ v ∉ C, G.neighborSet v = C)) :=
  propext isKStar_iff

/-- Being a `k`-star is invariant under graph isomorphism. -/
theorem Iso.isKStar_iff (e : G ≃g H) (k : ℕ) : G.IsKStar k ↔ H.IsKStar k := by
  refine ⟨fun ⟨hG, h⟩ ↦ ⟨(e.isInductiveKTree_iff k).mp hG, ?_⟩,
    fun ⟨hH, h⟩ ↦ ⟨(e.isInductiveKTree_iff k).mpr hH, ?_⟩⟩
  · rw [← Nat.card_congr e.toEquiv]
    refine h.imp_right fun ⟨C, hC, hcard, hnb⟩ ↦ ⟨e '' C, ?_,
      by rw [Set.ncard_image_of_injective _ e.injective, hcard], fun w hw ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact e.map_adj_iff.mpr (hC ha hb (e.injective.ne_iff.mp hab))
    · have hmem : e.symm w ∉ C := fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩
      ext x
      simp only [mem_neighborSet, Set.mem_image]
      constructor
      · intro hadj
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        rw [← hnb _ hmem, mem_neighborSet, ← e.map_adj_iff, e.apply_symm_apply,
          e.apply_symm_apply]
        exact hadj
      · rintro ⟨a, ha, rfl⟩
        have hadj' : G.Adj (e.symm w) a := by
          rw [← mem_neighborSet, hnb _ hmem]
          exact ha
        rw [← e.apply_symm_apply w, e.map_adj_iff]
        exact hadj'
  · rw [Nat.card_congr e.toEquiv]
    refine h.imp_right fun ⟨C, hC, hcard, hnb⟩ ↦ ⟨e.symm '' C, ?_,
      by rw [Set.ncard_image_of_injective _ e.symm.injective, hcard], fun v hv ↦ ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact e.symm.map_adj_iff.mpr (hC ha hb (e.symm.injective.ne_iff.mp hab))
    · have hmem : e v ∉ C := fun hmem ↦ hv ⟨e v, hmem, e.symm_apply_apply v⟩
      ext x
      simp only [mem_neighborSet, Set.mem_image]
      constructor
      · intro hadj
        refine ⟨e x, ?_, e.symm_apply_apply x⟩
        rw [← hnb _ hmem, mem_neighborSet, ← e.symm.map_adj_iff, e.symm_apply_apply,
          e.symm_apply_apply]
        exact hadj
      · rintro ⟨a, ha, rfl⟩
        have hadj' : H.Adj (e v) a := by
          rw [← mem_neighborSet, hnb _ hmem]
          exact ha
        rw [← e.symm_apply_apply v, e.symm.map_adj_iff]
        exact hadj'

/-- A `k`-tree `G` is a `k`-broom if it is obtained from an induced path-type `k`-tree
`G.induce S` by attaching every vertex outside `S` as a `k`-leaf adjacent to a single `k`-clique
`K₀ ⊆ S` (either `S = K₀` or `K₀` is a simplicial `k`-clique of `G.induce S`). -/
@[expose]
def IsKBroom {V : Type u} (k : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsInductiveKTree k ∧ ∃ S : Set V, (G.induce S).IsPathTypeKTree k ∧
    ∃ K₀ : Set V, K₀ ⊆ S ∧ (G.induce S).IsClique (Subtype.val ⁻¹' K₀) ∧
      (Subtype.val ⁻¹' K₀ : Set S).ncard = k ∧
      (S = K₀ ∨ (G.induce S).IsSimplicialKClique k (Subtype.val ⁻¹' K₀)) ∧
      ∀ v ∉ S, G.IsKLeaf k v ∧ G.neighborSet v = K₀

/-- Logical characterization of `SimpleGraph.IsKBroom`. -/
@[simp, grind =]
theorem isKBroom_iff :
    G.IsKBroom k ↔
      G.IsInductiveKTree k ∧ ∃ S : Set V, (G.induce S).IsPathTypeKTree k ∧
        ∃ K₀ : Set V, K₀ ⊆ S ∧ (G.induce S).IsClique (Subtype.val ⁻¹' K₀) ∧
          (Subtype.val ⁻¹' K₀ : Set S).ncard = k ∧
          (S = K₀ ∨ (G.induce S).IsSimplicialKClique k (Subtype.val ⁻¹' K₀)) ∧
          ∀ v ∉ S, G.IsKLeaf k v ∧ G.neighborSet v = K₀ := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsKBroom`. -/
theorem isKBroom_def (k : ℕ) (G : SimpleGraph V) :
    G.IsKBroom k =
      (G.IsInductiveKTree k ∧ ∃ S : Set V, (G.induce S).IsPathTypeKTree k ∧
        ∃ K₀ : Set V, K₀ ⊆ S ∧ (G.induce S).IsClique (Subtype.val ⁻¹' K₀) ∧
          (Subtype.val ⁻¹' K₀ : Set S).ncard = k ∧
          (S = K₀ ∨ (G.induce S).IsSimplicialKClique k (Subtype.val ⁻¹' K₀)) ∧
          ∀ v ∉ S, G.IsKLeaf k v ∧ G.neighborSet v = K₀) :=
  propext isKBroom_iff

/-- Every `k`-broom is a `k`-tree. -/
theorem IsKBroom.isKTree (hG : G.IsKBroom k) : G.IsInductiveKTree k :=
  hG.1

/-! ### Minimum degree, unique $(k + 1)$-cliques, leaf deletion, and induced sub-$k$-trees -/

/-- In a `k`-tree with at least `k + 1` vertices, every vertex has degree at least `k`. -/
theorem IsInductiveKTree.k_le_ncard_neighborSet (hG : G.IsInductiveKTree k) (hk : k + 1 ≤
    Nat.card V) (v : V) :
    k ≤ (G.neighborSet v).ncard := by
  induction hG using IsInductiveKTree.rec with
  | top _ hcard => omega
  | @addVertex V G u C hC hfin hCcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG')
    by_cases hvu : v = u
    · subst hvu
      rw [hnb, hCcard]
    · have hcard' : Nat.card ↥({u}ᶜ : Set V) + 1 = Nat.card V := by
        rw [Nat.card_coe_set_eq]
        exact ncard_compl_singleton_add_one u
      by_cases hk' : k + 1 ≤ Nat.card ↥({u}ᶜ : Set V)
      · have hle : k ≤ ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩).ncard := ih hk' ⟨v, hvu⟩
        have hsub : Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩) ⊆
            G.neighborSet v := by
          rintro _ ⟨x, hx, rfl⟩
          exact hx
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at hle
        exact hle.trans (Set.ncard_le_ncard hsub)
      · have htop : G = ⊤ :=
          (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG').eq_top_of_card_eq_add_one
            (by omega)
        subst htop
        have hnb_top : (⊤ : SimpleGraph V).neighborSet v = ({v}ᶜ : Set V) := by
          ext x
          simp [ne_comm]
        have hcompl := ncard_compl_singleton_add_one v
        rw [hnb_top]
        omega

/-- In a `k`-tree with at least `k + 1` vertices, a vertex has neighborhood cardinality `k` if
and only if it is a `k`-leaf. -/
theorem IsInductiveKTree.ncard_neighborSet_eq_iff_isKLeaf (hG : G.IsInductiveKTree k) (hk : k + 1 ≤
    Nat.card V)
    (v : V) :
    (G.neighborSet v).ncard = k ↔ G.IsKLeaf k v := by
  refine ⟨fun hcard ↦ ⟨?_, hcard⟩, fun hv ↦ hv.2⟩
  induction hG using IsInductiveKTree.rec with
  | top _ hVcard => omega
  | @addVertex V G u C hC hfin hCcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG')
    by_cases hvu : v = u
    · subst hvu
      rwa [hnb]
    · have himg : Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩) =
          (G.neighborSet v) \ {u} := by
        ext x
        simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
          Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_left, exists_prop,
          Set.mem_sdiff, and_comm]
        exact ⟨fun ⟨a, hax, hne, hadj⟩ ↦ hax ▸ ⟨hne, hadj⟩, fun ⟨hne, hadj⟩ ↦ ⟨x, rfl, hne, hadj⟩⟩
      by_cases hu_adj : u ∈ G.neighborSet v
      · have hcard_sub : ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩).ncard = k - 1 := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
            Set.ncard_sdiff_singleton_of_mem hu_adj, hcard]
        have hk1 : 1 ≤ k := hG'.one_le
        have hlt : ¬ k + 1 ≤ Nat.card ↥({u}ᶜ : Set V) := by
          intro hk'
          have hge := hG'.k_le_ncard_neighborSet hk' ⟨v, hvu⟩
          omega
        have hcard_compl : Nat.card ↥({u}ᶜ : Set V) = k :=
          le_antisymm (by omega) hG'.le_card
        have hVcard : Nat.card V = k + 1 := by
          have hc := ncard_compl_singleton_add_one u
          rw [Nat.card_coe_set_eq] at hcard_compl
          omega
        have htop : G = ⊤ :=
          (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG').eq_top_of_card_eq_add_one hVcard
        subst htop
        exact fun _ _ _ _ h ↦ h
      · have hdiff : (G.neighborSet v) \ {u} = G.neighborSet v :=
          Set.sdiff_singleton_eq_self hu_adj
        have hcard_sub : ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩).ncard = k := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hdiff, hcard]
        have hle_sub : k + 1 ≤ Nat.card ↥({u}ᶜ : Set V) := by
          have hv' : ⟨v, hvu⟩ ∉ (G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩ :=
            (G.induce ({u}ᶜ : Set V)).loopless.irrefl _
          have hinsert : (insert ⟨v, hvu⟩
              ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩)).ncard = k + 1 := by
            rw [Set.ncard_insert_of_notMem hv', hcard_sub]
          rw [← hinsert]
          exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
            ((Nat.card_coe_set_eq _).symm.trans (by simp))
        have hcl' : (G.induce ({u}ᶜ : Set V)).IsClique
            ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩) :=
          ih hle_sub (v := ⟨v, hvu⟩) hcard_sub
        have hcl_img : G.IsClique
            (Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩)) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact hcl' ha hb (Subtype.ext_iff.not.mpr hab)
        rwa [himg, hdiff] at hcl_img

/-- In a `k`-tree with at least `k + 1` vertices, every edge lies in a `(k + 1)`-clique. -/
theorem IsInductiveKTree.exists_clique_of_adj (hG : G.IsInductiveKTree k) (hk : k + 1 ≤ Nat.card V)
    {v w : V} (hadj : G.Adj v w) :
    ∃ S : Set V, G.IsClique S ∧ S.Finite ∧ S.ncard = k + 1 ∧ v ∈ S ∧ w ∈ S := by
  induction hG using IsInductiveKTree.rec with
  | top _ hcard => omega
  | @addVertex V G u C hC hfin hCcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG')
    have huC : u ∉ C := by rw [← hnb]; exact G.loopless.irrefl u
    by_cases hvu : v = u
    · subst hvu
      have hwC : w ∈ C := hnb ▸ (mem_neighborSet _ _ _).mpr hadj
      refine ⟨insert v C, hC.insert fun x hx _ ↦ ?_, hfin.insert v,
        by rw [Set.ncard_insert_of_notMem huC hfin, hCcard],
        Set.mem_insert v C, Set.mem_insert_of_mem v hwC⟩
      rw [← mem_neighborSet, hnb]
      exact hx
    · by_cases hwu : w = u
      · subst hwu
        have hvC : v ∈ C := hnb ▸ (mem_neighborSet _ _ _).mpr hadj.symm
        refine ⟨insert w C, hC.insert fun x hx _ ↦ ?_, hfin.insert w,
          by rw [Set.ncard_insert_of_notMem huC hfin, hCcard],
          Set.mem_insert_of_mem w hvC, Set.mem_insert w C⟩
        rw [← mem_neighborSet, hnb]
        exact hx
      · have hcard' : Nat.card ↥({u}ᶜ : Set V) + 1 = Nat.card V := by
          rw [Nat.card_coe_set_eq]
          exact ncard_compl_singleton_add_one u
        by_cases hk' : k + 1 ≤ Nat.card ↥({u}ᶜ : Set V)
        · obtain ⟨S', hS', hS'fin, hS'card, hv', hw'⟩ :=
            ih hk' (v := ⟨v, hvu⟩) (w := ⟨w, hwu⟩) hadj
          refine ⟨Subtype.val '' S', ?_, hS'fin.image _, ?_, ⟨⟨v, hvu⟩, hv', rfl⟩,
            ⟨⟨w, hwu⟩, hw', rfl⟩⟩
          · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact hS' ha hb (Subtype.ext_iff.not.mpr hab)
          · rw [Set.ncard_image_of_injective _ Subtype.val_injective, hS'card]
        · have htop : G = ⊤ :=
            (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG').eq_top_of_card_eq_add_one
              (by omega)
          subst htop
          refine ⟨Set.univ, fun _ _ _ _ h ↦ h, Set.finite_univ, ?_, Set.mem_univ v, Set.mem_univ w⟩
          rw [Set.ncard_univ]
          omega

/-- In a `k`-tree, a vertex is a `k`-leaf if and only if it belongs to a unique `(k + 1)`-clique. -/
theorem IsInductiveKTree.isKLeaf_iff_existsUnique_clique (hG : G.IsInductiveKTree k) (v : V) :
    G.IsKLeaf k v ↔ ∃! S : Set V, G.IsClique S ∧ S.Finite ∧ S.ncard = k + 1 ∧ v ∈ S := by
  have := hG.finite
  constructor
  · rintro ⟨hcl, hcard⟩
    have hvN : v ∉ G.neighborSet v := G.loopless.irrefl v
    refine ⟨insert v (G.neighborSet v),
      ⟨hcl.insert fun w hw _ ↦ hw, Set.toFinite _,
        by rw [Set.ncard_insert_of_notMem hvN, hcard], Set.mem_insert v _⟩, ?_⟩
    rintro S ⟨hS, _, hScard, hvS⟩
    have hsub : S \ {v} ⊆ G.neighborSet v := by
      intro w hw
      exact hS hvS hw.1 (Ne.symm hw.2)
    have heq : S \ {v} = G.neighborSet v :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_sdiff_singleton_of_mem hvS, hScard, hcard]; omega) (Set.toFinite _)
    rw [← heq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvS]
  · rintro ⟨S, ⟨hS, _, hScard, hvS⟩, huniq⟩
    have hk : k + 1 ≤ Nat.card V := by
      rw [← hScard, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ S)
    have hnb_eq : G.neighborSet v = S \ {v} := by
      ext w
      simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun hadj ↦ ?_, fun ⟨hwS, hwv⟩ ↦ hS hvS hwS (Ne.symm hwv)⟩
      obtain ⟨Sw, hSw, hSwfin, hSwcard, hvSw, hwSw⟩ := hG.exists_clique_of_adj hk hadj
      have hSw_eq : Sw = S := huniq Sw ⟨hSw, hSwfin, hSwcard, hvSw⟩
      subst hSw_eq
      exact ⟨hwSw, hadj.ne'⟩
    refine ⟨?_, ?_⟩
    · rw [hnb_eq]
      exact hS.subset Set.sdiff_subset
    · rw [hnb_eq, Set.ncard_sdiff_singleton_of_mem hvS, hScard]
      omega

private lemma val_image_induce_neighborSet {U : Type*} {G : SimpleGraph U} {u v : U}
    (hvu : v ≠ u) (hu : u ∉ G.neighborSet v) :
    Subtype.val '' ((G.induce ({u}ᶜ : Set U)).neighborSet ⟨v, hvu⟩) = G.neighborSet v := by
  rw [← Set.sdiff_singleton_eq_self hu]
  ext x
  simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
    Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_left, exists_prop,
    Set.mem_sdiff, and_comm]
  exact ⟨fun ⟨a, hax, hne, hadj⟩ ↦ hax ▸ ⟨hne, hadj⟩, fun ⟨hne, hadj⟩ ↦ ⟨x, rfl, hne, hadj⟩⟩

/-- Deleting a `k`-leaf from a `k`-tree yields a `k`-tree. -/
theorem IsInductiveKTree.induce_compl_isKTree_of_isKLeaf (hG : G.IsInductiveKTree k) {v : V}
    (hv : G.IsKLeaf k v) :
    (G.induce ({v}ᶜ : Set V)).IsInductiveKTree k := by
  classical
  induction hG using IsInductiveKTree.rec with
  | top _ hcard =>
    have hV : Finite _ := ‹Finite _›
    have hnb_top : (⊤ : SimpleGraph _).neighborSet v = ({v}ᶜ : Set _) := by
      ext x
      simp [ne_comm]
    have hc := ncard_compl_singleton_add_one v
    have hlt := hv.2
    rw [hnb_top] at hlt
    omega
  | @addVertex V G u C hC hfin hCcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG')
    by_cases hvu : v = u
    · subst hvu
      exact hG'
    · by_cases hu_adj : u ∈ G.neighborSet v
      · have hvC : v ∈ C := hnb ▸ (mem_neighborSet _ _ _).mp hu_adj.symm
        have hsub : (G.neighborSet v) \ {u} ⊆ C \ {v} := by
          rintro x ⟨hx, hxu⟩
          refine ⟨?_, fun hxv ↦ ?_⟩
          · rw [← hnb, mem_neighborSet]
            exact hv.1 hu_adj hx (Ne.symm hxu)
          · subst hxv
            exact G.loopless.irrefl x hx
        have heq_diff : (G.neighborSet v) \ {u} = C \ {v} :=
          Set.eq_of_subset_of_ncard_le hsub (by
            rw [Set.ncard_sdiff_singleton_of_mem hu_adj, hv.2,
              Set.ncard_sdiff_singleton_of_mem hvC, hCcard]) (Set.toFinite _)
        let σ : V ≃ V := Equiv.swap u v
        have hadj_swap : ∀ a b : V, G.Adj (σ a) (σ b) ↔ G.Adj a b := by
          have hadj_uv : ∀ x : V, x ≠ u → x ≠ v → (G.Adj u x ↔ G.Adj v x) := by
            intro x hxu hxv
            have hx_iff : x ∈ C \ {v} ↔ x ∈ (G.neighborSet v) \ {u} := by rw [heq_diff]
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, ← hnb, mem_neighborSet] at hx_iff
            exact ⟨fun h ↦ (hx_iff.mp ⟨h, hxv⟩).1, fun h ↦ (hx_iff.mpr ⟨h, hxu⟩).1⟩
          intro a b
          dsimp [σ]
          by_cases hau : a = u
          · rw [hau, Equiv.swap_apply_left]
            by_cases hbu : b = u
            · rw [hbu, Equiv.swap_apply_left]
              exact iff_of_false (G.loopless.irrefl v) (G.loopless.irrefl u)
            · by_cases hbv : b = v
              · rw [hbv, Equiv.swap_apply_right, adj_comm]
              · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
                exact (hadj_uv b hbu hbv).symm
          · by_cases hav : a = v
            · rw [hav, Equiv.swap_apply_right]
              by_cases hbu : b = u
              · rw [hbu, Equiv.swap_apply_left, adj_comm]
              · by_cases hbv : b = v
                · rw [hbv, Equiv.swap_apply_right]
                  exact iff_of_false (G.loopless.irrefl u) (G.loopless.irrefl v)
                · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
                  exact hadj_uv b hbu hbv
            · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
              by_cases hbu : b = u
              · rw [hbu, Equiv.swap_apply_left]
                exact ((G.adj_comm a u).trans ((hadj_uv a hau hav).trans (G.adj_comm v a))).symm
              · by_cases hbv : b = v
                · rw [hbv, Equiv.swap_apply_right]
                  exact ((G.adj_comm a v).trans
                    ((hadj_uv a hau hav).symm.trans (G.adj_comm u a))).symm
                · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
        let e : G.induce ({u}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V) :=
          { toFun := fun x ↦ ⟨σ x.val, fun hx ↦ x.property (by
              have h1 : σ (σ x.val) = σ v := congrArg σ hx
              simpa [σ] using h1)⟩
            invFun := fun y ↦ ⟨σ y.val, fun hy ↦ y.property (by
              have h1 : σ (σ y.val) = σ u := congrArg σ hy
              simpa [σ] using h1)⟩
            left_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self u v x.val)
            right_inv := fun y ↦ Subtype.ext (Equiv.swap_apply_self u v y.val)
            map_rel_iff' := fun {a b} ↦ hadj_swap a.val b.val }
        exact (e.isInductiveKTree_iff k).mp hG'
      · have himg_v : Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨v, hvu⟩) =
            G.neighborSet v :=
          val_image_induce_neighborSet hvu hu_adj
        have hv' : (G.induce ({u}ᶜ : Set V)).IsKLeaf k ⟨v, hvu⟩ := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            exact hv.1 (by rwa [mem_neighborSet]) (by rwa [mem_neighborSet])
              (Subtype.val_injective.ne_iff.mpr hab)
          · rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_v, hv.2]
        have hG'' := ih hv'
        let Gv := G.induce ({v}ᶜ : Set V)
        let u'' : ↥({v}ᶜ : Set V) := ⟨u, Ne.symm hvu⟩
        let C'' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' C
        have hCv : C ⊆ ({v}ᶜ : Set V) := by
          intro x hx hxv
          subst hxv
          rw [← hnb] at hx
          exact hu_adj hx.symm
        have himg_C : Subtype.val '' C'' = C :=
          Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hCv hx⟩, rfl⟩)
        have hC'' : Gv.IsClique C'' :=
          fun a ha b hb hab ↦ hC ha hb (Subtype.val_injective.ne_iff.mpr hab)
        have hC''card : C''.ncard = k := by
          have h1 : (Subtype.val '' C'').ncard = C.ncard := congrArg Set.ncard himg_C
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hCcard] at h1
        have hnb'' : Gv.neighborSet u'' = C'' := by
          ext x
          simp only [Gv, u'', C'', mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
            Set.mem_preimage]
          rw [← mem_neighborSet, hnb]
        let e' : ((G.induce ({u}ᶜ : Set V)).induce ({⟨v, hvu⟩}ᶜ : Set ↥({u}ᶜ : Set V))) ≃g
            Gv.induce ({u''}ᶜ : Set ↥({v}ᶜ : Set V)) :=
          { toFun := fun x ↦ ⟨⟨x.val.val, fun hxv ↦ x.property (Subtype.ext hxv)⟩, fun hxu ↦
              x.val.property (congrArg Subtype.val hxu)⟩
            invFun := fun y ↦ ⟨⟨y.val.val, fun hxu ↦ y.property (Subtype.ext hxu)⟩, fun hxv ↦
              y.val.property (congrArg Subtype.val hxv)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact IsInductiveKTree.addVertex u'' C'' hC'' (Set.toFinite _) hC''card hnb''
          ((e'.isInductiveKTree_iff k).mp hG'')

/-- Every sub-`k`-tree of a `k`-tree is an induced subgraph. -/
theorem Subgraph.IsSubKTree.isInduced (hG : G.IsInductiveKTree k) {H : G.Subgraph}
    (hH : H.IsSubKTree k) :
    H.IsInduced := by
  induction hG using IsInductiveKTree.rec with
  | top _ hcard =>
    have hV : Finite _ := ‹Finite _›
    have hle : k ≤ Nat.card H.verts := hH.le_card
    have hle2 : Nat.card H.verts ≤ k := by
      have h1 : H.verts.ncard ≤ (Set.univ : Set _).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      rw [← Nat.card_coe_set_eq, Set.ncard_univ, hcard] at h1
      exact h1
    have htopH : H.coe = ⊤ := hH.eq_top_of_card_eq (le_antisymm hle2 hle)
    intro a ha b hb hadj
    have hne : (⟨a, ha⟩ : H.verts) ≠ ⟨b, hb⟩ := Subtype.ext_iff.not.mpr hadj.ne
    have hadj' : H.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [htopH]
      exact hne
    exact hadj'
  | @addVertex V G u C hC hfin hCcard hnb hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C hC hfin hCcard hnb hG')
    by_cases huH : u ∈ H.verts
    · by_cases hHcard : Nat.card H.verts = k
      · have htopH : H.coe = ⊤ := hH.eq_top_of_card_eq hHcard
        intro a ha b hb hadj
        have hne : (⟨a, ha⟩ : H.verts) ≠ ⟨b, hb⟩ := Subtype.ext_iff.not.mpr hadj.ne
        have hadj' : H.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          rw [htopH]
          exact hne
        exact hadj'
      · have hkH : k + 1 ≤ Nat.card H.verts := by
          have := hH.le_card
          omega
        have hdeg_le : k ≤ (H.coe.neighborSet ⟨u, huH⟩).ncard :=
          hH.k_le_ncard_neighborSet hkH ⟨u, huH⟩
        have himg_u : Subtype.val '' (H.coe.neighborSet ⟨u, huH⟩) ⊆ C := by
          rintro _ ⟨x, hx, rfl⟩
          rw [← hnb]
          exact H.adj_sub hx
        have hdeg_ge : (H.coe.neighborSet ⟨u, huH⟩).ncard ≤ k := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact (Set.ncard_le_ncard himg_u hfin).trans_eq hCcard
        have hdeg_eq : (H.coe.neighborSet ⟨u, huH⟩).ncard = k := le_antisymm hdeg_ge hdeg_le
        have himg_eq : Subtype.val '' (H.coe.neighborSet ⟨u, huH⟩) = C :=
          Set.eq_of_subset_of_ncard_le himg_u (by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, hdeg_eq, hCcard]) hfin
        have hu_leaf : H.coe.IsKLeaf k ⟨u, huH⟩ :=
          (hH.ncard_neighborSet_eq_iff_isKLeaf hkH ⟨u, huH⟩).mp hdeg_eq
        have hH_del : (H.coe.induce ({⟨u, huH⟩}ᶜ : Set H.verts)).IsInductiveKTree k :=
          hH.induce_compl_isKTree_of_isKLeaf hu_leaf
        let H' : (G.induce ({u}ᶜ : Set V)).Subgraph :=
          { verts := Subtype.val ⁻¹' (H.verts \ {u})
            Adj := fun a b ↦ H.Adj a.val b.val
            adj_sub := fun h ↦ H.adj_sub h
            edge_vert := fun {a _} h ↦ ⟨H.edge_vert h, fun ha ↦ a.property ha⟩
            symm := ⟨fun _ _ h ↦ (H.adj_comm _ _).mp h⟩ }
        let eH : H'.coe ≃g H.coe.induce ({⟨u, huH⟩}ᶜ : Set H.verts) :=
          { toFun := fun x ↦ ⟨⟨x.val.val, x.property.1⟩, fun hx ↦ x.property.2
              (congrArg Subtype.val hx)⟩
            invFun := fun y ↦ ⟨⟨y.val.val, fun hy ↦ y.property (Subtype.ext hy)⟩, y.val.property,
              fun hy ↦ y.property (Subtype.ext hy)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hH' : H'.IsSubKTree k := (eH.isInductiveKTree_iff k).mpr hH_del
        have hind' : H'.IsInduced := ih hH'
        have hadj_u : ∀ w : V, G.Adj u w → H.Adj u w := by
          intro w hadj
          have hwC : w ∈ C := hnb ▸ hadj
          rw [← himg_eq] at hwC
          obtain ⟨⟨w', hw'⟩, hwadj, rfl⟩ := hwC
          exact hwadj
        intro a ha b hb hadj
        by_cases hau : a = u
        · subst hau
          exact hadj_u b hadj
        · by_cases hbu : b = u
          · subst hbu
            exact (H.adj_comm _ _).mp (hadj_u a hadj.symm)
          · exact hind' (v := ⟨a, hau⟩) ⟨ha, hau⟩ (w := ⟨b, hbu⟩) ⟨hb, hbu⟩ hadj
    · let H' : (G.induce ({u}ᶜ : Set V)).Subgraph :=
        { verts := Subtype.val ⁻¹' H.verts
          Adj := fun a b ↦ H.Adj a.val b.val
          adj_sub := fun h ↦ H.adj_sub h
          edge_vert := fun h ↦ H.edge_vert h
          symm := ⟨fun _ _ h ↦ (H.adj_comm _ _).mp h⟩ }
      let eH : H'.coe ≃g H.coe :=
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, fun hy ↦ huH (hy ▸ y.property)⟩, y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hH' : H'.IsSubKTree k := (eH.isInductiveKTree_iff k).mpr hH
      have hind' : H'.IsInduced := ih hH'
      intro a ha b hb hadj
      have hau : a ≠ u := fun h ↦ huH (h ▸ ha)
      have hbu : b ≠ u := fun h ↦ huH (h ▸ hb)
      exact hind' (v := ⟨a, hau⟩) ha (w := ⟨b, hbu⟩) hb hadj

/-- Two sub-`k`-trees of a `k`-tree with the same vertex set are equal. -/
theorem Subgraph.IsSubKTree.eq_of_verts_eq (hG : G.IsInductiveKTree k) {H₁ H₂ : G.Subgraph}
    (hH₁ : H₁.IsSubKTree k) (hH₂ : H₂.IsSubKTree k) (hverts : H₁.verts = H₂.verts) :
    H₁ = H₂ := by
  ext a b
  · exact Set.ext_iff.mp hverts a
  · refine ⟨fun h ↦ (hH₂.isInduced hG) (hverts ▸ H₁.edge_vert h)
        (hverts ▸ H₁.edge_vert ((H₁.adj_comm _ _).mp h)) (H₁.adj_sub h),
      fun h ↦ (hH₁.isInduced hG) (hverts.symm ▸ H₂.edge_vert h)
        (hverts.symm ▸ H₂.edge_vert ((H₂.adj_comm _ _).mp h)) (H₂.adj_sub h)⟩

/-- In a `k`-tree with at least `k + 1` vertices, every `k`-clique avoids at least one `k`-leaf. -/
theorem IsInductiveKTree.exists_isKLeaf_notMem_clique (hG : G.IsInductiveKTree k) (hk : k + 1 ≤
    Nat.card V)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    ∃ v ∉ C, G.IsKLeaf k v := by
  induction hG using IsInductiveKTree.rec with
  | top _ hcard => omega
  | @addVertex V G u C₀ hC₀ hfin₀ hcard₀ hnb₀ hG' ih =>
    have := hG'.finite
    have hV : Finite V :=
      IsInductiveKTree.finite (IsInductiveKTree.addVertex u C₀ hC₀ hfin₀ hcard₀ hnb₀ hG')
    have hu_leaf : G.IsKLeaf k u := ⟨hnb₀ ▸ hC₀, by rw [hnb₀, hcard₀]⟩
    have hcard' : Nat.card ↥({u}ᶜ : Set V) + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq]
      exact ncard_compl_singleton_add_one u
    by_cases hk' : k + 1 ≤ Nat.card ↥({u}ᶜ : Set V)
    · by_cases huC : u ∈ C
      · let C₀' : Set ↥({u}ᶜ : Set V) := Subtype.val ⁻¹' C₀
        have huC₀ : u ∉ C₀ := by rw [← hnb₀]; exact G.loopless.irrefl u
        have hC₀sub : C₀ ⊆ ({u}ᶜ : Set V) := fun x hx hxu ↦ huC₀ (hxu ▸ hx)
        have himg₀ : Subtype.val '' C₀' = C₀ :=
          Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hC₀sub hx⟩, rfl⟩)
        have hC₀' : (G.induce ({u}ᶜ : Set V)).IsClique C₀' :=
          fun a ha b hb hab ↦ hC₀ ha hb (Subtype.val_injective.ne_iff.mpr hab)
        have hC₀'card : C₀'.ncard = k := by
          have h1 : (Subtype.val '' C₀').ncard = C₀.ncard := congrArg Set.ncard himg₀
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hcard₀] at h1
        obtain ⟨v', hv'C₀, hv'leaf⟩ := ih hk' hC₀' hC₀'card
        have hv'notC₀ : v'.val ∉ C₀ := hv'C₀
        have hv'notC : v'.val ∉ C := by
          intro hv'C
          have hadj : G.Adj u v'.val := hC huC hv'C (Ne.symm v'.property)
          exact hv'notC₀ (hnb₀ ▸ (mem_neighborSet _ _ _).mpr hadj)
        have hu_not_nb : u ∉ G.neighborSet v'.val := fun h ↦ hv'notC₀ (hnb₀ ▸ h.symm)
        have himg_nb : Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet v') =
            G.neighborSet v'.val :=
          val_image_induce_neighborSet v'.property hu_not_nb
        refine ⟨v'.val, hv'notC, ?_, ?_⟩
        · rw [← himg_nb]
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact hv'leaf.1 ha hb (Subtype.val_injective.ne_iff.mp hab)
        · rw [← himg_nb, Set.ncard_image_of_injective _ Subtype.val_injective, hv'leaf.2]
      · let C' : Set ↥({u}ᶜ : Set V) := Subtype.val ⁻¹' C
        have hCsub : C ⊆ ({u}ᶜ : Set V) := fun x hx hxu ↦ huC (hxu ▸ hx)
        have himg : Subtype.val '' C' = C :=
          Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, hCsub hx⟩, rfl⟩)
        have hC' : (G.induce ({u}ᶜ : Set V)).IsClique C' :=
          fun a ha b hb hab ↦ hC ha hb (Subtype.val_injective.ne_iff.mpr hab)
        have hC'card : C'.ncard = k := by
          have h1 : (Subtype.val '' C').ncard = C.ncard := congrArg Set.ncard himg
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hCcard] at h1
        obtain ⟨v', hv'C, hv'leaf⟩ := ih hk' hC' hC'card
        by_cases hv'C₀ : v'.val ∈ C₀
        · exact ⟨u, huC, hu_leaf⟩
        · have hu_not_nb : u ∉ G.neighborSet v'.val := fun h ↦ hv'C₀ (hnb₀ ▸ h.symm)
          have himg_nb : Subtype.val '' ((G.induce ({u}ᶜ : Set V)).neighborSet v') =
              G.neighborSet v'.val :=
            val_image_induce_neighborSet v'.property hu_not_nb
          refine ⟨v'.val, hv'C, ?_, ?_⟩
          · rw [← himg_nb]
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact hv'leaf.1 ha hb (Subtype.val_injective.ne_iff.mp hab)
          · rw [← himg_nb, Set.ncard_image_of_injective _ Subtype.val_injective, hv'leaf.2]
    · have htop : G = ⊤ :=
        (IsInductiveKTree.addVertex u C₀ hC₀ hfin₀ hcard₀ hnb₀ hG').eq_top_of_card_eq_add_one
          (by omega)
      subst htop
      have hlt : C.ncard < (Set.univ : Set V).ncard := by
        rw [Set.ncard_univ]
        omega
      obtain ⟨v, _, hv⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
      have hnb_top : (⊤ : SimpleGraph V).neighborSet v = ({v}ᶜ : Set V) := by
        ext x
        simp [ne_comm]
      have hcompl := ncard_compl_singleton_add_one v
      refine ⟨v, hv, fun _ _ _ _ h ↦ h, ?_⟩
      rw [hnb_top]
      omega

/-- Every `k`-tree with at least `k + 1` vertices has at least two distinct `k`-leaves. -/
theorem IsInductiveKTree.exists_two_isKLeaf (hG : G.IsInductiveKTree k) (hk : k + 1 ≤ Nat.card V) :
    ∃ u v : V, u ≠ v ∧ G.IsKLeaf k u ∧ G.IsKLeaf k v := by
  have := hG.finite
  have hk1 : 1 ≤ k := hG.one_le
  rcases isKTree_iff.mp (hG.isKTree hk) with ⟨hcard, rfl⟩ | ⟨_, u, U, hN, hUcard, hUcl, _⟩
  · have hpos : 0 < Nat.card V := by omega
    obtain ⟨u⟩ := (Nat.card_pos_iff.mp hpos).1
    have h1lt : 1 < Nat.card V := by omega
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp h1lt
    obtain ⟨v, huv⟩ := exists_ne u
    have hleaf (x : V) : (⊤ : SimpleGraph V).IsKLeaf k x := by
      refine ⟨fun _ _ _ _ h ↦ h, ?_⟩
      have hnb : (⊤ : SimpleGraph V).neighborSet x = ({x}ᶜ : Set V) := by
        ext y; simp [ne_comm]
      have hc := ncard_compl_singleton_add_one x
      rw [hnb]; omega
    exact ⟨u, v, huv.symm, hleaf u, hleaf v⟩
  · have hu_nb : G.neighborSet u = (U : Set V) := by
      ext x; rw [mem_neighborSet, Finset.mem_coe, hN x]
    have hu_leaf : G.IsKLeaf k u :=
      ⟨hu_nb ▸ hUcl, by rw [hu_nb, Set.ncard_coe_finset, hUcard]⟩
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hUne
    have huU : u ∉ U := fun h ↦ G.loopless.irrefl u ((hN u).mpr h)
    let C₁ : Set V := insert u ((U : Set V) \ {w₀})
    have hC₁ : G.IsClique C₁ :=
      (hUcl.subset Set.sdiff_subset).insert fun x hx _ ↦ (hN x).mpr hx.1
    have hC₁card : C₁.ncard = k := by
      have hu_notMem : u ∉ (U : Set V) \ {w₀} := fun h ↦ huU h.1
      rw [Set.ncard_insert_of_notMem hu_notMem ((U.finite_toSet).subset Set.sdiff_subset),
        Set.ncard_sdiff_singleton_of_mem hw₀, Set.ncard_coe_finset, hUcard]
      omega
    obtain ⟨v, hvC₁, hv_leaf⟩ := hG.exists_isKLeaf_notMem_clique hk hC₁ hC₁card
    exact ⟨u, v, fun h ↦ hvC₁ (h ▸ Set.mem_insert u _), hu_leaf, hv_leaf⟩

end BasicProperties

end SimpleGraph
