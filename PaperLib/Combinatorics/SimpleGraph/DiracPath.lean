module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Generalized Dirac Path Theorem in 2-Connected Graphs

This module proves the generalized Dirac `(u, v)`-path theorem with a set of exceptional vertices
in finite 2-connected simple graphs, together with an end-block avoidance lemma and a minimum-length
`(u, v)`-path lemma.

## Main Results

- `SimpleGraph.exists_isEndblock_avoiding`: Every finite connected graph with a cut-vertex has an
  end-block whose non-cut-vertex interior avoids any prescribed vertex `v`, and deleting that
  interior preserves connectivity.
- `SimpleGraph.IsVertexConnected.exists_isPath_two_le_length`: In a finite 2-connected graph, any
  two distinct vertices are joined by a path of length at least `2`.
- `SimpleGraph.IsVertexConnected.exists_isPath_length_ge_of_exceptional`: In a finite 2-connected
  graph, given distinct vertices `u ≠ v`, an exceptional vertex set `E` avoiding `u` and `v` such
  that some vertex lies outside `{u, v} ∪ E`, and a degree lower bound `D` on all vertices outside
  `{u, v} ∪ E`, there is a `(u, v)`-path of length at least `D - (E.card - 1)`.
- `SimpleGraph.IsVertexConnected.exists_isPath_length_ge_of_minDegree`: Taking `E = ∅`, if every
  vertex other than `u` and `v` has degree at least `D`, there is a `(u, v)`-path of length at
  least `D`.

All results are proved under standard Lean axioms.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Helpers

private lemma walk_pos_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hab
  | cons _ _ => simp

private lemma walk_exists_cons_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) :
    ∃ (x : V) (h : G.Adj a x) (q : G.Walk x b), p = Walk.cons h q := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ x _ h q => exact ⟨x, h, q, rfl⟩

private lemma mem_support_map_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : S} (q : (G.induce S).Walk a b) {y : V}
    (hy : y ∈ (q.map (Embedding.induce (G := G) S).toHom).support) :
    ∃ z : S, z ∈ q.support ∧ z.val = y := by
  rw [Walk.support_map, List.mem_map] at hy
  exact hy

private lemma walk_support_disjoint_of_notMem_dropLast {V : Type*} {G : SimpleGraph V}
    {S : Set V} {c : V} (hbdry : ∀ z ∈ S, ∀ y, G.Adj z y → y ∈ insert c S)
    {a b : V} (p : G.Walk a b) (ha : a ∉ S) (hc : c ∉ p.support.dropLast) :
    ∀ y ∈ p.support, y ∉ S := by
  induction p with
  | nil =>
    intro y hy
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact hy ▸ ha
  | @cons a a' b h q ih =>
    have hdrop : (Walk.cons h q).support.dropLast = a :: q.support.dropLast := by
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
    rw [hdrop, List.mem_cons, not_or] at hc
    have ha' : a' ∉ S := by
      intro ha'S
      rcases Set.mem_insert_iff.mp (hbdry a' ha'S a h.symm) with rfl | haS
      · exact hc.1 rfl
      · exact ha haS
    intro y hy
    rw [Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hyq
    · exact ha
    · exact ih ha' hc.2 y hyq

private lemma path_support_disjoint_of_boundary {V : Type*} {G : SimpleGraph V}
    {S : Set V} {c : V} (hbdry : ∀ z ∈ S, ∀ y, G.Adj z y → y ∈ insert c S)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (ha : a ∉ S) (hb : b ∉ S) :
    ∀ y ∈ p.support, y ∉ S := by
  classical
  by_cases hc : c ∈ p.support
  · have h1 : ∀ y ∈ (p.takeUntil c hc).support, y ∉ S := by
      apply walk_support_disjoint_of_notMem_dropLast hbdry _ ha
      intro hmem
      have hnd := (hp.takeUntil hc).support_nodup
      have hne := Walk.support_ne_nil (p.takeUntil c hc)
      have hlast : (p.takeUntil c hc).support.getLast hne = c := Walk.getLast_support _
      have heq := List.dropLast_append_getLast hne
      rw [hlast] at heq
      rw [← heq, List.nodup_append] at hnd
      exact hnd.2.2 c hmem c (List.mem_singleton.mpr rfl) rfl
    have h2 : ∀ y ∈ (p.dropUntil c hc).support, y ∉ S := by
      have hrev : ∀ y ∈ (p.dropUntil c hc).reverse.support, y ∉ S := by
        apply walk_support_disjoint_of_notMem_dropLast hbdry _ hb
        intro hmem
        have hnd := ((hp.dropUntil hc).reverse).support_nodup
        have hne := Walk.support_ne_nil (p.dropUntil c hc).reverse
        have hlast : (p.dropUntil c hc).reverse.support.getLast hne = c := Walk.getLast_support _
        have heq := List.dropLast_append_getLast hne
        rw [hlast] at heq
        rw [← heq, List.nodup_append] at hnd
        exact hnd.2.2 c hmem c (List.mem_singleton.mpr rfl) rfl
      intro y hy
      exact hrev y (by simpa [Walk.support_reverse] using hy)
    intro y hy
    have hspec := p.take_spec hc
    rw [← hspec, Walk.support_append, List.mem_append] at hy
    rcases hy with hy1 | hy2
    · exact h1 y hy1
    · exact h2 y (List.mem_of_mem_tail hy2)
  · exact walk_support_disjoint_of_notMem_dropLast hbdry p ha
      (fun h ↦ hc (List.dropLast_subset _ h))

private lemma connected_induce_compl_of_boundary {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} {c : V} (hc : c ∉ S)
    (hbdry : ∀ z ∈ S, ∀ y, G.Adj z y → y ∈ insert c S) :
    (G.induce Sᶜ).Connected := by
  classical
  have : Nonempty (Sᶜ : Set V) := ⟨⟨c, hc⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hconn a.val b.val).some.toPath
  exact ⟨p.induce Sᶜ (path_support_disjoint_of_boundary hbdry hp a.property b.property)⟩

private lemma exists_adj_of_boundary_of_isVertexConnected_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {K : Set V} (hKne : K.Nonempty) {u c : V}
    (huK : u ∉ K) (hcK : c ∉ K) (huc : u ≠ c)
    (hbdry : ∀ z ∈ K, ∀ y, G.Adj z y → y ∈ insert u (insert c K)) :
    ∃ w ∈ K, G.Adj u w := by
  by_contra hno
  push Not at hno
  have hbdry' : ∀ z ∈ K, ∀ y, G.Adj z y → y ∈ insert c K := by
    intro z hz y hzy
    rcases Set.mem_insert_iff.mp (hbdry z hz y hzy) with rfl | hy
    · exact absurd hzy.symm (hno z hz)
    · exact hy
  obtain ⟨w, hwK⟩ := hKne
  have hwc : w ≠ c := fun h ↦ hcK (h ▸ hwK)
  obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable u w))
    (s := {c}) (by simp) (by simpa using huc) (by simpa using hwc)
  have hcnot : c ∉ p.support.dropLast :=
    fun h ↦ hp c (List.dropLast_subset _ h) rfl
  exact walk_support_disjoint_of_notMem_dropLast hbdry' p huK hcnot w p.end_mem_support hwK

private lemma start_notMem_support_tail_of_isPath {V : Type*} {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    simpa using hnd.1

private lemma isPath_cons_append_of_disjoint {V : Type*} {G : SimpleGraph V}
    {K : Set V} {u w c v : V} (huw : G.Adj u w)
    (huK : u ∉ K) (huc : u ≠ c)
    {Q₁ : G.Walk w c} (hQ₁ : Q₁.IsPath) (hQ₁S : ∀ y ∈ Q₁.support, y ∈ insert c K)
    {Q₂ : G.Walk c v} (hQ₂ : Q₂.IsPath) (hQ₂S : ∀ y ∈ Q₂.support, y ≠ u ∧ y ∉ K) :
    (Walk.cons huw (Q₁.append Q₂)).IsPath := by
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · rw [Walk.support_append, List.mem_append, not_or]
    refine ⟨fun hu1 ↦ ?_, fun hu2 ↦ (hQ₂S u (List.mem_of_mem_tail hu2)).1 rfl⟩
    rcases Set.mem_insert_iff.mp (hQ₁S u hu1) with rfl | huK'
    · exact huc rfl
    · exact huK huK'
  · rw [Walk.support_append, List.nodup_append]
    refine ⟨hQ₁.support_nodup, hQ₂.support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
    subst hab
    have ha2 : a ∈ Q₂.support := List.mem_of_mem_tail hb
    rcases Set.mem_insert_iff.mp (hQ₁S a ha) with rfl | haK
    · exact start_notMem_support_tail_of_isPath hQ₂ hb
    · exact (hQ₂S a ha2).2 haK

private lemma combine_endblock_path {V : Type*} {G : SimpleGraph V}
    {K B : Set V} {u w c v : V}
    (huK : u ∉ K) (hcu : c ≠ u) (hB_eq : B = insert c K)
    (hwB : w ∈ B) (hcB : c ∈ B) (huw : G.Adj u w)
    {q₁ : (G.induce B).Walk ⟨w, hwB⟩ ⟨c, hcB⟩} (hq₁ : q₁.IsPath)
    {Q₂ : G.Walk c v} (hQ₂ : Q₂.IsPath) (hQ₂_avoid : ∀ y ∈ Q₂.support, y ≠ u ∧ y ∉ K) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = 1 + q₁.length + Q₂.length := by
  let Q₁ : G.Walk w c := q₁.map (Embedding.induce (G := G) B).toHom
  have hQ₁_path : Q₁.IsPath := hq₁.map (Embedding.induce (G := G) B).injective
  have hQ₁_supp : ∀ y ∈ Q₁.support, y ∈ insert c K := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := mem_support_map_induce q₁ hy
    exact hB_eq ▸ z.property
  refine ⟨Walk.cons huw (Q₁.append Q₂),
    isPath_cons_append_of_disjoint huw huK hcu.symm hQ₁_path hQ₁_supp hQ₂ hQ₂_avoid, ?_⟩
  rw [Walk.length_cons, Walk.length_append]
  have hlen : Q₁.length = q₁.length := Walk.length_map _ _
  omega

private lemma degree_sub_one_le_induce {V : Type*} {G : SimpleGraph V}
    {S : Set V} (x : S) (u : V)
    [Fintype (G.neighborSet x.val)] [Fintype ((G.induce S).neighborSet x)]
    (hnb : ∀ y, G.Adj x.val y → y = u ∨ y ∈ S) :
    G.degree x.val - 1 ≤ (G.induce S).degree x := by
  classical
  have hsub : G.neighborFinset x.val ⊆
      insert u (((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [Finset.mem_insert, Finset.mem_map]
    rcases hnb y hy with rfl | hyS
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨y, hyS⟩, by simpa [mem_neighborFinset] using hy, rfl⟩
  have hcard := Finset.card_le_card hsub
  have hcard2 := Finset.card_insert_le u
    (((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩)
  rw [Finset.card_map] at hcard2
  simp only [card_neighborFinset_eq_degree] at hcard hcard2
  omega

private lemma degree_le_induce {V : Type*} {G : SimpleGraph V}
    {S : Set V} (x : S)
    [Fintype (G.neighborSet x.val)] [Fintype ((G.induce S).neighborSet x)]
    (hnb : ∀ y, G.Adj x.val y → y ∈ S) :
    G.degree x.val ≤ (G.induce S).degree x := by
  classical
  have hsub : G.neighborFinset x.val ⊆
      ((G.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [Finset.mem_map]
    exact ⟨⟨y, hnb y hy⟩, by simpa [mem_neighborFinset] using hy, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  simpa only [card_neighborFinset_eq_degree] using hcard

private lemma exists_adj_ne_of_isVertexConnected_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) {u v z : V} (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∃ u' : V, G.Adj u u' ∧ u' ≠ v := by
  obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable u z))
    (s := {v}) (by simp) (by simpa using huv) (by simpa using hzv)
  cases p with
  | nil => exact absurd rfl hzu
  | @cons _ u' _ h q =>
    refine ⟨u', h, fun hEq ↦ hp u' (List.mem_cons_of_mem _ q.start_mem_support) (by simp [hEq])⟩

end Helpers

/-- Every finite connected graph containing a cut-vertex has an end-block `B` with unique
cut-vertex `c` whose non-cut-vertex interior `B \ {c}` avoids a prescribed vertex `v`, has all
neighbors inside `B`, and whose removal leaves a connected graph. -/
theorem exists_isEndblock_avoiding {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcut : ∃ x : V, G.IsCutVertex x) (v : V) :
    ∃ (B : Set V) (c : V), G.IsBlock B ∧ c ∈ B ∧ G.IsCutVertex c ∧
      (∀ x ∈ B, G.IsCutVertex x → x = c) ∧
      (∃ w ∈ B, w ≠ c) ∧
      (v ∈ B → v = c) ∧
      (∀ z ∈ B, z ≠ c → ∀ y : V, G.Adj z y → y ∈ B) ∧
      (G.induce (B \ {c})ᶜ).Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.BlockCutVertex := inferInstance
  have : Fintype G.BlockCutVertex := Fintype.ofFinite G.BlockCutVertex
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  obtain ⟨x₀, hx₀⟩ := hcut
  obtain ⟨B₀, C₀, hB₀, hC₀, hBC₀, _, _⟩ := hx₀.exists_isBlock_ne
  have : Nontrivial G.BlockCutVertex :=
    ⟨⟨.inl ⟨B₀, hB₀⟩, .inl ⟨C₀, hC₀⟩, fun h ↦ hBC₀ (congrArg Subtype.val (Sum.inl.inj h))⟩⟩
  obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := htree.exists_ne_and_degree_eq_one
  have not_inr : ∀ t : G.BlockCutVertex, G.blockCutGraph.degree t = 1 →
      ∃ B : G.BlockVertex, t = .inl B := by
    intro t ht
    cases t with
    | inl B => exact ⟨B, rfl⟩
    | inr c =>
      obtain ⟨B₁, B₂, hB₁, hB₂, hne, hc₁, hc₂⟩ := c.property.exists_isBlock_ne
      let x₁ : G.BlockCutVertex := .inl ⟨B₁, hB₁⟩
      let x₂ : G.BlockCutVertex := .inl ⟨B₂, hB₂⟩
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val (Sum.inl.inj h))
      have h1 : x₁ ∈ G.blockCutGraph.neighborFinset (.inr c) := by
        rw [mem_neighborFinset, blockCutGraph_adj_cutVertex_block]
        exact hc₁
      have h2 : x₂ ∈ G.blockCutGraph.neighborFinset (.inr c) := by
        rw [mem_neighborFinset, blockCutGraph_adj_cutVertex_block]
        exact hc₂
      have hpair : ({x₁, x₂} : Finset G.BlockCutVertex) ⊆
          G.blockCutGraph.neighborFinset (.inr c) :=
        Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
      have hle : 2 ≤ (G.blockCutGraph.neighborFinset (.inr c)).card := by
        have := Finset.card_le_card hpair
        simpa [Finset.card_pair hxne] using this
      rw [card_neighborFinset_eq_degree, ht] at hle
      omega
  obtain ⟨B₁, rfl⟩ := not_inr a ha_deg
  obtain ⟨B₂, rfl⟩ := not_inr b hb_deg
  have hBne : (B₁ : Set V) ≠ (B₂ : Set V) :=
    fun h ↦ hab (congrArg Sum.inl (Subtype.ext h))
  have unique_cut : ∀ B : G.BlockVertex, G.blockCutGraph.degree (.inl B) = 1 →
      ∃ c : V, c ∈ (B : Set V) ∧ G.IsCutVertex c ∧
        ∀ x ∈ (B : Set V), G.IsCutVertex x → x = c := by
    intro B hdeg
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨y, hy⟩ := hdeg
    have hymem : y ∈ G.blockCutGraph.neighborSet (.inl B) := by
      have : y ∈ G.blockCutGraph.neighborFinset (.inl B) := by
        rw [hy]; exact Finset.mem_singleton_self y
      exact (mem_neighborFinset _ _ _).mp this
    rw [mem_neighborSet_blockCutGraph_block_iff] at hymem
    obtain ⟨c, rfl, hcB⟩ := hymem
    refine ⟨c.val, hcB, c.property, fun x hxB hx ↦ ?_⟩
    have hxmem : (Sum.inr ⟨x, hx⟩ : G.BlockCutVertex) ∈
        G.blockCutGraph.neighborFinset (.inl B) := by
      rw [mem_neighborFinset, blockCutGraph_adj_block_cutVertex]
      exact hxB
    rw [hy, Finset.mem_singleton] at hxmem
    exact congrArg Subtype.val (Sum.inr.inj hxmem)
  obtain ⟨c₁, hc₁B, hc₁, huniq₁⟩ := unique_cut B₁ ha_deg
  obtain ⟨c₂, hc₂B, hc₂, huniq₂⟩ := unique_cut B₂ hb_deg
  have build : ∀ (B : G.BlockVertex) (c : V), c ∈ (B : Set V) → G.IsCutVertex c →
      (∀ x ∈ (B : Set V), G.IsCutVertex x → x = c) → (v ∈ (B : Set V) → v = c) →
      ∃ (B' : Set V) (c' : V), G.IsBlock B' ∧ c' ∈ B' ∧ G.IsCutVertex c' ∧
        (∀ x ∈ B', G.IsCutVertex x → x = c') ∧
        (∃ w ∈ B', w ≠ c') ∧
        (v ∈ B' → v = c') ∧
        (∀ z ∈ B', z ≠ c' → ∀ y : V, G.Adj z y → y ∈ B') ∧
        (G.induce (B' \ {c'})ᶜ).Connected := by
    intro B c hcB hc huniq hvB
    have hw : ∃ w ∈ (B : Set V), w ≠ c := by
      obtain ⟨w, hwB, hcw⟩ := B.property.exists_adj_of_not_isIsolated_mem hc.not_isIsolated hcB
      exact ⟨w, hwB, (G.ne_of_adj hcw).symm⟩
    have hnb : ∀ z ∈ (B : Set V), z ≠ c → ∀ y : V, G.Adj z y → y ∈ (B : Set V) := by
      intro z hzB hzc y hzy
      obtain ⟨C, hC, hsub⟩ := hzy.exists_isBlock_superset_pair
      have hBC : (B : Set V) = C := by
        by_contra hne
        exact hzc (huniq z hzB (B.property.isCutVertex_of_ne hC hne hzB (hsub (by simp))))
      exact hBC ▸ hsub (by simp)
    have hbdry : ∀ z ∈ (B : Set V) \ {c}, ∀ y, G.Adj z y → y ∈ insert c ((B : Set V) \ {c}) := by
      intro z ⟨hzB, hzc⟩ y hzy
      have hyB := hnb z hzB hzc y hzy
      by_cases hyc : y = c
      · rw [hyc]; exact Set.mem_insert c _
      · exact Set.mem_insert_of_mem c ⟨hyB, hyc⟩
    refine ⟨B.val, c, B.property, hcB, hc, huniq, hw, hvB, hnb,
      connected_induce_compl_of_boundary hconn (by simp) hbdry⟩
  by_cases hv1 : v ∈ (B₁ : Set V) → v = c₁
  · exact build B₁ c₁ hc₁B hc₁ huniq₁ hv1
  · push Not at hv1
    apply build B₂ c₂ hc₂B hc₂ huniq₂
    intro hv2
    exact absurd (huniq₁ v hv1.1 (B₁.property.isCutVertex_of_ne B₂.property hBne hv1.1 hv2)) hv1.2

/-- In a finite 2-connected simple graph, any two distinct vertices are joined by a path of length
at least `2`. -/
theorem IsVertexConnected.exists_isPath_two_le_length {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ 2 ≤ p.length := by
  have hcard : 2 < Nat.card V := by
    have := hG.add_one_le_natCard (n := 2)
    omega
  obtain ⟨P, hinj, hpath, _⟩ := (isVertexConnected_iff_forall_exists_paths hcard).mp hG u v huv
  by_cases h0 : 2 ≤ (P 0).length
  · exact ⟨P 0, hpath 0, h0⟩
  · by_cases h1 : 2 ≤ (P 1).length
    · exact ⟨P 1, hpath 1, h1⟩
    · exfalso
      have hne : P 0 ≠ P 1 := fun h ↦ absurd (hinj h) (by decide)
      have eq_cons : ∀ (p : G.Walk u v), p.length < 2 →
          ∃ h : G.Adj u v, p = Walk.cons h Walk.nil := by
        intro p hp
        cases p with
        | nil => exact absurd rfl huv
        | cons h q =>
          cases q with
          | nil => exact ⟨h, rfl⟩
          | cons _ _ => simp at hp
      obtain ⟨h₀, hp₀⟩ := eq_cons (P 0) (by omega)
      obtain ⟨h₁, hp₁⟩ := eq_cons (P 1) (by omega)
      exact hne (by rw [hp₀, hp₁])

section DiracInduction

private lemma walk_exit_set {V : Type*} {G : SimpleGraph V}
    {K : Set V} {u c : V}
    (hbdry : ∀ z ∈ K, ∀ y, G.Adj z y → y ∈ K ∨ y = u ∨ y = c)
    {x b : V} (p : G.Walk x b) (hx : x ∈ K) (hb : b ∉ K) :
    ∃ (y : V) (_ : y ∉ K) (r : G.Walk y b),
      (y = u ∨ y = c) ∧ r.length < p.length ∧ ∀ z ∈ r.support, z ∈ p.support := by
  induction p with
  | nil => exact absurd hx hb
  | @cons x x' b h q ih =>
    by_cases hx' : x' ∈ K
    · obtain ⟨y, hy, r, hyuc, hlen, hsupp⟩ := ih hx' hb
      exact ⟨y, hy, r, hyuc, by simp; omega, fun z hz ↦ List.mem_cons_of_mem x (hsupp z hz)⟩
    · rcases hbdry x hx x' h with hx'K | hx'u | hx'c
      · exact absurd hx'K hx'
      · exact ⟨x', hx', q, Or.inl hx'u, by simp, fun z hz ↦ List.mem_cons_of_mem x hz⟩
      · exact ⟨x', hx', q, Or.inr hx'c, by simp, fun z hz ↦ List.mem_cons_of_mem x hz⟩

private lemma exists_walk_contract_aux {V : Type*} {G : SimpleGraph V}
    {K : Set V} {u c : V} (huK : u ∉ K) (hcK : c ∉ K)
    (hbdry : ∀ z ∈ K, ∀ y, G.Adj z y → y ∈ K ∨ y = u ∨ y = c)
    (G'' : SimpleGraph (Kᶜ : Set V))
    (hle : G.induce Kᶜ ≤ G'')
    (hadj_uc : G''.Adj ⟨u, huK⟩ ⟨c, hcK⟩)
    (s : Set (Kᶜ : Set V)) :
    ∀ (m : ℕ) {a₀ b₀ : V} (ha₀ : a₀ ∉ K) (hb₀ : b₀ ∉ K) (p : G.Walk a₀ b₀),
      p.length ≤ m →
      (∀ z ∈ p.support, ∀ hz : z ∉ K, (⟨z, hz⟩ : (Kᶜ : Set V)) ∉ s) →
      ∃ q : G''.Walk ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩, ∀ z ∈ q.support, z ∉ s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a₀ b₀ ha₀ hb₀ p hlen hp
    cases p with
    | nil =>
      refine ⟨Walk.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hp a₀ (Walk.start_mem_support Walk.nil) ha₀
    | @cons _ x _ h p₁ =>
      have ha_ns : (⟨a₀, ha₀⟩ : (Kᶜ : Set V)) ∉ s :=
        hp a₀ (Walk.start_mem_support (Walk.cons h p₁)) ha₀
      have hp₁ : ∀ z ∈ p₁.support, ∀ hz : z ∉ K, (⟨z, hz⟩ : (Kᶜ : Set V)) ∉ s :=
        fun z hz hzK ↦ hp z (List.mem_cons_of_mem _ hz) hzK
      by_cases hxK : x ∈ K
      · obtain ⟨y, hyK, r, hyuc, hrlen, hrsupp⟩ := walk_exit_set hbdry p₁ hxK hb₀
        have hr_avoid : ∀ z ∈ r.support, ∀ hz : z ∉ K, (⟨z, hz⟩ : (Kᶜ : Set V)) ∉ s :=
          fun z hz hzK ↦ hp₁ z (hrsupp z hz) hzK
        have hrm : r.length < m := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨q₂, hq₂⟩ := ih r.length hrm hyK hb₀ r le_rfl hr_avoid
        have ha_uc : (⟨a₀, ha₀⟩ : (Kᶜ : Set V)) = ⟨u, huK⟩ ∨
            (⟨a₀, ha₀⟩ : (Kᶜ : Set V)) = ⟨c, hcK⟩ := by
          rcases hbdry x hxK a₀ h.symm with haK | hau | hac
          · exact absurd haK ha₀
          · exact Or.inl (Subtype.ext hau)
          · exact Or.inr (Subtype.ext hac)
        have hy_uc : (⟨y, hyK⟩ : (Kᶜ : Set V)) = ⟨u, huK⟩ ∨
            (⟨y, hyK⟩ : (Kᶜ : Set V)) = ⟨c, hcK⟩ := by
          rcases hyuc with hyu | hyc
          · exact Or.inl (Subtype.ext hyu)
          · exact Or.inr (Subtype.ext hyc)
        by_cases hay : (⟨a₀, ha₀⟩ : (Kᶜ : Set V)) = ⟨y, hyK⟩
        · have hEq : a₀ = y := congrArg Subtype.val hay
          subst hEq
          exact ⟨q₂, hq₂⟩
        · have hadj : G''.Adj ⟨a₀, ha₀⟩ ⟨y, hyK⟩ := by
            rcases ha_uc with hA | hA <;> rcases hy_uc with hY | hY
            · exact absurd (hA.trans hY.symm) hay
            · rw [hA, hY]; exact hadj_uc
            · rw [hA, hY]; exact hadj_uc.symm
            · exact absurd (hA.trans hY.symm) hay
          refine ⟨Walk.cons hadj q₂, fun z hz ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha_ns
          · exact hq₂ z hz
      · have hp₁m : p₁.length < m := by
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨q₁, hq₁⟩ := ih p₁.length hp₁m hxK hb₀ p₁ le_rfl hp₁
        have hadj : G''.Adj ⟨a₀, ha₀⟩ ⟨x, hxK⟩ := hle h
        refine ⟨Walk.cons hadj q₁, fun z hz ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha_ns
        · exact hq₁ z hz

private lemma isVertexConnected_contract_endblock {V : Type*} {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2)
    {K : Set V} {u v c z₀ : V}
    (huK : u ∉ K) (hvK : v ∉ K) (hcK : c ∉ K) (hz₀K : z₀ ∉ K)
    (huv : u ≠ v) (hz₀u : z₀ ≠ u) (hz₀v : z₀ ≠ v)
    (hbdry : ∀ z ∈ K, ∀ y, G.Adj z y → y ∈ K ∨ y = u ∨ y = c)
    (G'' : SimpleGraph (Kᶜ : Set V))
    (hle : G.induce Kᶜ ≤ G'')
    (hadj_uc : G''.Adj ⟨u, huK⟩ ⟨c, hcK⟩) :
    G''.IsVertexConnected 2 := by
  rw [isVertexConnected_def]
  refine ⟨?_, fun a b ↦ ?_⟩
  · have h3 : ({⟨u, huK⟩, ⟨v, hvK⟩, ⟨z₀, hz₀K⟩} : Set (Kᶜ : Set V)).encard = 3 := by
      have h1 : (⟨u, huK⟩ : (Kᶜ : Set V)) ≠ ⟨v, hvK⟩ := fun h ↦ huv (congrArg Subtype.val h)
      have h2 : (⟨u, huK⟩ : (Kᶜ : Set V)) ≠ ⟨z₀, hz₀K⟩ :=
        fun h ↦ hz₀u (congrArg Subtype.val h).symm
      have h3' : (⟨v, hvK⟩ : (Kᶜ : Set V)) ≠ ⟨z₀, hz₀K⟩ :=
        fun h ↦ hz₀v (congrArg Subtype.val h).symm
      rw [Set.encard_insert_of_notMem (by simp [h1, h2]),
        Set.encard_insert_of_notMem (by simp [h3']), Set.encard_singleton]
      rfl
    calc (2 : ℕ∞) + 1 = 3 := by norm_num
      _ = ({⟨u, huK⟩, ⟨v, hvK⟩, ⟨z₀, hz₀K⟩} : Set (Kᶜ : Set V)).encard := h3.symm
      _ ≤ ENat.card (Kᶜ : Set V) := Set.encard_le_card
  · rw [isVertexReachable_iff_exists_walk]
    intro s hs ha hb
    let sV : Set V := Subtype.val '' s
    have hsV : sV.encard < 2 := lt_of_le_of_lt (Set.encard_image_le Subtype.val s) hs
    have haV : a.val ∉ sV := by
      rintro ⟨x, hx, hEq⟩
      exact ha (Subtype.ext hEq ▸ hx)
    have hbV : b.val ∉ sV := by
      rintro ⟨x, hx, hEq⟩
      exact hb (Subtype.ext hEq ▸ hx)
    obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable a.val b.val))
      hsV haV hbV
    exact exists_walk_contract_aux huK hcK hbdry G'' hle hadj_uc s p.length a.property b.property p
      le_rfl
      (fun z hz hzK hzs ↦ hp z hz ⟨⟨z, hzK⟩, hzs, rfl⟩)

private lemma lift_walk_avoiding_start {V : Type*} {G : SimpleGraph V}
    {K : Set V} {u c : V} (huK : u ∉ K) (hcK : c ∉ K)
    {x y : (Kᶜ : Set V)}
    (q : (G.induce Kᶜ ⊔ SimpleGraph.fromEdgeSet {s(⟨u, huK⟩, ⟨c, hcK⟩)}).Walk x y)
    (hu : (⟨u, huK⟩ : (Kᶜ : Set V)) ∉ q.support) :
    ∃ r : (G.induce Kᶜ).Walk x y, r.length = q.length ∧ r.support = q.support := by
  induction q with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons a b d h q' ih =>
    have ha_ne : a ≠ ⟨u, huK⟩ :=
      fun hEq ↦ hu (hEq ▸ Walk.start_mem_support (Walk.cons h q'))
    have hb_ne : b ≠ ⟨u, huK⟩ :=
      fun hEq ↦ hu (List.mem_cons_of_mem _ (hEq ▸ q'.start_mem_support))
    have hu' : (⟨u, huK⟩ : (Kᶜ : Set V)) ∉ q'.support :=
      fun hm ↦ hu (List.mem_cons_of_mem _ hm)
    obtain ⟨r', hrlen, hrsupp⟩ := ih hu'
    have hG : (G.induce Kᶜ).Adj a b := by
      rcases h with h1 | h2
      · exact h1
      · simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at h2
        rcases Sym2.eq_iff.mp h2.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact absurd rfl ha_ne
        · exact absurd rfl hb_ne
    exact ⟨Walk.cons hG r', by simp [hrlen], by simp [hrsupp]⟩

private lemma card_subtype_lt_of_notMem {V : Type*} [Fintype V] {S : Set V}
    [Fintype S] {x : V} (hx : x ∉ S) : Fintype.card S < Fintype.card V := by
  classical
  have hsub : (Finset.univ.filter (· ∈ S)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun hEq ↦ hx ?_⟩
    have : x ∈ Finset.univ.filter (· ∈ S) := hEq.symm ▸ Finset.mem_univ x
    simpa using this
  have hlt := Finset.card_lt_card hsub
  rwa [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S)) (by simp)]

private abbrev DiracIH.{u_1} (n : ℕ) : Prop :=
  ∀ m < n, ∀ {W : Type u_1} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
    Fintype.card W = m → H.IsVertexConnected 2 →
    ∀ {u v : W}, u ≠ v → ∀ {E : Finset W}, u ∉ E → v ∉ E →
    (∃ z : W, z ≠ u ∧ z ≠ v ∧ z ∉ E) →
    ∀ {D : ℕ}, (∀ z : W, z ≠ u → z ≠ v → z ∉ E → D ≤ H.degree z) →
    ∃ p : H.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length

private lemma dirac_case_no_cut.{u_1} {n : ℕ} (ih : DiracIH.{u_1} n)
    {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hcard_ge3 : 3 ≤ Fintype.card V)
    (hG : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v)
    {E : Finset V} (huE : u ∉ E) (hvE : v ∉ E)
    (hne : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∉ E)
    {D : ℕ} (hdeg : ∀ z : V, z ≠ u → z ≠ v → z ∉ E → D ≤ G.degree z)
    (hG'_conn : (G.induce ({u}ᶜ : Set V)).Connected)
    (hcut : ∀ x : ({u}ᶜ : Set V), ¬(G.induce ({u}ᶜ : Set V)).IsCutVertex x) :
    ∃ p : G.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length := by
  classical
  by_cases hcard3 : Fintype.card V = 3
  · obtain ⟨z₀, hz₀u, hz₀v, hz₀E⟩ := hne
    have hD_le2 : D ≤ 2 := by
      have := G.degree_lt_card_verts z₀
      have := hdeg z₀ hz₀u hz₀v hz₀E
      omega
    obtain ⟨p, hp_path, hp_len⟩ := hG.exists_isPath_two_le_length huv
    exact ⟨p, hp_path, by omega⟩
  · let S_u : Set V := ({u}ᶜ : Set V)
    let G' : SimpleGraph S_u := G.induce S_u
    have hcard_G' : Fintype.card S_u = Fintype.card V - 1 := by
      change Fintype.card {x : V // x ≠ u} = Fintype.card V - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hG'_card_lt : Fintype.card S_u < n := by omega
    have hG'_2conn : G'.IsVertexConnected 2 := by
      rw [isVertexConnected_two_iff]
      refine ⟨?_, hG'_conn, hcut⟩
      rw [ENat.card_eq_coe_fintype_card]
      have : 3 ≤ Fintype.card S_u := by omega
      exact_mod_cast this
    let v' : S_u := ⟨v, huv.symm⟩
    have hdeg_G' : ∀ z : S_u, z.val ≠ v → z.val ∉ E → D - 1 ≤ G'.degree z := by
      intro z hzv hzE
      have hD := hdeg z.val z.property hzv hzE
      have hnb : ∀ y, G.Adj z.val y → y = u ∨ y ∈ S_u := fun y _ ↦ by
        by_cases hy : y = u
        · exact Or.inl hy
        · exact Or.inr hy
      have hle : G.degree z.val - 1 ≤ G'.degree z := degree_sub_one_le_induce z u hnb
      omega
    have prepend : ∀ {x : V} (hxu : x ≠ u) (hux : G.Adj u x)
        (q : G'.Walk ⟨x, hxu⟩ v'), q.IsPath →
        ∃ p : G.Walk u v, p.IsPath ∧ p.length = q.length + 1 := by
      intro x hxu hux q hq
      let Q : G.Walk x v := q.map (Embedding.induce (G := G) S_u).toHom
      have hQ_path : Q.IsPath := hq.map (Embedding.induce (G := G) S_u).injective
      have hu_not : u ∉ Q.support := by
        intro hm
        obtain ⟨z, _, hEq⟩ := mem_support_map_induce q hm
        exact z.property hEq
      refine ⟨Walk.cons hux Q, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hu_not, hQ_path.support_nodup⟩
      · rw [Walk.length_cons]
        have hlen : Q.length = q.length := Walk.length_map _ _
        rw [hlen]
    by_cases h_adj_E : ∃ e ∈ E, G.Adj u e
    · obtain ⟨e, heE, hue⟩ := h_adj_E
      have heu : e ≠ u := fun h ↦ huE (h ▸ heE)
      have hev : e ≠ v := fun h ↦ hvE (h ▸ heE)
      let e' : S_u := ⟨e, heu⟩
      have he'_v' : e' ≠ v' := fun h ↦ hev (congrArg Subtype.val h)
      let E' : Finset S_u := Finset.univ.filter (fun x : S_u ↦ x.val ∈ E ∧ x.val ≠ e)
      have hE'_card : E'.card = E.card - 1 := by
        have hEq : E'.map ⟨Subtype.val, Subtype.val_injective⟩ = E.erase e := by
          ext y
          simp only [E', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          constructor
          · rintro ⟨x, ⟨hxE, hxe⟩, rfl⟩; exact ⟨hxe, hxE⟩
          · rintro ⟨hye, hyE⟩; exact ⟨⟨y, fun h ↦ huE (h ▸ hyE)⟩, ⟨hyE, hye⟩, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hEq,
          Finset.card_erase_of_mem heE]
      have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr ⟨e, heE⟩
      obtain ⟨z₀, hz₀u, hz₀v, hz₀E⟩ := hne
      have hne' : ∃ z : S_u, z ≠ e' ∧ z ≠ v' ∧ z ∉ E' := by
        refine ⟨⟨z₀, hz₀u⟩, fun h ↦ ?_, fun h ↦ hz₀v (congrArg Subtype.val h),
          by simp [E', hz₀E]⟩
        have h' : z₀ = e := congrArg Subtype.val h
        exact hz₀E (h' ▸ heE)
      have hdeg' : ∀ z : S_u, z ≠ e' → z ≠ v' → z ∉ E' → D - 1 ≤ G'.degree z := by
        intro z hze hzv hzE'
        apply hdeg_G' z (fun h ↦ hzv (Subtype.ext h))
        intro hzE
        have hze' : z.val ≠ e := fun h ↦ hze (Subtype.ext h)
        exact hzE' (by simp [E', hzE, hze'])
      obtain ⟨q, hq_path, hq_len⟩ := ih (Fintype.card S_u) hG'_card_lt rfl hG'_2conn
        he'_v' (by simp [E', e']) (by simp [E', v', hvE]) hne' hdeg'
      rw [hE'_card] at hq_len
      obtain ⟨p, hp_path, hp_len⟩ := prepend heu hue q hq_path
      exact ⟨p, hp_path, by omega⟩
    · push Not at h_adj_E
      obtain ⟨z₀, hz₀u, hz₀v, _⟩ := hne
      obtain ⟨u', huu', hu'v⟩ := exists_adj_ne_of_isVertexConnected_two hG huv hz₀u hz₀v
      have hu'u : u' ≠ u := (G.ne_of_adj huu').symm
      have hu'E : u' ∉ E := fun h ↦ h_adj_E u' h huu'
      let u'' : S_u := ⟨u', hu'u⟩
      have hu''_v' : u'' ≠ v' := fun h ↦ hu'v (congrArg Subtype.val h)
      let E' : Finset S_u := Finset.univ.filter (fun x : S_u ↦ x.val ∈ E)
      have hE'_card : E'.card = E.card := by
        have hEq : E'.map ⟨Subtype.val, Subtype.val_injective⟩ = E := by
          ext y
          simp only [E', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hxE, rfl⟩; exact hxE
          · intro hyE; exact ⟨⟨y, fun h ↦ huE (h ▸ hyE)⟩, hyE, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hEq]
      by_cases hother : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ u' ∧ z ∉ E
      · obtain ⟨z, hzu, hzv, hzu', hzE⟩ := hother
        have hne' : ∃ x : S_u, x ≠ u'' ∧ x ≠ v' ∧ x ∉ E' := by
          refine ⟨⟨z, hzu⟩, fun h ↦ hzu' (congrArg Subtype.val h),
            fun h ↦ hzv (congrArg Subtype.val h), by simp [E', hzE]⟩
        have hdeg' : ∀ z : S_u, z ≠ u'' → z ≠ v' → z ∉ E' → D - 1 ≤ G'.degree z := by
          intro z _ hzv hzE'
          exact hdeg_G' z (fun h ↦ hzv (Subtype.ext h)) (by simpa [E'] using hzE')
        obtain ⟨q, hq_path, hq_len⟩ := ih (Fintype.card S_u) hG'_card_lt rfl hG'_2conn
          hu''_v' (by simp [E', u'', hu'E]) (by simp [E', v', hvE]) hne' hdeg'
        rw [hE'_card] at hq_len
        obtain ⟨p, hp_path, hp_len⟩ := prepend hu'u huu' q hq_path
        exact ⟨p, hp_path, by omega⟩
      · push Not at hother
        have hE_pos : 1 ≤ E.card := by
          have h3 : ({u, v, u'} : Finset V).card ≤ 3 := Finset.card_le_three
          have hlt : ({u, v, u'} : Finset V).card < Fintype.card V := by omega
          obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact Finset.card_pos.mpr ⟨x, hother x hx.1 hx.2.1 hx.2.2⟩
        have hdeg_u' : G.degree u' ≤ E.card + 2 := by
          have hsub : G.neighborFinset u' ⊆ insert u (insert v E) := by
            intro y hy
            rw [mem_neighborFinset] at hy
            have hyu' : y ≠ u' := (G.ne_of_adj hy).symm
            by_cases hyu : y = u
            · exact hyu ▸ Finset.mem_insert_self _ _
            · by_cases hyv : y = v
              · exact hyv ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (hother y hyu hyv hyu'))
          have hle := Finset.card_le_card hsub
          have h1 := Finset.card_insert_le u (insert v E)
          have h2 := Finset.card_insert_le v E
          rw [card_neighborFinset_eq_degree] at hle
          omega
        have hD_le : D ≤ E.card + 2 := (hdeg u' hu'u hu'v hu'E).trans hdeg_u'
        obtain ⟨q, hq_path, hq_len⟩ := hG'_2conn.exists_isPath_two_le_length hu''_v'
        obtain ⟨p, hp_path, hp_len⟩ := prepend hu'u huu' q hq_path
        exact ⟨p, hp_path, by omega⟩

private lemma dirac_case_endblock_nonempty.{u_1} {n : ℕ} (ih : DiracIH.{u_1} n)
    {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) {u v c : V} {E : Finset V} {D : ℕ}
    (hdeg : ∀ z : V, z ≠ u → z ≠ v → z ∉ E → D ≤ G.degree z)
    {K B : Set V} (huK : u ∉ K) (huB : u ∉ B) (hcB : c ∈ B) (hcK : c ∉ K) (hvK : v ∉ K)
    (hcu : c ≠ u) (hB_eq : B = insert c K)
    (hK_bdry : ∀ z ∈ K, ∀ y : V, G.Adj z y → y ∈ insert u (insert c K))
    (hK_bdry_or : ∀ z ∈ K, ∀ y : V, G.Adj z y → y ∈ K ∨ y = u ∨ y = c)
    (h_adj_u_K : ∃ w ∈ K, G.Adj u w)
    (hB_conn : (G.induce B).Connected)
    (hB_2conn_of : 3 ≤ Nat.card B → (G.induce B).IsVertexConnected 2)
    {Q₂ : G.Walk c v} (hQ₂_path : Q₂.IsPath)
    (hQ₂_avoid : ∀ y ∈ Q₂.support, y ≠ u ∧ y ∉ K)
    (hAstar : ∃ z ∈ K, z ∉ E) :
    ∃ p : G.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length := by
  classical
  have hB_card_lt : Fintype.card B < n := hcard ▸ card_subtype_lt_of_notMem huB
  by_cases hB_two : Fintype.card B ≤ 2
  · obtain ⟨w, hwK, hwE⟩ := hAstar
    have hwc : w ≠ c := fun h ↦ hcK (h ▸ hwK)
    have hwB : w ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hwK
    have hB_eq_pair : ∀ y ∈ B, y = c ∨ y = w := by
      intro y hyB
      by_contra hne_cw
      push Not at hne_cw
      have h3 : ({⟨c, hcB⟩, ⟨w, hwB⟩, ⟨y, hyB⟩} : Finset B).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, hne_cw.2.symm]
        · simp [Subtype.ext_iff, hwc.symm, hne_cw.1.symm]
      have := Finset.card_le_univ ({⟨c, hcB⟩, ⟨w, hwB⟩, ⟨y, hyB⟩} : Finset B)
      omega
    obtain ⟨w₀, hw₀K, huw₀⟩ := h_adj_u_K
    have hw₀B : w₀ ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hw₀K
    have hw₀_eq : w₀ = w := by
      rcases hB_eq_pair w₀ hw₀B with rfl | hEq
      · exact absurd hw₀K hcK
      · exact hEq
    have huw : G.Adj u w := hw₀_eq ▸ huw₀
    have hdeg_w : G.degree w ≤ 2 := by
      have hsub : G.neighborFinset w ⊆ {u, c} := by
        intro y hy
        rw [mem_neighborFinset] at hy
        have hyw : y ≠ w := (G.ne_of_adj hy).symm
        rcases hK_bdry_or w hwK y hy with hyK | rfl | rfl
        · rcases hB_eq_pair y (hB_eq ▸ Set.mem_insert_of_mem c hyK) with rfl | rfl
          · simp
          · exact absurd rfl hyw
        · simp
        · simp
      have hle := Finset.card_le_card hsub
      have h2 := Finset.card_le_two (a := u) (b := c)
      rw [card_neighborFinset_eq_degree] at hle
      omega
    have hD_le2 : D ≤ 2 :=
      (hdeg w (fun h ↦ huK (h ▸ hwK)) (fun h ↦ hvK (h ▸ hwK)) hwE).trans hdeg_w
    obtain ⟨q₁, hq₁_path⟩ := (hB_conn ⟨w, hwB⟩ ⟨c, hcB⟩).some.toPath
    have hq₁_pos : 1 ≤ q₁.length := walk_pos_of_ne q₁ (fun h ↦ hwc (congrArg Subtype.val h))
    obtain ⟨p, hp_path, hp_len⟩ :=
      combine_endblock_path huK hcu hB_eq hwB hcB huw hq₁_path hQ₂_path hQ₂_avoid
    exact ⟨p, hp_path, by omega⟩
  · have hB_ge3 : 3 ≤ Fintype.card B := by omega
    have hB_2conn : (G.induce B).IsVertexConnected 2 :=
      hB_2conn_of (by rwa [Nat.card_eq_fintype_card])
    let cB : B := ⟨c, hcB⟩
    let E_B : Finset B := Finset.univ.filter (fun x : B ↦ x.val ∈ E ∧ x.val ≠ c)
    have hEB_card : E_B.card ≤ E.card := by
      have hsub : E_B.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ E := by
        intro y hy
        rw [Finset.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact (Finset.mem_filter.mp hx).2.1
      simpa using Finset.card_le_card hsub
    have hcB_EB : cB ∉ E_B := by simp [E_B, cB]
    have hdeg_B : ∀ z : B, z ≠ cB → z.val ∉ E → D - 1 ≤ (G.induce B).degree z := by
      intro z hzc hzE
      have hzB : z.val ∈ insert c K := by rw [← hB_eq]; exact z.property
      have hzK : z.val ∈ K := by
        rcases Set.mem_insert_iff.mp hzB with hEq | hzK
        · exact absurd (Subtype.ext hEq) hzc
        · exact hzK
      have hD : D ≤ G.degree z.val :=
        hdeg z.val (fun h ↦ huK (h ▸ hzK)) (fun h ↦ hvK (h ▸ hzK)) hzE
      have hnb : ∀ y, G.Adj z.val y → y = u ∨ y ∈ B := by
        intro y hzy
        have := hK_bdry z.val hzK y hzy
        rw [← hB_eq] at this
        exact Set.mem_insert_iff.mp this
      have hle := degree_sub_one_le_induce z u hnb
      omega
    by_cases h_adj_E : ∃ e ∈ K, e ∈ E ∧ G.Adj u e
    · obtain ⟨e, heK, heE, hue⟩ := h_adj_E
      have heB : e ∈ B := hB_eq ▸ Set.mem_insert_of_mem c heK
      have hec : e ≠ c := fun h ↦ hcK (h ▸ heK)
      let eB : B := ⟨e, heB⟩
      have heB_cB : eB ≠ cB := fun h ↦ hec (congrArg Subtype.val h)
      have heB_EB : eB ∈ E_B := by simp [E_B, eB, heE, hec]
      let E_B' : Finset B := E_B.erase eB
      have hEB'_card : E_B'.card = E_B.card - 1 := Finset.card_erase_of_mem heB_EB
      have hEB_pos : 1 ≤ E_B.card := Finset.card_pos.mpr ⟨eB, heB_EB⟩
      obtain ⟨z, hzK, hzE⟩ := hAstar
      have hzB : z ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hzK
      have hne_B : ∃ x : B, x ≠ eB ∧ x ≠ cB ∧ x ∉ E_B' := by
        refine ⟨⟨z, hzB⟩, ?_, ?_, ?_⟩
        · intro h; have h' : z = e := congrArg Subtype.val h; exact hzE (h' ▸ heE)
        · intro h; have h' : z = c := congrArg Subtype.val h; exact hcK (h' ▸ hzK)
        · simp [E_B', E_B, hzE]
      have hdeg_B' : ∀ z : B, z ≠ eB → z ≠ cB → z ∉ E_B' →
          D - 1 ≤ (G.induce B).degree z := by
        intro z hze hzc hzE'
        apply hdeg_B z hzc
        intro hzE
        have hzc' : z.val ≠ c := fun h ↦ hzc (Subtype.ext h)
        exact hzE' (Finset.mem_erase.mpr ⟨hze, by simp [E_B, hzE, hzc']⟩)
      obtain ⟨q₁, hq₁_path, hq₁_len⟩ := ih (Fintype.card B) hB_card_lt rfl hB_2conn
        heB_cB (Finset.notMem_erase eB E_B)
        (fun h ↦ hcB_EB (Finset.mem_of_mem_erase h)) hne_B hdeg_B'
      rw [hEB'_card] at hq₁_len
      obtain ⟨p, hp_path, hp_len⟩ :=
        combine_endblock_path huK hcu hB_eq heB hcB hue hq₁_path hQ₂_path hQ₂_avoid
      exact ⟨p, hp_path, by omega⟩
    · push Not at h_adj_E
      obtain ⟨u', hu'K, huu'⟩ := h_adj_u_K
      have hu'E : u' ∉ E := fun h ↦ h_adj_E u' hu'K h huu'
      have hu'B : u' ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hu'K
      have hu'c : u' ≠ c := fun h ↦ hcK (h ▸ hu'K)
      let u'B : B := ⟨u', hu'B⟩
      have hu'B_cB : u'B ≠ cB := fun h ↦ hu'c (congrArg Subtype.val h)
      have hu'B_EB : u'B ∉ E_B := by simp [E_B, u'B, hu'E]
      by_cases hother : ∃ z ∈ K, z ≠ u' ∧ z ∉ E
      · obtain ⟨z, hzK, hzu', hzE⟩ := hother
        have hzB : z ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hzK
        have hne_B : ∃ x : B, x ≠ u'B ∧ x ≠ cB ∧ x ∉ E_B := by
          refine ⟨⟨z, hzB⟩, fun h ↦ hzu' (congrArg Subtype.val h), ?_, by simp [E_B, hzE]⟩
          intro h; have h' : z = c := congrArg Subtype.val h; exact hcK (h' ▸ hzK)
        have hdeg_B' : ∀ z : B, z ≠ u'B → z ≠ cB → z ∉ E_B →
            D - 1 ≤ (G.induce B).degree z := by
          intro z _ hzc hzEB
          apply hdeg_B z hzc
          intro hzE
          have hzc' : z.val ≠ c := fun h ↦ hzc (Subtype.ext h)
          exact hzEB (by simp [E_B, hzE, hzc'])
        obtain ⟨q₁, hq₁_path, hq₁_len⟩ := ih (Fintype.card B) hB_card_lt rfl hB_2conn
          hu'B_cB hu'B_EB hcB_EB hne_B hdeg_B'
        obtain ⟨p, hp_path, hp_len⟩ :=
          combine_endblock_path huK hcu hB_eq hu'B hcB huu' hq₁_path hQ₂_path hQ₂_avoid
        exact ⟨p, hp_path, by omega⟩
      · push Not at hother
        have hE_pos : 1 ≤ E.card := by
          have hcard2 : ({cB, u'B} : Finset B).card ≤ 2 := Finset.card_le_two
          have hlt : ({cB, u'B} : Finset B).card < Fintype.card B := by omega
          obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hxc : x ≠ cB := fun h ↦ hx (by simp [h])
          have hxu' : x ≠ u'B := fun h ↦ hx (by simp [h])
          have hxB : x.val ∈ insert c K := by rw [← hB_eq]; exact x.property
          have hxK : x.val ∈ K := by
            rcases Set.mem_insert_iff.mp hxB with hEq | hxK
            · exact absurd (Subtype.ext hEq) hxc
            · exact hxK
          exact Finset.card_pos.mpr ⟨x.val, hother x.val hxK (fun h ↦ hxu' (Subtype.ext h))⟩
        have hdeg_u' : G.degree u' ≤ E.card + 2 := by
          have hsub : G.neighborFinset u' ⊆ insert u (insert c E) := by
            intro y hy
            rw [mem_neighborFinset] at hy
            have hyu' : y ≠ u' := (G.ne_of_adj hy).symm
            rcases hK_bdry_or u' hu'K y hy with hyK | rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hother y hyK hyu'))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hle := Finset.card_le_card hsub
          have h1 := Finset.card_insert_le u (insert c E)
          have h2 := Finset.card_insert_le c E
          rw [card_neighborFinset_eq_degree] at hle
          omega
        have hD_le : D ≤ E.card + 2 :=
          (hdeg u' (fun h ↦ huK (h ▸ hu'K)) (fun h ↦ hvK (h ▸ hu'K)) hu'E).trans hdeg_u'
        obtain ⟨q₁, hq₁_path, hq₁_len⟩ := hB_2conn.exists_isPath_two_le_length hu'B_cB
        obtain ⟨p, hp_path, hp_len⟩ :=
          combine_endblock_path huK hcu hB_eq hu'B hcB huu' hq₁_path hQ₂_path hQ₂_avoid
        exact ⟨p, hp_path, by omega⟩

private lemma dirac_case_endblock_subset.{u_1} {n : ℕ} (ih : DiracIH.{u_1} n)
    {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hG : G.IsVertexConnected 2)
    {u v c : V} (huv : u ≠ v) {E : Finset V} (huE : u ∉ E) (hvE : v ∉ E)
    (hne : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∉ E)
    {D : ℕ} (hdeg : ∀ z : V, z ≠ u → z ≠ v → z ∉ E → D ≤ G.degree z)
    {K B : Set V} (huK : u ∉ K) (hcB : c ∈ B) (hcK : c ∉ K) (hvK : v ∉ K)
    (hcu : c ≠ u) (hKne : K.Nonempty) (hB_eq : B = insert c K)
    (hK_bdry_or : ∀ z ∈ K, ∀ y : V, G.Adj z y → y ∈ K ∨ y = u ∨ y = c)
    (h_adj_u_K : ∃ w ∈ K, G.Adj u w)
    (hB_conn : (G.induce B).Connected)
    {Q₂ : G.Walk c v} (hQ₂_path : Q₂.IsPath)
    (hQ₂_avoid : ∀ y ∈ Q₂.support, y ≠ u ∧ y ∉ K)
    (hAstar : ∀ z ∈ K, z ∈ E) :
    ∃ p : G.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length := by
  classical
  have hE_pos : 1 ≤ E.card := by
    obtain ⟨z, hzK⟩ := hKne
    exact Finset.card_pos.mpr ⟨z, hAstar z hzK⟩
  by_cases h_out : ∃ z₀ : V, z₀ ≠ u ∧ z₀ ≠ v ∧ z₀ ≠ c ∧ z₀ ∉ E
  · obtain ⟨z₀, hz₀u, hz₀v, hz₀c, hz₀E⟩ := h_out
    have hz₀K : z₀ ∉ K := fun h ↦ hz₀E (hAstar z₀ h)
    let W : Type u_1 := (Kᶜ : Set V)
    have hW_card_lt : Fintype.card W < n := by
      obtain ⟨k₀, hk₀K⟩ := hKne
      exact hcard ▸ card_subtype_lt_of_notMem (S := Kᶜ) (x := k₀) (by simp [hk₀K])
    let uW : W := ⟨u, huK⟩
    let vW : W := ⟨v, hvK⟩
    let cW : W := ⟨c, hcK⟩
    let z₀W : W := ⟨z₀, hz₀K⟩
    have huW_vW : uW ≠ vW := fun h ↦ huv (congrArg Subtype.val h)
    have huW_cW : uW ≠ cW := fun h ↦ hcu (congrArg Subtype.val h).symm
    let G'' : SimpleGraph W := G.induce Kᶜ ⊔ SimpleGraph.fromEdgeSet {s(uW, cW)}
    have hadj_uc : G''.Adj uW cW := by right; simp [fromEdgeSet_adj, huW_cW]
    have hG''_2conn : G''.IsVertexConnected 2 :=
      isVertexConnected_contract_endblock hG huK hvK hcK hz₀K huv hz₀u hz₀v
        hK_bdry_or G'' le_sup_left hadj_uc
    let E'' : Finset W := Finset.univ.filter (fun x : W ↦ x.val ∈ E ∨ (x.val = c ∧ c ≠ v))
    have huW_E'' : uW ∉ E'' := by simp [E'', uW, huE, hcu.symm]
    have hvW_E'' : vW ∉ E'' := by simp [E'', vW, hvE, eq_comm]
    have hne_W : ∃ x : W, x ≠ uW ∧ x ≠ vW ∧ x ∉ E'' :=
      ⟨z₀W, fun h ↦ hz₀u (congrArg Subtype.val h), fun h ↦ hz₀v (congrArg Subtype.val h),
        by simp [E'', z₀W, hz₀E, hz₀c]⟩
    have hE''_card : E''.card ≤ E.card := by
      let K_fin : Finset V := Finset.univ.filter (· ∈ K)
      have hK_sub : K_fin ⊆ E := fun x hx ↦ hAstar x (by simpa [K_fin] using hx)
      have hK_pos : 1 ≤ K_fin.card := by
        obtain ⟨k₀, hk₀⟩ := hKne
        exact Finset.card_pos.mpr ⟨k₀, by simp [K_fin, hk₀]⟩
      have hsub : E''.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ insert c (E \ K_fin) := by
        intro y hy
        rw [Finset.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_insert, Finset.mem_sdiff]
        rcases hx.2 with hxE | ⟨hxc, _⟩
        · refine Or.inr ⟨hxE, ?_⟩
          simp only [K_fin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact x.property
        · exact Or.inl hxc
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le c (E \ K_fin)
      rw [Finset.card_map] at h1
      rw [Finset.card_sdiff_of_subset hK_sub] at h2
      omega
    have hdeg_W : ∀ z : W, z ≠ uW → z ≠ vW → z ∉ E'' → D ≤ G''.degree z := by
      intro z hzu hzv hzE''
      have hz_u : z.val ≠ u := fun h ↦ hzu (Subtype.ext h)
      have hz_v : z.val ≠ v := fun h ↦ hzv (Subtype.ext h)
      have hz_E : z.val ∉ E := fun h ↦ hzE'' (by simp [E'', h])
      have hz_c : z.val ≠ c := by
        intro hzc
        exact hzE'' (by simp [E'', hzc, hzc ▸ hz_v])
      have hnb : ∀ y, G.Adj z.val y → y ∈ (Kᶜ : Set V) := by
        intro y hzy hyK
        rcases hK_bdry_or y hyK z.val hzy.symm with hzK | hzu' | hzc'
        · exact z.property hzK
        · exact hz_u hzu'
        · exact hz_c hzc'
      have h1 : D ≤ G.degree z.val := hdeg z.val hz_u hz_v hz_E
      have h2 : G.degree z.val ≤ (G.induce Kᶜ).degree z := degree_le_induce z hnb
      have h3 : (G.induce Kᶜ).degree z ≤ G''.degree z :=
        degree_le_of_le (G := G.induce Kᶜ) (H := G'') le_sup_left
      omega
    obtain ⟨q, hq_path, hq_len⟩ := ih (Fintype.card W) hW_card_lt rfl hG''_2conn
      huW_vW huW_E'' hvW_E'' hne_W hdeg_W
    obtain ⟨x, hux, q', hq_eq⟩ := walk_exists_cons_of_ne q huW_vW
    rw [hq_eq] at hq_path hq_len
    have hnd := hq_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨r', hr'_len, hr'_supp⟩ := lift_walk_avoiding_start huK hcK q' hnd.1
    have hr'_path : r'.IsPath := by
      rw [Walk.isPath_def, hr'_supp]
      exact hnd.2
    let Q' : G.Walk x.val v := r'.map (Embedding.induce (G := G) Kᶜ).toHom
    have hQ'_path : Q'.IsPath := hr'_path.map (Embedding.induce (G := G) Kᶜ).injective
    have hQ'_len : Q'.length = q'.length := (Walk.length_map _ _).trans hr'_len
    have hQ'_avoid : ∀ y ∈ Q'.support, y ≠ u ∧ y ∉ K := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_support_map_induce r' hy
      refine ⟨fun hEq ↦ ?_, z.property⟩
      have hz_eq : z = uW := Subtype.ext hEq
      exact hnd.1 (hr'_supp ▸ (hz_eq ▸ hz))
    by_cases hG_ux : G.Adj u x.val
    · refine ⟨Walk.cons hG_ux Q', ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hm ↦ (hQ'_avoid u hm).1 rfl, hQ'_path.support_nodup⟩
      · rw [Walk.length_cons, hQ'_len]
        rw [Walk.length_cons] at hq_len
        omega
    · have hx_c : x = cW := by
        rcases hux with h1 | h2
        · exact absurd h1 hG_ux
        · simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at h2
          rcases Sym2.eq_iff.mp h2.1 with ⟨_, rfl⟩ | ⟨hEq, _⟩
          · rfl
          · exact absurd hEq huW_cW
      subst hx_c
      obtain ⟨w, hwK, huw⟩ := h_adj_u_K
      have hwB : w ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hwK
      have hwc : w ≠ c := fun h ↦ hcK (h ▸ hwK)
      obtain ⟨q₁, hq₁_path⟩ := (hB_conn ⟨w, hwB⟩ ⟨c, hcB⟩).some.toPath
      have hq₁_pos : 1 ≤ q₁.length := walk_pos_of_ne q₁ (fun h ↦ hwc (congrArg Subtype.val h))
      obtain ⟨p, hp_path, hp_len⟩ :=
        combine_endblock_path huK hcu hB_eq hwB hcB huw hq₁_path hQ'_path hQ'_avoid
      rw [Walk.length_cons] at hq_len
      exact ⟨p, hp_path, by omega⟩
  · push Not at h_out
    obtain ⟨z₀, hz₀u, hz₀v, hz₀E⟩ := hne
    have hz₀c : z₀ = c := by
      by_contra hne_c
      exact hz₀E (h_out z₀ hz₀u hz₀v hne_c)
    subst z₀
    have hdeg_c : G.degree c ≤ E.card + 2 := by
      have hsub : G.neighborFinset c ⊆ insert u (insert v E) := by
        intro y hy
        rw [mem_neighborFinset] at hy
        have hyc : y ≠ c := (G.ne_of_adj hy).symm
        by_cases hyu : y = u
        · exact hyu ▸ Finset.mem_insert_self _ _
        · by_cases hyv : y = v
          · exact hyv ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h_out y hyu hyv hyc))
      have hle := Finset.card_le_card hsub
      have h1 := Finset.card_insert_le u (insert v E)
      have h2 := Finset.card_insert_le v E
      rw [card_neighborFinset_eq_degree] at hle
      omega
    have hD_le : D ≤ E.card + 2 := (hdeg c hz₀u hz₀v hz₀E).trans hdeg_c
    obtain ⟨w, hwK, huw⟩ := h_adj_u_K
    have hwB : w ∈ B := hB_eq ▸ Set.mem_insert_of_mem c hwK
    have hwc : w ≠ c := fun h ↦ hcK (h ▸ hwK)
    obtain ⟨q₁, hq₁_path⟩ := (hB_conn ⟨w, hwB⟩ ⟨c, hcB⟩).some.toPath
    have hq₁_pos : 1 ≤ q₁.length := walk_pos_of_ne q₁ (fun h ↦ hwc (congrArg Subtype.val h))
    have hQ₂_pos : 1 ≤ Q₂.length := walk_pos_of_ne Q₂ hz₀v
    obtain ⟨p, hp_path, hp_len⟩ :=
      combine_endblock_path huK hcu hB_eq hwB hcB huw hq₁_path hQ₂_path hQ₂_avoid
    exact ⟨p, hp_path, by omega⟩

private lemma exists_isPath_length_ge_of_exceptional_aux.{u_1} :
    ∀ (n : ℕ) {V : Type u_1} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsVertexConnected 2 →
      ∀ {u v : V}, u ≠ v → ∀ {E : Finset V}, u ∉ E → v ∉ E →
      (∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∉ E) →
      ∀ {D : ℕ}, (∀ z : V, z ≠ u → z ≠ v → z ∉ E → D ≤ G.degree z) →
      ∃ p : G.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G _ hcard hG u v huv E huE hvE hne D hdeg
    classical
    have hcard_ge3 : 3 ≤ Fintype.card V := by
      have := hG.add_one_le_natCard (n := 2)
      rw [Nat.card_eq_fintype_card] at this
      omega
    let S_u : Set V := ({u}ᶜ : Set V)
    let G' : SimpleGraph S_u := G.induce S_u
    let v' : S_u := ⟨v, huv.symm⟩
    have hG'_conn : G'.Connected := by
      have : Nonempty S_u := ⟨v'⟩
      exact ⟨(isVertexConnected_iff.mp hG).2 (s := {u}) (by simp)⟩
    by_cases hcut : ∃ x : S_u, G'.IsCutVertex x
    · obtain ⟨Bstar, c', hBstar, hc'B, _, _, ⟨w', hw'B, hw'c'⟩, hvBstar,
        hBstar_nb, hrest_conn⟩ := exists_isEndblock_avoiding hG'_conn hcut v'
      let c : V := c'.val
      have hcu : c ≠ u := c'.property
      let K : Set V := Subtype.val '' (Bstar \ {c'})
      let B : Set V := Subtype.val '' Bstar
      have huK : u ∉ K := by rintro ⟨x, _, hEq⟩; exact x.property hEq
      have huB : u ∉ B := by rintro ⟨x, _, hEq⟩; exact x.property hEq
      have hcB : c ∈ B := ⟨c', hc'B, rfl⟩
      have hcK : c ∉ K := by rintro ⟨x, ⟨_, hxc⟩, hEq⟩; exact hxc (Subtype.ext hEq)
      have hvK : v ∉ K := by
        rintro ⟨x, ⟨hxB, hxc⟩, hEq⟩
        have hx : x = v' := Subtype.ext hEq
        exact hxc (hx ▸ hvBstar (hx ▸ hxB))
      have hKne : K.Nonempty := ⟨w'.val, w', ⟨hw'B, hw'c'⟩, rfl⟩
      have hB_eq : B = insert c K := by
        ext y
        constructor
        · rintro ⟨x, hxB, rfl⟩
          by_cases hxc : x = c'
          · left; exact congrArg Subtype.val hxc
          · right; exact ⟨x, ⟨hxB, hxc⟩, rfl⟩
        · rintro (rfl | ⟨x, ⟨hxB, _⟩, rfl⟩)
          · exact hcB
          · exact ⟨x, hxB, rfl⟩
      have hK_bdry : ∀ z ∈ K, ∀ y : V, G.Adj z y → y ∈ insert u (insert c K) := by
        rintro z ⟨x, ⟨hxB, hxc⟩, rfl⟩ y hzy
        by_cases hyu : y = u
        · exact Set.mem_insert_iff.mpr (Or.inl hyu)
        · have hyBstar : (⟨y, hyu⟩ : S_u) ∈ Bstar := hBstar_nb x hxB hxc ⟨y, hyu⟩ hzy
          have hyB : y ∈ B := ⟨⟨y, hyu⟩, hyBstar, rfl⟩
          rw [hB_eq] at hyB
          exact Set.mem_insert_of_mem u hyB
      have hK_bdry_or : ∀ z ∈ K, ∀ y : V, G.Adj z y → y ∈ K ∨ y = u ∨ y = c := by
        intro z hz y hzy
        have := hK_bdry z hz y hzy
        simp only [Set.mem_insert_iff] at this
        tauto
      have h_adj_u_K : ∃ w ∈ K, G.Adj u w :=
        exists_adj_of_boundary_of_isVertexConnected_two hG hKne huK hcK hcu.symm hK_bdry
      have hc'_rest : c' ∈ (Bstar \ {c'})ᶜ := by simp
      have hv'_rest : v' ∈ (Bstar \ {c'})ᶜ := fun ⟨hv1, hv2⟩ ↦ hv2 (hvBstar hv1)
      obtain ⟨q₂_raw, hq₂_path⟩ := (hrest_conn ⟨c', hc'_rest⟩ ⟨v', hv'_rest⟩).some.toPath
      let emb_rest : (G'.induce (Bstar \ {c'})ᶜ) ↪g G :=
        (Embedding.induce (Bstar \ {c'})ᶜ).trans (Embedding.induce S_u)
      let Q₂ : G.Walk c v := q₂_raw.map emb_rest.toHom
      have hQ₂_path : Q₂.IsPath := hq₂_path.map emb_rest.injective
      have hQ₂_avoid : ∀ y ∈ Q₂.support, y ≠ u ∧ y ∉ K := by
        have hQ₂_supp : Q₂.support = q₂_raw.support.map emb_rest :=
          Walk.support_map emb_rest.toHom q₂_raw
        intro y hy
        rw [hQ₂_supp, List.mem_map] at hy
        obtain ⟨z, _, rfl⟩ := hy
        refine ⟨z.val.property, ?_⟩
        rintro ⟨t, ht, hEq⟩
        exact z.property ((Subtype.ext hEq : t = z.val) ▸ ht)
      let isoB : (G'.induce Bstar) ≃g (G.induce B) :=
        { toFun := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.val, fun h ↦ huB (h ▸ y.property)⟩, by
              obtain ⟨x, hxB, hEq⟩ := y.property
              have : (⟨y.val, fun h ↦ huB (h ▸ y.property)⟩ : S_u) = x := Subtype.ext hEq.symm
              exact this ▸ hxB⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hB_conn : (G.induce B).Connected := isoB.connected_iff.mp hBstar.connected
      have hB_2conn_of : 3 ≤ Nat.card B → (G.induce B).IsVertexConnected 2 := by
        intro hB_ge3
        rw [Nat.card_eq_fintype_card] at hB_ge3
        have hBstar_card : 3 ≤ Bstar.encard := by
          have hcard_eq : Fintype.card Bstar = Fintype.card B := Fintype.card_congr isoB.toEquiv
          rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
          have : 3 ≤ Fintype.card Bstar := by omega
          exact_mod_cast this
        exact isoB.isVertexConnected_iff.mpr (hBstar.isVertexConnected_two hBstar_card)
      by_cases hAstar : ∃ z ∈ K, z ∉ E
      · exact dirac_case_endblock_nonempty ih hcard hdeg huK huB hcB hcK hvK hcu hB_eq
          hK_bdry hK_bdry_or h_adj_u_K hB_conn hB_2conn_of hQ₂_path hQ₂_avoid hAstar
      · push Not at hAstar
        exact dirac_case_endblock_subset ih hcard hG huv huE hvE hne hdeg huK hcB hcK hvK
          hcu hKne hB_eq hK_bdry_or h_adj_u_K hB_conn hQ₂_path hQ₂_avoid hAstar
    · push Not at hcut
      exact dirac_case_no_cut ih hcard hcard_ge3 hG huv huE hvE hne hdeg hG'_conn hcut

end DiracInduction

/-- Generalized Dirac `(u, v)`-path theorem with exceptional vertices: in a finite 2-connected
graph, if `E` is a set of exceptional vertices avoiding `u` and `v`, at least one vertex lies
outside `{u, v} ∪ E`, and every vertex outside `{u, v} ∪ E` has degree at least `D`, then there
exists a `(u, v)`-path of length at least `D - (E.card - 1)`. -/
theorem IsVertexConnected.exists_isPath_length_ge_of_exceptional
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v)
    {E : Finset V} (huE : u ∉ E) (hvE : v ∉ E)
    (hne : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∉ E)
    {D : ℕ} (hdeg : ∀ z : V, z ≠ u → z ≠ v → z ∉ E → D ≤ G.degree z) :
    ∃ p : G.Walk u v, p.IsPath ∧ D - (E.card - 1) ≤ p.length :=
  exists_isPath_length_ge_of_exceptional_aux (Fintype.card V) rfl hG huv huE hvE hne hdeg

/-- Dirac's `(u, v)`-path theorem in a finite 2-connected graph: if every vertex distinct from
`u` and `v` has degree at least `D`, then there exists a `(u, v)`-path of length at least `D`. -/
theorem IsVertexConnected.exists_isPath_length_ge_of_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsVertexConnected 2) {u v : V} (huv : u ≠ v)
    {D : ℕ} (hdeg : ∀ z : V, z ≠ u → z ≠ v → D ≤ G.degree z) :
    ∃ p : G.Walk u v, p.IsPath ∧ D ≤ p.length := by
  classical
  have hcard : 3 ≤ Fintype.card V := by
    have := hG.add_one_le_natCard (n := 2)
    rw [Nat.card_eq_fintype_card] at this
    omega
  have hne : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∉ (∅ : Finset V) := by
    have hlt : ({u, v} : Finset V).card < Fintype.card V := by
      have := Finset.card_le_two (a := u) (b := v)
      omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2, Finset.notMem_empty z⟩
  have hres := hG.exists_isPath_length_ge_of_exceptional huv (E := ∅)
    (Finset.notMem_empty u) (Finset.notMem_empty v) hne (fun z hzu hzv _ ↦ hdeg z hzu hzv)
  simpa using hres

end SimpleGraph
