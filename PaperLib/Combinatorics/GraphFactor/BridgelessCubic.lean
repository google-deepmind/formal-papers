module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor
public import PaperLib.Combinatorics.GraphFactor.Petersen
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Petersen's 1-Factor Theorem for Bridgeless Cubic Graphs

This module proves Petersen's classical 1891 1-factor theorem: every finite bridgeless $3$-regular
(cubic) simple graph admits a perfect matching (`1`-factor), and the complementary spanning
subgraph obtained by deleting a `1`-factor is a `2`-factor.

## Main declarations

- `SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_three`: Petersen's 1891 1-factor
  theorem — every finite bridgeless `3`-regular simple graph admits a `Subgraph` perfect matching,
  proved via Tutte's theorem (`SimpleGraph.tutte`) and odd-component cut-edge parity.
- `SimpleGraph.exists_isOneFactor_of_isRegularOfDegree_three`: every finite bridgeless `3`-regular
  simple graph admits a `(1, 1)`-parity factor (`SimpleGraph.HasGFParityFactor`).
- `SimpleGraph.isGFParityFactor_two_deleteEdges_of_isOneFactor_of_isRegularOfDegree_three`,
  `SimpleGraph.exists_twoFactor_of_isOneFactor_of_isRegularOfDegree_three`,
  `SimpleGraph.exists_oneFactor_and_twoFactor_of_isRegularOfDegree_three`: deleting a `1`-factor
  from a `3`-regular simple graph leaves a `(2, 2)`-parity factor (`2`-factor) whose supremum
  with the `1`-factor recovers the ambient graph.
- `SimpleGraph.not_isBridge_top_fin_four`,
  `SimpleGraph.exists_isPerfectMatching_top_fin_four`,
  `SimpleGraph.hasGFParityFactor_one_top_fin_four`: concrete positive witnesses on `K₄`.
- `SimpleGraph.not_hasGFParityFactor_one_sylvesterCubicGraph`,
  `SimpleGraph.not_exists_isPerfectMatching_sylvesterCubicGraph`,
  `SimpleGraph.exists_isBridge_sylvesterCubicGraph`: concrete sharpness witnesses on Sylvester's
  `16`-vertex `3`-regular bridged graph `SimpleGraph.sylvesterCubicGraph`.

## References

* Mateja Grašič, Christopher Mouron, Aljoša Šubašić, Andrej Taranenko, Tanja Vojković, *Span
  capacities of graphs*, arXiv:2605.16852 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CutEdgeHelpers

variable {V : Type*}

private lemma even_card_of_forall_ncard_eq_three [Fintype V] {G : SimpleGraph V}
    (hnc : ∀ v : V, (G.neighborSet v).ncard = 3) : Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    have h3 : ∀ v : V, G.degree v = 3 := fun v ↦ (G.ncard_neighborSet v).symm.trans (hnc v)
    simp [h3, Finset.sum_const]
  rw [hdeg] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

private noncomputable def compVerts [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) : Finset V := by
  classical exact K.supp.toFinset.image Subtype.val

private lemma mem_compVerts_iff [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {v : V} :
    v ∈ compVerts G S K ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, ⟨v, h⟩ ∈ K.supp := by
  classical
  unfold compVerts
  simp only [Finset.mem_image, Set.mem_toFinset]
  exact ⟨fun ⟨⟨u, hu⟩, hmem, hu_eq⟩ ↦ ⟨hu_eq ▸ hu, hu_eq ▸ hmem⟩,
    fun ⟨hv, hmem⟩ ↦ ⟨⟨v, hv⟩, hmem, rfl⟩⟩

private lemma notMem_of_mem_compVerts [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {v : V}
    (hv : v ∈ compVerts G S K) : v ∉ S :=
  (mem_compVerts_iff.mp hv).1.2

private lemma card_compVerts_eq_ncard_supp [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    (compVerts G S K).card = K.supp.ncard := by
  classical
  unfold compVerts
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']

private lemma disjoint_compVerts [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {K₁ K₂ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hne : K₁ ≠ K₂) : Disjoint (compVerts G S K₁) (compVerts G S K₂) := by
  refine Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ ?_
  obtain ⟨_, h₁⟩ := mem_compVerts_iff.mp hv₁
  obtain ⟨_, h₂⟩ := mem_compVerts_iff.mp hv₂
  exact hne (ConnectedComponent.eq_of_common_vertex h₁ h₂)

private lemma mem_compVerts_of_adj [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {u w : V}
    (hu : u ∈ compVerts G S K) (hadj : G.Adj u w) (hw : w ∉ S) : w ∈ compVerts G S K := by
  obtain ⟨huV, huK⟩ := mem_compVerts_iff.mp hu
  have hwV : w ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨Set.mem_univ w, hw⟩
  refine mem_compVerts_iff.mpr ⟨hwV, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at huK ⊢
  have hcoe : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Adj ⟨u, huV⟩ ⟨w, hwV⟩ := by
    change ((⊤ : G.Subgraph).deleteVerts (S : Set V)).Adj u w
    rw [Subgraph.deleteVerts_adj]
    exact ⟨Set.mem_univ _, huV.2, Set.mem_univ _, hw, hadj⟩
  exact (ConnectedComponent.sound hcoe.reachable).symm.trans huK

private noncomputable def cutEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∈ S, e = s(u, w)

private lemma mem_cutEdges_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U S : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G U S ↔ e ∈ G.edgeSet ∧ ∃ u ∈ U, ∃ w ∈ S, e = s(u, w) := by
  unfold cutEdges
  simp only [Finset.mem_filter, mem_edgeFinset]

private lemma card_cutEdges_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U S : Finset V} (hdisj : Disjoint U S) :
    (cutEdges G U S).card = ∑ u ∈ U, (G.neighborFinset u ∩ S).card := by
  let D : Finset (V × V) := (U ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
  have hD_sum : D.card = ∑ u ∈ U, (G.neighborFinset u ∩ S).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext w
    simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  rw [← hD_sum]
  refine (Finset.card_bij (s := D) (t := cutEdges G U S) (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨hpUS, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hpUS
    exact mem_cutEdges_iff.mpr ⟨G.mem_edgeSet.mpr hadj, p.1, hu, p.2, hw, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hu₁, hw₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
    obtain ⟨hu₂, hw₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (Finset.disjoint_left.mp hdisj hu₁ (h1 ▸ hw₂)).elim
  · intro e he
    obtain ⟨heG, u, hu, w, hw, rfl⟩ := mem_cutEdges_iff.mp he
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩, heG⟩, rfl⟩

private lemma even_sum_inter_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    Even (∑ u ∈ A, (G.neighborFinset u ∩ A).card) := by
  let H : SimpleGraph (A : Set V) := G.induce (A : Set V)
  have hdeg : ∀ u : (A : Set V), H.degree u = (G.neighborFinset u.val ∩ A).card := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have himg : (H.neighborFinset u).image Subtype.val = G.neighborFinset u.val ∩ A := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_inter, Subtype.exists]
      exact ⟨fun ⟨w', hw'A, hadj, hw_eq⟩ ↦ ⟨hw_eq ▸ hadj, hw_eq ▸ hw'A⟩,
        fun ⟨hadj, hwA⟩ ↦ ⟨w, hwA, hadj, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum : (∑ u ∈ A, (G.neighborFinset u ∩ A).card) = ∑ u : (A : Set V), H.degree u := by
    rw [← Finset.sum_coe_sort A fun u ↦ (G.neighborFinset u ∩ A).card]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun u ↦ (hdeg u).symm
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma three_mul_card_compVerts_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnc : ∀ v : V, (G.neighborSet v).ncard = 3) (S : Finset V)
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    3 * (compVerts G S K).card =
      (∑ u ∈ compVerts G S K, (G.neighborFinset u ∩ compVerts G S K).card) +
        (cutEdges G (compVerts G S K) S).card := by
  have hdisjUS : Disjoint (compVerts G S K) S :=
    Finset.disjoint_left.mpr fun _ hv ↦ notMem_of_mem_compVerts hv
  rw [card_cutEdges_eq_sum G hdisjUS, ← Finset.sum_add_distrib]
  have h3 : ∀ v : V, G.degree v = 3 := fun v ↦ (G.ncard_neighborSet v).symm.trans (hnc v)
  have hdeg_sum : 3 * (compVerts G S K).card = ∑ u ∈ compVerts G S K, G.degree u := by
    simp [h3, Finset.sum_const, Nat.mul_comm]
  rw [hdeg_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hdisj :
      Disjoint (G.neighborFinset u ∩ compVerts G S K) (G.neighborFinset u ∩ S) :=
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      notMem_of_mem_compVerts (Finset.mem_inter.mp hw₁).2 (Finset.mem_inter.mp hw₂).2
  have hunion :
      (G.neighborFinset u ∩ compVerts G S K) ∪ (G.neighborFinset u ∩ S) =
        G.neighborFinset u := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
    by_cases hw : w ∈ S
    · exact Or.inr ⟨hadj, hw⟩
    · exact Or.inl ⟨hadj, mem_compVerts_of_adj hu hadj hw⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]

private lemma mem_edges_of_cutEdges_eq_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    {e₀ : Sym2 V} (hcut : cutEdges G (compVerts G S K) S = {e₀}) :
    ∀ {a b : V} (p : G.Walk a b), a ∈ compVerts G S K → b ∉ compVerts G S K → e₀ ∈ p.edges := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact (hb ha).elim
  | @cons a c b hadj q ih =>
    intro ha hb
    rw [Walk.edges_cons, List.mem_cons]
    by_cases hc : c ∈ compVerts G S K
    · exact Or.inr (ih hc hb)
    · have hcS : c ∈ S := by
        by_contra hcS
        exact hc (mem_compVerts_of_adj ha hadj hcS)
      have hmem : s(a, c) ∈ cutEdges G (compVerts G S K) S :=
        mem_cutEdges_iff.mpr ⟨G.mem_edgeSet.mpr hadj, a, ha, c, hcS, rfl⟩
      rw [hcut, Finset.mem_singleton] at hmem
      exact Or.inl hmem.symm

private lemma three_le_card_cutEdges_of_odd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hnc : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (S : Finset V)
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hodd : Odd K.supp.ncard) :
    3 ≤ (cutEdges G (compVerts G S K) S).card := by
  have hcard_odd : Odd (compVerts G S K).card := by
    rwa [card_compVerts_eq_ncard_supp]
  have hid := three_mul_card_compVerts_eq hnc S K
  obtain ⟨m, hm⟩ := even_sum_inter_card G (compVerts G S K)
  obtain ⟨t, ht⟩ := hcard_odd
  have hcut_odd : Odd (cutEdges G (compVerts G S K) S).card :=
    ⟨3 * t + 1 - m, by omega⟩
  obtain ⟨r, hr⟩ := hcut_odd
  have hne1 : (cutEdges G (compVerts G S K) S).card ≠ 1 := by
    intro h1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have he₀_mem : e₀ ∈ cutEdges G (compVerts G S K) S := he₀ ▸ Finset.mem_singleton_self e₀
    obtain ⟨he₀G, u₀, hu₀, w₀, hw₀, rfl⟩ := mem_cutEdges_iff.mp he₀_mem
    have hbridge : G.IsBridge s(u₀, w₀) :=
      isBridge_iff_forall_walk_mem_edges.mpr fun p ↦
        mem_edges_of_cutEdges_eq_singleton he₀ p hu₀
          fun hw₀U ↦ notMem_of_mem_compVerts hw₀U hw₀
    exact hbr s(u₀, w₀) he₀G hbridge
  omega

private lemma card_oddComponents_le_card_of_forall_ncard_eq_three [Finite V]
    {G : SimpleGraph V} (hnc : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (S : Finset V) :
    ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard ≤ S.card := by
  cases nonempty_fintype V
  classical
  let HS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let O : Finset HS.ConnectedComponent := HS.oddComponents.toFinset
  have hO_card : O.card = HS.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  rw [← hO_card]
  have h3O : 3 * O.card ≤ ∑ K ∈ O, (cutEdges G (compVerts G S K) S).card := by
    calc
      3 * O.card = ∑ _K ∈ O, 3 := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ K ∈ O, (cutEdges G (compVerts G S K) S).card :=
        Finset.sum_le_sum fun K hK ↦
          three_le_card_cutEdges_of_odd hnc hbr S (Set.mem_toFinset.mp hK)
  have hsum_eq :
      (∑ K ∈ O, (cutEdges G (compVerts G S K) S).card) =
        ∑ u ∈ O.biUnion (compVerts G S), (G.neighborFinset u ∩ S).card := by
    have hterm :
        ∀ K ∈ O, (cutEdges G (compVerts G S K) S).card =
          ∑ u ∈ compVerts G S K, (G.neighborFinset u ∩ S).card := fun K _ ↦
      card_cutEdges_eq_sum G
        (Finset.disjoint_left.mpr fun _ hv ↦ notMem_of_mem_compVerts hv)
    rw [Finset.sum_congr rfl hterm,
      ← Finset.sum_biUnion (fun K₁ _ K₂ _ hne ↦ disjoint_compVerts hne)]
  have hsub_compl : O.biUnion (compVerts G S) ⊆ Sᶜ := by
    intro u hu
    obtain ⟨K, -, huK⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_compl.mpr (notMem_of_mem_compVerts huK)
  have hcard_boole : ∀ u : V, (G.neighborFinset u ∩ S).card = ∑ v ∈ S, if G.Adj u v then 1 else 0 :=
    fun u ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  have h3 : ∀ v : V, G.degree v = 3 := fun v ↦ (G.ncard_neighborSet v).symm.trans (hnc v)
  have hsum_le :
      (∑ u ∈ O.biUnion (compVerts G S), (G.neighborFinset u ∩ S).card) ≤ 3 * S.card := by
    calc
      (∑ u ∈ O.biUnion (compVerts G S), (G.neighborFinset u ∩ S).card)
          ≤ ∑ u ∈ Sᶜ, (G.neighborFinset u ∩ S).card :=
        Finset.sum_le_sum_of_subset hsub_compl
      _ = ∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card := by
        simp_rw [hcard_boole]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext u
        simp [Finset.mem_inter, mem_neighborFinset, G.adj_comm, and_comm]
      _ ≤ ∑ v ∈ S, G.degree v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
      _ = 3 * S.card := by simp [h3, Finset.sum_const, Nat.mul_comm]
  omega

end CutEdgeHelpers

section PetersenBridgelessCubic

variable {V : Type*}

/-- **Petersen's 1891 1-Factor Theorem**: every finite bridgeless `3`-regular (cubic) simple graph
admits a perfect matching. -/
theorem exists_isPerfectMatching_of_isRegularOfDegree_three [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have hnc : ∀ v : V, (G.neighborSet v).ncard = 3 :=
    fun v ↦ (G.ncard_neighborSet v).trans (hreg v)
  cases nonempty_fintype V
  have _ := even_card_of_forall_ncard_eq_three hnc
  classical
  rw [SimpleGraph.tutte]
  intro S hviol
  have hle := card_oddComponents_le_card_of_forall_ncard_eq_three hnc hbr S.toFinset
  rw [Set.coe_toFinset] at hle
  simp only [IsTutteViolator, Set.ncard_eq_toFinset_card'] at hle hviol
  exact Nat.not_lt_of_ge hle hviol

/-- **Petersen's 1891 1-Factor Theorem** (parity-factor formulation): every finite bridgeless
`3`-regular simple graph admits a `(1, 1)`-parity factor. -/
theorem exists_isOneFactor_of_isRegularOfDegree_three [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    G.HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) :=
  hasGFParityFactor_const_one_one_iff_exists_isPerfectMatching.mpr
    (exists_isPerfectMatching_of_isRegularOfDegree_three hreg hbr)

/-- Deleting the edges of a `(1, 1)`-parity factor `F₁` from a `3`-regular simple graph `G`
produces a `(2, 2)`-parity factor `G.deleteEdges F₁.edgeSet` whose supremum with `F₁` is `G`. -/
theorem isGFParityFactor_two_deleteEdges_of_isOneFactor_of_isRegularOfDegree_three
    {G F₁ : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hF₁ : F₁.IsGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) G) :
    (G.deleteEdges F₁.edgeSet).IsGFParityFactor (fun _ ↦ 2) (fun _ ↦ 2) G ∧
      F₁ ⊔ G.deleteEdges F₁.edgeSet = G := by
  classical
  let F₂ := G.deleteEdges F₁.edgeSet
  refine ⟨⟨G.deleteEdges_le F₁.edgeSet, fun v ↦ ?_⟩, ?_⟩
  · have hG_fin : (G.neighborSet v).Finite := (G.neighborSet v).toFinite
    have hF₁_fin : (F₁.neighborSet v).Finite := hG_fin.subset (neighborSet_mono hF₁.le v)
    have hF₂_fin : (F₂.neighborSet v).Finite :=
      hG_fin.subset (neighborSet_mono (G.deleteEdges_le F₁.edgeSet) v)
    have hdisj : Disjoint (F₁.neighborSet v) (F₂.neighborSet v) :=
      Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ (deleteEdges_adj.mp hw₂).2 hw₁
    have hunion : F₁.neighborSet v ∪ F₂.neighborSet v = G.neighborSet v := by
      ext w
      simp only [F₂, Set.mem_union, mem_neighborSet, deleteEdges_adj]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ hF₁.le h1) And.left,
        fun h ↦ if h1 : F₁.Adj v w then Or.inl h1 else Or.inr ⟨h, h1⟩⟩
    have hsum : (G.neighborSet v).ncard =
        (F₁.neighborSet v).ncard + (F₂.neighborSet v).ncard := by
      rw [← hunion, Set.ncard_union_eq hdisj hF₁_fin hF₂_fin]
    have hG3 : (G.neighborSet v).ncard = 3 := (G.ncard_neighborSet v).trans (hreg v)
    have hF₁1 : (F₁.neighborSet v).ncard = 1 :=
      le_antisymm (hF₁.ncard_neighborSet_le v) (hF₁.le_ncard_neighborSet v)
    have hF₂2 : (F₂.neighborSet v).ncard = 2 := by omega
    rw [hF₂2]
    exact ⟨le_rfl, le_rfl, Nat.ModEq.refl _, Nat.ModEq.refl _⟩
  · ext u v
    simp only [sup_adj, deleteEdges_adj]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ hF₁.le h1) And.left,
      fun h ↦ if h1 : F₁.Adj u v then Or.inl h1 else Or.inr ⟨h, h1⟩⟩

/-- Given a `3`-regular simple graph `G` and a `(1, 1)`-parity factor `F₁`, there exists a
`(2, 2)`-parity factor `F₂` of `G` with `F₁ ⊔ F₂ = G`. -/
theorem exists_twoFactor_of_isOneFactor_of_isRegularOfDegree_three
    {G F₁ : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hF₁ : F₁.IsGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) G) :
    ∃ F₂ : SimpleGraph V,
      F₂.IsGFParityFactor (fun _ ↦ 2) (fun _ ↦ 2) G ∧ F₁ ⊔ F₂ = G :=
  ⟨G.deleteEdges F₁.edgeSet,
    isGFParityFactor_two_deleteEdges_of_isOneFactor_of_isRegularOfDegree_three hreg hF₁⟩

/-- Every finite bridgeless `3`-regular simple graph decomposes as the edge-disjoint union of a
`(1, 1)`-parity factor (`1`-factor) and a `(2, 2)`-parity factor (`2`-factor). -/
theorem exists_oneFactor_and_twoFactor_of_isRegularOfDegree_three [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ F₁ F₂ : SimpleGraph V,
      F₁.IsGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) G ∧
      F₂.IsGFParityFactor (fun _ ↦ 2) (fun _ ↦ 2) G ∧
      F₁ ⊔ F₂ = G := by
  obtain ⟨F₁, hF₁⟩ := exists_isOneFactor_of_isRegularOfDegree_three hreg hbr
  obtain ⟨F₂, hF₂, hsup⟩ := exists_twoFactor_of_isOneFactor_of_isRegularOfDegree_three hreg hF₁
  exact ⟨F₁, F₂, hF₁, hF₂, hsup⟩

end PetersenBridgelessCubic

section Witnesses

/-- The complete graph `K₄` on `Fin 4` has no bridge edges. -/
theorem not_isBridge_top_fin_four :
    ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e := by
  intro e _
  induction e using Sym2.ind with | _ u v =>
  rw [isBridge_iff, not_not]
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
    fin_cases u <;> fin_cases v <;> decide
  have hadj₁ : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj u w := by
    rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hwu.symm, ?_⟩
    rintro (⟨_, hwv_eq⟩ | ⟨_, hwu_eq⟩)
    · exact hwv hwv_eq
    · exact hwu hwu_eq
  have hadj₂ : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj w v := by
    rw [deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hwv, ?_⟩
    rintro (⟨hwu_eq, _⟩ | ⟨hwv_eq, _⟩)
    · exact hwu hwu_eq
    · exact hwv hwv_eq
  exact hadj₁.reachable.trans hadj₂.reachable

/-- Positive witness: `K₄` is `3`-regular and bridgeless, hence admits a perfect matching. -/
theorem exists_isPerfectMatching_top_fin_four :
    ∃ M : (⊤ : SimpleGraph (Fin 4)).Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_of_isRegularOfDegree_three IsRegularOfDegree.top
    not_isBridge_top_fin_four

/-- Positive witness: `K₄` is `3`-regular and bridgeless, hence admits a `(1, 1)`-parity factor. -/
theorem hasGFParityFactor_one_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) :=
  exists_isOneFactor_of_isRegularOfDegree_three IsRegularOfDegree.top not_isBridge_top_fin_four

/-- Sharpness witness: Sylvester's `16`-vertex `3`-regular graph `SimpleGraph.sylvesterCubicGraph`
admits no `(1, 1)`-parity factor, since deleting a `1`-factor would leave a `2`-factor. -/
theorem not_hasGFParityFactor_one_sylvesterCubicGraph :
    ¬ sylvesterCubicGraph.HasGFParityFactor (fun _ ↦ 1) (fun _ ↦ 1) := by
  rintro ⟨F₁, hF₁⟩
  obtain ⟨F₂, hF₂, -⟩ := exists_twoFactor_of_isOneFactor_of_isRegularOfDegree_three
    isRegularOfDegree_sylvesterCubicGraph hF₁
  refine not_exists_isKFactor_two_sylvesterCubicGraph ⟨F₂, hF₂.le, fun v ↦ ?_⟩
  have hfin : (F₂.neighborSet v).Finite :=
    (sylvesterCubicGraph.neighborSet v).toFinite.subset (neighborSet_mono hF₂.le v)
  have hnc : (F₂.neighborSet v).ncard = 2 :=
    le_antisymm (hF₂.ncard_neighborSet_le v) (hF₂.le_ncard_neighborSet v)
  rw [← hfin.cast_ncard_eq, hnc]

/-- Sharpness witness: `SimpleGraph.sylvesterCubicGraph` admits no perfect matching. -/
theorem not_exists_isPerfectMatching_sylvesterCubicGraph :
    ¬ ∃ M : sylvesterCubicGraph.Subgraph, M.IsPerfectMatching :=
  mt hasGFParityFactor_const_one_one_iff_exists_isPerfectMatching.mpr
    not_hasGFParityFactor_one_sylvesterCubicGraph

/-- Sharpness witness: because `SimpleGraph.sylvesterCubicGraph` is `3`-regular yet admits no
perfect matching, Petersen's theorem certifies that it contains at least one bridge edge. -/
theorem exists_isBridge_sylvesterCubicGraph :
    ∃ e ∈ sylvesterCubicGraph.edgeSet, sylvesterCubicGraph.IsBridge e := by
  by_contra hno
  push Not at hno
  exact not_exists_isPerfectMatching_sylvesterCubicGraph
    (exists_isPerfectMatching_of_isRegularOfDegree_three isRegularOfDegree_sylvesterCubicGraph hno)

end Witnesses

end SimpleGraph
