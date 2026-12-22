module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Linked.Basic

/-!
# Mader's Connectivity Reduction and Contractible Fragments

This module establishes Mader's highly connected subgraph theorem and a contractible-edge
fragment lemma for $2k$-vertex-connected graphs:

1. **Mader's highly connected subgraph theorem**
   (`SimpleGraph.exists_induce_isVertexConnected_of_card_edgeFinset_gt`,
   `SimpleGraph.exists_induce_isVertexConnected_of_card_edgeFinset_gt_mul`): for $\kappa \ge 1$ and
   $c \ge 2\kappa$, every finite simple graph with $|V| > c$ and $|E(G)| > c(|V| - \kappa)$ (or
   $|E(G)| > c|V|$ with $V \ne \emptyset$) contains a nonempty $\kappa$-vertex-connected induced
   subgraph $J = G[S]$ with $|S| > c$, $\delta(J) > c$, and $|E(J)| > c(|S| - \kappa)$.
2. **Contractible edge in a minimal $2k$-fragment**
   (`SimpleGraph.exists_adj_isVertexConnected_contractEdge`): every finite $2k$-vertex-connected
   graph with $\delta(G) \ge 4k + 1$ and terminal set $X$ of size $|X| \le 2k$ is
   either $(2k+1)$-vertex-connected or admits a $2k$-separation $(A, B)$ minimizing
   $|B \setminus A|$ in which every edge $xy$ inside $B \setminus A$ contracts to a
   $2k$-vertex-connected graph and some edge $uv$ inside $(B \setminus A) \setminus X$ exists.

## Main declarations

* `SimpleGraph.exists_separation_of_not_isVertexConnected`,
  `SimpleGraph.card_edgeFinset_erase_ge`,
  `SimpleGraph.exists_induce_isVertexConnected_of_card_edgeFinset_gt`,
  `SimpleGraph.exists_induce_isVertexConnected_of_card_edgeFinset_gt_mul`,
  `SimpleGraph.card_inter_ge_of_separation`,
  `SimpleGraph.exists_adj_isVertexConnected_contractEdge`.

## References

* Wanting Sun, Guanghui Wang, Pingchuan Yang, *Subdivision-free graphs with the maximum spectral
  radius*, arXiv:2507.04257 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section MaderConnectivity

variable {V W : Type*}

private lemma card_edgeFinset_induce_univ [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.induce (Finset.univ : Finset V)).edgeFinset = #G.edgeFinset := by
  classical
  have he : G.induce (Finset.univ : Finset V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; rfl }
  exact he.card_edgeFinset_eq

/-- If a finite graph on at least `κ + 1` vertices is not `κ`-vertex-connected, it admits a
separation `(A, B)` with `A ∪ B = univ`, `#(A ∩ B) < κ`, both sides `A \ B` and `B \ A`
nonempty, and no edges between `A \ B` and `B \ A`. -/
theorem exists_separation_of_not_isVertexConnected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {κ : ℕ} (hV : κ + 1 ≤ Fintype.card V)
    (hnot : ¬ G.IsVertexConnected κ) :
    ∃ A B : Finset V, A ∪ B = Finset.univ ∧ #(A ∩ B) < κ ∧
      (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b := by
  classical
  have hV_enc : (κ : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hV
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT_enc, hnot_pre⟩ := hnot hV_enc
  have hT_fin : T.Finite := Set.toFinite T
  let Tf : Finset V := hT_fin.toFinset
  have hTf_coe : (Tf : Set V) = T := hT_fin.coe_toFinset
  have hTf_card : #Tf < κ := by
    rw [← hTf_coe, Set.encard_coe_eq_coe_finsetCard] at hT_enc
    exact_mod_cast hT_enc
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnot_pre
  let A₀ : Finset V := Finset.univ.filter fun z ↦
    ∃ hz : z ∉ T, (G.induce Tᶜ).Reachable ⟨x, hx⟩ ⟨z, hz⟩
  let B₀ : Finset V := (Finset.univ \ Tf) \ A₀
  have hxA : x ∈ A₀ := mem_filter.mpr ⟨mem_univ _, hx, .refl _⟩
  have hyB : y ∈ B₀ := by
    rw [mem_sdiff, mem_sdiff]
    refine ⟨⟨mem_univ _, fun h ↦ hy (hTf_coe ▸ mem_coe.mpr h)⟩, fun hmem ↦ ?_⟩
    obtain ⟨_, _, hreach⟩ := mem_filter.mp hmem
    exact hxy hreach
  let A : Finset V := A₀ ∪ Tf
  let B : Finset V := B₀ ∪ Tf
  have hAT_disj : Disjoint A₀ Tf := by
    rw [Finset.disjoint_left]
    intro z hzA hzT
    obtain ⟨_, hz, _⟩ := mem_filter.mp hzA
    exact hz (hTf_coe ▸ hzT)
  have hBT_disj : Disjoint B₀ Tf := by
    rw [Finset.disjoint_left]
    intro z hzB hzT
    exact ((mem_sdiff.mp (mem_sdiff.mp hzB).1).2) hzT
  have hAB₀_disj : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (mem_sdiff.mp hzB).2 hzA
  have hAB_union : A ∪ B = Finset.univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true, A, B, B₀]
    by_cases hzT : z ∈ Tf
    · exact Or.inl (Or.inr hzT)
    · by_cases hzA : z ∈ A₀
      · exact Or.inl (Or.inl hzA)
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzT⟩, hzA⟩))
  have hAB_inter : A ∩ B = Tf := by
    ext z
    simp only [mem_inter, mem_union, A, B]
    constructor
    · rintro ⟨hzA | hzT, hzB | hzT'⟩
      · exact False.elim (Finset.disjoint_left.mp hAB₀_disj hzA hzB)
      · exact hzT'
      · exact hzT
      · exact hzT
    · intro hzT
      exact ⟨Or.inr hzT, Or.inr hzT⟩
  have hA_sdiff : A \ B = A₀ := by
    ext z
    simp only [mem_sdiff, mem_union, A, B]
    constructor
    · rintro ⟨hzA | hzT, hnotB⟩
      · exact hzA
      · exact False.elim (hnotB (Or.inr hzT))
    · intro hzA
      refine ⟨Or.inl hzA, fun hzB ↦ ?_⟩
      rcases hzB with hzB | hzT
      · exact Finset.disjoint_left.mp hAB₀_disj hzA hzB
      · exact Finset.disjoint_left.mp hAT_disj hzA hzT
  have hB_sdiff : B \ A = B₀ := by
    ext z
    simp only [mem_sdiff, mem_union, A, B]
    constructor
    · rintro ⟨hzB | hzT, hnotA⟩
      · exact hzB
      · exact False.elim (hnotA (Or.inr hzT))
    · intro hzB
      refine ⟨Or.inl hzB, fun hzA ↦ ?_⟩
      rcases hzA with hzA | hzT
      · exact Finset.disjoint_left.mp hAB₀_disj hzA hzB
      · exact Finset.disjoint_left.mp hBT_disj hzB hzT
  refine ⟨A, B, hAB_union, by rwa [hAB_inter], ⟨x, by rwa [hA_sdiff]⟩, ⟨y, by rwa [hB_sdiff]⟩,
    fun a ha b hb hadj ↦ ?_⟩
  rw [hA_sdiff] at ha
  rw [hB_sdiff] at hb
  obtain ⟨_, haT, ha_reach⟩ := mem_filter.mp ha
  have hbT : b ∉ T := by
    rw [← hTf_coe]
    exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2
  have hreach_b : (G.induce Tᶜ).Reachable ⟨x, hx⟩ ⟨b, hbT⟩ :=
    ha_reach.trans (Adj.reachable (show (G.induce Tᶜ).Adj ⟨a, haT⟩ ⟨b, hbT⟩ from hadj))
  exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _, hbT, hreach_b⟩)

private lemma card_edgeFinset_induce_le_sum_of_separation [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hunion : A ∪ B = Finset.univ) (hnoedge : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    #G.edgeFinset ≤ #(G.induce (A : Set V)).edgeFinset + #(G.induce (B : Set V)).edgeFinset := by
  classical
  have hinjA : Function.Injective fun e : Sym2 (A : Set V) ↦ Sym2.map Subtype.val e :=
    Sym2.map.injective Subtype.val_injective
  have hinjB : Function.Injective fun e : Sym2 (B : Set V) ↦ Sym2.map Subtype.val e :=
    Sym2.map.injective Subtype.val_injective
  let EA : Finset (Sym2 V) := (G.induce (A : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let EB : Finset (Sym2 V) := (G.induce (B : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hcov : G.edgeFinset ⊆ EA ∪ EB := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | mk u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hu : u ∈ A ∨ u ∈ B := mem_union.mp (hunion ▸ mem_univ u)
      have hv : v ∈ A ∨ v ∈ B := mem_union.mp (hunion ▸ mem_univ v)
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · refine mem_union_right _ (mem_image.mpr ⟨s(⟨u, huB⟩, ⟨v, hvB⟩), ?_, rfl⟩)
        exact mem_edgeFinset.mpr ((G.induce (B : Set V)).mem_edgeSet.mpr huv)
      · have hvA : v ∈ A \ B := mem_sdiff.mpr ⟨hv.resolve_right hvB, hvB⟩
        by_cases huA : u ∈ A
        · refine mem_union_left _
            (mem_image.mpr ⟨s(⟨u, huA⟩, ⟨v, (mem_sdiff.mp hvA).1⟩), ?_, rfl⟩)
          exact mem_edgeFinset.mpr ((G.induce (A : Set V)).mem_edgeSet.mpr huv)
        · exact False.elim (hnoedge v hvA u (mem_sdiff.mpr ⟨huB, huA⟩) huv.symm)
      · have huA : u ∈ A \ B := mem_sdiff.mpr ⟨hu.resolve_right huB, huB⟩
        by_cases hvA : v ∈ A
        · refine mem_union_left _
            (mem_image.mpr ⟨s(⟨u, (mem_sdiff.mp huA).1⟩, ⟨v, hvA⟩), ?_, rfl⟩)
          exact mem_edgeFinset.mpr ((G.induce (A : Set V)).mem_edgeSet.mpr huv)
        · exact False.elim (hnoedge u huA v (mem_sdiff.mpr ⟨hvB, hvA⟩) huv)
      · have huA : u ∈ A := hu.resolve_right huB
        have hvA : v ∈ A := hv.resolve_right hvB
        refine mem_union_left _ (mem_image.mpr ⟨s(⟨u, huA⟩, ⟨v, hvA⟩), ?_, rfl⟩)
        exact mem_edgeFinset.mpr ((G.induce (A : Set V)).mem_edgeSet.mpr huv)
  calc #G.edgeFinset
      ≤ #(EA ∪ EB) := card_le_card hcov
    _ ≤ #EA + #EB := card_union_le EA EB
    _ = #(G.induce (A : Set V)).edgeFinset + #(G.induce (B : Set V)).edgeFinset := by
      rw [card_image_of_injective _ hinjA, card_image_of_injective _ hinjB]

private lemma card_edgeFinset_induce_le_sum_of_separation_subset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S A B : Finset V}
    (hunion : A ∪ B = S) (hnoedge : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    #(G.induce (S : Set V)).edgeFinset ≤
      #(G.induce (A : Set V)).edgeFinset + #(G.induce (B : Set V)).edgeFinset := by
  classical
  have hAS : A ⊆ S := hunion ▸ subset_union_left
  have hBS : B ⊆ S := hunion ▸ subset_union_right
  let A' : Finset (S : Set V) := Finset.univ.filter fun x ↦ x.val ∈ A
  let B' : Finset (S : Set V) := Finset.univ.filter fun x ↦ x.val ∈ B
  have hunion' : A' ∪ B' = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, A', B']
    have : x ∈ A ∪ B := hunion ▸ hx
    exact mem_union.mp this
  have hnoedge' : ∀ a ∈ A' \ B', ∀ b ∈ B' \ A', ¬ (G.induce (S : Set V)).Adj a b := by
    rintro ⟨a, haS⟩ ha ⟨b, hbS⟩ hb hadj
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, A', B'] at ha hb
    exact hnoedge a (mem_sdiff.mpr ha) b (mem_sdiff.mpr hb) hadj
  have hmain := card_edgeFinset_induce_le_sum_of_separation (G.induce (S : Set V)) hunion' hnoedge'
  have isoA : (G.induce (S : Set V)).induce (A' : Set (S : Set V)) ≃g G.induce (A : Set V) :=
    { toFun := fun x ↦ ⟨x.val.val, by
        have hx := x.property
        simp only [SetLike.coe_sort_coe, SetLike.mem_coe, mem_filter, mem_univ, true_and,
          A'] at hx
        exact hx⟩
      invFun := fun x ↦ ⟨⟨x.val, hAS x.property⟩, by
        simp only [SetLike.coe_sort_coe, SetLike.mem_coe, mem_filter, mem_univ, true_and, A']
        exact x.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by intro _ _; rfl }
  have isoB : (G.induce (S : Set V)).induce (B' : Set (S : Set V)) ≃g G.induce (B : Set V) :=
    { toFun := fun x ↦ ⟨x.val.val, by
        have hx := x.property
        simp only [SetLike.coe_sort_coe, SetLike.mem_coe, mem_filter, mem_univ, true_and,
          B'] at hx
        exact hx⟩
      invFun := fun x ↦ ⟨⟨x.val, hBS x.property⟩, by
        simp only [SetLike.coe_sort_coe, SetLike.mem_coe, mem_filter, mem_univ, true_and, B']
        exact x.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by intro _ _; rfl }
  rw [isoA.card_edgeFinset_eq, isoB.card_edgeFinset_eq] at hmain
  exact hmain

/-- Deleting a vertex `v` removes at most `G.degree v` edges. -/
theorem card_edgeFinset_erase_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #G.edgeFinset - G.degree v ≤
      #(G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset := by
  classical
  let E_inc : Finset (Sym2 V) := (G.neighborFinset v).image fun w ↦ s(v, w)
  have hE_inc_card : #E_inc = G.degree v := by
    rw [card_image_of_injective _ (fun w₁ w₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hvw₂, hvw₁⟩
      · exact hw
      · exact hvw₁.trans hvw₂), card_neighborFinset_eq_degree]
  let E_rem : Finset (Sym2 V) :=
    (G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have hE_rem_card :
      #E_rem = #(G.induce ((Finset.univ.erase v : Finset V) : Set V)).edgeFinset :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcov : G.edgeFinset ⊆ E_rem ∪ E_inc := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | mk a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      by_cases hav : a = v
      · subst hav
        exact mem_union_right _ (mem_image.mpr ⟨b, (mem_neighborFinset G a b).mpr hab, rfl⟩)
      · by_cases hbv : b = v
        · subst hbv
          exact mem_union_right _
            (mem_image.mpr ⟨a, (mem_neighborFinset G b a).mpr hab.symm, Sym2.eq_swap⟩)
        · refine mem_union_left _ (mem_image.mpr
            ⟨s(⟨a, mem_erase.mpr ⟨hav, mem_univ _⟩⟩, ⟨b, mem_erase.mpr ⟨hbv, mem_univ _⟩⟩),
              ?_, rfl⟩)
          exact mem_edgeFinset.mpr hab
  have hc := (card_le_card hcov).trans (card_union_le E_rem E_inc)
  omega

/-- **Mader's highly connected subgraph theorem**: for $\kappa \ge 1$ and $c \ge 2\kappa$, every
finite simple graph $G$ with $|V| > c$ and $|E(G)| > c(|V| - \kappa)$ contains a nonempty induced
subgraph $J = G[S]$ that is $\kappa$-vertex-connected and satisfies $|S| > c$, $\delta(J) > c$,
and $|E(J)| > c(|S| - \kappa)$. -/
theorem exists_induce_isVertexConnected_of_card_edgeFinset_gt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ c : ℕ}
    (hκ : 1 ≤ κ) (hc : 2 * κ ≤ c) (hcV : c < Fintype.card V)
    (hedge : c * (Fintype.card V - κ) < #G.edgeFinset) :
    ∃ S : Finset V, c < #S ∧ (G.induce (S : Set V)).IsVertexConnected κ ∧
      c < (G.induce (S : Set V)).minDegree ∧
      c * (#S - κ) < #(G.induce (S : Set V)).edgeFinset := by
  classical
  let P : Finset V → Prop := fun S ↦ c < #S ∧ c * (#S - κ) < #(G.induce (S : Set V)).edgeFinset
  have h_univ : P Finset.univ := by
    refine ⟨by simpa using hcV, ?_⟩
    rw [card_edgeFinset_induce_univ]
    simpa using hedge
  let cand : Finset (Finset V) := Finset.univ.filter P
  have hcand : cand.Nonempty := ⟨Finset.univ, mem_filter.mpr ⟨mem_univ _, h_univ⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := cand.exists_min_image Finset.card hcand
  obtain ⟨hS_card, hS_edge⟩ := (mem_filter.mp hS_mem).2
  have hS_ne : #S ≠ c + 1 := by
    intro heq
    have hle := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
    have hcard_S : Fintype.card (S : Set V) = #S := Fintype.card_coe S
    rw [hcard_S, heq] at hle
    have hchoose : (c + 1).choose 2 ≤ c * (c + 1 - κ) := by
      have h2 : 2 * (c + 1).choose 2 ≤ (c + 1) * c := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        omega
      have hmul : c + 1 ≤ 2 * (c + 1 - κ) := by omega
      have h3 : (c + 1) * c ≤ 2 * (c * (c + 1 - κ)) := by
        calc (c + 1) * c ≤ 2 * (c + 1 - κ) * c := Nat.mul_le_mul_right c hmul
          _ = 2 * ((c + 1 - κ) * c) := Nat.mul_assoc 2 (c + 1 - κ) c
          _ = 2 * (c * (c + 1 - κ)) := by rw [Nat.mul_comm (c + 1 - κ) c]
      omega
    rw [heq] at hS_edge
    omega
  have hS_ge : c + 2 ≤ #S := by omega
  have hminDeg : c < (G.induce (S : Set V)).minDegree := by
    have : Nonempty (S : Set V) := ⟨⟨(card_pos.mp (by omega)).choose,
      (card_pos.mp (by omega)).choose_spec⟩⟩
    suffices hle : c + 1 ≤ (G.induce (S : Set V)).minDegree by omega
    refine (G.induce (S : Set V)).le_minDegree_of_forall_le_degree (c + 1) ?_
    intro ⟨v, hv⟩
    by_contra hlt
    push Not at hlt
    let S' : Finset V := S.erase v
    have hS'_card : #S' = #S - 1 := card_erase_of_mem hv
    have hS'_gt : c < #S' := by omega
    have isoS' : (G.induce (S : Set V)).induce
        ((Finset.univ.erase (⟨v, hv⟩ : (S : Set V)) : Finset (S : Set V)) : Set (S : Set V)) ≃g
        G.induce (S' : Set V) :=
      { toFun := fun x ↦ ⟨x.val.val, by
          have := x.property
          simp only [mem_coe, mem_erase, ne_eq, Subtype.ext_iff, mem_univ, and_true] at this
          exact mem_erase.mpr ⟨this, x.val.property⟩⟩
        invFun := fun x ↦ ⟨⟨x.val, mem_of_mem_erase x.property⟩, by
          simp only [mem_coe, mem_erase, ne_eq, Subtype.ext_iff, mem_univ, and_true]
          exact (mem_erase.mp x.property).1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := by intro _ _; rfl }
    have herase := card_edgeFinset_erase_ge (G.induce (S : Set V)) ⟨v, hv⟩
    rw [isoS'.card_edgeFinset_eq] at herase
    have hS'_edge : c * (#S' - κ) < #(G.induce (S' : Set V)).edgeFinset := by
      have hmul : c * (#S - κ) = c * (#S' - κ) + c := by
        have : #S - κ = (#S' - κ) + 1 := by omega
        rw [this, mul_add, mul_one]
      omega
    have hS'_mem : S' ∈ cand := mem_filter.mpr ⟨mem_univ _, hS'_gt, hS'_edge⟩
    have hmin := hS_min S' hS'_mem
    omega
  have hconn : (G.induce (S : Set V)).IsVertexConnected κ := by
    by_contra hnot
    have hcard_S : Fintype.card (S : Set V) = #S := Fintype.card_coe S
    have hV_S : κ + 1 ≤ Fintype.card (S : Set V) := by rw [hcard_S]; omega
    obtain ⟨A₀, B₀, hunion, hinter, hAn, hBn, hnoedge⟩ :=
      exists_separation_of_not_isVertexConnected (G.induce (S : Set V)) hV_S hnot
    let A : Finset V := A₀.image Subtype.val
    let B : Finset V := B₀.image Subtype.val
    have hAB_union : A ∪ B = S := by
      ext z
      simp only [mem_union, mem_image, Subtype.exists, exists_and_right, exists_eq_right, A, B]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        have hmem : (⟨z, hz⟩ : (S : Set V)) ∈ A₀ ∪ B₀ := hunion ▸ mem_univ _
        rcases mem_union.mp hmem with hA | hB
        · exact Or.inl ⟨hz, hA⟩
        · exact Or.inr ⟨hz, hB⟩
    have hAB_inter : #(A ∩ B) < κ := by
      have himg : A ∩ B = (A₀ ∩ B₀).image Subtype.val := by
        ext z
        simp only [mem_inter, mem_image, Subtype.exists, exists_and_right, exists_eq_right, A, B]
        constructor
        · rintro ⟨⟨hz, hzA⟩, ⟨_, hzB⟩⟩; exact ⟨hz, hzA, hzB⟩
        · rintro ⟨hz, hzA, hzB⟩; exact ⟨⟨hz, hzA⟩, ⟨hz, hzB⟩⟩
      rw [himg, card_image_of_injective _ Subtype.val_injective]
      exact hinter
    have hnoedge_AB : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b := by
      intro a ha b hb hadj
      rw [mem_sdiff] at ha hb
      obtain ⟨⟨a', haS⟩, haA₀, rfl⟩ := mem_image.mp ha.1
      obtain ⟨⟨b', hbS⟩, hbB₀, rfl⟩ := mem_image.mp hb.1
      have ha_not : ⟨a', haS⟩ ∉ B₀ := fun h ↦ ha.2 (mem_image_of_mem Subtype.val h)
      have hb_not : ⟨b', hbS⟩ ∉ A₀ := fun h ↦ hb.2 (mem_image_of_mem Subtype.val h)
      exact hnoedge ⟨a', haS⟩ (mem_sdiff.mpr ⟨haA₀, ha_not⟩)
        ⟨b', hbS⟩ (mem_sdiff.mpr ⟨hbB₀, hb_not⟩) hadj
    have hA_card : #A = #A₀ := card_image_of_injective _ Subtype.val_injective
    have hB_card : #B = #B₀ := card_image_of_injective _ Subtype.val_injective
    have hA_lt : #A < #S := by
      rw [hA_card]
      obtain ⟨b, hb⟩ := hBn
      have hb_not : b ∉ A₀ := (mem_sdiff.mp hb).2
      have hcard_lt : #A₀ < #(Finset.univ : Finset (S : Set V)) :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦
          hb_not (heq.symm ▸ mem_univ b)⟩)
      simpa using hcard_lt
    have hB_lt : #B < #S := by
      rw [hB_card]
      obtain ⟨a, ha⟩ := hAn
      have ha_not : a ∉ B₀ := (mem_sdiff.mp ha).2
      have hcard_lt : #B₀ < #(Finset.univ : Finset (S : Set V)) :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦
          ha_not (heq.symm ▸ mem_univ a)⟩)
      simpa using hcard_lt
    have hA_gt : c < #A := by
      obtain ⟨a, ha⟩ := hAn
      have haA₀ : a ∈ A₀ := (mem_sdiff.mp ha).1
      have hsub : (G.induce (S : Set V)).neighborFinset a ⊆ A₀.erase a := by
        intro z hz
        rw [mem_neighborFinset] at hz
        refine mem_erase.mpr ⟨hz.ne.symm, ?_⟩
        have hz_mem : z ∈ A₀ ∪ B₀ := hunion ▸ mem_univ z
        rcases mem_union.mp hz_mem with hzA | hzB
        · exact hzA
        · by_cases hzA : z ∈ A₀
          · exact hzA
          · exact False.elim (hnoedge a ha z (mem_sdiff.mpr ⟨hzB, hzA⟩) hz)
      have hdeg := (G.induce (S : Set V)).minDegree_le_degree a
      have hle := card_le_card hsub
      rw [card_neighborFinset_eq_degree, card_erase_of_mem haA₀] at hle
      have hpos : 0 < #A₀ := card_pos.mpr ⟨a, haA₀⟩
      omega
    have hB_gt : c < #B := by
      obtain ⟨b, hb⟩ := hBn
      have hbB₀ : b ∈ B₀ := (mem_sdiff.mp hb).1
      have hsub : (G.induce (S : Set V)).neighborFinset b ⊆ B₀.erase b := by
        intro z hz
        rw [mem_neighborFinset] at hz
        refine mem_erase.mpr ⟨hz.ne.symm, ?_⟩
        have hz_mem : z ∈ A₀ ∪ B₀ := hunion ▸ mem_univ z
        rcases mem_union.mp hz_mem with hzA | hzB
        · by_cases hzB : z ∈ B₀
          · exact hzB
          · exact False.elim (hnoedge z (mem_sdiff.mpr ⟨hzA, hzB⟩) b hb hz.symm)
        · exact hzB
      have hdeg := (G.induce (S : Set V)).minDegree_le_degree b
      have hle := card_le_card hsub
      rw [card_neighborFinset_eq_degree, card_erase_of_mem hbB₀] at hle
      have hpos : 0 < #B₀ := card_pos.mpr ⟨b, hbB₀⟩
      omega
    have hA_edge_le : #(G.induce (A : Set V)).edgeFinset ≤ c * (#A - κ) := by
      by_contra hgt
      push Not at hgt
      have hmin := hS_min A (mem_filter.mpr ⟨mem_univ _, hA_gt, hgt⟩)
      omega
    have hB_edge_le : #(G.induce (B : Set V)).edgeFinset ≤ c * (#B - κ) := by
      by_contra hgt
      push Not at hgt
      have hmin := hS_min B (mem_filter.mpr ⟨mem_univ _, hB_gt, hgt⟩)
      omega
    have hsum_edge := card_edgeFinset_induce_le_sum_of_separation_subset G hAB_union hnoedge_AB
    have hcard_eq : #A + #B = #S + #(A ∩ B) := by
      rw [← hAB_union, card_union_add_card_inter]
    have hsum_bound : c * (#A - κ) + c * (#B - κ) < c * (#S - κ) := by
      have hc_pos : 0 < c := by omega
      have hlin : (#A - κ) + (#B - κ) < #S - κ := by omega
      calc c * (#A - κ) + c * (#B - κ)
          = c * ((#A - κ) + (#B - κ)) := (Nat.mul_add c _ _).symm
        _ < c * (#S - κ) := Nat.mul_lt_mul_of_pos_left hlin hc_pos
    omega
  exact ⟨S, hS_card, hconn, hminDeg, hS_edge⟩

/-- Corollary of Mader's theorem under the simpler hypothesis $|E(G)| > c|V|$ on a nonempty
finite graph. -/
theorem exists_induce_isVertexConnected_of_card_edgeFinset_gt_mul [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ c : ℕ}
    (hκ : 1 ≤ κ) (hc : 2 * κ ≤ c) (hedge : c * Fintype.card V < #G.edgeFinset) :
    ∃ S : Finset V, c < #S ∧ (G.induce (S : Set V)).IsVertexConnected κ ∧
      c < (G.induce (S : Set V)).minDegree ∧
      c * (#S - κ) < #(G.induce (S : Set V)).edgeFinset := by
  have hcV : c < Fintype.card V := by
    by_contra hle
    push Not at hle
    have h1 := G.card_edgeFinset_le_card_choose_two
    have h2 : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right]
      omega
    have h3 : Fintype.card V * (Fintype.card V - 1) ≤ c * Fintype.card V := by
      rw [mul_comm c (Fintype.card V)]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : c * (Fintype.card V - κ) < #G.edgeFinset :=
    lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.sub_le _ _)) hedge
  exact exists_induce_isVertexConnected_of_card_edgeFinset_gt G hκ hc hcV h4

end MaderConnectivity

section ContractibleFragment

variable {V : Type*}

private lemma separation_side_card_ge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {m : ℕ}
    (hunion : A ∪ B = Finset.univ) (hAB_card : #(A ∩ B) ≤ m)
    (hAn : (A \ B).Nonempty) (hBn : (B \ A).Nonempty)
    (hnoedge : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    G.minDegree + 1 - m ≤ #(A \ B) ∧ G.minDegree + 1 - m ≤ #(B \ A) := by
  have hA : G.minDegree + 1 - m ≤ #(A \ B) := by
    obtain ⟨a, ha⟩ := hAn
    have hsub : G.neighborFinset a ⊆ (A \ B).erase a ∪ (A ∩ B) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hw_mem : w ∈ A ∪ B := hunion ▸ mem_univ w
      rcases mem_union.mp hw_mem with hwA | hwB
      · by_cases hwB' : w ∈ B
        · exact mem_union_right _ (mem_inter.mpr ⟨hwA, hwB'⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hw.ne.symm, mem_sdiff.mpr ⟨hwA, hwB'⟩⟩)
      · by_cases hwA' : w ∈ A
        · exact mem_union_right _ (mem_inter.mpr ⟨hwA', hwB⟩)
        · exact False.elim (hnoedge a ha w (mem_sdiff.mpr ⟨hwB, hwA'⟩) hw)
    have hdeg := G.minDegree_le_degree a
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, card_erase_of_mem ha] at hle
    have hpos : 0 < #(A \ B) := card_pos.mpr ⟨a, ha⟩
    omega
  have hB : G.minDegree + 1 - m ≤ #(B \ A) := by
    obtain ⟨b, hb⟩ := hBn
    have hsub : G.neighborFinset b ⊆ (B \ A).erase b ∪ (A ∩ B) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hw_mem : w ∈ A ∪ B := hunion ▸ mem_univ w
      rcases mem_union.mp hw_mem with hwA | hwB
      · by_cases hwB' : w ∈ B
        · exact mem_union_right _ (mem_inter.mpr ⟨hwA, hwB'⟩)
        · exact False.elim (hnoedge w (mem_sdiff.mpr ⟨hwA, hwB'⟩) b hb hw.symm)
      · by_cases hwA' : w ∈ A
        · exact mem_union_right _ (mem_inter.mpr ⟨hwA', hwB⟩)
        · exact mem_union_left _ (mem_erase.mpr ⟨hw.ne.symm, mem_sdiff.mpr ⟨hwB, hwA'⟩⟩)
    have hdeg := G.minDegree_le_degree b
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, card_erase_of_mem hb] at hle
    have hpos : 0 < #(B \ A) := card_pos.mpr ⟨b, hb⟩
    omega
  exact ⟨hA, hB⟩

private lemma sep_uncross_card [DecidableEq V] (A B C D : Finset V) :
    #((A ∩ C) ∩ (B ∪ D)) + #((A ∪ C) ∩ (B ∩ D)) ≤ #(A ∩ B) + #(C ∩ D) := by
  have hunion : (A ∩ C) ∩ (B ∪ D) ∪ (A ∪ C) ∩ (B ∩ D) ⊆ (A ∩ B) ∪ (C ∩ D) := by
    intro z hz
    simp only [mem_union, mem_inter] at hz ⊢
    rcases hz with ⟨⟨hzA, hzC⟩, hzB | hzD⟩ | ⟨hzA | hzC, ⟨hzB, hzD⟩⟩
    · exact Or.inl ⟨hzA, hzB⟩
    · exact Or.inr ⟨hzC, hzD⟩
    · exact Or.inl ⟨hzA, hzB⟩
    · exact Or.inr ⟨hzC, hzD⟩
  have hinter : (A ∩ C) ∩ (B ∪ D) ∩ ((A ∪ C) ∩ (B ∩ D)) ⊆ (A ∩ B) ∩ (C ∩ D) := by
    intro z hz
    simp only [mem_inter, mem_union] at hz ⊢
    exact ⟨⟨hz.1.1.1, hz.2.2.1⟩, ⟨hz.1.1.2, hz.2.2.2⟩⟩
  have h1 := card_union_add_card_inter ((A ∩ C) ∩ (B ∪ D)) ((A ∪ C) ∩ (B ∩ D))
  have h2 := card_union_add_card_inter (A ∩ B) (C ∩ D)
  have h3 := card_le_card hunion
  have h4 := card_le_card hinter
  omega

private lemma sep_uncross_noedge_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B C D : Finset V} (hAB_union : A ∪ B = Finset.univ) (hCD_union : C ∪ D = Finset.univ)
    (hnoAB : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hnoCD : ∀ c ∈ C \ D, ∀ d ∈ D \ C, ¬ G.Adj c d) :
    ∀ x ∈ (A ∩ C) \ (B ∪ D), ∀ y ∈ (B ∪ D) \ (A ∩ C), ¬ G.Adj x y := by
  intro x hx y hy hadj
  simp only [mem_sdiff, mem_inter, mem_union, not_or, not_and] at hx hy
  rcases hx with ⟨⟨hxA, hxC⟩, hxB, hxD⟩
  rcases hy with ⟨hyB | hyD, hyAC⟩
  · have hyA : y ∉ A := by
      by_contra hyA'
      have hyC : y ∉ C := fun hyC' ↦ hyAC hyA' hyC'
      have hyD : y ∈ D := by
        have := hCD_union ▸ mem_univ y
        rcases mem_union.mp this with h | h <;> [exact False.elim (hyC h); exact h]
      exact hnoCD x (mem_sdiff.mpr ⟨hxC, hxD⟩) y (mem_sdiff.mpr ⟨hyD, hyC⟩) hadj
    exact hnoAB x (mem_sdiff.mpr ⟨hxA, hxB⟩) y (mem_sdiff.mpr ⟨hyB, hyA⟩) hadj
  · have hyC : y ∉ C := by
      by_contra hyC'
      have hyA : y ∉ A := fun hyA' ↦ hyAC hyA' hyC'
      have hyB : y ∈ B := by
        have := hAB_union ▸ mem_univ y
        rcases mem_union.mp this with h | h <;> [exact False.elim (hyA h); exact h]
      exact hnoAB x (mem_sdiff.mpr ⟨hxA, hxB⟩) y (mem_sdiff.mpr ⟨hyB, hyA⟩) hadj
    exact hnoCD x (mem_sdiff.mpr ⟨hxC, hxD⟩) y (mem_sdiff.mpr ⟨hyD, hyC⟩) hadj

private lemma sep_uncross_noedge_right [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B C D : Finset V} (hAB_union : A ∪ B = Finset.univ) (hCD_union : C ∪ D = Finset.univ)
    (hnoAB : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hnoCD : ∀ c ∈ C \ D, ∀ d ∈ D \ C, ¬ G.Adj c d) :
    ∀ x ∈ (A ∪ C) \ (B ∩ D), ∀ y ∈ (B ∩ D) \ (A ∪ C), ¬ G.Adj x y := by
  intro x hx y hy hadj
  simp only [mem_sdiff, mem_union, mem_inter, not_and, not_or] at hx hy
  rcases hy with ⟨⟨hyB, hyD⟩, hyA, hyC⟩
  rcases hx with ⟨hxA | hxC, hxBD⟩
  · have hxB : x ∉ B := by
      by_contra hxB'
      have hxD : x ∉ D := fun hxD' ↦ hxBD hxB' hxD'
      have hxC : x ∈ C := by
        have := hCD_union ▸ mem_univ x
        rcases mem_union.mp this with h | h <;> [exact h; exact False.elim (hxD h)]
      exact hnoCD x (mem_sdiff.mpr ⟨hxC, hxD⟩) y (mem_sdiff.mpr ⟨hyD, hyC⟩) hadj
    exact hnoAB x (mem_sdiff.mpr ⟨hxA, hxB⟩) y (mem_sdiff.mpr ⟨hyB, hyA⟩) hadj
  · have hxD : x ∉ D := by
      by_contra hxD'
      have hxB : x ∉ B := fun hxB' ↦ hxBD hxB' hxD'
      have hxA : x ∈ A := by
        have := hAB_union ▸ mem_univ x
        rcases mem_union.mp this with h | h <;> [exact h; exact False.elim (hxB h)]
      exact hnoAB x (mem_sdiff.mpr ⟨hxA, hxB⟩) y (mem_sdiff.mpr ⟨hyB, hyA⟩) hadj
    exact hnoCD x (mem_sdiff.mpr ⟨hxC, hxD⟩) y (mem_sdiff.mpr ⟨hyD, hyC⟩) hadj

/-- In an `m`-vertex-connected finite graph, every separation `(A, B)` with nonempty sides
`A \ B` and `B \ A` satisfies `m ≤ #(A ∩ B)`. -/
theorem card_inter_ge_of_separation [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hconn : G.IsVertexConnected m)
    {A B : Finset V} (hunion : A ∪ B = Finset.univ)
    (hAn : (A \ B).Nonempty) (hBn : (B \ A).Nonempty)
    (hnoedge : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    m ≤ #(A ∩ B) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  have ha_not : a ∉ ((A ∩ B : Finset V) : Set V) := by
    intro hmem
    exact (mem_sdiff.mp ha).2 (mem_inter.mp (mem_coe.mp hmem)).2
  have hb_not : b ∉ ((A ∩ B : Finset V) : Set V) := by
    intro hmem
    exact (mem_sdiff.mp hb).2 (mem_inter.mp (mem_coe.mp hmem)).1
  have hT_enc : ((A ∩ B : Finset V) : Set V).encard < (m : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  obtain ⟨q⟩ := (isVertexConnected_iff.mp hconn).2 hT_enc ⟨a, ha_not⟩ ⟨b, hb_not⟩
  have hwalk_no :
      ∀ (_ : (G.induce ((A ∩ B : Finset V) : Set V)ᶜ).Walk ⟨a, ha_not⟩ ⟨b, hb_not⟩),
        False := by
    have hgen : ∀ (u v : ↑((A ∩ B : Finset V) : Set V)ᶜ),
        (G.induce ((A ∩ B : Finset V) : Set V)ᶜ).Walk u v →
        u.val ∈ A \ B → v.val ∈ B \ A → False := by
      intro u v p hu hv
      induction p with
      | nil => exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hu).1
      | @cons u w _ huw _ ih =>
        have hw_mem : w.val ∈ A ∪ B := hunion ▸ mem_univ w.val
        rcases mem_union.mp hw_mem with hwA | hwB
        · have hw_notB : w.val ∉ B := fun hwB ↦ w.property (mem_inter.mpr ⟨hwA, hwB⟩)
          exact ih (mem_sdiff.mpr ⟨hwA, hw_notB⟩) hv
        · have hw_notA : w.val ∉ A := fun hwA ↦ w.property (mem_inter.mpr ⟨hwA, hwB⟩)
          exact hnoedge u.val hu w.val (mem_sdiff.mpr ⟨hwB, hw_notA⟩) huw
    exact fun p ↦ hgen ⟨a, ha_not⟩ ⟨b, hb_not⟩ p ha hb
  exact hwalk_no q

private lemma exists_separation_of_not_isVertexConnected_contractEdge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected (2 * k))
    {x y : V} (hxy : G.Adj x y) (hV : 2 * k + 2 ≤ Fintype.card V)
    (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected (2 * k)) :
    ∃ C D : Finset V, C ∪ D = Finset.univ ∧ #(C ∩ D) = 2 * k ∧ x ∈ C ∩ D ∧ y ∈ C ∩ D ∧
      (C \ D).Nonempty ∧ (D \ C).Nonempty ∧ ∀ c ∈ C \ D, ∀ d ∈ D \ C, ¬ G.Adj c d := by
  classical
  let π := contractProj s(x, y)
  have hQ_card : 2 * k + 1 ≤ Fintype.card (Quotient (edgeSetoid s(x, y))) := by
    have hcard := hxy.card_quotient_edgeSetoid_add_one
    omega
  obtain ⟨C₀, D₀, hCD₀_union, hCD₀_inter, hC₀n, hD₀n, hnoedge₀⟩ :=
    exists_separation_of_not_isVertexConnected (G.contractEdge s(x, y)) hQ_card hnot
  let C : Finset V := Finset.univ.filter fun v ↦ π v ∈ C₀
  let D : Finset V := Finset.univ.filter fun v ↦ π v ∈ D₀
  have hCD_union : C ∪ D = Finset.univ := by
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, C, D]
    exact mem_union.mp (hCD₀_union ▸ mem_univ (π v))
  have hCD_inter_eq : C ∩ D = Finset.univ.filter fun v ↦ π v ∈ C₀ ∩ D₀ := by
    ext v
    simp only [mem_inter, mem_filter, mem_univ, true_and, C, D]
  have hC_sdiff : C \ D = Finset.univ.filter fun v ↦ π v ∈ C₀ \ D₀ := by
    ext v
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, C, D]
  have hD_sdiff : D \ C = Finset.univ.filter fun v ↦ π v ∈ D₀ \ C₀ := by
    ext v
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, C, D]
  have hCn : (C \ D).Nonempty := by
    obtain ⟨c, hc⟩ := hC₀n
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    refine ⟨v, ?_⟩
    rw [hC_sdiff, mem_filter]
    exact ⟨mem_univ _, hc⟩
  have hDn : (D \ C).Nonempty := by
    obtain ⟨d, hd⟩ := hD₀n
    obtain ⟨v, rfl⟩ := Quotient.exists_rep d
    refine ⟨v, ?_⟩
    rw [hD_sdiff, mem_filter]
    exact ⟨mem_univ _, hd⟩
  have hnoedge : ∀ c ∈ C \ D, ∀ d ∈ D \ C, ¬ G.Adj c d := by
    intro c hc d hd hcd
    rw [hC_sdiff, mem_filter] at hc
    rw [hD_sdiff, mem_filter] at hd
    have hne : π c ≠ π d := fun heq ↦ (mem_sdiff.mp hd.2).2 (heq ▸ (mem_sdiff.mp hc.2).1)
    exact hnoedge₀ (π c) hc.2 (π d) hd.2 (contractEdge_adj_iff.mpr ⟨hne, c, d, hcd, rfl, rfl⟩)
  have hge := card_inter_ge_of_separation G hconn hCD_union hCn hDn hnoedge
  have hπ_xy : π x = π y := contractProj_eq_iff.mpr (Or.inr rfl)
  have h_pre_card : #(C ∩ D) ≤ #(C₀ ∩ D₀) + 1 := by
    rw [hCD_inter_eq]
    by_cases hxy_in : π x ∈ C₀ ∩ D₀
    · let T' := (C₀ ∩ D₀).erase (π x)
      have hsub : (Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀) ⊆
          (Finset.univ.filter fun v : V ↦ π v ∈ T') ∪ {x, y} := by
        intro v hv
        rw [mem_filter] at hv
        by_cases hvx : π v = π x
        · rcases contractProj_eq_iff.mp hvx with rfl | hpair
          · exact mem_union_right _ (mem_insert_self _ _)
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact mem_union_right _ (mem_insert_self _ _)
            · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_erase.mpr ⟨hvx, hv.2⟩⟩)
      have hinj : Set.InjOn π (Finset.univ.filter fun v : V ↦ π v ∈ T' : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_coe, mem_filter, mem_univ, true_and, T'] at hv₁ hv₂
        rcases contractProj_eq_iff.mp heq with rfl | hpair
        · rfl
        · have hv₁_eq : π v₁ = π x := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rfl
            · exact hπ_xy.symm
          exact False.elim ((mem_erase.mp hv₁).1 hv₁_eq)
      have hcard_T' : #(Finset.univ.filter fun v : V ↦ π v ∈ T') ≤ #T' := by
        rw [← card_image_of_injOn hinj]
        refine card_le_card fun c hc ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
        exact (mem_filter.mp hv).2
      have hT'_card : #T' + 1 = #(C₀ ∩ D₀) := by
        rw [card_erase_of_mem hxy_in]
        have : 0 < #(C₀ ∩ D₀) := card_pos.mpr ⟨π x, hxy_in⟩
        omega
      have hc1 := (card_le_card hsub).trans (card_union_le _ _)
      have hc2 : #({x, y} : Finset V) ≤ 2 := card_le_two
      omega
    · have hinj : Set.InjOn π (Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀ : Set V) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hv₁ hv₂
        rcases contractProj_eq_iff.mp heq with rfl | hpair
        · rfl
        · have hv₁_eq : π v₁ = π x := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rfl
            · exact hπ_xy.symm
          exact False.elim (hxy_in (hv₁_eq ▸ hv₁))
      have hcard_eq : #(Finset.univ.filter fun v : V ↦ π v ∈ C₀ ∩ D₀) ≤ #(C₀ ∩ D₀) := by
        rw [← card_image_of_injOn hinj]
        refine card_le_card fun c hc ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
        exact (mem_filter.mp hv).2
      omega
  have h_eq : #(C ∩ D) = 2 * k := Nat.le_antisymm (h_pre_card.trans hCD₀_inter) hge
  have hxy_in : π x ∈ C₀ ∩ D₀ := by
    by_contra hnot_in
    have hinj : Set.InjOn π ((C ∩ D : Finset V) : Set V) := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [mem_coe, hCD_inter_eq, mem_filter] at hv₁ hv₂
      rcases contractProj_eq_iff.mp heq with rfl | hpair
      · rfl
      · have hv₁_eq : π v₁ = π x := by
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact hπ_xy.symm
        exact False.elim (hnot_in (hv₁_eq ▸ hv₁.2))
    have hcard_le : #(C ∩ D) ≤ #(C₀ ∩ D₀) := by
      rw [← card_image_of_injOn hinj]
      refine card_le_card fun c hc ↦ ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
      rw [hCD_inter_eq, mem_filter] at hv
      exact hv.2
    omega
  refine ⟨C, D, hCD_union, h_eq, ?_, ?_, hCn, hDn, hnoedge⟩
  · rw [hCD_inter_eq, mem_filter]; exact ⟨mem_univ _, hxy_in⟩
  · rw [hCD_inter_eq, mem_filter]; exact ⟨mem_univ _, hπ_xy ▸ hxy_in⟩

/-- **Contractible edge in a minimal $2k$-fragment**: if $G$ is $2k$-vertex-connected,
$\delta(G) \ge 4k + 1$, and $|X| \le 2k$, then either $G$ is $(2k+1)$-vertex-connected or there
exists a separation $(A, B)$ of order $2k$ minimizing $|B \setminus A|$ in which some edge
$uv$ lies in $(B \setminus A) \setminus X$ and every edge $xy$ in $B \setminus A$ contracts to
a $2k$-vertex-connected graph $G / xy$. -/
theorem exists_adj_isVertexConnected_contractEdge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.IsVertexConnected (2 * k)) (hdeg : 4 * k + 1 ≤ G.minDegree)
    (X : Finset V) (hX : #X ≤ 2 * k) :
    G.IsVertexConnected (2 * k + 1) ∨
      ∃ A B : Finset V, A ∪ B = Finset.univ ∧ #(A ∩ B) = 2 * k ∧
        (A \ B).Nonempty ∧ (B \ A).Nonempty ∧
        (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) ∧
        (∃ u ∈ B \ A, ∃ v ∈ B \ A, u ∉ X ∧ v ∉ X ∧ G.Adj u v) ∧
        (∀ x ∈ B \ A, ∀ y ∈ B \ A, G.Adj x y →
          (G.contractEdge s(x, y)).IsVertexConnected (2 * k)) := by
  classical
  by_cases hconn2 : G.IsVertexConnected (2 * k + 1)
  · exact Or.inl hconn2
  right
  have hnonV : Nonempty V := by
    have h1 := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h1
    exact Fintype.card_pos_iff.mp (by omega)
  have hmin_ge : 4 * k + 2 ≤ Fintype.card V := by
    obtain ⟨v⟩ := hnonV
    have h1 := G.minDegree_le_degree v
    have h2 := G.degree_lt_card_verts v
    omega
  let IsSep : Finset V × Finset V → Prop := fun p ↦
    p.1 ∪ p.2 = Finset.univ ∧ #(p.1 ∩ p.2) = 2 * k ∧ (p.1 \ p.2).Nonempty ∧
      (p.2 \ p.1).Nonempty ∧ ∀ a ∈ p.1 \ p.2, ∀ b ∈ p.2 \ p.1, ¬ G.Adj a b
  have hex0 : ∃ p, IsSep p := by
    have hV_sep : (2 * k + 1) + 1 ≤ Fintype.card V := by omega
    have hconn2' : ¬ G.IsVertexConnected (↑(2 * k + 1) : ℕ∞) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hconn2
    obtain ⟨A, B, hunion, hinter, hAn, hBn, hnoedge⟩ :=
      exists_separation_of_not_isVertexConnected G (κ := 2 * k + 1) hV_sep hconn2'
    have hge := card_inter_ge_of_separation G hconn hunion hAn hBn hnoedge
    exact ⟨(A, B), hunion, Nat.le_antisymm (Nat.lt_succ_iff.mp hinter) hge, hAn, hBn, hnoedge⟩
  let cand : Finset (Finset V × Finset V) := Finset.univ.filter IsSep
  have hcand : cand.Nonempty := by
    obtain ⟨p, hp⟩ := hex0
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_min⟩ := cand.exists_min_image (fun p ↦ #(p.2 \ p.1)) hcand
  obtain ⟨hAB_union, hAB_inter, hAn, hBn, hnoAB⟩ := (mem_filter.mp hAB_mem).2
  dsimp only at hAB_union hAB_inter hAn hBn hnoAB
  have ⟨hA_size, hB_size⟩ := separation_side_card_ge G hAB_union hAB_inter.le hAn hBn hnoAB
  have huv : ∃ u ∈ B \ A, ∃ v ∈ B \ A, u ∉ X ∧ v ∉ X ∧ G.Adj u v := by
    have hBX : #X < #(B \ A) := by omega
    obtain ⟨u, huBA, huX⟩ : ∃ u ∈ B \ A, u ∉ X := by
      by_contra hall
      push Not at hall
      exact hBX.not_ge (card_le_card hall)
    let NB : Finset V := G.neighborFinset u ∩ (B \ A)
    have hNB_card : G.minDegree - 2 * k ≤ #NB := by
      have hsub : G.neighborFinset u ⊆ NB ∪ (A ∩ B) := by
        intro w hw
        rw [mem_neighborFinset] at hw
        have hw_mem : w ∈ A ∪ B := hAB_union ▸ mem_univ w
        rcases mem_union.mp hw_mem with hwA | hwB
        · by_cases hwB' : w ∈ B
          · exact mem_union_right _ (mem_inter.mpr ⟨hwA, hwB'⟩)
          · exact False.elim (hnoAB w (mem_sdiff.mpr ⟨hwA, hwB'⟩) u huBA hw.symm)
        · by_cases hwA' : w ∈ A
          · exact mem_union_right _ (mem_inter.mpr ⟨hwA', hwB⟩)
          · exact mem_union_left _ (mem_inter.mpr
              ⟨(mem_neighborFinset G u w).mpr hw, mem_sdiff.mpr ⟨hwB, hwA'⟩⟩)
      have h1 := G.minDegree_le_degree u
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_neighborFinset_eq_degree] at h2
      omega
    have hNX : #X < #NB := by omega
    obtain ⟨v, hvNB, hvX⟩ : ∃ v ∈ NB, v ∉ X := by
      by_contra hall
      push Not at hall
      exact hNX.not_ge (card_le_card hall)
    rw [mem_inter, mem_neighborFinset] at hvNB
    exact ⟨u, huBA, v, hvNB.2, huX, hvX, hvNB.1⟩
  refine ⟨A, B, hAB_union, hAB_inter, hAn, hBn, hnoAB, huv, fun x hx y hy hxy ↦ ?_⟩
  by_contra hnot_contr
  obtain ⟨C, D, hCD_union, hCD_inter, hxCD, _, hCn, hDn, hnoCD⟩ :=
    exists_separation_of_not_isVertexConnected_contractEdge hconn hxy (by omega) hnot_contr
  have ⟨hC_size, hD_size⟩ := separation_side_card_ge G hCD_union hCD_inter.le hCn hDn hnoCD
  let S_AC : Finset V := (A \ B) ∩ (C \ D)
  let S_AD : Finset V := (A \ B) ∩ (D \ C)
  let S_BC : Finset V := (B \ A) ∩ (C \ D)
  let S_BD : Finset V := (B \ A) ∩ (D \ C)
  have hS_AC_eq : (A ∩ C) \ (B ∪ D) = S_AC := by
    ext z
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;>
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D <;>
      simp [S_AC, hzA, hzB, hzC, hzD]
  have hS_BD_eq : (B ∩ D) \ (A ∪ C) = S_BD := by
    ext z
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;>
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D <;>
      simp [S_BD, hzA, hzB, hzC, hzD]
  have hS_AD_eq : (A ∩ D) \ (B ∪ C) = S_AD := by
    ext z
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;>
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D <;>
      simp [S_AD, hzA, hzB, hzC, hzD]
  have hS_BC_eq : (B ∩ C) \ (A ∪ D) = S_BC := by
    ext z
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;>
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D <;>
      simp [S_BC, hzA, hzB, hzC, hzD]
  have hBA_lt_BD : S_BD.Nonempty → #S_BD < #(B \ A) := fun _ ↦ by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦ ?_⟩)
    have hx_in : x ∈ S_BD := heq ▸ hx
    exact (mem_sdiff.mp (mem_inter.mp hx_in).2).2 (mem_inter.mp hxCD).1
  have hBA_lt_BC : S_BC.Nonempty → #S_BC < #(B \ A) := fun _ ↦ by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦ ?_⟩)
    have hx_in : x ∈ S_BC := heq ▸ hx
    exact (mem_sdiff.mp (mem_inter.mp hx_in).2).2 (mem_inter.mp hxCD).2
  have hnot_AC_BD : ¬ (S_AC.Nonempty ∧ S_BD.Nonempty) := by
    rintro ⟨h1, h2⟩
    have hunion1 : (A ∩ C) ∪ (B ∪ D) = Finset.univ := by
      ext z
      have h1' := mem_union.mp (hAB_union ▸ mem_univ z)
      have h2' := mem_union.mp (hCD_union ▸ mem_univ z)
      simp only [mem_union, mem_inter, mem_univ, iff_true]
      rcases h1' with hzA | hzB <;> rcases h2' with hzC | hzD
      · exact Or.inl ⟨hzA, hzC⟩
      · exact Or.inr (Or.inr hzD)
      · exact Or.inr (Or.inl hzB)
      · exact Or.inr (Or.inl hzB)
    have hno1 := sep_uncross_noedge_left hAB_union hCD_union hnoAB hnoCD
    have hB1 : ((B ∪ D) \ (A ∩ C)).Nonempty :=
      ⟨x, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1,
        fun h ↦ (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩⟩
    have hge1 := card_inter_ge_of_separation G hconn hunion1 (hS_AC_eq.symm ▸ h1) hB1 hno1
    have hunc := sep_uncross_card A B C D
    have hunion2 : (A ∪ C) ∪ (B ∩ D) = Finset.univ := by
      ext z
      have h1' := mem_union.mp (hAB_union ▸ mem_univ z)
      have h2' := mem_union.mp (hCD_union ▸ mem_univ z)
      simp only [mem_union, mem_inter, mem_univ, iff_true]
      rcases h1' with hzA | hzB <;> rcases h2' with hzC | hzD
      · exact Or.inl (Or.inl hzA)
      · exact Or.inl (Or.inl hzA)
      · exact Or.inl (Or.inr hzC)
      · exact Or.inr ⟨hzB, hzD⟩
    have hno2 := sep_uncross_noedge_right hAB_union hCD_union hnoAB hnoCD
    have hA2 : ((A ∪ C) \ (B ∩ D)).Nonempty := by
      obtain ⟨a, ha⟩ := hAn
      exact ⟨a, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp ha).1,
        fun h ↦ (mem_sdiff.mp ha).2 (mem_inter.mp h).1⟩⟩
    have hge2 := card_inter_ge_of_separation G hconn hunion2 hA2 (hS_BD_eq.symm ▸ h2) hno2
    have heq2 : #((A ∪ C) ∩ (B ∩ D)) = 2 * k := by
      have hle : 2 * k + #((A ∪ C) ∩ (B ∩ D)) ≤ 2 * k + 2 * k := by
        calc 2 * k + #((A ∪ C) ∩ (B ∩ D))
            ≤ #((A ∩ C) ∩ (B ∪ D)) + #((A ∪ C) ∩ (B ∩ D)) := Nat.add_le_add_right hge1 _
          _ ≤ #(A ∩ B) + #(C ∩ D) := hunc
          _ = 2 * k + 2 * k := by rw [hAB_inter, hCD_inter]
      exact Nat.le_antisymm (Nat.le_of_add_le_add_left hle) hge2
    have hmem2 : ((A ∪ C), (B ∩ D)) ∈ cand := mem_filter.mpr ⟨mem_univ _,
      hunion2, heq2, hA2, hS_BD_eq.symm ▸ h2, hno2⟩
    have hmin2 := hAB_min ((A ∪ C), (B ∩ D)) hmem2
    dsimp only at hmin2
    rw [hS_BD_eq] at hmin2
    exact (hBA_lt_BD h2).not_ge hmin2
  have hnot_AD_BC : ¬ (S_AD.Nonempty ∧ S_BC.Nonempty) := by
    rintro ⟨h1, h2⟩
    have hunion1 : (A ∩ D) ∪ (B ∪ C) = Finset.univ := by
      ext z
      have h1' := mem_union.mp (hAB_union ▸ mem_univ z)
      have h2' := mem_union.mp (hCD_union ▸ mem_univ z)
      simp only [mem_union, mem_inter, mem_univ, iff_true]
      rcases h1' with hzA | hzB <;> rcases h2' with hzC | hzD
      · exact Or.inr (Or.inr hzC)
      · exact Or.inl ⟨hzA, hzD⟩
      · exact Or.inr (Or.inl hzB)
      · exact Or.inr (Or.inl hzB)
    have hnoCD' : ∀ d ∈ D \ C, ∀ c ∈ C \ D, ¬ G.Adj d c := fun d hd c hc hadj ↦
      hnoCD c hc d hd hadj.symm
    have hno1 := sep_uncross_noedge_left hAB_union (union_comm C D ▸ hCD_union) hnoAB hnoCD'
    have hB1 : ((B ∪ C) \ (A ∩ D)).Nonempty :=
      ⟨x, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1,
        fun h ↦ (mem_sdiff.mp hx).2 (mem_inter.mp h).1⟩⟩
    have hge1 := card_inter_ge_of_separation G hconn hunion1 (hS_AD_eq.symm ▸ h1) hB1 hno1
    have hunc := sep_uncross_card A B D C
    have hunion2 : (A ∪ D) ∪ (B ∩ C) = Finset.univ := by
      ext z
      have h1' := mem_union.mp (hAB_union ▸ mem_univ z)
      have h2' := mem_union.mp (hCD_union ▸ mem_univ z)
      simp only [mem_union, mem_inter, mem_univ, iff_true]
      rcases h1' with hzA | hzB <;> rcases h2' with hzC | hzD
      · exact Or.inl (Or.inl hzA)
      · exact Or.inl (Or.inl hzA)
      · exact Or.inr ⟨hzB, hzC⟩
      · exact Or.inl (Or.inr hzD)
    have hno2 := sep_uncross_noedge_right hAB_union (union_comm C D ▸ hCD_union) hnoAB hnoCD'
    have hA2 : ((A ∪ D) \ (B ∩ C)).Nonempty := by
      obtain ⟨a, ha⟩ := hAn
      exact ⟨a, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp ha).1,
        fun h ↦ (mem_sdiff.mp ha).2 (mem_inter.mp h).1⟩⟩
    have hge2 := card_inter_ge_of_separation G hconn hunion2 hA2 (hS_BC_eq.symm ▸ h2) hno2
    have hDC_eq : #(D ∩ C) = 2 * k := by rw [inter_comm]; exact hCD_inter
    have heq2 : #((A ∪ D) ∩ (B ∩ C)) = 2 * k := by
      have hle : 2 * k + #((A ∪ D) ∩ (B ∩ C)) ≤ 2 * k + 2 * k := by
        calc 2 * k + #((A ∪ D) ∩ (B ∩ C))
            ≤ #((A ∩ D) ∩ (B ∪ C)) + #((A ∪ D) ∩ (B ∩ C)) := Nat.add_le_add_right hge1 _
          _ ≤ #(A ∩ B) + #(D ∩ C) := hunc
          _ = 2 * k + 2 * k := by rw [hAB_inter, hDC_eq]
      exact Nat.le_antisymm (Nat.le_of_add_le_add_left hle) hge2
    have hmem2 : ((A ∪ D), (B ∩ C)) ∈ cand := mem_filter.mpr ⟨mem_univ _,
      hunion2, heq2, hA2, hS_BC_eq.symm ▸ h2, hno2⟩
    have hmin2 := hAB_min ((A ∪ D), (B ∩ C)) hmem2
    dsimp only at hmin2
    rw [hS_BC_eq] at hmin2
    exact (hBA_lt_BC h2).not_ge hmin2
  have hA_non : S_AC.Nonempty ∨ S_AD.Nonempty := by
    by_contra hnot_A
    rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hnot_A
    have hsub : A \ B ⊆ C ∩ D := by
      intro z hz
      have hz_mem : z ∈ C ∪ D := hCD_union ▸ mem_univ z
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D
      · exact mem_inter.mpr ⟨hzC, hzD⟩
      · have : z ∈ S_AC := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, hzD⟩⟩
        simp [hnot_A.1] at this
      · have : z ∈ S_AD := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzD, hzC⟩⟩
        simp [hnot_A.2] at this
      · rcases mem_union.mp hz_mem with h | h <;>
          [exact False.elim (hzC h); exact False.elim (hzD h)]
    have hle := card_le_card hsub
    omega
  have hB_non : S_BC.Nonempty ∨ S_BD.Nonempty := by
    by_contra hnot_B
    rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hnot_B
    have hsub : B \ A ⊆ C ∩ D := by
      intro z hz
      have hz_mem : z ∈ C ∪ D := hCD_union ▸ mem_univ z
      by_cases hzC : z ∈ C <;> by_cases hzD : z ∈ D
      · exact mem_inter.mpr ⟨hzC, hzD⟩
      · have : z ∈ S_BC := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, hzD⟩⟩
        simp [hnot_B.1] at this
      · have : z ∈ S_BD := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzD, hzC⟩⟩
        simp [hnot_B.2] at this
      · rcases mem_union.mp hz_mem with h | h <;>
          [exact False.elim (hzC h); exact False.elim (hzD h)]
    have hle := card_le_card hsub
    omega
  rcases hA_non with hAC | hAD <;> rcases hB_non with hBC | hBD
  · have hS_AD_emp : S_AD = ∅ := by
      by_contra hne
      exact hnot_AD_BC ⟨ne_empty_iff_nonempty.mp hne, hBC⟩
    have hS_BD_emp : S_BD = ∅ := by
      by_contra hne
      exact hnot_AC_BD ⟨hAC, ne_empty_iff_nonempty.mp hne⟩
    have hsub : D \ C ⊆ A ∩ B := by
      intro z hz
      have hz_mem : z ∈ A ∪ B := hAB_union ▸ mem_univ z
      by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B
      · exact mem_inter.mpr ⟨hzA, hzB⟩
      · have : z ∈ S_AD := mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzA, hzB⟩, hz⟩
        simp [hS_AD_emp] at this
      · have : z ∈ S_BD := mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzB, hzA⟩, hz⟩
        simp [hS_BD_emp] at this
      · rcases mem_union.mp hz_mem with h | h <;>
          [exact False.elim (hzA h); exact False.elim (hzB h)]
    have hle := card_le_card hsub
    omega
  · exact hnot_AC_BD ⟨hAC, hBD⟩
  · exact hnot_AD_BC ⟨hAD, hBC⟩
  · have hS_AC_emp : S_AC = ∅ := by
      by_contra hne
      exact hnot_AC_BD ⟨ne_empty_iff_nonempty.mp hne, hBD⟩
    have hS_BC_emp : S_BC = ∅ := by
      by_contra hne
      exact hnot_AD_BC ⟨hAD, ne_empty_iff_nonempty.mp hne⟩
    have hsub : C \ D ⊆ A ∩ B := by
      intro z hz
      have hz_mem : z ∈ A ∪ B := hAB_union ▸ mem_univ z
      by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B
      · exact mem_inter.mpr ⟨hzA, hzB⟩
      · have : z ∈ S_AC := mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzA, hzB⟩, hz⟩
        simp [hS_AC_emp] at this
      · have : z ∈ S_BC := mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzB, hzA⟩, hz⟩
        simp [hS_BC_emp] at this
      · rcases mem_union.mp hz_mem with h | h <;>
          [exact False.elim (hzA h); exact False.elim (hzB h)]
    have hle := card_le_card hsub
    omega

end ContractibleFragment

end SimpleGraph
