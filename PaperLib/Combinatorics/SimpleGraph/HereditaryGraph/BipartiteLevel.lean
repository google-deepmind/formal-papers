module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.ChainBlock

/-!
# Common-Neighbor Two-Domination and Maximal Anticomplete Pair in $P_7$-Free Bipartite Graphs

This file proves the first two stages of the structural theorem for finite prime $P_7$-free
bipartite graphs:

1. **Common-neighbor two-domination**
   (`PaperLib.SimpleGraph.exists_two_dominating_of_p7Free_of_commonNbr`):
   If every pair of vertices in `A` shares a common neighbor in `B` in a finite $P_7$-free
   bipartite graph `(G, A, B)`, then two vertices of `B` dominate `A`.
2. **Maximal anticomplete connected pair (`PaperLib.SimpleGraph.Level0Pair`,
   `PaperLib.SimpleGraph.exists_level0Pair`)**:
   Given two vertices `x₀, a₄ ∈ A` with disjoint neighborhoods in `B` in a prime $P_7$-free
   bipartite graph with minimum `A`-degree at least `2`, extending `{x₀} ∪ N_B(x₀)` and
   `{a₄} ∪ N_B(a₄)` to a maximal disjoint anticomplete pair of connected subgraphs produces a
   structured partition `Level0Pair G A B`.

## Main declarations

- `PaperLib.SimpleGraph.exists_two_dominating_of_p7Free_of_commonNbr`
- `PaperLib.SimpleGraph.Level0Pair`
- `PaperLib.SimpleGraph.Level0Pair.swap`
- `PaperLib.SimpleGraph.exists_level0Pair`

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*}

/-! ### 1. Two-Domination under Pairwise Common Neighbors -/

section TwoDominating

private lemma exists_two_dominating_aux {G : SimpleGraph V}
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7)) :
    ∀ n : ℕ, ∀ S : Finset V, #S = n → S ⊆ A → S.Nonempty →
      (∀ a₁ ∈ S, ∀ a₂ ∈ S, ∃ b ∈ B, G.Adj a₁ b ∧ G.Adj a₂ b) →
      ∃ y₁ ∈ B, ∃ y₂ ∈ B, ∀ a ∈ S, G.Adj a y₁ ∨ G.Adj a y₂ := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _ hne _
    exact absurd hcard (Finset.card_ne_zero.mpr hne)
  | succ n ih =>
    intro S hcard hSA hSne hcomm
    obtain ⟨a₀, ha₀S⟩ := hSne
    by_cases hn0 : n = 0
    · obtain ⟨b₀, hb₀B, ha₀b₀, _⟩ := hcomm a₀ ha₀S a₀ ha₀S
      refine ⟨b₀, hb₀B, b₀, hb₀B, fun a haS ↦ Or.inl ?_⟩
      have h1 : #S ≤ 1 := by omega
      rwa [Finset.card_le_one.mp h1 a haS a₀ ha₀S]
    · let S' := S.erase a₀
      have hS'_card : #S' = n := by rw [Finset.card_erase_of_mem ha₀S, hcard]; omega
      have hS'_sub : S' ⊆ S := Finset.erase_subset a₀ S
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y₁, hy₁B, y₂, hy₂B, hdom'⟩ := ih S' hS'_card (hS'_sub.trans hSA) hS'_ne
        (fun a₁ ha₁ a₂ ha₂ ↦ hcomm a₁ (hS'_sub ha₁) a₂ (hS'_sub ha₂))
      by_cases ha₀dom : G.Adj a₀ y₁ ∨ G.Adj a₀ y₂
      · refine ⟨y₁, hy₁B, y₂, hy₂B, fun a haS ↦ ?_⟩
        by_cases ha : a = a₀
        · exact ha ▸ ha₀dom
        · exact hdom' a (Finset.mem_erase.mpr ⟨ha, haS⟩)
      · push Not at ha₀dom
        obtain ⟨hna₀y1, hna₀y2⟩ := ha₀dom
        let B₀ := B.filter (G.Adj a₀)
        have hB₀_ne : B₀.Nonempty := by
          obtain ⟨b₀, hb₀B, ha₀b₀, _⟩ := hcomm a₀ ha₀S a₀ ha₀S
          exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, ha₀b₀⟩⟩
        let P₁ := S'.filter fun a ↦ G.Adj a y₁ ∧ ¬ G.Adj a y₂
        let P₂ := S'.filter fun a ↦ G.Adj a y₂ ∧ ¬ G.Adj a y₁
        by_cases hP₁ : P₁ = ∅
        · obtain ⟨b₀, hb₀⟩ := hB₀_ne
          refine ⟨b₀, (Finset.mem_filter.mp hb₀).1, y₂, hy₂B, fun a haS ↦ ?_⟩
          by_cases ha : a = a₀
          · exact Or.inl (ha ▸ (Finset.mem_filter.mp hb₀).2)
          · have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ha, haS⟩
            rcases hdom' a ha' with h1 | h2
            · by_cases h2' : G.Adj a y₂
              · exact Or.inr h2'
              · exfalso
                have : a ∈ P₁ := Finset.mem_filter.mpr ⟨ha', h1, h2'⟩
                rw [hP₁] at this; exact Finset.notMem_empty a this
            · exact Or.inr h2
        · by_cases hP₂ : P₂ = ∅
          · obtain ⟨b₀, hb₀⟩ := hB₀_ne
            refine ⟨y₁, hy₁B, b₀, (Finset.mem_filter.mp hb₀).1, fun a haS ↦ ?_⟩
            by_cases ha : a = a₀
            · exact Or.inr (ha ▸ (Finset.mem_filter.mp hb₀).2)
            · have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ha, haS⟩
              rcases hdom' a ha' with h1 | h2
              · exact Or.inl h1
              · by_cases h1' : G.Adj a y₁
                · exact Or.inl h1'
                · exfalso
                  have : a ∈ P₂ := Finset.mem_filter.mpr ⟨ha', h2, h1'⟩
                  rw [hP₂] at this; exact Finset.notMem_empty a this
          · have hkey : ∀ b ∈ B₀, ∀ b' ∈ B₀, ∀ a₁ ∈ P₁, ∀ a₂ ∈ P₂,
                G.Adj a₁ b → ¬ G.Adj a₂ b → G.Adj a₂ b' → ¬ G.Adj a₁ b' → False := by
              intro b hb b' hb' a₁ ha₁ a₂ ha₂ ha1b hna2b ha2b' hna1b'
              have ha1S' := (Finset.mem_filter.mp ha₁).1
              have ha2S' := (Finset.mem_filter.mp ha₂).1
              have ⟨ha1y1, hna1y2⟩ := (Finset.mem_filter.mp ha₁).2
              have ⟨ha2y2, hna2y1⟩ := (Finset.mem_filter.mp ha₂).2
              exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
                hy₁B (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb').1 hy₂B
                (hSA (hS'_sub ha1S')) (hSA ha₀S) (hSA (hS'_sub ha2S'))
                ha1y1.symm ha1b.symm (Finset.mem_filter.mp hb).2.symm
                (Finset.mem_filter.mp hb').2.symm ha2b'.symm ha2y2.symm
                (mt G.adj_symm hna₀y1) (mt G.adj_symm hna2y1) (mt G.adj_symm hna2b)
                (mt G.adj_symm hna1b') (mt G.adj_symm hna1y2) (mt G.adj_symm hna₀y2) hfree
            have htriple : ∀ a₁ ∈ P₁, ∀ a₂ ∈ P₂, ∃ b ∈ B₀, G.Adj a₁ b ∧ G.Adj a₂ b := by
              intro a₁ ha₁ a₂ ha₂
              have ha1S := hS'_sub (Finset.mem_filter.mp ha₁).1
              have ha2S := hS'_sub (Finset.mem_filter.mp ha₂).1
              obtain ⟨b₁, hb₁B, ha₀b1, ha1b1⟩ := hcomm a₀ ha₀S a₁ ha1S
              obtain ⟨b₂, hb₂B, ha₀b2, ha2b2⟩ := hcomm a₀ ha₀S a₂ ha2S
              have hb₁ : b₁ ∈ B₀ := Finset.mem_filter.mpr ⟨hb₁B, ha₀b1⟩
              have hb₂ : b₂ ∈ B₀ := Finset.mem_filter.mpr ⟨hb₂B, ha₀b2⟩
              by_cases h21 : G.Adj a₂ b₁
              · exact ⟨b₁, hb₁, ha1b1, h21⟩
              · by_cases h12 : G.Adj a₁ b₂
                · exact ⟨b₂, hb₂, h12, ha2b2⟩
                · exact False.elim (hkey b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂ ha1b1 h21 ha2b2 h12)
            obtain ⟨bstar, hbstar, hmax⟩ :=
              Finset.exists_max_image B₀ (fun b ↦ #(P₁.filter fun a ↦ G.Adj a b)) hB₀_ne
            by_cases hallP1 : ∀ a₁ ∈ P₁, G.Adj a₁ bstar
            · refine ⟨bstar, (Finset.mem_filter.mp hbstar).1, y₂, hy₂B, fun a haS ↦ ?_⟩
              by_cases ha : a = a₀
              · exact Or.inl (ha ▸ (Finset.mem_filter.mp hbstar).2)
              · have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ha, haS⟩
                rcases hdom' a ha' with h1 | h2
                · by_cases h2' : G.Adj a y₂
                  · exact Or.inr h2'
                  · exact Or.inl (hallP1 a (Finset.mem_filter.mpr ⟨ha', h1, h2'⟩))
                · exact Or.inr h2
            · push Not at hallP1
              obtain ⟨a₁', ha₁'P1, hna1'bstar⟩ := hallP1
              have hallP2 : ∀ a₂ ∈ P₂, G.Adj a₂ bstar := by
                intro a₂ ha₂P2
                by_contra hna2bstar
                obtain ⟨b', hb'B₀, ha1'b', ha2b'⟩ := htriple a₁' ha₁'P1 a₂ ha₂P2
                have hsub : P₁.filter (fun a ↦ G.Adj a bstar) ⊂
                    P₁.filter (fun a ↦ G.Adj a b') := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun a ha ↦ ?_, fun hEq ↦ ?_⟩
                  · have haP1 := (Finset.mem_filter.mp ha).1
                    have hab := (Finset.mem_filter.mp ha).2
                    refine Finset.mem_filter.mpr ⟨haP1, ?_⟩
                    by_contra hnab'
                    exact hkey bstar hbstar b' hb'B₀ a haP1 a₂ ha₂P2 hab hna2bstar ha2b' hnab'
                  · have hmem : a₁' ∈ P₁.filter (fun a ↦ G.Adj a b') :=
                      Finset.mem_filter.mpr ⟨ha₁'P1, ha1'b'⟩
                    rw [← hEq] at hmem
                    exact hna1'bstar (Finset.mem_filter.mp hmem).2
                have hlt := Finset.card_lt_card hsub
                have hle := hmax b' hb'B₀
                omega
              refine ⟨y₁, hy₁B, bstar, (Finset.mem_filter.mp hbstar).1, fun a haS ↦ ?_⟩
              by_cases ha : a = a₀
              · exact Or.inr (ha ▸ (Finset.mem_filter.mp hbstar).2)
              · have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ha, haS⟩
                rcases hdom' a ha' with h1 | h2
                · exact Or.inl h1
                · by_cases h1' : G.Adj a y₁
                  · exact Or.inl h1'
                  · exact Or.inr (hallP2 a (Finset.mem_filter.mpr ⟨ha', h2, h1'⟩))

/-- In a finite $P_7$-free bipartite graph `(G, A, B)`, if every pair of vertices in `A` shares a
common neighbor in `B`, then two vertices of `B` dominate `A`. -/
theorem exists_two_dominating_of_p7Free_of_commonNbr {G : SimpleGraph V}
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hA : A.Nonempty)
    (hcomm : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∃ b ∈ B, G.Adj a₁ b ∧ G.Adj a₂ b) :
    ∃ y₁ ∈ B, ∃ y₂ ∈ B, ∀ a ∈ A, G.Adj a y₁ ∨ G.Adj a y₂ := by
  classical
  exact exists_two_dominating_aux hbip hfree #A A rfl Finset.Subset.rfl hA hcomm

end TwoDominating

/-! ### 2. Connected Finset Helpers -/

section ConnectedFinset

/-- A finset `H` is connected in `G` if every two vertices of `H` are reachable within `G.induce H`.
-/
private def IsConnectedFinset (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∀ u (hu : u ∈ H) v (hv : v ∈ H),
    (G.induce (H : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private lemma isConnectedFinset_star [DecidableEq V] {G : SimpleGraph V} {x : V} {S : Finset V}
    (hAdj : ∀ y ∈ S, G.Adj x y) :
    IsConnectedFinset G (insert x S) := by
  have hx : x ∈ insert x S := Finset.mem_insert_self x S
  have hreach_x : ∀ u (hu : u ∈ insert x S),
      (G.induce ((insert x S : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact Reachable.refl _
    · exact Adj.reachable (hAdj u huS).symm
  intro u hu v hv
  exact (hreach_x u hu).trans (hreach_x v hv).symm

private lemma isConnectedFinset_insert [DecidableEq V] {G : SimpleGraph V} {H : Finset V} {v : V}
    (hH : IsConnectedFinset G H) {u₀ : V} (hu₀ : u₀ ∈ H) (hAdj : G.Adj v u₀) :
    IsConnectedFinset G (insert v H) := by
  have hincl : H ⊆ insert v H := Finset.subset_insert v H
  have hmap : ∀ {x y : V} (hx : x ∈ H) (hy : y ∈ H),
      (G.induce (H : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
      (G.induce ((insert v H : Finset V) : Set V)).Reachable ⟨x, hincl hx⟩ ⟨y, hincl hy⟩ := by
    intro x y hx hy ⟨w⟩
    let f : G.induce (H : Set V) →g G.induce ((insert v H : Finset V) : Set V) :=
      { toFun := fun z ↦ ⟨z.val, hincl z.property⟩
        map_rel' := fun h ↦ h }
    exact ⟨w.map f⟩
  have hreach_u0 : ∀ u (hu : u ∈ insert v H),
      (G.induce ((insert v H : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨u₀, hincl hu₀⟩ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huH
    · exact Adj.reachable hAdj
    · exact hmap huH hu₀ (hH u huH u₀ hu₀)
  intro u hu v' hv'
  exact (hreach_u0 u hu).trans (hreach_u0 v' hv').symm

private lemma exists_nbr_in_A_of_connected [DecidableEq V] {G : SimpleGraph V}
    {A B H : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hconn : IsConnectedFinset G H)
    {b : V} (hbH : b ∈ H) (hbB : b ∈ B) (hHA : (H ∩ A).Nonempty) :
    ∃ a ∈ H ∩ A, G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hHA
  have ha₀H : a₀ ∈ H := (Finset.mem_inter.mp ha₀).1
  have ha₀A : a₀ ∈ A := (Finset.mem_inter.mp ha₀).2
  obtain ⟨w⟩ := hconn b hbH a₀ ha₀H
  cases w with
  | nil =>
    exact False.elim (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbip.disjoint) ha₀A hbB)
  | @cons _ z _ hstep _ =>
    have hzA : z.val ∈ A := by
      rcases hbip.mem_of_adj hstep with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact False.elim (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbip.disjoint) h1 hbB)
      · exact h2
    exact ⟨z.val, Finset.mem_inter.mpr ⟨z.property, hzA⟩, hstep.symm⟩

private lemma walk_two_step_mixed [DecidableEq V] {G : SimpleGraph V}
    {A B H : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    {a : V} {u v : ↑(H : Set V)} (w : (G.induce (H : Set V)).Walk u v)
    (huB : u.val ∈ B) (hvB : v.val ∈ B) (hHit : G.Adj a u.val) (hMiss : ¬ G.Adj a v.val) :
    ∃ b₁ ∈ H ∩ B, ∃ b₂ ∈ H ∩ B, ∃ a₁ ∈ H ∩ A,
      G.Adj a b₁ ∧ ¬ G.Adj a b₂ ∧ G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ := by
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  match w with
  | .nil => exact False.elim (hMiss hHit)
  | .cons h₁ .nil =>
    rcases hbip.mem_of_adj h₁ with ⟨h, _⟩ | ⟨_, h⟩
    · exact False.elim (Finset.disjoint_left.mp hAB h huB)
    · exact False.elim (Finset.disjoint_left.mp hAB h hvB)
  | .cons h₁ (.cons h₂ w') =>
    rename_i mid nxt
    have hmidA : mid.val ∈ A := by
      rcases hbip.mem_of_adj h₁ with ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (Finset.disjoint_left.mp hAB h huB)
      · exact h
    have hnxtB : nxt.val ∈ B := by
      rcases hbip.mem_of_adj h₂ with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hAB hmidA h)
    by_cases hnxt : G.Adj a nxt.val
    · exact walk_two_step_mixed hbip w' hnxtB hvB hnxt hMiss
    · exact ⟨u.val, Finset.mem_inter.mpr ⟨u.property, huB⟩,
        nxt.val, Finset.mem_inter.mpr ⟨nxt.property, hnxtB⟩,
        mid.val, Finset.mem_inter.mpr ⟨mid.property, hmidA⟩,
        hHit, hnxt, h₁.symm, h₂⟩

private lemma exists_two_step_in_H_of_mixed [DecidableEq V] {G : SimpleGraph V}
    {A B H : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hconn : IsConnectedFinset G H) {a b_hit b_miss : V}
    (hbhit : b_hit ∈ H ∩ B) (hbmiss : b_miss ∈ H ∩ B)
    (hHit : G.Adj a b_hit) (hMiss : ¬ G.Adj a b_miss) :
    ∃ b₁ ∈ H ∩ B, ∃ b₂ ∈ H ∩ B, ∃ a₁ ∈ H ∩ A,
      G.Adj a b₁ ∧ ¬ G.Adj a b₂ ∧ G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ := by
  obtain ⟨w⟩ := hconn b_hit (Finset.mem_inter.mp hbhit).1 b_miss (Finset.mem_inter.mp hbmiss).1
  exact walk_two_step_mixed hbip w (Finset.mem_inter.mp hbhit).2
    (Finset.mem_inter.mp hbmiss).2 hHit hMiss

end ConnectedFinset

/-! ### 3. Maximal Anticomplete Pair (Level-0 Configuration) -/

section Level0

/-- Level-0 structural partition produced by a maximal disjoint anticomplete pair of connected
subgraphs `(H₁, H₂)` in a prime $P_7$-free bipartite graph `(G, A, B)`. -/
structure Level0Pair [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) where
  /-- Side-`A` vertices of the first connected component `H₁`. -/
  H₁A : Finset V
  /-- Side-`B` vertices of the first connected component `H₁`. -/
  H₁B : Finset V
  /-- Side-`A` vertices of the second connected component `H₂`. -/
  H₂A : Finset V
  /-- Side-`B` vertices of the second connected component `H₂`. -/
  H₂B : Finset V
  /-- Vertices of `A` anticomplete to `H₁B ∪ H₂B`. -/
  rA : Finset V
  /-- Vertices of `B` anticomplete to `H₁A ∪ H₂A`. -/
  rB : Finset V
  /-- Vertices of `A` complete to `H₁B` and mixed on `H₂B`. -/
  M₁A : Finset V
  /-- Vertices of `A` complete to `H₂B` and mixed on `H₁B`. -/
  M₂A : Finset V
  /-- Vertices of `A` complete to `H₁B ∪ H₂B`. -/
  M₁₂A : Finset V
  hH₁A_sub : H₁A ⊆ A
  hH₂A_sub : H₂A ⊆ A
  hR_A_sub : rA ⊆ A
  hM₁A_sub : M₁A ⊆ A
  hM₂A_sub : M₂A ⊆ A
  hM₁₂A_sub : M₁₂A ⊆ A
  hH₁B_sub : H₁B ⊆ B
  hH₂B_sub : H₂B ⊆ B
  hR_B_sub : rB ⊆ B
  hB_cover : ∀ b ∈ B, b ∈ H₁B ∨ b ∈ H₂B ∨ b ∈ rB
  hB_disj_12 : Disjoint H₁B H₂B
  hB_disj_1r : Disjoint H₁B rB
  hB_disj_2r : Disjoint H₂B rB
  hA_cover : ∀ a ∈ A,
    a ∈ H₁A ∨ a ∈ H₂A ∨ a ∈ rA ∨ a ∈ M₁A ∨ a ∈ M₂A ∨ a ∈ M₁₂A
  hH₁A_ne : H₁A.Nonempty
  hH₂A_ne : H₂A.Nonempty
  hH₁B_card : 2 ≤ #H₁B
  hH₂B_card : 2 ≤ #H₂B
  hM₁A_ne : M₁A.Nonempty
  hM₂A_ne : M₂A.Nonempty
  hH₁_disj_M₁ : Disjoint H₁A M₁A
  hH₂_disj_M₁ : Disjoint H₂A M₁A
  hH₁_disj_M₂ : Disjoint H₁A M₂A
  hH₂_disj_M₂ : Disjoint H₂A M₂A
  hH₁B_hit_H₁A : ∀ b ∈ H₁B, ∃ a ∈ H₁A, G.Adj a b
  hH₂B_hit_H₂A : ∀ b ∈ H₂B, ∃ a ∈ H₂A, G.Adj a b
  hH₁A_anti : ∀ a ∈ H₁A, ∀ b ∈ H₂B ∪ rB, ¬ G.Adj a b
  hH₂A_anti : ∀ a ∈ H₂A, ∀ b ∈ H₁B ∪ rB, ¬ G.Adj a b
  hR_A_anti : ∀ a ∈ rA, ∀ b ∈ H₁B ∪ H₂B, ¬ G.Adj a b
  hM₁A_comp_H₁B : ∀ u ∈ M₁A, ∀ b ∈ H₁B, G.Adj u b
  hM₁A_hit_H₂B : ∀ u ∈ M₁A, ∃ b ∈ H₂B, G.Adj u b
  hM₁A_miss_H₂B : ∀ u ∈ M₁A, ∃ b ∈ H₂B, ¬ G.Adj u b
  hM₂A_comp_H₂B : ∀ w ∈ M₂A, ∀ b ∈ H₂B, G.Adj w b
  hM₂A_hit_H₁B : ∀ w ∈ M₂A, ∃ b ∈ H₁B, G.Adj w b
  hM₂A_miss_H₁B : ∀ w ∈ M₂A, ∃ b ∈ H₁B, ¬ G.Adj w b
  hM₁₂A_comp : ∀ m ∈ M₁₂A, ∀ b ∈ H₁B ∪ H₂B, G.Adj m b

/-- Swapping the two connected components `H₁` and `H₂` of a `Level0Pair`. -/
@[expose] def Level0Pair.swap [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (P : Level0Pair G A B) : Level0Pair G A B where
  H₁A := P.H₂A
  H₁B := P.H₂B
  H₂A := P.H₁A
  H₂B := P.H₁B
  rA := P.rA
  rB := P.rB
  M₁A := P.M₂A
  M₂A := P.M₁A
  M₁₂A := P.M₁₂A
  hH₁A_sub := P.hH₂A_sub
  hH₂A_sub := P.hH₁A_sub
  hR_A_sub := P.hR_A_sub
  hM₁A_sub := P.hM₂A_sub
  hM₂A_sub := P.hM₁A_sub
  hM₁₂A_sub := P.hM₁₂A_sub
  hH₁B_sub := P.hH₂B_sub
  hH₂B_sub := P.hH₁B_sub
  hR_B_sub := P.hR_B_sub
  hB_cover := fun b hb ↦ by
    rcases P.hB_cover b hb with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  hB_disj_12 := P.hB_disj_12.symm
  hB_disj_1r := P.hB_disj_2r
  hB_disj_2r := P.hB_disj_1r
  hA_cover := fun a ha ↦ by
    rcases P.hA_cover a ha with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  hH₁A_ne := P.hH₂A_ne
  hH₂A_ne := P.hH₁A_ne
  hH₁B_card := P.hH₂B_card
  hH₂B_card := P.hH₁B_card
  hM₁A_ne := P.hM₂A_ne
  hM₂A_ne := P.hM₁A_ne
  hH₁_disj_M₁ := P.hH₂_disj_M₂
  hH₂_disj_M₁ := P.hH₁_disj_M₂
  hH₁_disj_M₂ := P.hH₂_disj_M₁
  hH₂_disj_M₂ := P.hH₁_disj_M₁
  hH₁B_hit_H₁A := P.hH₂B_hit_H₂A
  hH₂B_hit_H₂A := P.hH₁B_hit_H₁A
  hH₁A_anti := P.hH₂A_anti
  hH₂A_anti := P.hH₁A_anti
  hR_A_anti := fun a ha b hb ↦
    P.hR_A_anti a ha b (by rcases Finset.mem_union.mp hb with h | h <;> simp [h])
  hM₁A_comp_H₁B := P.hM₂A_comp_H₂B
  hM₁A_hit_H₂B := P.hM₂A_hit_H₁B
  hM₁A_miss_H₂B := P.hM₂A_miss_H₁B
  hM₂A_comp_H₂B := P.hM₁A_comp_H₁B
  hM₂A_hit_H₁B := P.hM₁A_hit_H₂B
  hM₂A_miss_H₁B := P.hM₁A_miss_H₂B
  hM₁₂A_comp := fun m hm b hb ↦
    P.hM₁₂A_comp m hm b (by rcases Finset.mem_union.mp hb with h | h <;> simp [h])

/-- Existence of a `Level0Pair` given two vertices `x₀, a₄ ∈ A` with disjoint neighborhoods in `B`
in a prime $P_7$-free bipartite graph with minimum `A`-degree at least `2`. -/
theorem exists_level0Pair [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hfree : G.IsInducedSubgraphFree (pathGraph 7))
    (hprime : IsBipartitePrime G (A : Set V) (B : Set V))
    (hdegA : ∀ a ∈ A, 2 ≤ #(B.filter (G.Adj a)))
    {x₀ a₄ : V} (hx₀A : x₀ ∈ A) (ha₄A : a₄ ∈ A)
    (hdisj : ∀ b ∈ B, ¬ (G.Adj x₀ b ∧ G.Adj a₄ b)) :
    Nonempty (Level0Pair G A B) := by
  classical
  have hAB : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  let H₁₀ := insert x₀ (B.filter (G.Adj x₀))
  let H₂₀ := insert a₄ (B.filter (G.Adj a₄))
  let Valid : Finset V × Finset V → Prop := fun p ↦
    p.1 ⊆ A ∪ B ∧ p.2 ⊆ A ∪ B ∧ Disjoint p.1 p.2 ∧
    (∀ u ∈ p.1, ∀ v ∈ p.2, ¬ G.Adj u v) ∧
    H₁₀ ⊆ p.1 ∧ H₂₀ ⊆ p.2 ∧
    IsConnectedFinset G p.1 ∧ IsConnectedFinset G p.2
  let allPairs := ((A ∪ B).powerset ×ˢ (A ∪ B).powerset).filter Valid
  have hinit_valid : Valid (H₁₀, H₂₀) := by
    have h1sub : H₁₀ ⊆ A ∪ B := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ hx₀A, (Finset.filter_subset _ B).trans Finset.subset_union_right⟩
    have h2sub : H₂₀ ⊆ A ∪ B := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ ha₄A, (Finset.filter_subset _ B).trans Finset.subset_union_right⟩
    have hx₀_ne_a₄ : x₀ ≠ a₄ := by
      intro hEq
      have hpos : (B.filter (G.Adj x₀)).Nonempty :=
        Finset.card_pos.mp (by have := hdegA x₀ hx₀A; omega)
      obtain ⟨b, hb⟩ := hpos
      exact hdisj b (Finset.mem_filter.mp hb).1
        ⟨(Finset.mem_filter.mp hb).2, hEq ▸ (Finset.mem_filter.mp hb).2⟩
    have h12disj : Disjoint H₁₀ H₂₀ := by
      refine Finset.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
      rcases Finset.mem_insert.mp hu1 with rfl | hu1B
      · rcases Finset.mem_insert.mp hu2 with hEq | hu2B
        · exact hx₀_ne_a₄ hEq
        · exact Finset.disjoint_left.mp hAB hx₀A (Finset.mem_filter.mp hu2B).1
      · rcases Finset.mem_insert.mp hu2 with rfl | hu2B
        · exact Finset.disjoint_left.mp hAB ha₄A (Finset.mem_filter.mp hu1B).1
        · exact hdisj u (Finset.mem_filter.mp hu1B).1
            ⟨(Finset.mem_filter.mp hu1B).2, (Finset.mem_filter.mp hu2B).2⟩
    have h12anti : ∀ u ∈ H₁₀, ∀ v ∈ H₂₀, ¬ G.Adj u v := by
      intro u hu1 v hu2 hadj
      rcases Finset.mem_insert.mp hu1 with rfl | hu1B
      · rcases Finset.mem_insert.mp hu2 with rfl | hu2B
        · rcases hbip.mem_of_adj hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
          · exact Finset.disjoint_left.mp hAB ha₄A hvB
          · exact Finset.disjoint_left.mp hAB hx₀A huB
        · exact hdisj v (Finset.mem_filter.mp hu2B).1 ⟨hadj, (Finset.mem_filter.mp hu2B).2⟩
      · rcases Finset.mem_insert.mp hu2 with rfl | hu2B
        · exact hdisj u (Finset.mem_filter.mp hu1B).1 ⟨(Finset.mem_filter.mp hu1B).2, hadj.symm⟩
        · rcases hbip.mem_of_adj hadj with ⟨huA, _⟩ | ⟨_, hvA⟩
          · exact Finset.disjoint_left.mp hAB huA (Finset.mem_filter.mp hu1B).1
          · exact Finset.disjoint_left.mp hAB hvA (Finset.mem_filter.mp hu2B).1
    exact ⟨h1sub, h2sub, h12disj, h12anti, Finset.Subset.rfl, Finset.Subset.rfl,
      isConnectedFinset_star (fun y hy ↦ (Finset.mem_filter.mp hy).2),
      isConnectedFinset_star (fun y hy ↦ (Finset.mem_filter.mp hy).2)⟩
  have hall_ne : allPairs.Nonempty :=
    ⟨(H₁₀, H₂₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hinit_valid.1, Finset.mem_powerset.mpr hinit_valid.2.1⟩,
      hinit_valid⟩⟩
  obtain ⟨⟨H₁, H₂⟩, hmem_max, hmax⟩ :=
    Finset.exists_max_image allPairs (fun p ↦ #p.1 + #p.2) hall_ne
  obtain ⟨hH₁_sub, hH₂_sub, hH_disj, hH_anti, hH₁₀_sub, hH₂₀_sub, hH₁_conn, hH₂_conn⟩ :=
    (Finset.mem_filter.mp hmem_max).2
  -- Maximality: no vertex outside H₁ ∪ H₂ hits exactly one of H₁, H₂.
  have hno_one_H1 : ∀ v ∈ A ∪ B, v ∉ H₁ → v ∉ H₂ →
      (∃ u ∈ H₁, G.Adj v u) → ∃ w ∈ H₂, G.Adj v w := by
    intro v hv hv1 hv2 ⟨u, hu1, hvu⟩
    by_contra hno2
    push Not at hno2
    have hval : Valid (insert v H₁, H₂) := by
      refine ⟨Finset.insert_subset hv hH₁_sub, hH₂_sub,
        Finset.disjoint_insert_left.mpr ⟨hv2, hH_disj⟩, fun x hx y hy ↦ ?_,
        hH₁₀_sub.trans (Finset.subset_insert v H₁), hH₂₀_sub,
        isConnectedFinset_insert hH₁_conn hu1 hvu, hH₂_conn⟩
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hno2 y hy
      · exact hH_anti x hx1 y hy
    have hmem' : (insert v H₁, H₂) ∈ allPairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hval.1, Finset.mem_powerset.mpr hval.2.1⟩,
        hval⟩
    have hle := hmax _ hmem'
    dsimp only at hle
    have hcard : #(insert v H₁) = #H₁ + 1 := Finset.card_insert_of_notMem hv1
    omega
  have hno_one_H2 : ∀ v ∈ A ∪ B, v ∉ H₁ → v ∉ H₂ →
      (∃ w ∈ H₂, G.Adj v w) → ∃ u ∈ H₁, G.Adj v u := by
    intro v hv hv1 hv2 ⟨w, hw2, hvw⟩
    by_contra hno1
    push Not at hno1
    have hval : Valid (H₁, insert v H₂) := by
      refine ⟨hH₁_sub, Finset.insert_subset hv hH₂_sub,
        Finset.disjoint_insert_right.mpr ⟨hv1, hH_disj⟩, fun x hx y hy ↦ ?_,
        hH₁₀_sub, hH₂₀_sub.trans (Finset.subset_insert v H₂),
        hH₁_conn, isConnectedFinset_insert hH₂_conn hw2 hvw⟩
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact fun h ↦ hno1 x hx h.symm
      · exact hH_anti x hx y hy2
    have hmem' : (H₁, insert v H₂) ∈ allPairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hval.1, Finset.mem_powerset.mpr hval.2.1⟩,
        hval⟩
    have hle := hmax _ hmem'
    dsimp only at hle
    have hcard : #(insert v H₂) = #H₂ + 1 := Finset.card_insert_of_notMem hv2
    omega
  let H₁A := H₁ ∩ A
  let H₁B := H₁ ∩ B
  let H₂A := H₂ ∩ A
  let H₂B := H₂ ∩ B
  have hx₀_H₁A : x₀ ∈ H₁A :=
    Finset.mem_inter.mpr ⟨hH₁₀_sub (Finset.mem_insert_self x₀ _), hx₀A⟩
  have ha₄_H₂A : a₄ ∈ H₂A :=
    Finset.mem_inter.mpr ⟨hH₂₀_sub (Finset.mem_insert_self a₄ _), ha₄A⟩
  have hH₁B_card : 2 ≤ #H₁B := by
    have hsub : B.filter (G.Adj x₀) ⊆ H₁B := fun b hb ↦
      Finset.mem_inter.mpr ⟨hH₁₀_sub (Finset.mem_insert_of_mem hb), (Finset.mem_filter.mp hb).1⟩
    exact (hdegA x₀ hx₀A).trans (Finset.card_le_card hsub)
  have hH₂B_card : 2 ≤ #H₂B := by
    have hsub : B.filter (G.Adj a₄) ⊆ H₂B := fun b hb ↦
      Finset.mem_inter.mpr ⟨hH₂₀_sub (Finset.mem_insert_of_mem hb), (Finset.mem_filter.mp hb).1⟩
    exact (hdegA a₄ ha₄A).trans (Finset.card_le_card hsub)
  -- Key Fact 1: No vertex in B \ (H₁B ∪ H₂B) hits both H₁A and H₂A (so M_B = ∅).
  have hR_B_anti : ∀ b ∈ B, b ∉ H₁B → b ∉ H₂B → ∀ a ∈ H₁A ∪ H₂A, ¬ G.Adj a b := by
    intro b hbB hb1 hb2 a ha hadj
    have hbNotH1 : b ∉ H₁ := fun h ↦ hb1 (Finset.mem_inter.mpr ⟨h, hbB⟩)
    have hbNotH2 : b ∉ H₂ := fun h ↦ hb2 (Finset.mem_inter.mpr ⟨h, hbB⟩)
    have hhitBoth : (∃ a₁ ∈ H₁A, G.Adj b a₁) ∧ (∃ a₂ ∈ H₂A, G.Adj b a₂) := by
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · obtain ⟨w, hw2, hbw⟩ := hno_one_H1 b (Finset.mem_union_right _ hbB) hbNotH1 hbNotH2
          ⟨a, (Finset.mem_inter.mp ha1).1, hadj.symm⟩
        have hwA : w ∈ A := by
          rcases hbip.mem_of_adj hbw with ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (Finset.disjoint_left.mp hAB h hbB)
          · exact h
        exact ⟨⟨a, ha1, hadj.symm⟩, ⟨w, Finset.mem_inter.mpr ⟨hw2, hwA⟩, hbw⟩⟩
      · obtain ⟨u, hu1, hbu⟩ := hno_one_H2 b (Finset.mem_union_right _ hbB) hbNotH1 hbNotH2
          ⟨a, (Finset.mem_inter.mp ha2).1, hadj.symm⟩
        have huA : u ∈ A := by
          rcases hbip.mem_of_adj hbu with ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (Finset.disjoint_left.mp hAB h hbB)
          · exact h
        exact ⟨⟨u, Finset.mem_inter.mpr ⟨hu1, huA⟩, hbu⟩, ⟨a, ha2, hadj.symm⟩⟩
    obtain ⟨⟨a₁h, ha₁h, hba1h⟩, ⟨a₂h, ha₂h, hba2h⟩⟩ := hhitBoth
    have hnbx₀ : ¬ G.Adj b x₀ := fun h ↦
      hbNotH1 (hH₁₀_sub (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbB, h.symm⟩)))
    have hnba₄ : ¬ G.Adj b a₄ := fun h ↦
      hbNotH2 (hH₂₀_sub (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbB, h.symm⟩)))
    obtain ⟨a₁, ha₁, a₁', ha₁', b₁, hb₁, hba1, hnba1', hb1a1, hb1a1'⟩ :=
      exists_two_step_in_H_of_mixed hbip.symm hH₁_conn ha₁h hx₀_H₁A hba1h hnbx₀
    obtain ⟨a₂, ha₂, a₂', ha₂', b₂, hb₂, hba2, hnba2', hb2a2, hb2a2'⟩ :=
      exists_two_step_in_H_of_mixed hbip.symm hH₂_conn ha₂h ha₄_H₂A hba2h hnba₄
    exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
      (Finset.mem_inter.mp ha₁').2 (Finset.mem_inter.mp ha₁).2
      (Finset.mem_inter.mp ha₂).2 (Finset.mem_inter.mp ha₂').2
      (Finset.mem_inter.mp hb₁).2 hbB (Finset.mem_inter.mp hb₂).2
      hb1a1'.symm hb1a1.symm hba1.symm hba2.symm hb2a2.symm hb2a2'.symm
      (mt G.adj_symm hnba1')
      (hH_anti a₁' (Finset.mem_inter.mp ha₁').1 b₂ (Finset.mem_inter.mp hb₂).1)
      (hH_anti a₁ (Finset.mem_inter.mp ha₁).1 b₂ (Finset.mem_inter.mp hb₂).1)
      (fun h ↦ hH_anti b₁ (Finset.mem_inter.mp hb₁).1 a₂ (Finset.mem_inter.mp ha₂).1 h.symm)
      (fun h ↦ hH_anti b₁ (Finset.mem_inter.mp hb₁).1 a₂' (Finset.mem_inter.mp ha₂').1 h.symm)
      (mt G.adj_symm hnba2') hfree
  -- Key Fact 2: No vertex in A \ (H₁A ∪ H₂A) is mixed on both H₁B and H₂B.
  have hno_double_mix : ∀ a ∈ A, a ∉ H₁A → a ∉ H₂A →
      (∃ b ∈ H₁B, G.Adj a b) → (∃ b ∈ H₁B, ¬ G.Adj a b) →
      (∃ b ∈ H₂B, G.Adj a b) → (∃ b ∈ H₂B, ¬ G.Adj a b) → False := by
    intro a haA _ _ ⟨b₁h, hb1h, hab1h⟩ ⟨b₁m, hb1m, hnab1m⟩
      ⟨b₂h, hb2h, hab2h⟩ ⟨b₂m, hb2m, hnab2m⟩
    obtain ⟨b₁p, hb1p, b₁m', hb1m', a₁, ha1, hab1p, hnab1m', ha1b1p, ha1b1m⟩ :=
      exists_two_step_in_H_of_mixed hbip hH₁_conn hb1h hb1m hab1h hnab1m
    obtain ⟨b₂p, hb2p, b₂m', hb2m', a₂, ha2, hab2p, hnab2m', ha2b2p, ha2b2m⟩ :=
      exists_two_step_in_H_of_mixed hbip hH₂_conn hb2h hb2m hab2h hnab2m
    exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip.symm
      (Finset.mem_inter.mp hb1m').2 (Finset.mem_inter.mp hb1p).2
      (Finset.mem_inter.mp hb2p).2 (Finset.mem_inter.mp hb2m').2
      (Finset.mem_inter.mp ha1).2 haA (Finset.mem_inter.mp ha2).2
      ha1b1m.symm ha1b1p.symm hab1p.symm hab2p.symm ha2b2p.symm ha2b2m.symm
      (mt G.adj_symm hnab1m')
      (hH_anti b₁m' (Finset.mem_inter.mp hb1m').1 a₂ (Finset.mem_inter.mp ha2).1)
      (hH_anti b₁p (Finset.mem_inter.mp hb1p).1 a₂ (Finset.mem_inter.mp ha2).1)
      (fun h ↦ hH_anti a₁ (Finset.mem_inter.mp ha1).1 b₂p (Finset.mem_inter.mp hb2p).1 h.symm)
      (fun h ↦ hH_anti a₁ (Finset.mem_inter.mp ha1).1 b₂m' (Finset.mem_inter.mp hb2m').1 h.symm)
      (mt G.adj_symm hnab2m') hfree
  let rB := B \ (H₁B ∪ H₂B)
  let A_out := A \ (H₁A ∪ H₂A)
  let rA := A_out.filter fun a ↦ ∀ b ∈ H₁B ∪ H₂B, ¬ G.Adj a b
  let M₁A := A_out.filter fun a ↦
    (∀ b ∈ H₁B, G.Adj a b) ∧ (∃ b ∈ H₂B, G.Adj a b) ∧ (∃ b ∈ H₂B, ¬ G.Adj a b)
  let M₂A := A_out.filter fun a ↦
    (∀ b ∈ H₂B, G.Adj a b) ∧ (∃ b ∈ H₁B, G.Adj a b) ∧ (∃ b ∈ H₁B, ¬ G.Adj a b)
  let M₁₂A := A_out.filter fun a ↦ ∀ b ∈ H₁B ∪ H₂B, G.Adj a b
  have hA_cover : ∀ a ∈ A,
      a ∈ H₁A ∨ a ∈ H₂A ∨ a ∈ rA ∨ a ∈ M₁A ∨ a ∈ M₂A ∨ a ∈ M₁₂A := by
    intro a haA
    by_cases ha1 : a ∈ H₁A
    · exact Or.inl ha1
    · by_cases ha2 : a ∈ H₂A
      · exact Or.inr (Or.inl ha2)
      · have haOut : a ∈ A_out := Finset.mem_sdiff.mpr ⟨haA, by simp [ha1, ha2]⟩
        have haNotH1 : a ∉ H₁ := fun h ↦ ha1 (Finset.mem_inter.mpr ⟨h, haA⟩)
        have haNotH2 : a ∉ H₂ := fun h ↦ ha2 (Finset.mem_inter.mpr ⟨h, haA⟩)
        by_cases hhit1 : ∃ b ∈ H₁B, G.Adj a b
        · have hhit2 : ∃ b ∈ H₂B, G.Adj a b := by
            obtain ⟨b, hb1, hab⟩ := hhit1
            obtain ⟨w, hw2, haw⟩ := hno_one_H1 a (Finset.mem_union_left _ haA) haNotH1 haNotH2
              ⟨b, (Finset.mem_inter.mp hb1).1, hab⟩
            have hwB : w ∈ B := by
              rcases hbip.mem_of_adj haw with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact False.elim (Finset.disjoint_left.mp hAB haA h)
            exact ⟨w, Finset.mem_inter.mpr ⟨hw2, hwB⟩, haw⟩
          by_cases hcomp1 : ∀ b ∈ H₁B, G.Adj a b
          · by_cases hcomp2 : ∀ b ∈ H₂B, G.Adj a b
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr
                ⟨haOut, fun b hb ↦ by
                  rcases Finset.mem_union.mp hb with h | h
                  · exact hcomp1 b h
                  · exact hcomp2 b h⟩)))))
            · push Not at hcomp2
              exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr
                ⟨haOut, hcomp1, hhit2, hcomp2⟩))))
          · push Not at hcomp1
            by_cases hcomp2 : ∀ b ∈ H₂B, G.Adj a b
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr
                ⟨haOut, hcomp2, hhit1, hcomp1⟩)))))
            · push Not at hcomp2
              exact False.elim (hno_double_mix a haA ha1 ha2 hhit1 hcomp1 hhit2 hcomp2)
        · push Not at hhit1
          have hno2 : ∀ b ∈ H₂B, ¬ G.Adj a b := by
            intro b hb2 hab
            obtain ⟨u, hu1, hau⟩ := hno_one_H2 a (Finset.mem_union_left _ haA) haNotH1 haNotH2
              ⟨b, (Finset.mem_inter.mp hb2).1, hab⟩
            have huB : u ∈ B := by
              rcases hbip.mem_of_adj hau with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact False.elim (Finset.disjoint_left.mp hAB haA h)
            exact hhit1 u (Finset.mem_inter.mpr ⟨hu1, huB⟩) hau
          exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨haOut, fun b hb ↦ by
            rcases Finset.mem_union.mp hb with h | h
            · exact hhit1 b h
            · exact hno2 b h⟩)))
  -- Primeness on H₁ forces M₂A nonempty; primeness on H₂ forces M₁A nonempty.
  have hM₂A_ne : M₂A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hUne : ∃ v : V, v ∉ H₁ := ⟨a₄, fun h ↦
      Finset.disjoint_left.mp hH_disj h (Finset.mem_inter.mp ha₄_H₂A).1⟩
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (H₁ : Set V) := by
      refine exists_finset_biModule_of_finset (fun b hbB hbH1 ↦ ?_) (fun a haA haH1 ↦ ?_)
      · right; intro a haA haH1
        by_cases hbH2 : b ∈ H₂B
        · exact hH_anti a haH1 b (Finset.mem_inter.mp hbH2).1
        · exact hR_B_anti b hbB (fun h ↦ hbH1 (Finset.mem_inter.mp h).1) hbH2
            a (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haH1, haA⟩))
      · rcases hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
        · exact False.elim (haH1 (Finset.mem_inter.mp ha1).1)
        · right; intro b hbB hbH1
          exact fun h ↦ hH_anti b hbH1 a (Finset.mem_inter.mp ha2).1 h.symm
        · right; intro b hbB hbH1
          exact (Finset.mem_filter.mp haR).2 b
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hbH1, hbB⟩))
        · left; intro b hbB hbH1
          exact (Finset.mem_filter.mp haM1).2.1 b (Finset.mem_inter.mpr ⟨hbH1, hbB⟩)
        · rw [hemp] at haM2; exact False.elim (Finset.notMem_empty a haM2)
        · left; intro b hbB hbH1
          exact (Finset.mem_filter.mp haM12).2 b
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hbH1, hbB⟩))
    have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime hUne hmod
    rw [Finset.inter_comm] at hB1
    dsimp [H₁B] at hH₁B_card
    omega
  have hM₁A_ne : M₁A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hUne : ∃ v : V, v ∉ H₂ := ⟨x₀, fun h ↦
      Finset.disjoint_left.mp hH_disj (Finset.mem_inter.mp hx₀_H₁A).1 h⟩
    have hmod : G.IsBipartiteBiModule (A : Set V) (B : Set V) (H₂ : Set V) := by
      refine exists_finset_biModule_of_finset (fun b hbB hbH2 ↦ ?_) (fun a haA haH2 ↦ ?_)
      · right; intro a haA haH2
        by_cases hbH1 : b ∈ H₁B
        · exact fun h ↦ hH_anti b (Finset.mem_inter.mp hbH1).1 a haH2 h.symm
        · exact hR_B_anti b hbB hbH1 (fun h ↦ hbH2 (Finset.mem_inter.mp h).1)
            a (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haH2, haA⟩))
      · rcases hA_cover a haA with ha1 | ha2 | haR | haM1 | haM2 | haM12
        · right; intro b hbB hbH2
          exact hH_anti a (Finset.mem_inter.mp ha1).1 b hbH2
        · exact False.elim (haH2 (Finset.mem_inter.mp ha2).1)
        · right; intro b hbB hbH2
          exact (Finset.mem_filter.mp haR).2 b
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbH2, hbB⟩))
        · rw [hemp] at haM1; exact False.elim (Finset.notMem_empty a haM1)
        · left; intro b hbB hbH2
          exact (Finset.mem_filter.mp haM2).2.1 b (Finset.mem_inter.mpr ⟨hbH2, hbB⟩)
        · left; intro b hbB hbH2
          exact (Finset.mem_filter.mp haM12).2 b
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hbH2, hbB⟩))
    have ⟨_, hB1⟩ := finset_card_le_one_of_isBipartitePrime hprime hUne hmod
    rw [Finset.inter_comm] at hB1
    dsimp [H₂B] at hH₂B_card
    omega
  refine ⟨{
    H₁A := H₁A, H₁B := H₁B, H₂A := H₂A, H₂B := H₂B, rA := rA, rB := rB,
    M₁A := M₁A, M₂A := M₂A, M₁₂A := M₁₂A,
    hH₁A_sub := Finset.inter_subset_right,
    hH₂A_sub := Finset.inter_subset_right,
    hR_A_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    hM₁A_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    hM₂A_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    hM₁₂A_sub := (Finset.filter_subset _ _).trans Finset.sdiff_subset,
    hH₁B_sub := Finset.inter_subset_right,
    hH₂B_sub := Finset.inter_subset_right,
    hR_B_sub := Finset.sdiff_subset,
    hB_cover := fun b hbB ↦ by
      by_cases h1 : b ∈ H₁B
      · exact Or.inl h1
      · by_cases h2 : b ∈ H₂B
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hbB, by simp [h1, h2]⟩)),
    hB_disj_12 := Finset.disjoint_left.mpr fun x h1 h2 ↦
      Finset.disjoint_left.mp hH_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1,
    hB_disj_1r := Finset.disjoint_left.mpr fun x h1 hr ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ h1),
    hB_disj_2r := Finset.disjoint_left.mpr fun x h2 hr ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ h2),
    hA_cover := hA_cover,
    hH₁A_ne := ⟨x₀, hx₀_H₁A⟩,
    hH₂A_ne := ⟨a₄, ha₄_H₂A⟩,
    hH₁B_card := hH₁B_card,
    hH₂B_card := hH₂B_card,
    hM₁A_ne := hM₁A_ne,
    hM₂A_ne := hM₂A_ne,
    hH₁_disj_M₁ := Finset.disjoint_left.mpr fun x hx1 hxm ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxm).1).2 (Finset.mem_union_left _ hx1),
    hH₂_disj_M₁ := Finset.disjoint_left.mpr fun x hx2 hxm ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxm).1).2 (Finset.mem_union_right _ hx2),
    hH₁_disj_M₂ := Finset.disjoint_left.mpr fun x hx1 hxm ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxm).1).2 (Finset.mem_union_left _ hx1),
    hH₂_disj_M₂ := Finset.disjoint_left.mpr fun x hx2 hxm ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxm).1).2 (Finset.mem_union_right _ hx2),
    hH₁B_hit_H₁A := fun b hb ↦ exists_nbr_in_A_of_connected hbip hH₁_conn
      (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2 ⟨x₀, hx₀_H₁A⟩,
    hH₂B_hit_H₂A := fun b hb ↦ exists_nbr_in_A_of_connected hbip hH₂_conn
      (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2 ⟨a₄, ha₄_H₂A⟩,
    hH₁A_anti := fun a ha1 b hb ↦ by
      rcases Finset.mem_union.mp hb with hb2 | hbR
      · exact hH_anti a (Finset.mem_inter.mp ha1).1 b (Finset.mem_inter.mp hb2).1
      · have ⟨hbB, hbNot⟩ := Finset.mem_sdiff.mp hbR
        exact hR_B_anti b hbB (fun h ↦ hbNot (Finset.mem_union_left _ h))
          (fun h ↦ hbNot (Finset.mem_union_right _ h)) a (Finset.mem_union_left _ ha1),
    hH₂A_anti := fun a ha2 b hb ↦ by
      rcases Finset.mem_union.mp hb with hb1 | hbR
      · exact fun h ↦ hH_anti b (Finset.mem_inter.mp hb1).1 a (Finset.mem_inter.mp ha2).1 h.symm
      · have ⟨hbB, hbNot⟩ := Finset.mem_sdiff.mp hbR
        exact hR_B_anti b hbB (fun h ↦ hbNot (Finset.mem_union_left _ h))
          (fun h ↦ hbNot (Finset.mem_union_right _ h)) a (Finset.mem_union_right _ ha2),
    hR_A_anti := fun a haR b hb ↦ (Finset.mem_filter.mp haR).2 b hb,
    hM₁A_comp_H₁B := fun u hu ↦ (Finset.mem_filter.mp hu).2.1,
    hM₁A_hit_H₂B := fun u hu ↦ (Finset.mem_filter.mp hu).2.2.1,
    hM₁A_miss_H₂B := fun u hu ↦ (Finset.mem_filter.mp hu).2.2.2,
    hM₂A_comp_H₂B := fun w hw ↦ (Finset.mem_filter.mp hw).2.1,
    hM₂A_hit_H₁B := fun w hw ↦ (Finset.mem_filter.mp hw).2.2.1,
    hM₂A_miss_H₁B := fun w hw ↦ (Finset.mem_filter.mp hw).2.2.2,
    hM₁₂A_comp := fun m hm ↦ (Finset.mem_filter.mp hm).2 }⟩

end Level0

end PaperLib.SimpleGraph
