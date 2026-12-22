module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule

/-!
# Short-Path and Skew-Star Structural Decompositions of Bipartite Graphs

Paper-independent structural theorems for hereditary classes of finite bipartite simple graphs
forbidding short paths, cycles, or the skew star $S_{1,2,3}$, proved under standard Lean axioms:

1. **$(P_6, C_6)$-free connected co-connected bipartite graphs**
   (`SimpleGraph.exists_biModule_of_p6Free_c6Free`): every connected, co-connected $(P_6, C_6)$-free
   bipartite graph on at least $5$ vertices admits a proper nontrivial bipartite bi-module
   constructed from a minimal connected dominating biclique via a directed bi-join.
2. **$P_6$-free bipartite graphs containing $C_6$**
   (`SimpleGraph.hasSameSideSymmDiffLE_two_of_p6Free_of_c6`): every finite $P_6$-free bipartite
   graph containing an induced $C_6$ satisfies `SimpleGraph.HasSameSideSymmDiffLE A B 2`, via
   classification of vertex attachments to the $C_6$ co-matching.
3. **$(P_7, S_{1,2,3})$-free bipartite graphs containing $P_4 + P_2$**
   (`SimpleGraph.exists_biModule_of_p7Free_skewStarFree_of_p4PlusP2`): every finite
   $(P_7, S_{1,2,3})$-free bipartite graph containing a disjoint induced $P_4 + P_2$ admits a
   proper nontrivial bipartite bi-module obtained by extending the $P_4$ and $P_2$ to a maximal
   anticomplete pair of connected subgraphs.

## Main declarations

- `SimpleGraph.exists_biModule_of_p6Free_c6Free`
- `SimpleGraph.hasSameSideSymmDiffLE_two_of_p6Free_of_c6`
- `SimpleGraph.exists_biModule_of_p7Free_skewStarFree_of_p4PlusP2`
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. $(P_6, C_6)$-Free Connected Co-Connected Bipartite Graphs -/

section P6C6Free

private lemma walk_induce_of_subset {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : S} (p : (G.induce S).Walk u v) :
    (G.induce T).Reachable ⟨u.val, hST u.property⟩ ⟨v.val, hST v.property⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    exact (Adj.reachable (show
        (G.induce T).Adj ⟨a.val, hST a.property⟩ ⟨b.val, hST b.property⟩ from hab)).trans ih

private lemma connected_induce_insert {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {z c : V} (hc : c ∈ S) (hzc : G.Adj z c) :
    (G.induce (insert z S)).Connected := by
  have hsub : S ⊆ insert z S := Set.subset_insert z S
  have hcz : (G.induce (insert z S)).Reachable ⟨z, Set.mem_insert z S⟩ ⟨c, hsub hc⟩ :=
    Adj.reachable (show G.Adj z c from hzc)
  refine ⟨fun u v ↦ ?_⟩
  have hreach_c : ∀ x : (insert z S : Set V),
      (G.induce (insert z S)).Reachable x ⟨c, hsub hc⟩ := fun x ↦ by
    rcases x with ⟨x, rfl | hxS⟩
    · exact hcz
    · exact walk_induce_of_subset hsub (hS ⟨x, hxS⟩ ⟨c, hc⟩).some
  exact (hreach_c u).trans (hreach_c v).symm

private lemma connected_induce_univ {G : SimpleGraph V} (hconn : G.Connected) :
    (G.induce (Set.univ : Set V)).Connected := by
  have : Nonempty (Set.univ : Set V) := ⟨⟨hconn.nonempty.some, trivial⟩⟩
  have hwalk : ∀ {a b : V}, G.Walk a b →
      (G.induce (Set.univ : Set V)).Reachable ⟨a, trivial⟩ ⟨b, trivial⟩ := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      exact (Adj.reachable
        (show (G.induce Set.univ).Adj ⟨x, trivial⟩ ⟨y, trivial⟩ from hxy)).trans ih
  exact ⟨fun u v ↦ hwalk (hconn u.val v.val).some⟩

private lemma exists_outside_neighbor_of_min_connDom [Finite V] {G : SimpleGraph V} {D : Set V}
    (hconn : (G.induce D).Connected)
    (hdom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d)
    (hmin : ∀ D' : Set V, (G.induce D').Connected → (∀ v ∉ D', ∃ d ∈ D', G.Adj v d) →
      D.ncard ≤ D'.ncard)
    {d₀ d₁ d₂ d₃ : V} (hd₀ : d₀ ∈ D) (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hd₃ : d₃ ∈ D)
    (h01 : G.Adj d₀ d₁) (h12 : G.Adj d₁ d₂) (h23 : G.Adj d₂ d₃)
    (hne01 : d₀ ≠ d₁) (hne02 : d₀ ≠ d₂) (hne03 : d₀ ≠ d₃) :
    ∃ x : V, G.Adj x d₀ ∧ ¬ G.Adj x d₁ ∧ ¬ G.Adj x d₂ ∧ ¬ G.Adj x d₃ := by
  let D' := D \ {d₀}
  have hd₁' : d₁ ∈ D' := ⟨hd₁, hne01.symm⟩
  have hd₂' : d₂ ∈ D' := ⟨hd₂, hne02.symm⟩
  have hd₃' : d₃ ∈ D' := ⟨hd₃, hne03.symm⟩
  by_cases hD' : (G.induce D').Connected
  · have hlt : D'.ncard < D.ncard := by
      have hsub : D' ⊂ D := ⟨Set.sdiff_subset, fun h ↦ (h hd₀).2 rfl⟩
      exact Set.ncard_lt_ncard hsub (Set.toFinite D)
    have hnotdom : ¬ ∀ v ∉ D', ∃ d ∈ D', G.Adj v d := fun h ↦
      Nat.not_lt.mpr (hmin D' hD' h) hlt
    push Not at hnotdom
    obtain ⟨x, hxD', hxno⟩ := hnotdom
    have hxd₀ : x ≠ d₀ := fun h ↦ hxno d₁ hd₁' (h ▸ h01)
    have hxD : x ∉ D := fun hx ↦ hxD' ⟨hx, hxd₀⟩
    obtain ⟨d, hdD, hxd⟩ := hdom x hxD
    have hdd₀ : d = d₀ := by_contra fun hne ↦ hxno d ⟨hdD, hne⟩ hxd
    exact ⟨x, hdd₀ ▸ hxd, hxno d₁ hd₁', hxno d₂ hd₂', hxno d₃ hd₃'⟩
  · let H := G.induce D'
    have : Nonempty D' := ⟨⟨d₁, hd₁'⟩⟩
    have hex : ∃ u : D', ¬ H.Reachable ⟨d₁, hd₁'⟩ u := by
      by_contra hall
      push Not at hall
      exact hD' ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
    obtain ⟨u, hu⟩ := hex
    obtain ⟨p⟩ := hconn ⟨u.val, u.property.1⟩ ⟨d₀, hd₀⟩
    have hwalk : ∀ {v w : D} (q : (G.induce D).Walk v w), w.val = d₀ → (hv : v.val ∈ D') →
        ¬ H.Reachable ⟨d₁, hd₁'⟩ ⟨v.val, hv⟩ →
        ∃ x : D', ¬ H.Reachable ⟨d₁, hd₁'⟩ x ∧ G.Adj x.val d₀ := by
      intro v w q
      induction q with
      | nil => intro hw hv _; exact False.elim (hv.2 hw)
      | @cons a b c hab q' ih =>
        intro hc ha hna
        by_cases hbd : b.val = d₀
        · exact ⟨⟨a.val, ha⟩, hna, hbd ▸ hab⟩
        · have hb' : b.val ∈ D' := ⟨b.property, hbd⟩
          have hnb : ¬ H.Reachable ⟨d₁, hd₁'⟩ ⟨b.val, hb'⟩ := fun hrb ↦
            hna (hrb.trans (Adj.reachable (show H.Adj ⟨b.val, hb'⟩ ⟨a.val, ha⟩ from hab.symm)))
          exact ih hc hb' hnb
    obtain ⟨x, hnx, hxd₀⟩ := hwalk p rfl u.property hu
    have hr12 : H.Reachable ⟨d₁, hd₁'⟩ ⟨d₂, hd₂'⟩ :=
      Adj.reachable (show H.Adj ⟨d₁, hd₁'⟩ ⟨d₂, hd₂'⟩ from h12)
    have hr13 : H.Reachable ⟨d₁, hd₁'⟩ ⟨d₃, hd₃'⟩ :=
      hr12.trans (Adj.reachable (show H.Adj ⟨d₂, hd₂'⟩ ⟨d₃, hd₃'⟩ from h23))
    refine ⟨x.val, hxd₀, ?_, ?_, ?_⟩
    · exact fun h ↦ hnx (Adj.reachable (show H.Adj ⟨d₁, hd₁'⟩ x from h.symm))
    · exact fun h ↦ hnx (hr12.trans (Adj.reachable (show H.Adj ⟨d₂, hd₂'⟩ x from h.symm)))
    · exact fun h ↦ hnx (hr13.trans (Adj.reachable (show H.Adj ⟨d₃, hd₃'⟩ x from h.symm)))

private lemma complete_on_min_connDom [Finite V] {G : SimpleGraph V} {A B D : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    (hC6 : G.IsInducedSubgraphFree (cycleGraph 6))
    (hconn : (G.induce D).Connected)
    (hdom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d)
    (hmin : ∀ D' : Set V, (G.induce D').Connected → (∀ v ∉ D', ∃ d ∈ D', G.Adj v d) →
      D.ncard ≤ D'.ncard) :
    ∀ a ∈ A ∩ D, ∀ b ∈ B ∩ D, G.Adj a b := by
  have hnoP4 : ∀ {d₀ d₁ d₂ d₃ : V},
      d₀ ∈ A → d₂ ∈ A → d₁ ∈ B → d₃ ∈ B →
      d₀ ∈ D → d₁ ∈ D → d₂ ∈ D → d₃ ∈ D →
      G.Adj d₀ d₁ → G.Adj d₁ d₂ → G.Adj d₂ d₃ → ¬ G.Adj d₀ d₃ → False := by
    intro d₀ d₁ d₂ d₃ ha₀ ha₂ hb₁ hb₃ hd₀ hd₁ hd₂ hd₃ h01 h12 h23 hn03
    have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun _ hx _ hy h ↦
      Set.disjoint_left.mp hbip.disjoint hx (h ▸ hy)
    have h02 : d₀ ≠ d₂ := fun h ↦ hn03 (h ▸ h23)
    have h13 : d₁ ≠ d₃ := fun h ↦ hn03 (h ▸ h01)
    obtain ⟨x₀, hx₀0, hnx₀1, hnx₀2, hnx₀3⟩ :=
      exists_outside_neighbor_of_min_connDom hconn hdom hmin hd₀ hd₁ hd₂ hd₃
        h01 h12 h23 (hAB _ ha₀ _ hb₁) h02 (hAB _ ha₀ _ hb₃)
    obtain ⟨x₃, hx₃3, hnx₃2, hnx₃1, hnx₃0⟩ :=
      exists_outside_neighbor_of_min_connDom hconn hdom hmin hd₃ hd₂ hd₁ hd₀
        h23.symm h12.symm h01.symm (hAB _ ha₂ _ hb₃).symm h13.symm (hAB _ ha₀ _ hb₃).symm
    have hx₀B : x₀ ∈ B := hbip.mem_right_of_adj ha₀ hx₀0.symm
    have hx₃A : x₃ ∈ A := hbip.mem_left_of_adj hb₃ hx₃3.symm
    by_cases hxx : G.Adj x₃ x₀
    · exact not_isInducedSubgraphFree_cycleSix_of_bipartite_witness hbip
        hx₃A ha₂ ha₀ hb₃ hb₁ hx₀B
        hx₃3 h23 h12.symm h01 hx₀0.symm hxx hnx₃1 (mt G.adj_symm hnx₀2) hn03 hC6
    · exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
        hx₃A ha₂ ha₀ hb₃ hb₁ hx₀B
        hx₃3 h23 h12.symm h01 hx₀0.symm hnx₃1 hxx (mt G.adj_symm hnx₀2) hn03 hP6
  intro a ⟨haA, haD⟩ b ⟨hbB, hbD⟩
  classical
  have hex : ∃ n : ℕ, ∃ p : (G.induce D).Walk ⟨a, haD⟩ ⟨b, hbD⟩, p.length = n := by
    obtain ⟨p⟩ := hconn ⟨a, haD⟩ ⟨b, hbD⟩
    exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hpmin : ∀ q : (G.induce D).Walk ⟨a, haD⟩ ⟨b, hbD⟩, Nat.find hex ≤ q.length :=
    fun q ↦ Nat.find_min' hex ⟨q, rfl⟩
  cases p with
  | nil => exact False.elim (Set.disjoint_left.mp hbip.disjoint haA hbB)
  | @cons _ v₁ _ h01 q₁ =>
    cases q₁ with
    | nil => exact h01
    | @cons _ v₂ _ h12 q₂ =>
      have hv₁B : v₁.val ∈ B := hbip.mem_right_of_adj haA h01
      cases q₂ with
      | nil => exact False.elim (hbip.not_adj_of_mem_right hv₁B hbB h12)
      | @cons _ v₃ _ h23 q₃ =>
        have hv₂A : v₂.val ∈ A := hbip.mem_left_of_adj hv₁B h12
        have hv₃B : v₃.val ∈ B := hbip.mem_right_of_adj hv₂A h23
        have hn03 : ¬ G.Adj a v₃.val := fun h03 ↦ by
          have hle := hpmin (Walk.cons (show (G.induce D).Adj ⟨a, haD⟩ v₃ from h03) q₃)
          simp only [Walk.length_cons] at hp hle
          omega
        exact False.elim (hnoP4 haA hv₂A hv₁B hv₃B haD v₁.property v₂.property v₃.property h01 h12
            h23 hn03)

private lemma nonempty_inter_left_of_dom {G : SimpleGraph V} {A B D : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ) (hcard : 5 ≤ Nat.card V)
    (hcoconn : (G.bipartiteComplOn A B).Connected)
    (hconn : (G.induce D).Connected) (hdom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d) :
    (A ∩ D).Nonempty := by
  by_contra hAE
  rw [Set.not_nonempty_iff_eq_empty] at hAE
  have hDB : D ⊆ B := fun d hd ↦ by
    have : d ∈ A ∪ B := by rw [huniv]; trivial
    exact this.elim (fun hdA ↦ False.elim (by
      have : d ∈ A ∩ D := ⟨hdA, hd⟩
      rw [hAE] at this; exact this)) id
  obtain ⟨⟨u, huD⟩⟩ := hconn.nonempty
  have hD_eq : ∀ d ∈ D, d = u := fun d hd ↦ by
    obtain ⟨p⟩ := hconn ⟨d, hd⟩ ⟨u, huD⟩
    cases p with
    | nil => rfl
    | @cons _ v _ huv _ => exact False.elim (hbip.not_adj_of_mem_right (hDB hd)
        (hDB v.property) huv)
  obtain ⟨v, hvu⟩ : ∃ v : V, v ≠ u := by
    by_contra hall
    push Not at hall
    have huniq : (Set.univ : Set V) = {u} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨trivial, fun x _ ↦ hall x⟩
    have h1 : Nat.card V = 1 := by rw [← Set.ncard_univ, huniq, Set.ncard_singleton]
    omega
  obtain ⟨p⟩ := hcoconn u v
  cases p with
  | nil => exact hvu rfl
  | @cons _ w _ huw _ =>
    rw [bipartiteComplOn_adj] at huw
    have hwD : w ∉ D := fun hw ↦ huw.1 (hD_eq w hw).symm
    obtain ⟨d, hdD, hwd⟩ := hdom w hwD
    rw [hD_eq d hdD] at hwd
    exact huw.2.2 hwd.symm

private lemma claimB_of_p6Free_c6Free {G : SimpleGraph V} {A B A_K B_K : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    (hC6 : G.IsInducedSubgraphFree (cycleGraph 6))
    (hAK : A_K ⊆ A) (hBK : B_K ⊆ B)
    (hcomp : ∀ a ∈ A_K, ∀ b ∈ B_K, G.Adj a b)
    {a a₁ a₂ b w y₀ : V} (ha : a ∈ A) (hb : b ∈ B) (hw : w ∈ B)
    (ha₁ : a₁ ∈ A_K) (ha₂ : a₂ ∈ A_K) (hy₀ : y₀ ∈ B_K)
    (hab : G.Adj a b) (ha₂b : G.Adj a₂ b) (hna₁b : ¬ G.Adj a₁ b)
    (ha₁w : G.Adj a₁ w) (hnay₀ : ¬ G.Adj a y₀) :
    G.Adj a₂ w := by
  by_contra hna₂w
  by_cases haw : G.Adj a w
  · exact not_isInducedSubgraphFree_cycleSix_of_bipartite_witness hbip
      ha (hAK ha₂) (hAK ha₁) hb (hBK hy₀) hw
      hab ha₂b (hcomp a₂ ha₂ y₀ hy₀) (hcomp a₁ ha₁ y₀ hy₀) ha₁w haw hnay₀ hna₂w hna₁b hC6
  · exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
      ha (hAK ha₂) (hAK ha₁) hb (hBK hy₀) hw
      hab ha₂b (hcomp a₂ ha₂ y₀ hy₀) (hcomp a₁ ha₁ y₀ hy₀) ha₁w hnay₀ haw hna₂w hna₁b hP6

/-- Every finite connected, co-connected $(P_6, C_6)$-free bipartite graph on at least `5` vertices
admits a proper nontrivial bipartite bi-module with at least `2` vertices on one side. -/
theorem exists_biModule_of_p6Free_c6Free
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hcard : 5 ≤ Nat.card V)
    (hconn : G.Connected) (hcoconn : (G.bipartiteComplOn A B).Connected)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    (hC6 : G.IsInducedSubgraphFree (cycleGraph 6)) :
    ∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
      (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard) := by
  classical
  have hexD : ∃ n : ℕ, ∃ D : Set V,
      (G.induce D).Connected ∧ (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) ∧ D.ncard = n :=
    ⟨(Set.univ : Set V).ncard, Set.univ, connected_induce_univ hconn,
      fun _ hv ↦ False.elim (hv trivial), rfl⟩
  obtain ⟨D, hDconn, hDdom, hDcard⟩ := Nat.find_spec hexD
  have hDmin : ∀ D' : Set V, (G.induce D').Connected → (∀ v ∉ D', ∃ d ∈ D', G.Adj v d) →
      D.ncard ≤ D'.ncard := fun D' h1 h2 ↦ hDcard.symm ▸ Nat.find_min' hexD ⟨D', h1, h2, rfl⟩
  have hDcomp := complete_on_min_connDom hbip hP6 hC6 hDconn hDdom hDmin
  have hAD_ne : (A ∩ D).Nonempty :=
    nonempty_inter_left_of_dom hbip huniv hcard hcoconn hDconn hDdom
  have hBD_ne : (B ∩ D).Nonempty :=
    nonempty_inter_left_of_dom hbip.symm (Set.union_comm A B ▸ huniv) hcard
      (bipartiteComplOn_comm G A B ▸ hcoconn) hDconn hDdom
  let ValidK (A_K B_K : Set V) : Prop :=
    A_K ⊆ A ∧ B_K ⊆ B ∧ A ∩ D ⊆ A_K ∧ B ∩ D ⊆ B_K ∧ ∀ a ∈ A_K, ∀ b ∈ B_K, G.Adj a b
  have hexK : ∃ m : ℕ, ∃ P : Set V × Set V,
      ValidK P.1 P.2 ∧ Nat.card V - (P.1.ncard + P.2.ncard) = m :=
    ⟨Nat.card V - ((A ∩ D).ncard + (B ∩ D).ncard), (A ∩ D, B ∩ D),
      ⟨Set.inter_subset_left, Set.inter_subset_left, Set.Subset.rfl, Set.Subset.rfl, hDcomp⟩, rfl⟩
  obtain ⟨⟨A_K, B_K⟩, ⟨hAK, hBK, hADK, hBDK, hKcomp⟩, hKmin_eq⟩ := Nat.find_spec hexK
  have hKsum_le : ∀ {X Y : Set V}, X ⊆ A → Y ⊆ B → X.ncard + Y.ncard ≤ Nat.card V :=
    fun {X Y} hX hY ↦ by
      rw [← Set.ncard_union_eq (hbip.disjoint.mono hX hY) (Set.toFinite X) (Set.toFinite Y),
        ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hKmax : ∀ {X Y : Set V}, ValidK X Y → X.ncard + Y.ncard ≤ A_K.ncard + B_K.ncard :=
    fun {X Y} hV ↦ by
      have h1 : Nat.card V - (A_K.ncard + B_K.ncard) ≤ Nat.card V - (X.ncard + Y.ncard) :=
        hKmin_eq.symm ▸ Nat.find_min' hexK ⟨(X, Y), hV, rfl⟩
      have h2 := hKsum_le hAK hBK
      have h3 := hKsum_le hV.1 hV.2.1
      omega
  have hAK_ne : A_K.Nonempty := hAD_ne.mono hADK
  have hBK_ne : B_K.Nonempty := hBD_ne.mono hBDK
  let A' := A \ A_K
  let B' := B \ B_K
  have hA'_nonadj : ∀ a ∈ A', ∃ y ∈ B_K, ¬ G.Adj a y := fun a ⟨haA, haAK⟩ ↦ by
    by_contra hall
    push Not at hall
    have hV : ValidK (insert a A_K) B_K :=
      ⟨Set.insert_subset haA hAK, hBK, hADK.trans (Set.subset_insert _ _), hBDK,
        fun x hx y hy ↦ hx.elim (fun h ↦ h ▸ hall y hy) (fun hx' ↦ hKcomp x hx' y hy)⟩
    have hle := hKmax hV
    rw [Set.ncard_insert_of_notMem haAK (Set.toFinite A_K)] at hle
    omega
  have hB'_adj : ∀ b ∈ B', ∃ a ∈ A_K, G.Adj a b := fun b ⟨hbB, hbBK⟩ ↦ by
    have hbD : b ∉ D := fun h ↦ hbBK (hBDK ⟨hbB, h⟩)
    obtain ⟨d, hdD, hbd⟩ := hDdom b hbD
    exact ⟨d, hADK ⟨hbip.mem_left_of_adj hbB hbd, hdD⟩, hbd.symm⟩
  let B_edge : Set V := {b ∈ B' | ∃ a ∈ A', G.Adj a b}
  by_cases hBe : B_edge.Nonempty
  · have hexB0 : ∃ n : ℕ, ∃ b ∈ B_edge, (A_K ∩ G.neighborSet b).ncard = n := by
      obtain ⟨b, hb⟩ := hBe
      exact ⟨(A_K ∩ G.neighborSet b).ncard, b, hb, rfl⟩
    obtain ⟨b₀, hb₀, hb₀card⟩ := Nat.find_spec hexB0
    have hb₀min : ∀ b ∈ B_edge,
        (A_K ∩ G.neighborSet b₀).ncard ≤ (A_K ∩ G.neighborSet b).ncard :=
      fun b hb ↦ hb₀card.symm ▸ Nat.find_min' hexB0 ⟨b, hb, rfl⟩
    obtain ⟨a₀, ha₀', ha₀b₀⟩ := hb₀.2
    obtain ⟨y₀, hy₀BK, hna₀y₀⟩ := hA'_nonadj a₀ ha₀'
    let A_hi : Set V := {a ∈ A_K | G.Adj a b₀}
    let A_lo : Set V := A_K \ A_hi
    let B_lo : Set V := {b ∈ B' | ∃ a ∈ A_lo, G.Adj a b}
    let B_hi : Set V := B' \ B_lo
    let A₁ : Set V := A_hi
    let B₁ : Set V := B_hi \ B_edge
    have hA₁_sub : A₁ ⊆ A := fun _ hx ↦ hAK hx.1
    have hB₁_sub : B₁ ⊆ B := fun _ hx ↦ hx.1.1.1
    have hne₁ : (A₁ ∪ B₁).Nonempty := by
      obtain ⟨a₂, ha₂AK, ha₂b₀⟩ := hB'_adj b₀ hb₀.1
      exact ⟨a₂, Or.inl ⟨ha₂AK, ha₂b₀⟩⟩
    have hne₂ : ((A \ A₁) ∪ (B \ B₁)).Nonempty := by
      obtain ⟨y, hyBK⟩ := hBK_ne
      exact ⟨y, Or.inr ⟨hBK hyBK, fun hy ↦ hy.1.1.2 hyBK⟩⟩
    refine exists_proper_nontrivial_biModule_of_bijoin hbip.disjoint huniv hcard
      hA₁_sub hB₁_sub hne₁ hne₂ ?_ ?_
    · intro a ⟨haAK, hab₀⟩ b ⟨hbB, hbB₁⟩
      by_cases hbBK : b ∈ B_K
      · exact hKcomp a haAK b hbBK
      · have hb' : b ∈ B' := ⟨hbB, hbBK⟩
        by_cases hbLo : b ∈ B_lo
        · obtain ⟨a₁, ⟨ha₁AK, hna₁b₀⟩, ha₁b⟩ := hbLo.2
          exact claimB_of_p6Free_c6Free hbip hP6 hC6 hAK hBK hKcomp
            ha₀'.1 hb₀.1.1 hbB ha₁AK haAK hy₀BK ha₀b₀ hab₀
            (fun h ↦ hna₁b₀ ⟨ha₁AK, h⟩) ha₁b hna₀y₀
        · have hbEdge : b ∈ B_edge := by_contra fun hn ↦ hbB₁ ⟨⟨hb', hbLo⟩, hn⟩
          have hsub : A_K ∩ G.neighborSet b ⊆ A_K ∩ G.neighborSet b₀ := by
            intro x ⟨hxAK, hxb⟩
            refine ⟨hxAK, ?_⟩
            by_contra hnx
            exact hbLo ⟨hb', x, ⟨hxAK, fun h ↦ hnx h.2.symm⟩, hxb.symm⟩
          have heq := Set.eq_of_subset_of_ncard_le hsub (hb₀min b hbEdge) (Set.toFinite _)
          have ha_mem : a ∈ A_K ∩ G.neighborSet b := heq.symm ▸ ⟨haAK, hab₀.symm⟩
          exact ha_mem.2.symm
    · intro a ⟨haA, haA₁⟩ b ⟨⟨hb', hbLo⟩, hbEdge⟩ hadj
      by_cases haAK : a ∈ A_K
      · exact hbLo ⟨hb', a, ⟨haAK, haA₁⟩, hadj⟩
      · exact hbEdge ⟨hb', a, ⟨haA, haAK⟩, hadj⟩
  · refine exists_proper_nontrivial_biModule_of_bijoin (B₁ := B') hbip.disjoint huniv hcard
      hAK Set.sdiff_subset (hAK_ne.mono Set.subset_union_left) ?_ ?_ ?_
    · obtain ⟨y, hyBK⟩ := hBK_ne
      exact ⟨y, Or.inr ⟨hBK hyBK, fun h ↦ h.2 hyBK⟩⟩
    · intro a haAK b ⟨hbB, hbB'⟩
      have hbBK : b ∈ B_K := by_contra fun hn ↦ hbB' ⟨hbB, hn⟩
      exact hKcomp a haAK b hbBK
    · intro a haA' b hbB' hadj
      exact hBe ⟨b, hbB', a, haA', hadj⟩

end P6C6Free

/-! ### 2. $P_6$-Free Bipartite Graphs Containing $C_6$ -/

section P6FreeOfC6

private lemma attachment_of_comatching3 {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    {a b : Fin 3 → V} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hadj : ∀ i j : Fin 3, G.Adj (a i) (b j) ↔ i ≠ j)
    {x : V} (hx : x ∈ A) :
    (∀ j, G.Adj x (b j)) ∨ (∀ j, ¬ G.Adj x (b j)) ∨
      ∃ i : Fin 3, ∀ j, G.Adj x (b j) ↔ j ≠ i := by
  have hforb : ∀ {j₁ j₂ j₃ : Fin 3}, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      ¬ G.Adj x (b j₁) → ¬ G.Adj x (b j₂) → G.Adj x (b j₃) → False :=
    fun {j₁ j₂ j₃} h12 h13 h23 hn1 hn2 h3 ↦
      not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
        hx (ha j₁) (ha j₃) (hb j₃) (hb j₂) (hb j₁)
        h3 ((hadj j₁ j₃).mpr h13) ((hadj j₁ j₂).mpr h12)
        ((hadj j₃ j₂).mpr h23.symm) ((hadj j₃ j₁).mpr h13.symm)
        hn2 hn1 (mt (hadj j₁ j₁).mp (not_not.mpr rfl))
        (mt (hadj j₃ j₃).mp (not_not.mpr rfl)) hP6
  by_cases h0 : G.Adj x (b 0) <;> by_cases h1 : G.Adj x (b 1) <;> by_cases h2 : G.Adj x (b 2)
  · exact Or.inl fun j ↦ by fin_cases j <;> assumption
  · exact Or.inr (Or.inr ⟨2, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩)
  · exact Or.inr (Or.inr ⟨1, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩)
  · exact False.elim (hforb (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide) h1 h2 h0)
  · exact Or.inr (Or.inr ⟨0, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩)
  · exact False.elim (hforb (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) h0 h2 h1)
  · exact False.elim (hforb (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) h0 h1 h2)
  · exact Or.inr (Or.inl fun j ↦ by fin_cases j <;> assumption)

private lemma exists_other_two_fin3 (i : Fin 3) :
    ∃ j r : Fin 3, j ≠ i ∧ r ≠ i ∧ r ≠ j := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma exists_third_fin3 {i j : Fin 3} (hij : j ≠ i) :
    ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim (hij rfl)
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

private lemma falseTwin_of_comatching3 {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    {a b : Fin 3 → V} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hadj : ∀ i j : Fin 3, G.Adj (a i) (b j) ↔ i ≠ j)
    {i : Fin 3} {y : V} (hyB : y ∈ B) (hy : ∀ r, G.Adj (a r) y ↔ r ≠ i) :
    ∀ x ∈ A, G.Adj x y ↔ G.Adj x (b i) := by
  intro x hxA
  rcases attachment_of_comatching3 hbip hP6 ha hb hadj hxA with hall | hnone | ⟨j, hj⟩
  · refine iff_of_true ?_ (hall i)
    by_contra hnxy
    obtain ⟨j, _, hji, _, _⟩ := exists_other_two_fin3 i
    exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
      (ha i) hxA (ha j) (hb j) (hb i) hyB
      ((hadj i j).mpr hji.symm) (hall j) (hall i) ((hadj j i).mpr hji) ((hy j).mpr hji)
      (mt (hadj i i).mp (not_not.mpr rfl)) (mt (hy i).mp (not_not.mpr rfl))
      hnxy (mt (hadj j j).mp (not_not.mpr rfl)) hP6
  · refine iff_of_false ?_ (hnone i)
    intro hxy
    obtain ⟨j, r, hji, hri, hrj⟩ := exists_other_two_fin3 i
    exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
      hxA (ha j) (ha i) hyB (hb r) (hb j)
      hxy ((hy j).mpr hji) ((hadj j r).mpr hrj.symm)
      ((hadj i r).mpr hri.symm) ((hadj i j).mpr hji.symm)
      (hnone r) (hnone j) (mt (hadj j j).mp (not_not.mpr rfl))
      (mt (hy i).mp (not_not.mpr rfl)) hP6
  · by_cases hji : j = i
    · subst hji
      refine iff_of_false ?_ (mt (hj j).mp (not_not.mpr rfl))
      intro hxy
      obtain ⟨k, _, hkj, _, _⟩ := exists_other_two_fin3 j
      exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
        (ha j) hxA (ha k) (hb k) hyB (hb j)
        ((hadj j k).mpr hkj.symm) ((hj k).mpr hkj) hxy ((hy k).mpr hkj) ((hadj k j).mpr hkj)
        (mt (hy j).mp (not_not.mpr rfl)) (mt (hadj j j).mp (not_not.mpr rfl))
        (mt (hj j).mp (not_not.mpr rfl)) (mt (hadj k k).mp (not_not.mpr rfl)) hP6
    · refine iff_of_true ?_ ((hj i).mpr (Ne.symm hji))
      by_contra hnxy
      obtain ⟨r, hri, hrj⟩ := exists_third_fin3 hji
      exact not_isInducedSubgraphFree_pathSix_of_bipartite_witness hbip
        hxA (ha i) (ha r) (hb r) (hb j) hyB
        ((hj r).mpr hrj) ((hadj i r).mpr hri.symm) ((hadj i j).mpr (Ne.symm hji))
        ((hadj r j).mpr hrj) ((hy r).mpr hri)
        (mt (hj j).mp (not_not.mpr rfl)) hnxy (mt (hy i).mp (not_not.mpr rfl))
        (mt (hadj r r).mp (not_not.mpr rfl)) hP6

private lemma hasSameSideSymmDiffLE_two_of_comatching3 [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    {a b : Fin 3 → V} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hadj : ∀ i j : Fin 3, G.Adj (a i) (b j) ↔ i ≠ j) :
    G.HasSameSideSymmDiffLE A B 2 := by
  by_cases htw0 : ∃ y ∈ B, y ≠ b 0 ∧ ∀ r, G.Adj (a r) y ↔ r ≠ 0
  · obtain ⟨y, hyB, hne, hy⟩ := htw0
    exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hne hyB (hb 0) fun x hx ↦ by
      rw [G.adj_comm (u := y), G.adj_comm (u := b 0)]
      exact falseTwin_of_comatching3 hbip hP6 ha hb hadj hyB hy x hx
  · by_cases htw1 : ∃ y ∈ B, y ≠ b 1 ∧ ∀ r, G.Adj (a r) y ↔ r ≠ 1
    · obtain ⟨y, hyB, hne, hy⟩ := htw1
      exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hne hyB (hb 1) fun x hx ↦ by
        rw [G.adj_comm (u := y), G.adj_comm (u := b 1)]
        exact falseTwin_of_comatching3 hbip hP6 ha hb hadj hyB hy x hx
    · have ha01 : a 0 ≠ a 1 := fun h ↦ by
        have h1 : G.Adj (a 0) (b 1) := (hadj 0 1).mpr (by decide)
        rw [h] at h1
        exact ((hadj 1 1).mp h1) rfl
      rw [hasSameSideSymmDiffLE_def]
      refine ⟨a 0, a 1, ha01, Or.inl ⟨ha 0, ha 1⟩, ?_⟩
      have hle : G.symmDiffPair (a 0) (a 1) ≤ ({b 0, b 1} : Set V).ncard := by
        refine symmDiffPair_le_of_subset_left hbip (Set.toFinite _) (ha 0) (ha 1) fun y hyB hd ↦ ?_
        have hba : ∀ i j : Fin 3, G.Adj (b i) (a j) ↔ i ≠ j := fun i j ↦ by
          rw [G.adj_comm, hadj, ne_comm]
        rcases attachment_of_comatching3 hbip.symm hP6 hb ha hba hyB with hall | hnone | ⟨j, hj⟩
        · exact False.elim (hd.mp (hall 0).symm (hall 1).symm)
        · exact False.elim (hnone 1 (of_not_not (mt hd.mpr (mt G.adj_symm (hnone 0)))).symm)
        · have hj' : ∀ r, G.Adj (a r) y ↔ r ≠ j := fun r ↦ by rw [G.adj_comm]; exact hj r
          fin_cases j
          · by_contra hmem
            exact htw0 ⟨y, hyB, fun h ↦ hmem (Or.inl h), hj'⟩
          · by_contra hmem
            exact htw1 ⟨y, hyB, fun h ↦ hmem (Or.inr h), hj'⟩
          · have h0 : G.Adj (a 0) y := (hj' 0).mpr (by decide)
            have h1 : G.Adj (a 1) y := (hj' 1).mpr (by decide)
            exact False.elim (hd.mp h0 h1)
      exact hle.trans (by
        calc ({b 0, b 1} : Set V).ncard
            ≤ ({b 1} : Set V).ncard + 1 := Set.ncard_insert_le (b 0) {b 1}
          _ = 2 := by rw [Set.ncard_singleton])

/-- Every finite $P_6$-free bipartite graph containing an induced $C_6$ satisfies
`HasSameSideSymmDiffLE A B 2`. -/
theorem hasSameSideSymmDiffLE_two_of_p6Free_of_c6
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP6 : G.IsInducedSubgraphFree (pathGraph 6))
    (hC6 : ¬ G.IsInducedSubgraphFree (cycleGraph 6)) :
    G.HasSameSideSymmDiffLE A B 2 := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hC6
  obtain ⟨emb⟩ := hC6
  have hcyc : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 5) := by decide
  have hadj_c : ∀ i j : Fin 6, G.Adj (emb i) (emb j) ↔ (cycleGraph 6).Adj i j :=
    fun i j ↦ emb.map_rel_iff
  have h01 : G.Adj (emb 0) (emb 1) := (hadj_c 0 1).mpr ((hcyc 0 1).mpr (by decide))
  have h12 : G.Adj (emb 1) (emb 2) := (hadj_c 1 2).mpr ((hcyc 1 2).mpr (by decide))
  have h23 : G.Adj (emb 2) (emb 3) := (hadj_c 2 3).mpr ((hcyc 2 3).mpr (by decide))
  have h34 : G.Adj (emb 3) (emb 4) := (hadj_c 3 4).mpr ((hcyc 3 4).mpr (by decide))
  have h45 : G.Adj (emb 4) (emb 5) := (hadj_c 4 5).mpr ((hcyc 4 5).mpr (by decide))
  have hfrom : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → emb 0 ∈ X →
      G.HasSameSideSymmDiffLE X Y 2 := fun {X Y} hXY h0X ↦ by
    have h1Y : emb 1 ∈ Y := hXY.mem_right_of_adj h0X h01
    have h2X : emb 2 ∈ X := hXY.mem_left_of_adj h1Y h12
    have h3Y : emb 3 ∈ Y := hXY.mem_right_of_adj h2X h23
    have h4X : emb 4 ∈ X := hXY.mem_left_of_adj h3Y h34
    have h5Y : emb 5 ∈ Y := hXY.mem_right_of_adj h4X h45
    let a : Fin 3 → V := ![emb 0, emb 2, emb 4]
    let b : Fin 3 → V := ![emb 3, emb 5, emb 1]
    refine hasSameSideSymmDiffLE_two_of_comatching3 hXY hP6 (a := a) (b := b)
      (fun i ↦ by fin_cases i <;> dsimp [a] <;> assumption)
      (fun i ↦ by fin_cases i <;> dsimp [b] <;> assumption)
      (fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> dsimp [a, b] <;> rw [hadj_c, hcyc] <;> decide
  rcases hbip.mem_of_adj h01 with ⟨h0A, _⟩ | ⟨h0B, _⟩
  · exact hfrom hbip h0A
  · exact (hfrom hbip.symm h0B).symm

end P6FreeOfC6

/-! ### 3. $(P_7, S_{1,2,3})$-Free Bipartite Graphs Containing $P_4 + P_2$ -/

section P7SkewStarP4PlusP2

private lemma exists_adj_step_in_component {G : SimpleGraph V} {A B C₁ : Set V}
    (hbip : G.IsBipartiteWith A B) {z b₁ b₀ : V}
    (hb₁B : b₁ ∈ B) (hb₁C : b₁ ∈ C₁) (hb₀B : b₀ ∈ B) (hb₀C : b₀ ∈ C₁)
    (hzb₁ : G.Adj z b₁) (hnzb₀ : ¬ G.Adj z b₀)
    (hconn : (G.induce C₁).Connected) :
    ∃ b₁' a₁ b₀' : V, b₁' ∈ B ∧ b₁' ∈ C₁ ∧ a₁ ∈ A ∧ a₁ ∈ C₁ ∧ b₀' ∈ B ∧ b₀' ∈ C₁ ∧
      G.Adj z b₁' ∧ ¬ G.Adj z b₀' ∧ G.Adj a₁ b₁' ∧ G.Adj a₁ b₀' := by
  obtain ⟨p⟩ := hconn ⟨b₁, hb₁C⟩ ⟨b₀, hb₀C⟩
  have hwalk : ∀ n : ℕ, ∀ {u : C₁} (q : (G.induce C₁).Walk u ⟨b₀, hb₀C⟩),
      q.length ≤ n → u.val ∈ B → G.Adj z u.val →
      ∃ b₁' a₁ b₀' : V, b₁' ∈ B ∧ b₁' ∈ C₁ ∧ a₁ ∈ A ∧ a₁ ∈ C₁ ∧ b₀' ∈ B ∧ b₀' ∈ C₁ ∧
        G.Adj z b₁' ∧ ¬ G.Adj z b₀' ∧ G.Adj a₁ b₁' ∧ G.Adj a₁ b₀' := by
    intro n
    induction n with
    | zero =>
      intro u q hlen _ hzu
      cases q with
      | nil => exact False.elim (hnzb₀ hzu)
      | cons _ _ => simp only [Walk.length_cons] at hlen; omega
    | succ n ih =>
      intro u q hlen huB hzu
      cases q with
      | nil => exact False.elim (hnzb₀ hzu)
      | @cons _ y _ hxy q₁ =>
        cases q₁ with
        | nil => exact False.elim (hbip.not_adj_of_mem_right huB hb₀B hxy)
        | @cons _ w _ hyw q₂ =>
          have hyA : y.val ∈ A := hbip.mem_left_of_adj huB hxy
          have hwB : w.val ∈ B := hbip.mem_right_of_adj hyA hyw
          by_cases hzw : G.Adj z w.val
          · exact ih q₂ (by simp only [Walk.length_cons] at hlen; omega) hwB hzw
          · exact ⟨u.val, y.val, w.val, huB, u.property, hyA, y.property, hwB, w.property, hzu,
              hzw, hxy.symm, hyw⟩
  exact hwalk p.length p le_rfl hb₁B hzb₁

private lemma uniform_left_of_maximal_p4PlusP2 {G : SimpleGraph V} {A B C₁ C₂ : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP7 : G.IsInducedSubgraphFree (pathGraph 7))
    (hno : ¬ G.HasSkewStar)
    {x₁ x₂ u y₁ y₂ : V}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hu : u ∈ A)
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
    (hx₁C : x₁ ∈ C₁) (hx₂C : x₂ ∈ C₁) (hy₁C : y₁ ∈ C₁) (hy₂C : y₂ ∈ C₁)
    (huC : u ∈ C₂)
    (hxy₁ : G.Adj x₁ y₁) (hx₂y₁ : G.Adj x₂ y₁) (hx₂y₂ : G.Adj x₂ y₂) (hnx₁y₂ : ¬ G.Adj x₁ y₂)
    (hconn₁ : (G.induce C₁).Connected) (hconn₂ : (G.induce C₂).Connected)
    (hanti : ∀ p ∈ C₁, ∀ q ∈ C₂, ¬ G.Adj p q)
    (hmax : ∀ z ∉ C₁, (∃ c ∈ C₁, G.Adj z c) → ∃ c ∈ C₂, G.Adj z c)
    {z : V} (hzA : z ∈ A) (hzC₁ : z ∉ C₁) :
    (∀ b ∈ B ∩ C₁, G.Adj z b) ∨ (∀ b ∈ B ∩ C₁, ¬ G.Adj z b) := by
  by_cases hhas : ∃ b ∈ B ∩ C₁, G.Adj z b
  · left
    obtain ⟨b_init, ⟨hb_initB, hb_initC⟩, hzb_init⟩ := hhas
    obtain ⟨b', hb'C, hzb'⟩ := hmax z hzC₁ ⟨b_init, hb_initC, hzb_init⟩
    have hb'B : b' ∈ B := hbip.mem_right_of_adj hzA hzb'
    obtain ⟨a', ha'C, hb'a'⟩ : ∃ a' ∈ C₂, G.Adj b' a' := by
      obtain ⟨p⟩ := hconn₂ ⟨b', hb'C⟩ ⟨u, huC⟩
      cases p with
      | nil => exact False.elim (Set.disjoint_left.mp hbip.disjoint hu hb'B)
      | @cons _ w _ hbw _ => exact ⟨w.val, w.property, hbw⟩
    have ha'A : a' ∈ A := hbip.mem_left_of_adj hb'B hb'a'
    have hna' : ∀ p ∈ C₁, ¬ G.Adj a' p := fun p hp h ↦ hanti p hp a' ha'C h.symm
    have hnb' : ∀ p ∈ C₁, ¬ G.Adj b' p := fun p hp h ↦ hanti p hp b' hb'C h.symm
    have hnb'r : ∀ p ∈ C₁, ¬ G.Adj p b' := fun p hp h ↦ hanti p hp b' hb'C h
    -- Step 3a: z is adjacent to both y₁ and y₂.
    have hzy₁₂ : G.Adj z y₁ ∧ G.Adj z y₂ := by
      by_cases hzy₁ : G.Adj z y₁ <;> by_cases hzy₂ : G.Adj z y₂
      · exact ⟨hzy₁, hzy₂⟩
      · exact False.elim (hno (hasSkewStar_of_bipartite_witness hbip.symm
          hy₁ hy₂ hb'B hx₁ hx₂ hzA ha'A
          hxy₁.symm hx₂y₁.symm hzy₁.symm hx₂y₂.symm hzb'.symm hb'a'
          (mt G.adj_symm (hna' y₁ hy₁C)) (mt G.adj_symm hnx₁y₂) (mt G.adj_symm hzy₂)
          (mt G.adj_symm (hna' y₂ hy₂C)) (hnb' x₁ hx₁C) (hnb' x₂ hx₂C)))
      · exact False.elim (not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
          ha'A hzA hx₂ hx₁ hb'B hy₂ hy₁
          hb'a'.symm hzb' hzy₂ hx₂y₂ hx₂y₁ hxy₁
          (hna' y₂ hy₂C) (hna' y₁ hy₁C) hzy₁ (hnb'r x₂ hx₂C) (hnb'r x₁ hx₁C) hnx₁y₂ hP7)
      · -- Neither y₁ nor y₂ is adjacent to z: take a shortest walk in C₁ from N(z) to P₄.
        exfalso
        classical
        let P4 : Set V := {x₁, x₂, y₁, y₂}
        have hexQ : ∃ n : ℕ, ∃ (s t : C₁) (q : (G.induce C₁).Walk s t),
            G.Adj z s.val ∧ t.val ∈ P4 ∧ q.length = n := by
          obtain ⟨q⟩ := hconn₁ ⟨b_init, hb_initC⟩ ⟨x₁, hx₁C⟩
          exact ⟨q.length, ⟨b_init, hb_initC⟩, ⟨x₁, hx₁C⟩, q, hzb_init, Or.inl rfl, rfl⟩
        obtain ⟨s, t, q, hzs, htP4, hqlen⟩ := Nat.find_spec hexQ
        have hqmin : ∀ (s' t' : C₁) (q' : (G.induce C₁).Walk s' t'),
            G.Adj z s'.val → t'.val ∈ P4 → Nat.find hexQ ≤ q'.length :=
          fun s' t' q' hs' ht' ↦ Nat.find_min' hexQ ⟨s', t', q', hs', ht', rfl⟩
        have hsB : s.val ∈ B := hbip.mem_right_of_adj hzA hzs
        cases q with
        | nil =>
          rcases htP4 with h | h | h | h
          · exact Set.disjoint_left.mp hbip.disjoint (h ▸ hx₁) hsB
          · exact Set.disjoint_left.mp hbip.disjoint (h ▸ hx₂) hsB
          · exact hzy₁ (h ▸ hzs)
          · exact hzy₂ (h ▸ hzs)
        | @cons _ u₁ _ h01 q₁ =>
          have hu₁A : u₁.val ∈ A := hbip.mem_left_of_adj hsB h01
          cases q₁ with
          | nil =>
            have hu₁_cases : t.val = x₁ ∨ t.val = x₂ := by
              rcases htP4 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu₁A (h ▸ hy₁))
              · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu₁A (h ▸ hy₂))
            have hsu : G.Adj s.val x₁ ∨ G.Adj s.val x₂ :=
              hu₁_cases.elim (fun h ↦ Or.inl (h ▸ h01)) (fun h ↦ Or.inr (h ▸ h01))
            by_cases hsx₁ : G.Adj s.val x₁ <;> by_cases hsx₂ : G.Adj s.val x₂
            · exact hno (hasSkewStar_of_bipartite_witness hbip.symm
                hsB hy₂ hb'B hx₁ hx₂ hzA ha'A
                hsx₁ hsx₂ hzs.symm hx₂y₂.symm hzb'.symm hb'a'
                (mt G.adj_symm (hna' s.val s.property)) (mt G.adj_symm hnx₁y₂) (mt G.adj_symm hzy₂)
                (mt G.adj_symm (hna' y₂ hy₂C)) (hnb' x₁ hx₁C) (hnb' x₂ hx₂C))
            · exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
                ha'A hzA hx₁ hx₂ hb'B hsB hy₁
                hb'a'.symm hzb' hzs hsx₁.symm hxy₁ hx₂y₁
                (hna' s.val s.property) (hna' y₁ hy₁C) hzy₁
                (hnb'r x₁ hx₁C) (hnb'r x₂ hx₂C) (mt G.adj_symm hsx₂) hP7
            · exact hno (hasSkewStar_of_bipartite_witness hbip
                hx₂ hx₁ hzA hy₂ hy₁ hsB hb'B
                hx₂y₂ hx₂y₁ hsx₂.symm hxy₁ hzs hzb'
                (hnb'r x₂ hx₂C) hnx₁y₂ (mt G.adj_symm hsx₁) (hnb'r x₁ hx₁C) hzy₂ hzy₁)
            · exact hsu.elim hsx₁ hsx₂
          | @cons _ u₂ _ h12 q₂ =>
            have hu₂B : u₂.val ∈ B := hbip.mem_right_of_adj hu₁A h12
            cases q₂ with
            | nil =>
              have hnsx₁ : ¬ G.Adj s.val x₁ := fun h ↦ by
                have hle := hqmin s ⟨x₁, hx₁C⟩
                  (Walk.cons (show (G.induce C₁).Adj s ⟨x₁, hx₁C⟩ from h) Walk.nil)
                  hzs (Or.inl rfl)
                simp only [Walk.length_cons, Walk.length_nil] at hqlen hle; omega
              have hnsx₂ : ¬ G.Adj s.val x₂ := fun h ↦ by
                have hle := hqmin s ⟨x₂, hx₂C⟩
                  (Walk.cons (show (G.induce C₁).Adj s ⟨x₂, hx₂C⟩ from h) Walk.nil)
                  hzs (Or.inr (Or.inl rfl))
                simp only [Walk.length_cons, Walk.length_nil] at hqlen hle; omega
              have hu₂_cases : t.val = y₁ ∨ t.val = y₂ := by
                rcases htP4 with h | h | h | h
                · exact False.elim (Set.disjoint_left.mp hbip.disjoint (h ▸ hx₁) hu₂B)
                · exact False.elim (Set.disjoint_left.mp hbip.disjoint (h ▸ hx₂) hu₂B)
                · exact Or.inl h
                · exact Or.inr h
              by_cases hu₁y₁ : G.Adj u₁.val y₁
              · exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
                  ha'A hzA hu₁A hx₁ hb'B hsB hy₁
                  hb'a'.symm hzb' hzs h01.symm hu₁y₁ hxy₁
                  (hna' s.val s.property) (hna' y₁ hy₁C) hzy₁
                  (hnb'r u₁.val u₁.property) (hnb'r x₁ hx₁C) (mt G.adj_symm hnsx₁) hP7
              · have hu₁y₂ : G.Adj u₁.val y₂ :=
                  hu₂_cases.elim (fun h ↦ False.elim (hu₁y₁ (h ▸ h12))) (fun h ↦ h ▸ h12)
                exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
                  ha'A hzA hu₁A hx₂ hb'B hsB hy₂
                  hb'a'.symm hzb' hzs h01.symm hu₁y₂ hx₂y₂
                  (hna' s.val s.property) (hna' y₂ hy₂C) hzy₂
                  (hnb'r u₁.val u₁.property) (hnb'r x₂ hx₂C) (mt G.adj_symm hnsx₂) hP7
            | @cons _ u₃ _ h23 q₃ =>
              have hu₃A : u₃.val ∈ A := hbip.mem_left_of_adj hu₂B h23
              have hnzu₂ : ¬ G.Adj z u₂.val := fun h ↦ by
                have hle := hqmin u₂ t (Walk.cons h23 q₃) h htP4
                simp only [Walk.length_cons] at hqlen hle; omega
              have hnsu₃ : ¬ G.Adj s.val u₃.val := fun h ↦ by
                have hle := hqmin s t
                  (Walk.cons (show (G.induce C₁).Adj s u₃ from h) q₃) hzs htP4
                simp only [Walk.length_cons] at hqlen hle; omega
              exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
                ha'A hzA hu₁A hu₃A hb'B hsB hu₂B
                hb'a'.symm hzb' hzs h01.symm h12 h23.symm
                (hna' s.val s.property) (hna' u₂.val u₂.property) hnzu₂
                (hnb'r u₁.val u₁.property) (hnb'r u₃.val u₃.property) (mt G.adj_symm hnsu₃) hP7
    -- Step 3b: z is adjacent to every b ∈ B ∩ C₁.
    intro b ⟨hbB, hbC⟩
    by_contra hnzb
    obtain ⟨b₁, a₁, b₀, hb₁B, hb₁C, ha₁A, ha₁C, hb₀B, hb₀C, hzb₁, hnzb₀, ha₁b₁, ha₁b₀⟩ :=
      exists_adj_step_in_component hbip hy₁ hy₁C hbB hbC hzy₁₂.1 hnzb hconn₁
    have ha₁_all : ∀ y ∈ B, y ∈ C₁ → G.Adj z y → G.Adj a₁ y := fun y hyB hyC hzy ↦ by
      by_contra hna₁y
      exact hno (hasSkewStar_of_bipartite_witness hbip
        hzA ha'A ha₁A hyB hb'B hb₁B hb₀B
        hzy hzb' hzb₁ hb'a'.symm ha₁b₁ ha₁b₀
        hnzb₀ (hna' y hyC) (hna' b₁ hb₁C) (hna' b₀ hb₀C) hna₁y (hnb'r a₁ ha₁C))
    have ha₁y₁ : G.Adj a₁ y₁ := ha₁_all y₁ hy₁ hy₁C hzy₁₂.1
    have ha₁y₂ : G.Adj a₁ y₂ := ha₁_all y₂ hy₂ hy₂C hzy₁₂.2
    by_cases hx₁b₀ : G.Adj x₁ b₀
    · by_cases hx₂b₀ : G.Adj x₂ b₀
      · exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hbip
          ha'A hzA hx₂ hx₁ hb'B hy₂ hb₀B
          hb'a'.symm hzb' hzy₁₂.2 hx₂y₂ hx₂b₀ hx₁b₀
          (hna' y₂ hy₂C) (hna' b₀ hb₀C) hnzb₀
          (hnb'r x₂ hx₂C) (hnb'r x₁ hx₁C) hnx₁y₂ hP7
      · exact hno (hasSkewStar_of_bipartite_witness hbip.symm
          hy₂ hb₀B hb'B hx₂ ha₁A hzA ha'A
          hx₂y₂.symm ha₁y₂.symm hzy₁₂.2.symm ha₁b₀.symm hzb'.symm hb'a'
          (mt G.adj_symm (hna' y₂ hy₂C)) (mt G.adj_symm hx₂b₀) (mt G.adj_symm hnzb₀)
          (mt G.adj_symm (hna' b₀ hb₀C)) (hnb' x₂ hx₂C) (hnb' a₁ ha₁C))
    · exact hno (hasSkewStar_of_bipartite_witness hbip.symm
        hy₁ hb₀B hb'B hx₁ ha₁A hzA ha'A
        hxy₁.symm ha₁y₁.symm hzy₁₂.1.symm ha₁b₀.symm hzb'.symm hb'a'
        (mt G.adj_symm (hna' y₁ hy₁C)) (mt G.adj_symm hx₁b₀) (mt G.adj_symm hnzb₀)
        (mt G.adj_symm (hna' b₀ hb₀C)) (hnb' x₁ hx₁C) (hnb' a₁ ha₁C))
  · right
    push Not at hhas
    exact hhas

/-- Every finite $(P_7, S_{1,2,3})$-free bipartite graph containing a disjoint induced $P_4 + P_2$
admits a proper nontrivial bipartite bi-module with at least `2` vertices on one side. -/
theorem exists_biModule_of_p7Free_skewStarFree_of_p4PlusP2
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hP7 : G.IsInducedSubgraphFree (pathGraph 7))
    (hno : ¬ G.HasSkewStar)
    {x₁ x₂ u y₁ y₂ w : V}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hu : u ∈ A)
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hw : w ∈ B)
    (hxy₁ : G.Adj x₁ y₁) (hx₂y₁ : G.Adj x₂ y₁) (hx₂y₂ : G.Adj x₂ y₂) (hnx₁y₂ : ¬ G.Adj x₁ y₂)
    (huw : G.Adj u w) (huy₁ : ¬ G.Adj u y₁) (huy₂ : ¬ G.Adj u y₂)
    (hx₁w : ¬ G.Adj x₁ w) (hx₂w : ¬ G.Adj x₂ w) :
    ∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
      (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard) := by
  classical
  let P4 : Set V := {x₁, x₂, y₁, y₂}
  let P2 : Set V := {u, w}
  have hP4_conn : (G.induce P4).Connected := by
    have : Nonempty P4 := ⟨⟨x₁, Or.inl rfl⟩⟩
    have hreach : ∀ v : P4, (G.induce P4).Reachable v ⟨y₁, Or.inr (Or.inr (Or.inl rfl))⟩ :=
      fun ⟨v, hv⟩ ↦ by
        rcases hv with rfl | rfl | rfl | rfl
        · exact Adj.reachable (show G.Adj v y₁ from hxy₁)
        · exact Adj.reachable (show G.Adj v y₁ from hx₂y₁)
        · exact Reachable.refl _
        · exact (Adj.reachable (show (G.induce P4).Adj ⟨v, Or.inr (Or.inr (Or.inr rfl))⟩
            ⟨x₂, Or.inr (Or.inl rfl)⟩ from hx₂y₂.symm)).trans
            (Adj.reachable (show (G.induce P4).Adj ⟨x₂, Or.inr (Or.inl rfl)⟩
              ⟨y₁, Or.inr (Or.inr (Or.inl rfl))⟩ from hx₂y₁))
    exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩
  have hP2_conn : (G.induce P2).Connected := by
    have : Nonempty P2 := ⟨⟨u, Or.inl rfl⟩⟩
    have hreach : ∀ v : P2, (G.induce P2).Reachable v ⟨u, Or.inl rfl⟩ := fun ⟨v, hv⟩ ↦ by
      rcases hv with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable (show G.Adj v u from huw.symm)
    exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm⟩
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun _ ha _ hb h ↦
    Set.disjoint_left.mp hbip.disjoint ha (h ▸ hb)
  have hP4P2_disj : Disjoint P4 P2 := by
    rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl | rfl) (h | h)
    · exact huy₁ (h ▸ hxy₁)
    · exact hAB _ hx₁ _ hw h
    · exact huy₁ (h ▸ hx₂y₁)
    · exact hAB _ hx₂ _ hw h
    · exact hAB _ hu _ hy₁ h.symm
    · exact hx₁w (h ▸ hxy₁)
    · exact hAB _ hu _ hy₂ h.symm
    · exact hx₂w (h ▸ hx₂y₂)
  have hP4P2_anti : ∀ p ∈ P4, ∀ q ∈ P2, ¬ G.Adj p q := by
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl)
    · exact hbip.not_adj_of_mem_left hx₁ hu
    · exact hx₁w
    · exact hbip.not_adj_of_mem_left hx₂ hu
    · exact hx₂w
    · exact mt G.adj_symm huy₁
    · exact hbip.not_adj_of_mem_right hy₁ hw
    · exact mt G.adj_symm huy₂
    · exact hbip.not_adj_of_mem_right hy₂ hw
  let Valid (C₁ C₂ : Set V) : Prop :=
    Disjoint C₁ C₂ ∧ P4 ⊆ C₁ ∧ P2 ⊆ C₂ ∧
      (G.induce C₁).Connected ∧ (G.induce C₂).Connected ∧ ∀ p ∈ C₁, ∀ q ∈ C₂, ¬ G.Adj p q
  have hsum_le : ∀ {C₁ C₂ : Set V}, Disjoint C₁ C₂ → C₁.ncard + C₂.ncard ≤ Nat.card V :=
    fun {C₁ C₂} hd ↦ by
      rw [← Set.ncard_union_eq hd (Set.toFinite C₁) (Set.toFinite C₂), ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hex : ∃ m : ℕ, ∃ P : Set V × Set V,
      Valid P.1 P.2 ∧ Nat.card V - (P.1.ncard + P.2.ncard) = m :=
    ⟨Nat.card V - (P4.ncard + P2.ncard), (P4, P2),
      ⟨hP4P2_disj, Set.Subset.rfl, Set.Subset.rfl, hP4_conn, hP2_conn, hP4P2_anti⟩, rfl⟩
  obtain ⟨⟨C₁, C₂⟩, ⟨hdisj, hP4C₁, hP2C₂, hconn₁, hconn₂, hanti⟩, hm_eq⟩ := Nat.find_spec hex
  have hmax_pair : ∀ {D₁ D₂ : Set V}, Valid D₁ D₂ →
      D₁.ncard + D₂.ncard ≤ C₁.ncard + C₂.ncard := fun {D₁ D₂} hV ↦ by
    have h1 : Nat.card V - (C₁.ncard + C₂.ncard) ≤ Nat.card V - (D₁.ncard + D₂.ncard) :=
      hm_eq.symm ▸ Nat.find_min' hex ⟨(D₁, D₂), hV, rfl⟩
    have h2 := hsum_le hdisj
    have h3 := hsum_le hV.1
    omega
  have hmax : ∀ z ∉ C₁, (∃ c ∈ C₁, G.Adj z c) → ∃ c ∈ C₂, G.Adj z c := by
    intro z hzC₁ ⟨c, hcC₁, hzc⟩
    by_contra hnoC₂
    push Not at hnoC₂
    have hzC₂ : z ∉ C₂ := fun hz2 ↦ hanti c hcC₁ z hz2 hzc.symm
    have hV : Valid (insert z C₁) C₂ :=
      ⟨Set.disjoint_insert_left.mpr ⟨hzC₂, hdisj⟩,
       hP4C₁.trans (Set.subset_insert _ _), hP2C₂,
       connected_induce_insert hconn₁ hcC₁ hzc, hconn₂,
       fun p hp q hq ↦ hp.elim (fun h ↦ h ▸ hnoC₂ q hq) (fun hp' ↦ hanti p hp' q hq)⟩
    have hle := hmax_pair hV
    rw [Set.ncard_insert_of_notMem hzC₁ (Set.toFinite C₁)] at hle
    omega
  have hx₁C : x₁ ∈ C₁ := hP4C₁ (Or.inl rfl)
  have hx₂C : x₂ ∈ C₁ := hP4C₁ (Or.inr (Or.inl rfl))
  have hy₁C : y₁ ∈ C₁ := hP4C₁ (Or.inr (Or.inr (Or.inl rfl)))
  have hy₂C : y₂ ∈ C₁ := hP4C₁ (Or.inr (Or.inr (Or.inr rfl)))
  have huC : u ∈ C₂ := hP2C₂ (Or.inl rfl)
  have hwC : w ∈ C₂ := hP2C₂ (Or.inr rfl)
  have hneU : C₁ ≠ Set.univ := fun h ↦
    Set.disjoint_left.mp hdisj (by rw [h]; trivial) huC
  have hcardA : 2 ≤ (A ∩ C₁).ncard := by
    have hx12 : x₁ ≠ x₂ := fun h ↦ hnx₁y₂ (h ▸ hx₂y₂)
    have hsub : ({x₁, x₂} : Set V) ⊆ A ∩ C₁ := by
      rintro v (rfl | rfl)
      · exact ⟨hx₁, hx₁C⟩
      · exact ⟨hx₂, hx₂C⟩
    have hpair : ({x₁, x₂} : Set V).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [hx12]) (Set.finite_singleton _),
        Set.ncard_singleton]
    exact hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨C₁, hneU, ?_, Or.inl hcardA⟩
  rw [isBipartiteBiModule_def]
  refine ⟨?_, ?_⟩
  · intro b ⟨hbB, hbC₁⟩
    rcases uniform_left_of_maximal_p4PlusP2 hbip.symm hP7 hno
        hy₂ hy₁ hw hx₂ hx₁ hy₂C hy₁C hx₂C hx₁C hwC
        hx₂y₂.symm hx₂y₁.symm hxy₁.symm (mt G.adj_symm hnx₁y₂)
        hconn₁ hconn₂ hanti hmax hbB hbC₁ with hall | hnone
    · exact Or.inl fun a ha ↦ (hall a ha).symm
    · exact Or.inr fun a ha h ↦ hnone a ha h.symm
  · intro a ⟨haA, haC₁⟩
    exact uniform_left_of_maximal_p4PlusP2 hbip hP7 hno
      hx₁ hx₂ hu hy₁ hy₂ hx₁C hx₂C hy₁C hy₂C huC
      hxy₁ hx₂y₁ hx₂y₂ hnx₁y₂ hconn₁ hconn₂ hanti hmax haA haC₁

end P7SkewStarP4PlusP2

end SimpleGraph
