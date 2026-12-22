module

public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Regular Graphs of High Girth (Erdős–Sachs Theorem)

This module establishes the deterministic Erdős–Sachs existence theorem for regular graphs of
prescribed degree and girth: for every `k ≥ 2`, `ℓ ≥ 3`, and every `n ≥ erdosSachsBound k ℓ`
with `Even (k * n)`, there exists a `k`-regular simple graph on `n` vertices of extended girth
at least `ℓ`. The proof proceeds by edge-maximizing among graphs of maximum degree at most `k`
and extended girth at least `ℓ`, showing via BFS ball bounds and edge-switching that no vertex
can have degree strictly less than `k`.

As immediate consequences, we obtain:
* the classical Erdős–Sachs bound (`exists_erdos_sachs`), giving a nonempty `k`-regular simple
  graph of girth at least `ℓ` on at most `4 * ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i` vertices;
* deterministic existence of `d`-regular graphs avoiding any finite set of cycle lengths on all
  sufficiently large vertex counts `n` with `Even (d * n)`
  (`exists_isRegularOfDegree_free_cycleGraphs`).

## Main declarations

* `SimpleGraph.erdosSachsBound`: the Erdős–Sachs vertex-count threshold
  `4 * ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i`, with `erdosSachsBound_def`,
  `even_erdosSachsBound`, and `erdosSachsBound_pos`.
* `SimpleGraph.exists_isRegularOfDegree_and_le_egirth_of_fintype`: existence of a `k`-regular
  graph of extended girth at least `ℓ` on any finite type `V` with `Even (k * Fintype.card V)`
  and `erdosSachsBound k ℓ ≤ Fintype.card V`.
* `SimpleGraph.exists_isRegularOfDegree_and_le_egirth`: specialization to `Fin n`.
* `SimpleGraph.exists_erdos_sachs`: classical Erdős–Sachs theorem giving a nonempty `k`-regular
  graph of extended girth at least `ℓ` on `m ≤ erdosSachsBound k ℓ` vertices.
* `SimpleGraph.exists_isRegularOfDegree_free_cycleGraphs`: for every `d ≥ 2` and finite set `L`
  of forbidden cycle lengths, every sufficiently large `n` with `Even (d * n)` admits a
  `d`-regular graph on `Fin n` containing no cycle of length in `L` and no copy of `cycleGraph m`
  for `m ∈ L` with `3 ≤ m`.
* `SimpleGraph.cycleGraph_four_isRegularOfDegree_and_four_le_egirth`,
  `SimpleGraph.top_fin_four_isRegularOfDegree_and_egirth_lt_four`: positive and negative
  `[Nontrivial]` witnesses on `Fin 4`.

## References

* P. Erdős and H. Sachs, *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*,
  Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg Math.-Natur. Reihe **12** (1963), 251–257.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section Bound

/-- The Erdős–Sachs vertex-count bound `4 * ∑_{i=1}^{ℓ-2} (k - 1)^i` for `k`-regular simple graphs
of girth at least `ℓ`. -/
def erdosSachsBound (k ℓ : ℕ) : ℕ :=
  4 * ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i

/-- Definitional expansion of `SimpleGraph.erdosSachsBound`. -/
lemma erdosSachsBound_def (k ℓ : ℕ) :
    erdosSachsBound k ℓ = 4 * ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i := rfl

/-- The Erdős–Sachs bound `erdosSachsBound k ℓ` is always even. -/
lemma even_erdosSachsBound (k ℓ : ℕ) : Even (erdosSachsBound k ℓ) :=
  ⟨2 * ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i, by rw [erdosSachsBound_def]; omega⟩

/-- For `k ≥ 2` and `ℓ ≥ 3`, `erdosSachsBound k ℓ` is strictly positive. -/
lemma erdosSachsBound_pos {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) : 0 < erdosSachsBound k ℓ := by
  rw [erdosSachsBound_def]
  have hmem : 1 ∈ Finset.Icc 1 (ℓ - 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle : (k - 1) ^ 1 ≤ ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  simp only [pow_one] at hle
  omega

end Bound

section Helpers

/-! ### Local degree and edge-count operations -/

private lemma degree_deleteEdges_singleton_left {V : Type*}
    (G : SimpleGraph V) {a b : V} (hab : G.Adj a b)
    [Fintype (G.neighborSet a)] [Fintype ((G.deleteEdges {s(a, b)}).neighborSet a)] :
    (G.deleteEdges {s(a, b)}).degree a = G.degree a - 1 := by
  classical
  have hEq : (G.deleteEdges {s(a, b)}).neighborFinset a = (G.neighborFinset a).erase b := by
    ext z
    simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Finset.mem_erase, true_and]
    exact ⟨fun ⟨h, hn⟩ ↦ ⟨fun hzb ↦ hn (.inl hzb), h⟩,
      fun ⟨hzb, h⟩ ↦ ⟨h, by rintro (rfl | ⟨hab', _⟩); exacts [hzb rfl, hab.ne hab']⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hEq,
    card_erase_of_mem ((mem_neighborFinset G a b).mpr hab)]

private lemma degree_deleteEdges_singleton {V : Type*}
    (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) (w : V)
    [Fintype (G.neighborSet w)] [Fintype ((G.deleteEdges {s(a, b)}).neighborSet w)] :
    (G.deleteEdges {s(a, b)}).degree w =
      G.degree w - (by classical exact if w = a ∨ w = b then 1 else 0) := by
  classical
  by_cases hwa : w = a
  · subst hwa; simpa using degree_deleteEdges_singleton_left G hab
  · by_cases hwb : w = b
    · subst hwb
      have hswap : G.deleteEdges {s(a, w)} = G.deleteEdges {s(w, a)} := by rw [Sym2.eq_swap]
      have hF : Fintype ((G.deleteEdges {s(w, a)}).neighborSet w) := hswap ▸ inferInstance
      calc (G.deleteEdges {s(a, w)}).degree w
          = @degree V (G.deleteEdges {s(w, a)}) w hF := by
            simp only [degree]; congr 1; ext z; simp [hswap]
        _ = G.degree w - 1 := @degree_deleteEdges_singleton_left V G w a hab.symm _ hF
        _ = _ := by simp [hwa]
    · have hEq : (G.deleteEdges {s(a, b)}).neighborFinset w = G.neighborFinset w := by
        ext z
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          and_iff_left_iff_imp]
        rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hwa rfl; exact hwb rfl]
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hEq]
      simp [hwa, hwb]

private lemma degree_sup_edge_left {V : Type*}
    (G : SimpleGraph V) {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b)
    [Fintype (G.neighborSet a)] [Fintype ((G ⊔ edge a b).neighborSet a)] :
    (G ⊔ edge a b).degree a = G.degree a + 1 := by
  classical
  have hEq : (G ⊔ edge a b).neighborFinset a = insert b (G.neighborFinset a) := by
    ext z
    simp only [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert, true_and]
    exact ⟨by rintro (h | ⟨rfl | ⟨h, _⟩, _⟩); exacts [.inr h, .inl rfl, (hne h).elim],
      by rintro (rfl | h); exacts [.inr ⟨.inl rfl, hne⟩, .inl h]⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hEq,
    card_insert_of_notMem (by simp [hnadj])]

private lemma degree_sup_edge {V : Type*}
    (G : SimpleGraph V) {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) (w : V)
    [Fintype (G.neighborSet w)] [Fintype ((G ⊔ edge a b).neighborSet w)] :
    (G ⊔ edge a b).degree w =
      G.degree w + (by classical exact if w = a ∨ w = b then 1 else 0) := by
  classical
  by_cases hwa : w = a
  · subst hwa; simpa using degree_sup_edge_left G hne hnadj
  · by_cases hwb : w = b
    · subst hwb
      have hswap : G ⊔ edge a w = G ⊔ edge w a := by rw [edge_comm]
      have hF : Fintype ((G ⊔ edge w a).neighborSet w) := hswap ▸ inferInstance
      calc (G ⊔ edge a w).degree w
          = @degree V (G ⊔ edge w a) w hF := by
            simp only [degree]; congr 1; ext z; simp [hswap]
        _ = G.degree w + 1 :=
            @degree_sup_edge_left V G w a hne.symm (fun h ↦ hnadj h.symm) _ hF
        _ = _ := by simp [hwa]
    · have hEq : (G ⊔ edge a b).neighborFinset w = G.neighborFinset w := by
        ext z
        simp only [mem_neighborFinset, sup_adj, edge_adj]
        refine ⟨fun h ↦ ?_, Or.inl⟩
        rcases h with h | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩
        · exact h
        · exact (hwa rfl).elim
        · exact (hwb rfl).elim
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hEq]
      simp [hwa, hwb]

private lemma card_edgeFinset_switch {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {x y u v : V}
    (hxy : G.Adj x y) (hux_ne : u ≠ x) (hvy_ne : v ≠ y)
    (hux_nadj : ¬ G.Adj u x) (hvy_nadj : ¬ G.Adj v y) (huy_ne : u ≠ y)
    [Fintype ((G.deleteEdges {s(x, y)} ⊔ edge u x ⊔ edge v y).edgeSet)] :
    ((G.deleteEdges {s(x, y)}) ⊔ edge u x ⊔ edge v y).edgeFinset.card =
      G.edgeFinset.card + 1 := by
  classical
  let H := G.deleteEdges {s(x, y)}
  let G₁ := H ⊔ edge u x
  have hH_card : (@Set.toFinset _ H.edgeSet (Fintype.ofFinite _)).card =
      G.edgeFinset.card - 1 := by
    have hEq : @Set.toFinset _ H.edgeSet (Fintype.ofFinite _) = G.edgeFinset.erase s(x, y) := by
      ext e
      simp only [Set.mem_toFinset, H, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_erase, mem_edgeFinset, and_comm]
    rw [hEq, card_erase_of_mem (mem_edgeFinset.mpr hxy)]
  have hG1_card : (@Set.toFinset _ G₁.edgeSet (Fintype.ofFinite _)).card =
      (@Set.toFinset _ H.edgeSet (Fintype.ofFinite _)).card + 1 := by
    have hEq : @Set.toFinset _ G₁.edgeSet (Fintype.ofFinite _) =
        insert s(u, x) (@Set.toFinset _ H.edgeSet (Fintype.ofFinite _)) := by
      ext e
      simp only [Set.mem_toFinset, G₁, edgeSet_sup, Set.mem_union, edgeSet_edge_of_ne hux_ne,
        Set.mem_singleton_iff, Finset.mem_insert]
      exact or_comm
    have hnot : s(u, x) ∉ @Set.toFinset _ H.edgeSet (Fintype.ofFinite _) := by
      simp only [Set.mem_toFinset, H, edgeSet_deleteEdges, Set.mem_sdiff, mem_edgeSet, not_and]
      exact fun h _ ↦ hux_nadj h
    rw [hEq, card_insert_of_notMem hnot]
  have hG2_card : ((G.deleteEdges {s(x, y)}) ⊔ edge u x ⊔ edge v y).edgeFinset.card =
      (@Set.toFinset _ G₁.edgeSet (Fintype.ofFinite _)).card + 1 := by
    have hEq : ((G.deleteEdges {s(x, y)}) ⊔ edge u x ⊔ edge v y).edgeFinset =
        insert s(v, y) (@Set.toFinset _ G₁.edgeSet (Fintype.ofFinite _)) := by
      ext e
      simp only [mem_edgeFinset, G₁, H, edgeSet_sup, Set.mem_union, edgeSet_edge_of_ne hvy_ne,
        Set.mem_singleton_iff, Finset.mem_insert, Set.mem_toFinset]
      exact or_comm
    have hnot : s(v, y) ∉ @Set.toFinset _ G₁.edgeSet (Fintype.ofFinite _) := by
      simp only [Set.mem_toFinset, G₁, H, edgeSet_sup, Set.mem_union, edgeSet_deleteEdges,
        Set.mem_sdiff, mem_edgeSet, edgeSet_edge_of_ne hux_ne, Set.mem_singleton_iff, not_or]
      refine ⟨fun ⟨h, _⟩ ↦ hvy_nadj h, fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨_, hyx⟩ | ⟨_, hyu⟩
      · exact hxy.ne hyx.symm
      · exact huy_ne hyu.symm
    rw [hEq, card_insert_of_notMem hnot]
  have hpos : 1 ≤ G.edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy⟩
  omega

/-! ### Cycle and path edge-splitting lemmas -/

private lemma exists_path_of_mem_edges_isCycle {V : Type*} {G : SimpleGraph V}
    {a u v : V} {c : G.Walk a a} (hc : c.IsCycle) (hmem : s(u, v) ∈ c.edges) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = c.length ∧
      ∀ e, e ∈ p.edges ↔ e ∈ c.edges ∧ e ≠ s(u, v) := by
  classical
  have hu : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem
  let c₁ : G.Walk u u := c.rotate u hu
  have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate hu).mpr hc
  have hrot_edges : ∀ e, e ∈ c₁.edges ↔ e ∈ c.edges :=
    fun e ↦ (Walk.rotate_edges c u hu).mem_iff
  have hmem₁ : s(u, v) ∈ c₁.edges := (hrot_edges _).mpr hmem
  have hlen₁ : c₁.length = c.length := Walk.length_rotate c u hu
  cases hcons : c₁ with
  | nil => exact (hc₁.ne_nil hcons).elim
  | @cons _ w _ hadj q =>
    rw [hcons] at hc₁ hmem₁ hlen₁
    have hq_path : q.IsPath := (Walk.cons_isCycle_iff q hadj).mp hc₁ |>.1
    have hfirst_notMem : s(u, w) ∉ q.edges := (Walk.cons_isCycle_iff q hadj).mp hc₁ |>.2
    have hrot_cons : ∀ e, e ∈ c.edges ↔ e = s(u, w) ∨ e ∈ q.edges := by
      intro e
      rw [← hrot_edges, hcons, Walk.edges_cons, List.mem_cons]
    by_cases heq : s(u, v) = s(u, w)
    · have hvw : v = w := by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hadj.ne h).elim
      subst hvw
      refine ⟨q.reverse, hq_path.reverse, ?_, fun e ↦ ?_⟩
      · simpa [Walk.length_reverse] using hlen₁
      · rw [Walk.edges_reverse, List.mem_reverse, hrot_cons]
        constructor
        · intro he
          exact ⟨Or.inr he, fun h ↦ hfirst_notMem (h ▸ he)⟩
        · rintro ⟨rfl | he, hne⟩
          · exact (hne rfl).elim
          · exact he
    · have hmem_q : s(u, v) ∈ q.edges := by
        rw [Walk.edges_cons, List.mem_cons] at hmem₁
        exact hmem₁.resolve_left heq
      have hqr_path : q.reverse.IsPath := hq_path.reverse
      have hmem_qr : s(u, v) ∈ q.reverse.edges := by
        simpa [Walk.edges_reverse] using hmem_q
      cases hqr : q.reverse with
      | nil =>
        rw [hqr] at hmem_qr
        simp at hmem_qr
      | @cons _ w' _ hadj' r =>
        rw [hqr] at hqr_path hmem_qr
        have hr_path : r.IsPath := hqr_path.of_cons
        have hu_notMem_r : u ∉ r.support := by
          have hnodup := hqr_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1
        have hsuv_notMem_r : s(u, v) ∉ r.edges :=
          fun h ↦ hu_notMem_r (Walk.fst_mem_support_of_mem_edges r h)
        have hsuv_eq : s(u, v) = s(u, w') := by
          rw [Walk.edges_cons, List.mem_cons] at hmem_qr
          exact hmem_qr.resolve_right hsuv_notMem_r
        have hvw' : v = w' := by
          rcases Sym2.eq_iff.mp hsuv_eq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact (hadj'.ne h).elim
        subst hvw'
        refine ⟨Walk.cons hadj r.reverse, ?_, ?_, fun e ↦ ?_⟩
        · refine hr_path.reverse.cons ?_
          simpa [Walk.support_reverse] using hu_notMem_r
        · have hlen_qr : q.length = r.length + 1 := by
            have := congrArg Walk.length hqr
            simpa [Walk.length_reverse] using this
          rw [Walk.length_cons, Walk.length_reverse, ← hlen₁, Walk.length_cons]
          omega
        · have hq_edges : ∀ e', e' ∈ q.edges ↔ e' = s(u, v) ∨ e' ∈ r.edges := by
            intro e'
            rw [← List.mem_reverse, ← Walk.edges_reverse, hqr, Walk.edges_cons, List.mem_cons]
          rw [Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse,
            hrot_cons, hq_edges]
          constructor
          · rintro (rfl | he)
            · exact ⟨Or.inl rfl, Ne.symm heq⟩
            · exact ⟨Or.inr (Or.inr he), fun h ↦ hsuv_notMem_r (h ▸ he)⟩
          · rintro ⟨rfl | rfl | he, hne⟩
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr he

private lemma split_path_at_edge {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (p : G.Walk a b) (hp : p.IsPath) (hmem : s(c, d) ∈ p.edges) :
    (∃ (p₁ : G.Walk a c) (p₂ : G.Walk d b),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.length + 1 + p₂.length = p.length ∧
        (∀ x ∈ p₁.support, x ∈ p.support) ∧
        (∀ e ∈ p₁.edges, e ∈ p.edges ∧ e ≠ s(c, d)) ∧
        (∀ e ∈ p₂.edges, e ∈ p.edges ∧ e ≠ s(c, d))) ∨
    (∃ (p₁ : G.Walk a d) (p₂ : G.Walk c b),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.length + 1 + p₂.length = p.length ∧
        (∀ x ∈ p₁.support, x ∈ p.support) ∧
        (∀ e ∈ p₁.edges, e ∈ p.edges ∧ e ≠ s(c, d)) ∧
        (∀ e ∈ p₂.edges, e ∈ p.edges ∧ e ≠ s(c, d))) := by
  induction p with
  | nil => simp at hmem
  | @cons a w b hadj q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have ha_notMem : a ∉ q.support := by
      have hnodup := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hfirst_notMem : s(a, w) ∉ q.edges := by
      have hnodup := hp.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    by_cases heq : s(c, d) = s(a, w)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨Walk.nil, q, Walk.IsPath.nil, hq_path, by simp [Nat.add_comm],
          fun x hx ↦ by simp at hx; simp [hx], fun e he ↦ by simp at he, fun e he ↦ ?_⟩
        exact ⟨List.mem_cons_of_mem _ he, fun h ↦ hfirst_notMem (h ▸ he)⟩
      · right
        refine ⟨Walk.nil, q, Walk.IsPath.nil, hq_path, by simp [Nat.add_comm],
          fun x hx ↦ by simp at hx; simp [hx], fun e he ↦ by simp at he, fun e he ↦ ?_⟩
        refine ⟨List.mem_cons_of_mem _ he, fun h ↦ hfirst_notMem ?_⟩
        rw [Sym2.eq_swap]
        exact h ▸ he
    · have hmem_q : s(c, d) ∈ q.edges := by
        rw [Walk.edges_cons, List.mem_cons] at hmem
        exact hmem.resolve_left heq
      rcases ih hq_path hmem_q with
        ⟨q₁, q₂, hq₁, hq₂, hlen, hsup₁, he₁, he₂⟩ |
        ⟨q₁, q₂, hq₁, hq₂, hlen, hsup₁, he₁, he₂⟩
      · left
        refine ⟨Walk.cons hadj q₁, q₂,
          hq₁.cons (fun ha ↦ ha_notMem (hsup₁ a ha)), hq₂,
          by simp only [Walk.length_cons]; omega,
          fun x hx ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
        · rw [Walk.support_cons, List.mem_cons] at hx ⊢
          exact hx.imp_right (hsup₁ x)
        · rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨List.mem_cons_self, Ne.symm heq⟩
          · exact ⟨List.mem_cons_of_mem _ (he₁ e he).1, (he₁ e he).2⟩
        · exact ⟨List.mem_cons_of_mem _ (he₂ e he).1, (he₂ e he).2⟩
      · right
        refine ⟨Walk.cons hadj q₁, q₂,
          hq₁.cons (fun ha ↦ ha_notMem (hsup₁ a ha)), hq₂,
          by simp only [Walk.length_cons]; omega,
          fun x hx ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
        · rw [Walk.support_cons, List.mem_cons] at hx ⊢
          exact hx.imp_right (hsup₁ x)
        · rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨List.mem_cons_self, Ne.symm heq⟩
          · exact ⟨List.mem_cons_of_mem _ (he₁ e he).1, (he₁ e he).2⟩
        · exact ⟨List.mem_cons_of_mem _ (he₂ e he).1, (he₂ e he).2⟩

private lemma edist_le_of_edges_subset {V : Type*} {G G' : SimpleGraph V} {a b : V}
    (w : G'.Walk a b) (hsub : ∀ e ∈ w.edges, e ∈ G.edgeSet) {r : ℕ} (hlen : w.length ≤ r) :
    G.edist a b ≤ (r : ℕ∞) :=
  calc G.edist a b ≤ ((w.transfer G hsub).length : ℕ∞) := (w.transfer G hsub).edist_le
    _ = (w.length : ℕ∞) := by simp
    _ ≤ (r : ℕ∞) := Nat.cast_le.mpr hlen

private lemma le_egirth_sup_edge {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {u v : V}
    (hℓ : 3 ≤ ℓ) (hgirth : (ℓ : ℕ∞) ≤ G.egirth)
    (hdist : ¬ G.edist u v ≤ ((ℓ - 2 : ℕ) : ℕ∞)) :
    (ℓ : ℕ∞) ≤ (G ⊔ edge u v).egirth := by
  rw [le_egirth]
  intro a c hc
  by_contra hlt
  have hclen : c.length < ℓ := Nat.cast_lt.mp (not_le.mp hlt)
  by_cases hmem : s(u, v) ∈ c.edges
  · obtain ⟨p, _, hplen, hpedges⟩ := exists_path_of_mem_edges_isCycle hc hmem
    have hp_sub : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      have ⟨hec, hne⟩ := (hpedges e).mp he
      have heG' := c.edges_subset_edgeSet hec
      rw [edgeSet_sup] at heG'
      exact heG'.elim id fun heE ↦ (hne (edgeSet_edge_subset heE)).elim
    exact hdist (edist_le_of_edges_subset p hp_sub (by omega))
  · have hc_sub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have heG' := c.edges_subset_edgeSet he
      rw [edgeSet_sup] at heG'
      exact heG'.elim id fun heE ↦ (hmem ((edgeSet_edge_subset heE : e = s(u, v)) ▸ he)).elim
    have hge := le_egirth.mp hgirth a (c.transfer G hc_sub) ((Walk.isCycle_transfer hc_sub).mpr hc)
    simp only [Walk.length_transfer, Nat.cast_le] at hge
    omega

private lemma le_egirth_switch {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {x y u v : V}
    (hℓ : 3 ≤ ℓ) (hgirth : (ℓ : ℕ∞) ≤ G.egirth) (hxy : G.Adj x y)
    (hux : ¬ G.edist u x ≤ ((ℓ - 2 : ℕ) : ℕ∞))
    (huy : ¬ G.edist u y ≤ ((ℓ - 2 : ℕ) : ℕ∞))
    (hvy : ¬ G.edist v y ≤ ((ℓ - 2 : ℕ) : ℕ∞)) :
    (ℓ : ℕ∞) ≤ ((G.deleteEdges {s(x, y)}) ⊔ edge u x ⊔ edge v y).egirth := by
  let H := G.deleteEdges {s(x, y)}
  let G' := H ⊔ edge u x ⊔ edge v y
  have hH_le : H ≤ G := deleteEdges_le _
  have huy_ne : u ≠ y := fun h ↦ huy (by simp [h])
  have hne_edges : s(u, x) ≠ s(v, y) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, hxy'⟩ | ⟨huy', _⟩
    · exact hxy.ne hxy'
    · exact huy_ne huy'
  have mem_H_of_avoid : ∀ {a b : V} (w : G'.Walk a b),
      s(u, x) ∉ w.edges → s(v, y) ∉ w.edges → ∀ e ∈ w.edges, e ∈ H.edgeSet := by
    intro a b w h1 h2 e he
    have heG' := w.edges_subset_edgeSet he
    simp only [G', edgeSet_sup, Set.mem_union] at heG'
    rcases heG' with (heH | heux) | hevy
    · exact heH
    · exact (h1 ((edgeSet_edge_subset heux : e = s(u, x)) ▸ he)).elim
    · exact (h2 ((edgeSet_edge_subset hevy : e = s(v, y)) ▸ he)).elim
  rw [le_egirth]
  intro a c hc
  by_contra hlt
  have hclen : c.length < ℓ := Nat.cast_lt.mp (not_le.mp hlt)
  by_cases h1 : s(u, x) ∈ c.edges
  · by_cases h2 : s(v, y) ∈ c.edges
    · obtain ⟨p, hp, hplen, hpedges⟩ := exists_path_of_mem_edges_isCycle hc h1
      have hp_not_ux : s(u, x) ∉ p.edges := fun h ↦ ((hpedges _).mp h).2 rfl
      have hp_mem_vy : s(v, y) ∈ p.edges := (hpedges _).mpr ⟨h2, hne_edges.symm⟩
      rcases split_path_at_edge p hp hp_mem_vy with
        ⟨p₁, p₂, _, hp₂, hsplit, _, _, he₂⟩ |
        ⟨p₁, p₂, _, _, hsplit, _, he₁, _⟩
      · have hp₂_sub : ∀ e ∈ p₂.edges, e ∈ H.edgeSet :=
          mem_H_of_avoid p₂ (fun h ↦ hp_not_ux (he₂ _ h).1) (fun h ↦ (he₂ _ h).2 rfl)
        let qH : H.Walk y x := p₂.transfer H hp₂_sub
        let qG : G.Walk y x := qH.mapLe hH_le
        have hqG_path : qG.IsPath :=
          (Walk.isPath_mapLe hH_le).mpr ((Walk.isPath_transfer hp₂_sub).mpr hp₂)
        have hxy_notMem_qG : s(x, y) ∉ qG.edges := by
          intro hmem
          have hmemH : s(x, y) ∈ qH.edges := by simpa [qG, Walk.mapLe, Walk.edges_map] using hmem
          have hset := qH.edges_subset_edgeSet hmemH
          simp [H, edgeSet_deleteEdges] at hset
        have hcG : (Walk.cons hxy qG).IsCycle :=
          (Walk.cons_isCycle_iff qG hxy).mpr ⟨hqG_path, hxy_notMem_qG⟩
        have hge := le_egirth.mp hgirth x (Walk.cons hxy qG) hcG
        simp only [Walk.length_cons, qG, Walk.length_mapLe, qH, Walk.length_transfer,
          Nat.cast_le] at hge
        omega
      · exact huy <| edist_le_of_edges_subset p₁
          (fun e he ↦ edgeSet_mono hH_le <| mem_H_of_avoid p₁
            (fun h ↦ hp_not_ux (he₁ _ h).1) (fun h ↦ (he₁ _ h).2 rfl) e he) (by omega)
    · obtain ⟨p, _, hplen, hpedges⟩ := exists_path_of_mem_edges_isCycle hc h1
      exact hux <| edist_le_of_edges_subset p
        (fun e he ↦ edgeSet_mono hH_le <| mem_H_of_avoid p
          (fun h ↦ ((hpedges _).mp h).2 rfl) (fun h ↦ h2 ((hpedges _).mp h).1) e he) (by omega)
  · by_cases h2 : s(v, y) ∈ c.edges
    · obtain ⟨p, _, hplen, hpedges⟩ := exists_path_of_mem_edges_isCycle hc h2
      exact hvy <| edist_le_of_edges_subset p
        (fun e he ↦ edgeSet_mono hH_le <| mem_H_of_avoid p
          (fun h ↦ h1 ((hpedges _).mp h).1) (fun h ↦ ((hpedges _).mp h).2 rfl) e he) (by omega)
    · have hc_sub : ∀ e ∈ c.edges, e ∈ G.edgeSet :=
        fun e he ↦ edgeSet_mono hH_le (mem_H_of_avoid c h1 h2 e he)
      have hge := le_egirth.mp hgirth a (c.transfer G hc_sub)
        ((Walk.isCycle_transfer hc_sub).mpr hc)
      simp only [Walk.length_transfer, Nat.cast_le] at hge
      omega

/-! ### BFS ball cardinality bound -/

private lemma exists_neighbor_edist_pred {V : Type*} {G : SimpleGraph V} {u w : V} {j : ℕ}
    (hdist : G.edist u w = ((j + 1 : ℕ) : ℕ∞)) :
    ∃ z : V, G.Adj z w ∧ G.edist u z = (j : ℕ∞) := by
  obtain ⟨p, hplen⟩ := exists_walk_of_edist_eq_coe hdist
  let z := p.getVert j
  have hadj : G.Adj z w := by
    have h := p.adj_getVert_succ (i := j) (by omega)
    have hlast : p.getVert (j + 1) = w := by
      rw [← hplen]
      exact p.getVert_length
    simpa [z, hlast] using h
  have hle : G.edist u z ≤ (j : ℕ∞) := by
    have htake : (p.take j).length = j := by
      rw [Walk.take_length, hplen]
      exact Nat.min_eq_left (Nat.le_succ j)
    calc G.edist u z ≤ ((p.take j).length : ℕ∞) := (p.take j).edist_le
      _ = (j : ℕ∞) := by rw [htake]
  have hge : (j : ℕ∞) ≤ G.edist u z := by
    have htri : G.edist u w ≤ G.edist u z + G.edist z w := G.edist_triangle
    rw [hdist, edist_eq_one_iff_adj.mpr hadj] at htri
    have hne_top : G.edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top j) hle
    lift G.edist u z to ℕ using hne_top with d hd
    norm_cast at htri ⊢
    omega
  exact ⟨z, hadj, le_antisymm hle hge⟩

private lemma card_edist_eq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {u : V}
    (hdeg : ∀ w : V, G.degree w ≤ k) (hdegu : G.degree u ≤ k - 1) :
    ∀ j : ℕ, 1 ≤ j →
      (by classical exact (Finset.univ.filter (fun w : V ↦ G.edist u w = (j : ℕ∞))).card) ≤
        (k - 1) ^ j := by
  classical
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hEq : Finset.univ.filter (fun w : V ↦ G.edist u w = ((1 : ℕ) : ℕ∞)) =
          G.neighborFinset u := by
        ext w
        simp [edist_eq_one_iff_adj]
      rw [hEq, card_neighborFinset_eq_degree, pow_one]
      exact hdegu
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      let Lm := Finset.univ.filter (fun w : V ↦ G.edist u w = (m : ℕ∞))
      let Lm1 := Finset.univ.filter (fun w : V ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞))
      have hsub : Lm1 ⊆ Lm.biUnion (fun z ↦
          (G.neighborFinset z).filter (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞))) := by
        intro w hw
        simp only [Lm1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨z, hadj, hz⟩ := exists_neighbor_edist_pred hw
        simp only [Lm, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_neighborFinset]
        exact ⟨z, hz, hadj, hw⟩
      have hbranch : ∀ z ∈ Lm,
          ((G.neighborFinset z).filter (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞))).card ≤
            k - 1 := by
        intro z hz
        simp only [Lm, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hzm : G.edist u z = (((m - 1) + 1 : ℕ) : ℕ∞) := by
          have : m - 1 + 1 = m := by omega
          simpa [this] using hz
        obtain ⟨y, hyz, hy⟩ := exists_neighbor_edist_pred hzm
        have hsub' : (G.neighborFinset z).filter (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞)) ⊆
            (G.neighborFinset z).erase y := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
          refine ⟨?_, hw.1⟩
          rintro rfl
          rw [hy] at hw
          have hEqN : m - 1 = m + 1 := Nat.cast_injective hw.2
          omega
        calc ((G.neighborFinset z).filter (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞))).card
            ≤ ((G.neighborFinset z).erase y).card := Finset.card_le_card hsub'
          _ = G.degree z - 1 := by
            rw [card_erase_of_mem ((mem_neighborFinset G z y).mpr hyz.symm),
              card_neighborFinset_eq_degree]
          _ ≤ k - 1 := Nat.sub_le_sub_right (hdeg z) 1
      calc Lm1.card
          ≤ (Lm.biUnion (fun z ↦
              (G.neighborFinset z).filter (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ z ∈ Lm, ((G.neighborFinset z).filter
              (fun w ↦ G.edist u w = ((m + 1 : ℕ) : ℕ∞))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Lm, (k - 1) := Finset.sum_le_sum hbranch
        _ = Lm.card * (k - 1) := by simp
        _ ≤ (k - 1) ^ m * (k - 1) := Nat.mul_le_mul_right (k - 1) (ih hm1)
        _ = (k - 1) ^ (m + 1) := by rw [pow_succ]

private lemma card_edist_le_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {u : V}
    (hdeg : ∀ w : V, G.degree w ≤ k) (hdegu : G.degree u ≤ k - 1) (r : ℕ) :
    (by classical exact (Finset.univ.filter (fun w : V ↦ G.edist u w ≤ (r : ℕ∞))).card) ≤
      1 + ∑ i ∈ Finset.Icc 1 r, (k - 1) ^ i := by
  classical
  let B := Finset.univ.filter (fun w : V ↦ G.edist u w ≤ (r : ℕ∞))
  let L : ℕ → Finset V := fun j ↦ Finset.univ.filter (fun w : V ↦ G.edist u w = (j : ℕ∞))
  have hsub : B ⊆ {u} ∪ (Finset.Icc 1 r).biUnion L := by
    intro w hw
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hne_top : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hw
    lift G.edist u w to ℕ using hne_top with d hd
    have hdr : d ≤ r := Nat.cast_le.mp hw
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Icc, L,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hd0 : d = 0
    · left
      subst hd0
      exact (edist_eq_zero_iff.mp hd.symm).symm
    · right
      exact ⟨d, ⟨Nat.pos_of_ne_zero hd0, hdr⟩, hd.symm⟩
  calc B.card
      ≤ ({u} ∪ (Finset.Icc 1 r).biUnion L).card := Finset.card_le_card hsub
    _ ≤ ({u} : Finset V).card + ((Finset.Icc 1 r).biUnion L).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ i ∈ Finset.Icc 1 r, (L i).card := by
      simp only [Finset.card_singleton]
      exact Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ i ∈ Finset.Icc 1 r, (k - 1) ^ i := by
      refine Nat.add_le_add_left (Finset.sum_le_sum fun i hi ↦ ?_) 1
      exact card_edist_eq_le G hdeg hdegu i (Finset.mem_Icc.mp hi).1

/-! ### Finding an edge outside the forbidden balls and edge-switching -/

private lemma exists_adj_in_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset V} {u : V} (huS : u ∈ S)
    (hdeg : ∀ z : V, G.degree z ≤ k)
    (hdegW : ∀ w ∈ Finset.univ \ S, G.degree w = k)
    (hnadj_u : ∀ w ∈ Finset.univ \ S, ¬ G.Adj u w)
    (hcard : S.card ≤ (Finset.univ \ S).card) :
    ∃ x ∈ Finset.univ \ S, ∃ y ∈ Finset.univ \ S, G.Adj x y := by
  let W := Finset.univ \ S
  change S.card ≤ W.card at hcard
  by_contra hno
  push Not at hno
  have hsub : ∀ w ∈ W, G.neighborFinset w ⊆ S.erase u := by
    intro w hw z hz
    have hadj : G.Adj w z := (mem_neighborFinset G w z).mp hz
    have hzW : z ∉ W := fun hzW ↦ hno w hw z hzW hadj
    have hzS : z ∈ S := by
      simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hzW
      exact hzW
    have hzu : z ≠ u := by
      rintro rfl
      exact hnadj_u w hw hadj.symm
    exact Finset.mem_erase.mpr ⟨hzu, hzS⟩
  have hLHS : ∑ w ∈ W, ∑ z ∈ S.erase u, (if G.Adj w z then 1 else 0) = W.card * k := by
    have hterm : ∀ w ∈ W,
        ∑ z ∈ S.erase u, (if G.Adj w z then 1 else 0) = k := by
      intro w hw
      rw [← Finset.card_filter]
      have hEq : (S.erase u).filter (fun z ↦ G.Adj w z) = G.neighborFinset w := by
        ext z
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub w hw ((mem_neighborFinset G w z).mpr h), h⟩⟩
      rw [hEq, card_neighborFinset_eq_degree, hdegW w hw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ z ∈ S.erase u, ∑ w ∈ W, (if G.Adj w z then 1 else 0) ≤
      (S.card - 1) * k := by
    calc ∑ z ∈ S.erase u, ∑ w ∈ W, (if G.Adj w z then 1 else 0)
        ≤ ∑ _z ∈ S.erase u, k := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [← Finset.card_filter]
          have hsub' : W.filter (fun w ↦ G.Adj w z) ⊆ G.neighborFinset z := by
            intro w hw
            simp only [Finset.mem_filter, mem_neighborFinset] at hw ⊢
            exact hw.2.symm
          calc (W.filter (fun w ↦ G.Adj w z)).card
              ≤ (G.neighborFinset z).card := Finset.card_le_card hsub'
            _ = G.degree z := card_neighborFinset_eq_degree G z
            _ ≤ k := hdeg z
      _ = (S.erase u).card * k := by simp
      _ = (S.card - 1) * k := by rw [card_erase_of_mem huS]
  have hcomm : ∑ w ∈ W, ∑ z ∈ S.erase u, (if G.Adj w z then 1 else 0) =
      ∑ z ∈ S.erase u, ∑ w ∈ W, (if G.Adj w z then 1 else 0) :=
    Finset.sum_comm
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hineq : W.card * k ≤ (S.card - 1) * k := by
    rw [← hLHS, hcomm]
    exact hRHS
  have hWle : W.card ≤ S.card - 1 := Nat.le_of_mul_le_mul_right hineq hk
  omega

private lemma exists_switch_better {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k ℓ : ℕ} {x y u v : V}
    (hℓ : 3 ≤ ℓ) (hdeg : ∀ w : V, G.degree w ≤ k) (hgirth : (ℓ : ℕ∞) ≤ G.egirth)
    (hxy : G.Adj x y) (hvx_ne : v ≠ x)
    (hux : ¬ G.edist u x ≤ ((ℓ - 2 : ℕ) : ℕ∞))
    (huy : ¬ G.edist u y ≤ ((ℓ - 2 : ℕ) : ℕ∞))
    (hvy : ¬ G.edist v y ≤ ((ℓ - 2 : ℕ) : ℕ∞))
    (hdeg_eq : u = v → G.degree u + 2 ≤ k)
    (hdeg_ne : u ≠ v → G.degree u < k ∧ G.degree v < k) :
    ∃ G' : SimpleGraph V,
      (by classical exact (∀ w : V, G'.degree w ≤ k) ∧ (ℓ : ℕ∞) ≤ G'.egirth ∧
        G'.edgeFinset.card = G.edgeFinset.card + 1) := by
  classical
  have hux_ne : u ≠ x := fun h ↦ hux (by simp [h])
  have huy_ne : u ≠ y := fun h ↦ huy (by simp [h])
  have hvy_ne : v ≠ y := fun h ↦ hvy (by simp [h])
  have hux_nadj : ¬ G.Adj u x := fun h ↦ hux <| by
    rw [edist_eq_one_iff_adj.mpr h]
    exact Nat.cast_le.mpr (by omega)
  have hvy_nadj : ¬ G.Adj v y := fun h ↦ hvy <| by
    rw [edist_eq_one_iff_adj.mpr h]
    exact Nat.cast_le.mpr (by omega)
  let H := G.deleteEdges {s(x, y)}
  have hH_nadj_ux : ¬ H.Adj u x := fun h ↦ hux_nadj ((deleteEdges_le _) h)
  have hG1_nadj_vy : ¬ (H ⊔ edge u x).Adj v y := by
    rintro (h | h)
    · exact hvy_nadj ((deleteEdges_le _) h)
    · rw [edge_adj] at h
      rcases h.1 with ⟨_, hyx⟩ | ⟨_, hyu⟩
      · exact hxy.ne hyx.symm
      · exact huy_ne hyu.symm
  refine ⟨H ⊔ edge u x ⊔ edge v y, fun w ↦ ?_,
    le_egirth_switch hℓ hgirth hxy hux huy hvy, ?_⟩
  · have hF0 : Fintype ((H ⊔ edge u x ⊔ edge v y).neighborSet w) := Fintype.ofFinite _
    have hF1 : Fintype (H.neighborSet w) := Fintype.ofFinite _
    have hF2 : Fintype ((H ⊔ edge u x).neighborSet w) := Fintype.ofFinite _
    have hdeg' : @degree V (H ⊔ edge u x ⊔ edge v y) w hF0 =
        G.degree w - (if w = x ∨ w = y then 1 else 0) +
          (if w = u ∨ w = x then 1 else 0) +
          (if w = v ∨ w = y then 1 else 0) := by
      calc @degree V (H ⊔ edge u x ⊔ edge v y) w hF0
          = @degree V (H ⊔ edge u x) w hF2 + (if w = v ∨ w = y then 1 else 0) :=
            @degree_sup_edge V (H ⊔ edge u x) v y hvy_ne hG1_nadj_vy w hF2 hF0
        _ = @degree V H w hF1 + (if w = u ∨ w = x then 1 else 0) +
              (if w = v ∨ w = y then 1 else 0) := by
            rw [@degree_sup_edge V H u x hux_ne hH_nadj_ux w hF1 hF2]
        _ = G.degree w - (if w = x ∨ w = y then 1 else 0) +
              (if w = u ∨ w = x then 1 else 0) +
              (if w = v ∨ w = y then 1 else 0) := by
            rw [@degree_deleteEdges_singleton V G x y hxy w _ hF1]
    calc _ = @degree V (H ⊔ edge u x ⊔ edge v y) w hF0 := by congr!
      _ = G.degree w - (if w = x ∨ w = y then 1 else 0) +
            (if w = u ∨ w = x then 1 else 0) +
            (if w = v ∨ w = y then 1 else 0) := hdeg'
      _ ≤ k := by
        have hxy_ne : x ≠ y := hxy.ne
        have hdx : 1 ≤ G.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr hxy⟩
        have hdy : 1 ≤ G.degree y := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm⟩
        have hdw : G.degree w ≤ k := hdeg w
        set d3 : ℕ := if w = x ∨ w = y then 1 else 0
        set d2 : ℕ := if w = u ∨ w = x then 1 else 0
        set d1 : ℕ := if w = v ∨ w = y then 1 else 0
        have hd3_le : d3 ≤ G.degree w := by
          dsimp only [d3]
          split_ifs with h3
          · rcases h3 with rfl | rfl <;> assumption
          · exact Nat.zero_le _
        have hd_sum : d1 + d2 ≤ k - G.degree w + d3 := by
          dsimp only [d1, d2, d3]
          by_cases huv : u = v
          · subst huv
            have h2 := hdeg_eq rfl
            by_cases hwu : w = u
            · subst hwu; simp [hux_ne, huy_ne]; omega
            · by_cases hwx : w = x
              · subst hwx; simp [Ne.symm hux_ne, hxy_ne]
              · by_cases hwy : w = y
                · subst hwy; simp [Ne.symm huy_ne, Ne.symm hxy_ne]
                · simp [hwu, hwx, hwy]
          · have ⟨hdu, hdv⟩ := hdeg_ne huv
            by_cases hwu : w = u
            · subst hwu; simp [huv, hux_ne, huy_ne]; omega
            · by_cases hwv : w = v
              · subst hwv; simp [hwu, hvx_ne, hvy_ne]; omega
              · by_cases hwx : w = x
                · subst hwx; simp [hwu, hwv, hxy_ne]
                · by_cases hwy : w = y
                  · subst hwy; simp [hwu, hwv, Ne.symm hxy_ne]
                  · simp [hwu, hwv, hwx, hwy]
        omega
  · calc _ = ((G.deleteEdges {s(x, y)}) ⊔ edge u x ⊔ edge v y).edgeFinset.card := by congr!
      _ = G.edgeFinset.card + 1 :=
        card_edgeFinset_switch G hxy hux_ne hvy_ne hux_nadj hvy_nadj huy_ne

private lemma degree_add_two_le_of_unique_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {u : V}
    (heven : Even (k * Fintype.card V)) (hdegu : G.degree u < k)
    (hother : ∀ w : V, w ≠ u → G.degree w = k) : G.degree u + 2 ≤ k := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ w : V, G.degree w = G.degree u + ∑ w ∈ Finset.univ.erase u, G.degree w :=
    (Finset.add_sum_erase Finset.univ (fun w ↦ G.degree w) (Finset.mem_univ u)).symm
  have herase : ∑ w ∈ Finset.univ.erase u, G.degree w = (Fintype.card V - 1) * k := by
    calc ∑ w ∈ Finset.univ.erase u, G.degree w
        = ∑ _w ∈ Finset.univ.erase u, k :=
          Finset.sum_congr rfl fun w hw ↦ hother w (Finset.mem_erase.mp hw).1
      _ = (Fintype.card V - 1) * k := by
        rw [Finset.sum_const, smul_eq_mul, card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  obtain ⟨m, hm⟩ := heven
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hmul : (Fintype.card V - 1) * k + k = k * Fintype.card V := by
    calc (Fintype.card V - 1) * k + k = (Fintype.card V - 1 + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]
      _ = Fintype.card V * k := by rw [Nat.sub_add_cancel hposV]
      _ = k * Fintype.card V := Nat.mul_comm _ _
  omega

end Helpers

section MainTheorems

/-- For any finite type `V` and integers `k ≥ 2`, `ℓ ≥ 3` with `Even (k * Fintype.card V)` and
`erdosSachsBound k ℓ ≤ Fintype.card V`, there exists a `k`-regular simple graph on `V` whose
extended girth is at least `ℓ`. -/
theorem exists_isRegularOfDegree_and_le_egirth_of_fintype {V : Type*} [Fintype V]
    {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (heven : Even (k * Fintype.card V))
    (hcard : erdosSachsBound k ℓ ≤ Fintype.card V) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree k ∧ (ℓ : ℕ∞) ≤ G.egirth := by
  classical
  let P : SimpleGraph V → Prop := fun G ↦ (∀ w : V, G.degree w ≤ k) ∧ (ℓ : ℕ∞) ≤ G.egirth
  let counts : Finset ℕ :=
    (Finset.range (Fintype.card (Sym2 V) + 1)).filter
      (fun m ↦ ∃ G : SimpleGraph V, P G ∧ G.edgeFinset.card = m)
  have hcounts_nonempty : counts.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⊥,
      ⟨fun _ ↦ by simp, by simp⟩, by simp⟩⟩
  obtain ⟨G, ⟨hdeg, hgirth⟩, hcardG⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem counts hcounts_nonempty)).2
  have hmax : ∀ G' : SimpleGraph V, P G' → G'.edgeFinset.card ≤ G.edgeFinset.card := by
    intro G' hP'
    rw [hcardG]
    exact Finset.le_max' counts _ <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), G', hP', rfl⟩
  refine ⟨G, inferInstance, ?_, hgirth⟩
  intro u
  by_contra hne
  have hdegu_lt : G.degree u < k := lt_of_le_of_ne (hdeg u) hne
  let M : ℕ := ∑ i ∈ Finset.Icc 1 (ℓ - 2), (k - 1) ^ i
  have hM_pos : 1 ≤ M := by
    have hle : (k - 1) ^ 1 ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp only [pow_one] at hle
    omega
  have h4M : 4 * M ≤ Fintype.card V := by simpa [M, erdosSachsBound_def] using hcard
  let B : V → Finset V := fun a ↦ Finset.univ.filter (fun w : V ↦ G.edist a w ≤ ((ℓ - 2 : ℕ) : ℕ∞))
  have hBu : (B u).card ≤ 1 + M := card_edist_le_bound G hdeg (by omega) (ℓ - 2)
  have hnot_add : ∀ a b : V, G.degree a < k → G.degree b < k →
      G.edist a b ≤ ((ℓ - 2 : ℕ) : ℕ∞) := by
    intro a b ha hb
    by_contra hfar
    have hab_ne : a ≠ b := fun h ↦ hfar (by simp [h])
    have hab_nadj : ¬ G.Adj a b := fun h ↦ hfar <| by
      rw [edist_eq_one_iff_adj.mpr h]; exact Nat.cast_le.mpr (by omega)
    have hP₁ : P (G ⊔ edge a b) := by
      refine ⟨fun w ↦ ?_, le_egirth_sup_edge hℓ hgirth hfar⟩
      calc _ = (G ⊔ edge a b).degree w := by congr!
        _ = G.degree w + (if w = a ∨ w = b then 1 else 0) := degree_sup_edge G hab_ne hab_nadj w
        _ ≤ k := by
          split_ifs with hw
          · rcases hw with rfl | rfl <;> omega
          · exact Nat.add_zero _ ▸ hdeg w
    have hle' : G.edgeFinset.card + 1 ≤ G.edgeFinset.card :=
      calc G.edgeFinset.card + 1 = (G ⊔ edge a b).edgeFinset.card :=
            (card_edgeFinset_sup_edge G hab_nadj hab_ne).symm
        _ = _ := by congr!
        _ ≤ G.edgeFinset.card := hmax (G ⊔ edge a b) hP₁
    omega
  have hswitch_contra : ∀ v : V, (B u ∪ B v).card ≤ 2 * M →
      (u = v → G.degree u + 2 ≤ k) → (u ≠ v → G.degree u < k ∧ G.degree v < k) → False := by
    intro v hS_card hdeg_eq hdeg_ne
    let S := B u ∪ B v
    have hS_le_W : S.card ≤ (Finset.univ \ S).card := by
      have hsdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      change S.card ≤ 2 * M at hS_card
      omega
    have huS : u ∈ S := Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp⟩)
    have hdegW : ∀ w ∈ Finset.univ \ S, G.degree w = k := by
      intro w hw
      by_contra hne'
      have hdist := hnot_add u w hdegu_lt (lt_of_le_of_ne (hdeg w) hne')
      simp only [S, B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, not_or] at hw
      exact hw.1 hdist
    have hnadj_u : ∀ w ∈ Finset.univ \ S, ¬ G.Adj u w := by
      intro w hw hadj
      simp only [S, B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, not_or] at hw
      exact hw.1 (by rw [edist_eq_one_iff_adj.mpr hadj]; exact Nat.cast_le.mpr (by omega))
    obtain ⟨x, hxW, y, hyW, hxy⟩ :=
      exists_adj_in_compl G (by omega) huS hdeg hdegW hnadj_u hS_le_W
    simp only [S, B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, not_or] at hxW hyW
    have hvx_ne : v ≠ x := fun h ↦ hxW.2 (by simp [h])
    obtain ⟨G', hdeg', hgirth', hcard'⟩ :=
      exists_switch_better G hℓ hdeg hgirth hxy hvx_ne hxW.1 hyW.1 hyW.2 hdeg_eq hdeg_ne
    have hle := hmax G' ⟨hdeg', hgirth'⟩
    omega
  by_cases hex : ∃ v : V, v ≠ u ∧ G.degree v < k
  · obtain ⟨v, hvu, hdegv_lt⟩ := hex
    have hBv : (B v).card ≤ 1 + M := card_edist_le_bound G hdeg (by omega) (ℓ - 2)
    have huv_dist : G.edist u v ≤ ((ℓ - 2 : ℕ) : ℕ∞) := hnot_add u v hdegu_lt hdegv_lt
    have hinter : 2 ≤ (B u ∩ B v).card := by
      have hpair : ({u, v} : Finset V) ⊆ B u ∩ B v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, edist_comm ▸ huv_dist⟩⟩
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_dist⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvu.symm).symm
        _ ≤ (B u ∩ B v).card := Finset.card_le_card hpair
    have huni := Finset.card_union_add_card_inter (B u) (B v)
    exact hswitch_contra v (by omega) (fun huv ↦ (hvu huv.symm).elim) (fun _ ↦ ⟨hdegu_lt, hdegv_lt⟩)
  · push Not at hex
    have hdegu_two := degree_add_two_le_of_unique_lt G heven hdegu_lt
      fun w hw ↦ le_antisymm (hdeg w) (hex w hw)
    exact hswitch_contra u (by rw [union_self]; omega)
      (fun _ ↦ hdegu_two) (fun h ↦ (h rfl).elim)

/-- For integers `k ≥ 2`, `ℓ ≥ 3`, and `n ≥ erdosSachsBound k ℓ` with `Even (k * n)`, there exists
a `k`-regular simple graph on `Fin n` with extended girth at least `ℓ`. -/
theorem exists_isRegularOfDegree_and_le_egirth {k ℓ n : ℕ}
    (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (heven : Even (k * n)) (hn : erdosSachsBound k ℓ ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree k ∧ (ℓ : ℕ∞) ≤ G.egirth :=
  exists_isRegularOfDegree_and_le_egirth_of_fintype hk hℓ
    (by simpa using heven) (by simpa using hn)

/-- The Erdős–Sachs theorem: for every `k ≥ 2` and `ℓ ≥ 3`, there exists a nonempty `k`-regular
simple graph on `m ≤ erdosSachsBound k ℓ` vertices with extended girth at least `ℓ`. -/
theorem exists_erdos_sachs {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ erdosSachsBound k ℓ ∧
      ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree k ∧ (ℓ : ℕ∞) ≤ G.egirth :=
  ⟨erdosSachsBound k ℓ, erdosSachsBound_pos hk hℓ, le_rfl,
    exists_isRegularOfDegree_and_le_egirth hk hℓ
      ((even_erdosSachsBound k ℓ).mul_left k) le_rfl⟩

/-- For every degree `d ≥ 2` and finite set `L` of forbidden cycle lengths, there exists `n₀` such
that for every `n ≥ n₀` with `Even (d * n)`, there is a `d`-regular simple graph on `Fin n`
containing no copy of `cycleGraph m` (for `m ∈ L`, `3 ≤ m`) and no cycle of length in `L`. -/
theorem exists_isRegularOfDegree_free_cycleGraphs {d : ℕ} (hd : 2 ≤ d) (L : Finset ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree d ∧
        (∀ m ∈ L, 3 ≤ m → (cycleGraph m).Free G) ∧
        (∀ v (c : G.Walk v v), c.IsCycle → c.length ∉ L) := by
  let ℓ := max 3 (L.sup id + 1)
  refine ⟨erdosSachsBound d ℓ, fun n hn heven ↦ ?_⟩
  obtain ⟨G, hdec, hreg, hgirth⟩ :=
    exists_isRegularOfDegree_and_le_egirth hd (le_max_left 3 _) heven hn
  have hno_len : ∀ v (c : G.Walk v v), c.IsCycle → c.length ∉ L := by
    intro v c hc hmem
    have hge : (ℓ : ℕ∞) ≤ (c.length : ℕ∞) := le_egirth.mp hgirth v c hc
    have hgeN : ℓ ≤ c.length := Nat.cast_le.mp hge
    have hle_sup : c.length ≤ L.sup id := Finset.le_sup (f := id) hmem
    omega
  refine ⟨G, hdec, hreg, fun m hm hm3 hcont ↦ ?_, hno_len⟩
  obtain ⟨v, c, hc, rfl⟩ := (cycleGraph_isContained_iff (by omega)).mp hcont
  exact hno_len v c hc hm

end MainTheorems

section Witnesses

/-- Positive `[Nontrivial]` witness: `cycleGraph 4` is `2`-regular and has extended girth at least
`4`. -/
theorem cycleGraph_four_isRegularOfDegree_and_four_le_egirth :
    (cycleGraph 4).IsRegularOfDegree 2 ∧ (4 : ℕ∞) ≤ (cycleGraph 4).egirth := by
  refine ⟨fun _ ↦ cycleGraph_degree_three_le, le_egirth.mpr fun v c hc ↦ ?_⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hne3 : c.length ≠ 3 := by
    intro hlen
    have h01 : (cycleGraph 4).Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : (cycleGraph 4).Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have h23 : (cycleGraph 4).Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
    have h30 : c.getVert 3 = c.getVert 0 := by
      rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
    rw [h30] at h23
    have hnotri : ∀ a b d : Fin 4,
        (cycleGraph 4).Adj a b → (cycleGraph 4).Adj b d → ¬ (cycleGraph 4).Adj d a := by
      decide
    exact hnotri (c.getVert 0) (c.getVert 1) (c.getVert 2) h01 h12 h23
  change ((4 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

/-- Negative `[Nontrivial]` witness: the complete graph on `Fin 4` is `3`-regular but has extended
girth strictly less than `4`. -/
theorem top_fin_four_isRegularOfDegree_and_egirth_lt_four :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (⊤ : SimpleGraph (Fin 4)).egirth < (4 : ℕ∞) := by
  refine ⟨IsRegularOfDegree.top, ?_⟩
  have hcard : (3 : ℕ∞) ≤ ENat.card (Fin 4) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  rw [egirth_top hcard]
  decide

end Witnesses

end SimpleGraph
