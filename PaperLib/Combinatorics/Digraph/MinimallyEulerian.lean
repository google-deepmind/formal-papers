module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Eulerian

/-!
# Minimally Eulerian Directed Graphs

This module develops minimally Eulerian directed graphs on a finite vertex type `V` (permitting
self-loops a priori, and proving that minimal Eulerianity forces looplessness), building on
`PaperLib.Combinatorics.Digraph.Eulerian`, `PaperLib.Combinatorics.Digraph.DirectedPathCycle`,
and `PaperLib.Combinatorics.Digraph.Connectivity`:

1. **Cycle digraphs (`Digraph.cycleDigraph`) and deletion**:
   the spanning subdigraph of consecutive closing arcs of a vertex list `C : List V`, with
   balancedness (`IsDirectedCycle.isBalanced_cycleDigraph`) and equivalence with arrow deletion
   `D.deleteArrows {a | a ∈ c.arrows}` for simple arrow-walk cycles `c`.
2. **Minimally Eulerian digraphs (`Digraph.IsMinimallyEulerian`)**:
   connected balanced digraphs admitting no proper connected balanced spanning subdigraph,
   equivalently connected balanced digraphs disconnected by deleting any simple directed cycle
   (`Digraph.isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected` and
   `Digraph.isMinimallyEulerian_iff_forall_isCycle_not_connected`), together with looplessness,
   strong connectivity, converse symmetry, and digraph isomorphism invariance.
3. **Subdigraph existence, hereditary minimality, and `Fin 3` witnesses**:
   existence of a minimally Eulerian spanning subdigraph inside every connected balanced digraph
   (`Digraph.exists_isMinimallyEulerian_le`), hereditary minimal Eulerianity of every connected
   balanced induced subdigraph `(E.induce U)` of `E ≤ D`
   (`Digraph.IsMinimallyEulerian.induce_isMinimallyEulerian`), and `Fin 3` witnesses separating
   `directedCycle 3` from `(⊤ : Digraph (Fin 3)).loopless` and `(⊥ : Digraph (Fin 3))`.

## Main declarations

- `Digraph.cycleDigraph`, `Digraph.cycleDigraph_nil`, `Digraph.cycleDigraph_cons_adj`,
  `Digraph.IsDirectedCycle.cycleDigraph_le`, `Digraph.IsDirectedCycle.cycleDigraph_ne_bot`,
  `Digraph.IsDirectedCycle.isBalanced_cycleDigraph`
- `Digraph.IsMinimallyEulerian`, `Digraph.isMinimallyEulerian_def`,
  `Digraph.isMinimallyEulerian_iff`,
  `Digraph.isMinimallyEulerian_iff_forall_isCycle_not_connected`,
  `Digraph.isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected`
- `Digraph.IsMinimallyEulerian.connected`, `Digraph.IsMinimallyEulerian.nonempty`,
  `Digraph.IsMinimallyEulerian.isBalanced`, `Digraph.IsMinimallyEulerian.isStronglyConnected`,
  `Digraph.IsMinimallyEulerian.isLoopless`, `Digraph.isMinimallyEulerian_reverse_iff`,
  `Digraph.Iso.isMinimallyEulerian_iff`
- `Digraph.exists_isMinimallyEulerian_le`,
  `Digraph.IsMinimallyEulerian.induce_isMinimallyEulerian`,
  `Digraph.isMinimallyEulerian_directedCycle_fin3`,
  `Digraph.not_isMinimallyEulerian_top_loopless_fin3`,
  `Digraph.not_isMinimallyEulerian_bot_fin3`

## References

* Enrico Celestino Colón, John Urschel, *Hamilton Powers of Eulerian Digraphs*, arXiv:2210.10259
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Relation

namespace Digraph

section CycleDigraph
variable {V : Type*}

/-- The spanning subdigraph of cyclic arcs traced by a vertex list `C` (together with its closing
arc from `C.getLast` to `C.head`). Returns `⊥` on `[]`. -/
def cycleDigraph : List V → Digraph V
  | [] => ⊥
  | a :: rest => ⟨fun u v ↦ (u, v) ∈ (a :: rest).zip (rest ++ [a])⟩

/-- Definitional unfolding of `Digraph.cycleDigraph`. -/
lemma cycleDigraph_def (C : List V) :
    cycleDigraph C =
      match C with
      | [] => ⊥
      | a :: rest => ⟨fun u v ↦ (u, v) ∈ (a :: rest).zip (rest ++ [a])⟩ := by
  cases C <;> rfl

/-- On the empty list, `cycleDigraph [] = ⊥`. -/
@[simp] theorem cycleDigraph_nil : cycleDigraph ([] : List V) = ⊥ := rfl

/-- Adjacency characterization for `cycleDigraph (a :: rest)`. -/
@[simp, grind =] theorem cycleDigraph_cons_adj (a : V) (rest : List V) (u v : V) :
    (cycleDigraph (a :: rest)).Adj u v ↔ (u, v) ∈ (a :: rest).zip (rest ++ [a]) := .rfl

private lemma mem_zip_append_singleton_adj {D : Digraph V} :
    ∀ (l : List V) (a : V), (l ++ [a]).IsChain D.Adj →
      ∀ {u v : V}, (u, v) ∈ l.zip (l.tail ++ [a]) → D.Adj u v
  | [], _, _, _, _, hp => by simp at hp
  | [x], a, hl, u, v, hp => by
    simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    simpa [List.isChain_cons_cons] using hl
  | x :: y :: rest, a, hl, u, v, hp => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
      Prod.mk.injEq] at hp
    have hxy : D.Adj x y ∧ ((y :: rest) ++ [a]).IsChain D.Adj := by
      simpa [List.isChain_cons_cons] using hl
    rcases hp with ⟨rfl, rfl⟩ | hrest
    · exact hxy.1
    · exact mem_zip_append_singleton_adj (y :: rest) a hxy.2 hrest

private lemma isChain_append_singleton_of_isDirectedCycle {D : Digraph V} {a : V}
    {rest : List V} (hC : D.IsDirectedCycle (a :: rest)) :
    ((a :: rest) ++ [a]).IsChain D.Adj := by
  rw [List.isChain_append]
  refine ⟨hC.isChain, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
  have hx' : x = (a :: rest).getLast hC.ne_nil := by
    simpa [List.getLast?_eq_some_getLast hC.ne_nil, eq_comm] using hx
  have hy' : a = y := by simpa using hy
  rw [hx', ← hy']
  simpa using hC.adj_getLast_head

/-- Every directed cycle `C` in `D` defines a subdigraph `cycleDigraph C ≤ D`. -/
theorem IsDirectedCycle.cycleDigraph_le {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : cycleDigraph C ≤ D := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    intro u v huv
    exact mem_zip_append_singleton_adj (a :: rest) a
      (isChain_append_singleton_of_isDirectedCycle hC) huv

/-- For a nonempty directed cycle `C`, `cycleDigraph C` is nonempty (`≠ ⊥`). -/
theorem IsDirectedCycle.cycleDigraph_ne_bot {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : cycleDigraph C ≠ ⊥ := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    intro hbot
    cases rest with
    | nil =>
      have hadj : (cycleDigraph [a]).Adj a a := by simp
      rw [hbot] at hadj; exact hadj
    | cons b t =>
      have hadj : (cycleDigraph (a :: b :: t)).Adj a b := by simp
      rw [hbot] at hadj; exact hadj

private lemma zip_fst_mem_iff_unique {L M : List V} (hL : L.Nodup) (hlen : L.length = M.length)
    (u : V) :
    (∃ v, (u, v) ∈ L.zip M) ↔ u ∈ L := by
  induction L generalizing M with
  | nil => simp
  | cons x xs ih =>
    cases M with
    | nil => simp at hlen
    | cons y ys =>
      have hnd := List.nodup_cons.mp hL
      have ih' := ih hnd.2 (by simpa using hlen)
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨v, ⟨rfl, _⟩ | hmem⟩
        · exact .inl rfl
        · exact .inr (ih'.mp ⟨v, hmem⟩)
      · rintro (rfl | hu)
        · exact ⟨y, .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨v, hv⟩ := ih'.mpr hu
          exact ⟨v, .inr hv⟩

private lemma zip_fst_unique {L M : List V} (hL : L.Nodup) {u v₁ v₂ : V}
    (h₁ : (u, v₁) ∈ L.zip M) (h₂ : (u, v₂) ∈ L.zip M) : v₁ = v₂ := by
  induction L generalizing M with
  | nil => simp at h₁
  | cons x xs ih =>
    cases M with
    | nil => simp at h₁
    | cons y ys =>
      have hnd := List.nodup_cons.mp hL
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨hux, rfl⟩ | h₂'
      · rfl
      · exfalso
        exact hnd.1 ((List.of_mem_zip h₂').1)
      · exfalso
        exact hnd.1 (hux ▸ (List.of_mem_zip h₁').1)
      · exact ih hnd.2 h₁' h₂'

private lemma zip_snd_unique {L M : List V} (hM : M.Nodup) {u₁ u₂ v : V}
    (h₁ : (u₁, v) ∈ L.zip M) (h₂ : (u₂, v) ∈ L.zip M) : u₁ = u₂ := by
  induction L generalizing M with
  | nil => simp at h₁
  | cons x xs ih =>
    cases M with
    | nil => simp at h₁
    | cons y ys =>
      have hnd := List.nodup_cons.mp hM
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁' <;> rcases h₂ with ⟨rfl, hyv⟩ | h₂'
      · rfl
      · exfalso
        exact hnd.1 ((List.of_mem_zip h₂').2)
      · exfalso
        exact hnd.1 (hyv ▸ (List.of_mem_zip h₁').2)
      · exact ih hnd.2 h₁' h₂'

private lemma mem_zip_swap {X Y : List V} {p : V × V} (hp : p ∈ X.zip Y) : p.swap ∈ Y.zip X := by
  induction X generalizing Y with
  | nil => simp at hp
  | cons x xs ih =>
    cases Y with
    | nil => simp at hp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp ⊢
      rcases hp with rfl | hrest
      · exact .inl rfl
      · exact .inr (ih hrest)

/-- Every directed cycle `C` yields a balanced subdigraph `cycleDigraph C`. -/
theorem IsDirectedCycle.isBalanced_cycleDigraph [Fintype V] {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C) : (cycleDigraph C).IsBalanced := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    have hLnd : (a :: rest).Nodup := hC.nodup
    have hMnd : (rest ++ [a]).Nodup := by
      have hrot : (a :: rest).rotate 1 = rest ++ [a] := by simp
      rw [← hrot]
      exact List.nodup_rotate.mpr hLnd
    have hlen : (a :: rest).length = (rest ++ [a]).length := by simp
    intro u
    rw [inDegree_def, outDegree_def]
    by_cases hu : u ∈ a :: rest
    · have hu_in : u ∈ rest ++ [a] := by simpa [or_comm] using hu
      obtain ⟨v, hv⟩ := (zip_fst_mem_iff_unique hLnd hlen u).mpr hu
      obtain ⟨w, hw'⟩ := (zip_fst_mem_iff_unique hMnd hlen.symm u).mpr hu_in
      have hw : (w, u) ∈ (a :: rest).zip (rest ++ [a]) := mem_zip_swap hw'
      have hout : (cycleDigraph (a :: rest)).outNeighborSet u = {v} := by
        ext y
        simp only [mem_outNeighborSet_iff, cycleDigraph_cons_adj, Set.mem_singleton_iff]
        exact ⟨fun hy ↦ zip_fst_unique hLnd hy hv, fun hy ↦ hy ▸ hv⟩
      have hin : (cycleDigraph (a :: rest)).inNeighborSet u = {w} := by
        ext x
        simp only [mem_inNeighborSet_iff, cycleDigraph_cons_adj, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ zip_snd_unique hMnd hx hw, fun hx ↦ hx ▸ hw⟩
      rw [hout, hin, Set.ncard_singleton, Set.ncard_singleton]
    · have hout_empty : (cycleDigraph (a :: rest)).outNeighborSet u = ∅ := by
        ext y
        simp only [mem_outNeighborSet_iff, cycleDigraph_cons_adj, Set.mem_empty_iff_false,
          iff_false]
        intro hy
        exact hu ((List.of_mem_zip hy).1)
      have hin_empty : (cycleDigraph (a :: rest)).inNeighborSet u = ∅ := by
        ext x
        simp only [mem_inNeighborSet_iff, cycleDigraph_cons_adj, Set.mem_empty_iff_false,
          iff_false]
        intro hx
        have hmem : u ∈ rest ++ [a] := (List.of_mem_zip hx).2
        exact hu (by simpa [or_comm] using hmem)
      rw [hout_empty, hin_empty, Set.ncard_empty]

private lemma zip_append_singleton {α β : Type*} :
    ∀ {l₁ : List α} {r₁ : List β}, l₁.length = r₁.length →
      ∀ (x : α) (y : β), (l₁ ++ [x]).zip (r₁ ++ [y]) = l₁.zip r₁ ++ [(x, y)]
  | [], [], _, x, y => rfl
  | a :: as, b :: bs, h, x, y => by
    simp only [List.cons_append, List.zip_cons_cons, List.length_cons] at h ⊢
    exact congrArg ((a, b) :: ·) (zip_append_singleton (by omega) x y)

private lemma map_endpoints_arrows {U : Type*} {Q : U → U → Type*} {s : U} :
    ∀ {t : U} (p : TauCeti.ArrowWalk Q s t),
      (p.arrows.map fun a ↦ (a.1, a.2.1)) = p.vertices.dropLast.zip p.vertices.tail
  | _, @Quiver.Path.nil _ .(_) _ => by simp
  | _, @Quiver.Path.cons _ .(_) _ x y p e => by
    let p' : TauCeti.ArrowWalk Q s x := p
    let e' : Q x y := e
    have ih := map_endpoints_arrows p'
    have hdrop : (TauCeti.ArrowWalk.cons p' e').vertices.dropLast = p'.vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil U ⟨Q⟩ s x p'
    have htail : (TauCeti.ArrowWalk.cons p' e').vertices.tail = p'.vertices.tail ++ [y] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil hne]
    have hlen : p'.vertices.dropLast.length = p'.vertices.tail.length := by
      rw [List.length_dropLast, List.length_tail]
    have hlast : p'.vertices.dropLast ++ [x] = p'.vertices :=
      @Quiver.Path.dropLast_append_end_eq U ⟨Q⟩ s x p'
    change ((TauCeti.ArrowWalk.cons p' e').arrows.map fun a ↦ (a.1, a.2.1)) =
      (TauCeti.ArrowWalk.cons p' e').vertices.dropLast.zip
        (TauCeti.ArrowWalk.cons p' e').vertices.tail
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, hdrop, htail]
    nth_rw 1 [← hlast]
    rw [zip_append_singleton hlen, ih]

private lemma arrowWalk_isCycle_of_isDirectedCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧
      ∀ x y : V, (cycleDigraph C).Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows := by
  classical
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    have hchain_app : ((a :: rest) ++ [a]).IsChain D.Adj :=
      isChain_append_singleton_of_isDirectedCycle hC
    obtain ⟨c, hc_vert⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain (Q := D.AdjHom)
      (l := (a :: rest) ++ [a]) (by simpa using hchain_app) rfl List.getLast?_concat
    have hc_len : 0 < c.length := by
      have hlen : c.length + 1 = c.vertices.length := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
          List.length_map, TauCeti.ArrowWalk.length_arrows]
      rw [hc_vert] at hlen
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hlen
      omega
    have hc_cyc : c.IsCycle := by
      rw [TauCeti.ArrowWalk.isCycle_def]
      refine ⟨hc_len, ?_⟩
      rw [hc_vert, List.cons_append, List.tail_cons]
      have hrot : (a :: rest).rotate 1 = rest ++ [a] := by simp
      rw [← hrot]
      exact List.nodup_rotate.mpr hC.nodup
    refine ⟨a, c, hc_cyc, fun x y ↦ ?_⟩
    have harrows_map :
        (c.arrows.map fun arr ↦ (arr.1, arr.2.1)) = (a :: rest).zip (rest ++ [a]) := by
      have hzip := map_endpoints_arrows c
      rw [hc_vert, List.cons_append, List.tail_cons] at hzip
      have hdrop : (a :: (rest ++ [a])).dropLast = a :: rest := by
        rw [← List.cons_append]; exact List.dropLast_concat
      simpa [hdrop] using hzip
    rw [cycleDigraph_cons_adj, ← harrows_map, List.mem_map]
    constructor
    · rintro ⟨⟨x', y', e⟩, hm, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨e, hm⟩
    · rintro ⟨e, hm⟩
      exact ⟨⟨x, y, e⟩, hm, rfl⟩

private lemma isDirectedCycle_of_arrowWalk_isCycle {D : Digraph V} {v : V}
    (c : TauCeti.ArrowWalk D.AdjHom v v) (hc : c.IsCycle) :
    ∃ C : List V, D.IsDirectedCycle C ∧
      ∀ x y : V, (cycleDigraph C).Adj x y ↔ ∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ c.arrows := by
  have hc_pos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
  have hc_tail_nd : c.vertices.tail.Nodup := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.2
  cases c with
  | nil => exact (Nat.lt_irrefl 0 hc_pos).elim
  | @cons u _ q e =>
    let q' : TauCeti.ArrowWalk D.AdjHom v u := q
    let e' : D.AdjHom u v := e
    have hq_ne : q'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u q'
    have hq_head : q'.vertices.head? = some v := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v u q'
    have hq_last : q'.vertices.getLast? = some u := q'.vertices_getLast?
    have hq_chain : q'.vertices.IsChain D.Adj := Digraph.isChain_vertices q'
    have hq_nd : q'.vertices.Nodup := by
      have hvc : (TauCeti.ArrowWalk.cons q' e').vertices = q'.vertices ++ [v] := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      have hq_split : q'.vertices = v :: q'.vertices.tail := by
        conv_lhs => rw [← List.cons_head_tail hq_ne]
        rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u q' hq_ne]
      have htail_eq : (TauCeti.ArrowWalk.cons q' e').vertices.tail = q'.vertices.tail ++ [v] := by
        rw [hvc]
        conv_lhs => rw [hq_split, List.cons_append, List.tail_cons]
      change (TauCeti.ArrowWalk.cons q' e').vertices.tail.Nodup at hc_tail_nd
      rw [htail_eq] at hc_tail_nd
      rw [hq_split, List.nodup_cons]
      have hnd_app := List.nodup_append.mp hc_tail_nd
      refine ⟨fun hv_tail ↦ hnd_app.2.2 v hv_tail v (List.mem_singleton_self v) rfl, hnd_app.1⟩
    have hclose : D.Adj (q'.vertices.getLast hq_ne) (q'.vertices.head hq_ne) := by
      rw [List.getLast?_eq_some_getLast hq_ne] at hq_last
      rw [List.head?_eq_some_head hq_ne] at hq_head
      rw [Option.some.inj hq_last, Option.some.inj hq_head]
      exact e'.down
    refine ⟨q'.vertices, ⟨hq_ne, hq_nd, hq_chain, hclose⟩, fun x y ↦ ?_⟩
    have hsplit : q'.vertices = v :: q'.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hq_ne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u q' hq_ne]
    have hc_vert : (TauCeti.ArrowWalk.cons q' e').vertices = q'.vertices ++ [v] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have harrows_map :
        ((TauCeti.ArrowWalk.cons q' e').arrows.map fun arr ↦ (arr.1, arr.2.1)) =
          q'.vertices.zip (q'.vertices.tail ++ [v]) := by
      have hzip := map_endpoints_arrows (TauCeti.ArrowWalk.cons q' e')
      rw [hc_vert] at hzip
      have htail_eq : (q'.vertices ++ [v]).tail = q'.vertices.tail ++ [v] := by
        conv_lhs => rw [hsplit, List.cons_append, List.tail_cons]
      have hdrop : (q'.vertices ++ [v]).dropLast = q'.vertices := List.dropLast_concat
      simpa [hdrop, htail_eq] using hzip
    conv_lhs => rw [hsplit, cycleDigraph_cons_adj, ← hsplit]
    change (x, y) ∈ q'.vertices.zip (q'.vertices.tail ++ [v]) ↔
      ∃ e'' : D.AdjHom x y, ⟨x, y, e''⟩ ∈ (TauCeti.ArrowWalk.cons q' e').arrows
    rw [← harrows_map, List.mem_map]
    constructor
    · rintro ⟨⟨x', y', e''⟩, hm, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨e'', hm⟩
    · rintro ⟨e'', hm⟩
      exact ⟨⟨x, y, e''⟩, hm, rfl⟩

private lemma isBalanced_sdiff [Fintype V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h₁ : D₁.IsBalanced) (h₂ : D₂.IsBalanced) : (D₂ \ D₁).IsBalanced := by
  classical
  intro v
  have hout_set : D₂.outNeighborSet v = (D₂ \ D₁).outNeighborSet v ∪ D₁.outNeighborSet v := by
    ext w
    simp only [mem_outNeighborSet_iff, sdiff_adj, Set.mem_union]
    exact ⟨fun h ↦ by by_cases h' : D₁.Adj v w; exacts [.inr h', .inl ⟨h, h'⟩],
      fun h ↦ h.elim And.left (@hle v w)⟩
  have hout_disj : Disjoint ((D₂ \ D₁).outNeighborSet v) (D₁.outNeighborSet v) :=
    Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hw₁.2 hw₂
  have hout_eq : D₂.outDegree v = (D₂ \ D₁).outDegree v + D₁.outDegree v := by
    rw [outDegree_def, outDegree_def, outDegree_def, hout_set]
    exact Set.ncard_union_eq hout_disj (Set.toFinite _) (Set.toFinite _)
  have hin_set : D₂.inNeighborSet v = (D₂ \ D₁).inNeighborSet v ∪ D₁.inNeighborSet v := by
    ext u
    simp only [mem_inNeighborSet_iff, sdiff_adj, Set.mem_union]
    exact ⟨fun h ↦ by by_cases h' : D₁.Adj u v; exacts [.inr h', .inl ⟨h, h'⟩],
      fun h ↦ h.elim And.left (@hle u v)⟩
  have hin_disj : Disjoint ((D₂ \ D₁).inNeighborSet v) (D₁.inNeighborSet v) :=
    Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hu₁.2 hu₂
  have hin_eq : D₂.inDegree v = (D₂ \ D₁).inDegree v + D₁.inDegree v := by
    rw [inDegree_def, inDegree_def, inDegree_def, hin_set]
    exact Set.ncard_union_eq hin_disj (Set.toFinite _) (Set.toFinite _)
  have hb₁ := h₁ v
  have hb₂ := h₂ v
  omega

end CycleDigraph

section MinimallyEulerian
variable {V W : Type*}

/-- A finite digraph `D` is minimally Eulerian if it is weakly connected and balanced and contains
no proper weakly connected balanced spanning subdigraph. -/
def IsMinimallyEulerian [Fintype V] (D : Digraph V) : Prop :=
  D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
    ∀ H : Digraph V, H < D → ¬ (H.toSimpleGraphInclusive.Connected ∧ H.IsBalanced)

/-- Definitional unfolding of `Digraph.IsMinimallyEulerian`. -/
lemma isMinimallyEulerian_def [Fintype V] (D : Digraph V) :
    D.IsMinimallyEulerian =
      (D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
        ∀ H : Digraph V, H < D → ¬ (H.toSimpleGraphInclusive.Connected ∧ H.IsBalanced)) := rfl

/-- Characterization of `Digraph.IsMinimallyEulerian`. -/
@[grind =] theorem isMinimallyEulerian_iff [Fintype V] {D : Digraph V} :
    D.IsMinimallyEulerian ↔
      D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
        ∀ H : Digraph V, H < D → ¬ (H.toSimpleGraphInclusive.Connected ∧ H.IsBalanced) := .rfl

/-- Every minimally Eulerian digraph is weakly connected. -/
theorem IsMinimallyEulerian.connected [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian) :
    D.toSimpleGraphInclusive.Connected := hD.1

/-- Every minimally Eulerian digraph has a nonempty vertex set. -/
theorem IsMinimallyEulerian.nonempty [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian) :
    Nonempty V := hD.connected.nonempty

/-- Every minimally Eulerian digraph is balanced (`d⁻(v) = d⁺(v)`). -/
theorem IsMinimallyEulerian.isBalanced [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian) :
    D.IsBalanced := hD.2.1

/-- Every minimally Eulerian digraph is strongly connected. -/
theorem IsMinimallyEulerian.isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) : D.IsStronglyConnected := fun u v ↦
  hD.isBalanced.reflTransGen_iff_reachable.mpr (hD.connected.preconnected u v)

/-- **Cycle-deletion characterization (list-cycle form)**: a finite digraph `D` is minimally
Eulerian if and only if it is connected, balanced, and deleting any simple directed cycle `C`
disconnects `D`. -/
theorem isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected [Fintype V]
    {D : Digraph V} :
    D.IsMinimallyEulerian ↔
      D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
        ∀ C : List V, D.IsDirectedCycle C →
          ¬ (D \ cycleDigraph C).toSimpleGraphInclusive.Connected := by
  refine ⟨fun hD ↦ ⟨hD.1, hD.2.1, fun C hC hconn ↦ ?_⟩,
    fun ⟨hconn, hbal, hdel⟩ ↦ ⟨hconn, hbal, fun H hHD ⟨hHconn, hHbal⟩ ↦ ?_⟩⟩
  · have hlt : D \ cycleDigraph C < D := by
      refine lt_of_le_of_ne sdiff_le fun hEq ↦ ?_
      obtain ⟨u, v, huv⟩ : ∃ u v, (cycleDigraph C).Adj u v := by
        by_contra hnone
        push Not at hnone
        exact hC.cycleDigraph_ne_bot (by ext x y; simp [hnone x y])
      have hDuv : D.Adj u v := hC.cycleDigraph_le huv
      rw [← hEq] at hDuv
      exact hDuv.2 huv
    have hbal_sdiff := isBalanced_sdiff hC.cycleDigraph_le hC.isBalanced_cycleDigraph hD.isBalanced
    exact hD.2.2 _ hlt ⟨hconn, hbal_sdiff⟩
  · have hRbal : (D \ H).IsBalanced := isBalanced_sdiff hHD.le hHbal hbal
    have hRne : D \ H ≠ ⊥ := by
      intro hbot
      apply hHD.ne
      refine le_antisymm hHD.le fun u v huv ↦ ?_
      by_contra hn
      have hadj : (D \ H).Adj u v := ⟨huv, hn⟩
      rw [hbot] at hadj
      exact hadj
    obtain ⟨u, v, huv⟩ : ∃ u v, (D \ H).Adj u v := by
      by_contra hnone
      push Not at hnone
      exact hRne (by ext x y; simp [hnone x y])
    obtain ⟨Cs, hcyc, -, hcov⟩ := (isBalanced_iff_exists_cycle_decomposition (D \ H)).mp hRbal
    obtain ⟨c, hcCs, ha⟩ := hcov ⟨u, v, ⟨huv⟩⟩
    obtain ⟨C, hC_R, hC_arrows⟩ := isDirectedCycle_of_arrowWalk_isCycle c.2 (hcyc c hcCs)
    have hCD : D.IsDirectedCycle C :=
      ⟨hC_R.ne_nil, hC_R.nodup, hC_R.isChain.imp fun _ _ h ↦ h.1, hC_R.adj_getLast_head.1⟩
    have hH_le : H ≤ D \ cycleDigraph C := fun x y hxy ↦ ⟨hHD.le hxy, fun hCxy ↦ by
      obtain ⟨e, -⟩ := (hC_arrows x y).mp hCxy
      exact e.down.2 hxy⟩
    exact hdel C hCD (hHconn.mono (toSimpleGraphInclusive_mono hH_le))

/-- **Cycle-deletion characterization (arrow-walk form)**: a finite digraph `D` is minimally
Eulerian if and only if it is connected, balanced, and deleting the arrows of any simple
arrow-walk cycle disconnects `D`. -/
theorem isMinimallyEulerian_iff_forall_isCycle_not_connected [Fintype V] {D : Digraph V} :
    D.IsMinimallyEulerian ↔
      D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
        ∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle →
          ¬ (D.deleteArrows {a | a ∈ c.arrows}).toSimpleGraphInclusive.Connected := by
  classical
  rw [isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h v c hc hconn ↦ ?_,
    fun h C hC hconn ↦ ?_⟩
  · obtain ⟨C, hCD, hCarr⟩ := isDirectedCycle_of_arrowWalk_isCycle c hc
    have hEq : D \ cycleDigraph C = D.deleteArrows {a | a ∈ c.arrows} := by
      ext x y
      simp only [sdiff_adj, deleteArrows_adj, hCarr]
      constructor
      · rintro ⟨hxy, hn⟩
        exact ⟨⟨hxy⟩, fun hmem ↦ hn ⟨⟨hxy⟩, by
          simpa [Subsingleton.elim _ (⟨hxy⟩ : D.AdjHom x y)] using hmem⟩⟩
      · rintro ⟨e, hn⟩
        exact ⟨e.down, fun ⟨e', hmem⟩ ↦ hn (by simpa [Subsingleton.elim e' e] using hmem)⟩
    exact h C hCD (hEq ▸ hconn)
  · obtain ⟨v, c, hc, hCarr⟩ := arrowWalk_isCycle_of_isDirectedCycle hC
    have hEq : D \ cycleDigraph C = D.deleteArrows {a | a ∈ c.arrows} := by
      ext x y
      simp only [sdiff_adj, deleteArrows_adj, hCarr]
      constructor
      · rintro ⟨hxy, hn⟩
        exact ⟨⟨hxy⟩, fun hmem ↦ hn ⟨⟨hxy⟩, by
          simpa [Subsingleton.elim _ (⟨hxy⟩ : D.AdjHom x y)] using hmem⟩⟩
      · rintro ⟨e, hn⟩
        exact ⟨e.down, fun ⟨e', hmem⟩ ↦ hn (by simpa [Subsingleton.elim e' e] using hmem)⟩
    exact h v c hc (hEq ▸ hconn)

/-- Every minimally Eulerian digraph is loopless. -/
theorem IsMinimallyEulerian.isLoopless [Fintype V] {D : Digraph V} (hD : D.IsMinimallyEulerian) :
    D.IsLoopless := by
  intro v hvv
  have hlt : D.loopless < D := lt_of_le_of_ne D.loopless_le fun hEq ↦ by
    have hadj : D.loopless.Adj v v := hEq.symm ▸ hvv
    exact hadj.2 rfl
  have hconn : D.loopless.toSimpleGraphInclusive.Connected := by
    rw [toSimpleGraphInclusive_loopless]
    exact hD.connected
  have hbal : D.loopless.IsBalanced := by
    have hdiag_le : D ⊓ diagDigraph V ≤ D := inf_le_left
    have hdiag_bal : (D ⊓ diagDigraph V).IsBalanced := by
      intro x
      rw [inDegree_def, outDegree_def]
      congr 1
      ext y
      simp only [mem_inNeighborSet_iff, mem_outNeighborSet_iff, inf_adj, diagDigraph_adj]
      exact ⟨fun ⟨h, hyx⟩ ↦ ⟨hyx ▸ h, hyx.symm⟩, fun ⟨h, hxy⟩ ↦ ⟨hxy ▸ h, hxy.symm⟩⟩
    have hEq : D.loopless = D \ (D ⊓ diagDigraph V) := by
      ext x y
      simp only [loopless_adj, sdiff_adj, inf_adj, diagDigraph_adj]
      exact ⟨fun ⟨h, hne⟩ ↦ ⟨h, fun ⟨_, heq⟩ ↦ hne heq⟩, fun ⟨h, hn⟩ ↦ ⟨h, fun heq ↦ hn ⟨h, heq⟩⟩⟩
    rw [hEq]
    exact isBalanced_sdiff hdiag_le hdiag_bal hD.isBalanced
  exact hD.2.2 D.loopless hlt ⟨hconn, hbal⟩

/-- Arc reversal preserves and reflects minimal Eulerianity. -/
@[simp] theorem isMinimallyEulerian_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsMinimallyEulerian ↔ D.IsMinimallyEulerian := by
  simp only [isMinimallyEulerian_iff, toSimpleGraphInclusive_reverse, isBalanced_reverse_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h H hHD ⟨hHc, hHb⟩ ↦ ?_,
    fun h H hHD ⟨hHc, hHb⟩ ↦ ?_⟩
  · exact h H.reverse (reverseOrderIso V |>.lt_iff_lt.mpr hHD)
      ⟨by simpa, isBalanced_reverse_iff.mpr hHb⟩
  · have hH' : H.reverse < D := by
      have : H.reverse < D.reverse.reverse := reverseOrderIso V |>.lt_iff_lt.mpr hHD
      simpa using this
    exact h H.reverse hH' ⟨by simpa, isBalanced_reverse_iff.mpr hHb⟩

private lemma connected_toSimpleGraphInclusive_iff_of_iso {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    D.toSimpleGraphInclusive.Connected ↔ E.toSimpleGraphInclusive.Connected := by
  have hsg : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        change E.toSimpleGraphInclusive.Adj (φ a) (φ b) ↔ D.toSimpleGraphInclusive.Adj a b
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, φ.injective.ne_iff,
          φ.map_rel_iff] }
  exact hsg.connected_iff

private lemma isMinimallyEulerian_of_iso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : D.IsMinimallyEulerian) : E.IsMinimallyEulerian := by
  refine ⟨(connected_toSimpleGraphInclusive_iff_of_iso φ).mp hD.connected,
    φ.isBalanced_iff.mp hD.isBalanced, fun Y hYE ⟨hYc, hYb⟩ ↦ ?_⟩
  let e : W ≃ V := φ.symm.toEquiv
  let X : Digraph V := Y.mapEquiv e
  have hYX : Y.Iso X := Y.isoMapEquiv e
  have hXlt : X < D := by
    refine lt_of_le_of_ne (fun a b hab ↦ ?_) fun hEq ↦ hYE.ne ?_
    · have h1 : Y.Adj (φ a) (φ b) := (mapEquiv_adj Y e a b).mp hab
      exact φ.map_rel_iff.mp (hYE.le h1)
    · refine le_antisymm hYE.le fun x y hxy ↦ ?_
      have h1 : D.Adj (e x) (e y) := φ.symm.map_rel_iff.mpr hxy
      have h2 : X.Adj (e x) (e y) := hEq.symm ▸ h1
      simpa only [X, mapEquiv_adj, Equiv.symm_apply_apply] using h2
  exact hD.2.2 X hXlt
    ⟨(connected_toSimpleGraphInclusive_iff_of_iso hYX).mp hYc, hYX.isBalanced_iff.mp hYb⟩

/-- Digraph isomorphisms preserve and reflect minimal Eulerianity. -/
theorem Iso.isMinimallyEulerian_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsMinimallyEulerian ↔ E.IsMinimallyEulerian :=
  ⟨isMinimallyEulerian_of_iso φ, isMinimallyEulerian_of_iso φ.symm⟩

/-- Every finite connected balanced digraph contains a minimally Eulerian spanning subdigraph. -/
theorem exists_isMinimallyEulerian_le [Fintype V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) :
    ∃ H : Digraph V, H ≤ D ∧ H.IsMinimallyEulerian := by
  classical
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun H : Digraph V ↦ H ≤ D ∧ H.toSimpleGraphInclusive.Connected ∧ H.IsBalanced
  have hS_ne : S.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ D, le_rfl, hconn, hbal⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image S Digraph.arcCount hS_ne
  obtain ⟨hHD, hHconn, hHbal⟩ := (Finset.mem_filter.mp hHmem).2
  refine ⟨H, hHD, hHconn, hHbal, fun H' hH'H ⟨hH'c, hH'b⟩ ↦ ?_⟩
  have hH'mem : H' ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ H', hH'H.le.trans hHD, hH'c, hH'b⟩
  have hle_cnt : H.arcCount ≤ H'.arcCount := hHmin H' hH'mem
  have hlt_cnt : H'.arcCount < H.arcCount := by
    rw [arcCount_def, arcCount_def]
    refine Set.ncard_lt_ncard ⟨fun p hp ↦ hH'H.le hp, fun hsub ↦ hH'H.ne ?_⟩ (Set.toFinite _)
    exact le_antisymm hH'H.le fun x y hxy ↦ @hsub (x, y) hxy
  omega

private lemma arrowWalk_lift_cycle {D E : Digraph V} (hED : E ≤ D) {U : Set V} {r : U}
    (c : TauCeti.ArrowWalk (E.induce U).AdjHom r r) (hc : c.IsCycle) :
    ∃ cD : TauCeti.ArrowWalk D.AdjHom r.val r.val, cD.IsCycle ∧
      ∀ a ∈ cD.arrows, ∃ a' ∈ c.arrows, a.1 = a'.1.val ∧ a.2.1 = a'.2.1.val := by
  let φ : (E.induce U).Hom D := ⟨Subtype.val, fun h ↦ hED (induce_adj.mp h)⟩
  let cD := φ.mapArrowWalk c
  have hcD_vert : cD.vertices = c.vertices.map Subtype.val := φ.vertices_mapArrowWalk c
  have hcD_cyc : cD.IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
    refine ⟨by rw [φ.length_mapArrowWalk]; exact hc.1, ?_⟩
    rw [hcD_vert, ← List.map_tail]
    exact hc.2.map Subtype.val_injective
  refine ⟨cD, hcD_cyc, fun a ha ↦ ?_⟩
  rw [φ.arrows_mapArrowWalk c, List.mem_map] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  exact ⟨a', ha', rfl, rfl⟩

/-- **Hereditary minimal Eulerianity**: if `D` is minimally Eulerian and `E ≤ D` is a subdigraph
whose induced subdigraph on `U : Set V` is connected and balanced, then `E.induce U` is itself
minimally Eulerian. -/
theorem IsMinimallyEulerian.induce_isMinimallyEulerian [Fintype V] {D E : Digraph V}
    (hD : D.IsMinimallyEulerian) (hED : E ≤ D) (U : Set V) [Fintype U]
    (hUconn : (E.induce U).toSimpleGraphInclusive.Connected) (hUbal : (E.induce U).IsBalanced) :
    (E.induce U).IsMinimallyEulerian := by
  classical
  rw [isMinimallyEulerian_iff_forall_isCycle_not_connected]
  refine ⟨hUconn, hUbal, fun r c hc hdel_conn ↦ ?_⟩
  obtain ⟨cD, hcD_cyc, hcD_mem⟩ := arrowWalk_lift_cycle hED c hc
  have hD_del := (isMinimallyEulerian_iff_forall_isCycle_not_connected.mp hD).2.2
  apply hD_del r.val cD hcD_cyc
  refine { preconnected := fun x y ↦ ?_, nonempty := hD.nonempty }
  obtain ⟨w⟩ := hD.connected.preconnected x y
  induction w with
  | nil => exact .refl _
  | @cons a b z hadj _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    have hab : a ≠ b ∧ (D.Adj a b ∨ D.Adj b a) := hadj
    by_cases hused : (∃ e : D.AdjHom a b, ⟨a, b, e⟩ ∈ cD.arrows) ∨
        (∃ e : D.AdjHom b a, ⟨b, a, e⟩ ∈ cD.arrows)
    · have haU : a ∈ U := by
        rcases hused with ⟨e, he⟩ | ⟨e, he⟩
        · obtain ⟨a', -, h1, -⟩ := hcD_mem _ he; rw [show a = a'.1.val from h1]; exact a'.1.property
        · obtain ⟨a', -, -, h2⟩ :=
            hcD_mem _ he; rw [show a = a'.2.1.val from h2]; exact a'.2.1.property
      have hbU : b ∈ U := by
        rcases hused with ⟨e, he⟩ | ⟨e, he⟩
        · obtain ⟨a', -, -, h2⟩ :=
            hcD_mem _ he; rw [show b = a'.2.1.val from h2]; exact a'.2.1.property
        · obtain ⟨a', -, h1, -⟩ := hcD_mem _ he; rw [show b = a'.1.val from h1]; exact a'.1.property
      have hU_reach : ∀ {u v : U},
          ((E.induce U).deleteArrows {a | a ∈ c.arrows}).toSimpleGraphInclusive.Reachable u v →
          (D.deleteArrows {a | a ∈ cD.arrows}).toSimpleGraphInclusive.Reachable u.val v.val := by
        intro u v huv
        obtain ⟨wU⟩ := huv
        induction wU with
        | nil => exact .refl _
        | @cons u₁ u₂ _ hu₁₂ _ ihU =>
          refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ihU
          have hu_ne : u₁.val ≠ u₂.val := fun hEq ↦ hu₁₂.1 (Subtype.ext hEq)
          refine ⟨hu_ne, ?_⟩
          rcases hu₁₂.2 with hfwd | hrev
          · obtain ⟨e, he⟩ := deleteArrows_adj.mp hfwd
            refine .inl (deleteArrows_adj.mpr ⟨⟨hED (induce_adj.mp e.down)⟩, fun hmem ↦ he ?_⟩)
            obtain ⟨a', ha', h1, h2⟩ := hcD_mem _ hmem
            rcases a' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, e'⟩
            obtain rfl : x' = u₁.val := h1.symm
            obtain rfl : y' = u₂.val := h2.symm
            simpa [Subsingleton.elim e' e] using ha'
          · obtain ⟨e, he⟩ := deleteArrows_adj.mp hrev
            refine .inr (deleteArrows_adj.mpr ⟨⟨hED (induce_adj.mp e.down)⟩, fun hmem ↦ he ?_⟩)
            obtain ⟨a', ha', h1, h2⟩ := hcD_mem _ hmem
            rcases a' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, e'⟩
            obtain rfl : x' = u₂.val := h1.symm
            obtain rfl : y' = u₁.val := h2.symm
            simpa [Subsingleton.elim e' e] using ha'
      exact hU_reach (hdel_conn.preconnected ⟨a, haU⟩ ⟨b, hbU⟩)
    · refine SimpleGraph.Adj.reachable ⟨hab.1, ?_⟩
      push Not at hused
      rcases hab.2 with hadj_fwd | hadj_rev
      · exact .inl (deleteArrows_adj.mpr ⟨⟨hadj_fwd⟩, hused.1 ⟨hadj_fwd⟩⟩)
      · exact .inr (deleteArrows_adj.mpr ⟨⟨hadj_rev⟩, hused.2 ⟨hadj_rev⟩⟩)

end MinimallyEulerian

section Witnesses

/-- Positive witness on `Fin 3`: `directedCycle 3` is minimally Eulerian. -/
theorem isMinimallyEulerian_directedCycle_fin3 :
    (directedCycle 3).IsMinimallyEulerian := by
  have hconn : (directedCycle 3).toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : (directedCycle 3).toSimpleGraphInclusive.Adj 0 1 :=
      ⟨by decide, .inl ((directedCycle_adj 0 1).mpr (by decide))⟩
    have h12 : (directedCycle 3).toSimpleGraphInclusive.Adj 1 2 :=
      ⟨by decide, .inl ((directedCycle_adj 1 2).mpr (by decide))⟩
    fin_cases u <;> fin_cases v
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.symm
    · exact .refl 1
    · exact h12.reachable
    · exact (h01.reachable.trans h12.reachable).symm
    · exact h12.reachable.symm
    · exact .refl 2
  have hbal : (directedCycle 3).IsBalanced := by
    intro v
    rw [inDegree_def, outDegree_def]
    have hout : (directedCycle 3).outNeighborSet v = {v + 1} := by
      ext w
      simp only [mem_outNeighborSet_iff, directedCycle_adj, Set.mem_singleton_iff]
      fin_cases v <;> fin_cases w <;> decide
    have hin : (directedCycle 3).inNeighborSet v = {v + 2} := by
      ext u
      simp only [mem_inNeighborSet_iff, directedCycle_adj, Set.mem_singleton_iff]
      fin_cases v <;> fin_cases u <;> decide
    rw [hout, hin, Set.ncard_singleton, Set.ncard_singleton]
  refine ⟨hconn, hbal, fun H hHD ⟨hHc, hHb⟩ ↦ ?_⟩
  obtain ⟨u, v, huvD, huvH⟩ : ∃ u v, (directedCycle 3).Adj u v ∧ ¬ H.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hHD.ne (le_antisymm hHD.le hnone)
  have huv_ne : u ≠ v := (isLoopless_directedCycle (by omega : 2 ≤ 3)).ne_of_adj huvD
  have hreach : ReflTransGen H.Adj u v :=
    (IsBalanced.reflTransGen_iff_reachable hHb).mpr (hHc.preconnected u v)
  have htrans : TransGen H.Adj u v := by
    rcases reflTransGen_iff_eq_or_transGen.mp hreach with heq | htr
    · exact absurd heq.symm huv_ne
    · exact htr
  obtain ⟨w, huwH, -⟩ := TransGen.head'_iff.mp htrans
  have huwD : (directedCycle 3).Adj u w := hHD.le huwH
  have hwv : w = v := by
    rw [directedCycle_adj] at huvD huwD
    exact Fin.ext (huwD.symm.trans huvD)
  exact huvH (hwv ▸ huwH)

/-- Negative witness on `Fin 3`: `(⊤ : Digraph (Fin 3)).loopless` is connected and balanced yet
not minimally Eulerian because it strictly contains `directedCycle 3`. -/
theorem not_isMinimallyEulerian_top_loopless_fin3 :
    ¬ ((⊤ : Digraph (Fin 3)).loopless).IsMinimallyEulerian := by
  intro h
  have hlt : directedCycle 3 < (⊤ : Digraph (Fin 3)).loopless := by
    refine lt_of_le_of_ne (fun a b hab ↦ (loopless_adj ⊤ a b).mpr ⟨trivial, ?_⟩) fun hEq ↦ ?_
    · exact (isLoopless_directedCycle (by omega : 2 ≤ 3)).ne_of_adj hab
    · have hadj : (directedCycle 3).Adj 1 0 :=
        hEq ▸ (loopless_adj ⊤ 1 0).mpr ⟨trivial, by decide⟩
      rw [directedCycle_adj] at hadj
      exact absurd hadj (by decide)
  exact h.2.2 (directedCycle 3) hlt
    ⟨isMinimallyEulerian_directedCycle_fin3.connected,
     isMinimallyEulerian_directedCycle_fin3.isBalanced⟩

/-- Negative witness on `Fin 3`: `(⊥ : Digraph (Fin 3))` is not minimally Eulerian because it is
disconnected. -/
theorem not_isMinimallyEulerian_bot_fin3 :
    ¬ (⊥ : Digraph (Fin 3)).IsMinimallyEulerian := by
  intro h
  obtain ⟨w⟩ := h.connected.preconnected 0 1
  cases w with
  | @cons _ u _ hadj _ => rcases hadj.2 with h1 | h1 <;> exact h1

end Witnesses

end Digraph
