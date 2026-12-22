/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# König's Odd-Cycle Theorem and the Odd Girth of Simple Graphs

This module proves König's characterization of bipartite simple graphs (on arbitrary, possibly
infinite vertex types) in terms of even closed walks and odd cycles, and develops the API for the
extended odd girth `SimpleGraph.eoddGirth` (in `ℕ∞`) and the odd girth `SimpleGraph.oddGirth`
(in `ℕ`), mirroring Mathlib's `SimpleGraph.egirth` and `SimpleGraph.girth`.

## Main declarations

* `SimpleGraph.Walk.exists_isCycle_odd_length_le`: every odd closed walk contains a simple odd
  cycle of length at most that of the walk, supported on a subset of its vertices.
* `SimpleGraph.isBipartite_iff_forall_walk_even`,
  `SimpleGraph.isBipartite_iff_not_exists_odd_isCycle`: König's theorem characterizing bipartite
  simple graphs by even closed walks and by the absence of odd cycles.
* `SimpleGraph.eoddGirth`, `SimpleGraph.oddGirth`: the extended odd girth (in `ℕ∞`, taking `⊤` on
  bipartite graphs) and the odd girth (in `ℕ`, taking `0` on bipartite graphs).
* `SimpleGraph.eoddGirth_def`, `SimpleGraph.oddGirth_def`, `SimpleGraph.le_eoddGirth`,
  `SimpleGraph.Walk.IsCycle.eoddGirth_le_length`, `SimpleGraph.Walk.IsCycle.oddGirth_le_length`,
  `SimpleGraph.Walk.eoddGirth_le_length_of_odd`, `SimpleGraph.Walk.oddGirth_le_length_of_odd`,
  `SimpleGraph.eoddGirth_eq_top`, `SimpleGraph.eoddGirth_ne_top`,
  `SimpleGraph.natCast_oddGirth_le_eoddGirth`, `SimpleGraph.natCast_oddGirth_eq_eoddGirth`,
  `SimpleGraph.oddGirth_eq_zero`, `SimpleGraph.oddGirth_pos`,
  `SimpleGraph.egirth_le_eoddGirth`, `SimpleGraph.girth_le_oddGirth`,
  `SimpleGraph.three_le_eoddGirth`, `SimpleGraph.three_le_oddGirth`,
  `SimpleGraph.exists_eoddGirth_eq_length`, `SimpleGraph.exists_oddGirth_eq_length`,
  `SimpleGraph.odd_oddGirth`, `SimpleGraph.eoddGirth_le_enatCard`,
  `SimpleGraph.oddGirth_le_card`: foundational order, parity, attainment, and cardinality API.
* `SimpleGraph.isBipartite_comap_of_card_lt_eoddGirth`,
  `SimpleGraph.isBipartite_induce_of_ncard_lt_eoddGirth`,
  `SimpleGraph.isBipartite_induce_of_ncard_lt_oddGirth`,
  `SimpleGraph.isBipartite_induce_coe_of_card_lt_oddGirth`: every induced subgraph on fewer
  vertices than the odd girth is bipartite.
* `SimpleGraph.eoddGirth_anti`, `SimpleGraph.oddGirth_anti`,
  `SimpleGraph.IsContained.eoddGirth_le`, `SimpleGraph.IsContained.oddGirth_le`,
  `SimpleGraph.Iso.eoddGirth_eq`, `SimpleGraph.Iso.oddGirth_eq`,
  `SimpleGraph.eoddGirth_bot`, `SimpleGraph.oddGirth_bot`,
  `SimpleGraph.eoddGirth_top`, `SimpleGraph.oddGirth_top`,
  `SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth`: monotonicity, isomorphism invariance,
  extremal values, and equivalence of triangle-freeness with `5 ≤ eoddGirth`.
* Concrete witnesses: `SimpleGraph.eoddGirth_cycleGraph_four`,
  `SimpleGraph.oddGirth_cycleGraph_four`, `SimpleGraph.eoddGirth_top_fin_three`,
  `SimpleGraph.oddGirth_top_fin_three`, `SimpleGraph.eoddGirth_cycleGraph_five`,
  `SimpleGraph.oddGirth_cycleGraph_five`.

## References

* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. König's Odd-Cycle Characterization of Bipartiteness -/

section Konig

variable {α : Type*} {G : SimpleGraph α}

private lemma isCycle_of_odd_length_of_nodup_tail {u : α} {w : G.Walk u u}
    (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup_support {a b : α} (q : G.Walk a b)
    (hnodup : ¬ q.support.Nodup) :
    ∃ (z : α) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · refine ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
      simp
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- Every closed walk of odd length in a simple graph contains a simple cycle of odd length at most
the length of the walk, supported on a subset of the walk's vertices. -/
theorem Walk.exists_isCycle_odd_length_le {u : α} {w : G.Walk u u} (hodd : Odd w.length) :
    ∃ (v : α) (c : G.Walk v v),
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length ∧ ∀ x ∈ c.support, x ∈ w.support := by
  suffices ∀ n, ∀ {u : α} (w : G.Walk u u), w.length = n → Odd w.length →
      ∃ (v : α) (c : G.Walk v v),
        c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length ∧ ∀ x ∈ c.support, x ∈ w.support from
    this w.length w rfl hodd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen hodd
    by_cases hnodup : w.support.tail.Nodup
    · exact ⟨u, w, isCycle_of_odd_length_of_nodup_tail hodd hnodup, hodd, le_rfl, fun _ hx ↦ hx⟩
    · cases w with
      | nil => simp at hodd
      | @cons _ x _ h₁ q =>
        have hqnot : ¬ q.support.Nodup := by simpa using hnodup
        obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup_support q hqnot
        let w' : G.Walk u u := Walk.cons h₁ (q₁.append q₃)
        have hsum : w'.length + q₂.length = n := by
          subst hlen
          simp only [w', Walk.length_cons, Walk.length_append]
          omega
        have hw'pos : 0 < w'.length := by simp [w']
        have hlt₁ : w'.length < n := by omega
        have hlt₂ : q₂.length < n := by omega
        have hodd_or : Odd w'.length ∨ Odd q₂.length := by
          by_contra! hneven
          exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) (hsum ▸ hneven.1.add hneven.2)
        rcases hodd_or with hoddw' | hoddq₂
        · obtain ⟨v, c, hc, hcodd, hcle, hcsupp⟩ := ih w'.length hlt₁ w' rfl hoddw'
          refine ⟨v, c, hc, hcodd, hcle.trans (by omega), fun y hy ↦ ?_⟩
          have hy' := hcsupp y hy
          simp only [w', Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hy' ⊢
          tauto
        · obtain ⟨v, c, hc, hcodd, hcle, hcsupp⟩ := ih q₂.length hlt₂ q₂ rfl hoddq₂
          refine ⟨v, c, hc, hcodd, hcle.trans (by omega), fun y hy ↦ ?_⟩
          have hy' := hcsupp y hy
          simp only [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
          tauto

/-- **König's theorem (closed walks)**: a simple graph on an arbitrary vertex type is bipartite if
and only if every closed walk in it has even length. -/
theorem isBipartite_iff_forall_walk_even {G : SimpleGraph α} :
    G.IsBipartite ↔ ∀ (u : α) (w : G.Walk u u), Even w.length :=
  isBipartite_iff_forall_walk_even_length

/-- **König's odd-cycle theorem**: a simple graph on an arbitrary vertex type is bipartite if and
only if it contains no simple cycle of odd length. -/
theorem isBipartite_iff_not_exists_odd_isCycle {G : SimpleGraph α} :
    G.IsBipartite ↔ ¬ ∃ (u : α) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  rw [isBipartite_iff_forall_walk_even]
  refine ⟨fun heven ⟨u, c, _, hodd⟩ ↦ (Nat.not_even_iff_odd.mpr hodd) (heven u c),
    fun hno u w ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨v, c, hc, hcodd, _, _⟩ := w.exists_isCycle_odd_length_le (Nat.not_even_iff_odd.mp hnot)
  exact hno ⟨v, c, hc, hcodd⟩

end Konig

/-! ### 2. Extended Odd Girth and Odd Girth -/

section OddGirth

variable {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}

/-- The extended odd girth of a simple graph is the length of its shortest odd simple cycle, or
`⊤` if the graph is bipartite. -/
noncomputable def eoddGirth (G : SimpleGraph α) : ℕ∞ :=
  ⨅ a, ⨅ w : G.Walk a a, ⨅ (_ : w.IsCycle), ⨅ (_ : Odd w.length), (w.length : ℕ∞)

/-- The odd girth of a simple graph is the length of its shortest odd simple cycle, or `0` if the
graph is bipartite. -/
noncomputable def oddGirth (G : SimpleGraph α) : ℕ :=
  G.eoddGirth.toNat

/-- Definitional unfolding of `SimpleGraph.eoddGirth`. -/
lemma eoddGirth_def (G : SimpleGraph α) :
    G.eoddGirth =
      ⨅ a, ⨅ w : G.Walk a a, ⨅ (_ : w.IsCycle), ⨅ (_ : Odd w.length), (w.length : ℕ∞) :=
  rfl

/-- Definitional unfolding of `SimpleGraph.oddGirth`. -/
lemma oddGirth_def (G : SimpleGraph α) : G.oddGirth = G.eoddGirth.toNat :=
  rfl

/-- Lower-bound characterization for `SimpleGraph.eoddGirth`. -/
@[simp]
lemma le_eoddGirth {n : ℕ∞} :
    n ≤ G.eoddGirth ↔ ∀ (a : α) (w : G.Walk a a), w.IsCycle → Odd w.length → n ≤ w.length := by
  simp [eoddGirth]

/-- Every odd simple cycle has length at least the extended odd girth. -/
lemma Walk.IsCycle.eoddGirth_le_length {a : α} {w : G.Walk a a} (h : w.IsCycle)
    (hodd : Odd w.length) : G.eoddGirth ≤ w.length :=
  le_eoddGirth.mp le_rfl a w h hodd

/-- Every odd simple cycle has length at least the odd girth. -/
lemma Walk.IsCycle.oddGirth_le_length {a : α} {w : G.Walk a a} (h : w.IsCycle)
    (hodd : Odd w.length) : G.oddGirth ≤ w.length :=
  ENat.natCast_le_natCast.mp <| G.eoddGirth.natCast_toNat_le_self.trans (h.eoddGirth_le_length hodd)

/-- Every closed walk of odd length has length at least the extended odd girth. -/
lemma Walk.eoddGirth_le_length_of_odd {a : α} {w : G.Walk a a} (hodd : Odd w.length) :
    G.eoddGirth ≤ w.length := by
  obtain ⟨_, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le hodd
  exact (hc.eoddGirth_le_length hcodd).trans (ENat.natCast_le_natCast.mpr hcle)

/-- Every closed walk of odd length has length at least the odd girth. -/
lemma Walk.oddGirth_le_length_of_odd {a : α} {w : G.Walk a a} (hodd : Odd w.length) :
    G.oddGirth ≤ w.length :=
  ENat.natCast_le_natCast.mp <|
    G.eoddGirth.natCast_toNat_le_self.trans (w.eoddGirth_le_length_of_odd hodd)

/-- The extended odd girth equals `⊤` if and only if the graph is bipartite. -/
@[simp]
lemma eoddGirth_eq_top : G.eoddGirth = ⊤ ↔ G.IsBipartite := by
  rw [isBipartite_iff_not_exists_odd_isCycle]
  simp [eoddGirth]

protected alias ⟨_, IsBipartite.eoddGirth_eq_top⟩ := eoddGirth_eq_top

/-- The extended odd girth is finite if and only if the graph is nonbipartite. -/
lemma eoddGirth_ne_top : G.eoddGirth ≠ ⊤ ↔ ¬ G.IsBipartite :=
  eoddGirth_eq_top.not

/-- The natural-number odd girth is always at most the extended odd girth. -/
lemma natCast_oddGirth_le_eoddGirth : (G.oddGirth : ℕ∞) ≤ G.eoddGirth :=
  ENat.natCast_toNat_le_self _

/-- For any nonbipartite graph, casting `oddGirth` to `ℕ∞` recovers `eoddGirth`. -/
lemma natCast_oddGirth_eq_eoddGirth (h : ¬ G.IsBipartite) : (G.oddGirth : ℕ∞) = G.eoddGirth :=
  ENat.natCast_toNat (eoddGirth_ne_top.mpr h)

/-- The extended girth is at most the extended odd girth. -/
lemma egirth_le_eoddGirth : G.egirth ≤ G.eoddGirth :=
  le_eoddGirth.mpr fun _ _ hw _ ↦ hw.egirth_le_length

/-- For any nonbipartite graph, the girth is at most the odd girth. -/
lemma girth_le_oddGirth (h : ¬ G.IsBipartite) : G.girth ≤ G.oddGirth :=
  ENat.toNat_le_toNat egirth_le_eoddGirth (eoddGirth_ne_top.mpr h)

/-- The extended odd girth of any simple graph is at least `3`. -/
lemma three_le_eoddGirth : 3 ≤ G.eoddGirth :=
  three_le_egirth.trans egirth_le_eoddGirth

/-- The odd girth of any nonbipartite simple graph is at least `3`. -/
lemma three_le_oddGirth (h : ¬ G.IsBipartite) : 3 ≤ G.oddGirth :=
  ENat.toNat_le_toNat three_le_eoddGirth (eoddGirth_ne_top.mpr h)

/-- The odd girth equals `0` if and only if the graph is bipartite. -/
lemma oddGirth_eq_zero : G.oddGirth = 0 ↔ G.IsBipartite :=
  ⟨fun h ↦ not_not.mp fun hnb ↦ by have := three_le_oddGirth hnb; omega,
   fun h ↦ by simp [oddGirth, eoddGirth_eq_top.mpr h]⟩

protected alias ⟨_, IsBipartite.oddGirth_eq_zero⟩ := oddGirth_eq_zero

/-- The odd girth is positive if and only if the graph is nonbipartite. -/
lemma oddGirth_pos : 0 < G.oddGirth ↔ ¬ G.IsBipartite := by
  rw [Nat.pos_iff_ne_zero, ne_eq, oddGirth_eq_zero]

/-- Every nonbipartite simple graph contains an odd simple cycle whose length equals `G.eoddGirth`.
-/
theorem exists_eoddGirth_eq_length (h : ¬ G.IsBipartite) :
    ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ Odd w.length ∧ G.eoddGirth = w.length := by
  by_contra hnone
  push Not at hnone
  have hge : ((G.oddGirth + 1 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
    rw [le_eoddGirth]
    intro a w hw hodd
    have hle : G.oddGirth ≤ w.length := hw.oddGirth_le_length hodd
    have hne : G.oddGirth ≠ w.length := fun heq ↦
      hnone a w hw hodd ((natCast_oddGirth_eq_eoddGirth h).symm.trans (congrArg Nat.cast heq))
    exact ENat.natCast_le_natCast.mpr (by omega)
  rw [← natCast_oddGirth_eq_eoddGirth h, ENat.natCast_le_natCast] at hge
  omega

/-- Every nonbipartite simple graph contains an odd simple cycle whose length equals `G.oddGirth`.
-/
theorem exists_oddGirth_eq_length (h : ¬ G.IsBipartite) :
    ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ Odd w.length ∧ G.oddGirth = w.length := by
  obtain ⟨a, w, hw, hodd, hlen⟩ := exists_eoddGirth_eq_length h
  exact ⟨a, w, hw, hodd, by simp [oddGirth, hlen]⟩

/-- The odd girth of any nonbipartite simple graph is odd. -/
theorem odd_oddGirth (h : ¬ G.IsBipartite) : Odd G.oddGirth := by
  obtain ⟨_, _, _, hodd, hlen⟩ := exists_oddGirth_eq_length h
  exact hlen ▸ hodd

private lemma isCycle_length_le_enatCard {a : α} {w : G.Walk a a} (hw : w.IsCycle) :
    (w.length : ℕ∞) ≤ ENat.card α := by
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  simpa [hlen] using hw.support_nodup.length_le_enatCard

/-- The extended odd girth of any nonbipartite graph is at most `ENat.card α`. -/
theorem eoddGirth_le_enatCard (h : ¬ G.IsBipartite) : G.eoddGirth ≤ ENat.card α := by
  obtain ⟨_, w, hw, _, hlen⟩ := exists_eoddGirth_eq_length h
  exact hlen.le.trans (isCycle_length_le_enatCard hw)

/-- The odd girth of any nonbipartite finite simple graph is at most the number of vertices. -/
theorem oddGirth_le_card [Fintype α] (h : ¬ G.IsBipartite) : G.oddGirth ≤ Fintype.card α := by
  have hle : (G.oddGirth : ℕ∞) ≤ (Fintype.card α : ℕ∞) := by
    rw [natCast_oddGirth_eq_eoddGirth h, ← ENat.card_eq_coe_fintype_card]
    exact eoddGirth_le_enatCard h
  exact ENat.natCast_le_natCast.mp hle

/-! ### 3. Bipartiteness of Small Induced Subgraphs -/

/-- The pullback of `G` along an embedding from a finite type with fewer vertices than
`G.eoddGirth` is bipartite. -/
theorem isBipartite_comap_of_card_lt_eoddGirth [Fintype β] (f : β ↪ α)
    (h : (Fintype.card β : ℕ∞) < G.eoddGirth) : (G.comap f).IsBipartite := by
  rw [isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨b, c, hc, hodd⟩
  let hom : G.comap f →g G := ⟨f, fun hadj ↦ hadj⟩
  have hcmap : (c.map hom).IsCycle := hc.map f.injective
  have hmap_len : (c.map hom).length = c.length := c.length_map hom
  have hge : G.eoddGirth ≤ (c.length : ℕ∞) := by
    simpa [hmap_len] using hcmap.eoddGirth_le_length (hmap_len.symm ▸ hodd)
  have hle : (c.length : ℕ∞) ≤ (Fintype.card β : ℕ∞) := by
    simpa [ENat.card_eq_coe_fintype_card] using isCycle_length_le_enatCard hc
  exact not_lt_of_ge (hge.trans hle) h

/-- Every finite induced subgraph of `G` on fewer than `G.eoddGirth` vertices is bipartite. -/
theorem isBipartite_induce_of_ncard_lt_eoddGirth {s : Set α} [Finite s]
    (hs : (s.ncard : ℕ∞) < G.eoddGirth) : (G.induce s).IsBipartite := by
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact isBipartite_comap_of_card_lt_eoddGirth
    (Function.Embedding.subtype (· ∈ s)) (hcard.symm ▸ hs)

/-- Every finite induced subgraph of `G` on fewer than `G.oddGirth` vertices is bipartite. -/
theorem isBipartite_induce_of_ncard_lt_oddGirth {s : Set α} [Finite s]
    (hs : s.ncard < G.oddGirth) : (G.induce s).IsBipartite :=
  isBipartite_induce_of_ncard_lt_eoddGirth <|
    (ENat.natCast_lt_natCast.mpr hs).trans_le natCast_oddGirth_le_eoddGirth

/-- Every induced subgraph of `G` on a `Finset` of cardinality strictly less than `G.oddGirth` is
bipartite. -/
theorem isBipartite_induce_coe_of_card_lt_oddGirth {s : Finset α}
    (hs : s.card < G.oddGirth) : (G.induce (s : Set α)).IsBipartite :=
  isBipartite_induce_of_ncard_lt_oddGirth (by simpa using hs)

/-! ### 4. Monotonicity, Isomorphism Invariance, Extremal Values, and Triangle-Freeness -/

/-- Adding edges can only decrease the extended odd girth. -/
lemma eoddGirth_anti : Antitone (eoddGirth : SimpleGraph α → ℕ∞) :=
  fun _ _ h ↦ le_eoddGirth.mpr fun _ w hw hodd ↦ by
    simpa using (hw.mapLe h).eoddGirth_le_length (by simpa using hodd)

/-- Adding edges to a nonbipartite graph can only decrease its odd girth. -/
lemma oddGirth_anti {H : SimpleGraph α} (h : G ≤ H) (hG : ¬ G.IsBipartite) :
    H.oddGirth ≤ G.oddGirth :=
  ENat.toNat_le_toNat (eoddGirth_anti h) (eoddGirth_ne_top.mpr hG)

/-- If `G` is contained in `G'`, then `G'.eoddGirth ≤ G.eoddGirth`. -/
@[gcongr only]
lemma IsContained.eoddGirth_le (h : G ⊑ G') : G'.eoddGirth ≤ G.eoddGirth :=
  le_eoddGirth.mpr fun _ w hw hodd ↦ by
    rw [← w.length_map h.some.toHom]
    exact (hw.map h.some.injective).eoddGirth_le_length (by simpa using hodd)

/-- If a nonbipartite graph `G` is contained in `G'`, then `G'.oddGirth ≤ G.oddGirth`. -/
lemma IsContained.oddGirth_le (h : G ⊑ G') (hG : ¬ G.IsBipartite) :
    G'.oddGirth ≤ G.oddGirth :=
  ENat.toNat_le_toNat h.eoddGirth_le (eoddGirth_ne_top.mpr hG)

/-- Graph isomorphisms preserve the extended odd girth. -/
@[gcongr only]
lemma Iso.eoddGirth_eq (f : G ≃g G') : G.eoddGirth = G'.eoddGirth :=
  le_antisymm f.isContained'.eoddGirth_le f.isContained.eoddGirth_le

/-- Graph isomorphisms preserve the odd girth. -/
lemma Iso.oddGirth_eq (f : G ≃g G') : G.oddGirth = G'.oddGirth := by
  simp [oddGirth, f.eoddGirth_eq]

/-- The empty simple graph has extended odd girth `⊤`. -/
@[simp]
lemma eoddGirth_bot : eoddGirth (⊥ : SimpleGraph α) = ⊤ :=
  eoddGirth_eq_top.mpr (IsBipartite.bot α)

/-- The empty simple graph has odd girth `0`. -/
@[simp]
lemma oddGirth_bot : oddGirth (⊥ : SimpleGraph α) = 0 := by
  simp [oddGirth]

/-- The complete graph on at least three vertices has extended odd girth `3`. -/
theorem eoddGirth_top (h : 3 ≤ ENat.card α) : eoddGirth (⊤ : SimpleGraph α) = 3 := by
  classical
  refine le_antisymm ?_ three_le_eoddGirth
  obtain ⟨s, hcard⟩ := Cardinal.exists_finset_eq_card <| Cardinal.ofNat_le_toENat.mp h
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := s.card_eq_three.mp hcard.symm
  let w : Walk (⊤ : SimpleGraph α) x x := .cons hxy <| .cons hyz <| .cons hxz.symm .nil
  have hw : w.IsCycle :=
    { edges_nodup := by aesop
      ne_nil := by aesop
      support_nodup := by aesop }
  have hlen : w.length = 3 := rfl
  exact (hw.eoddGirth_le_length (hlen ▸ by decide : Odd w.length)).trans_eq (by simp [hlen])

/-- The complete graph on at least three vertices has odd girth `3`. -/
theorem oddGirth_top (h : 3 ≤ ENat.card α) : oddGirth (⊤ : SimpleGraph α) = 3 := by
  simp [oddGirth, eoddGirth_top h]

/-- A simple graph is triangle-free if and only if its extended odd girth is at least `5`. -/
theorem cliqueFree_three_iff_five_le_eoddGirth : G.CliqueFree 3 ↔ 5 ≤ G.eoddGirth := by
  constructor
  · intro hcf
    rw [le_eoddGirth]
    intro a w hw hodd
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun h3eq ↦ by
      obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hw, h3eq⟩
      exact hcf s hs
    obtain ⟨k, hk⟩ := hodd
    have h5 : 5 ≤ w.length := by omega
    exact_mod_cast h5
  · intro h5 s hs
    obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
    have hle : G.eoddGirth ≤ 3 := by
      simpa [hlen] using hw.eoddGirth_le_length (hlen ▸ by decide : Odd w.length)
    have h53 : (5 : ℕ∞) ≤ 3 := h5.trans hle
    exact absurd (ENat.natCast_le_natCast.mp h53) (by decide)

end OddGirth

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- The `4`-cycle `C_4` is bipartite, so its extended odd girth is `⊤` (even though its girth
is `4`). -/
theorem eoddGirth_cycleGraph_four : (cycleGraph 4).eoddGirth = ⊤ :=
  eoddGirth_eq_top.mpr (IsBipartite.cycleGraph_of_even (by decide))

/-- The `4`-cycle `C_4` has odd girth `0`. -/
theorem oddGirth_cycleGraph_four : (cycleGraph 4).oddGirth = 0 := by
  simp [oddGirth, eoddGirth_cycleGraph_four]

/-- The triangle `K_3` on `Fin 3` has extended odd girth `3`. -/
theorem eoddGirth_top_fin_three : (⊤ : SimpleGraph (Fin 3)).eoddGirth = 3 :=
  eoddGirth_top (by simp)

/-- The triangle `K_3` on `Fin 3` has odd girth `3`. -/
theorem oddGirth_top_fin_three : (⊤ : SimpleGraph (Fin 3)).oddGirth = 3 :=
  oddGirth_top (by simp)

/-- The `5`-cycle `C_5` is triangle-free and nonbipartite, with extended odd girth `5`. -/
theorem eoddGirth_cycleGraph_five : (cycleGraph 5).eoddGirth = 5 := by
  refine le_antisymm ?_ ?_
  · have hc : (cycleGraph.cycle 2).IsCycle := cycleGraph.isCycle_cycle
    have hlen : (cycleGraph.cycle 2).length = 5 := cycleGraph.length_cycle
    simpa [hlen] using hc.eoddGirth_le_length (hlen ▸ by decide : Odd (cycleGraph.cycle 2).length)
  · rw [← cliqueFree_three_iff_five_le_eoddGirth]
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    revert a b c hab hac hbc
    decide

/-- The `5`-cycle `C_5` has odd girth `5`. -/
theorem oddGirth_cycleGraph_five : (cycleGraph 5).oddGirth = 5 := by
  simp [oddGirth, eoddGirth_cycleGraph_five]

end Witnesses

end SimpleGraph
