module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing

/-!
# End-Block Extraction and Maximal 2-Connected Block Branch Maps

This module provides two structural decomposition theorems for finite connected simple graphs
under standard Lean axioms:

1. **End-block extraction (`exists_end_block_of_connected`)**: every connected graph on at least
   `2` vertices contains a block `S` (`2 ≤ #S`) with at most one boundary vertex `c₀ ∈ S` whose
   non-boundary vertices have all their neighbors inside `S`, and either `#S = 2` (an edge) or
   `G[S]` is `2`-vertex-connected.
2. **Maximal 2-connected block with external branch map
   (`exists_maximal_two_connected_block_and_branch_map`)**: given a longest cycle `D` of length
   `t = G.extCircumference ≥ 4` in a connected graph `G`, a maximal `2`-vertex-connected induced
   subgraph `B = G[VB]` containing `D` has pairwise-disjoint external branches around each vertex
   `v ∈ VB`, yielding an injective map `τ : VB → V` with pairwise vertex-disjoint paths
   `T_v : v → τ(v)` meeting `VB` only at `v` such that every vertex `v ∈ VB` with
   `deg_B(v) ≤ t - 1` satisfies `deg_G(τ(v)) ≤ t - 1`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### 1. End-block extraction -/

section EndBlock

private lemma mem_support_map_induce {s : Set V} {u v : s} {p : (G.induce s).Walk u v}
    {z : V} (hz : z ∈ (p.map (Embedding.induce (G := G) s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.val = z := by
  have h : z ∈ p.support.map (Embedding.induce (G := G) s).toHom := by
    rw [← Walk.support_map (Embedding.induce (G := G) s).toHom p]
    exact hz
  rw [List.mem_map] at h
  rcases h with ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

private lemma mem_support_induce_val {s : Set V} {u v : V} {p : G.Walk u v}
    {hp : ∀ x ∈ p.support, x ∈ s} {z : s}
    (hz : z ∈ (p.induce s hp).support) : z.val ∈ p.support := by
  have hmap := Walk.map_induce p hp
  have hmem : ((Embedding.induce (G := G) s).toHom z) ∈
      ((p.induce s hp).map (Embedding.induce (G := G) s).toHom).support := by
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  simpa [hmap] using hmem

private lemma isVertexConnected_two_iff_card_and_remove_one [Fintype V] :
    G.IsVertexConnected 2 ↔
      3 ≤ Fintype.card V ∧ G.Preconnected ∧
      ∀ c : V, (G.induce ({c}ᶜ : Set V)).Preconnected := by
  rw [isVertexConnected_iff]
  constructor
  · rintro ⟨hcard, hrem⟩
    rw [ENat.card_eq_coe_fintype_card] at hcard
    have h3 : 3 ≤ Fintype.card V := by exact_mod_cast hcard
    have hpre0 : (G.induce (∅ : Set V)ᶜ).Preconnected := hrem (by simp)
    have hpre : G.Preconnected := fun u v ↦ by
      obtain ⟨p⟩ := hpre0 ⟨u, by simp⟩ ⟨v, by simp⟩
      exact ⟨p.map (Embedding.induce _).toHom⟩
    have hrem1 : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Preconnected := fun c ↦
      hrem (by rw [Set.encard_singleton]; decide)
    exact ⟨h3, hpre, hrem1⟩
  · rintro ⟨h3, hpre, hrem1⟩
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h3
    · by_cases hemp : s = ∅
      · subst hemp
        intro ⟨u, _⟩ ⟨v, _⟩
        obtain ⟨p⟩ := hpre u v
        exact ⟨p.induce _ (fun _ _ ↦ by simp)⟩
      · obtain ⟨c, hc⟩ := Set.ne_empty_iff_nonempty.mp hemp
        have hs_eq : s = {c} := by
          ext x
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hx
            by_contra hne
            have h2 : ({c, x} : Set V) ⊆ s := Set.pair_subset hc hx
            have hle : ({c, x} : Set V).encard ≤ s.encard := Set.encard_le_encard h2
            rw [Set.encard_pair (Ne.symm hne)] at hle
            exact not_lt_of_ge hle hs
          · rintro rfl; exact hc
        subst hs_eq
        exact hrem1 c

/-- **End-block extraction**: every finite connected simple graph on at least `2` vertices
contains a finset `S` (`2 ≤ S.card`) and a vertex `c₀ ∈ S` such that every `x ∈ S \ {c₀}` has
all its `G`-neighbors in `S`, and either `S.card = 2` (with `G.Adj c₀ u` for the other vertex
`u ∈ S`) or `(G.induce (S : Set V)).IsVertexConnected 2`. -/
theorem exists_end_block_of_connected [Fintype V]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∃ (S : Finset V) (c₀ : V), c₀ ∈ S ∧ 2 ≤ S.card ∧
      (∀ x ∈ S, x ≠ c₀ → ∀ y : V, G.Adj x y → y ∈ S) ∧
      ((S.card = 2 ∧ ∃ u ∈ S, u ≠ c₀ ∧ G.Adj c₀ u) ∨
        (G.induce (S : Set V)).IsVertexConnected 2) := by
  classical
  by_cases hcard2 : Fintype.card V = 2
  · obtain ⟨c₀⟩ := hconn.nonempty
    have hex : ∃ u : V, u ≠ c₀ := by
      by_contra hall; push Not at hall
      have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    rcases hex with ⟨u, hu⟩
    have hadj : G.Adj c₀ u := by
      obtain ⟨p⟩ := hconn c₀ u
      cases p with
      | nil => exact (hu rfl).elim
      | @cons _ w _ hcw _ =>
        have hwu : w = u := by
          by_contra hne
          have h3 : ({c₀, u, w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu.symm, hcw.ne]),
              Finset.card_pair (Ne.symm hne)]
          have hle : ({c₀, u, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          omega
        exact hwu ▸ hcw
    refine ⟨Finset.univ, c₀, Finset.mem_univ c₀, by simpa using h2,
      fun _ _ _ y _ ↦ Finset.mem_univ y,
      Or.inl ⟨by simpa using hcard2, u, Finset.mem_univ u, hu, hadj⟩⟩
  by_cases h2conn : G.IsVertexConnected 2
  · obtain ⟨c₀⟩ := hconn.nonempty
    refine ⟨Finset.univ, c₀, Finset.mem_univ c₀, by simpa using h2,
      fun _ _ _ y _ ↦ Finset.mem_univ y, Or.inr ?_⟩
    rw [isVertexConnected_two_iff_card_and_remove_one] at h2conn ⊢
    refine ⟨by simpa using h2conn.1, fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_,
      fun ⟨c, _⟩ ⟨⟨u, _⟩, hu⟩ ⟨⟨v, _⟩, hv⟩ ↦ ?_⟩
    · obtain ⟨p⟩ := h2conn.2.1 u v
      exact ⟨p.induce _ (fun _ _ ↦ Finset.mem_univ _)⟩
    · have hu' : u ≠ c := fun h ↦ hu (Subtype.ext h)
      have hv' : v ≠ c := fun h ↦ hv (Subtype.ext h)
      obtain ⟨p⟩ := h2conn.2.2 c ⟨u, hu'⟩ ⟨v, hv'⟩
      let q : G.Walk u v := p.map (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom
      have hq_ne : ∀ z ∈ q.support, z ≠ c := by
        intro z hz
        obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
        exact y.property
      let q1 : (G.induce ((Finset.univ : Finset V) : Set V)).Walk
          ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ :=
        q.induce _ (fun _ _ ↦ Finset.mem_univ _)
      refine ⟨q1.induce _ fun z hz ↦ ?_⟩
      intro heq
      exact hq_ne z.val (mem_support_induce_val hz) (congrArg Subtype.val heq)
  -- `3 ≤ card V` and `¬ G.IsVertexConnected 2`, so `G` has a cut-vertex!
  have h3 : 3 ≤ Fintype.card V := by omega
  have hex_cut : ∃ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Preconnected := by
    by_contra hall
    push Not at hall
    exact h2conn (isVertexConnected_two_iff_card_and_remove_one.mpr ⟨h3, hconn.preconnected, hall⟩)
  -- Consider all proper connected components `K` separated by a single cut-vertex `c`.
  let CutComps : Finset (Finset V) := Finset.univ.filter fun K : Finset V ↦
    ∃ c : V, K.Nonempty ∧ c ∉ K ∧ (G.induce (K : Set V)).Preconnected ∧
      ∀ x ∈ K, ∀ y : V, G.Adj x y → y = c ∨ y ∈ K
  have hCutComps_ne : CutComps.Nonempty := by
    rcases hex_cut with ⟨c, hnc⟩
    have hnot : ∃ a b : ({c}ᶜ : Set V), ¬ (G.induce ({c}ᶜ : Set V)).Reachable a b := by
      by_contra h; push Not at h; exact hnc h
    rcases hnot with ⟨a, b, hab⟩
    let K : Finset V := Finset.univ.filter fun x : V ↦
      ∃ hx : x ≠ c, (G.induce ({c}ᶜ : Set V)).Reachable a ⟨x, hx⟩
    refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, c, ?_, ?_, ?_, ?_⟩⟩
    · exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property, Reachable.refl a⟩⟩
    · simp [K]
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨hx_ne, hax⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hy_ne, hay⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := hax.symm.trans hay
      refine ⟨(p.map (Embedding.induce (G := G) ({c}ᶜ : Set V)).toHom).induce (K : Set V)
        fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_support_map_induce hz
      have haw : (G.induce ({c}ᶜ : Set V)).Reachable a w :=
        hax.trans ⟨p.takeUntil w hw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property, haw⟩
    · intro x hx y hxy
      by_cases hyc : y = c
      · exact Or.inl hyc
      · right
        obtain ⟨hx_ne, hax⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, ?_⟩
        exact hax.trans ⟨Walk.cons (show (G.induce ({c}ᶜ : Set V)).Adj ⟨x, hx_ne⟩ ⟨y, hyc⟩ from hxy)
          .nil⟩
  obtain ⟨K, hK_mem, hK_min⟩ := Finset.exists_min_image CutComps Finset.card hCutComps_ne
  obtain ⟨c, hKne, hc_notK, hK_conn, hK_closed⟩ := (Finset.mem_filter.mp hK_mem).2
  let S : Finset V := insert c K
  have hcS : c ∈ S := Finset.mem_insert_self c K
  have hS_card : S.card = K.card + 1 := Finset.card_insert_of_notMem hc_notK
  have hS_ge2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hKne; omega
  have hS_closed : ∀ x ∈ S, x ≠ c → ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx hxc y hxy
    have hxK : x ∈ K := (Finset.mem_insert.mp hx).resolve_left hxc
    rcases hK_closed x hxK y hxy with rfl | hyK
    · exact hcS
    · exact Finset.mem_insert_of_mem hyK
  -- Note `c` has at least one neighbor in `K` (by connectivity of `G`).
  have hc_nbr : ∃ w ∈ K, G.Adj c w := by
    obtain ⟨u0, hu0⟩ := hKne
    obtain ⟨p⟩ := hconn u0 c
    have hstep : ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∉ K → ∃ w ∈ K, G.Adj w c := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a' x' b' hadj q' ih =>
        intro ha hb
        by_cases hxK : x' ∈ K
        · exact ih hxK hb
        · rcases hK_closed a' ha x' hadj with rfl | hxK'
          · exact ⟨a', ha, hadj⟩
          · exact (hxK hxK').elim
    obtain ⟨w, hwK, hwc⟩ := hstep p hu0 hc_notK
    exact ⟨w, hwK, hwc.symm⟩
  by_cases hK1 : K.card = 1
  · obtain ⟨w, hwK, hcw⟩ := hc_nbr
    refine ⟨S, c, hcS, hS_ge2, hS_closed, Or.inl ⟨by omega, w, Finset.mem_insert_of_mem hwK,
      fun h ↦ hc_notK (h ▸ hwK), hcw⟩⟩
  · have hK_ge2 : 2 ≤ K.card := by have := Finset.card_pos.mpr hKne; omega
    refine ⟨S, c, hcS, hS_ge2, hS_closed, Or.inr ?_⟩
    rw [isVertexConnected_two_iff_card_and_remove_one]
    have hS_conn : (G.induce (S : Set V)).Preconnected := by
      obtain ⟨w, hwK, hcw⟩ := hc_nbr
      have hreach_w : ∀ x : S,
          (G.induce (S : Set V)).Reachable ⟨w, Finset.mem_insert_of_mem hwK⟩ x := by
        intro ⟨x, hx⟩
        by_cases hxc : x = c
        · subst hxc
          exact ⟨Walk.cons (show (G.induce (S : Set V)).Adj
            ⟨w, Finset.mem_insert_of_mem hwK⟩ ⟨x, hx⟩ from hcw.symm) .nil⟩
        · have hxK : x ∈ K := (Finset.mem_insert.mp hx).resolve_left hxc
          obtain ⟨p⟩ := hK_conn ⟨w, hwK⟩ ⟨x, hxK⟩
          refine ⟨(p.map (Embedding.induce (G := G) (K : Set V)).toHom).induce (S : Set V)
            fun z hz ↦ ?_⟩
          obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
          exact Finset.mem_insert_of_mem y.property
      exact fun x y ↦ (hreach_w x).symm.trans (hreach_w y)
    refine ⟨by simpa using (by omega : 3 ≤ S.card), hS_conn, fun c' ↦ ?_⟩
    by_cases hc'eq : c'.val = c
    · -- Removing `c` from `G[S]` leaves `G[K]`, which is connected!
      intro ⟨⟨x, hxS⟩, hxc'⟩ ⟨⟨y, hyS⟩, hyc'⟩
      have hxK : x ∈ K :=
        (Finset.mem_insert.mp hxS).resolve_left (fun h ↦ hxc' (Subtype.ext (h.trans hc'eq.symm)))
      have hyK : y ∈ K :=
        (Finset.mem_insert.mp hyS).resolve_left (fun h ↦ hyc' (Subtype.ext (h.trans hc'eq.symm)))
      obtain ⟨p⟩ := hK_conn ⟨x, hxK⟩ ⟨y, hyK⟩
      let q : G.Walk x y := p.map (Embedding.induce (G := G) (K : Set V)).toHom
      have hq_in : ∀ z ∈ q.support, z ∈ K := by
        intro z hz
        obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
        exact w.property
      let q1 : (G.induce (S : Set V)).Walk ⟨x, hxS⟩ ⟨y, hyS⟩ :=
        q.induce (S : Set V) fun z hz ↦ Finset.mem_insert_of_mem (hq_in z hz)
      refine ⟨q1.induce _ fun z hz ↦ ?_⟩
      intro heq
      have hzK : z.val ∈ K := hq_in z.val (mem_support_induce_val hz)
      have : z.val = c := (congrArg Subtype.val heq).trans hc'eq
      exact hc_notK (this ▸ hzK)
    · -- Removing `c' ∈ K` from `G[S]` must leave it connected, else a component not containing `c`
      -- gives a strictly smaller element of `CutComps`!
      by_contra hdisc
      have hc'K : c'.val ∈ K := (Finset.mem_insert.mp c'.property).resolve_left hc'eq
      let c_in : ({c'}ᶜ : Set S) := ⟨⟨c, hcS⟩, fun h ↦ hc'eq (congrArg Subtype.val h).symm⟩
      have hex_unreach : ∃ a : ({c'}ᶜ : Set S),
          ¬ ((G.induce (S : Set V)).induce ({c'}ᶜ : Set S)).Reachable c_in a := by
        by_contra hall; push Not at hall
        exact hdisc fun x y ↦ (hall x).symm.trans (hall y)
      rcases hex_unreach with ⟨a, ha_unreach⟩
      let K' : Finset V := Finset.univ.filter fun x : V ↦
        ∃ (hxS : x ∈ S) (hxne : (⟨x, hxS⟩ : S) ≠ c'),
          ((G.induce (S : Set V)).induce ({c'}ᶜ : Set S)).Reachable a ⟨⟨x, hxS⟩, hxne⟩
      have hK'_ne : K'.Nonempty :=
        ⟨a.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.val.property, a.property,
            Reachable.refl a⟩⟩
      have hc'_notK' : c'.val ∉ K' := by
        intro hmem
        obtain ⟨_, hxne, _⟩ := (Finset.mem_filter.mp hmem).2
        exact hxne (Subtype.ext rfl)
      have hc_notK' : c ∉ K' := by
        intro hmem
        obtain ⟨_, _, hreach⟩ := (Finset.mem_filter.mp hmem).2
        exact ha_unreach hreach.symm
      have hK'_sub : K' ⊆ K.erase c'.val := by
        intro x hx
        obtain ⟨hxS, _, _⟩ := (Finset.mem_filter.mp hx).2
        have hxc : x ≠ c := fun h ↦ hc_notK' (h ▸ hx)
        have hxc' : x ≠ c'.val := fun h ↦ hc'_notK' (h ▸ hx)
        exact Finset.mem_erase.mpr ⟨hxc', (Finset.mem_insert.mp hxS).resolve_left hxc⟩
      have hK'_lt : K'.card < K.card := by
        have h1 := Finset.card_le_card hK'_sub
        rw [Finset.card_erase_of_mem hc'K] at h1
        have := Finset.card_pos.mpr hKne
        omega
      have hK'_conn : (G.induce (K' : Set V)).Preconnected := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨hxS, hxne, hax⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hyS, hyne, hay⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨p⟩ := hax.symm.trans hay
        let q1 := p.map (Embedding.induce (G := G.induce (S : Set V)) ({c'}ᶜ : Set S)).toHom
        let q : G.Walk x y := q1.map (Embedding.induce (G := G) (S : Set V)).toHom
        refine ⟨q.induce (K' : Set V) fun z hz ↦ ?_⟩
        obtain ⟨w1, hw1, rfl⟩ := mem_support_map_induce hz
        obtain ⟨w, hw, rfl⟩ := mem_support_map_induce hw1
        have haw : ((G.induce (S : Set V)).induce ({c'}ᶜ : Set S)).Reachable a w :=
          hax.trans ⟨p.takeUntil w hw⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.val.property, w.property, haw⟩
      have hK'_closed : ∀ x ∈ K', ∀ y : V, G.Adj x y → y = c'.val ∨ y ∈ K' := by
        intro x hx y hxy
        by_cases hyc' : y = c'.val
        · exact Or.inl hyc'
        · right
          have hxK : x ∈ K := (Finset.mem_erase.mp (hK'_sub hx)).2
          have hyS : y ∈ S := hS_closed x (Finset.mem_insert_of_mem hxK)
            (fun h ↦ hc_notK (h ▸ hxK)) y hxy
          obtain ⟨hxS, hxne, hax⟩ := (Finset.mem_filter.mp hx).2
          have hyne : (⟨y, hyS⟩ : S) ≠ c' := fun h ↦ hyc' (congrArg Subtype.val h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hyne, ?_⟩
          exact hax.trans ⟨Walk.cons (show ((G.induce (S : Set V)).induce ({c'}ᶜ : Set S)).Adj
            ⟨⟨x, hxS⟩, hxne⟩ ⟨⟨y, hyS⟩, hyne⟩ from hxy) .nil⟩
      have hK'_mem : K' ∈ CutComps :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ K', c'.val, hK'_ne, hc'_notK', hK'_conn, hK'_closed⟩
      have hle := hK_min K' hK'_mem
      omega

end EndBlock

/-! ### 2. Ear addition and maximal 2-connected block with external branch map -/

section MaximalBlock

/-- Any cycle of length `≥ 3` induces a `2`-vertex-connected subgraph. -/
lemma isVertexConnected_two_of_cycle [DecidableEq V]
    {v₀ : V} {D : G.Walk v₀ v₀} (hD : D.IsCycle) :
    (G.induce (D.support.toFinset : Set V)).IsVertexConnected 2 := by
  classical
  let Dset : Finset V := D.support.toFinset
  have hmem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  have hcard : Dset.card = D.length := by
    have hbij : Dset.card = (Finset.univ : Finset (Fin D.length)).card := by
      refine Finset.card_bij (fun x hx ↦ (exists_cycleVert_eq hD ((hmem x).mp hx)).choose)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro x1 hx1 x2 hx2 heq
        have h1 := (exists_cycleVert_eq hD ((hmem x1).mp hx1)).choose_spec
        have h2 := (exists_cycleVert_eq hD ((hmem x2).mp hx2)).choose_spec
        rw [← h1, ← h2, heq]
      · intro k _
        refine ⟨cycleVert D k, (hmem _).mpr (cycleVert_mem_support D k), ?_⟩
        exact cycleVert_injective hD
          (exists_cycleVert_eq hD (cycleVert_mem_support D k)).choose_spec
    simpa using hbij
  rw [isVertexConnected_two_iff_card_and_remove_one]
  have h3 : 3 ≤ D.length := hD.three_le_length
  refine ⟨by change 3 ≤ Fintype.card (Dset : Set V); simpa [hcard] using h3, ?_, ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨ix, rfl⟩ := exists_cycleVert_eq hD ((hmem x).mp hx)
    obtain ⟨iy, rfl⟩ := exists_cycleVert_eq hD ((hmem y).mp hy)
    let len := (iy.val + D.length - ix.val) % D.length
    have hlen : len < D.length := Nat.mod_lt _ (by omega)
    obtain ⟨arc, _, _, harc_s⟩ := exists_cycle_arc_path hD ix len hlen
    have hmod : (ix.val + len) % D.length = iy.val := by
      have hx' := ix.isLt; have hy' := iy.isLt
      by_cases hle : ix.val ≤ iy.val
      · have hlen_eq : len = iy.val - ix.val := by
          dsimp [len]
          have h' : iy.val + D.length - ix.val = (iy.val - ix.val) + D.length := by omega
          rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hlen_eq, Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hy']
      · have hlen_eq : len = iy.val + D.length - ix.val := by
          dsimp [len]; exact Nat.mod_eq_of_lt (by omega)
        have h' : ix.val + len = iy.val + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt hy']
    let arc' : G.Walk (cycleVert D ix) (cycleVert D iy) :=
      arc.copy rfl (by congr 1; exact Fin.ext hmod)
    refine ⟨arc'.induce (Dset : Set V) fun z hz ↦ ?_⟩
    obtain ⟨s, _, rfl⟩ := harc_s z (by simpa [arc'] using hz)
    exact (hmem _).mpr (cycleVert_mem_support D _)
  · intro ⟨c, hcD⟩ ⟨⟨x, hxD⟩, hxc⟩ ⟨⟨y, hyD⟩, hyc⟩
    obtain ⟨ic, rfl⟩ := exists_cycleVert_eq hD ((hmem c).mp hcD)
    obtain ⟨ix, rfl⟩ := exists_cycleVert_eq hD ((hmem x).mp hxD)
    obtain ⟨iy, rfl⟩ := exists_cycleVert_eq hD ((hmem y).mp hyD)
    have hixc : ix ≠ ic := fun h ↦ hxc (Subtype.ext (congrArg (cycleVert D) h))
    have hiyc : iy ≠ ic := fun h ↦ hyc (Subtype.ext (congrArg (cycleVert D) h))
    -- Walk from `ic + 1` around the cycle avoiding `ic` visits all of `D \ {c}`!
    let start : Fin D.length := ⟨(ic.val + 1) % D.length, Nat.mod_lt _ (by omega)⟩
    have hreach_start : ∀ (k : Fin D.length) (hk : k ≠ ic) (hkD : cycleVert D k ∈ Dset),
        ((G.induce (Dset : Set V)).induce ({⟨cycleVert D ic, hcD⟩}ᶜ : Set Dset)).Reachable
          ⟨⟨cycleVert D start, (hmem _).mpr (cycleVert_mem_support D start)⟩, fun h ↦ by
            have h1 := cycleVert_injective hD (congrArg Subtype.val h)
            have hval := congrArg Fin.val h1
            dsimp [start] at hval
            have hc' := ic.isLt
            by_cases hlast : ic.val + 1 = D.length
            · rw [hlast, Nat.mod_self] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega⟩
          ⟨⟨cycleVert D k, hkD⟩, fun h ↦ hk (cycleVert_injective hD (congrArg Subtype.val h))⟩ := by
      intro k hk hkD
      let len := (k.val + D.length - start.val) % D.length
      have hlen_lt : len < D.length - 1 := by
        have hlen_le : len < D.length := Nat.mod_lt _ (by omega)
        by_contra hge
        have hlen_eq : len = D.length - 1 := by omega
        have hmod : (start.val + len) % D.length = k.val := by
          have hs' := start.isLt; have hk' := k.isLt
          by_cases hle : start.val ≤ k.val
          · have : len = k.val - start.val := by
              dsimp [len]
              have h' : k.val + D.length - start.val = (k.val - start.val) + D.length := by omega
              rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hk']
          · have : len = k.val + D.length - start.val := by
              dsimp [len]; exact Nat.mod_eq_of_lt (by omega)
            have h' : start.val + len = k.val + D.length := by omega
            rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt hk']
        have hmod2 : (start.val + (D.length - 1)) % D.length = ic.val := by
          dsimp [start]
          rw [Nat.mod_add_mod]
          have hc' := ic.isLt
          have h' : ic.val + 1 + (D.length - 1) = ic.val + D.length := by omega
          rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt hc']
        rw [hlen_eq] at hmod
        exact hk (Fin.ext (hmod.symm.trans hmod2))
      obtain ⟨arc, _, _, harc_s⟩ := exists_cycle_arc_path hD start len (by omega)
      have hmod : (start.val + len) % D.length = k.val := by
        have hs' := start.isLt; have hk' := k.isLt
        by_cases hle : start.val ≤ k.val
        · have : len = k.val - start.val := by
            dsimp [len]
            have h' : k.val + D.length - start.val = (k.val - start.val) + D.length := by omega
            rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hk']
        · have : len = k.val + D.length - start.val := by
            dsimp [len]; exact Nat.mod_eq_of_lt (by omega)
          have h' : start.val + len = k.val + D.length := by omega
          rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt hk']
      let arc' : G.Walk (cycleVert D start) (cycleVert D k) :=
        arc.copy rfl (by congr 1; exact Fin.ext hmod)
      let arcD : (G.induce (Dset : Set V)).Walk
          ⟨cycleVert D start, (hmem _).mpr (cycleVert_mem_support D start)⟩
          ⟨cycleVert D k, hkD⟩ :=
        arc'.induce (Dset : Set V) fun z hz ↦ by
          obtain ⟨s, _, rfl⟩ := harc_s z (by simpa [arc'] using hz)
          exact (hmem _).mpr (cycleVert_mem_support D _)
      refine ⟨arcD.induce _ fun z hz ↦ ?_⟩
      intro heq
      have hz_arc' : z.val ∈ arc'.support := mem_support_induce_val hz
      have hz_arc : z.val ∈ arc.support := by simpa [arc'] using hz_arc'
      obtain ⟨s, hs, hzeq⟩ := harc_s z.val hz_arc
      have hidx_eq : ic = ⟨(start.val + s) % D.length, Nat.mod_lt _ (by omega)⟩ :=
        cycleVert_injective hD ((congrArg Subtype.val heq).symm.trans hzeq)
      have hval := congrArg Fin.val hidx_eq
      dsimp [start] at hval
      rw [Nat.mod_add_mod, add_assoc] at hval
      have h1 : (ic.val + (1 + s)) ≡ (ic.val + 0) [MOD D.length] := by
        change (ic.val + (1 + s)) % D.length = (ic.val + 0) % D.length
        rw [← hval, add_zero, Nat.mod_eq_of_lt ic.isLt]
      have h0 : (1 + s) % D.length = 0 := by
        simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' ic.val h1
      rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
    exact (hreach_start ix hixc hxD).symm.trans (hreach_start iy hiyc hyD)

/-- **Ear-addition preserves 2-vertex-connectivity**: adding a path `P` between two distinct
vertices `u, v ∈ W` (whose internal vertices lie outside `W`) to a `2`-vertex-connected induced
subgraph `G[W]` yields a `2`-vertex-connected induced subgraph `G[W ∪ V(P)]`. -/
lemma isVertexConnected_two_union_path [DecidableEq V]
    {W : Finset V} (hW : (G.induce (W : Set V)).IsVertexConnected 2)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v)
    {P : G.Walk u v} (hP : P.IsPath)
    (hint : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ W) :
    (G.induce (((W ∪ P.support.toFinset : Finset V) : Set V))).IsVertexConnected 2 := by
  classical
  let W' : Finset V := W ∪ P.support.toFinset
  have hsubW : W ⊆ W' := Finset.subset_union_left
  have hsubP : ∀ z ∈ P.support, z ∈ W' := fun z hz ↦
    Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
  change (G.induce (W' : Set V)).IsVertexConnected 2
  rw [isVertexConnected_two_iff_card_and_remove_one] at hW ⊢
  have hcardW' : 3 ≤ Fintype.card (W' : Set V) := by
    have h1 : 3 ≤ W.card := by simpa using hW.1
    have h2 : 3 ≤ W'.card := h1.trans (Finset.card_le_card hsubW)
    simpa using h2
  have hconnW' : (G.induce (W' : Set V)).Preconnected := by
    have hreach_u : ∀ x : (W' : Set V), (G.induce (W' : Set V)).Reachable ⟨u, hsubW hu⟩ x := by
      intro ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hxW | hxP
      · obtain ⟨q⟩ := hW.2.1 ⟨u, hu⟩ ⟨x, hxW⟩
        refine ⟨(q.map (Embedding.induce (G := G) (W : Set V)).toHom).induce (W' : Set V)
          fun z hz ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
        exact hsubW y.property
      · have hxP' : x ∈ P.support := List.mem_toFinset.mp hxP
        exact ⟨(P.takeUntil x hxP').induce (W' : Set V) fun z hz ↦
          hsubP z (Walk.support_takeUntil_subset_support P hxP' hz)⟩
    exact fun x y ↦ (hreach_u x).symm.trans (hreach_u y)
  refine ⟨hcardW', hconnW', fun c ↦ ?_⟩
  by_cases hcW : c.val ∈ W
  · let e : V := if u = c.val then v else u
    have heW : e ∈ W := by dsimp [e]; split_ifs <;> assumption
    have he_ne_c : e ≠ c.val := by
      dsimp [e]
      split_ifs with h
      · exact fun h' ↦ huv (h.trans h'.symm)
      · exact h
    let e_in : ({c}ᶜ : Set (W' : Set V)) :=
      ⟨⟨e, hsubW heW⟩, fun h ↦ he_ne_c (congrArg Subtype.val h)⟩
    have hreach_e : ∀ x : ({c}ᶜ : Set (W' : Set V)),
        ((G.induce (W' : Set V)).induce ({c}ᶜ : Set (W' : Set V))).Reachable e_in x := by
      intro ⟨⟨x, hxW'⟩, hxc⟩
      have hx_ne : x ≠ c.val := fun h ↦ hxc (Subtype.ext h)
      by_cases hxW : x ∈ W
      · obtain ⟨q⟩ := hW.2.2 ⟨c.val, hcW⟩
          ⟨⟨e, heW⟩, fun h ↦ he_ne_c (congrArg Subtype.val h)⟩
          ⟨⟨x, hxW⟩, fun h ↦ hx_ne (congrArg Subtype.val h)⟩
        let q' := q.map (Embedding.induce (G :=
            G.induce (W : Set V)) ({⟨c.val, hcW⟩}ᶜ : Set W)).toHom
        let q0 : G.Walk e x := q'.map (Embedding.induce (G := G) (W : Set V)).toHom
        have hq0_W : ∀ z ∈ q0.support, z ∈ W ∧ z ≠ c.val := by
          intro z hz
          obtain ⟨w1, hw1, rfl⟩ := mem_support_map_induce hz
          obtain ⟨w, _, rfl⟩ := mem_support_map_induce hw1
          exact ⟨w.val.property, fun h ↦ w.property (Subtype.ext h)⟩
        let q1 : (G.induce (W' : Set V)).Walk ⟨e, hsubW heW⟩ ⟨x, hxW'⟩ :=
          q0.induce (W' : Set V) fun z hz ↦ hsubW (hq0_W z hz).1
        refine ⟨q1.induce _ fun z hz ↦ fun h ↦
          (hq0_W z.val (mem_support_induce_val hz)).2 (congrArg Subtype.val h)⟩
      · have hxP : x ∈ P.support :=
          List.mem_toFinset.mp ((Finset.mem_union.mp hxW').resolve_left hxW)
        by_cases huc : u = c.val
        · have hev : e = v := by simp [e, huc]
          let q0 : G.Walk e x := (P.dropUntil x hxP).reverse.copy hev.symm rfl
          have hq0_in : ∀ z ∈ q0.support, z ∈ P.support ∧ z ≠ c.val := by
            intro z hz
            have hz' : z ∈ (P.dropUntil x hxP).support := by
              rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
              exact hz
            have hzP := Walk.support_dropUntil_subset_support P hxP hz'
            refine ⟨hzP, fun hzc ↦ ?_⟩
            have hzu : z = u := hzc.trans huc.symm
            rw [hzu] at hz'
            have hxu : x ≠ u := fun h ↦ hx_ne (h.trans huc)
            have hcat := Walk.take_spec P hxP
            have hnd := hP.support_nodup
            rw [← hcat, Walk.support_append, List.nodup_append] at hnd
            have hmem_tail : u ∈ (P.dropUntil x hxP).support.tail := by
              have hhead : (P.dropUntil x hxP).support = x :: (P.dropUntil x hxP).support.tail := by
                have h1 := (List.cons_head_tail (Walk.support_ne_nil (P.dropUntil x hxP))).symm
                rwa [Walk.head_support] at h1
              rw [hhead, List.mem_cons] at hz'
              exact hz'.resolve_left hxu.symm
            exact hnd.2.2 u (P.takeUntil x hxP).start_mem_support u hmem_tail rfl
          let q1 : (G.induce (W' : Set V)).Walk ⟨e, hsubW heW⟩ ⟨x, hxW'⟩ :=
            q0.induce (W' : Set V) fun z hz ↦ hsubP z (hq0_in z hz).1
          refine ⟨q1.induce _ fun z hz ↦ fun h ↦
            (hq0_in z.val (mem_support_induce_val hz)).2 (congrArg Subtype.val h)⟩
        · have heu : e = u := by simp [e, huc]
          let q0 : G.Walk e x := (P.takeUntil x hxP).copy heu.symm rfl
          have hq0_in : ∀ z ∈ q0.support, z ∈ P.support ∧ z ≠ c.val := by
            intro z hz
            have hz' : z ∈ (P.takeUntil x hxP).support := by
              rwa [Walk.support_copy] at hz
            have hzP := Walk.support_takeUntil_subset_support P hxP hz'
            refine ⟨hzP, fun hzc ↦ ?_⟩
            have hzv : z = v := by
              by_contra hnv
              have hnu : z ≠ u := fun h ↦ huc (h.symm.trans hzc)
              exact hint z hzP hnu hnv (hzc ▸ hcW)
            rw [hzv] at hz' hzc
            have hxv : x ≠ v := fun h ↦ hx_ne (h.trans hzc)
            have hcat := Walk.take_spec P hxP
            have hnd := hP.support_nodup
            rw [← hcat, Walk.support_append, List.nodup_append] at hnd
            have hmem_tail : v ∈ (P.dropUntil x hxP).support.tail := by
              have hhead : (P.dropUntil x hxP).support = x :: (P.dropUntil x hxP).support.tail := by
                have h1 := (List.cons_head_tail (Walk.support_ne_nil (P.dropUntil x hxP))).symm
                rwa [Walk.head_support] at h1
              have hv_in : v ∈ (P.dropUntil x hxP).support := (P.dropUntil x hxP).end_mem_support
              rw [hhead, List.mem_cons] at hv_in
              exact hv_in.resolve_left hxv.symm
            exact hnd.2.2 v hz' v hmem_tail rfl
          let q1 : (G.induce (W' : Set V)).Walk ⟨e, hsubW heW⟩ ⟨x, hxW'⟩ :=
            q0.induce (W' : Set V) fun z hz ↦ hsubP z (hq0_in z hz).1
          refine ⟨q1.induce _ fun z hz ↦ fun h ↦
            (hq0_in z.val (mem_support_induce_val hz)).2 (congrArg Subtype.val h)⟩
    exact fun x y ↦ (hreach_e x).symm.trans (hreach_e y)
  · have hcP : c.val ∈ P.support :=
      List.mem_toFinset.mp ((Finset.mem_union.mp c.property).resolve_left hcW)
    have hu_ne : u ≠ c.val := fun h ↦ hcW (h ▸ hu)
    have hv_ne : v ≠ c.val := fun h ↦ hcW (h ▸ hv)
    let u_in : ({c}ᶜ : Set (W' : Set V)) :=
      ⟨⟨u, hsubW hu⟩, fun h ↦ hu_ne (congrArg Subtype.val h)⟩
    have hreach_W : ∀ (w : V) (hw : w ∈ W),
        ((G.induce (W' : Set V)).induce ({c}ᶜ : Set (W' : Set V))).Reachable u_in
          ⟨⟨w, hsubW hw⟩, fun h ↦ hcW ((congrArg Subtype.val h).symm ▸ hw)⟩ := by
      intro w hw
      obtain ⟨q⟩ := hW.2.1 ⟨u, hu⟩ ⟨w, hw⟩
      let q0 : G.Walk u w := q.map (Embedding.induce (G := G) (W : Set V)).toHom
      have hq0_W : ∀ z ∈ q0.support, z ∈ W := by
        intro z hz
        obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
        exact y.property
      let q1 : (G.induce (W' : Set V)).Walk ⟨u, hsubW hu⟩ ⟨w, hsubW hw⟩ :=
        q0.induce (W' : Set V) fun z hz ↦ hsubW (hq0_W z hz)
      refine ⟨q1.induce _ fun z hz ↦ fun h ↦ hcW ((congrArg Subtype.val h) ▸
        hq0_W z.val (mem_support_induce_val hz))⟩
    have hreach_u : ∀ x : ({c}ᶜ : Set (W' : Set V)),
        ((G.induce (W' : Set V)).induce ({c}ᶜ : Set (W' : Set V))).Reachable u_in x := by
      intro ⟨⟨x, hxW'⟩, hxc⟩
      have hx_ne : x ≠ c.val := fun h ↦ hxc (Subtype.ext h)
      by_cases hxW : x ∈ W
      · exact hreach_W x hxW
      · have hxP : x ∈ P.support :=
          List.mem_toFinset.mp ((Finset.mem_union.mp hxW').resolve_left hxW)
        have hcat := Walk.take_spec P hcP
        have hmem_cat : x ∈ (P.takeUntil c.val hcP).support ∨
            x ∈ (P.dropUntil c.val hcP).support := by
          rw [← hcat, Walk.support_append, List.mem_append] at hxP
          exact hxP.imp id List.mem_of_mem_tail
        rcases hmem_cat with hx1 | hx2
        · let P1 := P.takeUntil c.val hcP
          have hP1_path : P1.IsPath := hP.takeUntil hcP
          let q0 : G.Walk u x := P1.takeUntil x hx1
          have hq0_in : ∀ z ∈ q0.support, z ∈ P.support ∧ z ≠ c.val := by
            intro z hz
            have hz1 : z ∈ P1.support := Walk.support_takeUntil_subset_support P1 hx1 hz
            refine ⟨Walk.support_takeUntil_subset_support P hcP hz1, fun hzc ↦ ?_⟩
            subst hzc
            have hcat1 := Walk.take_spec P1 hx1
            have hnd1 := hP1_path.support_nodup
            rw [← hcat1, Walk.support_append, List.nodup_append] at hnd1
            have hmem_tail : c.val ∈ (P1.dropUntil x hx1).support.tail := by
              have hhead : (P1.dropUntil x hx1).support =
                  x :: (P1.dropUntil x hx1).support.tail := by
                have h1 := (List.cons_head_tail (Walk.support_ne_nil (P1.dropUntil x hx1))).symm
                rwa [Walk.head_support] at h1
              have hc_in : c.val ∈ (P1.dropUntil x hx1).support :=
                (P1.dropUntil x hx1).end_mem_support
              rw [hhead, List.mem_cons] at hc_in
              exact hc_in.resolve_left hx_ne.symm
            exact hnd1.2.2 c.val hz c.val hmem_tail rfl
          let q1 : (G.induce (W' : Set V)).Walk ⟨u, hsubW hu⟩ ⟨x, hxW'⟩ :=
            q0.induce (W' : Set V) fun z hz ↦ hsubP z (hq0_in z hz).1
          exact ⟨q1.induce _ fun z hz ↦ fun h ↦
            (hq0_in z.val (mem_support_induce_val hz)).2 (congrArg Subtype.val h)⟩
        · let P2 := P.dropUntil c.val hcP
          have hP2_path : P2.IsPath := hP.dropUntil hcP
          let q0 : G.Walk v x := (P2.dropUntil x hx2).reverse
          have hq0_in : ∀ z ∈ q0.support, z ∈ P.support ∧ z ≠ c.val := by
            intro z hz
            rw [Walk.support_reverse, List.mem_reverse] at hz
            have hz2 : z ∈ P2.support := Walk.support_dropUntil_subset_support P2 hx2 hz
            refine ⟨Walk.support_dropUntil_subset_support P hcP hz2, fun hzc ↦ ?_⟩
            subst hzc
            have hcat2 := Walk.take_spec P2 hx2
            have hnd2 := hP2_path.support_nodup
            rw [← hcat2, Walk.support_append, List.nodup_append] at hnd2
            have hmem_tail : c.val ∈ (P2.dropUntil x hx2).support.tail := by
              have hhead : (P2.dropUntil x hx2).support =
                  x :: (P2.dropUntil x hx2).support.tail := by
                have h1 := (List.cons_head_tail (Walk.support_ne_nil (P2.dropUntil x hx2))).symm
                rwa [Walk.head_support] at h1
              rw [hhead, List.mem_cons] at hz
              exact hz.resolve_left hx_ne.symm
            exact hnd2.2.2 c.val (P2.takeUntil x hx2).start_mem_support c.val hmem_tail rfl
          let q1 : (G.induce (W' : Set V)).Walk ⟨v, hsubW hv⟩ ⟨x, hxW'⟩ :=
            q0.induce (W' : Set V) fun z hz ↦ hsubP z (hq0_in z hz).1
          exact (hreach_W v hv).trans ⟨q1.induce _ fun z hz ↦ fun h ↦
            (hq0_in z.val (mem_support_induce_val hz)).2 (congrArg Subtype.val h)⟩
    exact fun x y ↦ (hreach_u x).symm.trans (hreach_u y)

/-- **Maximal 2-connected block with external branch map**:
Given a longest cycle `D` of length `t = G.extCircumference ≥ 4` in a finite simple graph `G`,
there exist a `2`-vertex-connected induced block `VB : Finset V` containing `D.support`, an
injective map `τ : VB → V`, and pairwise vertex-disjoint simple paths `T v : G.Walk v.1 (τ v)`
meeting `VB` only at `v.1`, such that for every `v : VB` with
`(G.induce (VB : Set V)).degree v ≤ t - 1`, we have `G.degree (τ v) ≤ t - 1`. -/
theorem exists_maximal_two_connected_block_and_branch_map
    [Fintype V] [DecidableRel G.Adj]
    {v₀ : V} {D : G.Walk v₀ v₀} (hD : D.IsCycle)
    (hDlen : D.length = G.extCircumference) (h4 : 4 ≤ D.length) :
    ∃ (VB : Finset V) (τ : VB → V) (T : ∀ v : VB, G.Walk v.val (τ v)),
      (∀ z ∈ D.support, z ∈ VB) ∧
      (G.induce (VB : Set V)).IsVertexConnected 2 ∧
      Function.Injective τ ∧
      (∀ v : VB, (T v).IsPath ∧ ∀ z ∈ (T v).support, z ∈ VB → z = v.val) ∧
      (∀ u v : VB, u ≠ v → (T u).support.Disjoint (T v).support) ∧
      (∀ v : VB, (G.induce (VB : Set V)).degree v ≤ D.length - 1 →
        G.degree (τ v) ≤ D.length - 1) := by
  classical
  let Dset : Finset V := D.support.toFinset
  let Blocks : Finset (Finset V) := Finset.univ.filter fun W : Finset V ↦
    Dset ⊆ W ∧ (G.induce (W : Set V)).IsVertexConnected 2
  have hBlocks_ne : Blocks.Nonempty :=
    ⟨Dset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, isVertexConnected_two_of_cycle hD⟩⟩
  obtain ⟨VB, hVB_mem, hVB_max⟩ := Finset.exists_max_image Blocks Finset.card hBlocks_ne
  obtain ⟨hD_sub, hVB_2conn⟩ := (Finset.mem_filter.mp hVB_mem).2
  -- Maximality of `VB`: any `G - VB` path between neighbors of `u, v ∈ VB` forces `u = v`.
  have huniq_attach : ∀ {u v : V}, u ∈ VB → v ∈ VB →
      ∀ {x y : V} (hx : x ∉ VB) (hy : y ∉ VB),
      G.Adj u x → G.Adj y v → (G.induce (VB : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ → u = v := by
    intro u v hu hv x y hx hy hux hyv hreach
    by_contra huv
    obtain ⟨q⟩ := hreach
    let qP := q.toPath
    let P0 : G.Walk x y := qP.val.map (Embedding.induce (G := G) (VB : Set V)ᶜ).toHom
    have hP0_path : P0.IsPath := qP.property.map Subtype.val_injective
    have hP0_out : ∀ z ∈ P0.support, z ∉ VB := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
      exact w.property
    let P : G.Walk u v := Walk.cons hux (P0.concat hyv)
    have hP_path : P.IsPath := by
      have hP0c : (P0.concat hyv).IsPath := by
        rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hP0_path.support_nodup, by simp, fun z hz w hw hzw ↦ ?_⟩
        subst hzw
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw
        exact hP0_out z hz (hw ▸ hv)
      refine Walk.IsPath.cons hP0c fun hmem ↦ ?_
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hP0_out u hmem hu
      · exact huv rfl
    have hP_int : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ VB := by
      intro z hz hzu hzv
      dsimp only [P] at hz
      rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with rfl | hz
      · exact (hzu rfl).elim
      · rcases hz with hz0 | rfl
        · exact hP0_out z hz0
        · exact (hzv rfl).elim
    have h2' := isVertexConnected_two_union_path hVB_2conn hu hv huv hP_path hP_int
    let VB' : Finset V := VB ∪ P.support.toFinset
    have hVB'_mem : VB' ∈ Blocks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_sub.trans Finset.subset_union_left, h2'⟩
    have hx_in : x ∈ VB' :=
      Finset.mem_union_right _
        (List.mem_toFinset.mpr (by simp [P, Walk.support_cons, Walk.support_concat]))
    have hlt : VB.card < VB'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h ↦ hx (h ▸ hx_in)⟩)
    have hle := hVB_max VB' hVB'_mem
    omega
  -- Define each vertex's external branch `branch v ⊆ V`.
  let branch (v : VB) : Finset V :=
    insert v.val (Finset.univ.filter fun x : V ↦
      ∃ (hx : x ∉ VB) (w : V) (hw : w ∉ VB),
        G.Adj v.val w ∧ (G.induce (VB : Set V)ᶜ).Reachable ⟨w, hw⟩ ⟨x, hx⟩)
  have hv_mem_branch : ∀ v : VB, v.val ∈ branch v := fun v ↦ Finset.mem_insert_self _ _
  have hbranch_meet_VB : ∀ (v : VB) (z : V), z ∈ branch v → z ∈ VB → z = v.val := by
    intro v z hz hzVB
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rfl
    · obtain ⟨hznot, _⟩ := (Finset.mem_filter.mp hz').2
      exact (hznot hzVB).elim
  have hbranch_disj : ∀ u v : VB, u ≠ v → Disjoint (branch u) (branch v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    by_cases hxVB : x ∈ VB
    · exact huv (Subtype.ext
        ((hbranch_meet_VB u x hxu hxVB).symm.trans (hbranch_meet_VB v x hxv hxVB)))
    · have hxu' := (Finset.mem_insert.mp hxu).resolve_left (fun h ↦ hxVB (h ▸ u.property))
      have hxv' := (Finset.mem_insert.mp hxv).resolve_left (fun h ↦ hxVB (h ▸ v.property))
      obtain ⟨hx1, w1, hw1, huw1, hr1⟩ := (Finset.mem_filter.mp hxu').2
      obtain ⟨hx2, w2, hw2, hvw2, hr2⟩ := (Finset.mem_filter.mp hxv').2
      have hreach : (G.induce (VB : Set V)ᶜ).Reachable ⟨w1, hw1⟩ ⟨w2, hw2⟩ :=
        hr1.trans hr2.symm
      exact huv (Subtype.ext (huniq_attach u.property v.property hw1 hw2 huw1 hvw2.symm hreach))
  have hbranch_closed : ∀ (v : VB) (x : V), x ∈ branch v → x ≠ v.val →
      ∀ y : V, G.Adj x y → y ∈ branch v := by
    intro v x hx hxv y hxy
    have hx' := (Finset.mem_insert.mp hx).resolve_left hxv
    obtain ⟨hx_out, w, hw_out, hvw, hreach⟩ := (Finset.mem_filter.mp hx').2
    by_cases hyVB : y ∈ VB
    · have hyv : v.val = y := huniq_attach v.property hyVB hw_out hx_out hvw hxy hreach
      exact hyv ▸ hv_mem_branch v
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyVB, w, hw_out,
        hvw, hreach.trans ⟨Walk.cons (show (G.induce (VB : Set V)ᶜ).Adj
          ⟨x, hx_out⟩ ⟨y, hyVB⟩ from hxy) .nil⟩⟩)
  -- For each `v : VB`, pick a longest path in `G[branch v]` starting at `v.1`.
  have hex_path : ∀ v : VB,
      ∃ (t : V) (P : G.Walk v.val t), P.IsPath ∧ (∀ z ∈ P.support, z ∈ branch v) ∧
        ((G.induce (VB : Set V)).degree v ≤ D.length - 1 → G.degree t ≤ D.length - 1) := by
    intro v
    let root : (branch v : Set V) := ⟨v.val, hv_mem_branch v⟩
    let H := G.induce (branch v : Set V)
    let Lset : Finset ℕ := (Finset.range (Fintype.card (branch v : Set V) + 1)).filter fun k ↦
      ∃ (y : (branch v : Set V)) (p : H.Walk root y), p.IsPath ∧ p.length = k
    have hLset_ne : Lset.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), root, .nil,
        Walk.IsPath.nil, rfl⟩⟩
    let kmax := Lset.max' hLset_ne
    obtain ⟨y, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem Lset hLset_ne)).2
    have hmax_p : ∀ (y' : (branch v : Set V)) (q : H.Walk root y'), q.IsPath → q.length ≤ kmax := by
      intro y' q hq
      have hq_lt : q.length < Fintype.card (branch v : Set V) + 1 := by
        have hlen := hq.length_lt
        omega
      exact Finset.le_max' Lset q.length
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, y', q, hq, rfl⟩)
    let P : G.Walk v.val y.val := p.map (Embedding.induce (G := G) (branch v : Set V)).toHom
    have hP_path : P.IsPath := hp.map Subtype.val_injective
    have hP_in : ∀ z ∈ P.support, z ∈ branch v := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
      exact w.property
    refine ⟨y.val, P, hP_path, hP_in, fun hdegB ↦ ?_⟩
    by_cases hk0 : kmax = 0
    · have hy_eq : y.val = v.val := by
        have : p.length = 0 := hplen.trans hk0
        exact (congrArg Subtype.val (Walk.eq_of_length_eq_zero this)).symm
      rw [hy_eq]
      have hsub : G.neighborFinset v.val ⊆
          ((G.induce (VB : Set V)).neighborFinset v).map (Function.Embedding.subtype _) := by
        intro w hw
        have hadj : G.Adj v.val w := (G.mem_neighborFinset v.val w).mp hw
        have hwVB : w ∈ VB := by
          by_contra hw_out
          have hw_br : w ∈ branch v := Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_out, w, hw_out, hadj, Reachable.refl _⟩)
          have hadjH : H.Adj root ⟨w, hw_br⟩ := hadj
          let q : H.Walk root ⟨w, hw_br⟩ := Walk.cons hadjH .nil
          have hq_path : q.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
            simp only [Walk.support_nil, List.mem_singleton]
            exact fun h ↦ hadj.ne (congrArg Subtype.val h))
          have hle := hmax_p ⟨w, hw_br⟩ q hq_path
          simp [q] at hle; omega
        rw [Finset.mem_map]
        exact ⟨⟨w, hwVB⟩, ((G.induce (VB : Set V)).mem_neighborFinset v ⟨w, hwVB⟩).mpr hadj, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
      omega
    · have hy_ne : y.val ≠ v.val := by
        intro h
        have hy_root : y = root := Subtype.ext h
        cases p with
        | nil => simp at hplen; omega
        | cons _ p' =>
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hy_root ▸ p'.end_mem_support)
      have hnbr_on_P : ∀ w : V, G.Adj y.val w → w ∈ P.support := by
        intro w hadj
        have hw_br : w ∈ branch v := hbranch_closed v y.val y.property hy_ne w hadj
        by_contra hnot
        have hnot_p : (⟨w, hw_br⟩ : (branch v : Set V)) ∉ p.support := fun hmem ↦ by
          apply hnot
          have hmem' : w ∈ p.support.map (Embedding.induce (G := G) (branch v : Set V)).toHom :=
            List.mem_map.mpr ⟨⟨w, hw_br⟩, hmem, rfl⟩
          rw [← Walk.support_map (Embedding.induce (G := G) (branch v : Set V)).toHom p] at hmem'
          exact hmem'
        have hadjH : H.Adj y ⟨w, hw_br⟩ := hadj
        let q : H.Walk root ⟨w, hw_br⟩ := p.concat hadjH
        have hq_path : q.IsPath := by
          dsimp only [q]
          rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hp.support_nodup, by simp, fun a ha b hb hab ↦ ?_⟩
          subst hab
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hb
          exact hnot_p (hb ▸ ha)
        have hle := hmax_p ⟨w, hw_br⟩ q hq_path
        dsimp only [q] at hle
        rw [Walk.length_concat, hplen] at hle
        omega
      have h2ext : 2 ≤ G.extCircumference := by omega
      have hle := degree_le_extCircumference_sub_one_of_neighbors_on_path hP_path hnbr_on_P h2ext
      omega
  let τ : VB → V := fun v ↦ (hex_path v).choose
  let T : ∀ v : VB, G.Walk v.val (τ v) := fun v ↦ (hex_path v).choose_spec.choose
  have hT_spec : ∀ v : VB, (T v).IsPath ∧ (∀ z ∈ (T v).support, z ∈ branch v) ∧
      ((G.induce (VB : Set V)).degree v ≤ D.length - 1 → G.degree (τ v) ≤ D.length - 1) :=
    fun v ↦ (hex_path v).choose_spec.choose_spec
  refine ⟨VB, τ, T, fun z hz ↦ hD_sub (List.mem_toFinset.mpr hz), hVB_2conn, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have hu_in : τ u ∈ branch u := (hT_spec u).2.1 (τ u) (T u).end_mem_support
    have hv_in : τ v ∈ branch v := (hT_spec v).2.1 (τ v) (T v).end_mem_support
    exact Finset.disjoint_left.mp (hbranch_disj u v hne) hu_in (huv ▸ hv_in)
  · intro v
    exact ⟨(hT_spec v).1, fun z hz hzVB ↦ hbranch_meet_VB v z ((hT_spec v).2.1 z hz) hzVB⟩
  · intro u v huv
    rw [List.disjoint_left]
    intro z hzu hzv
    exact Finset.disjoint_left.mp (hbranch_disj u v huv)
      ((hT_spec u).2.1 z hzu) ((hT_spec v).2.1 z hzv)
  · intro v hdegB
    exact (hT_spec v).2.2 hdegB

end MaximalBlock

end PaperLib.SimpleGraph
