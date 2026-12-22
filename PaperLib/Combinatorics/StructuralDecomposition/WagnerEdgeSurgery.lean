module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Edge-Addition Planarity Preservation and Two-Connected Wagner-Planar Supergraphs

Develops edge-addition preservation of Wagner planarity (`SimpleGraph.IsWagnerPlanar`) across
disconnected components, cut vertices, and `2`-cuts under standard Lean axioms:

1. `isWagnerPlanar_addEdge_disconnected`: adding an edge between disconnected components preserves
   `IsWagnerPlanar`.
2. `isWagnerPlanar_addEdge_cutVertex`: adding an edge across a cut vertex preserves
   `IsWagnerPlanar`.
3. `isWagnerPlanar_addEdge_twoCut`: adding an edge `(p, q)` across a `2`-cut `{p, q}` of a
   `2`-vertex-connected graph preserves `IsWagnerPlanar`.
4. `exists_twoConnected_isWagnerPlanar_sup`: every finite `IsWagnerPlanar` graph on at least `3`
   vertices embeds as a spanning subgraph of a `2`-connected `IsWagnerPlanar` graph.
-/

public section

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

/-! ### 1. Wagner Planarity Under Disconnected, Cut-Vertex, and Two-Cut Edge Additions -/

section WagnerEdgeSurgery

private lemma isVertexConnected_three_completeGraph_fin5 :
    (completeGraph (Fin 5)).IsVertexConnected 3 := by
  rw [isVertexConnected_three_iff_pair]
  refine ⟨by decide, fun u v ↦ ?_⟩
  have hne : Nonempty ({u, v}ᶜ : Set (Fin 5)) := by
    fin_cases u <;> fin_cases v <;>
      first | exact ⟨⟨0, by decide⟩⟩ | exact ⟨⟨1, by decide⟩⟩ | exact ⟨⟨2, by decide⟩⟩
  exact @SimpleGraph.Connected.mk _ _ (fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rfl
    · exact SimpleGraph.Adj.reachable (fun h ↦ hab (Subtype.ext h))) hne

private lemma isVertexConnected_three_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexConnected 3 := by
  rw [isVertexConnected_three_iff_pair]
  refine ⟨by decide, fun u v ↦ ?_⟩
  have hex_r : ∃ k : Fin 3, Sum.inr k ∉ ({u, v} : Set (Fin 3 ⊕ Fin 3)) := by
    fin_cases u <;> fin_cases v <;>
      (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩)
  have hex_l : ∃ k : Fin 3, Sum.inl k ∉ ({u, v} : Set (Fin 3 ⊕ Fin 3)) := by
    fin_cases u <;> fin_cases v <;>
      (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩)
  obtain ⟨kr, hkr⟩ := hex_r
  obtain ⟨kl, hkl⟩ := hex_l
  refine @SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨Sum.inr kr, hkr⟩⟩
  rcases a with ⟨a1 | a2, ha⟩ <;> rcases b with ⟨b1 | b2, hb⟩
  · exact (SimpleGraph.Adj.reachable (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
      {u, v}ᶜ).Adj ⟨Sum.inl a1, ha⟩ ⟨Sum.inr kr, hkr⟩ from by simp)).trans
      (SimpleGraph.Adj.reachable (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
        {u, v}ᶜ).Adj ⟨Sum.inr kr, hkr⟩ ⟨Sum.inl b1, hb⟩ from by simp))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
      {u, v}ᶜ).Adj ⟨Sum.inr a2, ha⟩ ⟨Sum.inl kl, hkl⟩ from by simp)).trans
      (SimpleGraph.Adj.reachable (show ((completeBipartiteGraph (Fin 3) (Fin 3)).induce
        {u, v}ᶜ).Adj ⟨Sum.inl kl, hkl⟩ ⟨Sum.inr b2, hb⟩ from by simp))

private lemma preconnected_compl_of_three_le_encard {W : Type*} {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {S : Set W} (hS : S.encard ≤ 2) :
    (H.induce Sᶜ).Preconnected :=
  (isVertexConnected_iff.mp hH3).2 (lt_of_le_of_lt hS (by decide))

private lemma exists_mem_compl_three {W : Type*} {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) (S : Set W) (hS : S.encard ≤ 3) :
    ∃ w : W, w ∉ S := by
  by_contra h
  push Not at h
  have hU : S = Set.univ := Set.eq_univ_iff_forall.mpr h
  have h4 : (4 : ℕ∞) ≤ ENat.card W := (isVertexConnected_iff.mp hH3).1
  rw [hU, Set.encard_univ] at hS
  exact absurd (le_trans h4 hS) (by decide)

private lemma subsingleton_encard_le_one {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.encard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩ <;> simp

private lemma pair_encard_le_two {α : Type*} (a b : α) : ({a, b} : Set α).encard ≤ 2 := by
  refine (Set.encard_insert_le _ _).trans ?_
  rw [Set.encard_singleton]
  norm_num

private lemma induce_connected_of_addEdge_not_both {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (hconn : ((addEdgeGraph G a b).induce S).Connected)
    (hnb : a ∉ S ∨ b ∉ S) : (G.induce S).Connected := by
  refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ ?_) hconn.nonempty
  obtain ⟨p⟩ := hconn.preconnected x y
  induction p with
  | nil => rfl
  | @cons u v _ huv _ ih =>
    have hGuv : G.Adj u.val v.val := by
      change (addEdgeGraph G a b).Adj u.val v.val at huv
      rw [addEdgeGraph_adj] at huv
      rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hG
      · exact hnb.elim (fun ha ↦ (ha u.property).elim) (fun hb ↦ (hb v.property).elim)
      · exact hnb.elim (fun ha ↦ (ha v.property).elim) (fun hb ↦ (hb u.property).elim)
    exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj u v from hGuv)).trans ih

private lemma exists_adj_to_cutVertex {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {c : V} {S : Set V} (hSne : S.Nonempty) (hcS : c ∉ S)
    (hbdry : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → y = c) :
    ∃ u ∈ S, G.Adj c u := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨walk⟩ := hconn.preconnected s₀ c
  have hmain : ∀ {z w : V}, G.Walk z w → z ∈ S → w = c → ∃ u ∈ S, G.Adj c u := by
    intro z w r
    induction r with
    | nil => intro hz hw; exact (hcS (hw ▸ hz)).elim
    | @cons u' y _ hxy _ ih' =>
      intro hz hw
      by_cases hy : y ∈ S
      · exact ih' hy hw
      · exact ⟨u', hz, (hbdry hxy hz hy).symm ▸ hxy.symm⟩
  exact hmain walk hs₀ rfl

private lemma walk_compress_to_side {V : Type*} {G₁ G₂ : SimpleGraph V} {S K : Set V}
    {a : V}
    (hsub : ∀ ⦃x y : S⦄, (G₁.induce S).Adj x y → x.val ∈ K → y.val ∈ K → G₂.Adj x.val y.val)
    (hexit : ∀ ⦃x y : S⦄, (G₁.induce S).Adj x y → x.val ∈ K → y.val ∉ K → x.val = a)
    (hret : ∀ ⦃x y : S⦄, (G₁.induce S).Adj x y → x.val ∉ K → y.val ∈ K → y.val = a)
    {u v : V} (huS : u ∈ S) (hvS : v ∈ S) (huK : u ∈ K) (hvK : v ∈ K)
    (q : (G₁.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩) :
    (G₂.induce (S ∩ K)).Reachable ⟨u, huS, huK⟩ ⟨v, hvS, hvK⟩ := by
  have hmain : ∀ (n : ℕ) {x : V} (hxS : x ∈ S) (hxK : x ∈ K)
      (p : (G₁.induce S).Walk ⟨x, hxS⟩ ⟨v, hvS⟩), p.length ≤ n →
      (G₂.induce (S ∩ K)).Reachable ⟨x, hxS, hxK⟩ ⟨v, hvS, hvK⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxS hxK p hlen
      cases p with
      | nil => rfl
      | @cons _ z _ hxz rest =>
        by_cases hzK : z.val ∈ K
        · exact (SimpleGraph.Adj.reachable (show (G₂.induce (S ∩ K)).Adj ⟨x, hxS, hxK⟩
            ⟨z.val, z.property, hzK⟩ from hsub hxz hxK hzK)).trans
            (ih rest.length (by simp at hlen; omega) z.property hzK rest le_rfl)
        · have hfirst : ∀ {y z₀ : S} (r : (G₁.induce S).Walk y z₀),
              y.val ∉ K → z₀ = ⟨v, hvS⟩ →
              ∃ (t : V) (htS : t ∈ S) (htK : t ∈ K)
                (r₂ : (G₁.induce S).Walk ⟨t, htS⟩ ⟨v, hvS⟩),
                t = a ∧ r₂.length < r.length := by
            intro y z₀ r
            induction r with
            | nil => intro hwK hz₀; exact (hwK (congrArg Subtype.val hz₀ ▸ hvK)).elim
            | @cons _ z' _ hwz' rest' ih' =>
              intro hwK hz₀
              by_cases hz'K : z'.val ∈ K
              · subst hz₀
                exact ⟨z'.val, z'.property, hz'K, rest', hret hwz' hwK hz'K, by simp⟩
              · obtain ⟨t, htS, htK, r₂, hta, hlen'⟩ := ih' hz'K hz₀
                exact ⟨t, htS, htK, r₂, hta, by simp; omega⟩
          obtain ⟨t, htS, htK, r₂, hta, hlen_r₂⟩ := hfirst rest hzK rfl
          have hxa : x = a := hexit hxz hxK hzK
          have hxt : x = t := hxa.trans hta.symm
          have hsub_xt : (⟨x, hxS, hxK⟩ : (S ∩ K : Set V)) = ⟨t, htS, htK⟩ := Subtype.ext hxt
          rw [hsub_xt]
          exact ih r₂.length (by simp at hlen; omega) htS htK r₂ le_rfl
  exact hmain q.length huS huK q le_rfl

private lemma walk_compress_two_cut {V : Type*} {G : SimpleGraph V} {S K : Set V}
    {p q : V} (hpK : p ∈ K) (hqK : q ∈ K) (hG : SimpleGraph ↥K)
    (hsub : ∀ ⦃x y : S⦄ (hx : x.val ∈ K) (hy : y.val ∈ K),
      ((addEdgeGraph G p q).induce S).Adj x y → hG.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩)
    (hadj_pq : hG.Adj ⟨p, hpK⟩ ⟨q, hqK⟩)
    (hexit : ∀ ⦃x y : S⦄, ((addEdgeGraph G p q).induce S).Adj x y →
      x.val ∈ K → y.val ∉ K → x.val = p ∨ x.val = q)
    (hret : ∀ ⦃x y : S⦄, ((addEdgeGraph G p q).induce S).Adj x y →
      x.val ∉ K → y.val ∈ K → y.val = p ∨ y.val = q)
    {u v : V} (huS : u ∈ S) (hvS : v ∈ S) (huK : u ∈ K) (hvK : v ∈ K)
    (walk : ((addEdgeGraph G p q).induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩) :
    (hG.induce {x : K | x.val ∈ S}).Reachable ⟨⟨u, huK⟩, huS⟩ ⟨⟨v, hvK⟩, hvS⟩ := by
  have hmain : ∀ (n : ℕ) {x : V} (hxS : x ∈ S) (hxK : x ∈ K)
      (r : ((addEdgeGraph G p q).induce S).Walk ⟨x, hxS⟩ ⟨v, hvS⟩), r.length ≤ n →
      (hG.induce {x : K | x.val ∈ S}).Reachable ⟨⟨x, hxK⟩, hxS⟩ ⟨⟨v, hvK⟩, hvS⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxS hxK r hlen
      cases r with
      | nil => rfl
      | @cons _ z _ hxz rest =>
        by_cases hzK : z.val ∈ K
        · exact (SimpleGraph.Adj.reachable (show (hG.induce {x : K | x.val ∈ S}).Adj
            ⟨⟨x, hxK⟩, hxS⟩ ⟨⟨z.val, hzK⟩, z.property⟩ from hsub hxK hzK hxz)).trans
            (ih rest.length (by simp at hlen; omega) z.property hzK rest le_rfl)
        · have hfirst : ∀ {y z₀ : S} (r' : ((addEdgeGraph G p q).induce S).Walk y z₀),
              y.val ∉ K → z₀ = ⟨v, hvS⟩ →
              ∃ (t : V) (htS : t ∈ S) (htK : t ∈ K)
                (r₂ : ((addEdgeGraph G p q).induce S).Walk ⟨t, htS⟩ ⟨v, hvS⟩),
                (t = p ∨ t = q) ∧ r₂.length < r'.length := by
            intro y z₀ r'
            induction r' with
            | nil => intro hwK hz₀; exact (hwK (congrArg Subtype.val hz₀ ▸ hvK)).elim
            | @cons _ z' _ hwz' rest' ih' =>
              intro hwK hz₀
              by_cases hz'K : z'.val ∈ K
              · subst hz₀
                exact ⟨z'.val, z'.property, hz'K, rest', hret hwz' hwK hz'K, by simp⟩
              · obtain ⟨t, htS, htK, r₂, ht, hlen'⟩ := ih' hz'K hz₀
                exact ⟨t, htS, htK, r₂, ht, by simp; omega⟩
          obtain ⟨t, htS, htK, r₂, ht_pq, hlen_r₂⟩ := hfirst rest hzK rfl
          have hrec := ih r₂.length (by simp at hlen; omega) htS htK r₂ le_rfl
          by_cases hxt : x = t
          · have hsub_xt : (⟨⟨x, hxK⟩, hxS⟩ : {y : K | y.val ∈ S}) = ⟨⟨t, htK⟩, htS⟩ :=
              Subtype.ext (Subtype.ext hxt)
            rw [hsub_xt]; exact hrec
          · have hadj_xt : hG.Adj ⟨x, hxK⟩ ⟨t, htK⟩ := by
              rcases hexit hxz hxK hzK with rfl | rfl <;> rcases ht_pq with rfl | rfl
              · exact (hxt rfl).elim
              · exact hadj_pq
              · exact hadj_pq.symm
              · exact (hxt rfl).elim
            exact (SimpleGraph.Adj.reachable (show (hG.induce {x : K | x.val ∈ S}).Adj
              ⟨⟨x, hxK⟩, hxS⟩ ⟨⟨t, htK⟩, htS⟩ from hadj_xt)).trans hrec
  exact hmain walk.length huS huK walk le_rfl

private lemma isMinor_cutVertex_side {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {A K₂ : Set V} {c a b : V} (hac : G.Adj c a)
    (hc_nA : c ∉ A) (hc_nK₂ : c ∉ K₂) (hdisj : Disjoint A K₂)
    (hcover : ∀ x : V, x = c ∨ x ∈ A ∨ x ∈ K₂)
    (hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False)
    (haA : a ∈ A) (hbK₂ : b ∈ K₂) {B : W → Set V} (hB : IsMinorModel H (addEdgeGraph G a b) B)
    {w₀ : W} (haw₀ : a ∈ B w₀) (hbw₀ : b ∈ B w₀) (hcw₀ : c ∉ B w₀)
    (hside : ∀ w : W, w ≠ w₀ → c ∉ B w → B w ⊆ A) : IsMinor H G := by
  classical
  let B' : W → Set V := fun w ↦ if w = w₀ then B w₀ ∩ A else B w ∩ (A ∪ {c})
  have hB'_sub : ∀ w, B' w ⊆ B w := fun w x hx ↦ by
    dsimp only [B'] at hx
    split_ifs at hx with hw
    · exact hw ▸ hx.1
    · exact hx.1
  have hab_nB : ∀ w, w ≠ w₀ → a ∉ B w ∧ b ∉ B w := fun w hne ↦
    ⟨fun ha ↦ (hB.disjoint hne.symm).notMem_of_mem_left haw₀ ha,
     fun hb ↦ (hB.disjoint hne.symm).notMem_of_mem_left hbw₀ hb⟩
  refine ⟨B', fun w ↦ ?_, fun w ↦ ?_, fun u v huv ↦ (hB.disjoint huv).mono
      (hB'_sub u) (hB'_sub v), fun {u v} huv ↦ ?_⟩
  · dsimp only [B']
    split_ifs with hw
    · subst hw; exact ⟨a, haw₀, haA⟩
    · by_cases hcw : c ∈ B w
      · exact ⟨c, hcw, Or.inr rfl⟩
      · obtain ⟨x, hx⟩ := hB.nonempty w
        exact ⟨x, hx, Or.inl (hside w hw hcw hx)⟩
  · have hB'_pos : ∀ {w}, w = w₀ → B' w = B w₀ ∩ A := fun {w} hw ↦ by subst hw; simp [B']
    have hB'_neg : ∀ {w}, w ≠ w₀ → B' w = B w ∩ (A ∪ {c}) := fun {w} hw ↦ by simp [B', hw]
    by_cases hw : w = w₀
    · rw [hB'_pos hw]
      refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hxB, hxA⟩ ⟨y, hyB, hyA⟩ ↦ ?_)
        ⟨⟨a, haw₀, haA⟩⟩
      obtain ⟨p⟩ := (hB.connected w₀).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
      exact walk_compress_to_side (S := B w₀) (K := A) (a := a)
        (fun x' y' hxy hx' hy' ↦ by
          change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨_, hyb⟩ | ⟨hxb, _⟩⟩
          · exact hG
          · exact (hdisj.notMem_of_mem_left hy' (hyb ▸ hbK₂)).elim
          · exact (hdisj.notMem_of_mem_left hx' (hxb ▸ hbK₂)).elim)
        (fun x' y' hxy hx' hy' ↦ by
          change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨hxa, _⟩ | ⟨_, hya⟩⟩
          · exfalso
            rcases hcover y'.val with hyc | hyA | hyK
            · exact hcw₀ (hyc ▸ y'.property)
            · exact hy' hyA
            · exact hno_edge hG hx' hyK
          · exact hxa
          · exact (hy' (hya ▸ haA)).elim)
        (fun x' y' hxy hx' hy' ↦ by
          change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨_, hyb⟩ | ⟨_, hya⟩⟩
          · exfalso
            rcases hcover x'.val with hxc | hxA | hxK
            · exact hcw₀ (hxc ▸ x'.property)
            · exact hx' hxA
            · exact hno_edge hG.symm hy' hxK
          · exact (hdisj.notMem_of_mem_left hy' (hyb ▸ hbK₂)).elim
          · exact hya)
        hxB hyB hxA hyA p
    · rw [hB'_neg hw]
      by_cases hcw : c ∈ B w
      · refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hxB, hxK⟩ ⟨y, hyB, hyK⟩ ↦ ?_)
          ⟨⟨c, hcw, Or.inr rfl⟩⟩
        obtain ⟨p⟩ := (hB.connected w).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
        exact walk_compress_to_side (S := B w) (K := A ∪ {c}) (a := c)
          (fun x' y' hxy hx' hy' ↦ by
            change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨hxa, _⟩ | ⟨_, hya⟩⟩
            · exact hG
            · exact ((hab_nB w hw).1 (hxa ▸ x'.property)).elim
            · exact ((hab_nB w hw).1 (hya ▸ y'.property)).elim)
          (fun x' y' hxy hx' hy' ↦ by
            change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨hxa, _⟩ | ⟨_, hya⟩⟩
            · rcases hx' with hxA | hxc
              · exfalso
                rcases hcover y'.val with hyc | hyA | hyK
                · exact hy' (Or.inr hyc)
                · exact hy' (Or.inl hyA)
                · exact hno_edge hG hxA hyK
              · exact hxc
            · exact ((hab_nB w hw).1 (hxa ▸ x'.property)).elim
            · exact ((hab_nB w hw).1 (hya ▸ y'.property)).elim)
          (fun x' y' hxy hx' hy' ↦ by
            change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨hxa, _⟩ | ⟨_, hya⟩⟩
            · rcases hy' with hyA | hyc
              · exfalso
                rcases hcover x'.val with hxc | hxA | hxK
                · exact hx' (Or.inr hxc)
                · exact hx' (Or.inl hxA)
                · exact hno_edge hG.symm hyA hxK
              · exact hyc
            · exact ((hab_nB w hw).1 (hxa ▸ x'.property)).elim
            · exact ((hab_nB w hw).1 (hya ▸ y'.property)).elim)
          hxB hyB hxK hyK p
      · have hsub_eq : B w ∩ (A ∪ {c}) = B w :=
          Set.inter_eq_left.mpr (fun x hx ↦ Or.inl (hside w hw hcw hx))
        rw [hsub_eq]
        exact induce_connected_of_addEdge_not_both (hB.connected w) (Or.inl (hab_nB w hw).1)
  · have hB'_pos : ∀ {w}, w = w₀ → B' w = B w₀ ∩ A := fun {w} hw ↦ by subst hw; simp [B']
    have hB'_neg : ∀ {w}, w ≠ w₀ → B' w = B w ∩ (A ∪ {c}) := fun {w} hw ↦ by simp [B', hw]
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    have hGxy : G.Adj x y := by
      rw [addEdgeGraph_adj] at hxy
      rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hG
      · exfalso
        rcases ne_or_eq u w₀ with hu | rfl
        · exact (hab_nB u hu).1 hx
        · exact (hab_nB v huv.ne').2 hy
      · exfalso
        rcases ne_or_eq u w₀ with hu | rfl
        · exact (hab_nB u hu).2 hx
        · exact (hab_nB v huv.ne').1 hy
    by_cases hu0 : u = w₀
    · have hv0 : v ≠ w₀ := hu0 ▸ huv.ne'
      by_cases hcv : c ∈ B v
      · exact ⟨a, hB'_pos hu0 ▸ ⟨haw₀, haA⟩, c, hB'_neg hv0 ▸ ⟨hcv, Or.inr rfl⟩, hac.symm⟩
      · have hyA : y ∈ A := hside v hv0 hcv hy
        have hxA : x ∈ A := by
          rcases hcover x with hxc | hxA | hxK
          · exact (hcw₀ (hxc ▸ hu0 ▸ hx)).elim
          · exact hxA
          · exact (hno_edge hGxy.symm hyA hxK).elim
        exact ⟨x, hB'_pos hu0 ▸ ⟨hu0 ▸ hx, hxA⟩, y, hB'_neg hv0 ▸ ⟨hy, Or.inl hyA⟩, hGxy⟩
    · by_cases hv0 : v = w₀
      · by_cases hcu : c ∈ B u
        · exact ⟨c, hB'_neg hu0 ▸ ⟨hcu, Or.inr rfl⟩, a, hB'_pos hv0 ▸ ⟨haw₀, haA⟩, hac⟩
        · have hxA : x ∈ A := hside u hu0 hcu hx
          have hyA : y ∈ A := by
            rcases hcover y with hyc | hyA | hyK
            · exact (hcw₀ (hyc ▸ hv0 ▸ hy)).elim
            · exact hyA
            · exact (hno_edge hGxy hxA hyK).elim
          exact ⟨x, hB'_neg hu0 ▸ ⟨hx, Or.inl hxA⟩, y, hB'_pos hv0 ▸ ⟨hv0 ▸ hy, hyA⟩, hGxy⟩
      · have hxy_side : x ∈ A ∪ {c} ∧ y ∈ A ∪ {c} := by
          by_cases hcu : c ∈ B u
          · have hcv : c ∉ B v := fun hc ↦ (hB.disjoint huv.ne).notMem_of_mem_left hcu hc
            have hyA : y ∈ A := hside v hv0 hcv hy
            refine ⟨?_, Or.inl hyA⟩
            rcases hcover x with rfl | hxA | hxK
            · exact Or.inr rfl
            · exact Or.inl hxA
            · exact (hno_edge hGxy.symm hyA hxK).elim
          · have hxA : x ∈ A := hside u hu0 hcu hx
            refine ⟨Or.inl hxA, ?_⟩
            rcases hcover y with rfl | hyA | hyK
            · exact Or.inr rfl
            · exact Or.inl hyA
            · exact (hno_edge hGxy hxA hyK).elim
        exact ⟨x, hB'_neg hu0 ▸ ⟨hx, hxy_side.1⟩, y, hB'_neg hv0 ▸ ⟨hy, hxy_side.2⟩, hGxy⟩

private lemma isMinor_addEdge_cutVertex_aux {W V : Type*} {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {G : SimpleGraph V} {c a b : V}
    (hac : G.Adj c a) (hbc : G.Adj c b)
    (hnot : ¬ (G.induce ({c}ᶜ : Set V)).Reachable ⟨a, hac.ne'⟩ ⟨b, hbc.ne'⟩)
    (hminor : IsMinor H (addEdgeGraph G a b)) : IsMinor H G := by
  classical
  obtain ⟨B, hB⟩ := hminor
  let A : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V),
    (G.induce ({c}ᶜ : Set V)).Reachable ⟨a, hac.ne'⟩ ⟨x, hx⟩}
  let K₂ : Set V := ({c}ᶜ : Set V) \ A
  have haA : a ∈ A := ⟨hac.ne', .refl _⟩
  have hbK₂ : b ∈ K₂ := ⟨hbc.ne', fun ⟨_, hr⟩ ↦ hnot hr⟩
  have hc_nA : c ∉ A := fun ⟨hc, _⟩ ↦ hc rfl
  have hc_nK₂ : c ∉ K₂ := fun ⟨hc, _⟩ ↦ hc rfl
  have hdisj : Disjoint A K₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁
  have hcover : ∀ x : V, x = c ∨ x ∈ A ∨ x ∈ K₂ := fun x ↦ by
    by_cases hxc : x = c
    · exact Or.inl hxc
    · by_cases hxA : x ∈ A
      · exact Or.inr (Or.inl hxA)
      · exact Or.inr (Or.inr ⟨hxc, hxA⟩)
  have hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False :=
    fun x y hxy ⟨_, hrx⟩ ⟨hyc, hyA⟩ ↦ hyA ⟨hyc, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
  have hconn_split : ∀ {w : W}, c ∉ B w → (a ∉ B w ∨ b ∉ B w) →
      (B w ⊆ A) ∨ (B w ⊆ K₂) := fun {w} hcw hab ↦ by
    have hGc : (G.induce (B w)).Connected :=
      induce_connected_of_addEdge_not_both (hB.connected w) hab
    obtain ⟨x₀, hx₀⟩ := hB.nonempty w
    have hx₀_ne : x₀ ≠ c := fun h ↦ hcw (h ▸ hx₀)
    by_cases hx₀A : x₀ ∈ A
    · left; intro y hy
      obtain ⟨p⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∈ A → v.val ∈ A := by
        intro u v q huA
        induction q with
        | nil => exact huA
        | @cons u' v' _ huv' _ ih =>
          apply ih
          by_contra hvA
          rcases hcover v'.val with rfl | hv | hvK
          · exact hcw v'.property
          · exact hvA hv
          · exact hno_edge huv' huA hvK
      exact hw p hx₀A
    · right; intro y hy
      have hx₀K : x₀ ∈ K₂ := ⟨hx₀_ne, hx₀A⟩
      obtain ⟨p⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∈ K₂ → v.val ∈ K₂ := by
        intro u v q huK
        induction q with
        | nil => exact huK
        | @cons u' v' _ huv' _ ih =>
          apply ih
          rcases hcover v'.val with rfl | hvA | hvK
          · exact (hcw v'.property).elim
          · exact (hno_edge (show G.Adj u'.val v'.val from huv').symm hvA huK).elim
          · exact hvK
      exact hw p hx₀K
  by_cases hboth : ∃ w₀ : W, a ∈ B w₀ ∧ b ∈ B w₀ ∧ c ∉ B w₀
  · obtain ⟨w₀, haw₀, hbw₀, hcw₀⟩ := hboth
    let S : Set W := insert w₀ {w : W | c ∈ B w}
    have hS_sub : ({w : W | c ∈ B w} : Set W).Subsingleton := fun u hu v hv ↦ by
      by_contra hne
      exact (hB.disjoint hne).notMem_of_mem_left hu hv
    have hS_card : S.encard ≤ 2 := by
      calc S.encard ≤ ({w : W | c ∈ B w} : Set W).encard + 1 := Set.encard_insert_le _ _
        _ ≤ 1 + 1 := add_le_add (subsingleton_encard_le_one hS_sub) le_rfl
        _ = 2 := by norm_num
    have hpre := preconnected_compl_of_three_le_encard hH3 hS_card
    obtain ⟨w₁, hw₁⟩ := exists_mem_compl_three hH3 S (le_trans hS_card (by decide))
    have hne₁ : w₁ ≠ w₀ := fun h ↦ hw₁ (h ▸ Set.mem_insert _ _)
    have hcn₁ : c ∉ B w₁ := fun h ↦ hw₁ (Set.mem_insert_of_mem _ h)
    have han₁ : a ∉ B w₁ := fun h ↦ (hB.disjoint hne₁).notMem_of_mem_right haw₀ h
    have hconn_comp : ∀ u v : ↑(Sᶜ), (H.induce Sᶜ).Adj u v →
        (B u.val ⊆ A ↔ B v.val ⊆ A) := fun u v huv ↦ by
      have hu0 : u.val ≠ w₀ := fun h ↦ u.property (h ▸ Set.mem_insert _ _)
      have hcu : c ∉ B u.val := fun h ↦ u.property (Set.mem_insert_of_mem _ h)
      have hau : a ∉ B u.val := fun h ↦ (hB.disjoint hu0).notMem_of_mem_right haw₀ h
      have hv0 : v.val ≠ w₀ := fun h ↦ v.property (h ▸ Set.mem_insert _ _)
      have hcv : c ∉ B v.val := fun h ↦ v.property (Set.mem_insert_of_mem _ h)
      have hav : a ∉ B v.val := fun h ↦ (hB.disjoint hv0).notMem_of_mem_right haw₀ h
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      have hGxy : G.Adj x y := by
        rw [addEdgeGraph_adj] at hxy
        rcases hxy with hG | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
        · exact hG
        · exact (hau hx).elim
        · exact (hav hy).elim
      rcases hconn_split hcu (Or.inl hau) with huA | huK <;>
        rcases hconn_split hcv (Or.inl hav) with hvA | hvK
      · exact iff_of_true huA hvA
      · exact (hno_edge hGxy (huA hx) (hvK hy)).elim
      · exact (hno_edge hGxy.symm (hvA hy) (huK hx)).elim
      · constructor <;> intro hsub
        · obtain ⟨z, hz⟩ := hB.nonempty u.val
          exact (hdisj.notMem_of_mem_left (hsub hz) (huK hz)).elim
        · obtain ⟨z, hz⟩ := hB.nonempty v.val
          exact (hdisj.notMem_of_mem_left (hsub hz) (hvK hz)).elim
    have hcomp_all : ∀ w ∈ Sᶜ, B w ⊆ A ↔ B w₁ ⊆ A := fun w hw ↦ by
      obtain ⟨p⟩ := hpre ⟨w, hw⟩ ⟨w₁, hw₁⟩
      have hp : ∀ x y : ↑(Sᶜ), (H.induce Sᶜ).Walk x y → (B x.val ⊆ A ↔ B y.val ⊆ A) := by
        intro x y q'
        induction q' with
        | nil => rfl
        | @cons _ _ _ huv _ ih => exact (hconn_comp _ _ huv).trans ih
      exact hp _ _ p
    rcases hconn_split hcn₁ (Or.inl han₁) with hw₁A | hw₁K
    · refine isMinor_cutVertex_side hac hc_nA hc_nK₂ hdisj hcover hno_edge haA hbK₂ hB
        haw₀ hbw₀ hcw₀ (fun w hne hcw ↦ ?_)
      have hwS : w ∈ Sᶜ := by
        intro h; rcases h with rfl | h
        · exact hne rfl
        · exact hcw h
      exact (hcomp_all w hwS).mpr hw₁A
    · refine isMinor_cutVertex_side hbc hc_nK₂ hc_nA hdisj.symm
        (fun x ↦ by
          rcases hcover x with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h))
        (fun x y hxy hxK hyA ↦ hno_edge hxy.symm hyA hxK) hbK₂ haA ?_ hbw₀ haw₀ hcw₀
        (fun w hne hcw ↦ ?_)
      · have hcomm : addEdgeGraph G a b = addEdgeGraph G b a := by
          ext u v; simp only [addEdgeGraph_adj]; tauto
        exact hcomm ▸ hB
      · have hwS : w ∈ Sᶜ := by
          intro h; rcases h with rfl | h
          · exact hne rfl
          · exact hcw h
        have hnotA : ¬ B w ⊆ A := by
          intro hA
          obtain ⟨z, hz⟩ := hB.nonempty w₁
          exact hdisj.notMem_of_mem_left ((hcomp_all w hwS).mp hA hz) (hw₁K hz)
        have han : a ∉ B w := fun h ↦ (hB.disjoint hne).notMem_of_mem_right haw₀ h
        exact (hconn_split hcw (Or.inl han)).resolve_left hnotA
  · push Not at hboth
    have hconn_all : ∀ w : W, (G.induce (B w)).Connected := fun w ↦ by
      have hsub := hB.connected w
      refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ ?_) hsub.nonempty
      obtain ⟨p⟩ := hsub.preconnected x y
      induction p with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        change (addEdgeGraph G a b).Adj u.val v.val at huv
        rw [addEdgeGraph_adj] at huv
        rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj u v from hG)).trans ih
        · have hc_mem : c ∈ B w := hboth w u.property v.property
          exact (SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj u ⟨c, hc_mem⟩ from
            hac.symm)).trans
            ((SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj ⟨c, hc_mem⟩ v from hbc)).trans
              ih)
        · have hc_mem : c ∈ B w := hboth w v.property u.property
          exact (SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj u ⟨c, hc_mem⟩ from
            hbc.symm)).trans
            ((SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj ⟨c, hc_mem⟩ v from hac)).trans
              ih)
    by_cases hadj_all : ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y
    · exact ⟨B, hB.nonempty, hconn_all, fun u v huv ↦ hB.disjoint huv, hadj_all⟩
    · push Not at hadj_all
      obtain ⟨u₀, v₀, huv₀, hnoG⟩ := hadj_all
      obtain ⟨x₀, hx₀, y₀, hy₀, hGxy⟩ := hB.exists_adj huv₀
      rw [addEdgeGraph_adj] at hGxy
      have hab_pair : (x₀ = a ∧ y₀ = b) ∨ (x₀ = b ∧ y₀ = a) := by
        rcases hGxy with hG | ⟨_, h1 | h2⟩
        · exact (hnoG x₀ hx₀ y₀ hy₀ hG).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hcontra : ∀ (u₁ v₁ : W), u₁ ≠ v₁ → H.Adj u₁ v₁ →
          (∀ x ∈ B u₁, ∀ y ∈ B v₁, ¬ G.Adj x y) → a ∈ B u₁ → b ∈ B v₁ → False := by
        intro u₁ v₁ hne h_adj hno h_a h_b
        have hcu : c ∉ B u₁ := fun hc ↦ hno c hc b h_b hbc
        have hcv : c ∉ B v₁ := fun hc ↦ hno a h_a c hc hac.symm
        have hbu : b ∉ B u₁ := fun hb ↦ (hB.disjoint hne).notMem_of_mem_right h_b hb
        have hav : a ∉ B v₁ := fun ha ↦ (hB.disjoint hne).notMem_of_mem_left h_a ha
        have huA : B u₁ ⊆ A := (hconn_split hcu (Or.inr hbu)).resolve_right
          (fun h ↦ hdisj.notMem_of_mem_left haA (h h_a))
        have hvK : B v₁ ⊆ K₂ := (hconn_split hcv (Or.inl hav)).resolve_left
          (fun h ↦ hdisj.notMem_of_mem_left (h h_b) hbK₂)
        let S_c : Set W := {w : W | c ∈ B w}
        have hSc : S_c.Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ by
          by_contra hne'
          exact (hB.disjoint hne').notMem_of_mem_left hw₁ hw₂
        have hSu : (insert u₁ S_c).encard ≤ 2 :=
          le_trans (Set.encard_insert_le _ _)
            (add_le_add (subsingleton_encard_le_one hSc) le_rfl)
        have hSv : (insert v₁ S_c).encard ≤ 2 :=
          le_trans (Set.encard_insert_le _ _)
            (add_le_add (subsingleton_encard_le_one hSc) le_rfl)
        have hSuv : (insert u₁ (insert v₁ S_c)).encard ≤ 3 :=
          le_trans (Set.encard_insert_le _ _) (add_le_add hSv le_rfl)
        obtain ⟨w₄, hw₄⟩ := exists_mem_compl_three hH3 _ hSuv
        have hw₄_u : w₄ ≠ u₁ := fun h ↦ hw₄ (h ▸ Set.mem_insert _ _)
        have hw₄_v : w₄ ≠ v₁ := fun h ↦ hw₄ (Set.mem_insert_of_mem _ (h ▸ Set.mem_insert _ _))
        have hw₄_c : c ∉ B w₄ := fun h ↦
          hw₄ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
        have hstep_K : ∀ (s₀ : W) (e : V), (e = a ∨ e = b) → e ∈ B s₀ →
            ∀ w₁ w₂ : ↑((insert s₀ S_c)ᶜ), (H.induce _).Adj w₁ w₂ →
              (B w₁.val ⊆ K₂ ↔ B w₂.val ⊆ K₂) := by
          intro s₀ e he_ab he_s w₁ w₂ hw₁₂
          have hcn : ∀ w ∈ (insert s₀ S_c)ᶜ, c ∉ B w :=
            fun w hw hc ↦ hw (Set.mem_insert_of_mem _ hc)
          have hen : ∀ w ∈ (insert s₀ S_c)ᶜ, e ∉ B w := fun w hw he ↦
            (hB.disjoint (show w ≠ s₀ from fun h ↦ hw (h ▸ Set.mem_insert _ _))).notMem_of_mem_left
              he he_s
          obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw₁₂
          have hGxy : G.Adj x y := by
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hG
            · exact (he_ab.elim (fun h ↦ hen w₁.val w₁.property (h ▸ hx))
                (fun h ↦ hen w₂.val w₂.property (h ▸ hy))).elim
            · exact (he_ab.elim (fun h ↦ hen w₂.val w₂.property (h ▸ hy))
                (fun h ↦ hen w₁.val w₁.property (h ▸ hx))).elim
          have h_split : ∀ w ∈ (insert s₀ S_c)ᶜ, (B w ⊆ A) ∨ (B w ⊆ K₂) := fun w hw ↦
            hconn_split (hcn w hw)
              (he_ab.elim (fun h ↦ Or.inl (h ▸ hen w hw)) (fun h ↦ Or.inr (h ▸ hen w hw)))
          rcases h_split w₁.val w₁.property with h₁A | h₁K <;>
            rcases h_split w₂.val w₂.property with h₂A | h₂K
          · constructor <;> intro hK
            · obtain ⟨z, hz⟩ := hB.nonempty w₁.val
              exact (hdisj.notMem_of_mem_left (h₁A hz) (hK hz)).elim
            · obtain ⟨z, hz⟩ := hB.nonempty w₂.val
              exact (hdisj.notMem_of_mem_left (h₂A hz) (hK hz)).elim
          · exact (hno_edge hGxy (h₁A hx) (h₂K hy)).elim
          · exact (hno_edge hGxy.symm (h₂A hy) (h₁K hx)).elim
          · exact iff_of_true h₁K h₂K
        have hv₀_in : v₁ ∈ (insert u₁ S_c)ᶜ := fun h ↦ by
          rcases h with rfl | hc
          · exact hne rfl
          · exact hcv hc
        have hw₄_in₁ : w₄ ∈ (insert u₁ S_c)ᶜ := fun h ↦ by
          rcases h with rfl | hc
          · exact hw₄_u rfl
          · exact hw₄_c hc
        have hpre₁ := preconnected_compl_of_three_le_encard hH3 hSu
        have hw₄_K₂ : B w₄ ⊆ K₂ := by
          obtain ⟨p⟩ := hpre₁ ⟨w₄, hw₄_in₁⟩ ⟨v₁, hv₀_in⟩
          have hprop : ∀ x y : ↑((insert u₁ S_c)ᶜ), (H.induce _).Walk x y →
              (B x.val ⊆ K₂ ↔ B y.val ⊆ K₂) := fun x y q ↦ by
            induction q with
            | nil => rfl
            | @cons a' b' _ hab' _ ih =>
              exact (hstep_K u₁ a (Or.inl rfl) h_a a' b' hab').trans ih
          exact (hprop _ _ p).mpr hvK
        have hu₀_in : u₁ ∈ (insert v₁ S_c)ᶜ := fun h ↦ by
          rcases h with rfl | hc
          · exact hne.symm rfl
          · exact hcu hc
        have hw₄_in₂ : w₄ ∈ (insert v₁ S_c)ᶜ := fun h ↦ by
          rcases h with rfl | hc
          · exact hw₄_v rfl
          · exact hw₄_c hc
        have hpre₂ := preconnected_compl_of_three_le_encard hH3 hSv
        have hw₄_nK₂ : ¬ B w₄ ⊆ K₂ := by
          obtain ⟨p⟩ := hpre₂ ⟨w₄, hw₄_in₂⟩ ⟨u₁, hu₀_in⟩
          have hprop : ∀ x y : ↑((insert v₁ S_c)ᶜ), (H.induce _).Walk x y →
              (B x.val ⊆ K₂ ↔ B y.val ⊆ K₂) := fun x y q ↦ by
            induction q with
            | nil => rfl
            | @cons a' b' _ hab' _ ih =>
              exact (hstep_K v₁ b (Or.inr rfl) h_b a' b' hab').trans ih
          intro hK
          have huK : B u₁ ⊆ K₂ := (hprop _ _ p).mp hK
          exact hdisj.notMem_of_mem_left (huA h_a) (huK h_a)
        exact hw₄_nK₂ hw₄_K₂
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hcontra u₀ v₀ huv₀.ne huv₀ hnoG hx₀ hy₀).elim
      · exact (hcontra v₀ u₀ huv₀.ne' huv₀.symm
          (fun y hy x hx hG ↦ hnoG x hx y hy hG.symm) hy₀ hx₀).elim

/-- **Cut-Vertex Edge Bridging Preserves `IsWagnerPlanar`**: adding an edge `(a, b)` across a
cut vertex `c` of a Wagner-planar graph preserves `IsWagnerPlanar`. -/
theorem isWagnerPlanar_addEdge_cutVertex {V : Type*} {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) {c a b : V} (hac : G.Adj c a) (hbc : G.Adj c b)
    (hnot : ¬ (G.induce ({c}ᶜ : Set V)).Reachable ⟨a, hac.ne'⟩ ⟨b, hbc.ne'⟩) :
    (addEdgeGraph G a b).IsWagnerPlanar := by
  rw [isWagnerPlanar_iff] at hW ⊢
  exact ⟨fun h ↦ hW.1 (isMinor_addEdge_cutVertex_aux isVertexConnected_three_completeGraph_fin5
      hac hbc hnot h),
    fun h ↦ hW.2 (isMinor_addEdge_cutVertex_aux
      isVertexConnected_three_completeBipartiteGraph_fin3 hac hbc hnot h)⟩

private lemma isMinor_addEdge_disconnected_aux {W V : Type*} {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {G : SimpleGraph V} {a b : V}
    (hnot : ¬ G.Reachable a b) (hminor : IsMinor H (addEdgeGraph G a b)) : IsMinor H G := by
  classical
  obtain ⟨B, hB⟩ := hminor
  let A : Set V := {x : V | G.Reachable a x}
  have haA : a ∈ A := .refl _
  have hb_nA : b ∉ A := hnot
  have hclosed : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ↔ y ∈ A) := fun x y hxy ↦
    ⟨fun h ↦ h.trans (SimpleGraph.Adj.reachable hxy),
     fun h ↦ h.trans (SimpleGraph.Adj.reachable hxy.symm)⟩
  have hconn_split : ∀ {w : W}, (a ∉ B w ∨ b ∉ B w) → (B w ⊆ A) ∨ (B w ⊆ Aᶜ) := fun {w} hab ↦ by
    have hGc : (G.induce (B w)).Connected :=
      induce_connected_of_addEdge_not_both (hB.connected w) hab
    obtain ⟨x₀, hx₀⟩ := hB.nonempty w
    by_cases hx₀A : x₀ ∈ A
    · left; intro y hy
      obtain ⟨p⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∈ A → v.val ∈ A := by
        intro u v r huA; induction r with
        | nil => exact huA
        | @cons u' v' _ huv' _ ih' => exact ih' ((hclosed huv').mp huA)
      exact hw p hx₀A
    · right; intro y hy
      obtain ⟨p⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∉ A → v.val ∉ A := by
        intro u v r huA; induction r with
        | nil => exact huA
        | @cons u' v' _ huv' _ ih' => exact ih' (fun h ↦ huA ((hclosed huv').mpr h))
      exact hw p hx₀A
  by_cases hboth : ∃ w₀ : W, a ∈ B w₀ ∧ b ∈ B w₀
  · obtain ⟨w₀, haw₀, hbw₀⟩ := hboth
    have hpre := preconnected_compl_of_three_le_encard hH3 (S := {w₀}) (by simp)
    obtain ⟨w₁, hw₁⟩ := exists_mem_compl_three hH3 {w₀} (by simp)
    have hne₁ : w₁ ≠ w₀ := fun h ↦ hw₁ (h ▸ Set.mem_singleton w₀)
    have han₁ : a ∉ B w₁ := fun h ↦ (hB.disjoint hne₁).notMem_of_mem_right haw₀ h
    have hcomp_all : ∀ w : W, w ≠ w₀ → (B w ⊆ A ↔ B w₁ ⊆ A) := fun w hw ↦ by
      obtain ⟨p⟩ := hpre ⟨w, hw⟩ ⟨w₁, hw₁⟩
      have hp : ∀ x y : ↑({w₀}ᶜ : Set W), (H.induce {w₀}ᶜ).Walk x y →
          (B x.val ⊆ A ↔ B y.val ⊆ A) := by
        intro x y q'
        induction q' with
        | nil => rfl
        | @cons u' v' _ huv' _ ih =>
          have hau : a ∉ B u'.val := fun h ↦ (hB.disjoint u'.property).notMem_of_mem_right haw₀ h
          have hav : a ∉ B v'.val := fun h ↦ (hB.disjoint v'.property).notMem_of_mem_right haw₀ h
          obtain ⟨x', hx, y', hy, hxy⟩ := hB.exists_adj huv'
          have hGxy : G.Adj x' y' := by
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
            · exact hG
            · exact (hau hx).elim
            · exact (hav hy).elim
          rcases hconn_split (Or.inl hau) with huA | huK <;>
            rcases hconn_split (Or.inl hav) with hvA | hvK
          · exact (iff_of_true huA hvA).trans ih
          · exact (hvK hy ((hclosed hGxy).mp (huA hx))).elim
          · exact (huK hx ((hclosed hGxy).mpr (hvA hy))).elim
          · have hnu : ¬ B u'.val ⊆ A := fun h ↦ by
              obtain ⟨z, hz⟩ := hB.nonempty u'.val; exact huK hz (h hz)
            have hnv : ¬ B v'.val ⊆ A := fun h ↦ by
              obtain ⟨z, hz⟩ := hB.nonempty v'.val; exact hvK hz (h hz)
            exact (iff_of_false hnu hnv).trans ih
      exact hp _ _ p
    have hside : ∀ (K : Set V) (a₀ b₀ : V), a₀ ∈ K → b₀ ∉ K →
        (∀ ⦃x y : V⦄, G.Adj x y → (x ∈ K ↔ y ∈ K)) →
        ((a₀ = a ∧ b₀ = b) ∨ (a₀ = b ∧ b₀ = a)) →
        (∀ w : W, w ≠ w₀ → B w ⊆ K) → IsMinor H G := by
      intro K a₀ b₀ ha₀ hb₀ hcK hab_eq hK_side
      have ha₀' : a₀ ∈ B w₀ := hab_eq.elim (fun h ↦ h.1 ▸ haw₀) (fun h ↦ h.1 ▸ hbw₀)
      let B' : W → Set V := fun w ↦ if w = w₀ then B w₀ ∩ K else B w
      have hB'_pos : ∀ {w}, w = w₀ → B' w = B w₀ ∩ K := fun {w} hw ↦ by subst hw; simp [B']
      have hB'_neg : ∀ {w}, w ≠ w₀ → B' w = B w := fun {w} hw ↦ by simp [B', hw]
      have hB'_sub : ∀ w, B' w ⊆ B w := fun w x hx ↦ by
        by_cases hw : w = w₀
        · subst hw; simp only [B', ↓reduceIte] at hx; exact hx.1
        · rw [hB'_neg hw] at hx; exact hx
      refine ⟨B', fun w ↦ ?_, fun w ↦ ?_,
        fun u v huv ↦ (hB.disjoint huv).mono (hB'_sub u) (hB'_sub v), fun {u v} huv ↦ ?_⟩
      · by_cases hw : w = w₀
        · rw [hB'_pos hw]; exact ⟨a₀, ha₀', ha₀⟩
        · rw [hB'_neg hw]; exact hB.nonempty w
      · by_cases hw : w = w₀
        · rw [hB'_pos hw]
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hxB, hxK⟩ ⟨y, hyB, hyK⟩ ↦ ?_)
            ⟨⟨a₀, ha₀', ha₀⟩⟩
          obtain ⟨p⟩ := (hB.connected w₀).preconnected ⟨x, hxB⟩ ⟨y, hyB⟩
          exact walk_compress_to_side (S := B w₀) (K := K) (a := a₀)
            (fun x' y' hxy hx' hy' ↦ by
              change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
              rw [addEdgeGraph_adj] at hxy
              rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hG
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hb₀ hy').elim
                · exact (hb₀ hx').elim
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hb₀ hx').elim
                · exact (hb₀ hy').elim)
            (fun x' y' hxy hx' hy' ↦ by
              change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
              rw [addEdgeGraph_adj] at hxy
              rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact (hy' ((hcK hG).mp hx')).elim
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact (hb₀ hx').elim
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hb₀ hx').elim
                · rfl)
            (fun x' y' hxy hx' hy' ↦ by
              change (addEdgeGraph G a b).Adj x'.val y'.val at hxy
              rw [addEdgeGraph_adj] at hxy
              rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact (hx' ((hcK hG).mpr hy')).elim
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hb₀ hy').elim
                · rfl
              · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact (hb₀ hy').elim)
            hxB hyB hxK hyK p
        · rw [hB'_neg hw]
          have han : a ∉ B w := fun h ↦ (hB.disjoint hw).notMem_of_mem_right haw₀ h
          exact induce_connected_of_addEdge_not_both (hB.connected w) (Or.inl han)
      · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
        have hGxy : G.Adj x y := by
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hG
          · exfalso
            rcases ne_or_eq u w₀ with hu | rfl
            · exact (hB.disjoint hu).notMem_of_mem_right haw₀ hx
            · exact (hB.disjoint huv.ne').notMem_of_mem_right hbw₀ hy
          · exfalso
            rcases ne_or_eq u w₀ with hu | rfl
            · exact (hB.disjoint hu).notMem_of_mem_right hbw₀ hx
            · exact (hB.disjoint huv.ne').notMem_of_mem_right haw₀ hy
        have hax : x ∈ B' u := by
          by_cases hu : u = w₀
          · rw [hB'_pos hu]
            have hvo : v ≠ w₀ := hu ▸ huv.ne'
            exact ⟨hu ▸ hx, (hcK hGxy).mpr (hK_side v hvo hy)⟩
          · rw [hB'_neg hu]; exact hx
        have hby : y ∈ B' v := by
          by_cases hv : v = w₀
          · rw [hB'_pos hv]
            have huo : u ≠ w₀ := hv ▸ huv.ne
            exact ⟨hv ▸ hy, (hcK hGxy).mp (hK_side u huo hx)⟩
          · rw [hB'_neg hv]; exact hy
        exact ⟨x, hax, y, hby, hGxy⟩
    rcases hconn_split (Or.inl han₁) with hw₁A | hw₁K
    · exact hside A a b haA hb_nA hclosed (Or.inl ⟨rfl, rfl⟩)
        (fun w hw ↦ (hcomp_all w hw).mpr hw₁A)
    · refine hside Aᶜ b a hb_nA (fun h ↦ h haA) (fun x y h ↦ (hclosed h).not)
        (Or.inr ⟨rfl, rfl⟩) (fun w hw ↦ ?_)
      have han : a ∉ B w := fun h ↦ (hB.disjoint hw).notMem_of_mem_right haw₀ h
      exact (hconn_split (Or.inl han)).resolve_left (fun hA ↦ by
        obtain ⟨z, hz⟩ := hB.nonempty w₁
        exact hw₁K hz ((hcomp_all w hw).mp hA hz))
  · push Not at hboth
    have hconn_all : ∀ w : W, (G.induce (B w)).Connected := fun w ↦ by
      have hsub := hB.connected w
      refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ ?_) hsub.nonempty
      obtain ⟨p⟩ := hsub.preconnected x y
      induction p with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        change (addEdgeGraph G a b).Adj u.val v.val at huv
        rw [addEdgeGraph_adj] at huv
        rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (SimpleGraph.Adj.reachable (show (G.induce (B w)).Adj u v from hG)).trans ih
        · exact (hboth w u.property v.property).elim
        · exact (hboth w v.property u.property).elim
    by_cases hadj_all : ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y
    · exact ⟨B, hB.nonempty, hconn_all, fun u v huv ↦ hB.disjoint huv, hadj_all⟩
    · push Not at hadj_all
      obtain ⟨u₀, v₀, huv₀, hnoG⟩ := hadj_all
      obtain ⟨x₀, hx₀, y₀, hy₀, hGxy⟩ := hB.exists_adj huv₀
      rw [addEdgeGraph_adj] at hGxy
      have hab_pair : (x₀ = a ∧ y₀ = b) ∨ (x₀ = b ∧ y₀ = a) := by
        rcases hGxy with hG | ⟨_, h1 | h2⟩
        · exact (hnoG x₀ hx₀ y₀ hy₀ hG).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hcontra : ∀ (u₁ v₁ : W), u₁ ≠ v₁ → a ∈ B u₁ → b ∈ B v₁ → False := by
        intro u₁ v₁ hne ha_u hb_v
        have hbu : b ∉ B u₁ := fun h ↦ (hB.disjoint hne).notMem_of_mem_right hb_v h
        have hav : a ∉ B v₁ := fun h ↦ (hB.disjoint hne).notMem_of_mem_left ha_u h
        have huA : B u₁ ⊆ A := (hconn_split (Or.inr hbu)).resolve_right (fun h ↦ h ha_u haA)
        have hvK : B v₁ ⊆ Aᶜ := (hconn_split (Or.inl hav)).resolve_left (fun h ↦ hb_nA (h hb_v))
        have hpre_u := preconnected_compl_of_three_le_encard hH3 (S := {u₁}) (by simp)
        have hpre_v := preconnected_compl_of_three_le_encard hH3 (S := {v₁}) (by simp)
        obtain ⟨w₃, hw₃⟩ := exists_mem_compl_three hH3 {u₁, v₁}
          ((pair_encard_le_two u₁ v₁).trans (by norm_num))
        have hw₃_u : w₃ ≠ u₁ := fun h ↦ hw₃ (h ▸ Set.mem_insert _ _)
        have hw₃_v : w₃ ≠ v₁ := fun h ↦ hw₃ (Set.mem_insert_of_mem _ (h ▸ Set.mem_singleton _))
        have hcomp_out : ∀ {s₀ : W} (_ : a ∈ B s₀ ∨ b ∈ B s₀),
            ∀ w₁ w₂ : ({s₀}ᶜ : Set W), (H.induce {s₀}ᶜ).Adj w₁ w₂ →
              (B w₁.val ⊆ A ↔ B w₂.val ⊆ A) := by
          intro s₀ hs₀ w₁ w₂ hw₁₂
          obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw₁₂
          have hGxy' : G.Adj x y := by
            rw [addEdgeGraph_adj] at hxy
            rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hG
            · exact hs₀.elim (fun ha ↦ ((hB.disjoint w₁.property).notMem_of_mem_right ha hx).elim)
                (fun hb ↦ ((hB.disjoint w₂.property).notMem_of_mem_right hb hy).elim)
            · exact hs₀.elim (fun ha ↦ ((hB.disjoint w₂.property).notMem_of_mem_right ha hy).elim)
                (fun hb ↦ ((hB.disjoint w₁.property).notMem_of_mem_right hb hx).elim)
          have h1 : B w₁.val ⊆ A ∨ B w₁.val ⊆ Aᶜ := hconn_split (hs₀.imp
            (fun ha h ↦ (hB.disjoint w₁.property).notMem_of_mem_right ha h)
            (fun hb h ↦ (hB.disjoint w₁.property).notMem_of_mem_right hb h))
          have h2 : B w₂.val ⊆ A ∨ B w₂.val ⊆ Aᶜ := hconn_split (hs₀.imp
            (fun ha h ↦ (hB.disjoint w₂.property).notMem_of_mem_right ha h)
            (fun hb h ↦ (hB.disjoint w₂.property).notMem_of_mem_right hb h))
          rcases h1 with h1A | h1K <;> rcases h2 with h2A | h2K
          · exact iff_of_true h1A h2A
          · exact (h2K hy ((hclosed hGxy').mp (h1A hx))).elim
          · exact (h1K hx ((hclosed hGxy').mpr (h2A hy))).elim
          · have hn1 : ¬ B w₁.val ⊆ A := fun h ↦ by
              obtain ⟨z, hz⟩ := hB.nonempty w₁.val; exact h1K hz (h hz)
            have hn2 : ¬ B w₂.val ⊆ A := fun h ↦ by
              obtain ⟨z, hz⟩ := hB.nonempty w₂.val; exact h2K hz (h hz)
            exact iff_of_false hn1 hn2
        have hw₃_A : B w₃ ⊆ A := by
          obtain ⟨p⟩ := hpre_v ⟨w₃, hw₃_v⟩ ⟨u₁, hne⟩
          have hp : ∀ x y : ({v₁}ᶜ : Set W), (H.induce {v₁}ᶜ).Walk x y →
              (B x.val ⊆ A ↔ B y.val ⊆ A) := fun x y q ↦ by
            induction q with
            | nil => rfl
            | @cons _ _ _ h' _ ih => exact (hcomp_out (Or.inr hb_v) _ _ h').trans ih
          exact (hp _ _ p).mpr huA
        have hw₃_nA : ¬ B w₃ ⊆ A := by
          obtain ⟨p⟩ := hpre_u ⟨w₃, hw₃_u⟩ ⟨v₁, hne.symm⟩
          have hp : ∀ x y : ({u₁}ᶜ : Set W), (H.induce {u₁}ᶜ).Walk x y →
              (B x.val ⊆ A ↔ B y.val ⊆ A) := fun x y q ↦ by
            induction q with
            | nil => rfl
            | @cons _ _ _ h' _ ih => exact (hcomp_out (Or.inl ha_u) _ _ h').trans ih
          intro h
          have hvA := (hp _ _ p).mp h
          obtain ⟨z, hz⟩ := hB.nonempty v₁
          exact hvK hz (hvA hz)
        exact hw₃_nA hw₃_A
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hcontra u₀ v₀ huv₀.ne hx₀ hy₀).elim
      · exact (hcontra v₀ u₀ huv₀.ne' hy₀ hx₀).elim

/-- Adding an edge between two disconnected components of a Wagner-planar graph preserves
`IsWagnerPlanar`. -/
theorem isWagnerPlanar_addEdge_disconnected {V : Type*} {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) {a b : V} (hnot : ¬ G.Reachable a b) :
    (addEdgeGraph G a b).IsWagnerPlanar := by
  rw [isWagnerPlanar_iff] at hW ⊢
  exact ⟨fun h ↦ hW.1 (isMinor_addEdge_disconnected_aux isVertexConnected_three_completeGraph_fin5
      hnot h),
    fun h ↦ hW.2 (isMinor_addEdge_disconnected_aux
      isVertexConnected_three_completeBipartiteGraph_fin3 hnot h)⟩

private lemma isMinor_twoCut_side {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {A K₂ : Set V} {p q : V} (hpq : p ≠ q)
    (hp_nA : p ∉ A) (hq_nA : q ∉ A) (hp_nK₂ : p ∉ K₂) (hq_nK₂ : q ∉ K₂)
    (hdisj : Disjoint A K₂) (hcover : ∀ x : V, x = p ∨ x = q ∨ x ∈ A ∨ x ∈ K₂)
    (hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False)
    (hconn_Kp : (G.induce (K₂ ∪ {p})).Connected)
    (hex_q : ∃ b₀ ∈ K₂, G.Adj b₀ q)
    {B : W → Set V} (hB : IsMinorModel H (addEdgeGraph G p q) B)
    (hside : ∀ w : W, p ∉ B w → q ∉ B w → B w ⊆ A) : IsMinor H G := by
  classical
  let V₁ : Set V := A ∪ {p, q}
  have hpV₁ : p ∈ V₁ := Or.inr (Or.inl rfl)
  have hqV₁ : q ∈ V₁ := Or.inr (Or.inr rfl)
  let G₁ : SimpleGraph ↥V₁ := addEdgeGraph (G.induce V₁) ⟨p, hpV₁⟩ ⟨q, hqV₁⟩
  have hadj_pq₁ : G₁.Adj ⟨p, hpV₁⟩ ⟨q, hqV₁⟩ :=
    addEdgeGraph_adj_of_ne (G.induce V₁) (fun h ↦ hpq (congrArg Subtype.val h))
  have hHG₁ : IsMinor H G₁ := by
    let B' : W → Set ↥V₁ := fun w ↦ {x : ↥V₁ | x.val ∈ B w}
    refine ⟨B', fun w ↦ ?_, fun w ↦ ?_, fun u v huv ↦ ?_, fun {u v} huv ↦ ?_⟩
    · by_cases hpq_w : p ∈ B w ∨ q ∈ B w
      · rcases hpq_w with hp | hq
        · exact ⟨⟨p, hpV₁⟩, hp⟩
        · exact ⟨⟨q, hqV₁⟩, hq⟩
      · push Not at hpq_w
        obtain ⟨x, hx⟩ := hB.nonempty w
        exact ⟨⟨x, Or.inl (hside w hpq_w.1 hpq_w.2 hx)⟩, hx⟩
    · have hne_w : (B' w).Nonempty := by
        by_cases hpq_w : p ∈ B w ∨ q ∈ B w
        · rcases hpq_w with hp | hq
          · exact ⟨⟨p, hpV₁⟩, hp⟩
          · exact ⟨⟨q, hqV₁⟩, hq⟩
        · push Not at hpq_w
          obtain ⟨x, hx⟩ := hB.nonempty w
          exact ⟨⟨x, Or.inl (hside w hpq_w.1 hpq_w.2 hx)⟩, hx⟩
      refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hxB⟩ ⟨y, hyB⟩ ↦ ?_) hne_w.to_subtype
      obtain ⟨walk⟩ := (hB.connected w).preconnected ⟨x.val, hxB⟩ ⟨y.val, hyB⟩
      exact walk_compress_two_cut hpV₁ hqV₁ G₁
        (fun x' y' hx' hy' hxy ↦ by
          change (addEdgeGraph G p q).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy ⊢
          rcases hxy with hG | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl hG
          · exact Or.inr ⟨fun h ↦ hne (congrArg (Subtype.val : ↥V₁ → V) h), Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨fun h ↦ hne (congrArg (Subtype.val : ↥V₁ → V) h), Or.inr ⟨rfl, rfl⟩⟩)
        hadj_pq₁
        (fun x' y' hxy hx' hy' ↦ by
          change (addEdgeGraph G p q).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · rcases hx' with hxA | rfl | rfl
            · exfalso
              rcases hcover y'.val with hyp | hyq | hyA | hyK
              · exact hy' (hyp ▸ hpV₁)
              · exact hy' (hyq ▸ hqV₁)
              · exact hy' (Or.inl hyA)
              · exact hno_edge hG hxA hyK
            · left; rfl
            · right; rfl
          · left; rfl
          · right; rfl)
        (fun x' y' hxy hx' hy' ↦ by
          change (addEdgeGraph G p q).Adj x'.val y'.val at hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · rcases hy' with hyA | rfl | rfl
            · exfalso
              rcases hcover x'.val with hxp | hxq | hxA | hxK
              · exact hx' (hxp ▸ hpV₁)
              · exact hx' (hxq ▸ hqV₁)
              · exact hx' (Or.inl hxA)
              · exact hno_edge hG.symm hyA hxK
            · left; rfl
            · right; rfl
          · right; rfl
          · left; rfl)
        hxB hyB x.property y.property walk
    · exact Set.disjoint_left.mpr fun x hx hy ↦ (hB.disjoint huv).notMem_of_mem_left hx hy
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      by_cases hxV₁ : x ∈ V₁ <;> by_cases hyV₁ : y ∈ V₁
      · refine ⟨⟨x, hxV₁⟩, hx, ⟨y, hyV₁⟩, hy, ?_⟩
        rw [addEdgeGraph_adj] at hxy ⊢
        rcases hxy with hG | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hG
        · exact Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inr ⟨rfl, rfl⟩⟩
      · have hyK : y ∈ K₂ := by
          rcases hcover y with rfl | rfl | hyA | hyK
          · exact (hyV₁ hpV₁).elim
          · exact (hyV₁ hqV₁).elim
          · exact (hyV₁ (Or.inl hyA)).elim
          · exact hyK
        have hv_pq : p ∈ B v ∨ q ∈ B v := by
          by_contra hno
          push Not at hno
          exact hdisj.notMem_of_mem_left (hside v hno.1 hno.2 hy) hyK
        have hu_pq : p ∈ B u ∨ q ∈ B u := by
          by_contra hno
          push Not at hno
          have hxA : x ∈ A := hside u hno.1 hno.2 hx
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact hno_edge hG hxA hyK
          · exact hp_nA hxA
          · exact hq_nA hxA
        rcases hu_pq with hpu | hqu <;> rcases hv_pq with hpv | hqv
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hpu hpv).elim
        · exact ⟨⟨p, hpV₁⟩, hpu, ⟨q, hqV₁⟩, hqv, hadj_pq₁⟩
        · exact ⟨⟨q, hqV₁⟩, hqu, ⟨p, hpV₁⟩, hpv, hadj_pq₁.symm⟩
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hqu hqv).elim
      · have hxK : x ∈ K₂ := by
          rcases hcover x with rfl | rfl | hxA | hxK
          · exact (hxV₁ hpV₁).elim
          · exact (hxV₁ hqV₁).elim
          · exact (hxV₁ (Or.inl hxA)).elim
          · exact hxK
        have hu_pq : p ∈ B u ∨ q ∈ B u := by
          by_contra hno
          push Not at hno
          exact hdisj.notMem_of_mem_left (hside u hno.1 hno.2 hx) hxK
        have hv_pq : p ∈ B v ∨ q ∈ B v := by
          by_contra hno
          push Not at hno
          have hyA : y ∈ A := hside v hno.1 hno.2 hy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hno_edge hG.symm hyA hxK
          · exact hq_nA hyA
          · exact hp_nA hyA
        rcases hu_pq with hpu | hqu <;> rcases hv_pq with hpv | hqv
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hpu hpv).elim
        · exact ⟨⟨p, hpV₁⟩, hpu, ⟨q, hqV₁⟩, hqv, hadj_pq₁⟩
        · exact ⟨⟨q, hqV₁⟩, hqu, ⟨p, hpV₁⟩, hpv, hadj_pq₁.symm⟩
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hqu hqv).elim
      · have hxK : x ∈ K₂ := by
          rcases hcover x with rfl | rfl | hxA | hxK
          · exact (hxV₁ hpV₁).elim
          · exact (hxV₁ hqV₁).elim
          · exact (hxV₁ (Or.inl hxA)).elim
          · exact hxK
        have hyK : y ∈ K₂ := by
          rcases hcover y with rfl | rfl | hyA | hyK
          · exact (hyV₁ hpV₁).elim
          · exact (hyV₁ hqV₁).elim
          · exact (hyV₁ (Or.inl hyA)).elim
          · exact hyK
        have hu_pq : p ∈ B u ∨ q ∈ B u := by
          by_contra hno
          push Not at hno
          exact hdisj.notMem_of_mem_left (hside u hno.1 hno.2 hx) hxK
        have hv_pq : p ∈ B v ∨ q ∈ B v := by
          by_contra hno
          push Not at hno
          exact hdisj.notMem_of_mem_left (hside v hno.1 hno.2 hy) hyK
        rcases hu_pq with hpu | hqu <;> rcases hv_pq with hpv | hqv
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hpu hpv).elim
        · exact ⟨⟨p, hpV₁⟩, hpu, ⟨q, hqV₁⟩, hqv, hadj_pq₁⟩
        · exact ⟨⟨q, hqV₁⟩, hqu, ⟨p, hpV₁⟩, hpv, hadj_pq₁.symm⟩
        · exact ((hB.disjoint huv.ne).notMem_of_mem_left hqu hqv).elim
  have hG₁G : IsMinor G₁ G := by
    let Bm : ↥V₁ → Set V := fun x ↦ if x.val = p then K₂ ∪ {p} else {x.val}
    refine ⟨Bm, fun x ↦ ?_, fun x ↦ ?_, fun x y hne ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · dsimp only [Bm]; split_ifs
      · exact ⟨p, Or.inr rfl⟩
      · exact ⟨x.val, rfl⟩
    · have hBm_pos : ∀ {z : ↥V₁}, z.val = p → Bm z = K₂ ∪ {p} := fun {z} hz ↦ by
        simp [Bm, hz]
      have hBm_neg : ∀ {z : ↥V₁}, z.val ≠ p → Bm z = {z.val} := fun {z} hz ↦ by
        simp [Bm, hz]
      by_cases hx : x.val = p
      · rw [hBm_pos hx]; exact hconn_Kp
      · rw [hBm_neg hx]
        exact @SimpleGraph.Connected.mk _ _ (fun a b ↦ by
          obtain rfl : a = b := Subtype.ext (a.property.trans b.property.symm); rfl) ⟨⟨x.val, rfl⟩⟩
    · dsimp only
      rw [Set.disjoint_iff]
      intro z ⟨hz1, hz2⟩
      dsimp only [Bm] at hz1 hz2
      split_ifs at hz1 with hx <;> split_ifs at hz2 with hy
      · exact hne (Subtype.ext (hx.trans hy.symm))
      · rw [Set.mem_singleton_iff] at hz2; rw [hz2] at hz1
        rcases hz1 with hzK | hzp
        · rcases y.property with hyA | hyp | hyq
          · exact hdisj.notMem_of_mem_left hyA hzK
          · exact hy hyp
          · exact hq_nK₂ (hyq ▸ hzK)
        · exact hy hzp
      · rw [Set.mem_singleton_iff] at hz1; rw [hz1] at hz2
        rcases hz2 with hzK | hzp
        · rcases x.property with hxA | hxp | hxq
          · exact hdisj.notMem_of_mem_left hxA hzK
          · exact hx hxp
          · exact hq_nK₂ (hxq ▸ hzK)
        · exact hx hzp
      · exact hne (Subtype.ext (hz1.symm.trans hz2))
    · rw [addEdgeGraph_adj] at hxy
      rcases hxy with hG | ⟨_, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · refine ⟨x.val, ?_, y.val, ?_, hG⟩ <;> dsimp only [Bm] <;> split_ifs with h
        · exact Or.inr h
        · rfl
        · exact Or.inr h
        · rfl
      · obtain ⟨b₀, hb₀, hbq⟩ := hex_q
        have hxp : x.val = p := congrArg Subtype.val hx
        have hyq : y.val = q := congrArg Subtype.val hy
        refine ⟨b₀, ?_, q, ?_, hbq⟩
        · dsimp only [Bm]; simp [hxp, hb₀]
        · dsimp only [Bm]; simp [hyq, hpq.symm]
      · obtain ⟨b₀, hb₀, hbq⟩ := hex_q
        have hxq : x.val = q := congrArg Subtype.val hx
        have hyp : y.val = p := congrArg Subtype.val hy
        refine ⟨q, ?_, b₀, ?_, hbq.symm⟩
        · dsimp only [Bm]; simp [hxq, hpq.symm]
        · dsimp only [Bm]; simp [hyp, hb₀]
  exact hHG₁.trans hG₁G

private lemma isMinor_addEdge_twoCut_aux {W V : Type*} {H : SimpleGraph W}
    (hH3 : H.IsVertexConnected 3) {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {p q : V} (hpq : p ≠ q)
    {A K₂ : Set V} (ha_ne : A.Nonempty) (hk_ne : K₂.Nonempty)
    (hp_nA : p ∉ A) (hq_nA : q ∉ A) (hp_nK₂ : p ∉ K₂) (hq_nK₂ : q ∉ K₂)
    (hdisj : Disjoint A K₂) (hcover : ∀ x : V, x = p ∨ x = q ∨ x ∈ A ∨ x ∈ K₂)
    (hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False)
    (hminor : IsMinor H (addEdgeGraph G p q)) : IsMinor H G := by
  classical
  obtain ⟨B, hB⟩ := hminor
  have hside_conn_and_adj : ∀ (S : Set V), S.Nonempty → p ∉ S → q ∉ S →
      (∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → y = p ∨ y = q) →
      ∀ c ∈ ({p, q} : Set V),
        (G.induce (S ∪ {c})).Connected ∧ ∃ b₀ ∈ S, G.Adj b₀ c := by
    intro S hSne hpS hqS hbdry c hc
    have hother : ∃ c' : V, c' ≠ c ∧ c' ∈ ({p, q} : Set V) ∧
        (G.induce ({c'}ᶜ : Set V)).Preconnected := by
      have hpre_c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Preconnected := fun v ↦
        (isVertexConnected_iff.mp h2).2 (by simp : ({v} : Set V).encard < 2)
      rcases hc with rfl | rfl
      · exact ⟨q, hpq.symm, Or.inr rfl, hpre_c q⟩
      · exact ⟨p, hpq, Or.inl rfl, hpre_c p⟩
    obtain ⟨c', hc_ne, hc'_pq, hGc'⟩ := hother
    have hc_mem : c ∈ ({c'}ᶜ : Set V) := hc_ne.symm
    have hwalk_exit : ∀ {z : V} (hzS : z ∈ S), ∃ (u : V) (huS : u ∈ S),
        (G.induce (S ∪ {c})).Reachable ⟨z, Or.inl hzS⟩ ⟨u, Or.inl huS⟩ ∧ G.Adj u c := by
      intro z hzS
      have hzc' : z ≠ c' := fun h ↦ by
        rcases hc'_pq with rfl | rfl
        · exact hpS (h ▸ hzS)
        · exact hqS (h ▸ hzS)
      obtain ⟨walk⟩ := hGc' ⟨z, hzc'⟩ ⟨c, hc_mem⟩
      have hmain : ∀ {x y : ({c'}ᶜ : Set V)}, (G.induce ({c'}ᶜ : Set V)).Walk x y →
          ∀ (hxS : x.val ∈ S), y.val = c → ∃ (u : V) (huS : u ∈ S),
            (G.induce (S ∪ {c})).Reachable ⟨x.val, Or.inl hxS⟩ ⟨u, Or.inl huS⟩ ∧ G.Adj u c := by
        intro x y r
        induction r with
        | nil =>
          intro hxS hyc
          exfalso; rcases hc with rfl | rfl
          · exact hpS (hyc ▸ hxS)
          · exact hqS (hyc ▸ hxS)
        | @cons u' y' _ hxy rest ih =>
          intro hxS hyc
          by_cases hyS : y'.val ∈ S
          · obtain ⟨u, huS, hreach, hadj⟩ := ih hyS hyc
            refine ⟨u, huS, ?_, hadj⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce (S ∪ {c})).Adj
              ⟨_, Or.inl hxS⟩ ⟨_, Or.inl hyS⟩ from hxy)).trans hreach
          · have hy_c : y'.val = c := by
              rcases hbdry hxy hxS hyS with hyp | hyq
              · rcases hc with rfl | rfl
                · exact hyp
                · rcases hc'_pq with rfl | rfl
                  · exact (y'.property hyp).elim
                  · exact (hc_ne rfl).elim
              · rcases hc with rfl | rfl
                · rcases hc'_pq with rfl | rfl
                  · exact (hc_ne rfl).elim
                  · exact (y'.property hyq).elim
                · exact hyq
            exact ⟨u'.val, hxS, .refl _, hy_c ▸ (show G.Adj u'.val y'.val from hxy)⟩
      exact hmain walk hzS rfl
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨b₀, hb₀, _, hbc⟩ := hwalk_exit hs₀
    refine ⟨@SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨c, Or.inr rfl⟩⟩,
      b₀, hb₀, hbc⟩
    have hreach_c : ∀ {z : V} (hz : z ∈ S ∪ {c}),
        (G.induce (S ∪ {c})).Reachable ⟨z, hz⟩ ⟨c, Or.inr rfl⟩ := by
      intro z hz
      rcases hz with hzS | rfl
      · obtain ⟨u, huS, hzu, huc⟩ := hwalk_exit hzS
        exact hzu.trans (SimpleGraph.Adj.reachable huc)
      · rfl
    exact (hreach_c hx).trans (hreach_c hy).symm
  have hbdry_A : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∉ A → y = p ∨ y = q := by
    intro x y hxy hxA hyA
    rcases hcover y with rfl | rfl | hy | hyK
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hyA hy).elim
    · exact (hno_edge hxy hxA hyK).elim
  have hbdry_K : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ K₂ → y ∉ K₂ → y = p ∨ y = q := by
    intro x y hxy hxK hyK
    rcases hcover y with rfl | rfl | hyA | hy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hno_edge hxy.symm hyA hxK).elim
    · exact (hyK hy).elim
  have hconn_Kp := hside_conn_and_adj K₂ hk_ne hp_nK₂ hq_nK₂ hbdry_K p (Or.inl rfl)
  have hconn_Kq := hside_conn_and_adj K₂ hk_ne hp_nK₂ hq_nK₂ hbdry_K q (Or.inr rfl)
  have hconn_Ap := hside_conn_and_adj A ha_ne hp_nA hq_nA hbdry_A p (Or.inl rfl)
  have hconn_Aq := hside_conn_and_adj A ha_ne hp_nA hq_nA hbdry_A q (Or.inr rfl)
  let S_pq : Set W := {w : W | p ∈ B w ∨ q ∈ B w}
  have hSp_sub : ({w : W | p ∈ B w} : Set W).Subsingleton := fun u hu v hv ↦ by
    by_contra hne; exact (hB.disjoint hne).notMem_of_mem_left hu hv
  have hSq_sub : ({w : W | q ∈ B w} : Set W).Subsingleton := fun u hu v hv ↦ by
    by_contra hne; exact (hB.disjoint hne).notMem_of_mem_left hu hv
  have hSpq_card : S_pq.encard ≤ 2 := by
    have heq : S_pq = {w : W | p ∈ B w} ∪ {w : W | q ∈ B w} := rfl
    calc S_pq.encard ≤ ({w : W | p ∈ B w} : Set W).encard +
          ({w : W | q ∈ B w} : Set W).encard := heq ▸ Set.encard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (subsingleton_encard_le_one hSp_sub)
          (subsingleton_encard_le_one hSq_sub)
      _ = 2 := by norm_num
  have hconn_split : ∀ {w : W}, p ∉ B w → q ∉ B w → (B w ⊆ A) ∨ (B w ⊆ K₂) := by
    intro w hpw hqw
    have hGc : (G.induce (B w)).Connected :=
      induce_connected_of_addEdge_not_both (hB.connected w) (Or.inl hpw)
    obtain ⟨x₀, hx₀⟩ := hB.nonempty w
    rcases hcover x₀ with rfl | rfl | hx₀A | hx₀K
    · exact (hpw hx₀).elim
    · exact (hqw hx₀).elim
    · left; intro y hy
      obtain ⟨r⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∈ A → v.val ∈ A := by
        intro u v r' huA
        induction r' with
        | nil => exact huA
        | @cons u' v' _ huv' _ ih =>
          apply ih
          by_contra hvA
          rcases hbdry_A huv' huA hvA with rfl | rfl
          · exact hpw v'.property
          · exact hqw v'.property
      exact hw r hx₀A
    · right; intro y hy
      obtain ⟨r⟩ := hGc.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hw : ∀ {u v : B w}, (G.induce (B w)).Walk u v → u.val ∈ K₂ → v.val ∈ K₂ := by
        intro u v r' huK
        induction r' with
        | nil => exact huK
        | @cons u' v' _ huv' _ ih =>
          apply ih
          by_contra hvK
          rcases hbdry_K huv' huK hvK with rfl | rfl
          · exact hpw v'.property
          · exact hqw v'.property
      exact hw r hx₀K
  have hpre := preconnected_compl_of_three_le_encard hH3 hSpq_card
  obtain ⟨w₁, hw₁⟩ := exists_mem_compl_three hH3 S_pq (le_trans hSpq_card (by decide))
  have hpw₁ : p ∉ B w₁ := fun h ↦ hw₁ (Or.inl h)
  have hqw₁ : q ∉ B w₁ := fun h ↦ hw₁ (Or.inr h)
  have hcomp_all : ∀ w ∈ S_pqᶜ, B w ⊆ A ↔ B w₁ ⊆ A := fun w hw ↦ by
    obtain ⟨walk⟩ := hpre ⟨w, hw⟩ ⟨w₁, hw₁⟩
    have hp : ∀ x y : ↑(S_pqᶜ), (H.induce S_pqᶜ).Walk x y → (B x.val ⊆ A ↔ B y.val ⊆ A) := by
      intro x y q'
      induction q' with
      | nil => rfl
      | @cons u v _ huv _ ih =>
        have hpu : p ∉ B u.val := fun h ↦ u.property (Or.inl h)
        have hqu : q ∉ B u.val := fun h ↦ u.property (Or.inr h)
        have hpv : p ∉ B v.val := fun h ↦ v.property (Or.inl h)
        have hqv : q ∉ B v.val := fun h ↦ v.property (Or.inr h)
        obtain ⟨x', hx, y', hy, hxy⟩ := hB.exists_adj huv
        have hGxy : G.Adj x' y' := by
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact hG
          · exact (hpu hx).elim
          · exact (hqu hx).elim
        rcases hconn_split hpu hqu with huA | huK <;>
          rcases hconn_split hpv hqv with hvA | hvK
        · exact (iff_of_true huA hvA).trans ih
        · exact (hno_edge hGxy (huA hx) (hvK hy)).elim
        · exact (hno_edge hGxy.symm (hvA hy) (huK hx)).elim
        · have hnu : ¬ B u.val ⊆ A := fun h ↦ by
            obtain ⟨z, hz⟩ := hB.nonempty u.val; exact hdisj.notMem_of_mem_left (h hz) (huK hz)
          have hnv : ¬ B v.val ⊆ A := fun h ↦ by
            obtain ⟨z, hz⟩ := hB.nonempty v.val; exact hdisj.notMem_of_mem_left (h hz) (hvK hz)
          exact (iff_of_false hnu hnv).trans ih
    exact hp _ _ walk
  rcases hconn_split hpw₁ hqw₁ with hw₁A | hw₁K
  · exact isMinor_twoCut_side hpq hp_nA hq_nA hp_nK₂ hq_nK₂ hdisj hcover hno_edge
      hconn_Kp.1 hconn_Kq.2 hB (fun w hpw hqw ↦ (hcomp_all w (by
        intro h; rcases h with hp | hq
        · exact hpw hp
        · exact hqw hq)).mpr hw₁A)
  · refine isMinor_twoCut_side hpq hp_nK₂ hq_nK₂ hp_nA hq_nA hdisj.symm
      (fun x ↦ by
        rcases hcover x with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h)))
      (fun x y hxy hxK hyA ↦ hno_edge hxy.symm hyA hxK) hconn_Ap.1 hconn_Aq.2 hB
      (fun w hpw hqw ↦ ?_)
    have hwS : w ∈ S_pqᶜ := fun h ↦ h.elim hpw hqw
    have hnotA : ¬ B w ⊆ A := fun hA ↦ by
      obtain ⟨z, hz⟩ := hB.nonempty w₁
      exact hdisj.notMem_of_mem_left ((hcomp_all w hwS).mp hA hz) (hw₁K hz)
    exact (hconn_split hpw hqw).resolve_left hnotA

/-- Adding an edge `(p, q)` across a `2`-cut `{p, q}` of a `2`-vertex-connected Wagner-planar
graph preserves `IsWagnerPlanar`. -/
theorem isWagnerPlanar_addEdge_twoCut {V : Type*} {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h2 : G.IsVertexConnected 2) {p q : V} (hpq : p ≠ q)
    {A K₂ : Set V} (ha_ne : A.Nonempty) (hk_ne : K₂.Nonempty)
    (hp_nA : p ∉ A) (hq_nA : q ∉ A) (hp_nK₂ : p ∉ K₂) (hq_nK₂ : q ∉ K₂)
    (hdisj : Disjoint A K₂) (hcover : ∀ x : V, x = p ∨ x = q ∨ x ∈ A ∨ x ∈ K₂)
    (hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False) :
    (addEdgeGraph G p q).IsWagnerPlanar := by
  rw [isWagnerPlanar_iff] at hW ⊢
  exact ⟨fun h ↦ hW.1 (isMinor_addEdge_twoCut_aux isVertexConnected_three_completeGraph_fin5
      h2 hpq ha_ne hk_ne hp_nA hq_nA hp_nK₂ hq_nK₂ hdisj hcover hno_edge h),
    fun h ↦ hW.2 (isMinor_addEdge_twoCut_aux isVertexConnected_three_completeBipartiteGraph_fin3
      h2 hpq ha_ne hk_ne hp_nA hq_nA hp_nK₂ hq_nK₂ hdisj hcover hno_edge h)⟩

/-- Every finite `IsWagnerPlanar` graph on at least `3` vertices embeds as a spanning subgraph of
a `2`-vertex-connected `IsWagnerPlanar` graph. -/
theorem exists_twoConnected_isWagnerPlanar_sup {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hW : G.IsWagnerPlanar) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 := by
  classical
  let _ := Fintype.ofFinite V
  suffices hmain : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k → G.IsWagnerPlanar →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 from
    hmain (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl hW
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk hWG
    by_cases h2 : G.IsVertexConnected 2
    · exact ⟨G, le_rfl, hWG, h2⟩
    · have hfc : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hstep : ∀ {a b : V} (hab_ne : a ≠ b) (hnadj : ¬ G.Adj a b)
          (hW' : (addEdgeGraph G a b).IsWagnerPlanar),
          ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 := by
        intro a b hab_ne hnadj hW'
        let G' := addEdgeGraph G a b
        have hle : G ≤ G' := le_addEdgeGraph G a b
        have hlt : G.edgeFinset.card < G'.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · rw [mem_edgeFinset] at hx ⊢; exact edgeSet_mono hle hx
          · have hm : s(a, b) ∈ G'.edgeFinset := by
              rw [mem_edgeFinset, mem_edgeSet]; exact addEdgeGraph_adj_of_ne G hab_ne
            rw [← heq, mem_edgeFinset, mem_edgeSet] at hm; exact hnadj hm
        have hle_u : G'.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        obtain ⟨H, hGH, hWH, h2H⟩ := ih (Fintype.card (Sym2 V) - G'.edgeFinset.card) (by omega)
          G' rfl hW'
        exact ⟨H, hle.trans hGH, hWH, h2H⟩
      by_cases hconn : G.Connected
      · have hex_c : ∃ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Connected := by
          by_contra hall
          push Not at hall
          exact h2 ((isVertexConnected_two_iff_card G).mpr ⟨hfc, hall⟩)
        obtain ⟨c, hnot_c⟩ := hex_c
        obtain ⟨a₀, ha₀_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
        let A : Set V := {x : V | ∃ hx : x ∈ ({c}ᶜ : Set V),
          (G.induce ({c}ᶜ : Set V)).Reachable ⟨a₀, ha₀_ne⟩ ⟨x, hx⟩}
        let K₂ : Set V := ({c}ᶜ : Set V) \ A
        have ha₀A : a₀ ∈ A := ⟨ha₀_ne, .refl _⟩
        have hk₂_ne : K₂.Nonempty := by
          by_contra hK_empty
          rw [Set.not_nonempty_iff_eq_empty] at hK_empty
          apply hnot_c
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨a₀, ha₀_ne⟩⟩
          have hxA : x ∈ A := by
            by_contra hnx
            exact Set.eq_empty_iff_forall_notMem.mp hK_empty x ⟨hx, hnx⟩
          have hyA : y ∈ A := by
            by_contra hny
            exact Set.eq_empty_iff_forall_notMem.mp hK_empty y ⟨hy, hny⟩
          exact hxA.2.symm.trans hyA.2
        have hno_edge : ∀ ⦃x y : V⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False :=
          fun x y hxy ⟨_, hrx⟩ ⟨hyc, hyA⟩ ↦ hyA ⟨hyc, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
        obtain ⟨a, haA, hca⟩ := exists_adj_to_cutVertex hconn ⟨a₀, ha₀A⟩
          (fun ⟨hc, _⟩ ↦ hc rfl) (fun x y hxy ⟨_, hrx⟩ hyA ↦ by
            by_contra hyc; exact hyA ⟨hyc, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩)
        obtain ⟨b, hbK₂, hcb⟩ := exists_adj_to_cutVertex hconn hk₂_ne
          (fun ⟨hc, _⟩ ↦ hc rfl) (fun x y hxy hxK hyK ↦ by
            by_contra hyc
            have hyA : y ∈ A := by by_contra hna; exact hyK ⟨hyc, hna⟩
            exact hno_edge hxy.symm hyA hxK)
        have hab_ne : a ≠ b := fun h ↦ hbK₂.2 (h ▸ haA)
        have hnadj : ¬ G.Adj a b := fun h ↦ hno_edge h haA hbK₂
        have hnot_r : ¬ (G.induce ({c}ᶜ : Set V)).Reachable ⟨a, hca.ne'⟩ ⟨b, hcb.ne'⟩ := fun h ↦
          hbK₂.2 ⟨hcb.ne', haA.2.trans h⟩
        exact hstep hab_ne hnadj (isWagnerPlanar_addEdge_cutVertex hWG hca hcb hnot_r)
      · have hnot_pre : ¬ G.Preconnected := fun h ↦ hconn ⟨h⟩
        rw [SimpleGraph.Preconnected] at hnot_pre
        push Not at hnot_pre
        obtain ⟨a, b, hnot_r⟩ := hnot_pre
        have hab_ne : a ≠ b := fun h ↦ hnot_r (h ▸ .refl a)
        have hnadj : ¬ G.Adj a b := fun h ↦ hnot_r (SimpleGraph.Adj.reachable h)
        exact hstep hab_ne hnadj (isWagnerPlanar_addEdge_disconnected hWG hnot_r)

end WagnerEdgeSurgery

end SimpleGraph

