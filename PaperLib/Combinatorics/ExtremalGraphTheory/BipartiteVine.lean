module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.DisjointBridgeWalks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Order.Interval.Finset.Nat

/-!
# The Bipartite Vine Cycle-Extension Theorem

This module proves the bipartite cycle-parity bound (`Even c.length ∧ 4 ≤ c.length`) and the
bipartite vine cycle-extension theorem for `2`-vertex-connected bipartite graphs: given a simple
path `p : G.Walk u v` starting at `u ∈ A` with at least `s ≥ 3` neighbors on `p`, and ending at
`v` with either `v ∈ B` and at least `t ≥ 2` neighbors on `p` (where `t ≤ s - 1`) or `v ∈ A` and
at least `s` neighbors on `p`, the graph `G` either contains a cycle of length at least
`2 * (s + t - 1)` or contains a cycle supported inside `p` of length `2 * #(p.support.toFinset ∩ B)`
(spanning every `B`-vertex of `p`).

The proof splits into two geometric regimes according to the extremal chord indices `a` (largest
neighbor of `u` along `p`) and `b` (smallest neighbor of `v` along `p`):
1. When `b < a`, the endpoint chord ranges overlap, and shifted interval counting on `B`-indices
   either finds a direct spanning chord pair or produces a crossing chord cycle of length at least
   `2 * (s + t - 1)` (using `2 * s - 2 ≥ s + t - 1` when `v ∈ A`).
2. When `a ≤ b`, `SimpleGraph.IsVertexConnected.exists_disjoint_bridge_walks` supplies two
   vertex-disjoint bridge paths across `[a, b]`, which combine with left and right endpoint detour
   paths capturing all internal neighbors of `u` and `v` to form a cycle of length at least
   `2 * (s + t - 1)`.

## Main declarations

* `SimpleGraph.IsBipartiteWith.four_le_length_of_isCycle`: every cycle in a bipartite graph has
  even length at least `4`.
* `SimpleGraph.IsBipartiteWith.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath`: bipartite
  vine cycle-extension theorem for paths with high internal endpoint chord degrees
  (B. Jackson, *J. Combin. Theory Ser. B* 38 (1985), 118–131).
* `SimpleGraph.isVertexConnected_two_completeBipartiteGraph`: every complete bipartite graph
  `completeBipartiteGraph α β` with nontrivial parts `α` and `β` is `2`-vertex-connected.
* `SimpleGraph.exists_isCycle_completeBipartiteGraph_fin3_of_vine`: intended-domain witness and
  disjunct-sharpness verification on `completeBipartiteGraph (Fin 3) (Fin 3)` showing that all
  vine hypotheses hold for `(s, t) = (3, 2)` while `2 * (s + t - 1) = 8` exceeds the graph order,
  forcing the `B`-spanning second disjunct.

## References

* Rao Li, *The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs*,
  arXiv:2409.02593 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Internal path-list and segment helpers -/

section PathListHelpers

variable {V : Type*} (G : SimpleGraph V)

private def IsPathList (L : List V) : Prop :=
  L ≠ [] ∧ L.IsChain (fun x y ↦ G.Adj x y) ∧ L.Nodup

private lemma isChain_adj_reverse {L : List V} (h : L.IsChain (fun x y ↦ G.Adj x y)) :
    L.reverse.IsChain (fun x y ↦ G.Adj x y) :=
  List.isChain_reverse.mpr (h.imp fun _ _ hadj ↦ hadj.symm)

private lemma isPathList_reverse {L : List V} (h : IsPathList G L) :
    IsPathList G L.reverse :=
  ⟨by simp [h.1], isChain_adj_reverse G h.2.1, List.nodup_reverse.mpr h.2.2⟩

private lemma isChain_adj_of_walk :
    ∀ {u v : V} (p : G.Walk u v), p.support.IsChain (fun x y ↦ G.Adj x y)
  | _, _, .nil => by simp
  | _, _, .cons (v := w₀) hadj q => by
    have ih := isChain_adj_of_walk q
    cases hq : q.support with
    | nil => exact absurd hq (Walk.support_ne_nil q)
    | cons w ws =>
      have hw : w = w₀ := by simpa [hq] using q.head_support
      rw [Walk.support_cons, hq]
      exact List.IsChain.cons_cons (hw ▸ hadj) (hq ▸ ih)

private lemma walk_of_isChain :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain (fun x y ↦ G.Adj x y) →
      ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => ⟨.nil, rfl⟩
  | u :: v :: rest, _, hchain => by
    obtain ⟨q, hq⟩ := walk_of_isChain (v :: rest) (List.cons_ne_nil _ _) (List.IsChain.tail hchain)
    let q' : G.Walk v ((u :: v :: rest).getLast (List.cons_ne_nil _ _)) := q
    exact ⟨.cons (List.IsChain.rel hchain) q', by change u :: q.support = u :: v :: rest; rw [hq]⟩

private lemma exists_isCycle_of_chain_nodup {L : List V} (hL3 : 3 ≤ L.length)
    (hchain : L.IsChain (fun x y ↦ G.Adj x y)) (hnd : L.Nodup)
    (hclose : G.Adj (L.getLast (by intro h; simp [h] at hL3))
      (L.head (by intro h; simp [h] at hL3))) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = L.length ∧
      ∀ v, v ∈ c.support ↔ v ∈ L := by
  have hne : L ≠ [] := by intro h; simp [h] at hL3
  obtain ⟨p, hp⟩ := walk_of_isChain G L hne hchain
  have hp_nd : p.support.Nodup := by rw [hp]; exact hnd
  have hp_path : p.IsPath := Walk.IsPath.mk' hp_nd
  have hp_len : p.length + 1 = L.length := by
    have hls := p.length_support; rw [hp] at hls; omega
  let c : G.Walk (L.getLast hne) (L.getLast hne) := .cons hclose p
  have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hp_path, by simp [c]; omega⟩
  refine ⟨L.getLast hne, c, hc, by simp [c, hp_len], fun v ↦ ?_⟩
  simp only [c, Walk.support_cons, List.mem_cons, hp]
  exact ⟨fun h ↦ h.elim (fun hv ↦ hv ▸ List.getLast_mem hne) id, Or.inr⟩

private lemma isPathList_append_edge {L₁ L₂ : List V} (h₁ : IsPathList G L₁)
    (h₂ : IsPathList G L₂) (hadj : G.Adj (L₁.getLast h₁.1) (L₂.head h₂.1))
    (hdisj : ∀ v, v ∈ L₁ → v ∈ L₂ → False) :
    IsPathList G (L₁ ++ L₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 L₂, ?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨h₁.2.1, h₂.2.1, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast h₁.1, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head h₂.1, Option.mem_def, Option.some.injEq] at hy
    exact hx ▸ hy ▸ hadj
  · exact List.nodup_append.mpr ⟨h₁.2.2, h₂.2.2, fun x hx₁ y hx₂ hxy ↦ hdisj x hx₁ (hxy ▸ hx₂)⟩

private lemma append_tail_getLast {L₁ : List V} (h₁ : L₁ ≠ []) :
    ∀ (L₂ : List V) (h₂ : L₂ ≠ []), L₁.getLast h₁ = L₂.head h₂ →
      ∀ hne : L₁ ++ L₂.tail ≠ [], (L₁ ++ L₂.tail).getLast hne = L₂.getLast h₂
  | [], h₂, _, _ => absurd rfl h₂
  | [z], _, hglue, _ => by simpa using hglue
  | z :: z₂ :: rest₂, _, _, hne => by
    simp only [List.tail_cons]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil z₂ rest₂)]
    simp

private lemma isPathList_glue_endpoints {L₁ L₂ : List V} (h₁ : IsPathList G L₁)
    (h₂ : IsPathList G L₂) (hglue : L₁.getLast h₁.1 = L₂.head h₂.1)
    (hinter : ∀ v, v ∈ L₁ → v ∈ L₂ → v = L₂.head h₂.1) :
    ∃ h : IsPathList G (L₁ ++ L₂.tail),
      (L₁ ++ L₂.tail).head h.1 = L₁.head h₁.1 ∧
      (L₁ ++ L₂.tail).getLast h.1 = L₂.getLast h₂.1 := by
  have hpath : IsPathList G (L₁ ++ L₂.tail) := by
    cases hL₂ : L₂ with
    | nil => exact absurd hL₂ h₂.1
    | cons z rest =>
      cases rest with
      | nil => simpa [hL₂] using h₁
      | cons z₂ rest₂ =>
        have hadj_z : G.Adj z z₂ := List.IsChain.rel (hL₂ ▸ h₂.2.1)
        have h₂' : IsPathList G (z₂ :: rest₂) :=
          ⟨List.cons_ne_nil _ _, List.IsChain.tail (hL₂ ▸ h₂.2.1),
            (List.nodup_cons.mp (hL₂ ▸ h₂.2.2)).2⟩
        have hz_not : z ∉ z₂ :: rest₂ := (List.nodup_cons.mp (hL₂ ▸ h₂.2.2)).1
        have hhead : L₂.head h₂.1 = z := by simp [hL₂]
        simpa [hL₂] using isPathList_append_edge G h₁ h₂' (by rw [hglue, hhead]; exact hadj_z)
          (fun v hv₁ hv₂ ↦ hz_not ((hhead ▸ hinter v hv₁ (by simp [hL₂, hv₂])) ▸ hv₂))
  exact ⟨hpath, List.head_append_of_ne_nil h₁.1, append_tail_getLast h₁.1 L₂ h₂.1 hglue hpath.1⟩

private def segAux (w : ℕ → V) : ℕ → ℕ → List V
  | a, 0 => [w a]
  | a, d + 1 => w a :: segAux w (a + 1) d

private lemma segAux_ne_nil (w : ℕ → V) (a d : ℕ) : segAux w a d ≠ [] := by
  cases d <;> simp [segAux]

private lemma segAux_length (w : ℕ → V) : ∀ a d : ℕ, (segAux w a d).length = d + 1
  | _, 0 => rfl
  | a, d + 1 => by simp [segAux, segAux_length w (a + 1) d]

private lemma segAux_head (w : ℕ → V) (a d : ℕ) :
    (segAux w a d).head (segAux_ne_nil w a d) = w a := by cases d <;> rfl

private lemma segAux_getLast (w : ℕ → V) :
    ∀ a d : ℕ, (segAux w a d).getLast (segAux_ne_nil w a d) = w (a + d)
  | a, 0 => by simp [segAux]
  | a, d + 1 => by
    simp only [segAux, List.getLast_cons (segAux_ne_nil w (a + 1) d), segAux_getLast w (a + 1) d]
    congr 1; omega

private lemma mem_segAux_iff (w : ℕ → V) :
    ∀ (a d : ℕ) (v : V), v ∈ segAux w a d ↔ ∃ i, a ≤ i ∧ i ≤ a + d ∧ w i = v
  | a, 0, v => by
    simp only [segAux, List.mem_singleton, Nat.add_zero]
    exact ⟨fun h ↦ ⟨a, le_rfl, le_rfl, h.symm⟩, fun ⟨i, _, _, hv⟩ ↦ (show i = a by omega) ▸ hv.symm⟩
  | a, d + 1, v => by
    simp only [segAux, List.mem_cons, mem_segAux_iff w (a + 1) d v]
    refine ⟨fun h ↦ h.elim (fun hr ↦ ⟨a, le_rfl, by omega, hr.symm⟩)
      (fun ⟨i, h1, h2, hr⟩ ↦ ⟨i, by omega, by omega, hr⟩), fun ⟨i, h1, h2, hr⟩ ↦ ?_⟩
    by_cases hi : i = a <;> [exact Or.inl (hi ▸ hr.symm); exact Or.inr ⟨i, by omega, by omega, hr⟩]

private lemma segAux_isPathList (w : ℕ → V) :
    ∀ (a d : ℕ), (∀ i, a ≤ i → i < a + d → G.Adj (w i) (w (i + 1))) →
      (∀ i j, a ≤ i → i ≤ a + d → a ≤ j → j ≤ a + d → w i = w j → i = j) →
      IsPathList G (segAux w a d)
  | a, 0, _, _ => ⟨segAux_ne_nil w a 0, by simp [segAux], by simp [segAux]⟩
  | a, d + 1, hadj, hinj => by
    obtain ⟨hne', hchain', hnd'⟩ := segAux_isPathList w (a + 1) d
      (fun i _ _ ↦ hadj i (by omega) (by omega))
      (fun i j _ _ _ _ hij ↦ hinj i j (by omega) (by omega) (by omega) (by omega) hij)
    refine ⟨segAux_ne_nil w a (d + 1), ?_, ?_⟩
    · simp only [segAux]
      cases hsub : segAux w (a + 1) d with
      | nil => exact absurd hsub hne'
      | cons y ys =>
        have hy : y = w (a + 1) := by simpa [hsub] using segAux_head w (a + 1) d
        exact List.IsChain.cons_cons (hy ▸ hadj a le_rfl (by omega)) (hsub ▸ hchain')
    · simp only [segAux, List.nodup_cons, mem_segAux_iff]
      exact ⟨fun ⟨i, _, _, hi⟩ ↦ by
        have := hinj i a (by omega) (by omega) le_rfl (by omega) hi; omega, hnd'⟩

private def segFwd (w : ℕ → V) (a b : ℕ) : List V := segAux w a (b - a)

private def segBwd (w : ℕ → V) (a b : ℕ) : List V := (segFwd w a b).reverse

private lemma segFwd_ne_nil (w : ℕ → V) (a b : ℕ) : segFwd w a b ≠ [] := segAux_ne_nil w a (b - a)

private lemma segBwd_ne_nil (w : ℕ → V) (a b : ℕ) : segBwd w a b ≠ [] := by
  simp [segBwd, segFwd_ne_nil]

private lemma segFwd_length (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segFwd w a b).length = b + 1 - a := by rw [segFwd, segAux_length]; omega

private lemma segBwd_length (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segBwd w a b).length = b + 1 - a := by simp [segBwd, segFwd_length w hab]

private lemma segFwd_head (w : ℕ → V) (a b : ℕ) :
    (segFwd w a b).head (segFwd_ne_nil w a b) = w a := segAux_head w a (b - a)

private lemma segFwd_getLast (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segFwd w a b).getLast (segFwd_ne_nil w a b) = w b := by
  simp only [segFwd, segAux_getLast]; congr 1; omega

private lemma segBwd_head (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) :
    (segBwd w a b).head (segBwd_ne_nil w a b) = w b := by
  simp [segBwd, List.head_reverse, segFwd_getLast w hab]

private lemma segBwd_getLast (w : ℕ → V) (a b : ℕ) :
    (segBwd w a b).getLast (segBwd_ne_nil w a b) = w a := by
  simp [segBwd, List.getLast_reverse, segFwd_head]

private lemma mem_segFwd_iff (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) (v : V) :
    v ∈ segFwd w a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ w i = v := by
  rw [segFwd, mem_segAux_iff, show a + (b - a) = b by omega]

private lemma mem_segBwd_iff (w : ℕ → V) {a b : ℕ} (hab : a ≤ b) (v : V) :
    v ∈ segBwd w a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ w i = v := by
  rw [segBwd, List.mem_reverse, mem_segFwd_iff w hab]

private lemma segFwd_isPathList (w : ℕ → V) {a b ℓ : ℕ} (hab : a ≤ b) (hbℓ : b ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j) : IsPathList G (segFwd w a b) :=
  segAux_isPathList G w a (b - a) (fun i _ _ ↦ hadj i (by omega))
    (fun i j _ _ _ _ hij ↦ hinj i j (by omega) (by omega) hij)

private lemma segBwd_isPathList (w : ℕ → V) {a b ℓ : ℕ} (hab : a ≤ b) (hbℓ : b ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j) : IsPathList G (segBwd w a b) :=
  isPathList_reverse G (segFwd_isPathList G w hab hbℓ hadj hinj)

end PathListHelpers

/-! ### Cycle parity and bipartite support-cardinality helpers -/

section BipartiteHelpers

private lemma isBipartiteWith_getVert_mem_iff {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) :
    ∀ {u v : V} (p : G.Walk u v) (_ : u ∈ A ∨ u ∈ B) (k : ℕ), k ≤ p.length →
      (p.getVert k ∈ A ↔ (u ∈ A ↔ Even k)) ∧ (p.getVert k ∈ B ↔ (u ∈ B ↔ Even k))
  | _, _, .nil, _, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simp
  | _, _, .cons hadj _, _, 0, _ => by simp
  | _, _, .cons (v := w) hadj q, _, k + 1, hk => by
    have hk' : k ≤ q.length := Nat.le_of_succ_le_succ hk
    have hdisj := Set.disjoint_left.mp hbip.disjoint
    rcases hbip.mem_of_adj hadj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · obtain ⟨ihA, ihB⟩ := isBipartiteWith_getVert_mem_iff hbip q (Or.inr hwB) k hk'
      have hu_nB : ¬(_ ∈ B) := hdisj huA
      have hw_nA : w ∉ A := fun h ↦ hdisj h hwB
      simp only [Walk.getVert_cons_succ, ihA, ihB, huA, hu_nB, hw_nA, hwB, Nat.even_add_one]
      tauto
    · obtain ⟨ihA, ihB⟩ := isBipartiteWith_getVert_mem_iff hbip q (Or.inl hwA) k hk'
      have hu_nA : _ ∉ A := fun h ↦ hdisj h huB
      have hw_nB : w ∉ B := hdisj hwA
      simp only [Walk.getVert_cons_succ, ihA, ihB, hu_nA, huB, hwA, hw_nB, Nat.even_add_one]
      tauto

/-- Every simple cycle in a bipartite graph `G.IsBipartiteWith A B` has even length at least `4`. -/
theorem IsBipartiteWith.four_le_length_of_isCycle {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : Even c.length ∧ 4 ≤ c.length := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hu : u ∈ A ∨ u ∈ B := by
    cases c with
    | nil => simp at h3
    | cons hadj _ => exact (hbip.mem_of_adj hadj).imp And.left And.left
  have hpar := isBipartiteWith_getVert_mem_iff hbip c hu c.length le_rfl
  rw [Walk.getVert_length] at hpar
  have heven : Even c.length := by
    rcases hu with huA | huB
    · exact (hpar.1.mp huA).mp huA
    · exact (hpar.2.mp huB).mp huB
  refine ⟨heven, ?_⟩
  rcases heven with ⟨m, hm⟩; omega

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}

private lemma mem_left_iff_not_mem_right (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (v : V) :
    v ∈ A ↔ v ∉ B :=
  ⟨fun hvA hvB ↦ Set.disjoint_left.mp hbip.disjoint hvA hvB,
    fun hvB ↦ (hcov v).resolve_right hvB⟩

private lemma adj_mem_other {u v : V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hadj : G.Adj u v) : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  simpa using hbip.mem_of_adj hadj

private lemma isChain_getElem_mem_iff {L : List V}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hchain : L.IsChain (fun x y ↦ G.Adj x y)) (hne : L ≠ []) :
    ∀ (k : ℕ) (hk : k < L.length),
      (L[k] ∈ A ↔ (L.head hne ∈ A ↔ Even k)) := by
  intro k
  induction k with
  | zero => intro _; simp [List.head_eq_getElem_zero]
  | succ k ih =>
    intro hk
    have hadj : G.Adj L[k] L[k + 1] := List.IsChain.getElem hchain k hk
    have ihk := ih (Nat.lt_of_succ_lt hk)
    have hiffA := mem_left_iff_not_mem_right hcov hbip L[k]
    have hiffA1 := mem_left_iff_not_mem_right hcov hbip L[k + 1]
    rcases adj_mem_other hbip hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk1nA : L[k + 1] ∉ A := fun hA ↦ (hiffA1.mp hA) h2
      have hhead : L.head hne ∈ A ↔ Even k := ihk.mp h1
      rw [Nat.even_add_one]; tauto
    · have hknA : L[k] ∉ A := fun hA ↦ (hiffA.mp hA) h1
      rw [Nat.even_add_one]; tauto

private lemma card_cons_toFinset_inter [DecidableEq V] {u : V} {L : List V} (hu : u ∉ L)
    (P : Finset V) :
    #((u :: L).toFinset ∩ P) = #(L.toFinset ∩ P) + (if u ∈ P then 1 else 0) := by
  by_cases hP : u ∈ P
  · have h1 : (u :: L).toFinset ∩ P = insert u (L.toFinset ∩ P) := by
      ext x; simp only [List.toFinset_cons, mem_inter, mem_insert]; grind
    have hnot : u ∉ L.toFinset ∩ P := fun hm ↦ hu (List.mem_toFinset.mp (mem_inter.mp hm).1)
    rw [h1, card_insert_of_notMem hnot]
    simp [hP]
  · have h1 : (u :: L).toFinset ∩ P = L.toFinset ∩ P := by
      ext x; simp only [List.toFinset_cons, mem_inter, mem_insert]; grind
    rw [h1]
    simp [hP]

private lemma pathList_card_parts [DecidableEq V]
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) :
    ∀ {L : List V} (hL : IsPathList G L),
      (L.head hL.1 ∈ A ∧ L.getLast hL.1 ∈ A →
        L.length = 2 * #(L.toFinset ∩ B) + 1 ∧ #(L.toFinset ∩ A) = #(L.toFinset ∩ B) + 1) ∧
      (L.head hL.1 ∈ A ∧ L.getLast hL.1 ∈ B →
        L.length = 2 * #(L.toFinset ∩ B) ∧ #(L.toFinset ∩ A) = #(L.toFinset ∩ B)) ∧
      (L.head hL.1 ∈ B ∧ L.getLast hL.1 ∈ A →
        L.length = 2 * #(L.toFinset ∩ B) ∧ #(L.toFinset ∩ A) = #(L.toFinset ∩ B)) ∧
      (L.head hL.1 ∈ B ∧ L.getLast hL.1 ∈ B →
        L.length + 1 = 2 * #(L.toFinset ∩ B) ∧ #(L.toFinset ∩ B) = #(L.toFinset ∩ A) + 1)
  | [], hL => absurd rfl hL.1
  | [u], _ => by
    have hcA := card_cons_toFinset_inter (List.not_mem_nil) A (u := u)
    have hcB := card_cons_toFinset_inter (List.not_mem_nil) B (u := u)
    simp only [List.toFinset_nil, empty_inter, card_empty, zero_add] at hcA hcB
    have hiff := mem_left_iff_not_mem_right hcov hbip u
    rcases hcov u with huA | huB
    · have huB : u ∉ B := hiff.mp huA
      simp only [huA, huB, ↓reduceIte] at hcA hcB
      exact ⟨fun _ ↦ ⟨by simp only [List.length_singleton]; omega, by omega⟩,
        fun h ↦ absurd h.2 huB, fun h ↦ absurd h.1 huB, fun h ↦ absurd h.1 huB⟩
    · have huA : u ∉ A := fun h ↦ hiff.mp h huB
      simp only [huA, huB, ↓reduceIte] at hcA hcB
      exact ⟨fun h ↦ absurd h.1 huA, fun h ↦ absurd h.1 huA,
        fun h ↦ absurd h.2 huA, fun _ ↦ ⟨by simp only [List.length_singleton]; omega, by omega⟩⟩
  | u :: v :: rest, hL => by
    have hadj : G.Adj u v := List.IsChain.rel hL.2.1
    have hu_not : u ∉ v :: rest := (List.nodup_cons.mp hL.2.2).1
    have hcA := card_cons_toFinset_inter hu_not A
    have hcB := card_cons_toFinset_inter hu_not B
    have hrest : IsPathList G (v :: rest) :=
      ⟨List.cons_ne_nil _ _, List.IsChain.tail hL.2.1, (List.nodup_cons.mp hL.2.2).2⟩
    obtain ⟨ihAA, ihAB, ihBA, ihBB⟩ := pathList_card_parts hcov hbip hrest
    have hiffu := mem_left_iff_not_mem_right hcov hbip u
    rcases adj_mem_other hbip hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have huB : u ∉ B := hiffu.mp huA
      simp only [huA, huB, ↓reduceIte] at hcA hcB
      refine ⟨fun ⟨_, hl⟩ ↦ ?_, fun ⟨_, hl⟩ ↦ ?_,
        fun ⟨h1, _⟩ ↦ absurd h1 huB, fun ⟨h1, _⟩ ↦ absurd h1 huB⟩
      · obtain ⟨e1, e2⟩ := ihBA ⟨hvB, by simpa using hl⟩
        simp only [List.length_cons] at e1 ⊢; omega
      · obtain ⟨e1, e2⟩ := ihBB ⟨hvB, by simpa using hl⟩
        simp only [List.length_cons] at e1 ⊢; omega
    · have huA : u ∉ A := fun h ↦ hiffu.mp h huB
      simp only [huA, huB, ↓reduceIte] at hcA hcB
      refine ⟨fun ⟨h1, _⟩ ↦ absurd h1 huA, fun ⟨h1, _⟩ ↦ absurd h1 huA,
        fun ⟨_, hl⟩ ↦ ?_, fun ⟨_, hl⟩ ↦ ?_⟩
      · obtain ⟨e1, e2⟩ := ihAA ⟨hvA, by simpa using hl⟩
        simp only [List.length_cons] at e1 ⊢; omega
      · obtain ⟨e1, e2⟩ := ihAB ⟨hvA, by simpa using hl⟩
        simp only [List.length_cons] at e1 ⊢; omega

end BipartiteHelpers

/-! ### Shifted interval counting for overlapping chord ranges -/

section ShiftedIntervalCounting

private lemma overlap_ab_bound {I J : Finset ℕ} {m s t : ℕ}
    (hIm : I ⊆ range m) (hJm : J ⊆ range m) (hIs : s ≤ #I) (hJt : t ≤ #J)
    (hov : ∃ j ∈ J, ∃ i ∈ I, j ≤ i) :
    (∃ i ∈ I, i ∈ J) ∨ (∃ j ∈ J, ∃ i ∈ I, j < i ∧ s + t - 1 ≤ m - (i - j)) := by
  by_cases hcap : ∃ i ∈ I, i ∈ J
  · exact Or.inl hcap
  · right
    push Not at hcap
    let P := (J ×ˢ I).filter (fun p ↦ p.1 ≤ p.2)
    have hPne : P.Nonempty := by
      obtain ⟨j, hj, i, hi, hji⟩ := hov
      exact ⟨(j, i), by simp [P, hj, hi, hji]⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmin⟩ := P.exists_min_image (fun p ↦ p.2 - p.1) hPne
    simp only [P, mem_filter, mem_product] at hmem
    obtain ⟨⟨hj₀, hi₀⟩, hle⟩ := hmem
    have hlt : j₀ < i₀ := Nat.lt_of_le_of_ne hle (fun heq ↦ hcap i₀ hi₀ (heq ▸ hj₀))
    refine ⟨j₀, hj₀, i₀, hi₀, hlt, ?_⟩
    let gap := Ico (j₀ + 1) i₀
    have hgap_sub : gap ⊆ range m := fun x hx ↦ by
      rw [mem_Ico] at hx; rw [mem_range]; have := mem_range.mp (hIm hi₀); omega
    have hdisj_IJ : Disjoint I J := Finset.disjoint_left.mpr (fun x hxI hxJ ↦ hcap x hxI hxJ)
    have hdisj_Ig : Disjoint I gap := Finset.disjoint_left.mpr fun x hxI hxg ↦ by
      rw [mem_Ico] at hxg
      have hmin_x := hmin (j₀, x) (by simp [P, hj₀, hxI]; omega)
      simp only at hmin_x; omega
    have hdisj_Jg : Disjoint J gap := Finset.disjoint_left.mpr fun x hxJ hxg ↦ by
      rw [mem_Ico] at hxg
      have hmin_x := hmin (x, i₀) (by simp [P, hxJ, hi₀]; omega)
      simp only at hmin_x; omega
    have hcard_u : #(I ∪ J ∪ gap) ≤ m := by
      simpa using card_le_card (union_subset (union_subset hIm hJm) hgap_sub)
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_Ig, hdisj_Jg⟩),
      card_union_of_disjoint hdisj_IJ, Nat.card_Ico] at hcard_u
    omega

private lemma overlap_aa_bound {I J : Finset ℕ} {m s : ℕ}
    (hIm : I ⊆ range m) (hJm : J ⊆ range m) (hIs : s ≤ #I) (hJs : s ≤ #J)
    (hov : ∃ j ∈ J, ∃ i ∈ I, j < i) :
    (∃ j ∈ J, j + 1 ∈ I) ∨ (∃ j ∈ J, ∃ i ∈ I, j + 2 ≤ i ∧ 2 * s - 2 ≤ m + 1 - (i - j)) := by
  by_cases hstep : ∃ j ∈ J, j + 1 ∈ I
  · exact Or.inl hstep
  · right
    push Not at hstep
    let P := (J ×ˢ I).filter (fun p ↦ p.1 < p.2)
    have hPne : P.Nonempty := by
      obtain ⟨j, hj, i, hi, hji⟩ := hov
      exact ⟨(j, i), by simp [P, hj, hi, hji]⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmin⟩ := P.exists_min_image (fun p ↦ p.2 - p.1) hPne
    simp only [P, mem_filter, mem_product] at hmem
    obtain ⟨⟨hj₀, hi₀⟩, hlt⟩ := hmem
    have hd2 : j₀ + 2 ≤ i₀ := by
      by_contra hlt2
      exact hstep j₀ hj₀ ((show i₀ = j₀ + 1 by omega) ▸ hi₀)
    refine ⟨j₀, hj₀, i₀, hi₀, hd2, ?_⟩
    have hJne : J.Nonempty := ⟨j₀, hj₀⟩
    have hIne : I.Nonempty := ⟨i₀, hi₀⟩
    let jmin := J.min' hJne
    let imax := I.max' hIne
    have hjmin_mem : jmin ∈ J := min'_mem J hJne
    have himax_mem : imax ∈ I := max'_mem I hIne
    have hjmin_le : jmin ≤ j₀ := min'_le J j₀ hj₀
    have himax_ge : i₀ ≤ imax := le_max' I i₀ hi₀
    have himax_lt_m : imax < m := mem_range.mp (hIm himax_mem)
    let Aset := I.filter (· ≤ jmin)
    let Igt := I.filter (jmin < ·)
    let Bset := Igt.image (fun i ↦ i - (i₀ - j₀ - 1))
    let Cset := J.erase jmin
    let Dset := Ico (imax - (i₀ - j₀) + 2) imax
    have hI_split : #Aset + #Igt = #I := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Aset, Igt, mem_filter] at hx1 hx2; omega)]
      congr 1; ext x; simp only [Aset, Igt, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hxI ↦ (le_or_gt x jmin).imp (fun h ↦ ⟨hxI, h⟩) (fun h ↦ ⟨hxI, h⟩)⟩
    have hB_card : #Bset = #Igt := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      rw [mem_coe] at hx hy
      obtain ⟨hxI, hxj⟩ := mem_filter.mp hx
      obtain ⟨hyI, hyj⟩ := mem_filter.mp hy
      have hx_d : i₀ - j₀ ≤ x - jmin := hmin (jmin, x) (by simp [P, hjmin_mem, hxI, hxj])
      have hy_d : i₀ - j₀ ≤ y - jmin := hmin (jmin, y) (by simp [P, hjmin_mem, hyI, hyj])
      dsimp only at hxy; omega
    have hA_range : ∀ x ∈ Aset, x ≤ jmin := fun x hx ↦ (mem_filter.mp hx).2
    have hB_range : ∀ x ∈ Bset, jmin + 1 ≤ x ∧ x ≤ imax - (i₀ - j₀) + 1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hiI, hij⟩ := mem_filter.mp hi
      have hi_d : i₀ - j₀ ≤ i - jmin := hmin (jmin, i) (by simp [P, hjmin_mem, hiI, hij])
      have hi_max : i ≤ imax := le_max' I i hiI
      omega
    have hC_gt : ∀ x ∈ Cset, jmin + 1 ≤ x := fun x hx ↦ by
      obtain ⟨hne, hxJ⟩ := mem_erase.mp hx; have := min'_le J x hxJ; omega
    have hBC_disj : Disjoint Bset Cset := Finset.disjoint_left.mpr fun x hxB hxC ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hxB
      obtain ⟨hiI, hij⟩ := mem_filter.mp hi
      have hxJ : i - (i₀ - j₀ - 1) ∈ J := (mem_erase.mp hxC).2
      have hi_d : i₀ - j₀ ≤ i - jmin := hmin (jmin, i) (by simp [P, hjmin_mem, hiI, hij])
      have hmin_c := hmin (i - (i₀ - j₀ - 1), i) (by simp [P, hxJ, hiI]; omega)
      simp only at hmin_c; omega
    have hCD_disj : Disjoint Cset Dset := Finset.disjoint_left.mpr fun x hxC hxD ↦ by
      have hxJ : x ∈ J := (mem_erase.mp hxC).2
      rw [mem_Ico] at hxD
      have hmin_c := hmin (x, imax) (by simp [P, hxJ, himax_mem, hxD.2])
      simp only at hmin_c; omega
    have himax_d : jmin + (i₀ - j₀) ≤ imax := by
      have := hmin (jmin, imax) (by simp [P, hjmin_mem, himax_mem]; omega)
      simp only at this; omega
    have hAB_disj : Disjoint Aset Bset := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      have := hA_range x hxA; have := hB_range x hxB; omega
    have hAC_disj : Disjoint Aset Cset := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
      have := hA_range x hxA; have := hC_gt x hxC; omega
    have hAD_disj : Disjoint Aset Dset := Finset.disjoint_left.mpr fun x hxA hxD ↦ by
      have := hA_range x hxA; rw [mem_Ico] at hxD; omega
    have hBD_disj : Disjoint Bset Dset := Finset.disjoint_left.mpr fun x hxB hxD ↦ by
      have := hB_range x hxB; rw [mem_Ico] at hxD; omega
    have hsub : Aset ∪ Bset ∪ Cset ∪ Dset ⊆ range m := by
      intro x hx; simp only [mem_union, mem_range] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact mem_range.mp (hIm (mem_filter.mp hx).1)
      · have := hB_range x hx; omega
      · exact mem_range.mp (hJm (mem_erase.mp hx).2)
      · rw [mem_Ico] at hx; omega
    have hcard_u : #(Aset ∪ Bset ∪ Cset ∪ Dset) ≤ m := by simpa using card_le_card hsub
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hAD_disj, hBD_disj⟩, hCD_disj⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC_disj, hBC_disj⟩),
      card_union_of_disjoint hAB_disj, hB_card, hI_split,
      card_erase_of_mem hjmin_mem, Nat.card_Ico] at hcard_u
    omega

end ShiftedIntervalCounting

/-! ### Detour paths and the bipartite vine theorem -/

section VineTheorem

private lemma left_detour_path {V : Type*} {G : SimpleGraph V}
    {w : ℕ → V} {ℓ p a : ℕ} (hp : p < a) (haℓ : a ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (hamax : ∀ i ≤ ℓ, G.Adj (w 0) (w i) → i ≤ a)
    (ha_adj : G.Adj (w 0) (w a)) :
    ∃ (L₁ : List V) (hL₁ : IsPathList G L₁),
      L₁.head hL₁.1 = w p ∧ L₁.getLast hL₁.1 = w a ∧
      (∀ v ∈ L₁, ∃ k ≤ a, w k = v) ∧
      (∀ i ≤ ℓ, G.Adj (w 0) (w i) → w i ∈ L₁) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    let L₁ := segFwd w 0 a
    have hL₁ : IsPathList G L₁ := segFwd_isPathList G w (by omega) haℓ hadj hinj
    refine ⟨L₁, hL₁, segFwd_head w 0 a, segFwd_getLast w (by omega), ?_, ?_⟩
    · intro v hv
      obtain ⟨k, _, hka, rfl⟩ := (mem_segFwd_iff w (by omega : 0 ≤ a) v).mp hv
      exact ⟨k, hka, rfl⟩
    · intro i hi hadji
      exact (mem_segFwd_iff w (by omega : 0 ≤ a) (w i)).mpr ⟨i, by omega, hamax i hi hadji, rfl⟩
  · let Nset := (Icc (p + 1) a).filter fun i ↦ G.Adj (w 0) (w i)
    have hNne : Nset.Nonempty := ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, ha_adj⟩⟩
    let i₁ := Nset.min' hNne
    have hi₁_mem : i₁ ∈ Nset := min'_mem Nset hNne
    simp only [Nset, mem_filter, mem_Icc] at hi₁_mem
    obtain ⟨⟨hi₁_gt, hi₁_le⟩, hi₁_adj⟩ := hi₁_mem
    have hB1 : IsPathList G (segBwd w 0 p) := segBwd_isPathList G w (by omega) (by omega) hadj hinj
    have hF2 : IsPathList G (segFwd w i₁ a) := segFwd_isPathList G w hi₁_le haℓ hadj hinj
    have hdisj : ∀ v, v ∈ segBwd w 0 p → v ∈ segFwd w i₁ a → False := by
      intro v hv1 hv2
      obtain ⟨k1, _, hk1, rfl⟩ := (mem_segBwd_iff w (by omega : 0 ≤ p) v).mp hv1
      obtain ⟨k2, hk2a, hk2b, hkw⟩ := (mem_segFwd_iff w hi₁_le (w k1)).mp hv2
      have := hinj k2 k1 (by omega) (by omega) hkw; omega
    let L₁ := segBwd w 0 p ++ segFwd w i₁ a
    have hL₁ : IsPathList G L₁ := isPathList_append_edge G hB1 hF2
      (by rw [segBwd_getLast, segFwd_head]; exact hi₁_adj) hdisj
    refine ⟨L₁, hL₁, ?_, ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hB1.1]; exact segBwd_head w (by omega)
    · rw [List.getLast_append_of_ne_nil _ hF2.1]; exact segFwd_getLast w hi₁_le
    · intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · obtain ⟨k, _, hk, rfl⟩ := (mem_segBwd_iff w (by omega : 0 ≤ p) v).mp hv1
        exact ⟨k, by omega, rfl⟩
      · obtain ⟨k, _, hk, rfl⟩ := (mem_segFwd_iff w hi₁_le v).mp hv2
        exact ⟨k, hk, rfl⟩
    · intro i hi hadji
      have hia : i ≤ a := hamax i hi hadji
      by_cases hip : i ≤ p
      · exact List.mem_append_left _
          ((mem_segBwd_iff w (by omega : 0 ≤ p) (w i)).mpr ⟨i, by omega, hip, rfl⟩)
      · have hi_ge : i₁ ≤ i := min'_le Nset i
          (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hia⟩, hadji⟩)
        exact List.mem_append_right _
          ((mem_segFwd_iff w hi₁_le (w i)).mpr ⟨i, hi_ge, hia, rfl⟩)

private lemma right_detour_path {V : Type*} {G : SimpleGraph V}
    {w : ℕ → V} {ℓ b q : ℕ} (hbq : b < q) (hqℓ : q ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (hbmin : ∀ j ≤ ℓ, G.Adj (w ℓ) (w j) → b ≤ j)
    (hb_adj : G.Adj (w ℓ) (w b)) :
    ∃ (R₁ : List V) (hR₁ : IsPathList G R₁),
      R₁.head hR₁.1 = w b ∧ R₁.getLast hR₁.1 = w q ∧
      (∀ v ∈ R₁, ∃ k, b ≤ k ∧ k ≤ ℓ ∧ w k = v) ∧
      (∀ j ≤ ℓ, G.Adj (w ℓ) (w j) → w j ∈ R₁) := by
  let w' : ℕ → V := fun i ↦ w (ℓ - i)
  obtain ⟨L', hL', hLh, hLl, hLsub, hLnbr⟩ :=
    left_detour_path (G := G) (w := w') (ℓ := ℓ) (p := ℓ - q) (a := ℓ - b)
      (by omega) (by omega)
      (fun i hi ↦ by
        have h1 : ℓ - (i + 1) < ℓ := by omega
        have h2 : ℓ - (i + 1) + 1 = ℓ - i := by omega
        exact (h2 ▸ hadj (ℓ - (i + 1)) h1).symm)
      (fun i j hi hj hij ↦ by
        have := hinj (ℓ - i) (ℓ - j) (by omega) (by omega) hij; omega)
      (fun i hi hadji ↦ by
        simp only [w', Nat.sub_zero] at hadji
        have := hbmin (ℓ - i) (by omega) hadji; omega)
      (by simp only [w', Nat.sub_zero, Nat.sub_sub_self (by omega : b ≤ ℓ)]; exact hb_adj)
  refine ⟨L'.reverse, isPathList_reverse G hL', ?_, ?_, ?_, ?_⟩
  · rw [List.head_reverse]; simpa [w', Nat.sub_sub_self (by omega : b ≤ ℓ)] using hLl
  · rw [List.getLast_reverse]; simpa [w', Nat.sub_sub_self hqℓ] using hLh
  · intro v hv
    obtain ⟨k, hka, rfl⟩ := hLsub v (List.mem_reverse.mp hv)
    exact ⟨ℓ - k, by omega, by omega, rfl⟩
  · intro j hj hadjj
    rw [List.mem_reverse]
    have hjw : w' (ℓ - j) = w j := by simp [w', Nat.sub_sub_self hj]
    exact hjw ▸ hLnbr (ℓ - j) (by omega) (by simpa [w', hjw] using hadjj)

private lemma card_adj_filter_le_inter {V : Type*} [DecidableEq V]
    {w : ℕ → V} {ℓ k : ℕ} {P : Finset V} {L : List V}
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    {S : Finset ℕ} (hS : S ⊆ range (ℓ + 1)) (hk : k ≤ #S)
    (hmemL : ∀ i ∈ S, w i ∈ L) (hmemP : ∀ i ∈ S, w i ∈ P) :
    k ≤ #(L.toFinset ∩ P) := by
  have hsub : S.image w ⊆ L.toFinset ∩ P := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (hmemL i hi), hmemP i hi⟩
  have hcard : #(S.image w) = #S := by
    apply card_image_of_injOn
    intro i hi j hj hij
    have hi' := mem_range.mp (hS hi)
    have hj' := mem_range.mp (hS hj)
    exact hinj i j (by omega) (by omega) hij
  exact hk.trans (hcard ▸ card_le_card hsub)

private lemma vine_case2_ab_arith {s t L1 M2 R1 M1 : ℕ} {swap pA qA : Bool}
    (hM1 : 2 ≤ M1) (hL1 : if pA then 2 * s ≤ L1 else 2 * s ≤ L1 + 1)
    (hR1 : if qA then 2 * t ≤ R1 + 1 else 2 * t ≤ R1)
    (h1 : swap = false → (pA = true → 3 ≤ M1) ∧ (if qA then 2 ≤ M2 else 3 ≤ M2))
    (h2 : swap = true → 2 ≤ M2 ∧ (pA = qA → 3 ≤ M1)) :
    2 * (s + t - 1) ≤ L1 + M2 + R1 + M1 - 4 := by
  cases swap <;> cases pA <;> cases qA <;> simp_all <;> omega

private lemma vine_case2_aa_arith {s t L1 M2 R1 M1 : ℕ} {swap pA qA : Bool}
    (hts : t ≤ s - 1) (hM1 : 2 ≤ M1) (hM2 : 1 ≤ M2)
    (hL1 : if pA then 2 * s ≤ L1 else 2 * s ≤ L1 + 1)
    (hR1 : if qA then 2 * s ≤ R1 else 2 * s ≤ R1 + 1)
    (h1 : swap = false → pA = false → 3 ≤ M1)
    (h2 : swap = true → pA = false → qA = false → 3 ≤ M1) :
    2 * (s + t - 1) ≤ L1 + M2 + R1 + M1 - 4 := by
  cases swap <;> cases pA <;> cases qA <;> simp_all <;> omega

private lemma vine_case2_cycle {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hconn : G.IsVertexConnected 2)
    {w : ℕ → V} {ℓ a b s t : ℕ} (hs3 : 3 ≤ s) (ht2 : 2 ≤ t) (hts : t ≤ s - 1)
    (ha0 : 0 < a) (hab : a ≤ b) (hbℓ : b < ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (hw0A : w 0 ∈ A) (hwaB : w a ∈ B)
    (hamax : ∀ i ≤ ℓ, G.Adj (w 0) (w i) → i ≤ a) (ha_adj : G.Adj (w 0) (w a))
    (hbmin : ∀ j ≤ ℓ, G.Adj (w ℓ) (w j) → b ≤ j) (hb_adj : G.Adj (w ℓ) (w b))
    {N0 Nℓ : Finset ℕ}
    (hN0_sub : N0 ⊆ range (ℓ + 1)) (hN0_adj : ∀ i ∈ N0, G.Adj (w 0) (w i)) (hdeg0 : s ≤ #N0)
    (hNℓ_sub : Nℓ ⊆ range (ℓ + 1)) (hNℓ_adj : ∀ j ∈ Nℓ, G.Adj (w ℓ) (w j))
    (hdegℓ : (w ℓ ∈ B ∧ w b ∈ A ∧ t ≤ #Nℓ) ∨ (w ℓ ∈ A ∧ w b ∈ B ∧ s ≤ #Nℓ)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 2 * (s + t - 1) ≤ c.length := by
  classical
  obtain ⟨p, hp, q, hq_gt, hq_le, e₁, e₂, he_pair, Q₁, Q₂, hQ₁_path, hQ₂_path,
    hQ₁_len, hQ₂_len, hdisjQ, hhitQ⟩ :=
    hconn.exists_disjoint_bridge_walks (fun i hi ↦ hadj i hi)
      (fun i hi j hj hij ↦ hinj i j hi hj hij) ha0 hab hbℓ
  let M₁ := Q₁.support
  let M₂ := Q₂.support
  have hdisjM : ∀ v, v ∈ M₁ → v ∈ M₂ → False := hdisjQ
  have hhitM : ∀ v k, k ≤ ℓ → (v ∈ M₁ ∨ v ∈ M₂) → w k = v →
      k = p ∨ k = q ∨ (a ≤ k ∧ k ≤ b) := hhitQ
  have hM₁ : IsPathList G M₁ :=
    ⟨Walk.support_ne_nil Q₁, isChain_adj_of_walk G Q₁, hQ₁_path.support_nodup⟩
  have hM₂ : IsPathList G M₂ :=
    ⟨Walk.support_ne_nil Q₂, isChain_adj_of_walk G Q₂, hQ₂_path.support_nodup⟩
  have hM₁_len : 2 ≤ M₁.length := by
    change 2 ≤ Q₁.support.length; have := Q₁.length_support; omega
  have hM₂_len : a < b → 2 ≤ M₂.length := fun hlt ↦ by
    change 2 ≤ Q₂.support.length; have := Q₂.length_support; have := hQ₂_len hlt; omega
  have hM₁_h : M₁.head hM₁.1 = w p := Q₁.head_support
  have hM₁_l : M₁.getLast hM₁.1 = w e₁ := Q₁.getLast_support
  have hM₂_h : M₂.head hM₂.1 = w a := Q₂.head_support
  have hM₂_l : M₂.getLast hM₂.1 = w e₂ := Q₂.getLast_support
  obtain ⟨L₁, hL₁, hL₁h, hL₁l, hL₁sub, hL₁nbr⟩ :=
    left_detour_path hp (by omega) hadj hinj hamax ha_adj
  obtain ⟨R₁, hR₁, hR₁h, hR₁l, hR₁sub, hR₁nbr⟩ :=
    right_detour_path hq_gt hq_le hadj hinj hbmin hb_adj
  let R_mid : List V := if e₁ = q then R₁ else R₁.reverse
  have hR_mid : IsPathList G R_mid := by
    by_cases h : e₁ = q <;> simp only [R_mid, h, ↓reduceIte]
    · exact hR₁
    · exact isPathList_reverse G hR₁
  have hRm_head : R_mid.head hR_mid.1 = w e₂ := by
    rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · have hne : e₁ ≠ q := by omega
      simp only [R_mid, hne, ↓reduceIte, List.head_reverse, hR₁l]
      exact congr_arg w he2.symm
    · simp only [R_mid, he1, ↓reduceIte, hR₁h]
      exact congr_arg w he2.symm
  have hRm_last : R_mid.getLast hR_mid.1 = w e₁ := by
    rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · have hne : e₁ ≠ q := by omega
      simp only [R_mid, hne, ↓reduceIte, List.getLast_reverse, hR₁h]
      exact congr_arg w he1.symm
    · simp only [R_mid, he1, ↓reduceIte, hR₁l]
  have hRm_mem : ∀ v, v ∈ R_mid ↔ v ∈ R₁ := fun v ↦ by by_cases h : e₁ = q <;> simp [R_mid, h]
  have hRm_len : R_mid.length = R₁.length := by by_cases h : e₁ = q <;> simp [R_mid, h]
  let P₁₂ := L₁ ++ M₂.tail
  have hL₁_M₂_inter : ∀ v, v ∈ L₁ → v ∈ M₂ → v = M₂.head hM₂.1 := by
    intro v hvL hvM
    obtain ⟨k, hka, rfl⟩ := hL₁sub v hvL
    rcases hhitM (w k) k (by omega) (Or.inr hvM) rfl with hkp | hkq | ⟨h1, _⟩
    · exact absurd hvM (hdisjM (w k) (hkp ▸ hM₁_h ▸ List.head_mem hM₁.1))
    · omega
    · exact (show k = a by omega) ▸ hM₂_h.symm
  obtain ⟨hP₁₂, hP₁₂_h0, hP₁₂_l0⟩ :=
    isPathList_glue_endpoints G hL₁ hM₂ (hL₁l.trans hM₂_h.symm) hL₁_M₂_inter
  have hP₁₂_head : P₁₂.head hP₁₂.1 = w p := hP₁₂_h0.trans hL₁h
  have hP₁₂_last : P₁₂.getLast hP₁₂.1 = w e₂ := hP₁₂_l0.trans hM₂_l
  let P₁₂₃ := P₁₂ ++ R_mid.tail
  have hP₁₂_Rm_inter : ∀ v, v ∈ P₁₂ → v ∈ R_mid → v = R_mid.head hR_mid.1 := by
    intro v hv12 hvR
    obtain ⟨k, hkb, hkℓ, rfl⟩ := hR₁sub v ((hRm_mem v).mp hvR)
    rcases (List.mem_append.mp hv12).imp id List.mem_of_mem_tail with hvL | hvM
    · obtain ⟨k', hk'a, hkw⟩ := hL₁sub (w k) hvL
      have hkk' : k' = k := hinj k' k (by omega) hkℓ hkw
      have hab_eq : a = b := by omega
      have hkb_eq : k = b := by omega
      have he₂_eq : e₂ = b := by
        by_contra hne
        have he₁_b : e₁ = b := by rcases he_pair with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        exact hdisjM (w b) (he₁_b ▸ hM₁_l ▸ List.getLast_mem hM₁.1)
          (hab_eq ▸ hM₂_h ▸ List.head_mem hM₂.1)
      rw [hRm_head, hkb_eq, he₂_eq]
    · rcases hhitM (w k) k hkℓ (Or.inr hvM) rfl with hkp | hkq | ⟨_, h2⟩
      · omega
      · rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · rw [hRm_head, he2, hkq]
        · exact absurd hvM (hdisjM (w k) (hkq ▸ he1 ▸ hM₁_l ▸ List.getLast_mem hM₁.1))
      · have hkb_eq : k = b := by omega
        rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact absurd hvM (hdisjM (w k) (hkb_eq ▸ he1 ▸ hM₁_l ▸ List.getLast_mem hM₁.1))
        · rw [hRm_head, he2, hkb_eq]
  obtain ⟨hP₁₂₃, hP₁₂₃_h0, hP₁₂₃_l0⟩ :=
    isPathList_glue_endpoints G hP₁₂ hR_mid (hP₁₂_last.trans hRm_head.symm) hP₁₂_Rm_inter
  have hP₁₂₃_head : P₁₂₃.head hP₁₂₃.1 = w p := hP₁₂₃_h0.trans hP₁₂_head
  have hP₁₂₃_last : P₁₂₃.getLast hP₁₂₃.1 = w e₁ := hP₁₂₃_l0.trans hRm_last
  cases hM₁_form : M₁ with
  | nil => exact absurd hM₁_form hM₁.1
  | cons u₀ mrest =>
    cases hmr : mrest with
    | nil => simp [hM₁_form, hmr] at hM₁_len
    | cons u₁ mrest₂ =>
      have hu₀_eq : u₀ = w p := by simpa [hM₁_form] using hM₁_h
      have hadj_u₀₁ : G.Adj u₀ u₁ := List.IsChain.rel (hmr ▸ hM₁_form ▸ hM₁.2.1)
      have hu₀_not : u₀ ∉ u₁ :: mrest₂ := (List.nodup_cons.mp (hmr ▸ hM₁_form ▸ hM₁.2.2)).1
      have hM₁_tail : IsPathList G (u₁ :: mrest₂) :=
        ⟨List.cons_ne_nil _ _, List.IsChain.tail (hmr ▸ hM₁_form ▸ hM₁.2.1),
          (List.nodup_cons.mp (hmr ▸ hM₁_form ▸ hM₁.2.2)).2⟩
      let M_close := (u₁ :: mrest₂).reverse
      have hMc : IsPathList G M_close := isPathList_reverse G hM₁_tail
      have hMc_head : M_close.head hMc.1 = w e₁ := by
        rw [List.head_reverse]; simpa [hM₁_form, hmr] using hM₁_l
      have hMc_last : M_close.getLast hMc.1 = u₁ := by simp [M_close]
      have hP₁₂₃_Mc_inter : ∀ v, v ∈ P₁₂₃ → v ∈ M_close → v = M_close.head hMc.1 := by
        intro v hv123 hvMc
        have hv_in_tail : v ∈ u₁ :: mrest₂ := List.mem_reverse.mp hvMc
        have hv_ne_wp : v ≠ w p := fun heq ↦ hu₀_not (hu₀_eq.symm ▸ heq ▸ hv_in_tail)
        have hv_in_M₁ : v ∈ M₁ := by simp [hM₁_form, hmr, hv_in_tail]
        rcases (List.mem_append.mp hv123).imp id List.mem_of_mem_tail with hv12 | hvRm
        · rcases (List.mem_append.mp hv12).imp id List.mem_of_mem_tail with hvL | hvM₂
          · obtain ⟨k, hka, rfl⟩ := hL₁sub v hvL
            rcases hhitM (w k) k (by omega) (Or.inl hv_in_M₁) rfl with hkp | hkq | ⟨h1, _⟩
            · exact absurd (congr_arg w hkp) hv_ne_wp
            · omega
            · have hka_eq : k = a := by omega
              exact absurd (hka_eq ▸ hM₂_h ▸ List.head_mem hM₂.1) (hdisjM (w k) hv_in_M₁)
          · exact absurd hvM₂ (hdisjM v hv_in_M₁)
        · obtain ⟨k, hkb, hkℓ, rfl⟩ := hR₁sub v ((hRm_mem v).mp hvRm)
          rcases hhitM (w k) k hkℓ (Or.inl hv_in_M₁) rfl with hkp | hkq | ⟨_, h2⟩
          · omega
          · rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
            · exact absurd (hkq ▸ he2 ▸ hM₂_l ▸ List.getLast_mem hM₂.1) (hdisjM (w k) hv_in_M₁)
            · rw [hMc_head, he1, hkq]
          · have hkb_eq : k = b := by omega
            rcases he_pair with ⟨he1, he2⟩ | ⟨he1, he2⟩
            · rw [hMc_head, he1, hkb_eq]
            · exact absurd (hkb_eq ▸ he2 ▸ hM₂_l ▸ List.getLast_mem hM₂.1) (hdisjM (w k) hv_in_M₁)
      let Lc := P₁₂₃ ++ M_close.tail
      obtain ⟨hLc, hLc_h0, hLc_l0⟩ :=
        isPathList_glue_endpoints G hP₁₂₃ hMc (hP₁₂₃_last.trans hMc_head.symm) hP₁₂₃_Mc_inter
      have hLc_head : Lc.head hLc.1 = w p := hLc_h0.trans hP₁₂₃_head
      have hLc_last : Lc.getLast hLc.1 = u₁ := hLc_l0.trans hMc_last
      have hLc_len : Lc.length = L₁.length + M₂.length + R₁.length + M₁.length - 4 := by
        have hM₂_pos : 1 ≤ M₂.length := List.length_pos_iff.mpr hM₂.1
        have hRm_pos : 2 ≤ R_mid.length := by
          rw [hRm_len]
          have h1 : w b ∈ R₁ := hR₁h ▸ List.head_mem hR₁.1
          have h2 : w q ∈ R₁ := hR₁l ▸ List.getLast_mem hR₁.1
          have hne_bq : w b ≠ w q := fun heq ↦ by have := hinj b q (by omega) hq_le heq; omega
          cases hR : R₁ with
          | nil => exact absurd hR hR₁.1
          | cons x xs =>
            cases xs with
            | nil => rw [hR] at h1 h2; simp at h1 h2; exact absurd (h1.trans h2.symm) hne_bq
            | cons y ys => simp
        have hMc_len : M_close.length = M₁.length - 1 := by simp [M_close, hM₁_form, hmr]
        simp only [Lc, P₁₂₃, P₁₂, List.length_append, List.length_tail, hRm_len, hMc_len]
        have hL₁_pos : 1 ≤ L₁.length := List.length_pos_iff.mpr hL₁.1
        omega
      have hsL₁ : s ≤ #(L₁.toFinset ∩ B) :=
        card_adj_filter_le_inter hinj hN0_sub hdeg0
          (fun i hi ↦ hL₁nbr i (by have := mem_range.mp (hN0_sub hi); omega) (hN0_adj i hi))
          (fun i hi ↦ by
            rcases adj_mem_other hbip (hN0_adj i hi) with ⟨_, hB⟩ | ⟨hB, _⟩
            · exact hB
            · exact absurd hB ((mem_left_iff_not_mem_right hcov hbip (w 0)).mp hw0A))
      have hL₁_parts := pathList_card_parts hcov hbip hL₁
      have hM₁_parts := pathList_card_parts hcov hbip hM₁
      have hM₂_parts := pathList_card_parts hcov hbip hM₂
      have hR₁_parts := pathList_card_parts hcov hbip hR₁
      rw [hL₁h, hL₁l] at hL₁_parts
      rw [hM₁_h, hM₁_l] at hM₁_parts
      rw [hM₂_h, hM₂_l] at hM₂_parts
      rw [hR₁h, hR₁l] at hR₁_parts
      have hL₁_bnd : (w p ∈ A → 2 * s ≤ L₁.length) ∧ (w p ∈ B → 2 * s ≤ L₁.length + 1) :=
        ⟨fun hpA ↦ by have := (hL₁_parts.2.1 ⟨hpA, hwaB⟩).1; omega,
          fun hpB ↦ by have := (hL₁_parts.2.2.2 ⟨hpB, hwaB⟩).1; omega⟩
      have hM₁_same : (w p ∈ A ∧ w e₁ ∈ A) ∨ (w p ∈ B ∧ w e₁ ∈ B) → 3 ≤ M₁.length := by
        rintro (hAA | hBB)
        · have := (hM₁_parts.1 hAA).1; omega
        · have := (hM₁_parts.2.2.2 hBB).1; omega
      have hM₂_pos : 1 ≤ M₂.length := List.length_pos_iff.mpr hM₂.1
      have hM₂_diff : w e₂ ∈ A → 2 ≤ M₂.length := fun he₂A ↦ by
        have := (hM₂_parts.2.2.1 ⟨hwaB, he₂A⟩).1; omega
      have hM₂_same : a < b → w e₂ ∈ B → 3 ≤ M₂.length := fun hab_lt he₂B ↦ by
        have := hM₂_len hab_lt; have := (hM₂_parts.2.2.2 ⟨hwaB, he₂B⟩).1; omega
      have hp_iff := mem_left_iff_not_mem_right hcov hbip (w p)
      have hq_iff := mem_left_iff_not_mem_right hcov hbip (w q)
      let pA : Bool := decide (w p ∈ A)
      let qA : Bool := decide (w q ∈ A)
      let swap : Bool := decide (e₁ = q)
      have hL₁_if : if pA then 2 * s ≤ L₁.length else 2 * s ≤ L₁.length + 1 := by
        by_cases hpA : w p ∈ A <;>
          simp only [pA, hpA, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        · exact hL₁_bnd.1 hpA
        · exact hL₁_bnd.2 (hp_iff.not_left.mp hpA)
      have htotal : 2 * (s + t - 1) ≤ Lc.length := by
        rw [hLc_len]
        rcases hdegℓ with ⟨hwℓB, hwbA, hdegt⟩ | ⟨hwℓA, hwbB, hdegs⟩
        · have hab_lt : a < b := Nat.lt_of_le_of_ne hab fun heq ↦
            ((mem_left_iff_not_mem_right hcov hbip (w b)).mp hwbA) (heq ▸ hwaB)
          have htR₁ : t ≤ #(R₁.toFinset ∩ A) :=
            card_adj_filter_le_inter hinj hNℓ_sub hdegt
              (fun j hj ↦ hR₁nbr j (by have := mem_range.mp (hNℓ_sub hj); omega) (hNℓ_adj j hj))
              (fun j hj ↦ by
                rcases adj_mem_other hbip (hNℓ_adj j hj) with ⟨hA, _⟩ | ⟨_, hA⟩
                · exact absurd hwℓB ((mem_left_iff_not_mem_right hcov hbip (w ℓ)).mp hA)
                · exact hA)
          have hR₁_if : if qA then 2 * t ≤ R₁.length + 1 else 2 * t ≤ R₁.length := by
            by_cases hqA : w q ∈ A <;>
              simp only [qA, hqA, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨e1, e2⟩ := hR₁_parts.1 ⟨hwbA, hqA⟩; omega
            · obtain ⟨e1, e2⟩ := hR₁_parts.2.1 ⟨hwbA, hq_iff.not_left.mp hqA⟩; omega
          refine vine_case2_ab_arith (swap := swap) hM₁_len hL₁_if hR₁_if
            (fun hsw ↦ ?_) (fun hsw ↦ ?_)
          · have hneq : e₁ ≠ q := by simpa [swap] using hsw
            obtain ⟨he1, he2⟩ := he_pair.resolve_right fun h ↦ hneq h.1
            refine ⟨fun hpA ↦ hM₁_same (Or.inl ⟨by simpa [pA] using hpA, he1.symm ▸ hwbA⟩), ?_⟩
            by_cases hqA : w q ∈ A <;>
              simp only [qA, hqA, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            · exact hM₂_diff (he2.symm ▸ hqA)
            · exact hM₂_same hab_lt (he2.symm ▸ hq_iff.not_left.mp hqA)
          · have he1 : e₁ = q := by simpa [swap] using hsw
            have he2 : e₂ = b := (he_pair.resolve_left fun h ↦ by omega).2
            refine ⟨hM₂_diff (he2.symm ▸ hwbA), fun hpq ↦ ?_⟩
            by_cases hqA : w q ∈ A
            · have hpA : w p ∈ A := by simpa [pA, qA, hqA] using hpq
              exact hM₁_same (Or.inl ⟨hpA, he1.symm ▸ hqA⟩)
            · have hpB : w p ∈ B := hp_iff.not_left.mp (by simpa [pA, qA, hqA] using hpq)
              exact hM₁_same (Or.inr ⟨hpB, he1.symm ▸ hq_iff.not_left.mp hqA⟩)
        · have hsR₁ : s ≤ #(R₁.toFinset ∩ B) :=
            card_adj_filter_le_inter hinj hNℓ_sub hdegs
              (fun j hj ↦ hR₁nbr j (by have := mem_range.mp (hNℓ_sub hj); omega) (hNℓ_adj j hj))
              (fun j hj ↦ by
                rcases adj_mem_other hbip (hNℓ_adj j hj) with ⟨_, hB⟩ | ⟨hB, _⟩
                · exact hB
                · exact absurd hB ((mem_left_iff_not_mem_right hcov hbip (w ℓ)).mp hwℓA))
          have hR₁_if : if qA then 2 * s ≤ R₁.length else 2 * s ≤ R₁.length + 1 := by
            by_cases hqA : w q ∈ A <;>
              simp only [qA, hqA, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            · obtain ⟨e1, _⟩ := hR₁_parts.2.2.1 ⟨hwbB, hqA⟩; omega
            · obtain ⟨e1, _⟩ := hR₁_parts.2.2.2 ⟨hwbB, hq_iff.not_left.mp hqA⟩; omega
          refine vine_case2_aa_arith (swap := swap) hts hM₁_len hM₂_pos hL₁_if hR₁_if
            (fun hsw hpA ↦ ?_) (fun hsw hpA hqA ↦ ?_)
          · have hneq : e₁ ≠ q := by simpa [swap] using hsw
            have he1 : e₁ = b := (he_pair.resolve_right fun h ↦ hneq h.1).1
            exact hM₁_same (Or.inr ⟨hp_iff.not_left.mp (by simpa [pA] using hpA), he1.symm ▸ hwbB⟩)
          · have he1 : e₁ = q := by simpa [swap] using hsw
            exact hM₁_same (Or.inr ⟨hp_iff.not_left.mp (by simpa [pA] using hpA),
              he1.symm ▸ hq_iff.not_left.mp (by simpa [qA] using hqA)⟩)
      obtain ⟨u_c, c, hc, hclen, _⟩ := exists_isCycle_of_chain_nodup G (L := Lc)
        (by omega) hLc.2.1 hLc.2.2
        (by rw [hLc_last, hLc_head, ← hu₀_eq]; exact hadj_u₀₁.symm)
      exact ⟨u_c, c, hc, by omega⟩

private lemma card_filter_adj_idx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Lp : List V} (hnd : Lp.Nodup)
    (w : ℕ → V) (hw : ∀ (i : ℕ) (h : i < Lp.length), w i = Lp[i]) (x : V) :
    #((range Lp.length).filter fun i ↦ G.Adj x (w i)) =
      #(Lp.toFinset.filter (G.Adj x)) := by
  apply Finset.card_bij (fun i _ ↦ w i)
  · intro i hi
    obtain ⟨hi_r, hadji⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi_r
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (hw i hlt ▸ List.getElem_mem hlt), hadji⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := mem_range.mp (mem_filter.mp hi₁).1
    have h2 := mem_range.mp (mem_filter.mp hi₂).1
    have hget : Lp.get ⟨i₁, h1⟩ = Lp.get ⟨i₂, h2⟩ :=
      (hw i₁ h1).symm.trans (heq.trans (hw i₂ h2))
    exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) hget)
  · intro v hv
    obtain ⟨hvL, hadjv⟩ := mem_filter.mp hv
    obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvL)
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hlt, (hw i hlt).symm ▸ hadjv⟩, hw i hlt⟩

private lemma card_image_div_two {S : Finset ℕ}
    (hpar : (∀ x ∈ S, Odd x) ∨ (∀ x ∈ S, Even x)) :
    #(S.image (· / 2)) = #S := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  rw [mem_coe] at hx hy
  dsimp only at hxy
  rcases hpar with hodd | heven
  · rcases hodd x hx with ⟨kx, rfl⟩; rcases hodd y hy with ⟨ky, rfl⟩; omega
  · rcases heven x hx with ⟨kx, rfl⟩; rcases heven y hy with ⟨ky, rfl⟩; omega

private lemma build_chord_cycle {V : Type*} {G : SimpleGraph V} {Lp : List V}
    (w : ℕ → V) (hw : ∀ (i : ℕ) (h : i < Lp.length), w i = Lp[i])
    {ℓ r s_idx : ℕ} (hℓ : ℓ < Lp.length) (hrs : r < s_idx) (hsℓ : s_idx ≤ ℓ)
    (hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)))
    (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j)
    (hbridge : G.Adj (w ℓ) (w r)) (hclose : G.Adj (w 0) (w s_idx))
    (h3 : 3 ≤ r + 1 + (ℓ + 1 - s_idx)) :
    ∃ (Lc : List V) (hLc : IsPathList G Lc),
      3 ≤ Lc.length ∧ G.Adj (Lc.getLast hLc.1) (Lc.head hLc.1) ∧
      Lc.length = r + 1 + (ℓ + 1 - s_idx) ∧ ∀ v ∈ Lc, v ∈ Lp := by
  let S1 := segFwd w 0 r
  let S2 := segBwd w s_idx ℓ
  have hS1 : IsPathList G S1 := segFwd_isPathList G w (by omega) (by omega) hadj hinj
  have hS2 : IsPathList G S2 := segBwd_isPathList G w hsℓ le_rfl hadj hinj
  have hdisj : ∀ v, v ∈ S1 → v ∈ S2 → False := by
    intro v hv1 hv2
    obtain ⟨k1, _, hk1, rfl⟩ := (mem_segFwd_iff w (by omega : 0 ≤ r) v).mp hv1
    obtain ⟨k2, hk2, _, hkw⟩ := (mem_segBwd_iff w hsℓ (w k1)).mp hv2
    have := hinj k2 k1 (by omega) (by omega) hkw; omega
  let Lc := S1 ++ S2
  have hLc : IsPathList G Lc := isPathList_append_edge G hS1 hS2
    (by rw [segFwd_getLast w (by omega), segBwd_head w hsℓ]; exact hbridge.symm) hdisj
  refine ⟨Lc, hLc, ?_, ?_, ?_, ?_⟩
  · simp only [Lc, List.length_append, S1, S2, segFwd_length w (by omega : 0 ≤ r),
      segBwd_length w hsℓ]; omega
  · rw [List.getLast_append_of_ne_nil _ hS2.1, List.head_append_of_ne_nil hS1.1,
      segBwd_getLast, segFwd_head]
    exact hclose.symm
  · simp only [Lc, List.length_append, S1, S2, segFwd_length w (by omega : 0 ≤ r),
      segBwd_length w hsℓ]; omega
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨k, _, hk, rfl⟩ := (mem_segFwd_iff w (by omega : 0 ≤ r) v).mp hv1
      exact hw k (by omega) ▸ List.getElem_mem (by omega)
    · obtain ⟨k, _, hk, rfl⟩ := (mem_segBwd_iff w hsℓ v).mp hv2
      exact hw k (by omega) ▸ List.getElem_mem (by omega)

private lemma bipartite_vine_theorem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hconn : G.IsVertexConnected 2)
    {s t : ℕ} (hs3 : 3 ≤ s) (ht2 : 2 ≤ t) (hts : t ≤ s - 1)
    {Lp : List V} (hLp : IsPathList G Lp)
    (hw0A : Lp.head hLp.1 ∈ A)
    (hdeg0 : s ≤ #(Lp.toFinset.filter (G.Adj (Lp.head hLp.1))))
    (hdegℓ : (Lp.getLast hLp.1 ∈ B ∧ t ≤ #(Lp.toFinset.filter (G.Adj (Lp.getLast hLp.1)))) ∨
      (Lp.getLast hLp.1 ∈ A ∧ s ≤ #(Lp.toFinset.filter (G.Adj (Lp.getLast hLp.1))))) :
    (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 2 * (s + t - 1) ≤ c.length) ∨
      (∃ (Lc : List V) (hLc : IsPathList G Lc),
        3 ≤ Lc.length ∧ G.Adj (Lc.getLast hLc.1) (Lc.head hLc.1) ∧
        Lc.length = 2 * #(Lp.toFinset ∩ B) ∧ ∀ v ∈ Lc, v ∈ Lp) := by
  have hpos_len : 0 < Lp.length := List.length_pos_iff.mpr hLp.1
  let ℓ := Lp.length - 1
  have hℓ1 : ℓ + 1 = Lp.length := by omega
  let w : ℕ → V := fun i ↦ if h : i < Lp.length then Lp[i] else Lp.head hLp.1
  have hw_eq : ∀ (i : ℕ) (h : i < Lp.length), w i = Lp[i] := fun i h ↦ by simp [w, h]
  have hw0 : w 0 = Lp.head hLp.1 := by
    simp only [w, hpos_len, ↓reduceDIte, List.head_eq_getElem_zero]
  have hwℓ : w ℓ = Lp.getLast hLp.1 := by
    have hlt : ℓ < Lp.length := by omega
    simp only [w, hlt, ↓reduceDIte, ℓ, List.getLast_eq_getElem]
  have hadj : ∀ i, i < ℓ → G.Adj (w i) (w (i + 1)) := by
    intro i hi
    have h1 : i < Lp.length := by omega
    have h2 : i + 1 < Lp.length := by omega
    simp only [w, h1, h2, ↓reduceDIte]
    exact List.IsChain.getElem hLp.2.1 i h2
  have hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → w i = w j → i = j := by
    intro i j hi hj hij
    have h1 : i < Lp.length := by omega
    have h2 : j < Lp.length := by omega
    simp only [w, h1, h2, ↓reduceDIte] at hij
    exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hLp.2.2) hij)
  have hpar : ∀ k ≤ ℓ, (w k ∈ A ↔ Even k) ∧ (w k ∈ B ↔ Odd k) := by
    intro k hk
    have hlt : k < Lp.length := by omega
    have hpA := isChain_getElem_mem_iff hcov hbip hLp.2.1 hLp.1 k hlt
    have hiff := mem_left_iff_not_mem_right hcov hbip (Lp[k])
    simp only [hw0A, true_iff, w, hlt, ↓reduceDIte] at hpA ⊢
    refine ⟨hpA, ?_⟩
    rw [← Nat.not_even_iff_odd]
    tauto
  let N0_idx := (range (ℓ + 1)).filter fun i ↦ G.Adj (w 0) (w i)
  let Nℓ_idx := (range (ℓ + 1)).filter fun j ↦ G.Adj (w ℓ) (w j)
  have hN0_card : #N0_idx = #(Lp.toFinset.filter (G.Adj (Lp.head hLp.1))) := by
    simpa [N0_idx, hℓ1, hw0] using card_filter_adj_idx hLp.2.2 w hw_eq (Lp.head hLp.1)
  have hNℓ_card : #Nℓ_idx = #(Lp.toFinset.filter (G.Adj (Lp.getLast hLp.1))) := by
    simpa [Nℓ_idx, hℓ1, hwℓ] using card_filter_adj_idx hLp.2.2 w hw_eq (Lp.getLast hLp.1)
  let m := #(Lp.toFinset ∩ B)
  have hLp_parts := pathList_card_parts hcov hbip hLp
  have hN0_odd : ∀ i ∈ N0_idx, Odd i := by
    intro i hi
    obtain ⟨hi_r, hadji⟩ := mem_filter.mp hi
    rw [mem_range] at hi_r
    rcases adj_mem_other hbip hadji with ⟨_, hB⟩ | ⟨hB, _⟩
    · exact (hpar i (by omega)).2.mp hB
    · exact absurd hB ((mem_left_iff_not_mem_right hcov hbip (w 0)).mp (hw0 ▸ hw0A))
  have hs_N0 : s ≤ #N0_idx := hN0_card ▸ hdeg0
  have hN0_ne : N0_idx.Nonempty := card_pos.mp (by omega)
  let a := N0_idx.max' hN0_ne
  have ha_mem : a ∈ N0_idx := max'_mem N0_idx hN0_ne
  have ha_le_ℓ : a ≤ ℓ := by have := (mem_filter.mp ha_mem).1; rw [mem_range] at this; omega
  have ha_adj : G.Adj (w 0) (w a) := (mem_filter.mp ha_mem).2
  have ha_odd : Odd a := hN0_odd a ha_mem
  have hwaB : w a ∈ B := (hpar a ha_le_ℓ).2.mpr ha_odd
  have ha0 : 0 < a := by rcases ha_odd with ⟨k, hk⟩; omega
  let I : Finset ℕ := N0_idx.image (· / 2)
  have hI_card : #I = #N0_idx := card_image_div_two (Or.inl hN0_odd)
  rcases hdegℓ with ⟨hwℓB_last, hdegt⟩ | ⟨hwℓA_last, hdegs⟩
  · have hwℓB : w ℓ ∈ B := hwℓ ▸ hwℓB_last
    have hLp_len : Lp.length = 2 * m := (hLp_parts.2.1 ⟨hw0A, hwℓB_last⟩).1
    have hI_sub : I ⊆ range m := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_filter.mp hi).1; rw [mem_range]; omega
    have ht_Nℓ : t ≤ #Nℓ_idx := hNℓ_card ▸ hdegt
    have hNℓ_ne : Nℓ_idx.Nonempty := card_pos.mp (by omega)
    have hNℓ_even : ∀ j ∈ Nℓ_idx, Even j := by
      intro j hj
      obtain ⟨hj_r, hadjj⟩ := mem_filter.mp hj
      rw [mem_range] at hj_r
      rcases adj_mem_other hbip hadjj with ⟨hA, _⟩ | ⟨_, hA⟩
      · exact absurd hwℓB ((mem_left_iff_not_mem_right hcov hbip (w ℓ)).mp hA)
      · exact (hpar j (by omega)).1.mp hA
    let b := Nℓ_idx.min' hNℓ_ne
    have hb_mem : b ∈ Nℓ_idx := min'_mem Nℓ_idx hNℓ_ne
    have hb_le_ℓ : b ≤ ℓ := by have := (mem_filter.mp hb_mem).1; rw [mem_range] at this; omega
    have hb_adj : G.Adj (w ℓ) (w b) := (mem_filter.mp hb_mem).2
    have hwbA : w b ∈ A := (hpar b hb_le_ℓ).1.mpr (hNℓ_even b hb_mem)
    have hb_lt_ℓ : b < ℓ := Nat.lt_of_le_of_ne hb_le_ℓ fun heq ↦
      ((mem_left_iff_not_mem_right hcov hbip (w b)).mp hwbA) (heq ▸ hwℓB)
    let J : Finset ℕ := Nℓ_idx.image (· / 2)
    have hJ_card : #J = #Nℓ_idx := card_image_div_two (Or.inr hNℓ_even)
    have hJ_sub : J ⊆ range m := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_filter.mp hj).1
      rcases hNℓ_even j hj with ⟨kj, rfl⟩
      have hj_ne_ℓ : kj + kj ≠ ℓ := fun heq ↦ by
        rcases (hpar (kj + kj) (by omega)).2.mp (heq ▸ hwℓB) with ⟨u, hu⟩; omega
      rw [mem_range]; omega
    by_cases hab : a ≤ b
    · left
      exact vine_case2_cycle hcov hbip hconn hs3 ht2 hts ha0 hab hb_lt_ℓ hadj hinj
        (hw0 ▸ hw0A) hwaB
        (fun i hi hadji ↦ le_max' N0_idx i (mem_filter.mpr ⟨mem_range.mpr (by omega), hadji⟩))
        ha_adj
        (fun j hj hadjj ↦ min'_le Nℓ_idx j (mem_filter.mpr ⟨mem_range.mpr (by omega), hadjj⟩))
        hb_adj (filter_subset _ _) (fun _ hi ↦ (mem_filter.mp hi).2) hs_N0
        (filter_subset _ _) (fun _ hj ↦ (mem_filter.mp hj).2) (Or.inl ⟨hwℓB, hwbA, ht_Nℓ⟩)
    · have hov : ∃ j ∈ J, ∃ i ∈ I, j ≤ i :=
        ⟨b / 2, mem_image_of_mem _ hb_mem, a / 2, mem_image_of_mem _ ha_mem, by omega⟩
      have hm_ge : s ≤ m := by have := card_le_card hI_sub; rw [card_range, hI_card] at this; omega
      have build_ab : ∀ j₀ ∈ J, ∀ i₀ ∈ I, j₀ ≤ i₀ → 3 ≤ 2 * (m - (i₀ - j₀)) →
          ∃ (Lc : List V) (hLc : IsPathList G Lc),
            3 ≤ Lc.length ∧ G.Adj (Lc.getLast hLc.1) (Lc.head hLc.1) ∧
            Lc.length = 2 * (m - (i₀ - j₀)) ∧ ∀ v ∈ Lc, v ∈ Lp := by
        intro j₀ hj₀ i₀ hi₀ hle h3
        obtain ⟨j_raw, hj_mem, hj_div⟩ := mem_image.mp hj₀
        obtain ⟨i_raw, hi_mem, hi_div⟩ := mem_image.mp hi₀
        rcases hNℓ_even j_raw hj_mem with ⟨kj, rfl⟩
        rcases hN0_odd i_raw hi_mem with ⟨ki, rfl⟩
        obtain rfl : kj = j₀ := by omega
        obtain rfl : ki = i₀ := by omega
        have hj₀_lt : kj < m := mem_range.mp (hJ_sub hj₀)
        have hi₀_lt : ki < m := mem_range.mp (hI_sub hi₀)
        obtain ⟨Lc, hLc, h3', hcl, hlen, hsub⟩ :=
          build_chord_cycle w hw_eq (r := kj + kj) (s_idx := 2 * ki + 1)
            (by omega) (by omega) (by omega) hadj hinj
            (mem_filter.mp hj_mem).2 (mem_filter.mp hi_mem).2 (by omega)
        exact ⟨Lc, hLc, h3', hcl, by omega, hsub⟩
      rcases overlap_ab_bound hI_sub hJ_sub (hI_card ▸ hs_N0) (hJ_card ▸ ht_Nℓ) hov with
        ⟨i₀, hi₀, hj₀⟩ | ⟨j₀, hj₀, i₀, hi₀, hlt, hbnd⟩
      · obtain ⟨Lc, hLc, h3, hcl, hlen, hsub⟩ := build_ab i₀ hj₀ i₀ hi₀ le_rfl (by omega)
        exact Or.inr ⟨Lc, hLc, h3, hcl, by simpa [m] using hlen, hsub⟩
      · left
        obtain ⟨Lc, hLc, h3, hcl, hlen, _⟩ := build_ab j₀ hj₀ i₀ hi₀ (by omega) (by omega)
        obtain ⟨u_c, c, hc, hclen, _⟩ := exists_isCycle_of_chain_nodup G h3 hLc.2.1 hLc.2.2 hcl
        exact ⟨u_c, c, hc, by omega⟩
  · have hwℓA : w ℓ ∈ A := hwℓ ▸ hwℓA_last
    have hLp_len : Lp.length = 2 * m + 1 := (hLp_parts.1 ⟨hw0A, hwℓA_last⟩).1
    have hI_sub : I ⊆ range m := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_filter.mp hi).1
      rcases hN0_odd i hi with ⟨ki, rfl⟩; rw [mem_range]; omega
    have hs_Nℓ : s ≤ #Nℓ_idx := hNℓ_card ▸ hdegs
    have hNℓ_ne : Nℓ_idx.Nonempty := card_pos.mp (by omega)
    have hNℓ_odd : ∀ j ∈ Nℓ_idx, Odd j := by
      intro j hj
      obtain ⟨hj_r, hadjj⟩ := mem_filter.mp hj
      rw [mem_range] at hj_r
      rcases adj_mem_other hbip hadjj with ⟨_, hB⟩ | ⟨hB, _⟩
      · exact (hpar j (by omega)).2.mp hB
      · exact absurd hB ((mem_left_iff_not_mem_right hcov hbip (w ℓ)).mp hwℓA)
    let b := Nℓ_idx.min' hNℓ_ne
    have hb_mem : b ∈ Nℓ_idx := min'_mem Nℓ_idx hNℓ_ne
    have hb_le_ℓ : b ≤ ℓ := by have := (mem_filter.mp hb_mem).1; rw [mem_range] at this; omega
    have hb_adj : G.Adj (w ℓ) (w b) := (mem_filter.mp hb_mem).2
    have hb_odd : Odd b := hNℓ_odd b hb_mem
    have hwbB : w b ∈ B := (hpar b hb_le_ℓ).2.mpr hb_odd
    have hb_lt_ℓ : b < ℓ := Nat.lt_of_le_of_ne hb_le_ℓ fun heq ↦
      ((mem_left_iff_not_mem_right hcov hbip (w ℓ)).mp hwℓA) (heq ▸ hwbB)
    let J : Finset ℕ := Nℓ_idx.image (· / 2)
    have hJ_card : #J = #Nℓ_idx := card_image_div_two (Or.inl hNℓ_odd)
    have hJ_sub : J ⊆ range m := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_filter.mp hj).1
      rcases hNℓ_odd j hj with ⟨kj, rfl⟩; rw [mem_range]; omega
    by_cases hab : a ≤ b
    · left
      exact vine_case2_cycle hcov hbip hconn hs3 ht2 hts ha0 hab hb_lt_ℓ hadj hinj
        (hw0 ▸ hw0A) hwaB
        (fun i hi hadji ↦ le_max' N0_idx i (mem_filter.mpr ⟨mem_range.mpr (by omega), hadji⟩))
        ha_adj
        (fun j hj hadjj ↦ min'_le Nℓ_idx j (mem_filter.mpr ⟨mem_range.mpr (by omega), hadjj⟩))
        hb_adj (filter_subset _ _) (fun _ hi ↦ (mem_filter.mp hi).2) hs_N0
        (filter_subset _ _) (fun _ hj ↦ (mem_filter.mp hj).2) (Or.inr ⟨hwℓA, hwbB, hs_Nℓ⟩)
    · have hov : ∃ j ∈ J, ∃ i ∈ I, j < i := by
        rcases ha_odd with ⟨ka, hka⟩; rcases hb_odd with ⟨kb, hkb⟩
        exact ⟨b / 2, mem_image_of_mem _ hb_mem, a / 2, mem_image_of_mem _ ha_mem, by omega⟩
      have hm_ge : s ≤ m := by have := card_le_card hI_sub; rw [card_range, hI_card] at this; omega
      have build_aa : ∀ j₀ ∈ J, ∀ i₀ ∈ I, j₀ < i₀ → 3 ≤ 2 * (m + 1 - (i₀ - j₀)) →
          ∃ (Lc : List V) (hLc : IsPathList G Lc),
            3 ≤ Lc.length ∧ G.Adj (Lc.getLast hLc.1) (Lc.head hLc.1) ∧
            Lc.length = 2 * (m + 1 - (i₀ - j₀)) ∧ ∀ v ∈ Lc, v ∈ Lp := by
        intro j₀ hj₀ i₀ hi₀ hlt h3
        obtain ⟨j_raw, hj_mem, hj_div⟩ := mem_image.mp hj₀
        obtain ⟨i_raw, hi_mem, hi_div⟩ := mem_image.mp hi₀
        rcases hNℓ_odd j_raw hj_mem with ⟨kj, rfl⟩
        rcases hN0_odd i_raw hi_mem with ⟨ki, rfl⟩
        obtain rfl : kj = j₀ := by omega
        obtain rfl : ki = i₀ := by omega
        have hj₀_lt : kj < m := mem_range.mp (hJ_sub hj₀)
        have hi₀_lt : ki < m := mem_range.mp (hI_sub hi₀)
        obtain ⟨Lc, hLc, h3', hcl, hlen, hsub⟩ :=
          build_chord_cycle w hw_eq (r := 2 * kj + 1) (s_idx := 2 * ki + 1)
            (by omega) (by omega) (by omega) hadj hinj
            (mem_filter.mp hj_mem).2 (mem_filter.mp hi_mem).2 (by omega)
        exact ⟨Lc, hLc, h3', hcl, by omega, hsub⟩
      rcases overlap_aa_bound hI_sub hJ_sub (hI_card ▸ hs_N0) (hJ_card ▸ hs_Nℓ) hov with
        ⟨j₀, hj₀, hi₀⟩ | ⟨j₀, hj₀, i₀, hi₀, hd2, hbnd⟩
      · obtain ⟨Lc, hLc, h3, hcl, hlen, hsub⟩ :=
          build_aa j₀ hj₀ (j₀ + 1) hi₀ (by omega) (by omega)
        exact Or.inr ⟨Lc, hLc, h3, hcl, by simpa [m] using hlen, hsub⟩
      · left
        obtain ⟨Lc, hLc, h3, hcl, hlen, _⟩ := build_aa j₀ hj₀ i₀ hi₀ (by omega) (by omega)
        obtain ⟨u_c, c, hc, hclen, _⟩ := exists_isCycle_of_chain_nodup G h3 hLc.2.1 hLc.2.2 hcl
        exact ⟨u_c, c, hc, by omega⟩

/-- **Bipartite Vine Theorem**: Let `G` be a `2`-vertex-connected simple graph with a covering
bipartition `(A, B)`, and let `3 ≤ s`, `2 ≤ t`, and `t ≤ s - 1`. If `p : G.Walk u v` is a simple
path starting at `u ∈ A` with at least `s` neighbors of `u` in `p.support`, and either `v ∈ B`
with at least `t` neighbors of `v` in `p.support` or `v ∈ A` with at least `s` neighbors of `v`
in `p.support`, then either `G` contains a simple cycle of length at least `2 * (s + t - 1)`, or
`G` contains a simple cycle inside `p.support` of length `2 * #(p.support.toFinset ∩ B)`. -/
theorem IsBipartiteWith.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hconn : G.IsVertexConnected 2)
    {s t : ℕ} (hs3 : 3 ≤ s) (ht2 : 2 ≤ t) (hts : t ≤ s - 1)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hu : u ∈ A)
    (hdegu : s ≤ #(p.support.toFinset.filter (G.Adj u)))
    (hdegv : (v ∈ B ∧ t ≤ #(p.support.toFinset.filter (G.Adj v))) ∨
      (v ∈ A ∧ s ≤ #(p.support.toFinset.filter (G.Adj v)))) :
    (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ 2 * (s + t - 1) ≤ c.length) ∨
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧
        c.support.toFinset ⊆ p.support.toFinset ∧
        c.length = 2 * #(p.support.toFinset ∩ B)) := by
  have hLp : IsPathList G p.support :=
    ⟨Walk.support_ne_nil p, isChain_adj_of_walk G p, hp.support_nodup⟩
  have hhead : p.support.head hLp.1 = u := p.head_support
  have hlast : p.support.getLast hLp.1 = v := p.getLast_support
  have hu' : p.support.head hLp.1 ∈ A := hhead.symm ▸ hu
  have hdegu' : s ≤ #(p.support.toFinset.filter (G.Adj (p.support.head hLp.1))) := by
    simpa only [hhead] using hdegu
  have hdegv' : (p.support.getLast hLp.1 ∈ B ∧
        t ≤ #(p.support.toFinset.filter (G.Adj (p.support.getLast hLp.1)))) ∨
      (p.support.getLast hLp.1 ∈ A ∧
        s ≤ #(p.support.toFinset.filter (G.Adj (p.support.getLast hLp.1)))) := by
    simpa only [hlast] using hdegv
  rcases bipartite_vine_theorem hcov hbip hconn hs3 ht2 hts hLp hu' hdegu' hdegv' with
    hex | ⟨Lc, hLc, h3, hcl, hlen, hsub⟩
  · exact Or.inl hex
  · obtain ⟨w, c, hc, hclen, hmem⟩ := exists_isCycle_of_chain_nodup G h3 hLc.2.1 hLc.2.2 hcl
    refine Or.inr ⟨w, c, hc, ?_, hclen.trans hlen⟩
    intro x hx
    exact List.mem_toFinset.mpr (hsub x ((hmem x).mp (List.mem_toFinset.mp hx)))

end VineTheorem

/-! ### Complete bipartite 2-connectivity and disjunct-sharpness witness -/

section SharpnessWitness

/-- Every complete bipartite graph `completeBipartiteGraph α β` with nontrivial parts `α` and `β`
is `2`-vertex-connected. -/
theorem isVertexConnected_two_completeBipartiteGraph {α β : Type*}
    [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).IsVertexConnected 2 := by
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne α
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne β
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · let f : Fin 4 → α ⊕ β := fun
      | 0 => .inl a₁
      | 1 => .inl a₂
      | 2 => .inr b₁
      | 3 => .inr b₂
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have h4 : ENat.card (Fin 4) ≤ ENat.card (α ⊕ β) := ENat.card_le_card_of_injective hf
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h4
    exact le_trans (by decide : (2 + 1 : ℕ∞) ≤ 4) h4
  · intro s hs
    have ha_out : ∃ a₀ : α, Sum.inl a₀ ∉ s := by
      by_contra hall; push Not at hall
      have hpair : ({Sum.inl a₁, Sum.inl a₂} : Set (α ⊕ β)) ⊆ s := by
        rintro x (rfl | rfl) <;> [exact hall a₁; exact hall a₂]
      have h2 : ({Sum.inl a₁, Sum.inl a₂} : Set (α ⊕ β)).encard = 2 :=
        Set.encard_pair (by simpa using ha)
      have hle := Set.encard_le_encard hpair
      rw [h2] at hle
      exact not_lt_of_ge hle hs
    have hb_out : ∃ b₀ : β, Sum.inr b₀ ∉ s := by
      by_contra hall; push Not at hall
      have hpair : ({Sum.inr b₁, Sum.inr b₂} : Set (α ⊕ β)) ⊆ s := by
        rintro x (rfl | rfl) <;> [exact hall b₁; exact hall b₂]
      have h2 : ({Sum.inr b₁, Sum.inr b₂} : Set (α ⊕ β)).encard = 2 :=
        Set.encard_pair (by simpa using hb)
      have hle := Set.encard_le_encard hpair
      rw [h2] at hle
      exact not_lt_of_ge hle hs
    obtain ⟨a₀, ha₀⟩ := ha_out
    obtain ⟨b₀, hb₀⟩ := hb_out
    let u₀ : (sᶜ : Set (α ⊕ β)) := ⟨Sum.inl a₀, ha₀⟩
    let v₀ : (sᶜ : Set (α ⊕ β)) := ⟨Sum.inr b₀, hb₀⟩
    have hadj₀ : ((completeBipartiteGraph α β).induce sᶜ).Adj u₀ v₀ := by
      simp [u₀, v₀, completeBipartiteGraph_adj]
    have hreach_u₀ : ∀ x : (sᶜ : Set (α ⊕ β)),
        ((completeBipartiteGraph α β).induce sᶜ).Reachable x u₀ := by
      rintro ⟨a | b, hx⟩
      · have hxv : ((completeBipartiteGraph α β).induce sᶜ).Adj ⟨Sum.inl a, hx⟩ v₀ := by
          simp [v₀, completeBipartiteGraph_adj]
        exact hxv.reachable.trans hadj₀.symm.reachable
      · have hxu : ((completeBipartiteGraph α β).induce sᶜ).Adj ⟨Sum.inr b, hx⟩ u₀ := by
          simp [u₀, completeBipartiteGraph_adj]
        exact hxu.reachable
    exact fun x y ↦ (hreach_u₀ x).trans (hreach_u₀ y).symm

/-- Disjunct-sharpness and non-vacuity witness on `completeBipartiteGraph (Fin 3) (Fin 3)` with
`(s, t) = (3, 2)`: a Hamiltonian path from `Sum.inl 0` to `Sum.inr 2` satisfies all hypotheses of
`IsBipartiteWith.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath`, yet `K₃,₃` contains no
simple cycle of length `≥ 2 * (s + t - 1) = 8`, so the second disjunct necessarily holds and
yields a Hamiltonian `6`-cycle. -/
theorem exists_isCycle_completeBipartiteGraph_fin3_of_vine :
    (¬∃ (w : Fin 3 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk w w),
      c.IsCycle ∧ 2 * (3 + 2 - 1) ≤ c.length) ∧
    (∃ (w : Fin 3 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk w w),
      c.IsCycle ∧ c.length = 6) := by
  classical
  have no_ge_8 : ∀ (w : Fin 3 ⊕ Fin 3) (c : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk w w),
      c.IsCycle → ¬(8 ≤ c.length) := by
    intro w c hc hlen
    have hle : c.support.tail.length ≤ Fintype.card (Fin 3 ⊕ Fin 3) :=
      hc.support_nodup.length_le_card
    have hsup : c.support.length = c.length + 1 := c.length_support
    have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
    simp only [List.length_tail, hsup, hcard] at hle; omega
  refine ⟨fun ⟨w, c, hc, hlen⟩ ↦ no_ge_8 w c hc hlen, ?_⟩
  let A : Finset (Fin 3 ⊕ Fin 3) := univ.image Sum.inl
  let B : Finset (Fin 3 ⊕ Fin 3) := univ.image Sum.inr
  have hbip : (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartiteWith
      (A : Set (Fin 3 ⊕ Fin 3)) (B : Set (Fin 3 ⊕ Fin 3)) := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun u v hadj ↦ ?_⟩
    · simp only [mem_coe, A, B, mem_image, mem_univ, true_and] at hxA hxB
      rcases hxA with ⟨a, rfl⟩; rcases hxB with ⟨b, h⟩; exact Sum.inr_ne_inl h
    · rcases u with a | b <;> rcases v with a' | b' <;>
        simp [completeBipartiteGraph_adj, A, B] at hadj ⊢
  have hcov : ∀ v : Fin 3 ⊕ Fin 3, v ∈ A ∨ v ∈ B := by
    rintro (a | b) <;> [exact Or.inl (by simp [A]); exact Or.inr (by simp [B])]
  let p : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (Sum.inl 0) (Sum.inr 2) :=
    .cons (v := Sum.inr 0) (by simp)
      (.cons (v := Sum.inl 1) (by simp)
        (.cons (v := Sum.inr 1) (by simp)
          (.cons (v := Sum.inl 2) (by simp)
            (.cons (v := Sum.inr 2) (by simp) .nil))))
  have hp : p.IsPath := Walk.IsPath.mk' (by decide)
  have hcardA : #A = 3 := by simp [A, card_image_of_injective _ Sum.inl_injective]
  have hcardB : #B = 3 := by simp [B, card_image_of_injective _ Sum.inr_injective]
  have hB_sub : B ⊆ p.support.toFinset.filter
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0)) := by
    intro x hx
    simp only [B, mem_image, mem_univ, true_and] at hx
    rcases hx with ⟨b, rfl⟩
    fin_cases b <;> simp [p, completeBipartiteGraph_adj]
  have hA_sub : A ⊆ p.support.toFinset.filter
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 2)) := by
    intro x hx
    simp only [A, mem_image, mem_univ, true_and] at hx
    rcases hx with ⟨a, rfl⟩
    fin_cases a <;> simp [p, completeBipartiteGraph_adj]
  have hdegu : 3 ≤ #(p.support.toFinset.filter
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0))) :=
    le_trans (by omega : 3 ≤ #B) (card_le_card hB_sub)
  have hdegv : 2 ≤ #(p.support.toFinset.filter
      ((completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 2))) :=
    le_trans (by omega : 2 ≤ #A) (card_le_card hA_sub)
  have hm : #(p.support.toFinset ∩ B) = 3 := by
    have heq : p.support.toFinset ∩ B = B := by
      ext x
      simp only [mem_inter, List.mem_toFinset, B, mem_image, mem_univ, true_and]
      refine ⟨And.right, ?_⟩
      rintro ⟨b, rfl⟩
      refine ⟨?_, b, rfl⟩
      fin_cases b <;> simp [p]
    rw [heq, hcardB]
  rcases hbip.exists_isCycle_two_mul_le_or_eq_card_inter_of_isPath hcov
    isVertexConnected_two_completeBipartiteGraph (s := 3) (t := 2) (by omega) (by omega)
    (by omega) hp (by simp [A]) hdegu (Or.inl ⟨by simp [B], hdegv⟩) with
    ⟨w, c, hc, hlen⟩ | ⟨w, c, hc, _, hlen⟩
  · exact absurd hlen (no_ge_8 w c hc)
  · exact ⟨w, c, hc, by rw [hm] at hlen; exact hlen⟩

end SharpnessWitness

end SimpleGraph
