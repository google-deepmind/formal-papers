module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Fan Augmentation in $k$-Vertex-Connected Simple Graphs

This module proves the fan augmentation (matroid basis-exchange) property for internally
vertex-disjoint fans in finite $k$-vertex-connected simple graphs, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `SimpleGraph.IsVertexConnected.exists_fan_insert`: in a finite $k$-vertex-connected graph `G`,
  given a center `z ∉ U` with `k ≤ U.card` and a family of pairwise internally disjoint `(z, U)`
  paths to a proper terminal subset `T' ⊆ U` of cardinality `T'.card < k`, there exist a new
  terminal `w ∈ U \ T'` and an augmented family of pairwise internally disjoint `(z, U)` paths to
  `insert w T'`.
- `SimpleGraph.IsVertexConnected.exists_fan_extend`: iterating single-terminal augmentation extends
  any `(z, U)`-fan on `T' ⊆ U` with `T'.card ≤ k` to a `k`-fan on a terminal subset `T` satisfying
  `T' ⊆ T ⊆ U` and `T.card = k`.
- Concrete witnesses (`SimpleGraph.exists_fan_extend_top_fin_four` on $K_4$ and
  `SimpleGraph.exists_fan_insert_diamond_reroute` on the diamond graph $K_4 - e$, where augmenting
  a blocking $2$-edge path strictly requires symmetric-difference rerouting).

## References

* Jing Wang, Zuozheng Zhang, Yuanqiu Huang, *The generalized 3-connectivity of burnt pancake
  graphs and godan graphs*, arXiv:2211.05619 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Directed Residual Walks -/

section ResidualDigraph

private inductive DWalk {α : Type*} (D : α → α → Prop) : α → α → Type _
  | nil (a : α) : DWalk D a a
  | cons {a b c : α} (h : D a b) (w : DWalk D b c) : DWalk D a c

variable {α : Type*} {D : α → α → Prop}

private def DWalk.length : ∀ {a b : α}, DWalk D a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ w => w.length + 1

private def DWalk.support : ∀ {a b : α}, DWalk D a b → List α
  | a, _, .nil _ => [a]
  | a, _, .cons _ w => a :: w.support

private def DWalk.edges : ∀ {a b : α}, DWalk D a b → List (α × α)
  | _, _, .nil _ => []
  | a, _, .cons (b := b) _ w => (a, b) :: w.edges

private def DWalk.snoc : ∀ {a b c : α}, DWalk D a b → D b c → DWalk D a c
  | _, _, _, .nil _, h => .cons h (.nil _)
  | _, _, _, .cons h w, h' => .cons h (w.snoc h')

private lemma DWalk.start_mem_support {a b : α} (w : DWalk D a b) : a ∈ w.support := by
  cases w <;> simp [DWalk.support]

private lemma DWalk.end_mem_support : ∀ {a b : α} (w : DWalk D a b), b ∈ w.support
  | _, _, .nil _ => by simp [DWalk.support]
  | _, _, .cons _ w => List.mem_cons_of_mem _ w.end_mem_support

private lemma DWalk.mem_edges_rel :
    ∀ {a b : α} (w : DWalk D a b) {e : α × α}, e ∈ w.edges → D e.1 e.2
  | _, _, .nil _, _, he => by simp [DWalk.edges] at he
  | _, _, .cons h w, _, he => (List.mem_cons.mp he).elim (fun hEq ↦ hEq ▸ h) w.mem_edges_rel

private lemma DWalk.mem_edges_fst_mem_support :
    ∀ {a b : α} (w : DWalk D a b) {e : α × α}, e ∈ w.edges → e.1 ∈ w.support
  | _, _, .nil _, _, he => by simp [DWalk.edges] at he
  | _, _, .cons _ w, _, he => (List.mem_cons.mp he).elim (fun h ↦ h ▸ DWalk.start_mem_support _)
      fun hm ↦ List.mem_cons_of_mem _ (w.mem_edges_fst_mem_support hm)

private lemma DWalk.mem_edges_snd_mem_support :
    ∀ {a b : α} (w : DWalk D a b) {e : α × α}, e ∈ w.edges → e.2 ∈ w.support
  | _, _, .nil _, _, he => by simp [DWalk.edges] at he
  | _, _, .cons _ w, _, he => List.mem_cons_of_mem _ <|
      (List.mem_cons.mp he).elim (fun h ↦ h ▸ w.start_mem_support) w.mem_edges_snd_mem_support

private def DWalk.dropUntil [DecidableEq α] :
    ∀ {a b : α} (w : DWalk D a b) (v : α), v ∈ w.support → DWalk D v b
  | _, _, .nil _, _, hv => (List.mem_singleton.mp hv) ▸ .nil _
  | a, _, .cons h w, v, hv =>
    if hEq : a = v then hEq ▸ .cons h w
    else w.dropUntil v ((List.mem_cons.mp hv).resolve_left (Ne.symm hEq))

private lemma DWalk.length_dropUntil_le [DecidableEq α] :
    ∀ {a b : α} (w : DWalk D a b) {v : α} (hv : v ∈ w.support),
      (w.dropUntil v hv).length ≤ w.length
  | _, _, .nil _, _, hv => by cases List.mem_singleton.mp hv; simp [DWalk.dropUntil, DWalk.length]
  | _, _, .cons _ w, _, hv => by
    dsimp only [DWalk.dropUntil]; split_ifs with hEq
    · subst hEq; exact le_rfl
    · have ih := w.length_dropUntil_le ((List.mem_cons.mp hv).resolve_left (Ne.symm hEq))
      simp [DWalk.length]; omega

private lemma DWalk.nodup_of_min {a b : α} (w : DWalk D a b)
    (hmin : ∀ w' : DWalk D a b, w.length ≤ w'.length) : w.support.Nodup := by
  classical
  induction w with
  | nil _ => simp [DWalk.support]
  | @cons a b c h w ih =>
    by_cases ha : a ∈ w.support
    · have hle := hmin (w.dropUntil a ha); have hdrop := w.length_dropUntil_le ha
      simp only [DWalk.length] at hle; omega
    · rw [DWalk.support, List.nodup_cons]
      exact ⟨ha, ih fun w' ↦ by have := hmin (.cons h w'); simp only [DWalk.length] at this; omega⟩

private lemma DWalk.edges_nodup_of_support_nodup :
    ∀ {a b : α} (w : DWalk D a b), w.support.Nodup → w.edges.Nodup
  | _, _, .nil _, _ => by simp [DWalk.edges]
  | _, _, .cons _ w, hnd => by
    rw [DWalk.support, List.nodup_cons] at hnd; rw [DWalk.edges, List.nodup_cons]
    exact ⟨fun hm ↦ hnd.1 (w.mem_edges_fst_mem_support hm), w.edges_nodup_of_support_nodup hnd.2⟩

private lemma DWalk.edges_countP_of_support_nodup [DecidableEq α] :
    ∀ {a b : α} (w : DWalk D a b), w.support.Nodup →
      ∀ x : α,
        (x = a → x ≠ b → w.edges.countP (·.2 = x) = 0 ∧ w.edges.countP (·.1 = x) = 1) ∧
        (x = b → x ≠ a → w.edges.countP (·.2 = x) = 1 ∧ w.edges.countP (·.1 = x) = 0) ∧
        (x ≠ a → x ≠ b → w.edges.countP (·.2 = x) = w.edges.countP (·.1 = x))
  | _, _, .nil _, _, _ => by
    simp only [DWalk.edges, List.countP_nil]
    exact ⟨fun h1 h2 ↦ absurd h1 h2, fun h1 h2 ↦ absurd h1 h2, fun _ _ ↦ trivial⟩
  | a, _, .cons (b := b) _ w, hnd, x => by
    rw [DWalk.support, List.nodup_cons] at hnd
    have ih := w.edges_countP_of_support_nodup hnd.2 x
    have h_ab : a ≠ b := fun hEq ↦ hnd.1 (hEq ▸ w.start_mem_support)
    have h1_0 : w.edges.countP (·.1 = a) = 0 := List.countP_eq_zero.mpr fun e he ↦ by
      simpa using fun h1 : e.1 = a ↦ hnd.1 (h1 ▸ w.mem_edges_fst_mem_support he)
    have h2_0 : w.edges.countP (·.2 = a) = 0 := List.countP_eq_zero.mpr fun e he ↦ by
      simpa using fun h2 : e.2 = a ↦ hnd.1 (h2 ▸ w.mem_edges_snd_mem_support he)
    rw [DWalk.edges, List.countP_cons, List.countP_cons]
    refine ⟨fun hxa _ ↦ ?_, fun hxd hxa ↦ ?_, fun hxa hxd ↦ ?_⟩
    · subst hxa; simp [h_ab.symm, h2_0, h1_0]
    · subst hxd
      rcases ne_or_eq b x with hbx | rfl
      · obtain ⟨ih1, ih2⟩ := ih.2.1 rfl hbx.symm; simp [hxa.symm, hbx, ih1, ih2]
      · cases w with
        | nil => simp [DWalk.edges, hxa.symm]
        | cons _ w' =>
          rw [DWalk.support, List.nodup_cons] at hnd; exact absurd w'.end_mem_support hnd.2.1
    · by_cases hxb : x = b
      · subst hxb; obtain ⟨ih1, ih2⟩ := ih.1 rfl hxd; simp [hxa.symm, ih1, ih2]
      · simp [hxa.symm, Ne.symm hxb, ih.2.2 hxb hxd]

end ResidualDigraph

/-! ### 2. Directed Edge-Set Algebra and Flow Extraction -/

section FlowExtraction

section DegAlgebra

variable {α : Type*} [Fintype α] [DecidableEq α]

private def inDeg (E : Finset (α × α)) (v : α) : ℕ :=
  (Finset.univ.filter fun u : α ↦ (u, v) ∈ E).card

private def outDeg (E : Finset (α × α)) (v : α) : ℕ :=
  (Finset.univ.filter fun w : α ↦ (v, w) ∈ E).card

private lemma inDeg_eq_card_filter (E : Finset (α × α)) (v : α) :
    inDeg E v = (E.filter (·.2 = v)).card := by
  rw [inDeg, ← card_image_of_injective _ (fun u₁ u₂ h ↦ (Prod.mk.inj h).1 :
    Function.Injective fun u : α ↦ (u, v))]
  congr 1; ext ⟨u, w⟩; simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, hm, rfl, rfl⟩; exact ⟨hm, rfl⟩, by rintro ⟨hm, rfl⟩; exact ⟨u, hm, rfl, rfl⟩⟩

private lemma outDeg_eq_card_filter (E : Finset (α × α)) (v : α) :
    outDeg E v = (E.filter (·.1 = v)).card := by
  rw [outDeg, ← card_image_of_injective _ (fun w₁ w₂ h ↦ (Prod.mk.inj h).2 :
    Function.Injective fun w : α ↦ (v, w))]
  congr 1; ext ⟨u, w⟩; simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨by rintro ⟨_, hm, rfl, rfl⟩; exact ⟨hm, rfl⟩, by rintro ⟨hm, rfl⟩; exact ⟨w, hm, rfl, rfl⟩⟩

private lemma inDeg_union_disjoint {E₁ E₂ : Finset (α × α)} (hdisj : Disjoint E₁ E₂) (v : α) :
    inDeg (E₁ ∪ E₂) v = inDeg E₁ v + inDeg E₂ v := by
  rw [inDeg_eq_card_filter, inDeg_eq_card_filter, inDeg_eq_card_filter, filter_union]
  exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))

private lemma outDeg_union_disjoint {E₁ E₂ : Finset (α × α)} (hdisj : Disjoint E₁ E₂) (v : α) :
    outDeg (E₁ ∪ E₂) v = outDeg E₁ v + outDeg E₂ v := by
  rw [outDeg_eq_card_filter, outDeg_eq_card_filter, outDeg_eq_card_filter, filter_union]
  exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))

private lemma inDeg_sdiff_add_inter (E₁ E₂ : Finset (α × α)) (v : α) :
    inDeg (E₁ \ E₂) v + inDeg (E₁ ∩ E₂) v = inDeg E₁ v := by
  rw [← inDeg_union_disjoint (disjoint_sdiff_inter E₁ E₂), sdiff_union_inter]

private lemma outDeg_sdiff_add_inter (E₁ E₂ : Finset (α × α)) (v : α) :
    outDeg (E₁ \ E₂) v + outDeg (E₁ ∩ E₂) v = outDeg E₁ v := by
  rw [← outDeg_union_disjoint (disjoint_sdiff_inter E₁ E₂), sdiff_union_inter]

private lemma inDeg_sdiff_add_of_subset {C E : Finset (α × α)} (hCE : C ⊆ E) (v : α) :
    inDeg (E \ C) v + inDeg C v = inDeg E v := by
  rw [← inDeg_union_disjoint sdiff_disjoint, sdiff_union_of_subset hCE]

private lemma outDeg_sdiff_add_of_subset {C E : Finset (α × α)} (hCE : C ⊆ E) (v : α) :
    outDeg (E \ C) v + outDeg C v = outDeg E v := by
  rw [← outDeg_union_disjoint sdiff_disjoint, sdiff_union_of_subset hCE]

private lemma inDeg_image_swap (E : Finset (α × α)) (v : α) :
    inDeg (E.image Prod.swap) v = outDeg E v := by
  simp only [inDeg, outDeg]; congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨by rintro ⟨⟨a, b⟩, hp, h⟩; injection h with h1 h2; subst h1 h2; exact hp,
    fun huv ↦ ⟨(v, u), huv, rfl⟩⟩

private lemma outDeg_image_swap (E : Finset (α × α)) (v : α) :
    outDeg (E.image Prod.swap) v = inDeg E v := by
  simp only [inDeg, outDeg]; congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
  exact ⟨by rintro ⟨⟨a, b⟩, hp, h⟩; injection h with h1 h2; subst h1 h2; exact hp,
    fun huv ↦ ⟨(u, v), huv, rfl⟩⟩

private lemma inDeg_toFinset_of_nodup {L : List (α × α)} (hnd : L.Nodup) (v : α) :
    inDeg L.toFinset v = L.countP (·.2 = v) := by
  rw [inDeg_eq_card_filter,
    show L.toFinset.filter (·.2 = v) = (L.filter fun x ↦ decide (x.2 = v)).toFinset by ext; simp,
    List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private lemma outDeg_toFinset_of_nodup {L : List (α × α)} (hnd : L.Nodup) (v : α) :
    outDeg L.toFinset v = L.countP (·.1 = v) := by
  rw [outDeg_eq_card_filter,
    show L.toFinset.filter (·.1 = v) = (L.filter fun x ↦ decide (x.1 = v)).toFinset by ext; simp,
    List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]

private lemma sum_outDeg_le_sum_inDeg_of_closed (E : Finset (α × α)) (R : Finset α)
    (hclosed : ∀ u ∈ R, ∀ v : α, (u, v) ∈ E → v ∈ R) :
    ∑ u ∈ R, outDeg E u ≤ ∑ v ∈ R, inDeg E v := by
  have hout : ∑ u ∈ R, outDeg E u = ∑ u ∈ R, ∑ v ∈ R, (if (u, v) ∈ E then (1 : ℕ) else 0) :=
    sum_congr rfl fun u hu ↦ by
      rw [outDeg, card_filter]; symm
      exact sum_subset (subset_univ R) fun v _ hvR ↦
        ite_eq_right_iff.mpr fun hE ↦ absurd (hclosed u hu v hE) hvR
  rw [hout, sum_comm]
  exact sum_le_sum fun v _ ↦ by
    rw [inDeg, card_filter]; exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma exists_unique_pred_of_inDeg_eq_one {E : Finset (α × α)} {v : α}
    (hv : inDeg E v = 1) : ∃! u : α, (u, v) ∈ E := by
  obtain ⟨u, hu⟩ := card_eq_one.mp hv
  have hu_mem : u ∈ Finset.univ.filter fun x : α ↦ (x, v) ∈ E := by rw [hu]; simp
  refine ⟨u, (mem_filter.mp hu_mem).2, fun x hx ↦ ?_⟩
  exact mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ x, hx⟩)

private lemma not_mem_of_outDeg_eq_zero {E : Finset (α × α)} {v : α}
    (hv : outDeg E v = 0) (w : α) : (v, w) ∉ E := fun hmem ↦
  notMem_empty w (card_eq_zero.mp hv ▸ mem_filter.mpr ⟨mem_univ w, hmem⟩)

private lemma not_mem_of_inDeg_eq_zero {E : Finset (α × α)} {v : α}
    (hv : inDeg E v = 0) (u : α) : (u, v) ∉ E := fun hmem ↦
  notMem_empty u (card_eq_zero.mp hv ▸ mem_filter.mpr ⟨mem_univ u, hmem⟩)

private lemma eq_of_outDeg_le_one {E : Finset (α × α)} {v w₁ w₂ : α} (hv : outDeg E v ≤ 1)
    (h1 : (v, w₁) ∈ E) (h2 : (v, w₂) ∈ E) : w₁ = w₂ :=
  card_le_one.mp hv w₁ (mem_filter.mpr ⟨mem_univ w₁, h1⟩) w₂ (mem_filter.mpr ⟨mem_univ w₂, h2⟩)

end DegAlgebra

section WalkEdges

variable {V : Type*} {G : SimpleGraph V}

private def walkDirEdges : ∀ {a b : V}, G.Walk a b → List (V × V)
  | _, _, .nil => []
  | a, _, .cons (v := b) _ p => (a, b) :: walkDirEdges p

private lemma walkDirEdges_append : ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c),
    walkDirEdges (p.append q) = walkDirEdges p ++ walkDirEdges q
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ p, q => by simp [walkDirEdges, walkDirEdges_append p q]

private lemma mem_walkDirEdges_dropUntil [DecidableEq V] {a b v : V} (p : G.Walk a b)
    (hv : v ∈ p.support) {e : V × V} (he : e ∈ walkDirEdges (p.dropUntil v hv)) :
    e ∈ walkDirEdges p := by
  have h := congrArg walkDirEdges (p.take_spec hv); rw [walkDirEdges_append] at h
  exact h ▸ List.mem_append_right _ he

private lemma mem_walkDirEdges_adj : ∀ {a b : V} (p : G.Walk a b) {e : V × V},
    e ∈ walkDirEdges p → G.Adj e.1 e.2
  | _, _, .nil, _, he => by simp [walkDirEdges] at he
  | _, _, .cons h p, _, he => (List.mem_cons.mp he).elim (· ▸ h) (mem_walkDirEdges_adj p)

private lemma mem_walkDirEdges_fst_mem_support :
    ∀ {a b : V} (p : G.Walk a b) {e : V × V}, e ∈ walkDirEdges p → e.1 ∈ p.support
  | _, _, .nil, _, he => by simp [walkDirEdges] at he
  | _, _, .cons _ p, _, he => (List.mem_cons.mp he).elim (fun h ↦ by simp [h, Walk.support_cons])
      fun hm ↦ List.mem_cons_of_mem _ (mem_walkDirEdges_fst_mem_support p hm)

private lemma mem_walkDirEdges_snd_mem_tail_support :
    ∀ {a b : V} (p : G.Walk a b) {e : V × V}, e ∈ walkDirEdges p → e.2 ∈ p.support.tail
  | _, _, .nil, _, he => by simp [walkDirEdges] at he
  | _, _, .cons _ p, _, he => by
    rw [Walk.support_cons, List.tail_cons]
    exact (List.mem_cons.mp he).elim (fun h ↦ by simp [h])
      fun hm ↦ List.mem_of_mem_tail (mem_walkDirEdges_snd_mem_tail_support p hm)

private lemma mem_walkDirEdges_snd_mem_support {a b : V} (p : G.Walk a b) {e : V × V}
    (he : e ∈ walkDirEdges p) : e.2 ∈ p.support :=
  List.mem_of_mem_tail (mem_walkDirEdges_snd_mem_tail_support p he)

private lemma mem_walkDirEdges_snd_ne_start {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {e : V × V} (he : e ∈ walkDirEdges p) : e.2 ≠ a := fun hEq ↦
  hp.start_notMem_tail_support (hEq ▸ mem_walkDirEdges_snd_mem_tail_support p he)

private lemma exists_unique_walkDirEdges_succ :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → ∀ u ∈ p.support, u ≠ b →
      ∃! w : V, (u, w) ∈ walkDirEdges p
  | _, _, .nil, _, _, hu, hub => absurd (List.mem_singleton.mp hu) hub
  | a, _, .cons (v := c) _ p, hp, u, hu, hub => by
    have ha_not : a ∉ p.support := ((Walk.cons_isPath_iff _ _).mp hp).2
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨c, List.mem_cons_self, fun w hw ↦ (List.mem_cons.mp hw).elim
        (fun h ↦ (Prod.mk.inj h).2)
        (fun hw ↦ absurd (mem_walkDirEdges_fst_mem_support p hw) ha_not)⟩
    · have hua : u ≠ a := fun h ↦ ha_not (h ▸ hu)
      obtain ⟨w, hw1, hw2⟩ := exists_unique_walkDirEdges_succ p hp.of_cons u hu hub
      exact ⟨w, List.mem_cons_of_mem _ hw1, fun w' hw' ↦ (List.mem_cons.mp hw').elim
        (fun h ↦ absurd (Prod.mk.inj h).1 hua) (hw2 w')⟩

private lemma exists_unique_walkDirEdges_pred :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → ∀ v ∈ p.support, v ≠ a →
      ∃! u : V, (u, v) ∈ walkDirEdges p
  | _, _, .nil, _, _, hv, hva => absurd (List.mem_singleton.mp hv) hva
  | _, _, @Walk.cons _ _ a c _ _ p, hp, v, hv, hva => by
    have hvc : v ∈ p.support := (List.mem_cons.mp hv).resolve_left hva
    have hp_path : p.IsPath := hp.of_cons
    by_cases hEq : v = c
    · subst hEq
      exact ⟨a, List.mem_cons_self, fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ (Prod.mk.inj h).1)
        (fun hu ↦ absurd (mem_walkDirEdges_snd_mem_tail_support p hu)
          hp_path.start_notMem_tail_support)⟩
    · obtain ⟨u, hu1, hu2⟩ := exists_unique_walkDirEdges_pred p hp_path v hvc hEq
      exact ⟨u, List.mem_cons_of_mem _ hu1, fun u' hu' ↦ (List.mem_cons.mp hu').elim
        (fun h ↦ absurd (Prod.mk.inj h).2 hEq) (hu2 u')⟩

private lemma not_mem_walkDirEdges_end_fst :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → ∀ w : V, (b, w) ∉ walkDirEdges p
  | _, _, .nil, _, _ => by simp [walkDirEdges]
  | _, _, @Walk.cons _ _ _ _ _ _ p, hp, w => fun hmem ↦
    (List.mem_cons.mp hmem).elim
      (fun hEq ↦ ((Walk.cons_isPath_iff _ _).mp hp).2 ((Prod.mk.inj hEq).1 ▸ p.end_mem_support))
      (not_mem_walkDirEdges_end_fst p hp.of_cons w)

end WalkEdges

private lemma extract_paths_of_deg {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {E' : Finset (V × V)} (hE' : ∀ e ∈ E', G.Adj e.1 e.2)
    {z : V} {T' : Finset V} (hzT' : z ∉ T') (hin_z : inDeg E' z = 0)
    (hT' : ∀ t ∈ T', inDeg E' t = 1 ∧ outDeg E' t = 0)
    (hmid : ∀ v ∉ insert z T', (inDeg E' v = 0 ∧ outDeg E' v = 0) ∨
      (inDeg E' v = 1 ∧ outDeg E' v = 1)) :
    ∃ Q' : ∀ t ∈ T', G.Walk z t,
      (∀ (t : V) (ht : t ∈ T'), (Q' t ht).IsPath) ∧
      (∀ (t₁ : V) (ht₁ : t₁ ∈ T') (t₂ : V) (ht₂ : t₂ ∈ T'), t₁ ≠ t₂ →
        ∀ v ∈ (Q' t₁ ht₁).support, v ∈ (Q' t₂ ht₂).support → v = z) ∧
      (∀ (t : V) (ht : t ∈ T'), ∀ v ∈ (Q' t ht).support, v ≠ z → v ≠ t →
        v ∉ insert z T' ∧ inDeg E' v = 1 ∧ outDeg E' v = 1) := by
  have hout_le_one : ∀ v : V, v ≠ z → outDeg E' v ≤ 1 := fun v hvz ↦ by
    by_cases hvT : v ∈ T'
    · exact (hT' v hvT).2 ▸ Nat.zero_le 1
    · rcases hmid v (by simp [hvz, hvT]) with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  have hex : ∀ (t : V), t ∈ T' → ∃ p : G.Walk z t, p.IsPath ∧ (∀ e ∈ walkDirEdges p, e ∈ E') ∧
      (∀ v ∈ p.support, v ≠ z → v ≠ t →
        v ∉ insert z T' ∧ inDeg E' v = 1 ∧ outDeg E' v = 1) := fun t ht ↦ by
    have pred_not_mem : ∀ {v u : V} (acc : G.Walk v t),
        acc.IsPath → z ∉ acc.support → (∀ e ∈ walkDirEdges acc, e ∈ E') →
        (u, v) ∈ E' → u ∉ acc.support := fun {v u} acc hacc_path hz_not hacc_E huv hu_mem ↦ by
      rcases eq_or_ne u t with rfl | hut
      · exact not_mem_of_outDeg_eq_zero (hT' u ht).2 v huv
      · obtain ⟨w, hwu, -⟩ := exists_unique_walkDirEdges_succ acc hacc_path u hu_mem hut
        exact mem_walkDirEdges_snd_ne_start acc hacc_path hwu (eq_of_outDeg_le_one
          (hout_le_one u fun huz ↦ hz_not (huz ▸ hu_mem)) (hacc_E (u, w) hwu) huv)
    have build : ∀ (n : ℕ) (v : V) (acc : G.Walk v t),
        Fintype.card V - acc.support.length ≤ n → acc.IsPath → z ∉ acc.support →
        (∀ e ∈ walkDirEdges acc, e ∈ E') →
        (∀ w ∈ acc.support, w ≠ t → w ∉ insert z T' ∧ inDeg E' w = 1 ∧ outDeg E' w = 1) →
        v ≠ z → inDeg E' v = 1 →
        ∃ p : G.Walk z t, p.IsPath ∧ (∀ e ∈ walkDirEdges p, e ∈ E') ∧
          (∀ w ∈ p.support, w ≠ z → w ≠ t →
            w ∉ insert z T' ∧ inDeg E' w = 1 ∧ outDeg E' w = 1) := by
      intro n; induction n with
      | zero =>
        intro v acc hn hacc_path hz_not hacc_E _ _ hvin
        obtain ⟨u, huv, -⟩ := exists_unique_pred_of_inDeg_eq_one hvin
        have hlen := (hacc_path.cons (pred_not_mem acc hacc_path hz_not hacc_E huv)
          (h := hE' (u, v) huv)).support_nodup.length_le_card
        rw [Walk.support_cons, List.length_cons] at hlen
        have := hacc_path.support_nodup.length_le_card; omega
      | succ n ih =>
        intro v acc hn hacc_path hz_not hacc_E hacc_mid _ hvin
        obtain ⟨u, huv, -⟩ := exists_unique_pred_of_inDeg_eq_one hvin
        let acc' : G.Walk u t := Walk.cons (hE' (u, v) huv) acc
        have hacc'_path : acc'.IsPath :=
          hacc_path.cons (pred_not_mem acc hacc_path hz_not hacc_E huv)
        have hacc'_E : ∀ e ∈ walkDirEdges acc', e ∈ E' := fun e he ↦
          (List.mem_cons.mp he).elim (fun hEq ↦ hEq ▸ huv) (hacc_E e)
        by_cases huz : u = z
        · subst huz; exact ⟨acc', hacc'_path, hacc'_E,
            fun w hw hwz hwt ↦ hacc_mid w ((List.mem_cons.mp hw).resolve_left hwz) hwt⟩
        · have hu_out_pos : 0 < outDeg E' u :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, huv⟩⟩
          have hu_not_T' : u ∉ T' := fun huT ↦ by have := (hT' u huT).2; omega
          have hu_not_ins : u ∉ insert z T' := by simp [huz, hu_not_T']
          have hu_deg : inDeg E' u = 1 ∧ outDeg E' u = 1 :=
            (hmid u hu_not_ins).resolve_left fun ⟨_, h0⟩ ↦ by omega
          have hacc'_mid : ∀ w ∈ acc'.support, w ≠ t →
              w ∉ insert z T' ∧ inDeg E' w = 1 ∧ outDeg E' w = 1 := fun w hw hwt ↦
            (List.mem_cons.mp hw).elim (fun hEq ↦ hEq ▸ ⟨hu_not_ins, hu_deg⟩) (hacc_mid w · hwt)
          have hz_not' : z ∉ acc'.support := by
            rw [Walk.support_cons, List.mem_cons]; exact not_or.mpr ⟨Ne.symm huz, hz_not⟩
          have hsup : acc'.support.length = acc.support.length + 1 := by simp [acc']
          have hcard := hacc'_path.support_nodup.length_le_card
          exact ih u acc' (by omega) hacc'_path hz_not' hacc'_E hacc'_mid huz hu_deg.1
    exact build (Fintype.card V) t Walk.nil (Nat.sub_le _ _) Walk.IsPath.nil
      (by simp only [Walk.support_nil, List.mem_singleton]; exact fun h ↦ hzT' (h ▸ ht))
      (fun _ he ↦ by simp [walkDirEdges] at he)
      (fun w hw hwt ↦ absurd (List.mem_singleton.mp hw) hwt) (fun h ↦ hzT' (h ▸ ht)) (hT' t ht).1
  let Q' : ∀ t ∈ T', G.Walk z t := fun t ht ↦ (hex t ht).choose
  have hQ' := fun t (ht : t ∈ T') ↦ (hex t ht).choose_spec
  refine ⟨Q', fun t ht ↦ (hQ' t ht).1, fun t₁ ht₁ t₂ ht₂ ht₁₂ v hv1 hv2 ↦ ?_,
    fun t ht ↦ (hQ' t ht).2.2⟩
  by_contra hvz
  have hfollow : ∀ {a b : V} (p₁ : G.Walk a b) (p₂ : G.Walk a t₂),
      (∀ e ∈ walkDirEdges p₁, e ∈ E') → (∀ e ∈ walkDirEdges p₂, e ∈ E') →
      a ≠ z → b ∈ T' → t₂ ∈ T' → b = t₂ := by
    intro a b p₁; induction p₁ with
    | nil =>
      intro p₂ _ hp₂ _ haT _; cases p₂ with
      | nil => rfl
      | cons _ _ =>
        exact absurd (hp₂ _ List.mem_cons_self) (not_mem_of_outDeg_eq_zero (hT' _ haT).2 _)
    | @cons a c b _ p₁' ih =>
      intro p₂ hp₁ hp₂ haz hbT ht₂'; cases p₂ with
      | nil => exact absurd (hp₁ _ List.mem_cons_self) (not_mem_of_outDeg_eq_zero (hT' _ ht₂').2 _)
      | @cons _ c' _ _ p₂' =>
        obtain rfl : c = c' := eq_of_outDeg_le_one (hout_le_one a haz)
          (hp₁ _ List.mem_cons_self) (hp₂ _ List.mem_cons_self)
        have hc_ne_z : c ≠ z := fun hcz ↦
          not_mem_of_inDeg_eq_zero hin_z a (hcz ▸ hp₁ _ List.mem_cons_self)
        exact ih p₂' (fun e he ↦ hp₁ e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hp₂ e (List.mem_cons_of_mem _ he)) hc_ne_z hbT ht₂'
  exact ht₁₂ (hfollow ((Q' t₁ ht₁).dropUntil v hv1) ((Q' t₂ ht₂).dropUntil v hv2)
    (fun e he ↦ (hQ' t₁ ht₁).2.1 e (mem_walkDirEdges_dropUntil (Q' t₁ ht₁) hv1 he))
    (fun e he ↦ (hQ' t₂ ht₂).2.1 e (mem_walkDirEdges_dropUntil (Q' t₂ ht₂) hv2 he))
    hvz ht₁ ht₂)

end FlowExtraction

/-! ### 3. Vertex-Split Arc Encoding of a Fan -/

section FanSplitArcs

private def walkSplitArcs {V : Type*} [DecidableEq V] {G : SimpleGraph V} {z t : V}
    (p : G.Walk z t) : Finset ((V × Bool) × (V × Bool)) :=
  ((walkDirEdges p).toFinset.image fun e ↦ ((e.1, true), (e.2, false))) ∪
    ((p.support.toFinset.filter fun v ↦ v ≠ z ∧ v ≠ t).image fun v ↦ ((v, false), (v, true)))

private def fanSplitArcs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (z : V) (T : Finset V) (P : ∀ t ∈ T, G.Walk z t) : Finset ((V × Bool) × (V × Bool)) :=
  T.attach.biUnion fun t ↦ walkSplitArcs (P t.val t.property)

private abbrev SplitArcInv {V : Type*} [DecidableEq V] (G : SimpleGraph V) (z : V) (U : Finset V)
    (S : Finset ((V × Bool) × (V × Bool))) : Prop :=
  ∀ e ∈ S,
    (e.1.2 = true ∧ e.2.2 = false ∧ G.Adj e.1.1 e.2.1 ∧ e.1.1 ∉ U ∧ e.2.1 ≠ z) ∨
      (e.1.2 = false ∧ e.2.2 = true ∧ e.1.1 = e.2.1 ∧ e.1.1 ∉ insert z U)

section Membership

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {z : V} {U T : Finset V}
  {P : ∀ t ∈ T, G.Walk z t}

private lemma mem_fanSplitArcs_true_false {u v : V} :
    ((u, true), (v, false)) ∈ fanSplitArcs z T P ↔
      ∃ (t : V) (ht : t ∈ T), (u, v) ∈ walkDirEdges (P t ht) := by
  simp [fanSplitArcs, walkSplitArcs]

private lemma mem_fanSplitArcs_false_true {u v : V} :
    ((u, false), (v, true)) ∈ fanSplitArcs z T P ↔
      u = v ∧ ∃ (t : V) (ht : t ∈ T), u ∈ (P t ht).support ∧ u ≠ z ∧ u ≠ t := by
  simp only [fanSplitArcs, walkSplitArcs, mem_biUnion, mem_attach, true_and, Subtype.exists,
    mem_union, mem_image, List.mem_toFinset, Prod.mk.injEq, Bool.true_eq_false,
    and_false, false_and, exists_false, false_or, mem_filter, and_true]
  exact ⟨by rintro ⟨t, ht, _, ⟨hw, hwz, hwt⟩, rfl, rfl⟩; exact ⟨rfl, t, ht, hw, hwz, hwt⟩,
    by rintro ⟨rfl, t, ht, hu, huz, hut⟩; exact ⟨t, ht, u, ⟨hu, huz, hut⟩, rfl, rfl⟩⟩

private lemma not_mem_fanSplitArcs_true_true {u v : V} :
    ((u, true), (v, true)) ∉ fanSplitArcs z T P := by simp [fanSplitArcs, walkSplitArcs]

private lemma not_mem_fanSplitArcs_false_false {u v : V} :
    ((u, false), (v, false)) ∉ fanSplitArcs z T P := by simp [fanSplitArcs, walkSplitArcs]

private lemma fanSplitArcs_arc_cases
    (hP_path : ∀ (t : V) (ht : t ∈ T), (P t ht).IsPath)
    (hP_avoid : ∀ (t : V) (ht : t ∈ T), ∀ v ∈ (P t ht).support, v ≠ t → v ∉ U)
    {e : (V × Bool) × (V × Bool)} (he : e ∈ fanSplitArcs z T P) :
    (e.1.2 = true ∧ e.2.2 = false ∧ G.Adj e.1.1 e.2.1 ∧ e.1.1 ∉ U ∧ e.2.1 ≠ z ∧
        (e.2.1 ∈ U → e.2.1 ∈ T)) ∨
      (e.1.2 = false ∧ e.2.2 = true ∧ e.1.1 = e.2.1 ∧ e.1.1 ∉ insert z U) := by
  rcases e with ⟨⟨u, (_ | _)⟩, ⟨v, (_ | _)⟩⟩
  · exact absurd he not_mem_fanSplitArcs_false_false
  · obtain ⟨rfl, t, ht, hu, huz, hut⟩ := mem_fanSplitArcs_false_true.mp he
    exact Or.inr ⟨rfl, rfl, rfl, by simp [huz, hP_avoid t ht u hu hut]⟩
  · obtain ⟨t, ht, huv⟩ := mem_fanSplitArcs_true_false.mp he
    have hut : u ≠ t := fun hEq ↦
      not_mem_walkDirEdges_end_fst (P t ht) (hP_path t ht) v (hEq ▸ huv)
    have hvU : v ∈ U → v ∈ T := fun hv_in ↦
      if hvt : v = t then hvt ▸ ht
      else absurd hv_in (hP_avoid t ht v (mem_walkDirEdges_snd_mem_support (P t ht) huv) hvt)
    exact Or.inl ⟨rfl, rfl, mem_walkDirEdges_adj (P t ht) huv,
      hP_avoid t ht u (mem_walkDirEdges_fst_mem_support (P t ht) huv) hut,
      mem_walkDirEdges_snd_ne_start (P t ht) (hP_path t ht) huv, hvU⟩
  · exact absurd he not_mem_fanSplitArcs_true_true

private lemma fanSplitArcs_inv
    (hP_path : ∀ (t : V) (ht : t ∈ T), (P t ht).IsPath)
    (hP_avoid : ∀ (t : V) (ht : t ∈ T), ∀ v ∈ (P t ht).support, v ≠ t → v ∉ U) :
    SplitArcInv G z U (fanSplitArcs z T P) := fun _ he ↦
  (fanSplitArcs_arc_cases hP_path hP_avoid he).imp
    (fun ⟨h1, h2, h3, h4, h5, _⟩ ↦ ⟨h1, h2, h3, h4, h5⟩) id

end Membership

section SplitDegrees

private lemma card_filter_univ_eq_one {α : Type*} [Fintype α]
    {p : α → Prop} [DecidablePred p] (h : ∃! x : α, p x) :
    (Finset.univ.filter p).card = 1 := by
  classical
  obtain ⟨x, hx, huniq⟩ := h
  exact card_eq_one.mpr ⟨x, eq_singleton_iff_unique_mem.mpr
    ⟨mem_filter.mpr ⟨mem_univ x, hx⟩, fun y hy ↦ huniq y (mem_filter.mp hy).2⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {z : V} {U T : Finset V}
  {S : Finset ((V × Bool) × (V × Bool))}

omit [Fintype V] in
private lemma splitSet_swap_not_mem (hS : SplitArcInv G z U S)
    {e : (V × Bool) × (V × Bool)} (he : e ∈ S) : e.swap ∉ S := by
  intro hswap
  rcases hS e he with ⟨_, he2, hadj, _, _⟩ | ⟨_, he2, heq, _⟩ <;>
    rcases hS e.swap hswap with ⟨h1, _, hadj', _, _⟩ | ⟨h1, _, heq', _⟩
  · simp [he2] at h1
  · exact hadj.ne heq'.symm
  · exact hadj'.ne heq.symm
  · simp [he2] at h1

private lemma splitSet_outDeg_false (hS : SplitArcInv G z U S) (v : V) :
    outDeg S (v, false) = if ((v, false), (v, true)) ∈ S then 1 else 0 := by
  split_ifs with hmem
  · exact card_filter_univ_eq_one ⟨(v, true), hmem, fun ⟨w, b⟩ hw ↦
      (hS _ hw).elim (fun ⟨h1, _⟩ ↦ by simp at h1) (fun ⟨_, hb, hwEq, _⟩ ↦ Prod.ext hwEq.symm hb)⟩
  · rw [outDeg, card_eq_zero, filter_eq_empty_iff]; intro ⟨w, b⟩ _ hw
    rcases hS _ hw with ⟨h1, _⟩ | ⟨_, hb, hwEq, _⟩
    · simp at h1
    · dsimp only at hb hwEq; subst hb; subst hwEq; exact hmem hw

private lemma splitSet_inDeg_true (hS : SplitArcInv G z U S) (v : V) :
    inDeg S (v, true) = if ((v, false), (v, true)) ∈ S then 1 else 0 := by
  split_ifs with hmem
  · exact card_filter_univ_eq_one ⟨(v, false), hmem, fun ⟨u, b⟩ hu ↦
      (hS _ hu).elim (fun ⟨_, h2, _⟩ ↦ by simp at h2) (fun ⟨hb, _, huEq, _⟩ ↦ Prod.ext huEq hb)⟩
  · rw [inDeg, card_eq_zero, filter_eq_empty_iff]; intro ⟨u, b⟩ _ hu
    rcases hS _ hu with ⟨_, h2, _⟩ | ⟨hb, _, huEq, _⟩
    · simp at h2
    · dsimp only at hb huEq; subst hb; subst huEq; exact hmem hu

private lemma splitSet_outDeg_false_of_mem_insert (hS : SplitArcInv G z U S)
    {v : V} (hv : v ∈ insert z U) : outDeg S (v, false) = 0 := by
  rw [splitSet_outDeg_false hS v, ite_eq_right_iff]; intro hm
  exact (hS _ hm).elim (fun ⟨h1, _⟩ ↦ by simp at h1) (fun ⟨_, _, _, hvins⟩ ↦ absurd hv hvins)

private lemma splitSet_inDeg_true_of_mem_insert (hS : SplitArcInv G z U S)
    {v : V} (hv : v ∈ insert z U) : inDeg S (v, true) = 0 := by
  rw [splitSet_inDeg_true hS v, ite_eq_right_iff]; intro hm
  exact (hS _ hm).elim (fun ⟨h1, _⟩ ↦ by simp at h1) (fun ⟨_, _, _, hvins⟩ ↦ absurd hv hvins)

private lemma splitSet_inDeg_false_center (hS : SplitArcInv G z U S) :
    inDeg S (z, false) = 0 := by
  rw [inDeg, card_eq_zero, filter_eq_empty_iff]; intro x _ hx
  exact (hS _ hx).elim (fun ⟨_, _, _, _, hz⟩ ↦ hz rfl) (fun ⟨_, h2, _⟩ ↦ by simp at h2)

private lemma splitSet_outDeg_true_of_mem (hS : SplitArcInv G z U S) {u : V} (hu : u ∈ U) :
    outDeg S (u, true) = 0 := by
  rw [outDeg, card_eq_zero, filter_eq_empty_iff]; intro y _ hy
  exact (hS _ hy).elim (fun ⟨_, _, _, huU, _⟩ ↦ huU hu) (fun ⟨h1, _⟩ ↦ by simp at h1)

private lemma splitSet_proj_inDeg (hS : SplitArcInv G z U S) (v : V) :
    inDeg (Finset.univ.filter fun e : V × V ↦ ((e.1, true), (e.2, false)) ∈ S) v =
      inDeg S (v, false) := by
  have heq : (Finset.univ.filter fun x : V × Bool ↦ (x, (v, false)) ∈ S) =
      (Finset.univ.filter fun u : V ↦ ((u, true), (v, false)) ∈ S).image (·, true) := by
    ext ⟨u, b⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    refine ⟨fun hm ↦ ?_, by rintro ⟨_, hm, rfl, rfl⟩; exact hm⟩
    rcases hS _ hm with ⟨rfl, _⟩ | ⟨_, h2, _⟩
    · exact ⟨u, hm, rfl, rfl⟩
    · simp at h2
  rw [inDeg, inDeg, heq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp

private lemma splitSet_proj_outDeg (hS : SplitArcInv G z U S) (u : V) :
    outDeg (Finset.univ.filter fun e : V × V ↦ ((e.1, true), (e.2, false)) ∈ S) u =
      outDeg S (u, true) := by
  have heq : (Finset.univ.filter fun y : V × Bool ↦ ((u, true), y) ∈ S) =
      (Finset.univ.filter fun v : V ↦ ((u, true), (v, false)) ∈ S).image (·, false) := by
    ext ⟨v, b⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    refine ⟨fun hm ↦ ?_, by rintro ⟨_, hm, rfl, rfl⟩; exact hm⟩
    rcases hS _ hm with ⟨_, rfl, _⟩ | ⟨h1, _⟩
    · exact ⟨v, hm, rfl, rfl⟩
    · simp at h1
  rw [outDeg, outDeg, heq, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp

private lemma fanSplitArcs_excess (hzU : z ∉ U) (hTU : T ⊆ U) {P : ∀ t ∈ T, G.Walk z t}
    (hP_path : ∀ (t : V) (ht : t ∈ T), (P t ht).IsPath)
    (hP_disj : ∀ (t₁ : V) (ht₁ : t₁ ∈ T) (t₂ : V) (ht₂ : t₂ ∈ T), t₁ ≠ t₂ →
      ∀ v ∈ (P t₁ ht₁).support, v ∈ (P t₂ ht₂).support → v = z)
    (hP_avoid : ∀ (t : V) (ht : t ∈ T), ∀ v ∈ (P t ht).support, v ≠ t → v ∉ U)
    (x : V × Bool) :
    (outDeg (fanSplitArcs z T P) x : ℤ) - inDeg (fanSplitArcs z T P) x =
      if x = (z, true) then (T.card : ℤ)
      else if x.2 = false ∧ x.1 ∈ T then -1
      else 0 := by
  have hS := fanSplitArcs_inv hP_path hP_avoid
  have hin_of_mem : ∀ {v t : V} (ht : t ∈ T), v ∈ (P t ht).support → v ≠ z →
      inDeg (fanSplitArcs z T P) (v, false) = 1 := fun {v t} ht hvP hvz ↦ by
    obtain ⟨u, huv, hu_uniq⟩ := exists_unique_walkDirEdges_pred (P t ht) (hP_path t ht) v hvP hvz
    exact card_filter_univ_eq_one ⟨(u, true), mem_fanSplitArcs_true_false.mpr ⟨t, ht, huv⟩,
      fun ⟨w, b⟩ hw ↦ by
        cases b with
        | false => exact absurd hw not_mem_fanSplitArcs_false_false
        | true =>
          obtain ⟨t', ht', hwv⟩ := mem_fanSplitArcs_true_false.mp hw
          obtain rfl : t' = t := by
            by_contra hne
            exact hvz (hP_disj t' ht' t ht hne v
              (mem_walkDirEdges_snd_mem_support (P t' ht') hwv) hvP)
          exact Prod.ext (hu_uniq w hwv) rfl⟩
  rcases x with ⟨v, (_ | _)⟩
  · rcases eq_or_ne v z with rfl | hvz
    · simp [splitSet_outDeg_false_of_mem_insert hS (mem_insert_self v U),
        splitSet_inDeg_false_center hS, show v ∉ T from fun h ↦ hzU (hTU h)]
    · by_cases hvU : v ∈ U
      · have hout := splitSet_outDeg_false_of_mem_insert hS (mem_insert_of_mem hvU)
        by_cases hvT : v ∈ T
        · simp [hout, hin_of_mem hvT (Walk.end_mem_support _) hvz, hvT]
        · have hin : inDeg (fanSplitArcs z T P) (v, false) = 0 := by
            rw [inDeg, card_eq_zero, filter_eq_empty_iff]; intro x _ hx
            exact (fanSplitArcs_arc_cases hP_path hP_avoid hx).elim
              (fun ⟨_, _, _, _, _, hT⟩ ↦ hvT (hT hvU)) (fun ⟨_, h2, _⟩ ↦ by simp at h2)
          simp [hout, hin, hvT]
      · have hvT : v ∉ T := fun h ↦ hvU (hTU h)
        have hin : inDeg (fanSplitArcs z T P) (v, false) =
            outDeg (fanSplitArcs z T P) (v, false) := by
          rw [splitSet_outDeg_false hS v]
          by_cases hex : ∃ (t : V) (ht : t ∈ T), v ∈ (P t ht).support
          · obtain ⟨t, ht, hvP⟩ := hex
            have hmem : ((v, false), (v, true)) ∈ fanSplitArcs z T P :=
              mem_fanSplitArcs_false_true.mpr ⟨rfl, t, ht, hvP, hvz, fun hEq ↦ hvU (hEq ▸ hTU ht)⟩
            simp only [hmem, ↓reduceIte]; exact hin_of_mem ht hvP hvz
          · push Not at hex
            have hnot : ((v, false), (v, true)) ∉ fanSplitArcs z T P :=
              fun hm ↦ let ⟨_, t, ht, hvP, _, _⟩ := mem_fanSplitArcs_false_true.mp hm; hex t ht hvP
            simp only [hnot, ↓reduceIte]; rw [inDeg, card_eq_zero, filter_eq_empty_iff]
            rintro ⟨u, (_ | _)⟩ _ hm
            · exact not_mem_fanSplitArcs_false_false hm
            · obtain ⟨t, ht, huv⟩ := mem_fanSplitArcs_true_false.mp hm
              exact hex t ht (mem_walkDirEdges_snd_mem_support (P t ht) huv)
        simp [hin, hvT]
  · rcases eq_or_ne v z with rfl | hvz
    · have hout : outDeg (fanSplitArcs v T P) (v, true) = T.card := by
        have hex : ∀ t : {t // t ∈ T}, ∃! w : V, (v, w) ∈ walkDirEdges (P t.val t.property) :=
          fun t ↦ exists_unique_walkDirEdges_succ (P t.val t.property) (hP_path t.val t.property) v
            (Walk.start_mem_support _) (fun hEq ↦ hzU (hEq ▸ hTU t.property))
        let f : {t // t ∈ T} → V × Bool := fun t ↦ ((hex t).choose, false)
        have hf_spec := fun t : {t // t ∈ T} ↦ (hex t).choose_spec.1
        have hf_inj : Function.Injective f := fun t₁ t₂ hEq ↦ by
          have hw : (hex t₁).choose = (hex t₂).choose := (Prod.mk.inj hEq).1
          by_contra hne
          exact mem_walkDirEdges_snd_ne_start (P t₁.val t₁.property) (hP_path t₁.val t₁.property)
            (hf_spec t₁)
            (hP_disj t₁.val t₁.property t₂.val t₂.property (fun hv ↦ hne (Subtype.ext hv)) _
              (mem_walkDirEdges_snd_mem_support _ (hf_spec t₁))
              (hw ▸ mem_walkDirEdges_snd_mem_support _ (hf_spec t₂)))
        have hflt : (Finset.univ.filter fun y : V × Bool ↦ ((v, true), y) ∈ fanSplitArcs v T P) =
            T.attach.image f := by
          ext ⟨w, b⟩
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
          refine ⟨fun hmem ↦ ?_, fun ⟨t, ht, hEq⟩ ↦ ?_⟩
          · cases b with
            | false =>
              obtain ⟨t, ht, hzv⟩ := mem_fanSplitArcs_true_false.mp hmem
              exact ⟨t, ht, by simp [f, (hex ⟨t, ht⟩).choose_spec.2 w hzv]⟩
            | true => exact absurd hmem not_mem_fanSplitArcs_true_true
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact mem_fanSplitArcs_true_false.mpr ⟨t, ht, hf_spec ⟨t, ht⟩⟩
        rw [outDeg, hflt, card_image_of_injective _ hf_inj, card_attach]
      simp [hout, splitSet_inDeg_true_of_mem_insert hS (mem_insert_self v U)]
    · by_cases hvU : v ∈ U
      · simp [splitSet_outDeg_true_of_mem hS hvU,
          splitSet_inDeg_true_of_mem_insert hS (mem_insert_of_mem hvU), hvz]
      · have hout : outDeg (fanSplitArcs z T P) (v, true) =
            inDeg (fanSplitArcs z T P) (v, true) := by
          rw [splitSet_inDeg_true hS v]
          by_cases hex : ∃ (t : V) (ht : t ∈ T), v ∈ (P t ht).support
          · obtain ⟨t, ht, hvP⟩ := hex
            have hvt : v ≠ t := fun hEq ↦ hvU (hEq ▸ hTU ht)
            have hmem : ((v, false), (v, true)) ∈ fanSplitArcs z T P :=
              mem_fanSplitArcs_false_true.mpr ⟨rfl, t, ht, hvP, hvz, hvt⟩
            simp only [hmem, ↓reduceIte]
            obtain ⟨w, hwu, hw_uniq⟩ :=
              exists_unique_walkDirEdges_succ (P t ht) (hP_path t ht) v hvP hvt
            exact card_filter_univ_eq_one ⟨(w, false), mem_fanSplitArcs_true_false.mpr ⟨t, ht, hwu⟩,
              fun ⟨w', b⟩ hv' ↦ by
                cases b with
                | false =>
                  obtain ⟨t', ht', huv⟩ := mem_fanSplitArcs_true_false.mp hv'
                  obtain rfl : t' = t := by
                    by_contra hne
                    exact hvz (hP_disj t' ht' t ht hne v
                      (mem_walkDirEdges_fst_mem_support (P t' ht') huv) hvP)
                  exact Prod.ext (hw_uniq w' huv) rfl
                | true => exact absurd hv' not_mem_fanSplitArcs_true_true⟩
          · push Not at hex
            have hnot : ((v, false), (v, true)) ∉ fanSplitArcs z T P :=
              fun hm ↦ let ⟨_, t, ht, hvP, _, _⟩ := mem_fanSplitArcs_false_true.mp hm; hex t ht hvP
            simp only [hnot, ↓reduceIte]; rw [outDeg, card_eq_zero, filter_eq_empty_iff]
            rintro ⟨w, (_ | _)⟩ _ hm
            · obtain ⟨t, ht, huv⟩ := mem_fanSplitArcs_true_false.mp hm
              exact hex t ht (mem_walkDirEdges_fst_mem_support (P t ht) huv)
            · exact not_mem_fanSplitArcs_true_true hm
        simp [hout, hvz]

end SplitDegrees

end FanSplitArcs

/-! ### 4. Symmetric-Difference Fan Augmentation -/

section Augmentation

/-- **Fan Augmentation Theorem.** In a finite $k$-vertex-connected simple graph `G`, given a center
`z ∉ U` with `k ≤ U.card` and a family `Q` of pairwise internally disjoint `(z, U)` paths to a
terminal subset `T' ⊆ U` of cardinality `T'.card < k`, there exist a new terminal `w ∈ U \ T'` and
an augmented family `Q'` of pairwise internally disjoint `(z, U)` paths to `insert w T'`. -/
theorem IsVertexConnected.exists_fan_insert {V : Type*} {G : SimpleGraph V}
    [Finite V] [DecidableEq V] {k : ℕ} (hG : G.IsVertexConnected k)
    {z : V} {U T' : Finset V} (hzU : z ∉ U) (hU : k ≤ U.card)
    (hTU : T' ⊆ U) (hTk : T'.card < k)
    (Q : ∀ t ∈ T', G.Walk z t)
    (hQ_path : ∀ (t : V) (ht : t ∈ T'), (Q t ht).IsPath)
    (hQ_disj : ∀ (t₁ : V) (ht₁ : t₁ ∈ T') (t₂ : V) (ht₂ : t₂ ∈ T'), t₁ ≠ t₂ →
      ∀ v ∈ (Q t₁ ht₁).support, v ∈ (Q t₂ ht₂).support → v = z)
    (hQ_avoid : ∀ (t : V) (ht : t ∈ T'), ∀ v ∈ (Q t ht).support, v ≠ t → v ∉ U) :
    ∃ (w : V) (Q' : ∀ t ∈ insert w T', G.Walk z t),
      w ∈ U ∧ w ∉ T' ∧
      (∀ (t : V) (ht : t ∈ insert w T'), (Q' t ht).IsPath) ∧
      (∀ (t₁ : V) (ht₁ : t₁ ∈ insert w T') (t₂ : V) (ht₂ : t₂ ∈ insert w T'), t₁ ≠ t₂ →
        ∀ v ∈ (Q' t₁ ht₁).support, v ∈ (Q' t₂ ht₂).support → v = z) ∧
      (∀ (t : V) (ht : t ∈ insert w T'), ∀ v ∈ (Q' t ht).support, v ≠ t → v ∉ U) := by
  classical
  cases nonempty_fintype V
  -- Step 1: Obtain a `k`-fan `(u, P)` from `z` into `U` via Menger's fan lemma.
  obtain ⟨u, P, hu_inj, huU, hP_path, hP_avoid, hP_disj⟩ := hG.exists_fan hzU hU
  let T₂ : Finset V := Finset.univ.image u
  have hT₂U : T₂ ⊆ U := fun t ht ↦ let ⟨i, _, hi⟩ := mem_image.mp ht; hi ▸ huU i
  have hT₂_card : T₂.card = k := by
    rw [card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin]
  have hT₂_idx : ∀ t ∈ T₂, ∃ i : Fin k, u i = t := fun t ht ↦
    let ⟨i, _, hi⟩ := mem_image.mp ht; ⟨i, hi⟩
  let Q₂ : ∀ t ∈ T₂, G.Walk z t :=
    fun t ht ↦ (hT₂_idx t ht).choose_spec ▸ P (hT₂_idx t ht).choose
  have hQ₂_eq : ∀ (t : V) (ht : t ∈ T₂), ∃ i : Fin k, ∃ h : u i = t, Q₂ t ht = h ▸ P i :=
    fun t ht ↦ ⟨(hT₂_idx t ht).choose, (hT₂_idx t ht).choose_spec, rfl⟩
  have hQ₂_path : ∀ (t : V) (ht : t ∈ T₂), (Q₂ t ht).IsPath := fun t ht ↦ by
    obtain ⟨i, rfl, hEq⟩ := hQ₂_eq t ht; simpa [hEq] using hP_path i
  have hQ₂_avoid : ∀ (t : V) (ht : t ∈ T₂), ∀ v ∈ (Q₂ t ht).support, v ≠ t → v ∉ U :=
    fun t ht v hv hvt ↦ by
      obtain ⟨i, rfl, hEq⟩ := hQ₂_eq t ht; rw [hEq] at hv; exact hP_avoid i v hv hvt
  have hQ₂_disj : ∀ (t₁ : V) (ht₁ : t₁ ∈ T₂) (t₂ : V) (ht₂ : t₂ ∈ T₂), t₁ ≠ t₂ →
      ∀ v ∈ (Q₂ t₁ ht₁).support, v ∈ (Q₂ t₂ ht₂).support → v = z :=
    fun t₁ ht₁ t₂ ht₂ hne v hv1 hv2 ↦ by
      obtain ⟨i₁, rfl, hEq₁⟩ := hQ₂_eq t₁ ht₁; obtain ⟨i₂, rfl, hEq₂⟩ := hQ₂_eq t₂ ht₂
      rw [hEq₁] at hv1; rw [hEq₂] at hv2; exact hP_disj (fun h ↦ hne (congrArg u h)) v hv1 hv2
  -- Step 2: Build split arc sets `A₁` (for `T'`) and `A₂` (for `T₂`).
  let A₁ := fanSplitArcs z T' Q
  let A₂ := fanSplitArcs z T₂ Q₂
  have hA₁_ex := fanSplitArcs_excess hzU hTU hQ_path hQ_disj hQ_avoid
  have hA₂_ex := fanSplitArcs_excess hzU hT₂U hQ₂_path hQ₂_disj hQ₂_avoid
  have hA₁₂_inv : SplitArcInv G z U (A₁ ∪ A₂) := fun e he ↦
    (mem_union.mp he).elim
      (fanSplitArcs_inv hQ_path hQ_avoid e)
      (fanSplitArcs_inv hQ₂_path hQ₂_avoid e)
  -- Step 3: Form the symmetric-difference residual digraph `D_arcs = F_arcs ∪ B_arcs`.
  let F_arcs := A₂ \ A₁
  let B_arcs := (A₁ \ A₂).image Prod.swap
  have hFB_disj : Disjoint F_arcs B_arcs := Finset.disjoint_left.mpr fun _ heF heB ↦ by
    obtain ⟨e', he', rfl⟩ := mem_image.mp heB
    exact splitSet_swap_not_mem hA₁₂_inv
      (mem_union_left _ (mem_sdiff.mp he').1) (mem_union_right _ (mem_sdiff.mp heF).1)
  let D_arcs := F_arcs ∪ B_arcs
  have hD_excess : ∀ x : V × Bool, (outDeg D_arcs x : ℤ) - inDeg D_arcs x =
      ((outDeg A₂ x : ℤ) - inDeg A₂ x) - ((outDeg A₁ x : ℤ) - inDeg A₁ x) := fun x ↦ by
    have ho₁ := outDeg_sdiff_add_inter A₁ A₂ x; have ho₂ := outDeg_sdiff_add_inter A₂ A₁ x
    have hi₁ := inDeg_sdiff_add_inter A₁ A₂ x; have hi₂ := inDeg_sdiff_add_inter A₂ A₁ x
    rw [inter_comm A₂ A₁] at ho₂ hi₂
    simp only [D_arcs, outDeg_union_disjoint hFB_disj, inDeg_union_disjoint hFB_disj,
      B_arcs, outDeg_image_swap, inDeg_image_swap, F_arcs]
    omega
  -- Step 4: Reachability cut-sum from `(z, true)` locates a reachable `(w, false)` in `U \ T'`.
  let D : V × Bool → V × Bool → Prop := fun x y ↦ (x, y) ∈ D_arcs
  let R : Finset (V × Bool) := Finset.univ.filter fun x ↦ Nonempty (DWalk D (z, true) x)
  have hzR : (z, true) ∈ R := mem_filter.mpr ⟨mem_univ _, ⟨.nil _⟩⟩
  have hR_closed : ∀ x ∈ R, ∀ y : V × Bool, (x, y) ∈ D_arcs → y ∈ R := fun x hx y hxy ↦
    let ⟨_, ⟨wx⟩⟩ := mem_filter.mp hx; mem_filter.mpr ⟨mem_univ _, ⟨wx.snoc hxy⟩⟩
  have hreach_sink : ∃ w ∈ U \ T', (w, false) ∈ R := by
    by_contra hnone; push Not at hnone
    have hnonneg : ∀ x ∈ R, 0 ≤ (outDeg D_arcs x : ℤ) - inDeg D_arcs x := fun x hxR ↦ by
      rw [hD_excess x, hA₂_ex x, hA₁_ex x]
      split_ifs with hxz h₂ h₁ h₁'
      all_goals try omega
      rcases x with ⟨w, b⟩; rcases h₂ with ⟨rfl, hw₂⟩
      exact absurd hxR (hnone w (mem_sdiff.mpr ⟨hT₂U hw₂, fun hwT ↦ h₁ ⟨rfl, hwT⟩⟩))
    have hz_pos : 1 ≤ (outDeg D_arcs (z, true) : ℤ) - inDeg D_arcs (z, true) := by
      rw [hD_excess (z, true), hA₂_ex (z, true), hA₁_ex (z, true)]
      simp only [ite_true, hT₂_card]; omega
    have hsum_pos : (1 : ℤ) ≤ ∑ x ∈ R, ((outDeg D_arcs x : ℤ) - inDeg D_arcs x) :=
      hz_pos.trans (single_le_sum hnonneg hzR)
    have hsum_le_nat := sum_outDeg_le_sum_inDeg_of_closed D_arcs R hR_closed
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at hsum_pos; omega
  -- Step 5: Choose a shortest augmenting `DWalk` `W` from `(z, true)` to `(w, false)`.
  obtain ⟨w, hw_sdiff, hwR⟩ := hreach_sink
  obtain ⟨hwU, hwT'⟩ := mem_sdiff.mp hw_sdiff
  have hex_len : ∃ n : ℕ, ∃ W : DWalk D (z, true) (w, false), W.length = n :=
    let ⟨_, ⟨W₀⟩⟩ := mem_filter.mp hwR; ⟨W₀.length, W₀, rfl⟩
  let W : DWalk D (z, true) (w, false) := (Nat.find_spec hex_len).choose
  have hW_nd : W.support.Nodup := W.nodup_of_min fun W' ↦ by
    rw [(Nat.find_spec hex_len).choose_spec]; exact Nat.find_min' hex_len ⟨W', rfl⟩
  have hEW_nd : W.edges.Nodup := W.edges_nodup_of_support_nodup hW_nd
  -- Step 6: Augment `A₁` along `W` to obtain `A'`.
  let EW := W.edges.toFinset
  let EW_fwd := EW.filter (· ∈ F_arcs)
  let EW_bwd := EW.filter (· ∈ B_arcs)
  have hEW_disj : Disjoint EW_fwd EW_bwd :=
    hFB_disj.mono (fun _ h ↦ (mem_filter.mp h).2) (fun _ h ↦ (mem_filter.mp h).2)
  have hEW_union : EW_fwd ∪ EW_bwd = EW := by
    ext e; simp only [EW_fwd, EW_bwd, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦
      (mem_union.mp (W.mem_edges_rel (List.mem_toFinset.mp he))).imp (⟨he, ·⟩) (⟨he, ·⟩)⟩
  let EW_cancel := EW_bwd.image Prod.swap
  have hcancel_sub : EW_cancel ⊆ A₁ := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    obtain ⟨e'', he'', hEq⟩ := mem_image.mp (mem_filter.mp he').2
    exact (show e'.swap = e'' by rw [← hEq, Prod.swap_swap]) ▸ (mem_sdiff.mp he'').1
  let A' := (A₁ \ EW_cancel) ∪ EW_fwd
  have hA'_disj : Disjoint (A₁ \ EW_cancel) EW_fwd := Finset.disjoint_left.mpr
    fun _ he₁ he₂ ↦ (mem_sdiff.mp (mem_filter.mp he₂).2).2 (mem_sdiff.mp he₁).1
  have hA'_inv : SplitArcInv G z U A' := fun e he ↦ hA₁₂_inv e <|
    (mem_union.mp he).elim (fun h₁ ↦ mem_union_left _ (mem_sdiff.mp h₁).1)
      (fun h₂ ↦ mem_union_right _ (mem_sdiff.mp (mem_filter.mp h₂).2).1)
  have hA'_excess : ∀ x : V × Bool, (outDeg A' x : ℤ) - inDeg A' x =
      ((outDeg A₁ x : ℤ) - inDeg A₁ x) + ((outDeg EW x : ℤ) - inDeg EW x) := fun x ↦ by
    have ho' : outDeg A' x = _ := outDeg_union_disjoint hA'_disj x
    have hi' : inDeg A' x = _ := inDeg_union_disjoint hA'_disj x
    have hoc := outDeg_sdiff_add_of_subset hcancel_sub x
    have hic := inDeg_sdiff_add_of_subset hcancel_sub x
    have ho_sw : outDeg EW_cancel x = _ := outDeg_image_swap EW_bwd x
    have hi_sw : inDeg EW_cancel x = _ := inDeg_image_swap EW_bwd x
    have ho_ew : outDeg EW x = outDeg EW_fwd x + outDeg EW_bwd x := by
      rw [← hEW_union, outDeg_union_disjoint hEW_disj]
    have hi_ew : inDeg EW x = inDeg EW_fwd x + inDeg EW_bwd x := by
      rw [← hEW_union, inDeg_union_disjoint hEW_disj]
    omega
  have hzw_ne : (z, true) ≠ (w, false) := by simp
  have hEW_excess : ∀ x : V × Bool, (outDeg EW x : ℤ) - inDeg EW x =
      if x = (z, true) then 1 else if x = (w, false) then -1 else 0 := fun x ↦ by
    rw [outDeg_toFinset_of_nodup hEW_nd x, inDeg_toFinset_of_nodup hEW_nd x]
    have hcnt := W.edges_countP_of_support_nodup hW_nd x
    by_cases hxz : x = (z, true)
    · subst hxz; obtain ⟨h2, h1⟩ := hcnt.1 rfl hzw_ne; simp [h1, h2]
    · by_cases hxw : x = (w, false)
      · subst hxw; obtain ⟨h2, h1⟩ := hcnt.2.1 rfl hzw_ne.symm; simp [hzw_ne.symm, h1, h2]
      · simp [hxz, hxw, hcnt.2.2 hxz hxw]
  -- Step 7: Project `A'` to `E' : Finset (V × V)` and extract the augmented `(z, U)`-fan.
  let E' : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ ((e.1, true), (e.2, false)) ∈ A'
  have hE'_adj : ∀ e ∈ E', G.Adj e.1 e.2 := fun e he ↦
    (hA'_inv _ (mem_filter.mp he).2).elim (fun ⟨_, _, hadj, _⟩ ↦ hadj) (fun ⟨h1, _⟩ ↦ by simp at h1)
  have hz_ins : z ∉ insert w T' := fun h ↦
    (mem_insert.mp h).elim (fun hEq ↦ hzU (hEq ▸ hwU)) (fun hzT ↦ hzU (hTU hzT))
  have hin_E'_z : inDeg E' z = 0 := by
    rw [splitSet_proj_inDeg hA'_inv z, splitSet_inDeg_false_center hA'_inv]
  have hout_E'_U : ∀ u ∈ U, outDeg E' u = 0 := fun u hu ↦ by
    rw [splitSet_proj_outDeg hA'_inv u, splitSet_outDeg_true_of_mem hA'_inv hu]
  have hT_new_deg : ∀ t ∈ insert w T', inDeg E' t = 1 ∧ outDeg E' t = 0 := fun t ht ↦ by
    have htU : t ∈ U := (mem_insert.mp ht).elim (· ▸ hwU) (hTU ·)
    refine ⟨?_, hout_E'_U t htU⟩
    rw [splitSet_proj_inDeg hA'_inv t]
    have hex := hA'_excess (t, false)
    rw [hA₁_ex (t, false), hEW_excess (t, false),
      splitSet_outDeg_false_of_mem_insert hA'_inv (mem_insert_of_mem htU)] at hex
    rcases mem_insert.mp ht with rfl | ht'
    · simp [hwT'] at hex; omega
    · simp [ht', show t ≠ w from fun hEq ↦ hwT' (hEq ▸ ht')] at hex; omega
  have hmid_deg : ∀ v ∉ insert z (insert w T'),
      (inDeg E' v = 0 ∧ outDeg E' v = 0) ∨ (inDeg E' v = 1 ∧ outDeg E' v = 1) := fun v hv ↦ by
    have hvz : v ≠ z := fun h ↦ hv (mem_insert.mpr (Or.inl h))
    have hv_ins : v ∉ insert w T' := fun h ↦ hv (mem_insert.mpr (Or.inr h))
    have hvw : v ≠ w := fun h ↦ hv_ins (mem_insert.mpr (Or.inl h))
    have hvT' : v ∉ T' := fun h ↦ hv_ins (mem_insert.mpr (Or.inr h))
    rw [splitSet_proj_inDeg hA'_inv v, splitSet_proj_outDeg hA'_inv v]
    have hex_f : (outDeg A' (v, false) : ℤ) - inDeg A' (v, false) = 0 := by
      rw [hA'_excess, hA₁_ex, hEW_excess]; simp [hvT', hvw]
    by_cases hvU : v ∈ U
    · rw [splitSet_outDeg_false_of_mem_insert hA'_inv (mem_insert_of_mem hvU)] at hex_f
      exact Or.inl ⟨by omega, splitSet_outDeg_true_of_mem hA'_inv hvU⟩
    · have hout_f := splitSet_outDeg_false hA'_inv v
      have hin_t := splitSet_inDeg_true hA'_inv v
      have hex_t : (outDeg A' (v, true) : ℤ) - inDeg A' (v, true) = 0 := by
        rw [hA'_excess, hA₁_ex, hEW_excess]; simp [hvz]
      by_cases hm : ((v, false), (v, true)) ∈ A' <;>
        simp only [hm, ↓reduceIte] at hout_f hin_t
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
  obtain ⟨Q', hQs_path, hQs_disj, hQs_mid⟩ :=
    extract_paths_of_deg hE'_adj hz_ins hin_E'_z hT_new_deg hmid_deg
  refine ⟨w, Q', hwU, hwT', hQs_path, hQs_disj, fun t ht v hv hvt ↦ ?_⟩
  rcases eq_or_ne v z with rfl | hvz
  · exact hzU
  · intro hvU; have := (hQs_mid t ht v hv hvz hvt).2.2; have := hout_E'_U v hvU; omega

/-- **Fan Extension Theorem.** In a finite $k$-vertex-connected simple graph `G`, any family `Q` of
pairwise internally disjoint `(z, U)` paths to a terminal subset `T' ⊆ U` of cardinality
`T'.card ≤ k` (with `z ∉ U` and `k ≤ U.card`) extends to a `k`-fan `Q'` on a terminal subset `T`
satisfying `T' ⊆ T ⊆ U` and `T.card = k`. -/
theorem IsVertexConnected.exists_fan_extend {V : Type*} {G : SimpleGraph V}
    [Finite V] {k : ℕ} (hG : G.IsVertexConnected k)
    {z : V} {U T' : Finset V} (hzU : z ∉ U) (hU : k ≤ U.card)
    (hTU : T' ⊆ U) (hTk : T'.card ≤ k)
    (Q : ∀ t ∈ T', G.Walk z t)
    (hQ_path : ∀ (t : V) (ht : t ∈ T'), (Q t ht).IsPath)
    (hQ_disj : ∀ (t₁ : V) (ht₁ : t₁ ∈ T') (t₂ : V) (ht₂ : t₂ ∈ T'), t₁ ≠ t₂ →
      ∀ v ∈ (Q t₁ ht₁).support, v ∈ (Q t₂ ht₂).support → v = z)
    (hQ_avoid : ∀ (t : V) (ht : t ∈ T'), ∀ v ∈ (Q t ht).support, v ≠ t → v ∉ U) :
    ∃ (T : Finset V) (Q' : ∀ t ∈ T, G.Walk z t),
      T' ⊆ T ∧ T ⊆ U ∧ T.card = k ∧
      (∀ (t : V) (ht : t ∈ T), (Q' t ht).IsPath) ∧
      (∀ (t₁ : V) (ht₁ : t₁ ∈ T) (t₂ : V) (ht₂ : t₂ ∈ T), t₁ ≠ t₂ →
        ∀ v ∈ (Q' t₁ ht₁).support, v ∈ (Q' t₂ ht₂).support → v = z) ∧
      (∀ (t : V) (ht : t ∈ T), ∀ v ∈ (Q' t ht).support, v ≠ t → v ∉ U) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k - T'.card = d := ⟨_, rfl⟩
  induction d generalizing T' with
  | zero => exact ⟨T', Q, Subset.rfl, hTU, by omega, hQ_path, hQ_disj, hQ_avoid⟩
  | succ d ih =>
    obtain ⟨w, P₁, hwU, hwS, hP₁_path, hP₁_disj, hP₁_avoid⟩ :=
      hG.exists_fan_insert hzU hU hTU (by omega) Q hQ_path hQ_disj hQ_avoid
    have hcard_ins : (insert w T').card = T'.card + 1 := card_insert_of_notMem hwS
    obtain ⟨T, Q', hST, hTU', hTcard, hQ'_path, hQ'_disj, hQ'_avoid⟩ :=
      ih (insert_subset hwU hTU) (by omega) P₁ hP₁_path hP₁_disj hP₁_avoid (by omega)
    exact ⟨T, Q', (subset_insert w T').trans hST, hTU', hTcard, hQ'_path, hQ'_disj, hQ'_avoid⟩

end Augmentation

/-! ### 5. Concrete Non-Vacuity and Rerouting Witnesses -/

section Witnesses

/-- Concrete witness on $K_4$: `SimpleGraph.IsVertexConnected.exists_fan_extend` extends a $1$-fan
from `0 : Fin 4` to `{1}` inside `U = {1, 2, 3}` into a $3$-fan covering all of `{1, 2, 3}`. -/
theorem exists_fan_extend_top_fin_four :
    ∃ Q' : ∀ t ∈ ({1, 2, 3} : Finset (Fin 4)), (⊤ : SimpleGraph (Fin 4)).Walk 0 t,
      (∀ (t : Fin 4) (ht : t ∈ ({1, 2, 3} : Finset (Fin 4))), (Q' t ht).IsPath) ∧
      (∀ (t₁ : Fin 4) (ht₁ : t₁ ∈ ({1, 2, 3} : Finset (Fin 4)))
        (t₂ : Fin 4) (ht₂ : t₂ ∈ ({1, 2, 3} : Finset (Fin 4))), t₁ ≠ t₂ →
        ∀ v ∈ (Q' t₁ ht₁).support, v ∈ (Q' t₂ ht₂).support → v = 0) ∧
      (∀ (t : Fin 4) (ht : t ∈ ({1, 2, 3} : Finset (Fin 4))),
        ∀ v ∈ (Q' t ht).support, v ≠ t → v ∉ ({1, 2, 3} : Finset (Fin 4))) := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hG : G.IsVertexConnected 3 := by
    rw [isVertexConnected_top_iff]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
  let U : Finset (Fin 4) := {1, 2, 3}
  let T' : Finset (Fin 4) := {1}
  let Q : ∀ t ∈ T', G.Walk 0 t := fun t ht ↦
    mem_singleton.mp ht ▸ Walk.cons (by simp [G] : G.Adj 0 1) Walk.nil
  have hQ_path : ∀ (t : Fin 4) (ht : t ∈ T'), (Q t ht).IsPath := fun t ht ↦ by
    obtain rfl := mem_singleton.mp ht; exact Walk.IsPath.nil.cons (by simp)
  have hQ_disj : ∀ (t₁ : Fin 4) (ht₁ : t₁ ∈ T') (t₂ : Fin 4) (ht₂ : t₂ ∈ T'), t₁ ≠ t₂ →
      ∀ v ∈ (Q t₁ ht₁).support, v ∈ (Q t₂ ht₂).support → v = 0 := fun _ ht₁ _ ht₂ hne ↦
    absurd ((mem_singleton.mp ht₁).trans (mem_singleton.mp ht₂).symm) hne
  have hQ_avoid : ∀ (t : Fin 4) (ht : t ∈ T'), ∀ v ∈ (Q t ht).support, v ≠ t → v ∉ U :=
    fun t ht v hv hvt ↦ by
      obtain rfl := mem_singleton.mp ht
      simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> first | decide | exact absurd rfl hvt
  obtain ⟨T, Q', _, hTU, hTcard, hQ'_path, hQ'_disj, hQ'_avoid⟩ :=
    hG.exists_fan_extend (z := 0) (U := U) (T' := T') (by decide) (by decide)
      (by decide) (by decide) Q hQ_path hQ_disj hQ_avoid
  obtain rfl : T = U := eq_of_subset_of_card_le hTU (by rw [hTcard]; decide)
  exact ⟨Q', hQ'_path, hQ'_disj, hQ'_avoid⟩

/-- Concrete rerouting witness on the $2$-vertex-connected diamond graph $G = K_4 - \{0, 2\}$:
starting from center `0`, target set `U = {2, 3}`, and the initial $1$-fan `0 → 1 → 3` to `T' = {3}`
whose internal vertex `1` blocks every `U`-avoiding walk from `0` to `2` (so greedy path addition
without rerouting is impossible), `SimpleGraph.IsVertexConnected.exists_fan_insert` reroutes to
produce a valid $2$-fan to `{2, 3}`. -/
theorem exists_fan_insert_diamond_reroute :
    let G : SimpleGraph (Fin 4) := ⊤ \ SimpleGraph.edge 0 2
    (∀ p : G.Walk 0 2,
      (∀ v ∈ p.support, v ≠ 2 → v ∉ ({2, 3} : Finset (Fin 4))) → (1 : Fin 4) ∈ p.support) ∧
    ∃ Q' : ∀ t ∈ ({2, 3} : Finset (Fin 4)), G.Walk 0 t,
      (∀ (t : Fin 4) (ht : t ∈ ({2, 3} : Finset (Fin 4))), (Q' t ht).IsPath) ∧
      (∀ (t₁ : Fin 4) (ht₁ : t₁ ∈ ({2, 3} : Finset (Fin 4)))
        (t₂ : Fin 4) (ht₂ : t₂ ∈ ({2, 3} : Finset (Fin 4))), t₁ ≠ t₂ →
        ∀ v ∈ (Q' t₁ ht₁).support, v ∈ (Q' t₂ ht₂).support → v = 0) ∧
      (∀ (t : Fin 4) (ht : t ∈ ({2, 3} : Finset (Fin 4))),
        ∀ v ∈ (Q' t ht).support, v ≠ t → v ∉ ({2, 3} : Finset (Fin 4))) := by
  classical
  intro G
  have hadj_one : ∀ x : Fin 4, x ≠ 1 → G.Adj 1 x := fun x hx ↦ by
    fin_cases x <;> simp [G, SimpleGraph.edge_adj] at hx ⊢
  have hadj_three : ∀ x : Fin 4, x ≠ 3 → G.Adj 3 x := fun x hx ↦ by
    fin_cases x <;> simp [G, SimpleGraph.edge_adj] at hx ⊢
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · cases p with
    | @cons _ w _ h0w q =>
      have hw_sup : w ∈ (Walk.cons h0w q).support := by simp
      fin_cases w
      · exact absurd rfl h0w.ne
      · exact hw_sup
      · simp [G, SimpleGraph.edge_adj] at h0w
      · exact absurd (by decide : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))
          (hp 3 hw_sup (by decide))
  · have hG : G.IsVertexConnected 2 := by
      rw [isVertexConnected_iff]
      refine ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun s hs ↦ ?_⟩
      have hnot_both : ¬((1 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := fun ⟨h1, h3⟩ ↦ by
        have hle : (2 : ℕ∞) ≤ s.encard := by
          rw [← Set.encard_pair (by decide : (1 : Fin 4) ≠ 3)]
          exact Set.encard_le_encard fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
        exact not_lt_of_ge hle hs
      obtain ⟨c, hcs, hc_adj⟩ : ∃ c : Fin 4, c ∉ s ∧ ∀ x : Fin 4, x ≠ c → G.Adj c x :=
        if h1 : (1 : Fin 4) ∈ s then ⟨3, fun h3 ↦ hnot_both ⟨h1, h3⟩, hadj_three⟩
        else ⟨1, h1, hadj_one⟩
      intro ⟨x, hxs⟩ ⟨y, hys⟩
      have hrc : ∀ (u : Fin 4) (hus : u ∈ sᶜ), (G.induce sᶜ).Reachable ⟨c, hcs⟩ ⟨u, hus⟩ :=
        fun u _ ↦ (eq_or_ne u c).elim (fun h ↦ by subst h; exact Reachable.rfl)
          (fun huc ↦ Adj.reachable (hc_adj u huc))
      exact (hrc x hxs).symm.trans (hrc y hys)
    let U : Finset (Fin 4) := {2, 3}
    let T' : Finset (Fin 4) := {3}
    have h01 : G.Adj 0 1 := (hadj_one 0 (by decide)).symm
    let Q : ∀ t ∈ T', G.Walk 0 t := fun t ht ↦
      mem_singleton.mp ht ▸ Walk.cons h01 (Walk.cons (hadj_one 3 (by decide)) Walk.nil)
    have hQ_path : ∀ (t : Fin 4) (ht : t ∈ T'), (Q t ht).IsPath := fun t ht ↦ by
      obtain rfl := mem_singleton.mp ht; exact (Walk.IsPath.nil.cons (by simp)).cons (by simp)
    have hQ_disj : ∀ (t₁ : Fin 4) (ht₁ : t₁ ∈ T') (t₂ : Fin 4) (ht₂ : t₂ ∈ T'), t₁ ≠ t₂ →
        ∀ v ∈ (Q t₁ ht₁).support, v ∈ (Q t₂ ht₂).support → v = 0 := fun _ ht₁ _ ht₂ hne ↦
      absurd ((mem_singleton.mp ht₁).trans (mem_singleton.mp ht₂).symm) hne
    have hQ_avoid : ∀ (t : Fin 4) (ht : t ∈ T'), ∀ v ∈ (Q t ht).support, v ≠ t → v ∉ U :=
      fun t ht v hv hvt ↦ by
        obtain rfl := mem_singleton.mp ht
        simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> first | decide | exact absurd rfl hvt
    obtain ⟨w, Q', hwU, hwT', hQ'_path, hQ'_disj, hQ'_avoid⟩ :=
      hG.exists_fan_insert (z := 0) (U := U) (T' := T') (by decide) (by decide)
        (by decide) (by decide) Q hQ_path hQ_disj hQ_avoid
    have hw_eq : w = 2 := by fin_cases w <;> simp_all [U, T']
    subst hw_eq
    exact ⟨Q', hQ'_path, hQ'_disj, hQ'_avoid⟩

end Witnesses

end SimpleGraph
