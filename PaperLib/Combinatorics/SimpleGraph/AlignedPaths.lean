/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Aligned and Internally Disjoint Walks in Simple Graphs

Given two walks `P'` and `P` sharing a common origin `x` in a simple graph `G`, `P'` is
*aligned with* `P` (`SimpleGraph.Walk.IsAlignedWith`) when any two vertices of `P'` appearing in
`P` in the order `u` before `v` (`[u, v] <+ P.support`) also appear in `P'` in the order `u`
before `v` (`[u, v] <+ P'.support`). Two walks `p` and `q` with arbitrary endpoints are
*internally disjoint* (`SimpleGraph.Walk.AreInternallyDisjoint`) when their edge lists are
disjoint and any shared vertex is an endpoint of both walks.

On any `2`-vertex-connected simple graph (with no finiteness or decidability assumptions on the
vertex type), every path `P` from `x` to `y` and every target vertex `z` admit an `x`–`z` path
`P₁` and an `x`–`y` path `P₂` that are internally disjoint and both aligned with `P`
(`SimpleGraph.IsVertexConnected.exists_aligned_internallyDisjoint_paths`).

## Main declarations

* `SimpleGraph.Walk.IsAlignedWith`: alignment of walks sharing a common origin
  (`isAlignedWith_def`, `IsAlignedWith.rfl`, `IsAlignedWith.refl`, `isAlignedWith_nil_left`,
  `isAlignedWith_nil_right`, `IsPath.isAlignedWith_iff_idxOf`, `IsPath.isAlignedWith_comm`,
  `isAlignedWith_reverse_iff`, `isAlignedWith_map_iff`, `IsAlignedWith.map`,
  `SimpleGraph.Iso.isAlignedWith_iff`).
* `SimpleGraph.Walk.AreInternallyDisjoint`: endpoint-general internal disjointness of walks
  (`areInternallyDisjoint_def`, `AreInternallyDisjoint.symm`, `areInternallyDisjoint_comm`,
  `areInternallyDisjoint_nil_left`, `areInternallyDisjoint_nil_right`,
  `areInternallyDisjoint_of_ne_iff`, `IsPath.areInternallyDisjoint_iff`,
  `areInternallyDisjoint_map_iff`, `AreInternallyDisjoint.map`,
  `SimpleGraph.Iso.areInternallyDisjoint_iff`).
* `SimpleGraph.IsVertexConnected.exists_aligned_internallyDisjoint_paths`,
  `SimpleGraph.exists_aligned_internallyDisjoint_paths_top_fin_four`.

## References

* Alexandr Kostochka, Ruth Luo, Grace McCourt, *On a property of $2$-connected graphs and
  Dirac's Theorem*, arXiv:2212.06897 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace SimpleGraph

section ListHelpers
variable {α : Type*}

private lemma two_sublist_or_swap_of_mem {l : List α} {u v : α} (hu : u ∈ l) (hv : v ∈ l)
    (huv : u ≠ v) : [u, v] <+ l ∨ [v, u] <+ l := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with rfl | hut <;> rcases List.mem_cons.mp hv with rfl | hvt
    · exact absurd rfl huv
    · exact .inl (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hvt))
    · exact .inr (List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hut))
    · exact (ih hut hvt).imp (·.trans (List.sublist_cons_self a t))
        (·.trans (List.sublist_cons_self a t))

private lemma ne_of_two_sublist_of_nodup {l : List α} (hl : l.Nodup) {u v : α}
    (h : [u, v] <+ l) : u ≠ v := fun heq ↦ absurd (hl.sublist (heq ▸ h)) (by simp)

private lemma two_sublist_cons_of_ne {a u v : α} {t : List α} (h : [u, v] <+ a :: t)
    (hua : u ≠ a) : [u, v] <+ t :=
  (List.sublist_cons_iff.mp h).resolve_right fun ⟨_, heq, _⟩ ↦ hua (List.cons.inj heq).1

private lemma not_self_two_sublist_cons {a : α} {t : List α} (hat : a ∉ t)
    (h : [a, a] <+ a :: t) : False := by
  rcases List.sublist_cons_iff.mp h with ht | ⟨_, heq, ha_sub⟩
  · exact hat (ht.subset (by simp))
  · injection heq with _ htail; subst htail; exact hat (List.singleton_sublist.mp ha_sub)

private lemma two_sublist_trans_of_nodup {l : List α} (hl : l.Nodup) {u v w : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, w] <+ l) : [u, w] <+ l := by
  induction l with
  | nil => cases h₁
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    rcases List.sublist_cons_iff.mp h₂ with h₂t | ⟨_, h₂eq, _⟩
    · rcases List.sublist_cons_iff.mp h₁ with h₁t | ⟨_, h₁eq, _⟩
      · exact (ih ht h₁t h₂t).trans (List.sublist_cons_self a t)
      · exact (List.cons.inj h₁eq).1 ▸
          List.cons_sublist_cons.mpr (List.singleton_sublist.mpr (h₂t.subset (by simp)))
    · obtain rfl := (List.cons.inj h₂eq).1
      exact (hat ((two_sublist_cons_of_ne h₁ (ne_of_two_sublist_of_nodup hl h₁)).subset
        (by simp))).elim

private lemma not_two_sublist_swap_of_nodup {l : List α} (hl : l.Nodup) {u v : α}
    (h₁ : [u, v] <+ l) (h₂ : [v, u] <+ l) : False :=
  ne_of_two_sublist_of_nodup hl (two_sublist_trans_of_nodup hl h₁ h₂) rfl

private lemma two_sublist_of_sublist_of_nodup {l₁ l₂ : List α} (hl₂ : l₂.Nodup) (hsub : l₁ <+ l₂)
    {u v : α} (hu : u ∈ l₁) (hv : v ∈ l₁) (huv : [u, v] <+ l₂) : [u, v] <+ l₁ :=
  (two_sublist_or_swap_of_mem hu hv (ne_of_two_sublist_of_nodup hl₂ huv)).resolve_right
    fun h ↦ not_two_sublist_swap_of_nodup hl₂ huv (h.trans hsub)

private lemma two_sublist_iff_idxOf_lt [DecidableEq α] {l : List α} (hl : l.Nodup) {u v : α}
    (hu : u ∈ l) (hv : v ∈ l) : [u, v] <+ l ↔ l.idxOf u < l.idxOf v := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    by_cases hua : u = a
    · subst hua; by_cases hva : v = u
      · subst hva; simp [hat]
      · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hva)]
        exact ⟨fun _ ↦ Nat.succ_pos _, fun _ ↦ List.cons_sublist_cons.mpr
          (List.singleton_sublist.mpr ((List.mem_cons.mp hv).resolve_left hva))⟩
    · have hut : u ∈ t := (List.mem_cons.mp hu).resolve_left hua
      by_cases hva : v = a
      · subst hva; simp only [List.idxOf_cons_self, Nat.not_lt_zero, iff_false]
        exact fun hsub ↦ hat ((two_sublist_cons_of_ne hsub hua).subset (by simp))
      · rw [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva),
          Nat.succ_lt_succ_iff, ← ih ht hut ((List.mem_cons.mp hv).resolve_left hva)]
        exact ⟨fun hsub ↦ two_sublist_cons_of_ne hsub hua, (·.trans (List.sublist_cons_self a t))⟩

private lemma two_sublist_reverse_iff {l : List α} {u v : α} :
    [u, v] <+ l.reverse ↔ [v, u] <+ l := by rw [← List.reverse_sublist, List.reverse_reverse]; rfl

private lemma two_sublist_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {l : List α} {u v : α} : [f u, f v] <+ l.map f ↔ [u, v] <+ l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩; obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp h
  rcases l' with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [List.map_nil, List.map_cons,
    List.cons.injEq, reduceCtorEq, and_false] at heq
  obtain ⟨rfl, rfl, -⟩ := hf heq.1, hf heq.2.1, heq.2.2; exact hl'
end ListHelpers

namespace Walk
variable {V : Type*} {G : SimpleGraph V}

/-- A walk `P'` from `x` to `z` is *aligned with* a walk `P` from `x` to `y` when any two vertices
`u` and `v` of `P'` that appear in `P` in the order `u` before `v` (`[u, v] <+ P.support`) also
appear in `P'` in the order `u` before `v` (`[u, v] <+ P'.support`). -/
def IsAlignedWith {x y z : V} (P' : G.Walk x z) (P : G.Walk x y) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ P'.support → v ∈ P'.support → [u, v] <+ P.support → [u, v] <+ P'.support

@[grind =] theorem isAlignedWith_def {x y z : V} {P' : G.Walk x z} {P : G.Walk x y} :
    P'.IsAlignedWith P ↔ ∀ ⦃u v : V⦄, u ∈ P'.support → v ∈ P'.support →
      [u, v] <+ P.support → [u, v] <+ P'.support := Iff.rfl

/-- Every walk is aligned with itself. -/
@[refl, simp] protected theorem IsAlignedWith.rfl {x y : V} {P : G.Walk x y} :
    P.IsAlignedWith P := fun _ _ _ _ h ↦ h

/-- Every walk is aligned with itself. -/
protected theorem IsAlignedWith.refl {x y : V} (P : G.Walk x y) : P.IsAlignedWith P := .rfl

/-- The trivial walk at `x` is aligned with any path starting at `x`. -/
@[simp] theorem isAlignedWith_nil_left {x y : V} {P : G.Walk x y} (hP : P.IsPath) :
    (Walk.nil : G.Walk x x).IsAlignedWith P := fun _ _ hu hv hsub ↦ by
  simp only [support_nil, List.mem_singleton] at hu hv
  subst hu hv; exact (ne_of_two_sublist_of_nodup hP.support_nodup hsub rfl).elim

/-- Any walk starting at `x` is aligned with the trivial walk at `x`. -/
@[simp] theorem isAlignedWith_nil_right {x z : V} (P' : G.Walk x z) :
    P'.IsAlignedWith (Walk.nil : G.Walk x x) := fun _ _ _ _ hsub ↦ absurd hsub.length_le (by simp)

/-- On paths, alignment is preservation of the `List.idxOf` order on common vertices. -/
theorem IsPath.isAlignedWith_iff_idxOf [DecidableEq V] {x y z : V} {P' : G.Walk x z}
    {P : G.Walk x y} (hP : P.IsPath) (hP' : P'.IsPath) :
    P'.IsAlignedWith P ↔ ∀ ⦃u v : V⦄, u ∈ P.support → u ∈ P'.support → v ∈ P.support →
      v ∈ P'.support → P.support.idxOf u < P.support.idxOf v →
        P'.support.idxOf u < P'.support.idxOf v := by
  refine ⟨fun h u v huP huP' hvP hvP' hlt ↦
    (two_sublist_iff_idxOf_lt hP'.support_nodup huP' hvP').mp
      (h huP' hvP' ((two_sublist_iff_idxOf_lt hP.support_nodup huP hvP).mpr hlt)),
    fun h u v huP' hvP' hsub ↦ ?_⟩
  have huP : u ∈ P.support := hsub.subset (by simp)
  have hvP : v ∈ P.support := hsub.subset (by simp)
  exact (two_sublist_iff_idxOf_lt hP'.support_nodup huP' hvP').mpr
    (h huP huP' hvP hvP' ((two_sublist_iff_idxOf_lt hP.support_nodup huP hvP).mp hsub))

private lemma IsAlignedWith.symm_of_isPath {x y z : V} {P' : G.Walk x z} {P : G.Walk x y}
    (h : P'.IsAlignedWith P) (hP' : P'.IsPath) : P.IsAlignedWith P' := fun u v huP hvP hsub' ↦
  (two_sublist_or_swap_of_mem huP hvP
    (ne_of_two_sublist_of_nodup hP'.support_nodup hsub')).resolve_right fun hswap ↦
      not_two_sublist_swap_of_nodup hP'.support_nodup hsub'
        (h (hsub'.subset (by simp)) (hsub'.subset (by simp)) hswap)

/-- Alignment between paths sharing a common origin is symmetric. -/
theorem IsPath.isAlignedWith_comm {x y z : V} {P' : G.Walk x z} {P : G.Walk x y}
    (hP : P.IsPath) (hP' : P'.IsPath) : P'.IsAlignedWith P ↔ P.IsAlignedWith P' :=
  ⟨fun h ↦ h.symm_of_isPath hP', fun h ↦ h.symm_of_isPath hP⟩

/-- A walk `Q` from `y` to `x` is aligned with `W.reverse` if and only if `Q.reverse` is aligned
with `W`. -/
@[simp] theorem isAlignedWith_reverse_iff {x y : V} {Q : G.Walk y x} {W : G.Walk x y} :
    Q.IsAlignedWith W.reverse ↔ Q.reverse.IsAlignedWith W :=
  ⟨fun h _ _ hu hv hsub ↦ by
    rw [support_reverse, List.mem_reverse] at hu hv
    simpa [support_reverse, two_sublist_reverse_iff] using
      h hv hu (by simpa [support_reverse, two_sublist_reverse_iff] using hsub),
  fun h _ _ hu hv hsub ↦ by
    rw [support_reverse, two_sublist_reverse_iff] at hsub
    simpa [support_reverse, two_sublist_reverse_iff] using
      h (by simpa using hv) (by simpa using hu) hsub⟩

/-- Injective graph homomorphisms reflect and preserve walk alignment. -/
theorem isAlignedWith_map_iff {W : Type*} {H : SimpleGraph W} {f : G →g H}
    (hf : Function.Injective f) {x y z : V} {P' : G.Walk x z} {P : G.Walk x y} :
    (P'.map f).IsAlignedWith (P.map f) ↔ P'.IsAlignedWith P :=
  ⟨fun h u v hu hv hsub ↦ (two_sublist_map_iff hf).mp <| by
    rw [← support_map]
    exact h (by rw [support_map]; exact List.mem_map_of_mem hu)
      (by rw [support_map]; exact List.mem_map_of_mem hv) (by rw [support_map]; exact hsub.map f),
  fun h u' v' hu' hv' hsub ↦ by
    rw [support_map, List.mem_map] at hu' hv'
    obtain ⟨u, hu, rfl⟩ := hu'; obtain ⟨v, hv, rfl⟩ := hv'
    rw [support_map] at hsub ⊢; exact (h hu hv ((two_sublist_map_iff hf).mp hsub)).map f⟩

/-- Injective graph homomorphisms preserve walk alignment. -/
theorem IsAlignedWith.map {W : Type*} {H : SimpleGraph W} {x y z : V} {P' : G.Walk x z}
    {P : G.Walk x y} (h : P'.IsAlignedWith P) (f : G →g H) (hf : Function.Injective f) :
    (P'.map f).IsAlignedWith (P.map f) := (isAlignedWith_map_iff hf).mpr h

/-- Two walks `p : G.Walk u₁ v₁` and `q : G.Walk u₂ v₂` are *internally disjoint* when their edge
lists are disjoint and every common vertex is an endpoint of `p` and an endpoint of `q`. -/
def AreInternallyDisjoint {u₁ v₁ u₂ v₂ : V} (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂) : Prop :=
  p.edges.Disjoint q.edges ∧
    ∀ ⦃w : V⦄, w ∈ p.support → w ∈ q.support → (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂)

@[grind =] theorem areInternallyDisjoint_def {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁}
    {q : G.Walk u₂ v₂} : p.AreInternallyDisjoint q ↔ p.edges.Disjoint q.edges ∧
      ∀ ⦃w : V⦄, w ∈ p.support → w ∈ q.support → (w = u₁ ∨ w = v₁) ∧ (w = u₂ ∨ w = v₂) := Iff.rfl

@[symm] theorem AreInternallyDisjoint.symm {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (h : p.AreInternallyDisjoint q) : q.AreInternallyDisjoint p :=
  ⟨h.1.symm, fun _ hq hp ↦ (h.2 hp hq).symm⟩

theorem areInternallyDisjoint_comm {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} :
    p.AreInternallyDisjoint q ↔ q.AreInternallyDisjoint p := ⟨.symm, .symm⟩

@[simp] theorem areInternallyDisjoint_nil_left {x y : V} (q : G.Walk x y) :
    (Walk.nil : G.Walk x x).AreInternallyDisjoint q :=
  ⟨by simp, fun _ hw _ ↦ ⟨.inl (List.mem_singleton.mp hw), .inl (List.mem_singleton.mp hw)⟩⟩

@[simp] theorem areInternallyDisjoint_nil_right {x z : V} (p : G.Walk x z) :
    p.AreInternallyDisjoint (Walk.nil : G.Walk x x) := (areInternallyDisjoint_nil_left p).symm

/-- Two walks from a common origin `x` to distinct terminal vertices `z ≠ y` are internally
disjoint if and only if `x` is their only common vertex. -/
theorem areInternallyDisjoint_of_ne_iff {x y z : V} {p : G.Walk x z} {q : G.Walk x y}
    (hzy : z ≠ y) :
    p.AreInternallyDisjoint q ↔ ∀ ⦃w : V⦄, w ∈ p.support → w ∈ q.support → w = x := by
  constructor
  · rintro ⟨-, hverts⟩ w hwp hwq
    rcases hverts hwp hwq with ⟨rfl | rfl, hxq | hwy⟩
    exacts [rfl, rfl, hxq, (hzy hwy).elim]
  · intro h
    refine ⟨List.disjoint_left.mpr fun e hep heq ↦ ?_,
      fun w hwp hwq ↦ ⟨.inl (h hwp hwq), .inl (h hwp hwq)⟩⟩
    induction e with | mk a b =>
    exact (p.adj_of_mem_edges hep).ne
      ((h (p.fst_mem_support_of_mem_edges hep) (q.fst_mem_support_of_mem_edges heq)).trans
        (h (p.snd_mem_support_of_mem_edges hep) (q.snd_mem_support_of_mem_edges heq)).symm)

/-- Two paths connecting the same distinct vertices `x ≠ y` are internally disjoint in the
edge-and-vertex sense if and only if they are distinct and share no vertex other than `x` and
`y`. -/
theorem IsPath.areInternallyDisjoint_iff {x y : V} {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (hxy : x ≠ y) :
    p.AreInternallyDisjoint q ↔ p ≠ q ∧ p.InternallyDisjoint q := by
  rw [areInternallyDisjoint_def, internallyDisjoint_def]
  constructor
  · rintro ⟨hedges, hverts⟩
    refine ⟨?_, fun v hvp hvq ↦ (hverts hvp hvq).1⟩
    rintro rfl; cases p with
    | nil => exact hxy rfl
    | cons hadj r => exact hedges List.mem_cons_self List.mem_cons_self
  · rintro ⟨hpq, hdisj⟩
    refine ⟨List.disjoint_left.mpr fun e hep heq ↦ ?_,
      fun w hwp hwq ↦ ⟨hdisj w hwp hwq, hdisj w hwp hwq⟩⟩
    induction e with | mk a b =>
    have hab : a ≠ b := (p.adj_of_mem_edges hep).ne
    have ha := hdisj a (p.fst_mem_support_of_mem_edges hep) (q.fst_mem_support_of_mem_edges heq)
    have hb := hdisj b (p.snd_mem_support_of_mem_edges hep) (q.snd_mem_support_of_mem_edges heq)
    have heq_xy : s(a, b) = s(x, y) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hab rfl).elim, rfl, Sym2.eq_swap, (hab rfl).elim]
    rw [heq_xy] at hep heq
    exact hpq ((hp.eq_adj_toWalk_of_mem_edges hep).trans (hq.eq_adj_toWalk_of_mem_edges heq).symm)

/-- Injective graph homomorphisms reflect and preserve internal disjointness of walks. -/
theorem areInternallyDisjoint_map_iff {W : Type*} {H : SimpleGraph W} {f : G →g H}
    (hf : Function.Injective f) {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} :
    (p.map f).AreInternallyDisjoint (q.map f) ↔ p.AreInternallyDisjoint q := by
  have hsym : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  constructor
  · rintro ⟨hedges, hverts⟩
    refine ⟨List.disjoint_left.mpr fun e hep heq ↦ hedges
        (by rw [edges_map]; exact List.mem_map_of_mem hep)
        (by rw [edges_map]; exact List.mem_map_of_mem heq), fun w hwp hwq ↦ ?_⟩
    have hw := hverts (by rw [support_map]; exact List.mem_map_of_mem hwp)
      (by rw [support_map]; exact List.mem_map_of_mem hwq)
    simpa [hf.eq_iff] using hw
  · rintro ⟨hedges, hverts⟩
    refine ⟨?_, fun w' hwp' hwq' ↦ ?_⟩
    · rw [edges_map, edges_map, List.disjoint_left]; intro e' hep' heq'
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hep'; obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp heq'
      exact hedges he₁ (hsym heq ▸ he₂)
    · rw [support_map, List.mem_map] at hwp' hwq'
      obtain ⟨w₁, hw₁, rfl⟩ := hwp'; obtain ⟨w₂, hw₂, hfw⟩ := hwq'
      rcases hverts hw₁ (hf hfw ▸ hw₂) with ⟨rfl | rfl, rfl | rfl⟩ <;> simp

/-- Injective graph homomorphisms preserve internal disjointness of walks. -/
theorem AreInternallyDisjoint.map {W : Type*} {H : SimpleGraph W} {u₁ v₁ u₂ v₂ : V}
    {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} (h : p.AreInternallyDisjoint q) (f : G →g H)
    (hf : Function.Injective f) : (p.map f).AreInternallyDisjoint (q.map f) :=
  (areInternallyDisjoint_map_iff hf).mpr h
end Walk

namespace Iso
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Alignment of walks is invariant under graph isomorphism. -/
@[simp, grind =] theorem isAlignedWith_iff (e : G ≃g H) {x y z : V} {P' : G.Walk x z}
    {P : G.Walk x y} : (P'.map e.toHom).IsAlignedWith (P.map e.toHom) ↔ P'.IsAlignedWith P :=
  Walk.isAlignedWith_map_iff e.injective

/-- Internal disjointness of walks is invariant under graph isomorphism. -/
@[simp, grind =] theorem areInternallyDisjoint_iff (e : G ≃g H) {u₁ v₁ u₂ v₂ : V}
    {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} :
    (p.map e.toHom).AreInternallyDisjoint (q.map e.toHom) ↔ p.AreInternallyDisjoint q :=
  Walk.areInternallyDisjoint_map_iff e.injective
end Iso

section AlignedPathHelpers
variable {V : Type*} {G : SimpleGraph V}

private lemma support_sublist_support_append_right {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    q.support <+ (p.append q).support := by
  have h := (List.singleton_sublist.mpr p.end_mem_support).append (List.Sublist.refl q.support.tail)
  simpa only [List.cons_append, List.nil_append, Walk.cons_tail_support,
    Walk.support_append] using h

private lemma head_two_sublist_support {a b : V} (p : G.Walk a b) {v : V}
    (hv : v ∈ p.support) (hva : v ≠ a) : [a, v] <+ p.support := by
  rw [← Walk.cons_tail_support p] at hv ⊢
  exact List.cons_sublist_cons.mpr
    (List.singleton_sublist.mpr ((List.mem_cons.mp hv).resolve_left hva))

private lemma two_sublist_end_support {a b : V} (p : G.Walk a b) {u : V}
    (hu : u ∈ p.support) (hub : u ≠ b) : [u, b] <+ p.support := by
  rw [← p.dropLast_support_concat] at hu ⊢
  have hu' := (List.mem_append.mp hu).resolve_right fun h ↦ hub (List.mem_singleton.mp h)
  simpa using (List.singleton_sublist.mpr hu').append (List.Sublist.refl [b])

private lemma isAlignedWith_cons_nil {x y z : V} (hxy : G.Adj x y) (Q : G.Walk x z) :
    Q.IsAlignedWith (Walk.cons hxy Walk.nil) := by
  intro u v _ hv hsub; have heq : [u, v] = [x, y] := hsub.eq_of_length rfl
  injection heq with hux heq'; injection heq' with hvy _; subst hux hvy
  exact head_two_sublist_support Q hv hxy.ne'

private lemma isAlignedWith_cons_of_forall {v₁ v₂ y z : V} {h₁₂ : G.Adj v₁ v₂}
    {P' : G.Walk v₂ y} {T : G.Walk v₁ z} (hv₁P' : v₁ ∉ P'.support)
    (h : ∀ ⦃u v : V⦄, u ∈ T.support → v ∈ T.support → u ≠ v₁ →
      [u, v] <+ P'.support → [u, v] <+ T.support) : T.IsAlignedWith (Walk.cons h₁₂ P') := by
  intro u v hu hv hsub; by_cases huv₁ : u = v₁
  · subst huv₁; exact head_two_sublist_support T hv fun heq ↦
      not_self_two_sublist_cons hv₁P' (heq ▸ hsub)
  · exact h hu hv huv₁ (two_sublist_cons_of_ne hsub huv₁)

private lemma isAlignedWith_cons_cons {v₁ v₂ y w : V} {h₁₂ : G.Adj v₁ v₂} {P' : G.Walk v₂ y}
    {R : G.Walk v₂ w} (hv₁P' : v₁ ∉ P'.support) (hal : R.IsAlignedWith P') :
    (Walk.cons h₁₂ R).IsAlignedWith (Walk.cons h₁₂ P') :=
  isAlignedWith_cons_of_forall hv₁P' fun _ _ ha hb hav₁ hsub' ↦
    (hal ((List.mem_cons.mp ha).resolve_left hav₁)
      ((List.mem_cons.mp hb).resolve_left fun h ↦ hv₁P' (h ▸ hsub'.subset (by simp)))
      hsub').trans (List.sublist_cons_self _ _)

private lemma notMem_support_dropUntil_start [DecidableEq V] {v₂ a u : V} {R : G.Walk v₂ a}
    (hR : R.IsPath) (huR : u ∈ R.support) (huv₂ : u ≠ v₂) :
    v₂ ∉ (R.dropUntil u huR).support := fun hv₂D ↦ by
  have hsplit : ((R.takeUntil u huR).append (R.dropUntil u huR)).IsPath := by
    simpa [R.take_spec huR] using hR
  exact hsplit.ne_of_mem_support_of_append huv₂.symm (R.takeUntil u huR).start_mem_support hv₂D rfl

private lemma isPath_append_dropUntil [DecidableEq V] {v₁ v₂ u a : V} {Q : G.Walk v₁ u}
    {R : G.Walk v₂ a} (hQ : Q.IsPath) (hR : R.IsPath) (huR : u ∈ R.support)
    (hQ_avoid : ∀ t ∈ Q.support, t ≠ u → t ∉ R.support) :
    (Q.append (R.dropUntil u huR)).IsPath := by
  let S := R.dropUntil u huR; have hS : S.IsPath := hR.dropUntil huR
  exact (Walk.isPath_append Q S).mpr ⟨hQ, hS.tail, fun t htQ htS ↦
    hQ_avoid t htQ (fun h ↦ hS.start_notMem_tail_support (h ▸ htS))
      (R.support_dropUntil_subset_support huR (List.mem_of_mem_tail htS))⟩

private lemma areInternallyDisjoint_append_dropUntil_cons [DecidableEq V] {v₁ v₂ u a b : V}
    {h₁₂ : G.Adj v₁ v₂} {Q : G.Walk v₁ u} {R : G.Walk v₂ a} {T : G.Walk v₂ b}
    (hR : R.IsPath) (hdisj : R.AreInternallyDisjoint T) (huR : u ∈ R.support)
    (hv₂Q : v₂ ∉ Q.support) (hQ_avoidT : ∀ t ∈ Q.support, t ≠ u → t ∉ T.support) :
    (Q.append (R.dropUntil u huR)).AreInternallyDisjoint (Walk.cons h₁₂ T) := by
  let S := R.dropUntil u huR; have huv₂ : u ≠ v₂ := fun h ↦ hv₂Q (h ▸ Q.end_mem_support)
  have hv₂S : v₂ ∉ S.support := notMem_support_dropUntil_start hR huR huv₂
  refine ⟨List.disjoint_left.mpr fun e heQS heT ↦ ?_, fun w hwQS hwT ↦ ?_⟩
  · rcases List.mem_cons.mp (Walk.edges_cons h₁₂ T ▸ heT) with rfl | heT'
    · rcases (Walk.mem_support_append_iff Q S).mp
        ((Q.append S).snd_mem_support_of_mem_edges heQS) with hv₂ | hv₂
      exacts [hv₂Q hv₂, hv₂S hv₂]
    · rcases List.mem_append.mp (Walk.edges_append Q S ▸ heQS) with heQ | heS
      · induction e with | mk c d =>
        have hc : c = u := Classical.not_not.mp fun hcu ↦ hQ_avoidT c
          (Q.fst_mem_support_of_mem_edges heQ) hcu (T.fst_mem_support_of_mem_edges heT')
        have hd : d = u := Classical.not_not.mp fun hdu ↦ hQ_avoidT d
          (Q.snd_mem_support_of_mem_edges heQ) hdu (T.snd_mem_support_of_mem_edges heT')
        exact (Q.adj_of_mem_edges heQ).ne (hc.trans hd.symm)
      · exact hdisj.1 (R.edges_dropUntil_subset_edges huR heS) heT'
  · rcases List.mem_cons.mp hwT with rfl | hwT'
    · exact ⟨.inl rfl, .inl rfl⟩
    · rcases (Walk.mem_support_append_iff Q S).mp hwQS with hwQ | hwS
      · by_cases hwu : w = u
        · subst hwu; rcases hdisj.2 huR hwT' with ⟨hua, hub⟩
          exact ⟨.inr (hua.resolve_left huv₂), .inr (hub.resolve_left huv₂)⟩
        · exact (hQ_avoidT w hwQ hwu hwT').elim
      · have hwv₂ : w ≠ v₂ := fun h ↦ hv₂S (h ▸ hwS)
        rcases hdisj.2 (R.support_dropUntil_subset_support huR hwS) hwT' with ⟨hwa, hwb⟩
        exact ⟨.inr (hwa.resolve_left hwv₂), .inr (hwb.resolve_left hwv₂)⟩

private lemma isAlignedWith_reroute_cons [DecidableEq V] {v₁ v₂ u w y a : V}
    {h₁₂ : G.Adj v₁ v₂} {P' : G.Walk v₂ y} {Q : G.Walk v₁ u} {M : G.Walk u w}
    {R : G.Walk v₂ a} (hv₁P' : v₁ ∉ P'.support) (hP' : P'.IsPath) (hR : R.IsPath)
    (hwR : w ∈ R.support) (halR : R.IsAlignedWith P')
    (hQ_avoidP' : ∀ t ∈ Q.support, t ≠ u → t ∉ P'.support)
    (hM_align : ∀ ⦃c d : V⦄, [c, d] <+ M.support → [c, d] <+ P'.support) :
    ((Q.append M).append (R.dropUntil w hwR)).IsAlignedWith (Walk.cons h₁₂ P') := by
  let S := R.dropUntil w hwR
  have hS_sub : S.support <+ R.support := (R.support_dropUntil_suffix_support hwR).sublist
  have hMS_eq : ((Q.append M).append S).support = (Q.append (M.append S)).support := by
    rw [Walk.append_assoc]
  refine isAlignedWith_cons_of_forall hv₁P' fun x₁ x₂ hx₁ hx₂ _ hsub' ↦ ?_
  have hmemMS : ∀ t ∈ ((Q.append M).append S).support, t ∈ P'.support →
      t ∈ (M.append S).support := fun t ht htP' ↦ by
    rcases (Walk.mem_support_append_iff Q (M.append S)).mp (hMS_eq ▸ ht) with htQ | htMS
    · exact if htu : t = u then htu ▸ (M.append S).start_mem_support
        else (hQ_avoidP' t htQ htu htP').elim
    · exact htMS
  have hx₁MS : x₁ ∈ (M.append S).support := hmemMS x₁ hx₁ (hsub'.subset (by simp))
  have hx₂MS : x₂ ∈ (M.append S).support := hmemMS x₂ hx₂ (hsub'.subset (by simp))
  suffices [x₁, x₂] <+ (M.append S).support from
    hMS_eq ▸ this.trans (support_sublist_support_append_right Q (M.append S))
  by_cases hx₁S : x₁ ∈ S.support
  · by_cases hx₂S : x₂ ∈ S.support
    · exact (two_sublist_of_sublist_of_nodup hR.support_nodup hS_sub hx₁S hx₂S
        (halR (hS_sub.subset hx₁S) (hS_sub.subset hx₂S) hsub')).trans
        (support_sublist_support_append_right M S)
    · exfalso
      have hx₂M : x₂ ∈ M.support := ((Walk.mem_support_append_iff M S).mp hx₂MS).resolve_right hx₂S
      have hx₂w_P' : [x₂, w] <+ P'.support :=
        hM_align (two_sublist_end_support M hx₂M fun h ↦ hx₂S (h ▸ S.start_mem_support))
      have hx₁w : x₁ ≠ w := fun h ↦
        not_two_sublist_swap_of_nodup hP'.support_nodup hsub' (h ▸ hx₂w_P')
      have hwx₁_P' : [w, x₁] <+ P'.support :=
        ((hP'.isAlignedWith_comm hR).mp halR) (hx₂w_P'.subset (by simp))
          (hsub'.subset (by simp)) ((head_two_sublist_support S hx₁S hx₁w).trans hS_sub)
      exact not_two_sublist_swap_of_nodup hP'.support_nodup hsub'
        (two_sublist_trans_of_nodup hP'.support_nodup hx₂w_P' hwx₁_P')
  · have hx₁M : x₁ ∈ M.support := ((Walk.mem_support_append_iff M S).mp hx₁MS).resolve_right hx₁S
    by_cases hx₂M : x₂ ∈ M.support
    · rcases two_sublist_or_swap_of_mem hx₁M hx₂M
        (ne_of_two_sublist_of_nodup hP'.support_nodup hsub') with h | h
      · exact h.trans (by rw [Walk.support_append]; exact List.sublist_append_left _ _)
      · exact (not_two_sublist_swap_of_nodup hP'.support_nodup hsub' (hM_align h)).elim
    · have hx₂S : x₂ ∈ S.support := ((Walk.mem_support_append_iff M S).mp hx₂MS).resolve_left hx₂M
      have hx₂_tail : x₂ ∈ S.support.tail :=
        (List.mem_cons.mp (Walk.cons_tail_support S ▸ hx₂S)).resolve_left
          fun h ↦ hx₂M (h ▸ M.end_mem_support)
      rw [Walk.support_append]
      simpa using (List.singleton_sublist.mpr hx₁M).append (List.singleton_sublist.mpr hx₂_tail)

private lemma swap_aligned_pair {x y z : V} {P : G.Walk x y}
    (h : ∃ (P₂ : G.Walk x y) (P₁ : G.Walk x z),
      P₂.IsPath ∧ P₁.IsPath ∧ P₂.AreInternallyDisjoint P₁ ∧
        P₂.IsAlignedWith P ∧ P₁.IsAlignedWith P) :
    ∃ (P₁ : G.Walk x z) (P₂ : G.Walk x y),
      P₁.IsPath ∧ P₂.IsPath ∧ P₁.AreInternallyDisjoint P₂ ∧
        P₁.IsAlignedWith P ∧ P₂.IsAlignedWith P :=
  let ⟨P₂, P₁, h₂, h₁, hd, ha₂, ha₁⟩ := h; ⟨P₁, P₂, h₁, h₂, hd.symm, ha₁, ha₂⟩

private lemma reroute_aligned_pair {v₁ v₂ u w y a b : V} {h₁₂ : G.Adj v₁ v₂}
    {P' : G.Walk v₂ y} {Q : G.Walk v₁ u} {M : G.Walk u w} {R : G.Walk v₂ a} {T : G.Walk v₂ b}
    (hv₁P' : v₁ ∉ P'.support) (hv₁T : v₁ ∉ T.support) (hP' : P'.IsPath)
    (hQM : (Q.append M).IsPath) (hv₂QM : v₂ ∉ (Q.append M).support)
    (hR : R.IsPath) (hT : T.IsPath) (hdisj : R.AreInternallyDisjoint T)
    (hwR : w ∈ R.support) (halR : R.IsAlignedWith P') (halT : T.IsAlignedWith P')
    (hQM_avoid : ∀ t ∈ (Q.append M).support, t ≠ w → t ∉ R.support ∧ t ∉ T.support)
    (hQ_avoidP' : ∀ t ∈ Q.support, t ≠ u → t ∉ P'.support)
    (hM_align : ∀ ⦃c d : V⦄, [c, d] <+ M.support → [c, d] <+ P'.support) :
    ∃ (P₁ : G.Walk v₁ a) (P₂ : G.Walk v₁ b),
      P₁.IsPath ∧ P₂.IsPath ∧ P₁.AreInternallyDisjoint P₂ ∧
        P₁.IsAlignedWith (Walk.cons h₁₂ P') ∧ P₂.IsAlignedWith (Walk.cons h₁₂ P') := by
  classical
  exact ⟨(Q.append M).append (R.dropUntil w hwR), Walk.cons h₁₂ T,
    isPath_append_dropUntil hQM hR hwR fun t ht htw ↦ (hQM_avoid t ht htw).1,
    (Walk.cons_isPath_iff h₁₂ T).mpr ⟨hT, hv₁T⟩,
    areInternallyDisjoint_append_dropUntil_cons hR hdisj hwR hv₂QM
      fun t ht htw ↦ (hQM_avoid t ht htw).2,
    isAlignedWith_reroute_cons hv₁P' hP' hR hwR halR hQ_avoidP' hM_align,
    isAlignedWith_cons_cons hv₁P' halT⟩
end AlignedPathHelpers

section MainResults
variable {V : Type*} {G : SimpleGraph V}

/-- Given any path `P` from `x` to `y` in a `2`-vertex-connected simple graph `G` and any vertex
`z : V`, there exist an `x`–`z` path `P₁` and an `x`–`y` path `P₂` that are internally disjoint
and both aligned with `P`. No finiteness or decidability assumption on `V` is required. -/
theorem IsVertexConnected.exists_aligned_internallyDisjoint_paths
    (hG : G.IsVertexConnected 2) {x y : V} {P : G.Walk x y} (hP : P.IsPath) (z : V) :
    ∃ (P₁ : G.Walk x z) (P₂ : G.Walk x y),
      P₁.IsPath ∧ P₂.IsPath ∧ P₁.AreInternallyDisjoint P₂ ∧
        P₁.IsAlignedWith P ∧ P₂.IsAlignedWith P := by
  classical
  induction hn : P.length using Nat.strongRec generalizing x with
  | ind n ih =>
  cases P with
  | nil =>
    by_cases hzy : z = y
    · subst hzy; exact ⟨Walk.nil, Walk.nil, .nil, .nil, by simp, by simp, by simp⟩
    · obtain ⟨w⟩ := (hG.connected (by simp)).preconnected y z
      exact ⟨w.bypass, Walk.nil, w.bypass_isPath, .nil, by simp, by simp, by simp⟩
  | @cons _ v₂ _ h₁₂ P' =>
    obtain ⟨hP', hxP'⟩ := (Walk.cons_isPath_iff h₁₂ P').mp hP
    by_cases hzx : z = x
    · subst hzx
      exact ⟨Walk.nil, Walk.cons h₁₂ P', .nil, hP, by simp, Walk.isAlignedWith_nil_left hP, .rfl⟩
    cases P' with
    | nil =>
      by_cases hzy : z = y
      · subst hzy
        obtain ⟨w⟩ := hG.isEdgeConnected x z (s := {s(x, z)}) (by simp)
        let P₁ : G.Walk x z := w.bypass.mapLe (G.deleteEdges_le {s(x, z)})
        have hs_notMem : s(x, z) ∉ P₁.edges := by
          rw [Walk.edges_mapLe_eq_edges]; intro hs
          exact (deleteEdges_adj.mp (w.bypass.adj_of_mem_edges hs)).2 (Set.mem_singleton _)
        refine ⟨P₁, Walk.cons h₁₂ Walk.nil, (Walk.isPath_mapLe _).mpr w.bypass_isPath, hP,
          ⟨List.disjoint_right.mpr fun e he ↦ List.mem_singleton.mp he ▸ hs_notMem,
            fun w₀ _ hw₂ ↦ ?_⟩, isAlignedWith_cons_nil h₁₂ P₁, .rfl⟩
        rcases List.mem_cons.mp hw₂ with rfl | hw₂
        · exact ⟨.inl rfl, .inl rfl⟩
        · rw [Walk.support_nil, List.mem_singleton] at hw₂; exact ⟨.inr hw₂, .inr hw₂⟩
      · obtain ⟨w, hw⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable x z)
          (s := {y}) (by simp) (by simpa using h₁₂.ne) (by simpa using hzy)
        have hyP₁ : y ∉ w.bypass.support := fun hy ↦
          hw y (w.support_bypass_subset_support hy) (Set.mem_singleton y)
        refine ⟨w.bypass, Walk.cons h₁₂ Walk.nil, w.bypass_isPath, hP,
          (Walk.areInternallyDisjoint_of_ne_iff hzy).mpr fun w₀ hw₁ hw₂ ↦ ?_,
          isAlignedWith_cons_nil h₁₂ w.bypass, .rfl⟩
        rcases List.mem_cons.mp hw₂ with rfl | hw₂
        · rfl
        · rw [Walk.support_nil, List.mem_singleton] at hw₂; exact (hyP₁ (hw₂ ▸ hw₁)).elim
    | @cons _ v₃ _ h₂₃ P'' =>
      let P' := Walk.cons h₂₃ P''
      have hv₂y : v₂ ≠ y := fun h ↦
        ((Walk.cons_isPath_iff h₂₃ P'').mp hP').2 (h.symm ▸ P''.end_mem_support)
      have hxy : x ≠ y := fun h ↦ hxP' (h.symm ▸ P'.end_mem_support)
      obtain ⟨P'₁, P'₂, hP'₁, hP'₂, hdisj', hal₁, hal₂⟩ :=
        ih P'.length (hn ▸ Nat.lt_succ_self _) hP' rfl
      have hnil_al : ∀ {v : V} ⦃c d : V⦄, [c, d] <+ (Walk.nil : G.Walk v v).support →
          [c, d] <+ P'.support := fun h ↦ absurd h.length_le (by simp)
      by_cases hx₁ : x ∈ P'₁.support
      · have hx₂ : x ∉ P'₂.support := fun hx₂ ↦ (hdisj'.2 hx₁ hx₂).2.elim h₁₂.ne hxy
        exact reroute_aligned_pair (Q := Walk.nil) (M := Walk.nil) hxP' hx₂ hP' .nil
          (by simpa using h₁₂.ne.symm) hP'₁ hP'₂ hdisj' hx₁ hal₁ hal₂
          (fun t ht htx ↦ (htx (List.mem_singleton.mp ht)).elim)
          (fun t ht htx ↦ (htx (List.mem_singleton.mp ht)).elim) hnil_al
      by_cases hx₂ : x ∈ P'₂.support
      · exact swap_aligned_pair <| reroute_aligned_pair (Q := Walk.nil) (M := Walk.nil) hxP' hx₁
          hP' .nil (by simpa using h₁₂.ne.symm) hP'₂ hP'₁ hdisj'.symm hx₂ hal₂ hal₁
          (fun t ht htx ↦ (htx (List.mem_singleton.mp ht)).elim)
          (fun t ht htx ↦ (htx (List.mem_singleton.mp ht)).elim) hnil_al
      obtain ⟨W₀, hW₀⟩ := isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable x y)
        (s := {v₂}) (by simp) (by simpa using h₁₂.ne) (by simpa using hv₂y.symm)
      let W := W₀.bypass; have hW : W.IsPath := W₀.bypass_isPath
      have hv₂W : v₂ ∉ W.support := fun hv₂ ↦
        hW₀ v₂ (W₀.support_bypass_subset_support hv₂) (Set.mem_singleton v₂)
      let F : Finset V := (P'.support ++ P'₁.support ++ P'₂.support).toFinset
      have hyF : y ∈ F := List.mem_toFinset.mpr
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl P'.end_mem_support))))
      obtain ⟨u, Q, W₂, hW_eq, huF, hQF, -⟩ :=
        Walk.exists_eq_append_of_exists_mem_support F W ⟨y, W.end_mem_support, hyF⟩
      have hQ : Q.IsPath := (hW_eq ▸ hW).of_append_left
      have hv₂Q : v₂ ∉ Q.support := fun hv₂ ↦
        hv₂W (by rw [hW_eq, Walk.mem_support_append_iff]; exact .inl hv₂)
      have hQ_avoid : ∀ t ∈ Q.support, t ≠ u →
          t ∉ P'.support ∧ t ∉ P'₁.support ∧ t ∉ P'₂.support := fun t htQ htu ↦ by
        simpa [F] using hQF t htQ htu
      by_cases hu₁ : u ∈ P'₁.support
      · exact reroute_aligned_pair (Q := Q) (M := Walk.nil) hxP' hx₂ hP' (by simpa using hQ)
          (by simpa using hv₂Q) hP'₁ hP'₂ hdisj' hu₁ hal₁ hal₂
          (fun t ht htu ↦ (hQ_avoid t (by simpa using ht) htu).2)
          (fun t ht htu ↦ (hQ_avoid t ht htu).1) hnil_al
      by_cases hu₂ : u ∈ P'₂.support
      · exact swap_aligned_pair <| reroute_aligned_pair (Q := Q) (M := Walk.nil) hxP' hx₁ hP'
          (by simpa using hQ) (by simpa using hv₂Q) hP'₂ hP'₁ hdisj'.symm hu₂ hal₂ hal₁
          (fun t ht htu ↦ (hQ_avoid t (by simpa using ht) htu).2.symm)
          (fun t ht htu ↦ (hQ_avoid t ht htu).1) hnil_al
      have huP' : u ∈ P'.support := by
        simp only [F, List.mem_toFinset, List.mem_append] at huF
        exact (huF.resolve_right hu₂).resolve_right hu₁
      let P'_u := P'.dropUntil u huP'
      let F' : Finset V := (P'₁.support ++ P'₂.support).toFinset
      have hyF' : y ∈ F' := List.mem_toFinset.mpr (List.mem_append.mpr (.inr P'₂.end_mem_support))
      obtain ⟨w, M, P'_w, hP'_u_eq, hwF', hMF', -⟩ :=
        Walk.exists_eq_append_of_exists_mem_support F' P'_u ⟨y, P'_u.end_mem_support, hyF'⟩
      have hP'_u : P'_u.IsPath := hP'.dropUntil huP'
      have hM : M.IsPath := (hP'_u_eq ▸ hP'_u).of_append_left
      have hM_sub : M.support <+ P'.support :=
        (by rw [hP'_u_eq, Walk.support_append]; exact List.sublist_append_left _ _ :
          M.support <+ P'_u.support).trans (P'.support_dropUntil_suffix_support huP').sublist
      have hv₂M : v₂ ∉ M.support := fun hv₂ ↦
        notMem_support_dropUntil_start hP' huP' (fun h ↦ hv₂Q (h ▸ Q.end_mem_support))
          (show v₂ ∈ P'_u.support by rw [hP'_u_eq, Walk.mem_support_append_iff]; exact .inl hv₂)
      have hQM : (Q.append M).IsPath := (Walk.isPath_append Q M).mpr ⟨hQ, hM.tail, fun t htQ htM ↦
        (hQ_avoid t htQ (fun h ↦ hM.start_notMem_tail_support (h ▸ htM))).1
          (hM_sub.subset (List.mem_of_mem_tail htM))⟩
      have hv₂QM : v₂ ∉ (Q.append M).support := (Walk.mem_support_append_iff Q M).not.mpr
        (not_or.mpr ⟨hv₂Q, hv₂M⟩)
      have hQM_avoid : ∀ t ∈ (Q.append M).support, t ≠ w →
          t ∉ P'₁.support ∧ t ∉ P'₂.support := fun t htQM htw ↦ by
        rcases (Walk.mem_support_append_iff Q M).mp htQM with htQ | htM
        · exact if htu : t = u then htu ▸ ⟨hu₁, hu₂⟩ else (hQ_avoid t htQ htu).2
        · simpa [F'] using hMF' t htM htw
      rcases List.mem_append.mp (List.mem_toFinset.mp hwF') with hw₁ | hw₂
      · exact reroute_aligned_pair hxP' hx₂ hP' hQM hv₂QM hP'₁ hP'₂ hdisj' hw₁ hal₁ hal₂
          hQM_avoid (fun t ht htu ↦ (hQ_avoid t ht htu).1) (fun _ _ h ↦ h.trans hM_sub)
      · exact swap_aligned_pair <| reroute_aligned_pair hxP' hx₁ hP' hQM hv₂QM hP'₂ hP'₁
          hdisj'.symm hw₂ hal₂ hal₁ (fun t ht htw ↦ (hQM_avoid t ht htw).symm)
          (fun t ht htu ↦ (hQ_avoid t ht htu).1) (fun _ _ h ↦ h.trans hM_sub)

/-- Non-degenerate witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`) realizing all hypotheses and
conclusions of `IsVertexConnected.exists_aligned_internallyDisjoint_paths` on distinct vertices
`0`, `2`, `3` and a path of length `2`. -/
theorem exists_aligned_internallyDisjoint_paths_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 ∧
    (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 ∧
    ∃ (P : (⊤ : SimpleGraph (Fin 4)).Walk 0 2) (P₁ : (⊤ : SimpleGraph (Fin 4)).Walk 0 3)
      (P₂ : (⊤ : SimpleGraph (Fin 4)).Walk 0 2),
      P.IsPath ∧ P₁.IsPath ∧ P₂.IsPath ∧ P₁.AreInternallyDisjoint P₂ ∧
        P₁.IsAlignedWith P ∧ P₂.IsAlignedWith P := by
  have hG : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 :=
    isVertexConnected_top_iff.mpr (by rw [ENat.card_eq_coe_fintype_card]; decide)
  let P : (⊤ : SimpleGraph (Fin 4)).Walk 0 2 :=
    Walk.cons (u := (0 : Fin 4)) (v := (1 : Fin 4)) (w := (2 : Fin 4)) (by decide)
      (Walk.cons (by decide) Walk.nil)
  have hP : P.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Adj.isPath_toWalk (by decide), by simp⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hal₁, hal₂⟩ :=
    hG.exists_aligned_internallyDisjoint_paths hP 3
  exact ⟨hG, by decide, by decide, by decide, P, P₁, P₂, hP, hP₁, hP₂, hdisj, hal₁, hal₂⟩

end MainResults
end SimpleGraph
