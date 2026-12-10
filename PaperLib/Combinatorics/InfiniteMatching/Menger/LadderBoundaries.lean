/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.LadderSeparators
import Mathlib.Tactic.Choose

/-!
# Tracking paths through ladder boundaries

Part of the proof of the undirected infinite Menger theorem of Aharoni and Berger
(*Inventiones Mathematicae* 176 (2009), 1–62). For the statement see
`PaperLib.SimpleGraph.infiniteMenger` in `InfiniteMatching.InfiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web

namespace CardinalInduction

namespace Ladder
open Set Relation
variable {I : Type z} [LinearOrder I] {y : I → V}
variable {L : Ladder G A B y} {Ψ : Set I} {a : Ψ → A} {S : Set (L.AuxVertex ∅ Ψ)}

/-- The separator vertices other than sources in the auxiliary graph. -/
abbrev NonSourceCut (L : Ladder G A B y) {Ψ : Set I} (S : Set (L.AuxVertex ∅ Ψ)) :=
  ↥(S \ ⋃ i, L.starts (Ψ := Ψ) ∅ i)

/-- A choice of approach path for every nonsource separator vertex. -/
abbrev ApproachFamily (a : Ψ → A) (S : Set (L.AuxVertex ∅ Ψ)) :=
  ∀ c : L.NonSourceCut S, L.ApproachPath a S c.1

/-- A dart of a chosen approach path, indexed by its terminal separator vertex. -/
abbrev ApproachDart (g : ApproachFamily a S) :=
  Σ c : L.NonSourceCut S, { d : L.auxGraph.Dart // d ∈ (g c).walk.darts }

/-- The vertices of a track or the singleton represented by a bare vertex. -/
def blockVertices (L : Ladder G A B y) : V ⊕ V → Set V
  | .inl u => L.track u
  | .inr v => { v }

private lemma endpoints_mem_track (d : L.allowedDarts ∅) :
    d.1.fst ∈ L.track (L.dartSource ∅ d) ∧ d.1.snd ∈ L.track (L.dartSource ∅ d) := by
  have ⟨i, k, e, h⟩ := L.mem_trackDarts_dartSource ∅ d
  exact
    ⟨⟨i, k, e, (L.path i k).dart_fst_mem_support_of_mem_darts h⟩, i, k, e,
      (L.path i k).dart_snd_mem_support_of_mem_darts h⟩

private lemma vertexLabel_eq_of_mem_blocks {s t : L.AuxVertex ∅ Ψ} {v : V}
    (e : v ∈ L.blockVertices (L.vertexLabel a ∅ s))
    (d : v ∈ L.blockVertices (L.vertexLabel a ∅ t)) :
    L.vertexLabel a ∅ s = L.vertexLabel a ∅ t := by
  cases s <;> cases t
  all_goals
    first
    |
      exact
        congrArg Sum.inl
          ((fun {x y : V} (g : v ∈ L.track x) (f : v ∈ L.track y) =>
              Classical.byContradiction fun ne =>
                Set.disjoint_left.mp (L.pairwise_disjoint_track ne) g f)
            e d)
    |
      exact
        congrArg Sum.inr
          ((Set.mem_singleton_iff.1 e).symm.trans (Set.mem_singleton_iff.1 d))
    | rename_i b
      exact (b.2.2 ⟨_, Set.mem_singleton_iff.1 d ▸ e⟩).elim
    | rename_i b _
      exact (b.2.2 ⟨_, Set.mem_singleton_iff.1 e ▸ d⟩).elim

/-- The original vertices from which an auxiliary step may depart. -/
abbrev exitVertices (a : Ψ → A) (s : L.AuxVertex ∅ Ψ) :=
  AuxiliaryVertex.exits (fun l => L.track (a l).1) val val s

/-- The original vertices at which an auxiliary step may arrive. -/
abbrev entryVertices (L : Ladder G A B y) (s : L.AuxVertex ∅ Ψ) :=
  AuxiliaryVertex.entries (fun j : L.fresh => y j.1) val val s

private lemma mem_blockVertices_of_mem_exitVertices {s : L.AuxVertex ∅ Ψ} {v : V}
    (h : v ∈ exitVertices a s) : v ∈ L.blockVertices (L.vertexLabel a ∅ s) := by
  cases s with
  | source _
  | bare _ => exact h
  | sink _ => exact h.elim
  | dart d => exact Set.mem_singleton_iff.1 h ▸ (endpoints_mem_track d).1

private lemma mem_blockVertices_of_mem_entryVertices {s : L.AuxVertex ∅ Ψ} {v : V}
    (h : v ∈ L.entryVertices s) : v ∈ L.blockVertices (L.vertexLabel a ∅ s) := by
  cases s with
  | source _ => exact h.elim
  | bare _ => exact h
  | sink j =>
    have ⟨i, k, e⟩ := j.2.2
    exact
      ⟨i, k, e, by
        rw [show v = y j.1 from h, ← e]
        exact (L.path i k).start_mem_support⟩
  | dart d => exact Set.mem_singleton_iff.1 h ▸ (endpoints_mem_track d).2
variable (g : ApproachFamily a S)

lemma exists_exit_entry_eq_or_adj (i : ApproachDart g) :
    ∃ x ∈ exitVertices a i.2.1.fst, ∃ v ∈ L.entryVertices i.2.1.snd, x = v ∨ G.Adj x v :=
  (g i.1).follows _ i.2.2

/-- A chosen original vertex witnessing departure along an auxiliary dart. -/
@[expose] def stepTail (i : ApproachDart g) :=
  (exists_exit_entry_eq_or_adj g i).choose

/-- A chosen original vertex witnessing arrival along an auxiliary dart. -/
def stepHead (i : ApproachDart g) :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.2.choose

private lemma stepTail_mem_exitVertices (i : ApproachDart g) :
    stepTail g i ∈ exitVertices a i.2.1.fst :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.1

private lemma stepHead_mem_entryVertices (i : ApproachDart g) :
    stepHead g i ∈ L.entryVertices i.2.1.snd :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.2.choose_spec.1

private lemma fst_ne_terminal (i : ApproachDart g) : i.2.1.fst ≠ i.1.1 := by
  have h := (g i.1).path.support_nodup
  rw [← (g i.1).walk.map_fst_darts_append] at h
  exact fun eq =>
    (List.nodup_append.1 h).2.2 _ (List.mem_map.mpr ⟨_, i.2.2, rfl⟩) _ (by simp [eq]) rfl

private lemma source_index_eq_label (c : L.NonSourceCut S) {l : Ψ}
    (h : .source l ∈ SimpleGraph.Walk.support (g c).walk) : l = (g c).label := by
  rw [← (g c).walk.cons_tail_support] at h
  rcases List.mem_cons.1 h with eq | ht
  · exact AuxiliaryVertex.source.inj eq
  rw [← (g c).walk.map_snd_darts] at ht
  have ⟨d, b, eq⟩ := List.mem_map.mp ht
  have ⟨_, _, _, a, _⟩ := (g c).follows _ b
  rw [eq] at a
  exact a.elim

/-- Distinct approach paths use disjoint blocks before their terminal vertices. -/
abbrev disjointBlocks (g : ApproachFamily a S) :=
  ∀ b c,
    b ≠ c →
      ∀ u ∈ SimpleGraph.Walk.support (g b).walk,
        u ≠ b.1 →
          ∀ v ∈ SimpleGraph.Walk.support (g c).walk,
            v ≠ c.1 → L.vertexLabel a ∅ u ≠ L.vertexLabel a ∅ v

private lemma injective_stepTail
    (q :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).1 →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (k : disjointBlocks g) : Function.Injective (stepTail g) := by
  rintro i j eq
  have hi := (g i.1).walk.dart_fst_mem_support_of_mem_darts i.2.2
  have n := (g j.1).walk.dart_fst_mem_support_of_mem_darts j.2.2
  have m :=
    vertexLabel_eq_of_mem_blocks
      (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g i))
      (eq ▸ mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
  have f : i.1 = j.1 :=
    Classical.byContradiction fun ne =>
      k _ _ ne _ hi (fst_ne_terminal g i) _ n (fst_ne_terminal g j) m
  have ⟨c, i⟩ := i
  have ⟨b, j⟩ := j
  dsimp at f
  subst b
  have r {l : Ψ} {d : L.allowedDarts ∅}
    (s : .source l ∈ SimpleGraph.Walk.support (g c).walk)
    (u : .dart d ∈ SimpleGraph.Walk.support (g c).walk) (t : (a l).1 = L.dartSource ∅ d) :
    False := by
    obtain rfl := (source_index_eq_label g c s).symm
    exact q c d (t ▸ L.mem_trackDarts_dartSource ∅ d) u
  have p := stepTail_mem_exitVertices g ⟨c, i⟩
  have o := stepTail_mem_exitVertices g ⟨c, j⟩
  change L.vertexLabel a ∅ i.1.fst = L.vertexLabel a ∅ j.1.fst at m
  change _ ∈ exitVertices a i.1.fst at p
  change _ ∈ exitVertices a j.1.fst at o
  change i.1.fst ∈ _ at hi
  change j.1.fst ∈ _ at n
  have nd := (g c).path.support_nodup
  rw [← (g c).walk.map_fst_darts_append] at nd
  exact
    congrArg (Sigma.mk c)
      (Subtype.ext
        (List.inj_on_of_nodup_map (List.nodup_append.1 nd).1 i.2 j.2
          (by
            cases ei : i.1.fst <;> cases ej : j.1.fst <;> rw [ei] at hi p m <;>
              rw [ej] at n o m
            all_goals
              first
              | exact p.elim
              | exact o.elim
              |
                solve
                | cases m
              | exact congrArg _ (Subtype.ext (Sum.inr.inj m))
              |
                exact
                  congrArg _
                    ((source_index_eq_label g c hi).trans
                      (source_index_eq_label g c n).symm)
              | exact (r hi n (Sum.inl.inj m)).elim
              | exact (r n hi (Sum.inl.inj m).symm).elim
              |
                exact
                  congrArg _
                    (L.injective_fst_and_snd.1
                      ((Set.mem_singleton_iff.1 p).symm.trans
                        (eq.trans (Set.mem_singleton_iff.1 o)))))))
end Ladder

section
open Set Relation

private lemma finite_ancestors_of_add_edges {J C : Type z} (n : VertexRelation V) (m : J → C)
    (f head : J → V) (a : ∀ z, {x | Relation.ReflTransGen n x z}.Finite)
    (e : ∀ c, {j | m j = c}.Finite) (d : ∀ v, {j | head j = v}.Finite)
    (b : ∀ i j, Relation.ReflTransGen n (head i) (f j) → m i = m j) (z : V) :
    {x | Relation.ReflTransGen (fun u v => n u v ∨ ∃ i, f i = u ∧ head i = v) x z}.Finite := by
  let g := {i | head i ∈ ({x | Relation.ReflTransGen n x z})}
  let p := {i | m i ∈ m '' g}
  apply
    ((a z).union
        (((((a z).preimage' fun w _ => d w).image m).preimage' fun c _ => e c).biUnion
          fun i _ => a (f i))).subset
  intro u AH
  induction AH using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | head step _ ih =>
    rcases step with step | ⟨i, rfl, rfl⟩
    · rcases ih with hz | more
      · exact Or.inl (hz.head step)
      have ⟨j, o, h⟩ := mem_iUnion₂.1 more
      exact Or.inr (mem_iUnion₂.2 ⟨j, o, h.head step⟩)
    · apply Or.inr
      apply mem_iUnion₂.2
      refine ⟨i, ?_, Relation.ReflTransGen.refl⟩
      rcases ih with hz | more
      · exact ⟨i, hz, rfl⟩
      have ⟨j, o, h⟩ := mem_iUnion₂.1 more
      change m i ∈ m '' g
      rw [b i j h]
      exact o
end

namespace Ladder
open Set Relation
variable {I : Type z} [LinearOrder I] {y : I → V}
variable {L : Ladder G A B y} {Ψ : Set I} {a : Ψ → A} {S : Set (L.AuxVertex ∅ Ψ)}
variable (g : ApproachFamily a S)

/-- Every forward walk from a source to a fresh sink meets the separator. -/
abbrev separatesSinks (a : Ψ → A) (S : Set (L.AuxVertex ∅ Ψ)) :=
  ∀ (x : Ψ) (j : L.fresh) (q : L.auxGraph.Walk (.source x) (.sink j)),
    Follows (L.step a ∅) q → ∃ v ∈ SimpleGraph.Walk.support q, v ∈ S

private lemma stepTail_notMem_entryNeighborhood (d : separatesSinks a S) (i : ApproachDart g) :
    stepTail g i ∉ L.entryNeighborhood a S := by
  let p := (g i.1).walk
  have b :=
    separates_from_nonterminal_of_path (Y :=
      Set.range (AuxiliaryVertex.sink : L.fresh → L.AuxVertex ∅ Ψ)) p (g i.1).path
      (g i.1).follows (g i.1).clean (fun v ⟨j, e⟩ => e ▸ d (g i.1).label j) i.2.1.fst
      (p.dart_fst_mem_support_of_mem_darts i.2.2) (fst_ne_terminal g i)
  rintro ⟨z, ⟨t, live, recv⟩, edge⟩
  have ⟨j, q, k, c⟩ :=
    L.mem_live_of_step a b.1 live ⟨_, stepTail_mem_exitVertices g i, z, recv, edge⟩
  have ⟨v, f, h⟩ := b.2 _ ⟨j, rfl⟩ q k
  exact c v f h

private lemma stepTail_notMem_boundaryCut (f : separatesSinks a S)
    (m : ∀ i, (a i).1 ∉ Set.range (L.start i.1)) (i : ApproachDart g) :
    stepTail g i ∉ L.boundaryCut a S := by
  intro h
  have ⟨t, c⟩ := h.1.resolve_left (fun h => stepTail_notMem_entryNeighborhood g f i h.1)
  have k := stepTail_mem_exitVertices g i
  cases eq : i.2.1.fst with
  | sink _ =>
    rw [eq] at k
    exact k.elim
  | dart d =>
    rw [eq] at k
    exact L.fst_notMem_eventualSet d (Set.mem_singleton_iff.1 k ▸ ⟨t, c⟩)
  | bare b =>
    rw [eq] at k
    have mem := Set.mem_singleton_iff.1 k ▸ c t le_rfl
    exact b.2.2 ⟨_, t, ⟨b.1, mem⟩, rfl, (L.path t ⟨b.1, mem⟩).end_mem_support⟩
  | source l =>
    rw [eq] at k
    exact
      (L.track_subset_roof_sdiff_of_notMem_range (a l).2
            (L.notMem_range_start_of_le (le_max_left l.1 t)
              ((L.wave l.1).sources_subset_roof (Or.inl (a l).2)) (m l))
            k).2
        (c (max l.1 t) (le_max_right ..))

/-- An uncut track step whose tail is neither redirected nor a boundary vertex. -/
def retainedStep (x v : V) : Prop :=
  ∃ d : L.allowedDarts ∅,
    d.1.fst = x ∧
      d.1.snd = v ∧
        AuxiliaryVertex.dart d ∉ S ∧ x ∉ Set.range (stepTail g) ∧ x ∉ L.boundaryCut a S

/-- A retained track step or a step chosen along an approach path. -/
def reroutedStep (x v : V) : Prop :=
  retainedStep g x v ∨ ∃ i, stepTail g i = x ∧ stepHead g i = v

private lemma finite_ancestors_retainedStep (v : V) :
    {x | Relation.ReflTransGen (retainedStep g) x v}.Finite := by
  by_cases b : ∃ u, v ∈ L.track u
  · have ⟨_, i, k, _, a⟩ := b
    apply (SimpleGraph.Walk.support (L.path i k)).finite_toSet.subset
    intro x AH
    induction AH using Relation.ReflTransGen.head_induction_on with
    | refl => exact a
    | head step _ ih =>
      obtain ⟨d, rfl, rfl, _⟩ := step
      exact
        (L.path i k).dart_fst_mem_support_of_mem_darts
          (L.mem_darts_of_snd_mem_support i k d ih)
  · apply (Set.finite_singleton v).subset
    intro x AH
    rcases AH.cases_tail with eq | ⟨_, _, d, _, rfl, _⟩
    · exact eq.symm
    · exact (b ⟨_, (endpoints_mem_track d).2⟩).elim

private lemma eq_or_adj_of_reroutedStep {x v} : reroutedStep g x v → x = v ∨ G.Adj x v
  | Or.inl ⟨d, eq, e, _⟩ => eq ▸ e ▸ Or.inr d.1.adj
  | Or.inr ⟨i, eq, e⟩ =>
    eq ▸ e ▸ (exists_exit_entry_eq_or_adj g i).choose_spec.2.choose_spec.2

private lemma reroutedStep_right_unique (a : Function.Injective (stepTail g)) {u v w} :
    reroutedStep g u v → reroutedStep g u w → v = w := by
  rintro (⟨d, rfl, rfl, _, out, _⟩ | ⟨i, rfl, rfl⟩) h
  · rcases h with ⟨e, eq, rfl, _⟩ | ⟨i, eq, _⟩
    · exact
        congrArg (fun t : L.allowedDarts ∅ => t.1.snd) (L.injective_fst_and_snd.1 eq).symm
    · exact (out ⟨i, eq⟩).elim
  · rcases h with ⟨_, _, _, _, out, _⟩ | ⟨j, eq, rfl⟩
    · exact (out ⟨i, rfl⟩).elim
    · exact congrArg (stepHead g) (a eq).symm

private lemma not_reroutedStep_of_mem_boundaryCut (c : separatesSinks a S)
    (b : ∀ i, (a i).1 ∉ Set.range (L.start i.1)) {k} (d : k ∈ L.boundaryCut a S) {v} :
    ¬reroutedStep g k v := by
  rintro (⟨_, _, _, _, _, off⟩ | ⟨i, rfl, _⟩)
  · exact off d
  · exact stepTail_notMem_boundaryCut g c b i d

private lemma mem_track_iff_of_retainedStep {x v t} (h : retainedStep g x v) :
    x ∈ L.track t ↔ v ∈ L.track t := by
  obtain ⟨d, rfl, rfl, _⟩ := h
  have a := endpoints_mem_track d
  constructor
  · intro b
    exact
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne) a.1 b) ▸
        a.2
  · intro c
    exact
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne) a.2 c) ▸
        a.1

private lemma not_reachable_of_omitted_label [OrderBot I] (e : IsFree G A B) (l : Ψ)
    (f : Disjoint (L.track (a l).1) (L.boundaryCut a S))
    (d :
      ∀ c v, v ∈ SimpleGraph.Walk.support (g c).walk → L.vertexLabel a ∅ v ≠ .inl (a l).1)
    {k} (m : k ∈ L.boundaryCut a S) : ¬Relation.ReflTransGen (reroutedStep g) (a l).1 k := by
  have ⟨t, eq⟩ := L.sources_subset_range_start_bot e (a l).2
  intro b
  apply Set.disjoint_left.mp f _ m
  clear m
  induction b with
  | refl => exact ⟨⊥, t, eq, eq ▸ (L.path ⊥ t).start_mem_support⟩
  | tail _ step ih =>
    rcases step with h | ⟨i, rfl, rfl⟩
    · exact (mem_track_iff_of_retainedStep g h).1 ih
    · exact
        (d _ _ ((g i.1).walk.dart_fst_mem_support_of_mem_darts i.2.2)
            (vertexLabel_eq_of_mem_blocks
              (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g i)) (s :=
              i.2.1.fst) (t := .source l) ih)).elim

private lemma mem_track_iff_of_retained_steps {x v t}
    (h : Relation.ReflTransGen (retainedStep g) x v) : x ∈ L.track t ↔ v ∈ L.track t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (mem_track_iff_of_retainedStep g step)

private lemma eq_offTrack_iff_of_retained_steps {x v} (b : L.offTrack)
    (h : Relation.ReflTransGen (retainedStep g) x v) : x = b.1 ↔ v = b.1 := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨d, rfl, rfl, _⟩ := step
    exact
      ih.trans
        ⟨fun e => (b.2.2 ⟨_, e ▸ (endpoints_mem_track d).1⟩).elim, fun e =>
          (b.2.2 ⟨_, e ▸ (endpoints_mem_track d).2⟩).elim⟩

private lemma vertexLabel_eq_of_retained_steps (i j : ApproachDart g)
    (h : Relation.ReflTransGen (retainedStep g) (stepHead g i) (stepTail g j)) :
    L.vertexLabel a ∅ i.2.1.snd = L.vertexLabel a ∅ j.2.1.fst := by
  apply
    vertexLabel_eq_of_mem_blocks _
      (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
  have hi :=
    mem_blockVertices_of_mem_entryVertices (a := a) (stepHead_mem_entryVertices g i)
  cases eq : i.2.1.snd <;> rw [eq] at hi
  all_goals
    first
    | exact (mem_track_iff_of_retained_steps g h).1 hi
    | exact (eq_offTrack_iff_of_retained_steps g _ h).1 hi

private lemma exists_track_walk_of_retained_steps {u v t}
    (h : Relation.ReflTransGen (retainedStep g) u v) (b : v ∈ L.track t) :
    ∃ p : SimpleGraph.Walk G u v,
      ∀ d ∈ p.darts,
        ∃ hn : d ∈ L.allowedDarts ∅, (⟨d, hn⟩ : L.allowedDarts ∅) ∈ L.trackDarts ∅ t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, by simp⟩
  | head step hr ih =>
    obtain ⟨e, rfl, rfl, _⟩ := step
    have ⟨q, c⟩ := ih
    refine ⟨q.cons e.1.adj, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hm
    · exact
        ⟨e.2,
          (Classical.byContradiction fun ne =>
              Set.disjoint_left.mp (L.pairwise_disjoint_track ne) (endpoints_mem_track e).2
                ((mem_track_iff_of_retained_steps g hr).2 b)) ▸
            L.mem_trackDarts_dartSource ∅ e⟩
    · exact c d hm

private lemma terminal_eq_of_retained_steps (q : disjointBlocks g) (i j : ApproachDart g)
    (h : Relation.ReflTransGen (retainedStep g) (stepHead g i) (stepTail g j)) :
    i.1 = j.1 := by
  by_contra ne
  have r := (g j.1).walk.dart_fst_mem_support_of_mem_darts j.2.2
  have f := vertexLabel_eq_of_retained_steps g i j h
  have o : i.2.1.snd = i.1.1 :=
    Classical.byContradiction fun no =>
      q _ _ ne _ ((g i.1).walk.dart_snd_mem_support_of_mem_darts i.2.2) no _ r
        (fst_ne_terminal g j) f
  have mem : i.2.1.snd ∈ S := by
    rw [o]
    exact i.1.2.1
  have p : j.2.1.fst ∉ S := fun hs => fst_ne_terminal g j ((g j.1).clean _ r hs)
  have n := stepHead_mem_entryVertices g i
  have m := stepTail_mem_exitVertices g j
  have k := fst_ne_terminal g j
  cases ei : i.2.1.snd <;> cases ej : j.2.1.fst <;> rw [ei] at f mem n <;>
    rw [ej] at f p m r k
  all_goals
    try
      (first
        | exact n.elim
        | exact m.elim
        |
          solve
          | cases f)
  case bare.bare b c =>
    obtain rfl : b = c := Subtype.ext (Sum.inr.inj f)
    exact p mem
  case sink.source t l =>
    exact t.2.1 ((L.wave t.1).sources_subset_roof (Or.inl (Sum.inl.inj f ▸ (a l).2)))
  case sink.dart t d =>
    exact
      t.2.1
        ((L.wave t.1).sources_subset_roof
          (Or.inl (Sum.inl.inj f ▸ ((g j.1).internal_darts d r k).1)))
  case dart.source e
    l =>
    obtain rfl := (source_index_eq_label g j.1 r).symm
    exact (g j.1).track_avoids e (Sum.inl.inj f ▸ L.mem_trackDarts_dartSource ∅ e) mem
  case dart.dart e d =>
    have eq := Sum.inl.inj f
    have x := L.mem_trackDarts_dartSource ∅ d
    have v := Set.mem_singleton_iff.1 m ▸ (endpoints_mem_track d).1
    have ⟨w, s⟩ := exists_track_walk_of_retained_steps g h v
    have y : stepHead g i = e.1.snd := n
    have z : stepTail g j = d.1.fst := m
    let u := w.copy y z
    apply ((g j.1).internal_darts d r k).2.1
    refine
      ⟨_, e, eq ▸ L.mem_trackDarts_dartSource ∅ e, mem, _, u.append d.1.adj.toWalk, ?_, ?_⟩
    · simp
    · intro b hb
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at hb
      rcases hb with old | new
      · exact s b (by simpa [u] using old)
      · obtain rfl := List.mem_singleton.1 new
        exact ⟨d.2, x⟩

private lemma snd_ne_dartSource (d : L.allowedDarts ∅) : d.1.snd ≠ L.dartSource ∅ d := by
  have ⟨i, k, eq, b⟩ := L.mem_trackDarts_dartSource ∅ d
  intro e
  have nd := (L.simple i k).support_nodup
  rw [← (L.path i k).cons_tail_support] at nd
  exact
    (List.nodup_cons.1 nd).1
      ((L.path i k).map_snd_darts ▸ List.mem_map.mpr ⟨_, b, e.trans eq.symm⟩)

private lemma eq_of_common_entry {s t : L.AuxVertex ∅ Ψ} {v : V} (e : v ∈ L.entryVertices s)
    (c : v ∈ L.entryVertices t) (a : Ψ → A) : s = t := by
  have b :=
    vertexLabel_eq_of_mem_blocks (mem_blockVertices_of_mem_entryVertices (a := a) e)
      (mem_blockVertices_of_mem_entryVertices (a := a) c)
  cases s <;> cases t
  all_goals
    try
      (first
        | exact e.elim
        | exact c.elim
        |
          solve
          | cases b)
  case sink.sink j k =>
    exact congrArg _ (Subtype.ext (L.injOn_fresh j.2 k.2 (Sum.inl.inj b)))
  case sink.dart j d =>
    exact
      (snd_ne_dartSource d
          ((Set.mem_singleton_iff.1 c).symm.trans
            ((Set.mem_singleton_iff.1 e).trans (Sum.inl.inj b)))).elim
  case dart.sink d j =>
    exact
      (snd_ne_dartSource d
          ((Set.mem_singleton_iff.1 e).symm.trans
            ((Set.mem_singleton_iff.1 c).trans (Sum.inl.inj b).symm))).elim
  case bare.bare _ _ => exact congrArg _ (Subtype.ext (Sum.inr.inj b))
  case dart.dart _ _ =>
    exact
      congrArg _
        (L.injective_fst_and_snd.2
          ((Set.mem_singleton_iff.1 e).symm.trans (Set.mem_singleton_iff.1 c)))

private lemma injective_stepHead (f : disjointBlocks g) : Function.Injective (stepHead g) := by
  intro i j eq
  have d :=
    eq_of_common_entry (stepHead_mem_entryVertices g i)
      (eq ▸ stepHead_mem_entryVertices g j) a
  have hi := (g i.1).walk.dart_snd_mem_support_of_mem_darts i.2.2
  have k := (g j.1).walk.dart_snd_mem_support_of_mem_darts j.2.2
  have e : i.1 = j.1 := by
    by_contra ne
    by_cases left : i.2.1.snd = i.1.1
    · exact
        ne
          (Subtype.ext
            (left.symm.trans
              (d.trans
                ((g j.1).clean _ k
                  (by
                    rw [← d, left]
                    exact i.1.2.1)))))
    by_cases right : j.2.1.snd = j.1.1
    · exact
        left
          ((g i.1).clean _ hi
            (by
              rw [d, right]
              exact j.1.2.1))
    exact f _ _ ne _ hi left _ k right (congrArg (L.vertexLabel a ∅) d)
  have ⟨c, i⟩ := i
  have ⟨b, j⟩ := j
  dsimp at e
  subst b
  have nd := (g c).path.support_nodup.tail
  rw [← (g c).walk.map_snd_darts] at nd
  exact congrArg (Sigma.mk c) (Subtype.ext (List.inj_on_of_nodup_map nd i.2 j.2 d))

private lemma not_reachable_from_snd_to_fst (d : L.allowedDarts ∅) :
    ¬Relation.ReflTransGen (retainedStep g) d.1.snd d.1.fst := by
  let R (u v : V) := ∃ e : L.allowedDarts ∅, e.1.fst = u ∧ e.1.snd = v
  have ⟨i, k, _, t⟩ := d.2
  have c {u v} (p : SimpleGraph.Walk G u v) (w : ∀ e ∈ p.darts, e ∈ L.allowedDarts ∅)
    (o : Acc R u) : ∀ x ∈ SimpleGraph.Walk.support p, Acc R x := by
    induction p with
    | nil => exact fun _ h => List.mem_singleton.1 h ▸ o
    | @cons u b _ adj q ih =>
      exact fun _ h =>
        (List.mem_cons.1 h).elim (fun eq => eq ▸ o)
          (ih (fun d t => w d (List.mem_cons_of_mem _ t))
            (by
              constructor
              rintro x ⟨f, rfl, eq⟩
              have r : f = ⟨⟨(u, b), adj⟩, w _ List.mem_cons_self⟩ :=
                L.injective_fst_and_snd.2 eq
              exact r ▸ o)
            _)
  have A :=
    c _ (fun e r => ⟨i, k, by simp, r⟩)
      (by
        constructor
        rintro x ⟨e, _, eq⟩
        have j : L.dartSource ∅ e = L.start i k :=
          Classical.byContradiction fun ne =>
            Set.disjoint_left.mp (L.pairwise_disjoint_track ne) (endpoints_mem_track e).2
              ⟨i, k, rfl, by
                rw [eq]
                exact (L.path i k).start_mem_support⟩
        exact (snd_ne_dartSource e (eq.trans j.symm)).elim)
      _ ((L.path i k).dart_fst_mem_support_of_mem_darts t)
  have y {x} (h : Acc (TransGen R) x) : ¬TransGen R x x := by
    induction h with
    | intro _ _ ih => exact fun a => ih _ a a
  intro n
  have l {z} (b : Relation.ReflTransGen (retainedStep g) d.1.snd z) :
    TransGen R d.1.fst z := by
    induction b with
    | refl => exact .single ⟨d, rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨e, rfl, rfl, _⟩ := step
      exact ih.tail ⟨e, rfl, rfl⟩
  exact y A.transGen (l n)

private lemma exists_incoming_dart_of_ne_source (c : L.NonSourceCut S) {s}
    (a : s ∈ SimpleGraph.Walk.support (g c).walk) (ne : s ≠ .source (g c).label) :
    ∃ i : ApproachDart g, i.2.1.snd = s := by
  rw [← (g c).walk.cons_tail_support] at a
  have h := (List.mem_cons.1 a).resolve_left ne
  rw [← (g c).walk.map_snd_darts] at h
  have ⟨d, b, eq⟩ := List.mem_map.mp h
  exact ⟨⟨c, ⟨d, b⟩⟩, eq⟩

private lemma exists_stepHead_of_mem_separator {s : L.AuxVertex ∅ Ψ} (f : s ∈ S)
    (b : ∀ l, s ≠ .source l) {v} (d : v ∈ L.entryVertices s) : ∃ i, stepHead g i = v := by
  let c : L.NonSourceCut S :=
    ⟨s, f, fun h => by
      have ⟨_, l, _, e⟩ := Set.mem_iUnion.1 h
      exact b l e⟩
  have ⟨i, eq⟩ := exists_incoming_dart_of_ne_source g c (g c).walk.end_mem_support (b _)
  have a := stepHead_mem_entryVertices g i
  change i.2.1.snd = s at eq
  rw [eq] at a
  refine ⟨i, ?_⟩
  cases s <;>
    first
    | exact d.elim
    | exact (Set.mem_singleton_iff.1 a).trans (Set.mem_singleton_iff.1 d).symm

/-- A boundary vertex or the tail of a chosen approach step. -/
abbrev isStop (v : V) :=
  v ∈ L.boundaryCut a S ∨ v ∈ Set.range (stepTail g)

private lemma exists_retained_prefix_to_stop {u k} (b : Relation.ReflTransGen (reroutedStep g) u k)
    (d : k ∈ L.boundaryCut a S) :
    ∃ t, Relation.ReflTransGen (retainedStep g) u t ∧ isStop g t := by
  induction b using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .refl, Or.inl d⟩
  | head step _ ih =>
    rcases step with old | ⟨i, rfl, _⟩
    · have ⟨t, h, c⟩ := ih
      exact ⟨t, h.head old, c⟩
    · exact ⟨_, .refl, Or.inr ⟨i, rfl⟩⟩

private lemma notMem_entry_of_retained_steps {v t} (h : Relation.ReflTransGen (retainedStep g) v t)
    (e : t ∉ L.entry a S) : v ∉ L.entry a S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact e
  | head step _ ih =>
    obtain ⟨d, rfl, rfl, b, _⟩ := step
    exact fun c => ih (L.snd_mem_entry_and_notMem_boundaryCut a d b ⟨_, c, Or.inl rfl⟩).1

private lemma exists_stepHead_of_mem_walk (c : L.NonSourceCut S) {s}
    (a : s ∈ SimpleGraph.Walk.support (g c).walk) (ne : ∀ l, s ≠ .source l) {v}
    (b : v ∈ L.entryVertices s) : ∃ i, stepHead g i = v := by
  have ⟨i, eq⟩ := exists_incoming_dart_of_ne_source g c a (ne _)
  have h := stepHead_mem_entryVertices g i
  rw [eq] at h
  refine ⟨i, ?_⟩
  cases s <;>
    first
    | exact b.elim
    | exact (Set.mem_singleton_iff.1 h).trans (Set.mem_singleton_iff.1 b).symm

private lemma eq_stepTail_of_mem_source_track (o : separatesSinks a S)
    (w : ∀ i, (a i).1 ∉ Set.range (L.start i.1))
    (x :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).1 →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (k : disjointBlocks g) (i : ApproachDart g) {l : Ψ} (src : i.2.1.fst = .source l) {t}
    (y : t ∈ L.track (a l).1) (D : isStop g t) : t = stepTail g i := by
  have hi := (g i.1).walk.dart_fst_mem_support_of_mem_darts i.2.2
  have A := fst_ne_terminal g i
  rw [src] at hi A
  rcases D with hb | ⟨j, rfl⟩
  · exfalso
    rcases hb.1 with ⟨⟨v, ⟨s, live, recv⟩, edge⟩, _⟩ | ⟨n, stable⟩
    · have ⟨j, q, F, H⟩ :=
        L.mem_live_of_step a (fun B => A ((g i.1).clean _ hi B)) live ⟨t, y, v, recv, edge⟩
      have ⟨v, C, B⟩ := o l j q F
      exact H v C B
    · exact
        (L.track_subset_roof_sdiff_of_notMem_range (a l).2
              (L.notMem_range_start_of_le (le_max_left l.1 n)
                ((L.wave l.1).sources_subset_roof (Or.inl (a l).2)) (w l))
              y).2
          (stable _ (le_max_right ..))
  · have p :=
      vertexLabel_eq_of_mem_blocks (s := .source l) (t := j.2.1.fst) y
        (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
    have u := (g j.1).walk.dart_fst_mem_support_of_mem_darts j.2.2
    have G : i.1 = j.1 :=
      Classical.byContradiction fun ne => k _ _ ne _ hi A _ u (fst_ne_terminal g j) p
    have ⟨b, i⟩ := i
    have ⟨c, j⟩ := j
    dsimp at G
    subst c
    change L.vertexLabel a ∅ (.source l) = L.vertexLabel a ∅ j.1.fst at p
    change j.1.fst ∈ _ at u
    have r := stepTail_mem_exitVertices g ⟨b, j⟩
    change _ ∈ exitVertices a j.1.fst at r
    have nd := (g b).path.support_nodup
    rw [← (g b).walk.map_fst_darts_append] at nd
    obtain rfl : i = j :=
      Subtype.ext
        (List.inj_on_of_nodup_map (List.nodup_append.1 nd).1 i.2 j.2
          (by
            cases ej : j.1.fst with
            | sink _ =>
              rw [ej] at r
              exact r.elim
            | bare _ =>
              rw [ej] at p
              cases p
            | dart d =>
              rw [ej] at p u
              exact
                (x b d
                    ((Sum.inl.inj p).symm.trans
                        (congrArg (fun z : Ψ => (a z).1) (source_index_eq_label g _ hi)) ▸
                      L.mem_trackDarts_dartSource ∅ d)
                    u).elim
            | source m =>
              rw [ej] at u
              exact
                src.trans
                  (congrArg AuxiliaryVertex.source
                    ((source_index_eq_label g _ hi).trans
                      (source_index_eq_label g _ u).symm))))
    rfl

private lemma initial_mem_sources_of_reaches_cut [WellFoundedLT I] (H : separatesSinks a S)
    (F : ∀ i, (a i).1 ∉ Set.range (L.start i.1))
    (Q :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).1 →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (K : disjointBlocks g) {v k} (Y : k ∈ L.boundaryCut a S)
    (C : Relation.ReflTransGen (reroutedStep g) v k) (z : ∀ u, ¬reroutedStep g u v) :
    v ∈ A := by
  have ⟨t, o, x⟩ := exists_retained_prefix_to_stop g C Y
  have q :=
    notMem_entry_of_retained_steps g o
      ((by
        rcases x with hk | ⟨i, rfl⟩
        · exact hk.2
        · exact fun b => stepTail_notMem_entryNeighborhood g H i ⟨_, b, Or.inl rfl⟩))
  have m : ¬∃ i, stepHead g i = v := fun ⟨i, e⟩ => z _ (Or.inr ⟨i, rfl, e⟩)
  by_cases O : ∃ u, v ∈ L.track u
  · have ⟨u, n, P, src, U⟩ := O
    rw [← (L.path n P).cons_tail_support] at U
    rcases List.mem_cons.1 U with origin | later
    · rcases L.start_mem_or_eq_fresh P with ground | ⟨j, hj, _, eq⟩
      · exact origin ▸ ground
      let b : L.fresh := ⟨j, hj⟩
      have V := origin.trans eq.symm
      by_cases N : (.sink b : L.AuxVertex ∅ Ψ) ∈ S
      · exact
          (m
              (exists_stepHead_of_mem_separator g N
                (by
                  intro l
                  simp)
                V)).elim
      · exact (q ⟨.sink b, ⟨b, .nil, by simp [Follows], by simpa using N⟩, V⟩).elim
    rw [← (L.path n P).map_snd_darts] at later
    have ⟨e, Z, eq⟩ := List.mem_map.mp later
    let d : L.allowedDarts ∅ := ⟨e, n, P, by simp, Z⟩
    change d.1.snd = v at eq
    subst v
    by_cases N : .dart d ∈ S
    · exact
        (m
            (exists_stepHead_of_mem_separator g N
              (by
                intro l
                simp)
              rfl)).elim
    by_cases r : d.1.fst ∈ L.boundaryCut a S
    · exact
        (q
            (L.snd_mem_entry_and_notMem_boundaryCut a d N
                (r.1.resolve_right (L.fst_notMem_eventualSet d)).1).1).elim
    by_cases E : d.1.fst ∈ Set.range (stepTail g)
    · have ⟨i, hi⟩ := E
      have h := stepTail_mem_exitVertices g i
      have w := (g i.1).walk.dart_fst_mem_support_of_mem_darts i.2.2
      cases si : i.2.1.fst with
      | sink _ =>
        rw [si] at h
        exact h.elim
      | bare b =>
        rw [si] at h
        exact
          (b.2.2
              ⟨_,
                hi.symm.trans (Set.mem_singleton_iff.1 h) ▸ (endpoints_mem_track d).1⟩).elim
      | dart f =>
        rw [si] at h w
        have ef := L.injective_fst_and_snd.1 ((Set.mem_singleton_iff.1 h).symm.trans hi)
        subst f
        exact
          (m
              (exists_stepHead_of_mem_walk g _ w
                (by
                  intro l
                  simp)
                rfl)).elim
      | source l =>
        rw [si] at h
        have W := hi ▸ h
        exact
          (not_reachable_from_snd_to_fst g d
              (((eq_stepTail_of_mem_source_track g H F Q K i si
                      ((mem_track_iff_of_retained_steps g o).1
                        ((Classical.byContradiction fun ne =>
                            Set.disjoint_left.mp (L.pairwise_disjoint_track ne)
                              (endpoints_mem_track d).1 W) ▸
                          (endpoints_mem_track d).2))
                      x).trans
                  hi) ▸
                o)).elim
    · exact (z _ (Or.inl ⟨d, rfl, rfl, N, E, r⟩)).elim
  · have R : v = t := by
      rcases o.cases_head with e | ⟨_, ⟨d, rfl, _⟩, _⟩
      · exact e
      · exact (O ⟨_, (endpoints_mem_track d).1⟩).elim
    subst t
    rcases x with hb | ⟨i, eq⟩
    · exact
        (m
            (exists_stepHead_of_mem_separator g
              (L.bare_mem_separator_of_mem_boundaryCut a
                (⟨v, (hb.1.elim And.right (fun J _ _ p => ⟨v, p.start_mem_support, J⟩)), O⟩)
                hb)
              (by
                intro l
                simp)
              rfl)).elim
    · have h := stepTail_mem_exitVertices g i
      have w := (g i.1).walk.dart_fst_mem_support_of_mem_darts i.2.2
      rw [eq] at h
      cases si : i.2.1.fst with
      | source _ =>
        rw [si] at h
        exact (O ⟨_, h⟩).elim
      | dart d =>
        rw [si] at h
        exact (O ⟨_, Set.mem_singleton_iff.1 h ▸ (endpoints_mem_track d).1⟩).elim
      | sink _ =>
        rw [si] at h
        exact h.elim
      | bare b =>
        rw [si] at h w
        exact
          (m
              (exists_stepHead_of_mem_walk g _ w
                (by
                  intro l
                  simp)
                h)).elim
open Cardinal Order in
lemma noStationaryOmission_of_unhindered [WellFoundedLT I] [IsRegularCardinalOrder I]
    [OrderBot I] (b : IsFree G A B) (d : Cardinal.aleph0 < cof I) :
    L.NoStationaryOmission := by
  intro Ψ D a inj e
  have ⟨S, l, cut, roof, m, g, i, j, f⟩ :=
    L.exists_separator_missing_source_track b d D a inj e
  have ⟨s, p, h, c⟩ :=
    exists_disjoint_paths_of_finite_ancestors G A (L.boundaryCut a S) (reroutedStep g)
      (eq_or_adj_of_reroutedStep g) (reroutedStep_right_unique g (injective_stepTail g i f))
      (fun _ hk _ => not_reroutedStep_of_mem_boundaryCut g cut e hk)
      (fun k _ =>
        (by
          apply
            finite_ancestors_of_add_edges (retainedStep g) _ _ _
              (finite_ancestors_retainedStep g) _ _ (terminal_eq_of_retained_steps g f)
          · intro c
            let T := { d : L.auxGraph.Dart // d ∈ (g c).walk.darts }
            have : Finite T := (g c).walk.darts.finite_toSet.to_subtype
            apply (Set.finite_range (fun d : T => ⟨c, d⟩)).subset
            rintro ⟨b, i⟩ rfl
            exact ⟨i, rfl⟩
          · exact fun w =>
              (Set.finite_singleton w).preimage (injective_stepHead g f).injOn))
      (fun _ hk _ hr => initial_mem_sources_of_reaches_cut g cut e i f hk hr)
  have ⟨k, eq⟩ :=
    sources_subset_range_of_disjoint_paths b roof s p (fun k => (h k).1)
      (fun k => (h k).2.1) c (a l).2
  exact
    not_reachable_of_omitted_label g b l m j k.2 (eq ▸ (h k).2.2 _ (p k).start_mem_support)
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y)

private lemma exists_suffix_walk_of_support_append {u v x z : V} (p : SimpleGraph.Walk G u v)
    (q : SimpleGraph.Walk G x z) {l : List V}
    (eq : SimpleGraph.Walk.support q = SimpleGraph.Walk.support p ++ l) :
    ∃ w : SimpleGraph.Walk G v z, SimpleGraph.Walk.support w = v :: l := by
  induction p generalizing x with
  | @nil u =>
    exact
      ⟨q.copy
          (by
            rw [← q.cons_tail_support] at eq
            exact (List.cons.inj eq).1)
          rfl,
        (SimpleGraph.Walk.support_copy ..).trans eq⟩
  | cons adj p ih =>
    cases q with
    | nil =>
      have a := congrArg List.length eq
      simp at a
    | cons _ q => exact ih q (List.cons.inj eq).2

lemma exists_disjoint_path_extensions {i j} (le : i ≤ j) :
    ∃ (b : L.ends i → V) (w : ∀ k, SimpleGraph.Walk G k.1 (b k)),
      (∀ k,
          (w k).IsPath ∧
            (L.start i k ∈ Set.range (L.start j) →
                ∃ f : L.ends j,
                  b k = f.1 ∧
                    L.start j f = L.start i k ∧
                      SimpleGraph.Walk.support (L.path j f) =
                        SimpleGraph.Walk.support (L.path i k) ++
                          (SimpleGraph.Walk.support (w k)).tail) ∧
              ∀ v ∈ SimpleGraph.Walk.support (w k),
                v ∈ L.track (L.start i k) ∧
                  v ∈ roofSet G B (L.ends j) ∧ (v = k.1 ∨ v ∉ roofSet G B (L.ends i))) ∧
        Pairwise fun i j =>
          Disjoint {z | z ∈ SimpleGraph.Walk.support (w i)}
            {z | z ∈ SimpleGraph.Walk.support (w j)} := by
  have m (k) :
    ∃ (z : V) (w : SimpleGraph.Walk G k.1 z),
      w.IsPath ∧
        (L.start i k ∈ Set.range (L.start j) →
            ∃ f : L.ends j,
              z = f.1 ∧
                L.start j f = L.start i k ∧
                  SimpleGraph.Walk.support (L.path j f) =
                    SimpleGraph.Walk.support (L.path i k) ++
                      (SimpleGraph.Walk.support w).tail) ∧
          ∀ v ∈ SimpleGraph.Walk.support w,
            v ∈ L.track (L.start i k) ∧
              v ∈ roofSet G B (L.ends j) ∧ (v = k.1 ∨ v ∉ roofSet G B (L.ends i)) := by
    by_cases a : L.start i k ∈ Set.range (L.start j)
    · have ⟨t, d⟩ := a
      have ⟨q, l, eq, e⟩ :=
        (L.extends_path i j le t).resolve_left
          (fun n => n _ (L.path j t).start_mem_support (d ▸ L.start_mem_roof i k))
      have u : q = k :=
        Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.disjoint i ne) (L.path i q).start_mem_support
            (by
              rw [(L.start_eq_of_support_append eq).symm.trans d]
              exact (L.path i k).start_mem_support)
      subst q
      have ⟨w, r⟩ := exists_suffix_walk_of_support_append _ _ eq
      have tail :
        SimpleGraph.Walk.support (L.path j t) =
          (SimpleGraph.Walk.support (L.path i k)).dropLast ++ SimpleGraph.Walk.support w := by
        rw [eq, r, ← List.singleton_append, ← List.append_assoc,
          (L.path i k).dropLast_support_concat]
      refine
        ⟨_, w,
          (SimpleGraph.Walk.isPath_def _).2
            (List.nodup_append.1 (tail ▸ (L.simple j t).support_nodup)).2.1,
          fun _ => ⟨t, rfl, d, by simpa [r] using eq⟩, fun v o =>
          ⟨⟨j, t, d, tail ▸ List.mem_append_right _ o⟩,
            L.mem_roof_of_mem_path j t (tail ▸ List.mem_append_right _ o), ?_⟩⟩
      exact (List.mem_cons.1 (r ▸ o)).imp_right (e v)
    · refine ⟨_, .nil, Walk.IsPath.nil, fun h => (a h).elim, fun v o => ?_⟩
      obtain rfl := List.mem_singleton.1 o
      exact
        ⟨⟨i, k, rfl, (L.path i k).end_mem_support⟩, L.mono le (subset_roof k.2), Or.inl rfl⟩
  choose b w valid using m
  refine ⟨b, w, valid, fun k t ne => Set.disjoint_left.mpr fun z hk ht => ?_⟩
  exact
    Set.disjoint_left.mp
      (L.pairwise_disjoint_track
        (fun eq =>
          Set.disjoint_left.mp (L.disjoint i ne) (L.path i k).start_mem_support
            (by
              rw [eq]
              exact (L.path i t).start_mem_support)))
      ((valid k).2.2 z hk).1 ((valid t).2.2 z ht).1
end Ladder

section
open Set Cardinal Order

open scoped Classical in
private lemma roof_subset_roof_of_subset_roof {S T : Set V} (h : S ⊆ roofSet G B T) :
    roofSet G B S ⊆ roofSet G B T := by
  intro v d b hb p
  have ⟨s, c, a⟩ := d b hb p
  have ⟨t, e, mem⟩ := h a b hb (p.dropUntil s c)
  exact ⟨t, p.support_dropUntil_subset_support c e, mem⟩

open scoped Classical in
private lemma preimage_eq_essential_of_subset_roof {D T : Set V} (c : D ⊆ roofSet G B T)
    (f : T ⊆ essential G B T) :
    Set.preimage val T =
      essential (G.induce Dᶜ) (Set.preimage val B) (Set.preimage val T) := by
  refine Subset.antisymm (fun z hz => ?_) (fun _ h => h.1)
  have ⟨_, b, hb, p, only⟩ := f hz
  let q := p.toPath.1
  have d (x) (n : x ∈ SimpleGraph.Walk.support q) :=
    only x (p.support_toPath_subset_support n)
  refine
    ⟨hz, _, hb,
      (q.induce Dᶜ
        (fun x (n : x ∈ SimpleGraph.Walk.support q) =>
          by
          intro r
          have ⟨t, o, mem⟩ := c r b hb (q.dropUntil x n)
          have i := d t (q.support_dropUntil_subset_support n o) mem ▸ o
          by_cases e : x = z.1
          · exact z.2 (e ▸ r)
          have ⟨l, eq⟩ := q.support_dropUntil_suffix_support n
          cases l with
          |
            nil =>
            have m : z.1 = x := by
              change
                SimpleGraph.Walk.support (q.dropUntil x n) =
                  SimpleGraph.Walk.support q at eq
              rw [← (q.dropUntil x n).cons_tail_support, ← q.cons_tail_support] at eq
              exact (List.cons.inj eq).1.symm
            exact e m.symm
          | cons u l =>
            have nd := p.toPath.2.support_nodup
            change (SimpleGraph.Walk.support q).Nodup at nd
            rw [← q.cons_tail_support] at nd
            exact
              (List.nodup_cons.1 nd).1
                (by
                  rw [← eq]
                  exact List.mem_append_right _ i))),
      fun t o hit => Subtype.ext (d _ (val_mem_support_of_mem_induce o) hit)⟩

/-- A family of walks indexed by their distinct terminal vertices. -/
structure TerminalWalks (G : SimpleGraph V) where
  /-- The set of terminal vertices used as indices. -/
  terminals : Set V
  /-- The starting vertex of each walk. -/
  start : terminals → V
  /-- The walk ending at each designated terminal vertex. -/
  walk : ∀ k, SimpleGraph.Walk G (start k) k.1

/-- Forget the path and disjointness conditions on a family indexed by terminals. -/
@[expose] def toTerminalWalks (W : PathFamily G A) : TerminalWalks G :=
  ⟨W.ends, W.start, W.walk⟩

/-- The terminal vertices and corresponding walks at one level of a ladder. -/
abbrev Ladder.rung {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y) (i : I) :
    TerminalWalks G :=
  ⟨L.ends i, L.start i, L.path i⟩

/-- The complement of the roof with its boundary restored. -/
abbrev remainder (G : SimpleGraph V) (B T : Set V) :=
  (roofSet G B T \ T)ᶜ

/-- The boundary as a subset of the remaining vertices. -/
abbrev boundary (G : SimpleGraph V) (B T : Set V) : Set (remainder G B T) :=
  Set.preimage val T

open scoped Classical in
/-- A chosen altitude set of a halfway linkage, or the empty set if none exists. -/
@[expose] def altitudeSet (G : SimpleGraph V) (B T : Set V) (U : Set (boundary G B T)) : Set V := by
  exact
    if h :
        Nonempty
          (HalfwayLinkage (G.induce (remainder G B T)) (boundary G B T) (Set.preimage val B)
            U (max Cardinal.aleph0 (#U))) then
      val '' (Classical.choice h).altitude.choose
    else ∅

open scoped Classical in
lemma mk_altitudeSet_le (G : SimpleGraph V) (B T : Set V) (U : Set (boundary G B T)) :
    #(altitudeSet G B T U) ≤ max Cardinal.aleph0 (#U) := by
  dsimp only [altitudeSet]
  split
  next h => exact Cardinal.mk_image_le.trans (Classical.choice h).altitude.choose_spec.1
  next => simp

namespace Ladder
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I]
variable {y : I → V} (L : Ladder G A B y)

/-- The vertices remaining after removal of the strict roof at a ladder level. -/
abbrev remainderAt (i : I) :=
  (roofSet G B (L.ends i) \ L.ends i)ᶜ

/-- The terminals of a ladder level viewed inside its remainder. -/
abbrev boundaryAt (i : I) : Set (L.remainderAt i) :=
  val ⁻¹' L.ends i

/-- Disjoint paths join two levels and extend all but a small family of old walks. -/
@[expose] def hasRungExtension (i j : I) (U : Set (L.boundaryAt i)) : Prop :=
  ∃ (E : Set (L.boundaryAt i)) (d : L.boundaryAt i → L.remainderAt i) (p :
    ∀ a, (G.induce (L.remainderAt i)).Walk a.1 (d a)),
    #E < cof I ∧
      (∀ a, (d a).1 ∈ L.ends j ∧ (a ∈ U → (d a).1 ∈ B) ∧ (p a).IsPath) ∧
        (Pairwise fun i j =>
            Disjoint {z | z ∈ SimpleGraph.Walk.support (p i)}
              {z | z ∈ SimpleGraph.Walk.support (p j)}) ∧
          (∀ a z, z ∈ SimpleGraph.Walk.support (p a) → z.1 ∈ roofSet G B (L.ends j)) ∧
            ∀ a ∉ E,
              ∃ f : L.ends j,
                (d a).1 = f.1 ∧
                  L.start j f = L.start i ⟨a.1.1, a.2⟩ ∧
                    SimpleGraph.Walk.support (L.path j f) =
                      SimpleGraph.Walk.support (L.path i ⟨_, a.2⟩) ++
                        (SimpleGraph.Walk.support (p a)).tail.map val

open scoped Classical in
lemma hasRungExtension_of_altitudeSet_subset_roof (W : IsFree G A B)
    (v : Cardinal.aleph0 < cof I)
    (ih : ∀ ν, Cardinal.aleph0 ≤ ν → ν < cof I → BatchRepair ν ∧ HalfwayExistence ν) (i : I)
    (res : IsFree (G.induce (L.remainderAt i)) (L.boundaryAt i) (Set.preimage val B))
    (U : Set (L.boundaryAt i)) (o : #U < cof I) :
    ∀ j,
      i ≤ j →
        altitudeSet G B (L.ends i) U ⊆ roofSet G B (L.ends j) →
          (∀ C K,
              C ⊆ roofSet G B (L.ends j) →
                IsWave G C B K → roofSet G B K ⊆ roofSet G B (L.ends j)) →
            L.hasRungExtension i j U := by
  let R := L.remainderAt i
  let H := G.induce R
  let C := L.boundaryAt i
  let μ := max Cardinal.aleph0 (#U)
  have V := (ih μ (le_max_left ..) (max_lt v o)).2 R H C (Set.preimage val B) res U rfl
  let h := Classical.choice V
  let Y := h.altitude.choose
  have ⟨sm, K, n, u⟩ := h.altitude.choose_spec
  let X := val '' Y
  have eq : altitudeSet G B (L.ends i) U = X := dite_eq_left V
  rw [eq]
  intro j le roof dom
  let T : Set R := val ⁻¹' L.ends j
  have c : (roofSet G B (L.ends i) \ L.ends i) ⊆ roofSet G B (L.ends j) :=
    Set.sdiff_subset.trans (L.mono le)
  have pre : C ∪ Y = val ⁻¹' (L.ends i ∪ X) := by
    ext z
    simp [C, boundaryAt, X]
  rw [pre] at n
  have ⟨b, w, g, N⟩ := L.exists_disjoint_path_extensions le
  let k (a : C) : L.ends i := ⟨a.1.1, a.2⟩
  have J : Function.Injective k := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t : L.ends i => t.1) e))
  have ins (a : C) (z) (hz : z ∈ SimpleGraph.Walk.support (w (k a))) : z ∈ R := by
    rintro ⟨hr, out⟩
    exact out ((g _).2.2 z hz |>.2.2.resolve_right (fun no => no hr) ▸ a.2)
  let ref (a : C) := (w (k a)).induce R (ins a)
  let f (a : C) : R := ⟨b (k a), ins _ _ (w (k a)).end_mem_support⟩
  let D := {a : C | L.start i (k a) ∉ Set.range (L.start j)}
  have y : #D < cof I := by
    exact
      (Cardinal.mk_le_of_injective (f := (fun (a : D) => ⟨k a.1, a.2⟩))
            (fun _ _ e => Subtype.ext (J (congrArg val e)))).trans_lt
        (L.mk_ends_with_omitted_start_lt_cof v (L.noStationaryOmission_of_unhindered W v) i
          j)
  let ν := max μ (#D)
  have lt := max_lt (max_lt v o) y
  have ⟨E, d, p, es, Z, dis, r, S⟩ :=
    ({ h with
          small := h.small.trans (le_max_left ..)
          altitude :=
            ⟨Y, sm.trans (le_max_left ..), K, pre ▸ n,
              u⟩ }).exists_linkage_agreeing_off_small_set
      ((le_max_left ..).trans (le_max_left ..))
      (fun ξ large le => (ih ξ large (le.trans_lt lt)).1)
      (by
        apply roof_subset_roof_of_subset_roof
        apply u.trans
        apply roof_subset_roof_of_subset_roof
        intro z hz
        apply (mem_roof_delete_iff c z).2
        exact
          dom _ _
            (Set.union_subset
              (Set.union_subset (fun _ hz => L.mono le (subset_roof hz)) roof) c)
            (isWaveEnd_union_of_delete n) (subset_roof (Or.inr ⟨z, hz, rfl⟩)))
      (preimage_eq_essential_of_subset_roof c (L.trim j).le) f ref
      (fun a => by
        apply (SimpleGraph.Walk.isPath_def _).2
        apply List.Nodup.of_map (f := val)
        have eq := congrArg SimpleGraph.Walk.support ((w (k a)).map_induce (ins a))
        rw [SimpleGraph.Walk.support_map] at eq
        exact eq ▸ (g _).1.support_nodup)
      (fun a b ne =>
        Set.disjoint_left.mpr fun z ha hb =>
          Set.disjoint_left.mp (N (J.ne ne)) (val_mem_support_of_mem_induce ha)
            (val_mem_support_of_mem_induce hb))
      (fun a _ z hz =>
        (mem_roof_delete_iff c z).2 ((g _).2.2 _ (val_mem_support_of_mem_induce hz)).2.1)
      ((Cardinal.mk_le_mk_of_subset
            (by
              intro a ha present
              have ⟨t, eq, _, _⟩ := (g (k a)).2.1 present
              apply ha
              change b (k a) ∈ L.ends j
              exact eq ▸ t.2)).trans
        (le_max_right ..))
  refine
    ⟨E ∪ D, d, p,
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt v.le (es.trans_lt lt) y),
      Z, dis, fun a z hz => (mem_roof_delete_iff c z).1 (r a z hz), fun a ha => ?_⟩
  have ⟨t, eq, src, ext⟩ :=
    (g (k a)).2.1 (Classical.byContradiction fun miss => ha (Or.inr miss))
  have F := S a (fun h => ha (Or.inl h))
  have l := congrArg SimpleGraph.Walk.support ((w (k a)).map_induce (ins a))
  rw [SimpleGraph.Walk.support_map] at l
  change (SimpleGraph.Walk.support (ref a)).map val = _ at l
  refine
    ⟨t,
      (congrArg val
            (by
              have M {x z : R} (q : SimpleGraph.Walk H x z) :
                (SimpleGraph.Walk.support q).getLast? = some z := by
                rw [← q.dropLast_support_concat, List.getLast?_concat]
              exact
                Option.some.inj
                  ((M (p a)).symm.trans
                    ((congrArg List.getLast? F).trans (M (ref a)))))).trans
        eq,
      src, ?_⟩
  rw [F, List.map_tail, l]
  exact ext
end Ladder
end

end CardinalInduction
end Web
end PaperLib.Menger
end

end
