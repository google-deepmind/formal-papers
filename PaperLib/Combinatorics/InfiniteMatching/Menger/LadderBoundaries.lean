/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.LadderSeparators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

/-!
# Tracking paths through ladder boundaries

Lift auxiliary steps back to walks in the original graph. The boundary construction
rules out stationary omission in a free web. Containment of an altitude set in a
later roof supplies an extension of the corresponding rung.

## Main definitions

* `TerminalWalks`
* `Ladder.rung`
* `altitudeSet`

## Main results

* `noStationaryOmission_of_unhindered`
* `hasRungExtension_of_altitudeSet_subset_roof`

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  For the undirected conclusion see `PaperLib.SimpleGraph.infiniteMenger`.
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
  ∀ c : L.NonSourceCut S, L.ApproachPath a S c.val

/-- A dart of a chosen approach path, indexed by its terminal separator vertex. -/
abbrev ApproachDart (g : ApproachFamily a S) :=
  Σ c : L.NonSourceCut S, { d : L.auxGraph.Dart // d ∈ (g c).walk.darts }

/-- The vertices of a track or the singleton represented by a bare vertex. -/
private def blockVertices (L : Ladder G A B y) : V ⊕ V → Set V
  | .inl u => L.track u
  | .inr v => { v }

private lemma endpoints_mem_track (d : L.allowedDarts ∅) :
    d.val.fst ∈ L.track (L.dartSource ∅ d) ∧ d.val.snd ∈ L.track (L.dartSource ∅ d) := by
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
          ((Set.mem_singleton_iff.mp e).symm.trans (Set.mem_singleton_iff.mp d))
    | rename_i b
      exact (b.property.right ⟨_, Set.mem_singleton_iff.mp d ▸ e⟩).elim
    | rename_i b _
      exact (b.property.right ⟨_, Set.mem_singleton_iff.mp e ▸ d⟩).elim

/-- The original vertices from which an auxiliary step may depart. -/
private abbrev exitVertices (a : Ψ → A) (s : L.AuxVertex ∅ Ψ) :=
  AuxiliaryVertex.exits (fun l => L.track (a l).val) val val s

/-- The original vertices at which an auxiliary step may arrive. -/
private abbrev entryVertices (L : Ladder G A B y) (s : L.AuxVertex ∅ Ψ) :=
  AuxiliaryVertex.entries (fun j : L.fresh => y j.val) val val s

private lemma mem_blockVertices_of_mem_exitVertices {s : L.AuxVertex ∅ Ψ} {v : V}
    (h : v ∈ exitVertices a s) : v ∈ L.blockVertices (L.vertexLabel a ∅ s) := by
  cases s with
  | source _
  | bare _ => exact h
  | sink _ => exact h.elim
  | dart d => exact Set.mem_singleton_iff.mp h ▸ (endpoints_mem_track d).left

private lemma mem_blockVertices_of_mem_entryVertices {s : L.AuxVertex ∅ Ψ} {v : V}
    (h : v ∈ L.entryVertices s) : v ∈ L.blockVertices (L.vertexLabel a ∅ s) := by
  cases s with
  | source _ => exact h.elim
  | bare _ => exact h
  | sink j =>
    have ⟨i, k, e⟩ := j.property.right
    exact
      ⟨i, k, e, by
        rw [show v = y j.val from h, ← e]
        exact (L.path i k).start_mem_support⟩
  | dart d => exact Set.mem_singleton_iff.mp h ▸ (endpoints_mem_track d).right
variable (g : ApproachFamily a S)

private lemma exists_exit_entry_eq_or_adj (i : ApproachDart g) :
    ∃ x ∈ exitVertices a i.snd.val.fst, ∃ v ∈ L.entryVertices i.snd.val.snd, x = v ∨ G.Adj x v :=
  (g i.fst).follows _ i.snd.property

/-- A chosen original vertex witnessing departure along an auxiliary dart. -/
private def stepTail (i : ApproachDart g) :=
  (exists_exit_entry_eq_or_adj g i).choose

/-- A chosen original vertex witnessing arrival along an auxiliary dart. -/
private def stepHead (i : ApproachDart g) :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.right.choose

private lemma stepTail_mem_exitVertices (i : ApproachDart g) :
    stepTail g i ∈ exitVertices a i.snd.val.fst :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.left

private lemma stepHead_mem_entryVertices (i : ApproachDart g) :
    stepHead g i ∈ L.entryVertices i.snd.val.snd :=
  (exists_exit_entry_eq_or_adj g i).choose_spec.right.choose_spec.left

private lemma fst_ne_terminal (i : ApproachDart g) : i.snd.val.fst ≠ i.fst.val := by
  have h := (g i.fst).path.support_nodup
  rw [← (g i.fst).walk.map_fst_darts_append] at h
  exact fun eq =>
    (List.nodup_append.mp h).right.right _ (List.mem_map.mpr ⟨_,
      i.snd.property, rfl⟩) _ (by simp [eq]) rfl

private lemma source_index_eq_label (c : L.NonSourceCut S) {l : Ψ}
    (h : .source l ∈ SimpleGraph.Walk.support (g c).walk) : l = (g c).label := by
  rw [← (g c).walk.cons_tail_support] at h
  rcases List.mem_cons.mp h with eq | ht
  · exact AuxiliaryVertex.source.inj eq
  rw [← (g c).walk.map_snd_darts] at ht
  have ⟨d, b, eq⟩ := List.mem_map.mp ht
  have ⟨_, _, _, a, _⟩ := (g c).follows _ b
  rw [eq] at a
  exact a.elim

/-- Distinct approach paths use disjoint blocks before their terminal vertices. -/
private abbrev disjointBlocks (g : ApproachFamily a S) :=
  ∀ b c,
    b ≠ c →
      ∀ u ∈ SimpleGraph.Walk.support (g b).walk,
        u ≠ b.val →
          ∀ v ∈ SimpleGraph.Walk.support (g c).walk,
            v ≠ c.val → L.vertexLabel a ∅ u ≠ L.vertexLabel a ∅ v

private lemma injective_stepTail
    (q :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).val →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (k : disjointBlocks g) : Function.Injective (stepTail g) := by
  rintro i j eq
  have hi := (g i.fst).walk.dart_fst_mem_support_of_mem_darts i.snd.property
  have n := (g j.fst).walk.dart_fst_mem_support_of_mem_darts j.snd.property
  -- A shared exit gives a common label, so disjointness puts both darts on one path.
  have m :=
    vertexLabel_eq_of_mem_blocks
      (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g i))
      (eq ▸ mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
  have f : i.fst = j.fst :=
    Classical.byContradiction fun ne =>
      k _ _ ne _ hi (fst_ne_terminal g i) _ n (fst_ne_terminal g j) m
  have ⟨c, i⟩ := i
  have ⟨b, j⟩ := j
  dsimp at f
  subst b
  -- A source and a dart of its own track cannot occur on this same approach path.
  have r {l : Ψ} {d : L.allowedDarts ∅}
    (s : .source l ∈ SimpleGraph.Walk.support (g c).walk)
    (u : .dart d ∈ SimpleGraph.Walk.support (g c).walk) (t : (a l).val = L.dartSource ∅ d) :
    False := by
    obtain rfl := (source_index_eq_label g c s).symm
    exact q c d (t ▸ L.mem_trackDarts_dartSource ∅ d) u
  have p := stepTail_mem_exitVertices g ⟨c, i⟩
  have o := stepTail_mem_exitVertices g ⟨c, j⟩
  -- Express the labels, exits and support memberships using the two first vertices.
  change L.vertexLabel a ∅ i.val.fst = L.vertexLabel a ∅ j.val.fst at m
  change _ ∈ exitVertices a i.val.fst at p
  change _ ∈ exitVertices a j.val.fst at o
  change i.val.fst ∈ _ at hi
  change j.val.fst ∈ _ at n
  -- A simple path has at most one outgoing dart at each vertex.
  have nd := (g c).path.support_nodup
  rw [← (g c).walk.map_fst_darts_append] at nd
  exact
    congrArg (Sigma.mk c)
      (Subtype.ext
        (List.inj_on_of_nodup_map (List.nodup_append.mp nd).left i.property j.property
          (by
            cases ei : i.val.fst <;> cases ej : j.val.fst <;> rw [ei] at hi p m <;>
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
                    (L.injective_fst_and_snd.left
                      ((Set.mem_singleton_iff.mp p).symm.trans
                        (eq.trans (Set.mem_singleton_iff.mp o)))))))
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
      have ⟨j, o, h⟩ := mem_iUnion₂.mp more
      exact Or.inr (mem_iUnion₂.mpr ⟨j, o, h.head step⟩)
    · apply Or.inr
      apply mem_iUnion₂.mpr
      refine ⟨i, ?_, Relation.ReflTransGen.refl⟩
      rcases ih with hz | more
      · exact ⟨i, hz, rfl⟩
      have ⟨j, o, h⟩ := mem_iUnion₂.mp more
      -- Membership in p depends only on the label shared by the two added edges.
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
private abbrev separatesSinks (a : Ψ → A) (S : Set (L.AuxVertex ∅ Ψ)) :=
  ∀ (x : Ψ) (j : L.fresh) (q : L.auxGraph.Walk (.source x) (.sink j)),
    Follows (L.step a ∅) q → ∃ v ∈ SimpleGraph.Walk.support q, v ∈ S

private lemma stepTail_notMem_entryNeighborhood (d : separatesSinks a S) (i : ApproachDart g) :
    stepTail g i ∉ L.entryNeighborhood a S := by
  let p := (g i.fst).walk
  have b :=
    separates_from_nonterminal_of_path (Y :=
      Set.range (AuxiliaryVertex.sink : L.fresh → L.AuxVertex ∅ Ψ)) p (g i.fst).path
      (g i.fst).follows (g i.fst).clean (fun v ⟨j, e⟩ => e ▸ d (g i.fst).label j) i.snd.val.fst
      (p.dart_fst_mem_support_of_mem_darts i.snd.property) (fst_ne_terminal g i)
  rintro ⟨z, ⟨t, live, recv⟩, edge⟩
  have ⟨j, q, k, c⟩ :=
    L.mem_live_of_step a b.left live ⟨_, stepTail_mem_exitVertices g i, z, recv, edge⟩
  have ⟨v, f, h⟩ := b.right _ ⟨j, rfl⟩ q k
  exact c v f h

private lemma stepTail_notMem_boundaryCut (f : separatesSinks a S)
    (m : ∀ i, (a i).val ∉ Set.range (L.start i.val)) (i : ApproachDart g) :
    stepTail g i ∉ L.boundaryCut a S := by
  intro h
  have ⟨t, c⟩ := h.left.resolve_left (fun h => stepTail_notMem_entryNeighborhood g f i h.left)
  have k := stepTail_mem_exitVertices g i
  cases eq : i.snd.val.fst with
  | sink _ =>
    rw [eq] at k
    exact k.elim
  | dart d =>
    rw [eq] at k
    exact L.fst_notMem_eventualSet d (Set.mem_singleton_iff.mp k ▸ ⟨t, c⟩)
  | bare b =>
    rw [eq] at k
    have mem := Set.mem_singleton_iff.mp k ▸ c t le_rfl
    exact b.property.right ⟨_, t, ⟨b.val, mem⟩, rfl, (L.path t ⟨b.val, mem⟩).end_mem_support⟩
  | source l =>
    rw [eq] at k
    exact
      (L.track_subset_roof_sdiff_of_notMem_range (a l).property
            (L.notMem_range_start_of_le (le_max_left l.val t)
              ((L.wave l.val).sources_subset_roof (Or.inl (a l).property)) (m l))
            k).right
        (c (max l.val t) (le_max_right ..))

/-- An uncut track step whose tail is neither redirected nor a boundary vertex. -/
private def retainedStep (x v : V) : Prop :=
  ∃ d : L.allowedDarts ∅,
    d.val.fst = x ∧
      d.val.snd = v ∧
        AuxiliaryVertex.dart d ∉ S ∧ x ∉ Set.range (stepTail g) ∧ x ∉ L.boundaryCut a S

/-- A retained track step or a step chosen along an approach path. -/
private def reroutedStep (x v : V) : Prop :=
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
    · exact (b ⟨_, (endpoints_mem_track d).right⟩).elim

private lemma eq_or_adj_of_reroutedStep {x v} : reroutedStep g x v → x = v ∨ G.Adj x v
  | Or.inl ⟨d, eq, e, _⟩ => eq ▸ e ▸ Or.inr d.val.adj
  | Or.inr ⟨i, eq, e⟩ =>
    eq ▸ e ▸ (exists_exit_entry_eq_or_adj g i).choose_spec.right.choose_spec.right

private lemma reroutedStep_right_unique (a : Function.Injective (stepTail g)) {u v w} :
    reroutedStep g u v → reroutedStep g u w → v = w := by
  rintro (⟨d, rfl, rfl, _, out, _⟩ | ⟨i, rfl, rfl⟩) h
  · rcases h with ⟨e, eq, rfl, _⟩ | ⟨i, eq, _⟩
    · exact
        congrArg (fun t : L.allowedDarts ∅ => t.val.snd) (L.injective_fst_and_snd.left eq).symm
    · exact (out ⟨i, eq⟩).elim
  · rcases h with ⟨_, _, _, _, out, _⟩ | ⟨j, eq, rfl⟩
    · exact (out ⟨i, rfl⟩).elim
    · exact congrArg (stepHead g) (a eq).symm

private lemma not_reroutedStep_of_mem_boundaryCut (c : separatesSinks a S)
    (b : ∀ i, (a i).val ∉ Set.range (L.start i.val)) {k} (d : k ∈ L.boundaryCut a S) {v} :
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
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne) a.left b) ▸
        a.right
  · intro c
    exact
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne) a.right c) ▸
        a.left

private lemma not_reachable_of_omitted_label [OrderBot I] (e : IsFree G A B) (l : Ψ)
    (f : Disjoint (L.track (a l).val) (L.boundaryCut a S))
    (d :
      ∀ c v, v ∈ SimpleGraph.Walk.support (g c).walk → L.vertexLabel a ∅ v ≠ .inl (a l).val)
    {k} (m : k ∈ L.boundaryCut a S) : ¬Relation.ReflTransGen (reroutedStep g) (a l).val k := by
  have ⟨t, eq⟩ := L.sources_subset_range_start_bot e (a l).property
  intro b
  apply Set.disjoint_left.mp f _ m
  clear m
  induction b with
  | refl => exact ⟨⊥, t, eq, eq ▸ (L.path ⊥ t).start_mem_support⟩
  | tail _ step ih =>
    rcases step with h | ⟨i, rfl, rfl⟩
    · exact (mem_track_iff_of_retainedStep g h).mp ih
    · exact
        (d _ _ ((g i.fst).walk.dart_fst_mem_support_of_mem_darts i.snd.property)
            (vertexLabel_eq_of_mem_blocks
              (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g i)) (s :=
              i.snd.val.fst) (t := .source l) ih)).elim

private lemma mem_track_iff_of_retained_steps {x v t}
    (h : Relation.ReflTransGen (retainedStep g) x v) : x ∈ L.track t ↔ v ∈ L.track t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (mem_track_iff_of_retainedStep g step)

private lemma eq_offTrack_iff_of_retained_steps {x v} (b : L.offTrack)
    (h : Relation.ReflTransGen (retainedStep g) x v) : x = b.val ↔ v = b.val := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨d, rfl, rfl, _⟩ := step
    exact
      ih.trans
        ⟨fun e => (b.property.right ⟨_, e ▸ (endpoints_mem_track d).left⟩).elim, fun e =>
          (b.property.right ⟨_, e ▸ (endpoints_mem_track d).right⟩).elim⟩

private lemma vertexLabel_eq_of_retained_steps (i j : ApproachDart g)
    (h : Relation.ReflTransGen (retainedStep g) (stepHead g i) (stepTail g j)) :
    L.vertexLabel a ∅ i.snd.val.snd = L.vertexLabel a ∅ j.snd.val.fst := by
  apply
    vertexLabel_eq_of_mem_blocks _
      (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
  have hi :=
    mem_blockVertices_of_mem_entryVertices (a := a) (stepHead_mem_entryVertices g i)
  cases eq : i.snd.val.snd <;> rw [eq] at hi
  all_goals
    first
    | exact (mem_track_iff_of_retained_steps g h).mp hi
    | exact (eq_offTrack_iff_of_retained_steps g _ h).mp hi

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
    refine ⟨q.cons e.val.adj, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hm
    · exact
        ⟨e.property,
          (Classical.byContradiction fun ne =>
              Set.disjoint_left.mp (L.pairwise_disjoint_track ne) (endpoints_mem_track e).right
                ((mem_track_iff_of_retained_steps g hr).mpr b)) ▸
            L.mem_trackDarts_dartSource ∅ e⟩
    · exact c d hm

private lemma terminal_eq_of_retained_steps (q : disjointBlocks g) (i j : ApproachDart g)
    (h : Relation.ReflTransGen (retainedStep g) (stepHead g i) (stepTail g j)) :
    i.fst = j.fst := by
  by_contra ne
  have r := (g j.fst).walk.dart_fst_mem_support_of_mem_darts j.snd.property
  have f := vertexLabel_eq_of_retained_steps g i j h
  -- For distinct terminals the shared label forces the first step to end at the cut.
  have o : i.snd.val.snd = i.fst.val :=
    Classical.byContradiction fun no =>
      q _ _ ne _ ((g i.fst).walk.dart_snd_mem_support_of_mem_darts i.snd.property) no _ r
        (fst_ne_terminal g j) f
  have mem : i.snd.val.snd ∈ S := by
    rw [o]
    exact i.fst.property.left
  have p : j.snd.val.fst ∉ S := fun hs => fst_ne_terminal g j ((g j.fst).clean _ r hs)
  have n := stepHead_mem_entryVertices g i
  have m := stepTail_mem_exitVertices g j
  have k := fst_ne_terminal g j
  -- Compare the entry and exit for each possible pair of auxiliary vertices.
  cases ei : i.snd.val.snd <;> cases ej : j.snd.val.fst <;> rw [ei] at f mem n <;>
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
    exact t.property.left ((L.wave t.val).sources_subset_roof (Or.inl
      (Sum.inl.inj f ▸ (a l).property)))
  case sink.dart t d =>
    exact
      t.property.left
        ((L.wave t.val).sources_subset_roof
          (Or.inl (Sum.inl.inj f ▸ ((g j.fst).internal_darts d r k).left)))
  case dart.source e
    l =>
    obtain rfl := (source_index_eq_label g j.fst r).symm
    exact (g j.fst).track_avoids e (Sum.inl.inj f ▸ L.mem_trackDarts_dartSource ∅ e) mem
  case dart.dart e d =>
    have eq := Sum.inl.inj f
    have x := L.mem_trackDarts_dartSource ∅ d
    have v := Set.mem_singleton_iff.mp m ▸ (endpoints_mem_track d).left
    have ⟨w, s⟩ := exists_track_walk_of_retained_steps g h v
    have y : stepHead g i = e.val.snd := n
    have z : stepTail g j = d.val.fst := m
    let u := w.copy y z
    apply ((g j.fst).internal_darts d r k).right.left
    refine
      ⟨_, e, eq ▸ L.mem_trackDarts_dartSource ∅ e, mem, _, u.append d.val.adj.toWalk, ?_, ?_⟩
    · simp
    · intro b hb
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at hb
      rcases hb with old | new
      · exact s b (by simpa [u] using old)
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨d.property, x⟩

private lemma snd_ne_dartSource (d : L.allowedDarts ∅) : d.val.snd ≠ L.dartSource ∅ d := by
  have ⟨i, k, eq, b⟩ := L.mem_trackDarts_dartSource ∅ d
  intro e
  have nd := (L.simple i k).support_nodup
  rw [← (L.path i k).cons_tail_support] at nd
  exact
    (List.nodup_cons.mp nd).left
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
    exact congrArg _ (Subtype.ext (L.injOn_fresh j.property k.property (Sum.inl.inj b)))
  case sink.dart j d =>
    exact
      (snd_ne_dartSource d
          ((Set.mem_singleton_iff.mp c).symm.trans
            ((Set.mem_singleton_iff.mp e).trans (Sum.inl.inj b)))).elim
  case dart.sink d j =>
    exact
      (snd_ne_dartSource d
          ((Set.mem_singleton_iff.mp e).symm.trans
            ((Set.mem_singleton_iff.mp c).trans (Sum.inl.inj b).symm))).elim
  case bare.bare _ _ => exact congrArg _ (Subtype.ext (Sum.inr.inj b))
  case dart.dart _ _ =>
    exact
      congrArg _
        (L.injective_fst_and_snd.right
          ((Set.mem_singleton_iff.mp e).symm.trans (Set.mem_singleton_iff.mp c)))

private lemma injective_stepHead (f : disjointBlocks g) : Function.Injective (stepHead g) := by
  intro i j eq
  have d :=
    eq_of_common_entry (stepHead_mem_entryVertices g i)
      (eq ▸ stepHead_mem_entryVertices g j) a
  have hi := (g i.fst).walk.dart_snd_mem_support_of_mem_darts i.snd.property
  have k := (g j.fst).walk.dart_snd_mem_support_of_mem_darts j.snd.property
  have e : i.fst = j.fst := by
    by_contra ne
    by_cases left : i.snd.val.snd = i.fst.val
    · exact
        ne
          (Subtype.ext
            (left.symm.trans
              (d.trans
                ((g j.fst).clean _ k
                  (by
                    rw [← d, left]
                    exact i.fst.property.left)))))
    by_cases right : j.snd.val.snd = j.fst.val
    · exact
        left
          ((g i.fst).clean _ hi
            (by
              rw [d, right]
              exact j.fst.property.left))
    exact f _ _ ne _ hi left _ k right (congrArg (L.vertexLabel a ∅) d)
  have ⟨c, i⟩ := i
  have ⟨b, j⟩ := j
  dsimp at e
  subst b
  have nd := (g c).path.support_nodup.tail
  rw [← (g c).walk.map_snd_darts] at nd
  exact congrArg (Sigma.mk c) (Subtype.ext (List.inj_on_of_nodup_map nd i.property j.property d))

private lemma not_reachable_from_snd_to_fst (d : L.allowedDarts ∅) :
    ¬Relation.ReflTransGen (retainedStep g) d.val.snd d.val.fst := by
  let R (u v : V) := ∃ e : L.allowedDarts ∅, e.val.fst = u ∧ e.val.snd = v
  have ⟨i, k, _, t⟩ := d.property
  -- Uniqueness of incoming darts propagates accessibility along a ladder path.
  have c {u v} (p : SimpleGraph.Walk G u v) (w : ∀ e ∈ p.darts, e ∈ L.allowedDarts ∅)
    (o : Acc R u) : ∀ x ∈ SimpleGraph.Walk.support p, Acc R x := by
    induction p with
    | nil => exact fun _ h => List.mem_singleton.mp h ▸ o
    | @cons u b _ adj q ih =>
      exact fun _ h =>
        (List.mem_cons.mp h).elim (fun eq => eq ▸ o)
          (ih (fun d t => w d (List.mem_cons_of_mem _ t))
            (by
              constructor
              rintro x ⟨f, rfl, eq⟩
              have r : f = ⟨⟨(u, b), adj⟩, w _ List.mem_cons_self⟩ :=
                L.injective_fst_and_snd.right eq
              exact r ▸ o)
            _)
  -- The start of a track has no incoming allowed dart, giving the base of the argument.
  have A :=
    c _ (fun e r => ⟨i, k, by simp, r⟩)
      (by
        constructor
        rintro x ⟨e, _, eq⟩
        have j : L.dartSource ∅ e = L.start i k :=
          Classical.byContradiction fun ne =>
            Set.disjoint_left.mp (L.pairwise_disjoint_track ne) (endpoints_mem_track e).right
              ⟨i, k, rfl, by
                rw [eq]
                exact (L.path i k).start_mem_support⟩
        exact (snd_ne_dartSource e (eq.trans j.symm)).elim)
      _ ((L.path i k).dart_fst_mem_support_of_mem_darts t)
  have y {x} (h : Acc (TransGen R) x) : ¬TransGen R x x := by
    induction h with
    | intro _ _ ih => exact fun a => ih _ a a
  intro n
  -- Prepending d to a return sequence would produce a nonempty cycle.
  have l {z} (b : Relation.ReflTransGen (retainedStep g) d.val.snd z) :
    TransGen R d.val.fst z := by
    induction b with
    | refl => exact .single ⟨d, rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨e, rfl, rfl, _⟩ := step
      exact ih.tail ⟨e, rfl, rfl⟩
  exact y A.transGen (l n)

private lemma exists_incoming_dart_of_ne_source (c : L.NonSourceCut S) {s}
    (a : s ∈ SimpleGraph.Walk.support (g c).walk) (ne : s ≠ .source (g c).label) :
    ∃ i : ApproachDart g, i.snd.val.snd = s := by
  rw [← (g c).walk.cons_tail_support] at a
  have h := (List.mem_cons.mp a).resolve_left ne
  rw [← (g c).walk.map_snd_darts] at h
  have ⟨d, b, eq⟩ := List.mem_map.mp h
  exact ⟨⟨c, ⟨d, b⟩⟩, eq⟩

private lemma exists_stepHead_of_mem_separator {s : L.AuxVertex ∅ Ψ} (f : s ∈ S)
    (b : ∀ l, s ≠ .source l) {v} (d : v ∈ L.entryVertices s) : ∃ i, stepHead g i = v := by
  let c : L.NonSourceCut S :=
    ⟨s, f, fun h => by
      have ⟨_, l, _, e⟩ := Set.mem_iUnion.mp h
      exact b l e⟩
  have ⟨i, eq⟩ := exists_incoming_dart_of_ne_source g c (g c).walk.end_mem_support (b _)
  have a := stepHead_mem_entryVertices g i
  -- The terminal vertex of the incoming dart is the specified cut vertex s.
  change i.snd.val.snd = s at eq
  rw [eq] at a
  refine ⟨i, ?_⟩
  cases s <;>
    first
    | exact d.elim
    | exact (Set.mem_singleton_iff.mp a).trans (Set.mem_singleton_iff.mp d).symm

/-- A boundary vertex or the tail of a chosen approach step. -/
private abbrev isStop (v : V) :=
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
    exact fun c => ih (L.snd_mem_entry_and_notMem_boundaryCut a d b ⟨_, c, Or.inl rfl⟩).left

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
    | exact (Set.mem_singleton_iff.mp h).trans (Set.mem_singleton_iff.mp b).symm

private lemma eq_stepTail_of_mem_source_track (o : separatesSinks a S)
    (w : ∀ i, (a i).val ∉ Set.range (L.start i.val))
    (x :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).val →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (k : disjointBlocks g) (i : ApproachDart g) {l : Ψ} (src : i.snd.val.fst = .source l) {t}
    (y : t ∈ L.track (a l).val) (D : isStop g t) : t = stepTail g i := by
  have hi := (g i.fst).walk.dart_fst_mem_support_of_mem_darts i.snd.property
  have A := fst_ne_terminal g i
  rw [src] at hi A
  -- Neither a live exit nor an eventual endpoint can stop this source track at the cut.
  rcases D with hb | ⟨j, rfl⟩
  · exfalso
    rcases hb.left with ⟨⟨v, ⟨s, live, recv⟩, edge⟩, _⟩ | ⟨n, stable⟩
    · have ⟨j, q, F, H⟩ :=
        L.mem_live_of_step a (fun B => A ((g i.fst).clean _ hi B)) live ⟨t, y, v, recv, edge⟩
      have ⟨v, C, B⟩ := o l j q F
      exact H v C B
    · exact
        (L.track_subset_roof_sdiff_of_notMem_range (a l).property
              (L.notMem_range_start_of_le (le_max_left l.val n)
                ((L.wave l.val).sources_subset_roof (Or.inl (a l).property)) (w l))
              y).right
          (stable _ (le_max_right ..))
  -- A stop at another step tail gives the same label and hence the same approach path.
  · have p :=
      vertexLabel_eq_of_mem_blocks (s := .source l) (t := j.snd.val.fst) y
        (mem_blockVertices_of_mem_exitVertices (stepTail_mem_exitVertices g j))
    have u := (g j.fst).walk.dart_fst_mem_support_of_mem_darts j.snd.property
    have G : i.fst = j.fst :=
      Classical.byContradiction fun ne => k _ _ ne _ hi A _ u (fst_ne_terminal g j) p
    have ⟨b, i⟩ := i
    have ⟨c, j⟩ := j
    dsimp at G
    subst c
    -- Compare the source label with the label of the first vertex of the second dart.
    change L.vertexLabel a ∅ (.source l) = L.vertexLabel a ∅ j.val.fst at p
    change j.val.fst ∈ _ at u
    have r := stepTail_mem_exitVertices g ⟨b, j⟩
    -- That same first vertex determines the exit set containing the proposed stop.
    change _ ∈ exitVertices a j.val.fst at r
    have nd := (g b).path.support_nodup
    rw [← (g b).walk.map_fst_darts_append] at nd
    obtain rfl : i = j :=
      Subtype.ext
        (List.inj_on_of_nodup_map (List.nodup_append.mp nd).left i.property j.property
          (by
            cases ej : j.val.fst with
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
                        (congrArg (fun z : Ψ => (a z).val) (source_index_eq_label g _ hi)) ▸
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
    (F : ∀ i, (a i).val ∉ Set.range (L.start i.val))
    (Q :
      ∀ c e,
        e ∈ L.trackDarts ∅ (a (g c).label).val →
          .dart e ∉ SimpleGraph.Walk.support (g c).walk)
    (K : disjointBlocks g) {v k} (Y : k ∈ L.boundaryCut a S)
    (C : Relation.ReflTransGen (reroutedStep g) v k) (z : ∀ u, ¬reroutedStep g u v) :
    v ∈ A := by
  -- Follow the retained steps up to the first stop, before any rerouting is needed.
  have ⟨t, o, x⟩ := exists_retained_prefix_to_stop g C Y
  have q :=
    notMem_entry_of_retained_steps g o
      ((by
        rcases x with hk | ⟨i, rfl⟩
        · exact hk.right
        · exact fun b => stepTail_notMem_entryNeighborhood g H i ⟨_, b, Or.inl rfl⟩))
  have m : ¬∃ i, stepHead g i = v := fun ⟨i, e⟩ => z _ (Or.inr ⟨i, rfl, e⟩)
  -- On a track the initial vertex must be its start or the head of a ladder dart.
  by_cases O : ∃ u, v ∈ L.track u
  · have ⟨u, n, P, src, U⟩ := O
    rw [← (L.path n P).cons_tail_support] at U
    rcases List.mem_cons.mp U with origin | later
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
    -- Use the incoming dart d to test which earlier steps could have been removed.
    change d.val.snd = v at eq
    subst v
    by_cases N : .dart d ∈ S
    · exact
        (m
            (exists_stepHead_of_mem_separator g N
              (by
                intro l
                simp)
              rfl)).elim
    by_cases r : d.val.fst ∈ L.boundaryCut a S
    · exact
        (q
            (L.snd_mem_entry_and_notMem_boundaryCut a d N
                (r.left.resolve_right (L.fst_notMem_eventualSet d)).left).left).elim
    by_cases E : d.val.fst ∈ Set.range (stepTail g)
    · have ⟨i, hi⟩ := E
      have h := stepTail_mem_exitVertices g i
      have w := (g i.fst).walk.dart_fst_mem_support_of_mem_darts i.snd.property
      cases si : i.snd.val.fst with
      | sink _ =>
        rw [si] at h
        exact h.elim
      | bare b =>
        rw [si] at h
        exact
          (b.property.right
              ⟨_,
                hi.symm.trans (Set.mem_singleton_iff.mp h) ▸ (endpoints_mem_track d).left⟩).elim
      | dart f =>
        rw [si] at h w
        have ef := L.injective_fst_and_snd.left ((Set.mem_singleton_iff.mp h).symm.trans hi)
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
                      ((mem_track_iff_of_retained_steps g o).mp
                        ((Classical.byContradiction fun ne =>
                            Set.disjoint_left.mp (L.pairwise_disjoint_track ne)
                              (endpoints_mem_track d).left W) ▸
                          (endpoints_mem_track d).right))
                      x).trans
                  hi) ▸
                o)).elim
    · exact (z _ (Or.inl ⟨d, rfl, rfl, N, E, r⟩)).elim
  -- Off all tracks no retained step can leave v, so v itself must be the stop.
  · have R : v = t := by
      rcases o.cases_head with e | ⟨_, ⟨d, rfl, _⟩, _⟩
      · exact e
      · exact (O ⟨_, (endpoints_mem_track d).left⟩).elim
    subst t
    rcases x with hb | ⟨i, eq⟩
    · exact
        (m
            (exists_stepHead_of_mem_separator g
              (L.bare_mem_separator_of_mem_boundaryCut a
                (⟨v, (hb.left.elim And.right (fun J _ _ p => ⟨v, p.start_mem_support, J⟩)), O⟩)
                hb)
              (by
                intro l
                simp)
              rfl)).elim
    · have h := stepTail_mem_exitVertices g i
      have w := (g i.fst).walk.dart_fst_mem_support_of_mem_darts i.snd.property
      rw [eq] at h
      cases si : i.snd.val.fst with
      | source _ =>
        rw [si] at h
        exact (O ⟨_, h⟩).elim
      | dart d =>
        rw [si] at h
        exact (O ⟨_, Set.mem_singleton_iff.mp h ▸ (endpoints_mem_track d).left⟩).elim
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
    sources_subset_range_of_disjoint_paths b roof s p (fun k => (h k).left)
      (fun k => (h k).right.left) c (a l).property
  exact
    not_reachable_of_omitted_label g b l m j k.property (eq ▸
      (h k).right.right _ (p k).start_mem_support)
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
            exact (List.cons.inj eq).left)
          rfl,
        (SimpleGraph.Walk.support_copy ..).trans eq⟩
  | cons adj p ih =>
    cases q with
    | nil =>
      have a := congrArg List.length eq
      simp at a
    | cons _ q => exact ih q (List.cons.inj eq).right

lemma exists_disjoint_path_extensions {i j} (le : i ≤ j) :
    ∃ (b : L.ends i → V) (w : ∀ k, SimpleGraph.Walk G k.val (b k)),
      (∀ k,
          (w k).IsPath ∧
            (L.start i k ∈ Set.range (L.start j) →
                ∃ f : L.ends j,
                  b k = f.val ∧
                    L.start j f = L.start i k ∧
                      SimpleGraph.Walk.support (L.path j f) =
                        SimpleGraph.Walk.support (L.path i k) ++
                          (SimpleGraph.Walk.support (w k)).tail) ∧
              ∀ v ∈ SimpleGraph.Walk.support (w k),
                v ∈ L.track (L.start i k) ∧
                  v ∈ roofSet G B (L.ends j) ∧ (v = k.val ∨ v ∉ roofSet G B (L.ends i))) ∧
        Pairwise fun i j =>
          Disjoint {z | z ∈ SimpleGraph.Walk.support (w i)}
            {z | z ∈ SimpleGraph.Walk.support (w j)} := by
  have m (k) :
    ∃ (z : V) (w : SimpleGraph.Walk G k.val z),
      w.IsPath ∧
        (L.start i k ∈ Set.range (L.start j) →
            ∃ f : L.ends j,
              z = f.val ∧
                L.start j f = L.start i k ∧
                  SimpleGraph.Walk.support (L.path j f) =
                    SimpleGraph.Walk.support (L.path i k) ++
                      (SimpleGraph.Walk.support w).tail) ∧
          ∀ v ∈ SimpleGraph.Walk.support w,
            v ∈ L.track (L.start i k) ∧
              v ∈ roofSet G B (L.ends j) ∧ (v = k.val ∨ v ∉ roofSet G B (L.ends i)) := by
    -- A surviving start determines an extension along its track to the later level.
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
          (SimpleGraph.Walk.isPath_def _).mpr
            (List.nodup_append.mp (tail ▸ (L.simple j t).support_nodup)).right.left,
          fun _ => ⟨t, rfl, d, by simpa [r] using eq⟩, fun v o =>
          ⟨⟨j, t, d, tail ▸ List.mem_append_right _ o⟩,
            L.mem_roof_of_mem_path j t (tail ▸ List.mem_append_right _ o), ?_⟩⟩
      exact (List.mem_cons.mp (r ▸ o)).imp_right (e v)
    -- Use the trivial path at the old endpoint when the start no longer occurs.
    · refine ⟨_, .nil, Walk.IsPath.nil, fun h => (a h).elim, fun v o => ?_⟩
      obtain rfl := List.mem_singleton.mp o
      exact
        ⟨⟨i, k, rfl, (L.path i k).end_mem_support⟩, L.mono le (subset_roof k.property), Or.inl rfl⟩
  -- The chosen extensions are disjoint because distinct starts have disjoint tracks.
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
      ((valid k).right.right z hk).left ((valid t).right.right z ht).left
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
  refine Subset.antisymm (fun z hz => ?_) (fun _ h => h.left)
  have ⟨_, b, hb, p, only⟩ := f hz
  let q := p.toPath.val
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
          by_cases e : x = z.val
          · exact z.property (e ▸ r)
          have ⟨l, eq⟩ := q.support_dropUntil_suffix_support n
          cases l with
          |
            nil =>
            have m : z.val = x := by
              -- An empty prefix identifies the suffix support with the whole path support.
              change
                SimpleGraph.Walk.support (q.dropUntil x n) =
                  SimpleGraph.Walk.support q at eq
              rw [← (q.dropUntil x n).cons_tail_support, ← q.cons_tail_support] at eq
              exact (List.cons.inj eq).left.symm
            exact e m.symm
          | cons u l =>
            have nd := p.toPath.property.support_nodup
            -- A proper suffix of the simple path q cannot contain its starting vertex.
            change (SimpleGraph.Walk.support q).Nodup at nd
            rw [← q.cons_tail_support] at nd
            exact
              (List.nodup_cons.mp nd).left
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
  walk : ∀ k, SimpleGraph.Walk G (start k) k.val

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
  next h => exact Cardinal.mk_image_le.trans (Classical.choice h).altitude.choose_spec.left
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
    ∀ a, (G.induce (L.remainderAt i)).Walk a.val (d a)),
    #E < cof I ∧
      (∀ a, (d a).val ∈ L.ends j ∧ (a ∈ U → (d a).val ∈ B) ∧ (p a).IsPath) ∧
        (Pairwise fun i j =>
            Disjoint {z | z ∈ SimpleGraph.Walk.support (p i)}
              {z | z ∈ SimpleGraph.Walk.support (p j)}) ∧
          (∀ a z, z ∈ SimpleGraph.Walk.support (p a) → z.val ∈ roofSet G B (L.ends j)) ∧
            ∀ a ∉ E,
              ∃ f : L.ends j,
                (d a).val = f.val ∧
                  L.start j f = L.start i ⟨a.val.val, a.property⟩ ∧
                    SimpleGraph.Walk.support (L.path j f) =
                      SimpleGraph.Walk.support (L.path i ⟨_, a.property⟩) ++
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
  -- Use the induction hypothesis below the cofinality to obtain a halfway linkage for U.
  let μ := max Cardinal.aleph0 (#U)
  have V := (ih μ (le_max_left ..) (max_lt v o)).right R H C (Set.preimage val B) res U rfl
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
  -- Restrict the extensions from level i to level j to the remainder at i.
  have ⟨b, w, g, N⟩ := L.exists_disjoint_path_extensions le
  let k (a : C) : L.ends i := ⟨a.val.val, a.property⟩
  have J : Function.Injective k := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun t : L.ends i => t.val) e))
  have ins (a : C) (z) (hz : z ∈ SimpleGraph.Walk.support (w (k a))) : z ∈ R := by
    rintro ⟨hr, out⟩
    exact out ((g _).right.right z hz |>.right.right.resolve_right (fun no => no hr) ▸ a.property)
  let ref (a : C) := (w (k a)).induce R (ins a)
  let f (a : C) : R := ⟨b (k a), ins _ _ (w (k a)).end_mem_support⟩
  let D := {a : C | L.start i (k a) ∉ Set.range (L.start j)}
  have y : #D < cof I := by
    exact
      (Cardinal.mk_le_of_injective (f := (fun (a : D) => ⟨k a.val, a.property⟩))
            (fun _ _ e => Subtype.ext (J (congrArg val e)))).trans_lt
        (L.mk_ends_with_omitted_start_lt_cof v (L.noStationaryOmission_of_unhindered W v) i
          j)
  -- Enlarge the repair bound to include the starts missing at the later level.
  let ν := max μ (#D)
  have lt := max_lt (max_lt v o) y
  have ⟨E, d, p, es, Z, dis, r, S⟩ :=
    ({ h with
          small := h.small.trans (le_max_left ..)
          altitude :=
            ⟨Y, sm.trans (le_max_left ..), K, pre ▸ n,
              u⟩ }).exists_linkage_agreeing_off_small_set
      ((le_max_left ..).trans (le_max_left ..))
      (fun ξ large le => (ih ξ large (le.trans_lt lt)).left)
      (by
        apply roof_subset_roof_of_subset_roof
        apply u.trans
        apply roof_subset_roof_of_subset_roof
        intro z hz
        apply (mem_roof_delete_iff c z).mpr
        exact
          dom _ _
            (Set.union_subset
              (Set.union_subset (fun _ hz => L.mono le (subset_roof hz)) roof) c)
            (isWaveEnd_union_of_delete n) (subset_roof (Or.inr ⟨z, hz, rfl⟩)))
      (preimage_eq_essential_of_subset_roof c (L.trim j).le) f ref
      (fun a => by
        apply (SimpleGraph.Walk.isPath_def _).mpr
        apply List.Nodup.of_map (f := val)
        have eq := congrArg SimpleGraph.Walk.support ((w (k a)).map_induce (ins a))
        rw [SimpleGraph.Walk.support_map] at eq
        exact eq ▸ (g _).left.support_nodup)
      (fun a b ne =>
        Set.disjoint_left.mpr fun z ha hb =>
          Set.disjoint_left.mp (N (J.ne ne)) (val_mem_support_of_mem_induce ha)
            (val_mem_support_of_mem_induce hb))
      (fun a _ z hz =>
        (mem_roof_delete_iff c z).mpr ((g _).right.right _
          (val_mem_support_of_mem_induce hz)).right.left)
      ((Cardinal.mk_le_mk_of_subset
            (by
              intro a ha present
              have ⟨t, eq, _, _⟩ := (g (k a)).right.left present
              apply ha
              -- Membership in the lifted target tests the endpoint of the original extension.
              change b (k a) ∈ L.ends j
              exact eq ▸ t.property)).trans
        (le_max_right ..))
  refine
    ⟨E ∪ D, d, p,
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt v.le (es.trans_lt lt) y),
      Z, dis, fun a z hz => (mem_roof_delete_iff c z).mp (r a z hz), fun a ha => ?_⟩
  have ⟨t, eq, src, ext⟩ :=
    (g (k a)).right.left (Classical.byContradiction fun miss => ha (Or.inr miss))
  have F := S a (fun h => ha (Or.inl h))
  have l := congrArg SimpleGraph.Walk.support ((w (k a)).map_induce (ins a))
  rw [SimpleGraph.Walk.support_map] at l
  -- Project the reference path back to G to recover the original support identity.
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
