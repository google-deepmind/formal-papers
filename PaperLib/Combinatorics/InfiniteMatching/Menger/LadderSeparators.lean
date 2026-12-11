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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Ladders
import Mathlib.Tactic.Choose

/-!
# Directed separators on a ladder

The auxiliary graph records the direction of allowed steps along a ladder. A
stationary family of omitted sources gives a separator whose boundary misses the
track of one of these sources.

## Main definitions

* `AuxVertex`
* `NoStationaryOmission`
* `ApproachPath`

## Main results

* `exists_separator_missing_source_track`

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
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y)

/-- These indices add vertices outside the current roof that serve as sources. -/
@[expose] def fresh : Set I :=
  {j | y j ∉ roofSet G B (L.ends j) ∧ ∃ i, y j ∈ Set.range (L.start i)}

lemma injOn_fresh : Set.InjOn y L.fresh := by
  intro j c k b eq
  have a {t v : I} (lt : t < v) := (L.wave v).sources_subset_roof (Or.inr ⟨t, lt, rfl⟩)
  exact
    le_antisymm (le_of_not_gt fun lt => c.left (eq.symm ▸ a lt))
      (le_of_not_gt fun lt => b.left (eq ▸ a lt))

lemma start_mem_or_eq_fresh [WellFoundedLT I] {i} (k : L.ends i) :
    L.start i k ∈ A ∨ ∃ j ∈ L.fresh, j < i ∧ y j = L.start i k := by
  by_cases h : L.start i k ∈ A
  · exact Or.inl h
  have ⟨b, hb, f⟩ := (L.src i k).resolve_left h
  let F := {j | y j = L.start i k}
  let j := wellFounded_lt.min F ⟨b, f⟩
  have c := wellFounded_lt.min_mem F ⟨b, f⟩
  have lt := (le_of_not_gt (wellFounded_lt.not_lt_min F f)).trans_lt hb
  refine Or.inr ⟨j, ⟨?_, i, k, c.symm⟩, lt, c⟩
  intro g
  have ⟨t, l, eq, _⟩ :=
    (L.extends_path j i lt.le k).resolve_left
      (fun a => a _ (L.path i k).start_mem_support (c ▸ g))
  have e := L.start_eq_of_support_append eq
  have ⟨d, m, o⟩ := (L.src j t).resolve_left (fun ha => h (e ▸ ha))
  exact wellFounded_lt.not_lt_min F (o.trans e.symm) m
variable {Ψ : Set I} (a : Ψ → A) (exd : Set A)

/-- These vertices lie in the eventual separator's roof but on no track. -/
@[expose] def offTrack : Set V :=
  roofSet G B (eventualSet L.ends) \ {z | ∃ u, z ∈ L.track u}

/-- These darts occur on ladder paths whose sources are not excluded. -/
@[expose] def allowedDarts : Set G.Dart :=
  {d | ∃ i k, L.start i k ∉ val '' exd ∧ d ∈ (L.path i k).darts}

/-- Auxiliary nodes encode selected and fresh indices, off-track vertices and darts. -/
abbrev AuxVertex (p : Set I) :=
  AuxiliaryVertex p L.fresh L.offTrack (L.allowedDarts exd)

/-- The allowed steps use source tracks and the vertices of fresh indices. -/
@[expose] def step : L.AuxVertex exd Ψ → L.AuxVertex exd Ψ → Prop :=
  AuxiliaryVertex.CanStep (fun l => L.track (a l).val) (fun j => y j.val) val val

/-- The source nodes at the given index form a singleton or the empty set. -/
@[expose] def starts (i : I) : Set (L.AuxVertex exd Ψ) :=
  {v | ∃ l : Ψ, l.val = i ∧ v = .source l}

private lemma sink_index_lt_source_index_of_follows (d : ∀ l : Ψ,
    (a l).val ∉ Set.range (L.start l.val))
    (n : SimpleGraph (L.AuxVertex exd Ψ)) {l : Ψ} {j : L.fresh}
    (p : SimpleGraph.Walk n (.source l) (.sink j)) (m : Follows (L.step a exd) p) :
    j.val < l.val := by
  have b (i) (u : L.offTrack) (h : u.val ∈ L.ends i) : False :=
    u.property.right ⟨_, i, ⟨u.val, h⟩, rfl, (L.path i ⟨u.val, h⟩).end_mem_support⟩
  have c (i) (e : L.allowedDarts exd) (f : e.val.snd ∈ roofSet G B (L.ends i)) :
    e.val.fst ∈ roofSet G B (L.ends i) \ L.ends i := by
    have ⟨j, k, _, g⟩ := e.property
    exact L.fst_mem_roof_sdiff_of_snd_mem_roof k g f
  exact
    AuxiliaryVertex.sink_index_lt_source_index B L.ends L.mono val val _ _ val val
      (fun t => L.track_subset_roof_sdiff_of_notMem_range (a t).property (d t)) (fun t =>
        t.property.left) b
      c n p m

private lemma exists_aux_separator_with_stationary_fans [WellFoundedLT I] [IsRegularCardinalOrder I]
    (A : Cardinal.aleph0 < cof I) (o : ∀ l : Ψ, (a l).val ∉ Set.range (L.start l.val)) :
    let M : SimpleGraph (L.AuxVertex exd Ψ) := ⊤
    ∃ S : Set (L.AuxVertex exd Ψ),
      (∀ (l : Ψ) (j : L.fresh) (p : SimpleGraph.Walk M (.source l) (.sink j)),
          Follows (L.step a exd) p → ∃ z ∈ SimpleGraph.Walk.support p, z ∈ S) ∧
        ¬HasStationaryLinkage M (L.step a exd) (L.starts (Ψ := Ψ) exd) S ∧
          ¬IsStationary {i | ∃ l : Ψ, l.val = i ∧ AuxiliaryVertex.source l ∈ S} ∧
            #(S \ ⋃ i, L.starts (Ψ := Ψ) exd i : Set (L.AuxVertex exd Ψ)) ≤ cof I ∧
              ∀ c ∈ S,
                c ∉ ⋃ i, L.starts (Ψ := Ψ) exd i →
                  ∃ J : Set I,
                    IsStationary J ∧
                      ∃ (f : J → Ψ) (p : ∀ j, SimpleGraph.Walk M (.source (f j)) c),
                        (∀ j,
                            (f j).val = j.val ∧
                              (p j).IsPath ∧
                                Follows (L.step a exd) (p j) ∧
                                  ∀ v ∈ SimpleGraph.Walk.support (p j), v ∈ S → v = c) ∧
                          ∀ j k,
                            j ≠ k →
                              ∀ v ∈ SimpleGraph.Walk.support (p j),
                                v ∈ SimpleGraph.Walk.support (p k) → v = c := by
  let sink : L.fresh → L.AuxVertex exd Ψ := AuxiliaryVertex.sink
  let d (v : Set.range sink) := v.property.choose
  -- The sink index is smaller than the source index along every admissible walk.
  have r (i u) (G : u ∈ L.starts (Ψ := Ψ) exd i) (v : Set.range sink)
    (p : SimpleGraph.Walk (⊤) u v.val) (B : Follows (L.step a exd) p) : (d v).val < i := by
    rcases G with ⟨l, rfl, rfl⟩
    exact
      L.sink_index_lt_source_index_of_follows a exd o (⊤) (p.copy rfl v.property.choose_spec.symm)
        (by simpa [Follows, SimpleGraph.Walk.darts_copy] using B)
  have ⟨S, y, e, g, t⟩ :=
    exists_separator_with_stationary_fans A (⊤) (L.step a exd) (L.starts (Ψ := Ψ) exd)
      (Set.range sink) (fun v => (d v).val)
      (fun v w eq =>
        Subtype.ext
          (v.property.choose_spec.symm.trans
            ((congrArg sink (Subtype.ext eq)).trans w.property.choose_spec)))
      r
  refine
    ⟨S, fun l j p B => y l.val _ ⟨l, rfl, rfl⟩ _ ⟨j, rfl⟩ p B, e, ?_,
      g.trans_eq Order.cof_eq_cardinalMk.symm, ?_⟩
  · intro m
    -- A stationary set of source vertices in S would give a linkage of trivial paths.
    let D := {i | ∃ l : Ψ, l.val = i ∧ AuxiliaryVertex.source l ∈ S}
    choose f eq hit using fun i : D => i.property
    let v (i : D) : L.AuxVertex exd Ψ := .source (f i)
    apply e
    refine
      ⟨D, m, v, v, fun _ => SimpleGraph.Walk.nil, fun i =>
        ⟨⟨f i, eq i, rfl⟩, hit i, by simp [Follows]⟩, ?_⟩
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi H
    have n := (List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp H)
    grind (splits := 3)
  · intro c K F
    have ⟨J, E, b, q, h, x⟩ := t c K F
    -- Recover each source label from the first vertex of its fan path.
    choose f eq src using fun j => (h j).left
    refine ⟨J, E, f, fun j => (q j).copy (src j) rfl, fun j => ⟨eq j, ?_, ?_, ?_⟩, ?_⟩
    · exact (SimpleGraph.Walk.isPath_copy ..).mpr (h j).right.left
    · simpa [Follows, SimpleGraph.Walk.darts_copy] using (h j).right.right.left
    · simpa [SimpleGraph.Walk.support_copy] using (h j).right.right.right
    · simpa [SimpleGraph.Walk.support_copy] using x
end Ladder

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
variable {y : I → V} (L : Ladder G A B y)

/-- No stationary set admits distinct choices of sources missed at each stage. -/
@[expose] def NoStationaryOmission : Prop :=
  ∀ D : Set I,
    IsStationary D →
      ∀ a : D → A, Function.Injective a → ¬∀ i, (a i).val ∉ Set.range (L.start i.val)

private lemma mk_omitted_sources_lt_cof (d : Cardinal.aleph0 < cof I) (a : L.NoStationaryOmission)
    (j : I) : #({u : A | u.val ∉ Set.range (L.start j)} : Set A) < cof I := by
  by_contra! b
  have c : #(Ici j) ≤ #({u : A | u.val ∉ Set.range (L.start j)}) :=
    (Cardinal.mk_set_le _).trans (Order.cof_eq_cardinalMk.symm.le.trans b)
  have ⟨f⟩ := (Cardinal.le_def _ _).mp c
  have : Nonempty I := ⟨j⟩
  exact
    a _ (IsClub.isStationary d.ne' (isClub_Ici j)) (fun i => (f i).val)
      (val_injective.comp f.injective)
      (fun i =>
        L.notMem_range_start_of_le i.property ((L.wave j).sources_subset_roof
          (Or.inl (f i).val.property))
          (f i).property)

lemma mk_ends_with_omitted_start_lt_cof (g : Cardinal.aleph0 < cof I)
    (c : L.NoStationaryOmission) (i j : I) :
    #({k : L.ends i | L.start i k ∉ Set.range (L.start j)} : Set (L.ends i)) < cof I := by
  let E := val '' ({a : A | a.val ∉ Set.range (L.start j)}) ∪ y '' Iio i
  let f (k : { k : L.ends i // L.start i k ∉ Set.range (L.start j) }) : E :=
    ⟨L.start i k.val, (L.src i k.val).elim (fun h => Or.inl ⟨⟨_, h⟩, k.property, rfl⟩) Or.inr⟩
  apply
    (Cardinal.mk_le_of_injective (f := f) ?_).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt g.le
          (Cardinal.mk_image_le.trans_lt (L.mk_omitted_sources_lt_cof g c j))
          (Cardinal.mk_image_le.trans_lt
            ((mk_Iio_lt i (ord_cardinalMk (α := I))).trans_eq
              Order.cof_eq_cardinalMk.symm))))
  intro k t h
  apply Subtype.ext
  by_contra ne
  have e : L.start i k.val = L.start i t.val := congrArg val h
  exact
    Set.disjoint_left.mp (L.disjoint i ne) (L.path i k.val).start_mem_support
      (e.symm ▸ (L.path i t.val).start_mem_support)

/-- The source occurs cofinally often below this stage but is absent here. -/
private def DropsAt (i : I) (u : V) : Prop :=
  (∃ j < i, u ∈ Set.range (L.start j)) ∧
    (∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ u ∈ Set.range (L.start k)) ∧ u ∉ Set.range (L.start i)

omit [WellFoundedLT I] [IsRegularCardinalOrder I] in
private lemma dropsAt_unique
    {i j : I} {u : V} (hi : L.DropsAt i u) (e : L.DropsAt j u) : i = j := by
  have a {b c : I} (hb : L.DropsAt b u) (h : L.DropsAt c u) (lt : b < c) : False := by
    have ⟨d, g, t, l⟩ := hb.left
    have ⟨k, f, _, w⟩ := h.right.left b lt
    exact L.notMem_range_start_of_le f (L.mono g.le (l ▸ L.start_mem_roof d t)) hb.right.right w
  exact le_antisymm (le_of_not_gt (a e hi)) (le_of_not_gt (a hi e))

lemma exists_club_of_cofinal_starts (l : Cardinal.aleph0 < cof I)
    (a : L.NoStationaryOmission) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ i ∈ C,
          ∀ u : V,
            (∃ j < i, u ∈ Set.range (L.start j)) →
              (∀ j < i, ∃ k, j ≤ k ∧ k < i ∧ u ∈ Set.range (L.start k)) →
                u ∈ Set.range (L.start i) := by
  let D := {i | ∃ u : A, L.DropsAt i u.val}
  let E := {i | ∃ u ∉ A, L.DropsAt i u}
  have q : ¬IsStationary D := by
    intro p
    choose u hu using fun i : D => i.property
    exact
      a D p u (fun i j eq => Subtype.ext (L.dropsAt_unique (hu i) (eq ▸ hu j)))
        (fun i => (hu i).right.right)
  have ⟨C, r, avoid⟩ := not_isStationary_iff.mp q
  have m : ¬IsStationary E := by
    choose u out hu using fun i : E => i.property
    have f (i : E) : ∃ w < i.val, y w = u i := by
      have ⟨j, lt, t, eq⟩ := (hu i).left
      have ⟨w, c, e⟩ := (L.src j t).resolve_left (fun h => out i (eq ▸ h))
      exact ⟨w, c.trans lt, e.trans eq⟩
    choose w lt eq using f
    simpa using
      not_stationary_range_of_regressive_injection l val w
        (fun i j e =>
          Subtype.ext
            (L.dropsAt_unique (hu i)
              ((eq i).symm.trans ((congrArg y e).trans (eq j)) ▸ hu j)))
        lt
  have ⟨v, o, b⟩ := not_isStationary_iff.mp m
  refine ⟨_, r.inter l.ne' o, fun i hi u some often => ?_⟩
  by_contra g
  have d : L.DropsAt i u := ⟨some, often, g⟩
  by_cases ha : u ∈ A
  · exact Set.disjoint_left.mp avoid ⟨⟨u, ha⟩, d⟩ hi.left
  · grind
end Ladder

section
open Set Relation

open scoped Classical in
lemma exists_disjoint_paths_of_finite_ancestors (G : SimpleGraph V) (A K : Set V)
    (r : VertexRelation V) (C : ∀ {x y}, r x y → x = y ∨ G.Adj x y)
    (d : ∀ {u v w}, r u v → r u w → v = w) (l : ∀ k ∈ K, ∀ v, ¬r k v)
    (finite : ∀ k ∈ K, {v | Relation.ReflTransGen r v k}.Finite)
    (m : ∀ k ∈ K, ∀ v, Relation.ReflTransGen r v k → (∀ t, ¬r t v) → v ∈ A) :
    ∃ (s : K → V) (p : ∀ k, SimpleGraph.Walk G (s k) k.val),
      (∀ k,
          s k ∈ A ∧
            (p k).IsPath ∧
              ∀ z ∈ SimpleGraph.Walk.support (p k), Relation.ReflTransGen r z k.val) ∧
        DisjointWalks p := by
  -- Without a source ancestor, choosing predecessors injects the finite ancestor set into itself.
  have n (k : K) : ∃ a ∈ A, Relation.ReflTransGen r a k.val := by
    let D := {v | Relation.ReflTransGen r v k.val}
    have : Finite D := (finite k.val k.property).to_subtype
    by_contra! j
    have q (x : D) : ∃ t, r t x.val := by grind (splits := 4)
    choose g hp using q
    let f (x : D) : D := ⟨g x, x.property.head (hp x)⟩
    have F : Function.Injective f := fun x y eq =>
      Subtype.ext (d (hp x) ((show g x = g y from congrArg val eq).symm ▸ hp y))
    have ⟨x, e⟩ := Finite.surjective_of_injective F (⟨k.val, .refl⟩ : D)
    exact l _ k.property _ ((show g x = k.val from congrArg val e) ▸ hp x)
  -- Realize each chain of ancestors by a walk, skipping steps that stay put.
  have o (k : K) {u} (AH : Relation.ReflTransGen r u k.val) :
    ∃ p : SimpleGraph.Walk G u k.val,
      ∀ z ∈ SimpleGraph.Walk.support p, Relation.ReflTransGen r z k.val := by
    induction AH using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, fun _ hz => List.mem_singleton.mp hz ▸ Relation.ReflTransGen.refl⟩
    | head step hr ih =>
      have ⟨p, h⟩ := ih
      rcases C step with rfl | adj
      · exact ⟨p, h⟩
      · exact
          ⟨.cons adj p, fun z hz =>
            (List.mem_cons.mp hz).elim (fun eq => eq ▸ hr.head step) (h z)⟩
  -- Uniqueness of successors prevents a vertex from reaching two different terminal vertices.
  have E {x} (b c : K) (i : Relation.ReflTransGen r x b.val) :
    Relation.ReflTransGen r x c.val → b = c := by
    induction i using Relation.ReflTransGen.head_induction_on with
    | refl => grind (splits := 3)
    | head step _ ih =>
      intro h
      rcases h.cases_head with eq | ⟨v, next, hv⟩
      · grind
      · exact ih (d step next ▸ hv)
  choose s hs AH using n
  choose p all using fun k => o k (AH k)
  refine
    ⟨s, _, fun k =>
      ⟨hs k, (p k).toPath.property, fun z hz => all k z ((p k).support_toPath_subset_support hz)⟩,
      ?_⟩
  intro b c ne
  exact
    Set.disjoint_left.mpr fun z hb hc =>
      ne
        (E b c (all b z ((p b).support_toPath_subset_support hb))
          (all c z ((p c).support_toPath_subset_support hc)))
end

namespace AuxiliaryVertex
open Set
variable {X Y U : Type z} {E : Set G.Dart}

private lemma exists_aux_walk_of_mem_darts (g : X → Set V) (i : Y → V) (j : U → V) {u v : V}
    (w : SimpleGraph.Walk G u v) (s : ∀ d ∈ w.darts, d ∈ E) (t : AuxiliaryVertex X Y U E)
    (l : u ∈ entries i j val t) (d : E) (x : d.val ∈ w.darts) :
    let A : SimpleGraph (AuxiliaryVertex X Y U E) := ⊤
    ∃ q : SimpleGraph.Walk A (.dart d) t,
      Follows (CanStep g i j val) q ∧
        ∀ z ∈ SimpleGraph.Walk.support q, z = t ∨ ∃ e : E, z = .dart e ∧ e.val ∈ w.darts := by
  let A : SimpleGraph (AuxiliaryVertex X Y U E) := ⊤
  induction w generalizing t d with
  | nil => simp at x
  | @cons a b v adj w ih =>
    let e : E := ⟨_, s _ List.mem_cons_self⟩
    let c : AuxiliaryVertex X Y U E := .dart e
    have m :
      ∃ r : SimpleGraph.Walk A c t,
        Follows (CanStep g i j (val : E → G.Dart)) r ∧
          ∀ z ∈ SimpleGraph.Walk.support r, z = c ∨ z = t := by
      by_cases eq : c = t
      · subst t
        exact ⟨.nil, by simp [Follows], by simp⟩
      have ne : A.Adj c t := eq
      exact
        ⟨ne.toWalk, by
          intro f o
          obtain rfl := List.mem_singleton.mp o
          exact ⟨a, rfl, a, l, Or.inl rfl⟩, by simp⟩
    have ⟨r, rf, k⟩ := m
    have right {z} (h : z ∈ SimpleGraph.Walk.support r) :
      z = t ∨ ∃ f : E, z = .dart f ∧ f.val ∈ (w.cons adj).darts :=
      (k z h).elim (fun h => Or.inr ⟨e, h, List.mem_cons_self⟩) Or.inl
    rcases List.mem_cons.mp x with he | hw
    · have eq : d = e := Subtype.ext he
      subst d
      exact ⟨r, rf, fun _ => right⟩
    · have ⟨p, y, mem⟩ := ih (fun f h => s f (List.mem_cons_of_mem _ h)) c rfl d hw
      refine ⟨p.append r, fun f o => ?_, fun z hz => ?_⟩
      · rw [SimpleGraph.Walk.darts_append, List.mem_append] at o
        exact o.elim (y f) (rf f)
      · rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hz with hl | hr
        · rcases mem z hl with rfl | ⟨f, rfl, o⟩
          · exact right r.start_mem_support
          · exact Or.inr ⟨f, rfl, List.mem_cons_of_mem _ o⟩
        · exact right hr
end AuxiliaryVertex

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y) {Ψ : Set I} (a : Ψ → A) (exd : Set A)

/-- These allowed darts occur on paths starting at the given vertex. -/
@[expose] def trackDarts (u : V) : Set (L.allowedDarts exd) :=
  {d | ∃ i k, L.start i k = u ∧ d.val ∈ (L.path i k).darts}

private lemma countable_trackDarts (u : V) : (L.trackDarts exd u).Countable := by
  let D := L.trackDarts exd u
  have a (d : D) : d.val.val.fst ∈ L.track u ∧ d.val.val.snd ∈ L.track u := by
    have ⟨i, k, eq, h⟩ := d.property
    exact
      ⟨⟨i, k, eq, (L.path i k).dart_fst_mem_support_of_mem_darts h⟩,
        ⟨i, k, eq, (L.path i k).dart_snd_mem_support_of_mem_darts h⟩⟩
  let f (d : D) : L.track u × L.track u := (⟨_, (a d).left⟩, ⟨_, (a d).right⟩)
  have b : Function.Injective f := fun d e eq =>
    Subtype.ext
      (Subtype.ext
        (Dart.ext _ _
          (Prod.ext (congrArg (fun t => t.fst.val) eq) (congrArg (fun t => t.snd.val) eq))))
  have := (L.countable_track u).to_subtype
  exact Set.countable_coe_iff.mp b.countable

open scoped Classical in
private lemma exists_club_avoiding_fresh_darts [WellFoundedLT I] [IsRegularCardinalOrder I]
    (u : Cardinal.aleph0 < cof I) (t : ∀ l : Ψ, (a l).val ∉ Set.range (L.start l.val))
    {J : Set I} (f : J → Ψ) (g : ∀ j, (f j).val = j.val) {c : L.AuxVertex exd Ψ}
    (p : ∀ j, (⊤ : SimpleGraph (L.AuxVertex exd Ψ)).Walk (.source (f j)) c)
    (F : ∀ j, Follows (L.step a exd) (p j))
    (x :
      ∀ j k,
        j ≠ k →
          ∀ z ∈ SimpleGraph.Walk.support (p j),
            z ∈ SimpleGraph.Walk.support (p k) → z = c) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ j : J,
          j.val ∈ C →
            ∀ H : L.fresh,
              ∀ d ∈ L.trackDarts exd (y H.val),
                .dart d ∈ SimpleGraph.Walk.support (p j) → .dart d = c := by
  -- First avoid the countable dart sets attached to earlier indices, except at the fan tip.
  have ⟨C, G, m⟩ :=
    exists_club_avoiding_earlier_sets u (fun j => {v | v ∈ SimpleGraph.Walk.support (p j)})
      c x (fun (H : I) => AuxiliaryVertex.dart '' L.trackDarts exd (y H))
      (fun H =>
        (Cardinal.le_aleph0_iff_set_countable.mpr
              ((L.countable_trackDarts exd _).image _)).trans_lt
          u)
  refine ⟨C, G, fun j hj H d hd hit => ?_⟩
  have ⟨i, k, b, B⟩ := hd
  have D (e) (h : e ∈ (L.path i k).darts) : e ∈ L.allowedDarts exd := by
    refine ⟨i, k, ?_, h⟩
    rintro ⟨l, _, eq⟩
    exact
      (fun ha => H.property.left ((L.wave H.val).sources_subset_roof
        (Or.inl ha))) (eq.trans b ▸ l.property)
  -- Continuing from the dart to its sink shows that the track index is earlier.
  have ⟨q, E, _⟩ :=
    AuxiliaryVertex.exists_aux_walk_of_mem_darts (fun l => L.track (a l).val)
      (fun j : L.fresh => y j.val) (val : L.offTrack → V) _ D (.sink H) b d B
  let n := (p j).takeUntil _ hit
  exact
    m j hj _
      (g j ▸
        L.sink_index_lt_source_index_of_follows a exd t ⊤ _
          (by
            intro e mem
            rw [SimpleGraph.Walk.darts_append, List.mem_append] at mem
            exact
              mem.elim (fun h => F j e ((p j).darts_takeUntil_subset_darts hit h)) (E e)))
      _ hit ⟨d, ⟨i, k, b, B⟩, rfl⟩

/-- Choose the source of a ladder path containing the given allowed dart. -/
@[expose] def dartSource (d : L.allowedDarts exd) : V :=
  L.start d.property.choose d.property.choose_spec.choose

lemma mem_trackDarts_dartSource (d : L.allowedDarts exd) :
    d ∈ L.trackDarts exd (L.dartSource exd d) :=
  ⟨_, _, rfl, d.property.choose_spec.choose_spec.right⟩

private lemma dartSource_eq_of_mem_trackDarts {d : L.allowedDarts exd} {u : V}
    (c : d ∈ L.trackDarts exd u) : L.dartSource exd d = u := by
  have a (v : V) (b : d ∈ L.trackDarts exd v) : d.val.fst ∈ L.track v := by
    have ⟨i, k, e, f⟩ := b
    exact ⟨i, k, e, (L.path i k).dart_fst_mem_support_of_mem_darts f⟩
  exact
    Classical.byContradiction fun ne =>
      Set.disjoint_left.mp (L.pairwise_disjoint_track ne)
        (a _ (L.mem_trackDarts_dartSource exd d)) (a u c)

/-- Label auxiliary nodes by their source or vertex, tagging bare nodes separately. -/
@[expose] def vertexLabel : L.AuxVertex exd Ψ → V ⊕ V
  | .source l => .inl (a l).val
  | .sink j => .inl (y j.val)
  | .dart e => .inl (L.dartSource exd e)
  | .bare u => .inr u.val

private lemma countable_vertexLabel_fiber (c : Function.Injective a) (w : V ⊕ V) :
    {v : L.AuxVertex exd Ψ | L.vertexLabel a exd v = w}.Countable := by
  cases w with
  | inl u =>
    let X := {j : Ψ | (a j).val = u}
    have f : X.Subsingleton := fun i hi j hj => c (Subtype.ext (hi.trans hj.symm))
    have d : ({j : L.fresh | y j.val = u}).Subsingleton := fun i hi j hj =>
      Subtype.ext (L.injOn_fresh i.property j.property (hi.trans hj.symm))
    apply
      (((f.countable.image AuxiliaryVertex.source).union
              (d.countable.image AuxiliaryVertex.sink)).union
          ((L.countable_trackDarts exd u).image AuxiliaryVertex.dart)).mono
    rintro (i | j | z | e) eq
    · exact Or.inl (Or.inl ⟨i, Sum.inl.inj eq, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, Sum.inl.inj eq, rfl⟩)
    · cases eq
    · exact Or.inr ⟨e, Sum.inl.inj eq ▸ L.mem_trackDarts_dartSource exd e, rfl⟩
  | inr
    u =>
    have b : {z : L.offTrack | z.val = u}.Subsingleton := fun i hi j hj =>
      Subtype.ext (hi.trans hj.symm)
    apply (b.countable.image AuxiliaryVertex.bare).mono
    rintro (i | j | z | e) eq
    · cases eq
    · cases eq
    · exact ⟨z, Sum.inr.inj eq, rfl⟩
    · cases eq

open scoped Classical in
private lemma exists_walks_with_disjoint_labels (t : Cardinal.aleph0 < cof I)
    (q : Function.Injective a) {C : Set (L.AuxVertex exd Ψ)} (l : #C ≤ cof I)
    (J : C → Set I) (A : ∀ c, IsStationary (J c)) (f : ∀ c, J c → Ψ)
    (p : ∀ c j, (⊤ : SimpleGraph (L.AuxVertex exd Ψ)).Walk (.source (f c j)) c.val)
    (s :
      ∀ c i j,
        i ≠ j →
          ∀ v ∈ SimpleGraph.Walk.support (p c i),
            v ∈ SimpleGraph.Walk.support (p c j) → v = c.val) :
    ∃ x : ∀ c, J c,
      ∀ b c,
        b ≠ c →
          ∀ u ∈ SimpleGraph.Walk.support (p b (x b)),
            u ≠ b.val →
              ∀ v ∈ SimpleGraph.Walk.support (p c (x c)),
                v ≠ c.val → L.vertexLabel a exd u ≠ L.vertexLabel a exd v := by
  let o (c : C) (j) := (SimpleGraph.Walk.support (p c j)).toFinset.erase c.val
  let h (c : C) (j) := (o c j).image (L.vertexLabel a exd)
  have ⟨x, m⟩ :=
    exists_disjoint_choice_of_stationary_sets t l J A h
      (fun c w => by
        let H := {j : J c | w ∈ h c j}
        have d (j : H) : ∃ v ∈ o c j.val, L.vertexLabel a exd v = w :=
          Finset.mem_image.mp j.property
        choose v hv eq using d
        let W := {v : L.AuxVertex exd Ψ | L.vertexLabel a exd v = w}
        let g (j : H) : W := ⟨v j, eq j⟩
        have n : Function.Injective g := by
          intro j k y
          by_contra ne
          have e : v j = v k := congrArg val y
          have z := Finset.mem_erase.mp (hv j)
          have B := Finset.mem_erase.mp (hv k)
          exact
            z.left
              (s c j.val k.val (fun ex => ne (Subtype.ext ex)) (v j) (List.mem_toFinset.mp z.right)
                (e.symm ▸ List.mem_toFinset.mp B.right))
        have := (L.countable_vertexLabel_fiber a exd q w).to_subtype
        exact Set.countable_coe_iff.mp n.countable)
  refine ⟨x, fun b c ne u hu off v hv away eq => ?_⟩
  exact
    Finset.disjoint_left.mp (m ne)
      (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨off, List.mem_toFinset.mpr hu⟩, rfl⟩)
      (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨away, List.mem_toFinset.mpr hv⟩, eq.symm⟩)
end Ladder

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y) {Ψ : Set I} (a : Ψ → A) {exd : Set A}

/-- The complete graph supports walks constrained by the allowed step relation. -/
abbrev auxGraph :=
  (⊤ : SimpleGraph (L.AuxVertex exd Ψ))

/-- These nodes can reach a sink by allowed steps avoiding the forbidden nodes. -/
@[expose] def live (S : Set (L.AuxVertex exd Ψ)) : Set (L.AuxVertex exd Ψ) :=
  {v |
    ∃ j : L.fresh,
      ∃ p : L.auxGraph.Walk v (.sink j),
        Follows (L.step a exd) p ∧ ∀ z ∈ SimpleGraph.Walk.support p, z ∉ S}

/-- These graph vertices are entries of auxiliary nodes that can reach a sink. -/
@[expose] def entry (S : Set (L.AuxVertex exd Ψ)) : Set V :=
  {v | ∃ t ∈ L.live a S, v ∈ AuxiliaryVertex.entries (fun j : L.fresh => y j.val) val val t}

/-- This set contains the entry vertices and all their neighbors. -/
@[expose] def entryNeighborhood (S : Set (L.AuxVertex exd Ψ)) : Set V :=
  {v | ∃ w ∈ L.entry a S, v = w ∨ G.Adj v w}

/-- Keep nonentries on the eventual separator or in its roof near an entry. -/
@[expose] def boundaryCut (S : Set (L.AuxVertex exd Ψ)) : Set V :=
  ((L.entryNeighborhood a S ∩ roofSet G B (eventualSet L.ends)) ∪ eventualSet L.ends) \
    L.entry a S

lemma mem_live_of_step {S : Set (L.AuxVertex exd Ψ)} {u v} (h : u ∉ S) (g : v ∈ L.live a S)
    (b : L.step a exd u v) : u ∈ L.live a S := by
  by_cases eq : u = v
  · exact eq ▸ g
  have ⟨j, p, i, c⟩ := g
  exact
    ⟨j, .cons eq p, fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ b) (i d),
      fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ h) (c z)⟩

private lemma dart_mem_live_iff {S : Set (L.AuxVertex exd Ψ)} (e : L.allowedDarts exd)
    (g : AuxiliaryVertex.dart e ∉ S) :
    .dart e ∈ L.live a S ↔ e.val.fst ∈ L.entryNeighborhood a S := by
  constructor
  · intro h
    have ⟨j, p, m, f⟩ := h
    have c {u} (q : L.auxGraph.Walk u (.sink j)) (eq : u = .dart e)
      (k : Follows (L.step a exd) q) (n : ∀ z ∈ SimpleGraph.Walk.support q, z ∉ S) :
      e.val.fst ∈ L.entryNeighborhood a S := by
      cases q with
      | nil => cases eq
      | @cons u v _ adj q =>
        subst u
        have ⟨x, l, w, i, b⟩ := k _ List.mem_cons_self
        exact
          ⟨w,
            ⟨v,
              (⟨j, q, fun d hd => k d (List.mem_cons_of_mem _ hd), fun z hz =>
                n z (List.mem_cons_of_mem _ hz)⟩),
              i⟩,
            Set.mem_singleton_iff.mp l ▸ b⟩
    exact c p rfl m f
  · rintro ⟨w, ⟨v, live, i⟩, b⟩
    exact L.mem_live_of_step a g live ⟨_, rfl, w, i, b⟩

private lemma snd_mem_entry_of_live {S : Set (L.AuxVertex exd Ψ)} {e : L.allowedDarts exd}
    (h : .dart e ∈ L.live a S) : e.val.snd ∈ L.entry a S :=
  ⟨_, h, rfl⟩

lemma snd_mem_entry_and_notMem_boundaryCut {S : Set (L.AuxVertex exd Ψ)}
    (e : L.allowedDarts exd) (c : AuxiliaryVertex.dart e ∉ S)
    (d : e.val.fst ∈ L.entryNeighborhood a S) :
    e.val.snd ∈ L.entry a S ∧
      e.val.snd ∈ L.entryNeighborhood a S ∧ e.val.snd ∉ L.boundaryCut a S := by
  have b := L.snd_mem_entry_of_live a ((L.dart_mem_live_iff a e c).mpr d)
  exact ⟨b, ⟨_, b, Or.inl rfl⟩, fun hb => hb.right b⟩

private lemma disjoint_sources_entry [OrderBot I] (h : IsFree G A B) (S : Set (L.AuxVertex exd Ψ)) :
    Disjoint A (L.entry a S) := by
  apply Set.disjoint_left.mpr
  rintro u hu ⟨t, _, recv⟩
  have ⟨k, d⟩ := L.sources_subset_range_start_bot h hu
  have g : u ∈ L.track u := ⟨⊥, k, d, d ▸ (L.path ⊥ k).start_mem_support⟩
  cases t with
  | source _ => exact recv.elim
  | sink j =>
    exact
      j.property.left
        ((L.wave j.val).sources_subset_roof
          (Or.inl (Eq.subst (motive := fun w => w ∈ A) recv hu)))
  | bare b => exact b.property.right ⟨u, Set.mem_singleton_iff.mp recv ▸ g⟩
  | dart e =>
    have ⟨i, k, _, l⟩ := e.property
    have eq := recv
    have nd := (L.simple i k).support_nodup
    rw [← (L.path i k).cons_tail_support] at nd
    exact
      (List.nodup_cons.mp nd).left
        ((L.path i k).map_snd_darts ▸
          List.mem_map.mpr
            ⟨e.val, l,
              eq.symm.trans
                (Classical.byContradiction fun ne =>
                  Set.disjoint_left.mp (L.pairwise_disjoint_track ne) g
                    ⟨i, k, rfl, eq ▸ (L.path i k).dart_snd_mem_support_of_mem_darts l⟩)⟩)

private lemma sources_subset_roof_boundaryCut [OrderBot I] (f : IsFree G A B)
    (S : Set (L.AuxVertex exd Ψ)) : A ⊆ roofSet G B (L.boundaryCut a S) := by
  intro u j b hb p
  have d :=
    roof_subset_roof_eventualSet L.ends L.mono ⊥ ((L.wave ⊥).sources_subset_roof (Or.inl j))
  have c := Set.disjoint_left.mp (L.disjoint_sources_entry a f S) j
  clear j
  induction p with
  | nil =>
    have ⟨z, i, g⟩ := d _ hb SimpleGraph.Walk.nil
    exact
      ⟨_, SimpleGraph.Walk.nil.start_mem_support, Or.inr (List.mem_singleton.mp i ▸ g), c⟩
  | @cons x v b adj q ih =>
    by_cases k : x ∈ eventualSet L.ends
    · exact ⟨x, (q.cons adj).start_mem_support, Or.inr k, c⟩
    by_cases e : v ∈ L.entry a S
    · exact ⟨x, (q.cons adj).start_mem_support, Or.inl ⟨⟨v, e, Or.inr adj⟩, d⟩, c⟩
    have ⟨w, l, h⟩ :=
      ih hb
        (by
          intro t n r
          have ⟨z, i, h⟩ := d _ n (r.cons adj)
          exact ⟨z, (List.mem_cons.mp i).resolve_left (fun eq => k (eq ▸ h)), h⟩)
        e
    exact ⟨w, List.mem_cons_of_mem _ l, h⟩
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I]
variable {y : I → V} (L : Ladder G A B y)
variable {Ψ : Set I} (a : Ψ → A) (exd : Set A)

private lemma not_stationary_trackDarts_meeting_separator (o : Function.Injective a)
    {S : Set (L.AuxVertex exd Ψ)}
    (m : ¬HasStationaryLinkage ⊤ (L.step a exd) (L.starts (Ψ := Ψ) exd) S) :
    ¬IsStationary
        {i |
          ∃ l : Ψ, l.val = i ∧ ∃ e ∈ L.trackDarts exd (a l).val, AuxiliaryVertex.dart e ∈ S} := by
  intro s
  let D :=
    {i | ∃ l : Ψ, l.val = i ∧ ∃ e ∈ L.trackDarts exd (a l).val, AuxiliaryVertex.dart e ∈ S}
  choose f label e own cut using fun i : D => i.property
  let c (i : D) : L.AuxVertex exd Ψ := .source (f i)
  let b (i : D) : L.AuxVertex exd Ψ := .dart (e i)
  have q (i : D) : (⊤ : SimpleGraph _).Adj (c i) (b i) := by simp [c, b]
  have g : Function.Injective f := fun i j eq =>
    Subtype.ext ((label i).symm.trans ((congrArg val eq).trans (label j)))
  have n : Function.Injective e := by
    intro i j eq
    have hi := L.dartSource_eq_of_mem_trackDarts exd (own i)
    have r := L.dartSource_eq_of_mem_trackDarts exd (own j)
    exact g (o (Subtype.ext (hi.symm.trans ((congrArg (L.dartSource exd) eq).trans r))))
  apply m
  refine ⟨D, s, c, b, fun i => (q i).toWalk, fun i => ⟨⟨_, label i, rfl⟩, cut i, ?_⟩, ?_⟩
  · intro d w
    obtain rfl := List.mem_singleton.mp w
    have ⟨j, k, eq, v⟩ := own i
    exact
      ⟨_, ⟨j, k, eq, (L.path j k).dart_snd_mem_support_of_mem_darts v⟩, (e i).val.snd, rfl,
        Or.inl rfl⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi r
    have t : z = c j ∨ z = b j := by simpa using r
    rcases (by simpa using hi) with rfl | rfl <;> rcases t with h | h
    · grind
    · cases h
    · cases h
    · exact ne (n (AuxiliaryVertex.dart.inj h))
end Ladder

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y) {Ψ : Set I} (a : Ψ → A) {exd : Set A}

lemma fst_notMem_eventualSet (e : L.allowedDarts exd) : e.val.fst ∉ eventualSet L.ends := by
  rintro ⟨i, stable⟩
  have ⟨j, k, _, a⟩ := e.property
  exact
    (L.fst_mem_roof_sdiff_of_snd_mem_roof k a
          (L.mono (le_max_right i j)
            (L.mem_roof_of_mem_path j k
              ((L.path j k).dart_snd_mem_support_of_mem_darts a)))).right
      (stable (max i j) (le_max_left ..))

private lemma fst_notMem_entryNeighborhood_of_internal_dart {S : Set (L.AuxVertex exd Ψ)}
    (i :
      ∀ (l : Ψ) (j : L.fresh) (q : L.auxGraph.Walk (.source l) (.sink j)),
        Follows (L.step a exd) q → ∃ z ∈ SimpleGraph.Walk.support q, z ∈ S)
    {l : Ψ} {c} (p : L.auxGraph.Walk (.source l) c) (d : p.IsPath)
    (o : Follows (L.step a exd) p) (only : ∀ v ∈ SimpleGraph.Walk.support p, v ∈ S → v = c)
    (e : L.allowedDarts exd) (g : .dart e ∈ SimpleGraph.Walk.support p) (ne : .dart e ≠ c) :
    e.val.fst ∉ L.entryNeighborhood a S := by
  have b :=
    separates_from_nonterminal_of_path (Y :=
      Set.range (AuxiliaryVertex.sink : L.fresh → L.AuxVertex exd Ψ)) p d o only
      (fun t ht => by
        obtain ⟨j, rfl⟩ := ht
        exact i l j)
      (.dart e) g ne
  intro h
  have ⟨j, q, n, f⟩ := (L.dart_mem_live_iff a e b.left).mpr h
  have ⟨z, k, m⟩ := b.right _ ⟨j, rfl⟩ q n
  exact f z k m

lemma bare_mem_separator_of_mem_boundaryCut {S : Set (L.AuxVertex exd Ψ)} (v : L.offTrack)
    (hb : v.val ∈ L.boundaryCut a S) : .bare v ∈ S := by
  by_contra e
  have ⟨w, ⟨t, c, b⟩, d⟩ :=
    (hb.left.resolve_right
        (by
          rintro ⟨i, stable⟩
          let k : L.ends i := ⟨v.val, stable i le_rfl⟩
          exact v.property.right ⟨_, i, k, rfl, (L.path i k).end_mem_support⟩)).left
  exact hb.right ⟨.bare v, L.mem_live_of_step a e c ⟨v.val, rfl, w, b, d⟩, rfl⟩
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
variable {y : I → V} (L : Ladder G A B y)
variable {Ψ : Set I} (a : Ψ → A) {exd : Set A}

/-- A walk along one track visits this dart after a dart in the separator. -/
@[expose] def followsCutDart (S : Set (L.AuxVertex exd Ψ)) (d : L.allowedDarts exd) : Prop :=
  ∃ (u : V) (e : L.allowedDarts exd),
    e ∈ L.trackDarts exd u ∧
      .dart e ∈ S ∧
        ∃ (v : V) (w : SimpleGraph.Walk G e.val.snd v),
          d.val ∈ w.darts ∧
            ∀ b ∈ w.darts, ∃ h : b ∈ L.allowedDarts exd, ⟨b, h⟩ ∈ L.trackDarts exd u

private lemma exists_club_avoiding_darts_after_cut (x : Cardinal.aleph0 < cof I)
    {S : Set (L.AuxVertex exd Ψ)}
    (n : ¬HasStationaryLinkage ⊤ (L.step a exd) (L.starts (Ψ := Ψ) exd) S) {J : Set I}
    (f : J → Ψ) (k : ∀ j, (f j).val = j.val) {c : L.AuxVertex exd Ψ}
    (p : ∀ j, L.auxGraph.Walk (.source (f j)) c) (g : ∀ j, (p j).IsPath)
    (H : ∀ j, Follows (L.step a exd) (p j))
    (s :
      ∀ i j,
        i ≠ j →
          ∀ z ∈ SimpleGraph.Walk.support (p i),
            z ∈ SimpleGraph.Walk.support (p j) → z = c) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ i : J,
          i.val ∈ C →
            ∀ d,
              .dart d ∈ SimpleGraph.Walk.support (p i) →
                L.followsCutDart S d → .dart d = c := by
  -- Collect the indices where a dart after the cut occurs before the common endpoint.
  let D :=
    {l |
      ∃ i : J,
        i.val = l ∧
          ∃ d,
            .dart d ∈ SimpleGraph.Walk.support (p i) ∧ L.followsCutDart S d ∧ .dart d ≠ c}
  suffices ns : ¬IsStationary D
    by
    have ⟨C, G, t⟩ := not_isStationary_iff.mp ns
    grind (splits := 3)
  -- A stationary set of bad indices would give countable detours back to the separator.
  choose r eq d hit cut ne using fun j : D => j.property
  apply
    not_stationary_of_countable_detours x n (fun j => .source (f (r j))) _
      (fun j => ⟨_, (k _).trans (eq j), rfl⟩) (fun j => g _) (fun j => H _)
      (fun i j B =>
        s _ _
          (fun e => B (Subtype.ext ((eq i).symm.trans ((congrArg val e).trans (eq j))))))
      (fun (u : V) => AuxiliaryVertex.dart '' L.trackDarts exd u)
      (fun u => (L.countable_trackDarts exd u).image _)
      (by
        intro u v B
        apply Set.disjoint_left.mpr
        rintro _ ⟨e, E, rfl⟩ ⟨b, hb, eb⟩
        obtain rfl := AuxiliaryVertex.dart.inj eb
        exact
          B
            ((L.dartSource_eq_of_mem_trackDarts exd E).symm.trans
              (L.dartSource_eq_of_mem_trackDarts exd hb)))
  intro j
  have ⟨u, e, E, h, v, w, o, A⟩ := cut j
  choose on belong using A
  have ⟨q, F, mem⟩ :=
    AuxiliaryVertex.exists_aux_walk_of_mem_darts (fun l => L.track (a l).val)
      (fun b : L.fresh => y b.val) (val : L.offTrack → V) w on (.dart e) rfl (d j) o
  refine ⟨u, _, hit j, ne j, ⟨_, belong _ o, rfl⟩, _, h, q, F, fun z hz => ?_⟩
  grind (splits := 3)
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y) {Ψ : Set I} (a : Ψ → A) {exd : Set A}

/-- A forward path from a source that can meet the separator only at its end. -/
structure ApproachPath (S : Set (L.AuxVertex exd Ψ)) (c : L.AuxVertex exd Ψ) where
  /-- The label of the starting source. -/
  label : Ψ
  /-- The underlying walk from the labelled source to the designated endpoint. -/
  walk : L.auxGraph.Walk (.source label) c
  path : walk.IsPath
  follows : Follows (L.step a exd) walk
  clean : ∀ z ∈ SimpleGraph.Walk.support walk, z ∈ S → z = c
  track_avoids : ∀ e ∈ L.trackDarts exd (a label).val, .dart e ∉ S
  internal_darts :
    ∀ e,
      .dart e ∈ SimpleGraph.Walk.support walk →
        .dart e ≠ c →
          L.dartSource exd e ∈ A ∧ ¬L.followsCutDart S e ∧ e.val.fst ∉ L.entryNeighborhood a S

private lemma exists_separator_with_label_disjoint_paths [WellFoundedLT I]
    [IsRegularCardinalOrder I] (n : Cardinal.aleph0 < cof I) (M : Function.Injective a)
    (w : ∀ l : Ψ, (a l).val ∉ Set.range (L.start l.val)) (d : Set A) :
    ∃ S : Set (L.AuxVertex d Ψ),
      (∀ (l : Ψ) (j : L.fresh) (q : L.auxGraph.Walk (.source l) (.sink j)),
          Follows (L.step a d) q → ∃ z ∈ SimpleGraph.Walk.support q, z ∈ S) ∧
        ¬HasStationaryLinkage ⊤ (L.step a d) (L.starts (Ψ := Ψ) d) S ∧
          ¬IsStationary {i | ∃ l : Ψ, l.val = i ∧ AuxiliaryVertex.source l ∈ S} ∧
            ∃ g : ∀ c : ↥(S \ ⋃ i, L.starts (Ψ := Ψ) d i), L.ApproachPath a S c.val,
              ∀ b c,
                b ≠ c →
                  ∀ u ∈ SimpleGraph.Walk.support (g b).walk,
                    u ≠ b.val →
                      ∀ v ∈ SimpleGraph.Walk.support (g c).walk,
                        v ≠ c.val → L.vertexLabel a d u ≠ L.vertexLabel a d v := by
  -- Start with a stationary fan at every separator vertex outside the source sets.
  have ⟨S, P, o, Y, y, O⟩ := L.exists_aux_separator_with_stationary_fans a d n w
  let K := S \ ⋃ i, L.starts (Ψ := Ψ) d i
  have ⟨D, hD, B⟩ :=
    not_isStationary_iff.mp (L.not_stationary_trackDarts_meeting_separator a d M o)
  have Q (c : K) :
    ∃ J : Set I,
      IsStationary J ∧
        ∃ g : ∀ i : J, L.ApproachPath a S c.val,
          ∀ i j,
            i ≠ j →
              ∀ z ∈ SimpleGraph.Walk.support (g i).walk,
                z ∈ SimpleGraph.Walk.support (g j).walk → z = c.val := by
    have ⟨J, W, f, p, h, U⟩ := O _ c.property.left c.property.right
    have ⟨E, hE, N⟩ :=
      L.exists_club_avoiding_fresh_darts a d n w f (fun j => (h j).left) p
        (fun j => (h j).right.right.left) U
    have ⟨F, hF, G⟩ :=
      L.exists_club_avoiding_darts_after_cut a n o f (fun j => (h j).left) p
        (fun j => (h j).right.left) (fun j => (h j).right.right.left) U
    -- Intersect the three clubs so each remaining path satisfies all avoidance conditions.
    let V := J ∩ (D ∩ E ∩ F)
    let m (i : V) : J := ⟨i.val, i.property.left⟩
    exact
      ⟨V,
        (by
          intro Z hz
          have ⟨x, hx, hc, R⟩ := W (((hD.inter n.ne' hE).inter n.ne' hF).inter n.ne' hz)
          exact ⟨x, ⟨hx, hc⟩, R⟩),
        (fun (i : V) =>
          { label := f (m i), walk := p (m i), path :=
            (h _).right.left, follows := (h _).right.right.left,
            clean := (h _).right.right.right
            track_avoids := fun e he hs =>
              Set.disjoint_left.mp B ⟨_, (h (m i)).left, e, he, hs⟩ i.property.right.left.left
            internal_darts := fun e he ne =>
              by
              refine
                ⟨?_, fun r => ne (G (m i) i.property.right.right e he r),
                  L.fst_notMem_entryNeighborhood_of_internal_dart a P _ (h _).right.left
                    (h _).right.right.left (h _).right.right.right e he ne⟩
              have ⟨t, k, et, mem⟩ := L.mem_trackDarts_dartSource d e
              rcases L.start_mem_or_eq_fresh k with ha | ⟨γ, hγ, _, eq⟩
              · exact et ▸ ha
              · exact (ne (N (m i) i.property.right.left.right ⟨γ,
                hγ⟩ e ⟨t, k, eq.symm, mem⟩ he)).elim }),
        fun i j ne => U _ _ (fun e => ne (Subtype.ext (congrArg (fun x : J => x.val) e)))⟩
  -- Select one path per endpoint with disjoint labels on their interiors.
  choose J W g U using Q
  have ⟨H, T⟩ := L.exists_walks_with_disjoint_labels a d n M y J W _ _ U
  exact ⟨S, P, o, Y, _, T⟩

private lemma exists_walk_of_source_label (c : Function.Injective a) (l : Ψ) (z : L.AuxVertex exd Ψ)
    (eq : L.vertexLabel a exd z = .inl (a l).val) :
    ∃ p : L.auxGraph.Walk (.source l) z,
      Follows (L.step a exd) p ∧ ∀ v ∈ SimpleGraph.Walk.support p, v = .source l ∨ v = z := by
  cases z with
  | source j =>
    have e : j = l := c (Subtype.ext (Sum.inl.inj eq))
    subst j
    exact ⟨.nil, by simp [Follows], by simp⟩
  | sink j =>
    exact
      (j.property.left ((L.wave j.val).sources_subset_roof (Or.inl
        (Sum.inl.inj eq ▸ (a l).property)))).elim
  | bare v => cases eq
  | dart d =>
    have e := Sum.inl.inj eq
    have ⟨i, k, b, h⟩ := L.mem_trackDarts_dartSource exd d
    have g : (⊤ : SimpleGraph (L.AuxVertex exd Ψ)).Adj (.source l) (.dart d) := by simp
    exact
      ⟨g.toWalk, fun f hf =>
        List.mem_singleton.mp hf ▸
          ⟨_, ⟨i, k, b.trans e, (L.path i k).dart_snd_mem_support_of_mem_darts h⟩, _, rfl,
            Or.inl rfl⟩,
        by simp⟩

open scoped Classical in
private lemma not_stationary_labels_of_disjoint_walks [WellFoundedLT I] [IsRegularCardinalOrder I]
    (B : Cardinal.aleph0 < cof I) (inj : Function.Injective a) {S : Set (L.AuxVertex exd Ψ)}
    (r : ¬HasStationaryLinkage ⊤ (L.step a exd) (L.starts (Ψ := Ψ) exd) S) {K : Type z}
    (b t : K → L.AuxVertex exd Ψ) (p : ∀ k, L.auxGraph.Walk (b k) (t k)) (n : ∀ k, t k ∈ S)
    (G : ∀ k, Follows (L.step a exd) (p k)) (o : (DisjointWalks p)) :
    ¬IsStationary
        {i |
          ∃ l : Ψ,
            l.val = i ∧
              ∃ k,
                ∃ z ∈ SimpleGraph.Walk.support (p k),
                  L.vertexLabel a exd z = .inl (a l).val} := by
  intro C
  let D :=
    {i |
      ∃ l : Ψ,
        l.val = i ∧
          ∃ k, ∃ z ∈ SimpleGraph.Walk.support (p k), L.vertexLabel a exd z = .inl (a l).val}
  choose f label k z hit same using fun i : D => i.property
  -- Splice a walk from each source label to the suffix starting at its chosen occurrence.
  choose s ok mem using fun i => L.exists_walk_of_source_label a inj (f i) (z i) (same i)
  let q (i : D) := (s i).append ((p (k i)).dropUntil _ (hit i))
  have m : Function.Injective f := fun i j eq =>
    Subtype.ext ((label i).symm.trans ((congrArg val eq).trans (label j)))
  have u : Function.Injective z := fun i j eq =>
    m
      (inj
        (Subtype.ext
          (Sum.inl.inj
            ((same i).symm.trans ((congrArg (L.vertexLabel a exd) eq).trans (same j))))))
  have x (i : D) {v} (F : v ∈ SimpleGraph.Walk.support (q i)) :
    v = .source (f i) ∨ v ∈ SimpleGraph.Walk.support (p (k i)) := by
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp F with h | h
    · grind
    · exact Or.inr ((p _).support_dropUntil_subset_support _ h)
  apply r
  apply stationaryLinkage_of_countable_multiplicity B C _ _ q
  · intro i
    refine ⟨⟨_, label i, rfl⟩, n _, fun d hd => ?_⟩
    rw [show (q i).darts = _ from SimpleGraph.Walk.darts_append .., List.mem_append] at hd
    exact hd.elim (ok i d) (fun h => G _ d ((p _).darts_dropUntil_subset_darts _ h))
  -- Disjointness puts all suffixes through a given vertex on one finite walk.
  · intro v
    have y : ({i : D | v = .source (f i)}).Subsingleton := fun i hi j hj =>
      m (AuxiliaryVertex.source.inj (hi.symm.trans hj))
    let Y := {i : D | v ∈ SimpleGraph.Walk.support (p (k i))}
    have A : Y.Countable := by
      rcases Y.eq_empty_or_nonempty with eq | ⟨j, hj⟩
      · simp [eq]
      let g (i : Y) : { w // w ∈ SimpleGraph.Walk.support (p _) } :=
        ⟨_,
          (by
            exact
              (Classical.byContradiction fun ne => Set.disjoint_left.mp (o ne) i.property hj) ▸
                hit i.val)⟩
      have E : Function.Injective g := fun i j eq => Subtype.ext (u (congrArg val eq))
      have := (SimpleGraph.Walk.support (p (k j))).finite_toSet.to_subtype
      exact Set.countable_coe_iff.mp E.countable
    exact (y.countable.union A).mono (fun i hi => x i hi)
end Ladder

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y) {exd : Set A}

private lemma mem_darts_of_support_prefix {a b c d : V} (p : SimpleGraph.Walk G a b)
    (q : SimpleGraph.Walk G c d) {l : List V}
    (eq : SimpleGraph.Walk.support q = SimpleGraph.Walk.support p ++ l) {e : G.Dart}
    (f : e ∈ p.darts) : e ∈ q.darts := by
  apply Walk.mem_darts_iff_fst_snd_infix_support.mpr
  rw [eq]
  exact (Walk.mem_darts_iff_fst_snd_infix_support.mp f).trans (List.prefix_append ..).isInfix

lemma mem_darts_of_snd_mem_support (i) (k : L.ends i) (e : L.allowedDarts exd)
    (a : e.val.snd ∈ SimpleGraph.Walk.support (L.path i k)) : e.val ∈ (L.path i k).darts := by
  have ⟨j, t, _, f⟩ := e.property
  have h := (L.path j t).dart_snd_mem_support_of_mem_darts f
  rcases le_total j i with le | le
  · have ⟨l, eq⟩ := L.exists_support_append_of_inter le h a
    exact mem_darts_of_support_prefix _ _ eq f
  · have g := L.mem_roof_of_mem_path i k a
    have ⟨n, l, eq, b⟩ := (L.extends_path i j le t).resolve_left (fun d => d _ h g)
    have m := mem_darts_of_snd_notMem_suffix _ _ eq f (fun mem => b _ mem g)
    exact
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.disjoint i ne)
            ((L.path i n).dart_snd_mem_support_of_mem_darts m) a) ▸
        m

lemma injective_fst_and_snd :
    Function.Injective (fun e : L.allowedDarts exd => e.val.fst) ∧
      Function.Injective (fun e : L.allowedDarts exd => e.val.snd) := by
  have a (d e : L.allowedDarts exd) (z : V) (i) (k) (j) (t)
    (hi : z ∈ SimpleGraph.Walk.support (L.path i k))
    (f : z ∈ SimpleGraph.Walk.support (L.path j t)) (b : d.val ∈ (L.path i k).darts)
    (c : e.val ∈ (L.path j t).darts) :
    ∃ (n : I) (u : L.ends n), d.val ∈ (L.path n u).darts ∧ e.val ∈ (L.path n u).darts := by
    rcases le_total i j with le | le
    · have ⟨l, eq⟩ := L.exists_support_append_of_inter le hi f
      exact ⟨j, t, mem_darts_of_support_prefix _ _ eq b, c⟩
    · have ⟨l, eq⟩ := L.exists_support_append_of_inter le f hi
      exact ⟨i, k, b, mem_darts_of_support_prefix _ _ eq c⟩
  constructor
  · intro d e eq
    -- Equal first vertices put the darts on one path, whose vertex list has no repetitions.
    change d.val.fst = e.val.fst at eq
    have ⟨i, k, _, b⟩ := d.property
    have ⟨j, t, _, c⟩ := e.property
    have ⟨n, u, h, g⟩ :=
      a d e _ i k j t ((L.path i k).dart_fst_mem_support_of_mem_darts b)
        (eq ▸ (L.path j t).dart_fst_mem_support_of_mem_darts c) b c
    have nd := (L.simple n u).support_nodup
    rw [← (L.path n u).map_fst_darts_append] at nd
    exact Subtype.ext (List.inj_on_of_nodup_map (List.nodup_append.mp nd).left h g eq)
  · intro d e eq
    -- Equal second vertices can be compared in the tail of a path support.
    change d.val.snd = e.val.snd at eq
    have ⟨i, k, _, b⟩ := d.property
    have nd := (L.simple i k).support_nodup.tail
    rw [← (L.path i k).map_snd_darts] at nd
    exact
      Subtype.ext
        (List.inj_on_of_nodup_map nd b
          (L.mem_darts_of_snd_mem_support i k e
            (eq ▸ (L.path i k).dart_snd_mem_support_of_mem_darts b))
          eq)
end Ladder

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V}
variable {L : Ladder G A B y} {Ψ : Set I} {a : Ψ → A} {exd : Set A}
variable {S : Set (L.AuxVertex exd Ψ)} {c : L.AuxVertex exd Ψ}

open scoped Classical in
private lemma ApproachPath.exists_subpath_avoiding_source_track (g : L.ApproachPath a S c)
    (I : c ∈ S) (G : c ≠ .source g.label) :
    ∃ h : L.ApproachPath a S c,
      h.label = g.label ∧
        SimpleGraph.Walk.support h.walk ⊆ SimpleGraph.Walk.support g.walk ∧
          ∀ e ∈ L.trackDarts exd (a h.label).val, .dart e ∉ SimpleGraph.Walk.support h.walk := by
  let m : L.AuxVertex exd Ψ := .source g.label
  let n := insert m (AuxiliaryVertex.dart '' L.trackDarts exd (a g.label).val)
  have o : c ∉ n := by
    rintro (eq | ⟨d, C, rfl⟩)
    · exact G eq
    · exact g.track_avoids d C I
  -- Keep the suffix from the last visit to the source or a dart on its track.
  have ⟨z, H, l, y⟩ :=
    exists_last_hit_dropUntil (S := n) g.walk g.path
      ⟨m, g.walk.start_mem_support, Set.mem_insert ..⟩
  -- Reattach the source directly to the next vertex, bypassing the track altogether.
  have f {u} (F : u ∈ n) (r : L.auxGraph.Walk u c) (path : r.IsPath)
    (D : Follows (L.step a exd) r) (only : ∀ v ∈ SimpleGraph.Walk.support r, v ∈ n → v = u)
    (sub : SimpleGraph.Walk.support r ⊆ SimpleGraph.Walk.support g.walk) :
    ∃ p : L.auxGraph.Walk m c,
      Follows (L.step a exd) p ∧
        SimpleGraph.Walk.support p ⊆ SimpleGraph.Walk.support g.walk ∧
          ∀ d ∈ L.trackDarts exd (a g.label).val, .dart d ∉ SimpleGraph.Walk.support p := by
    cases r with
    | nil => exact (o F).elim
    | @cons u v _ adj w =>
      have ⟨x, E, b, hb, t⟩ := D _ List.mem_cons_self
      refine
        ⟨.cons
            (by
              intro eq
              subst v
              exact hb.elim)
            w,
          ?_, ?_, ?_⟩
      · intro d h
        rcases List.mem_cons.mp h with rfl | hw
        · exact
            ⟨x,
              (by
                rcases F with rfl | ⟨d, C, rfl⟩
                · exact E
                have ⟨i, k, eq, A⟩ := C
                exact ⟨i, k, eq, E ▸ (L.path i k).dart_fst_mem_support_of_mem_darts A⟩),
              b, hb, t⟩
        · exact D d (List.mem_cons_of_mem _ hw)
      · exact fun _ h =>
          (List.mem_cons.mp h).elim (fun e => e ▸ g.walk.start_mem_support)
            (fun hw => sub (List.mem_cons_of_mem _ hw))
      · intro d C h
        rcases List.mem_cons.mp h with e | hw
        · grind
        exact
          ((SimpleGraph.Walk.cons_isPath_iff adj w).mp path).right
            (only _ (List.mem_cons_of_mem _ hw) (Or.inr ⟨d, C, rfl⟩) ▸ hw)
  have ⟨p, D, sub, B⟩ :=
    f H _ (g.path.dropUntil l)
      (fun d h => g.follows d (g.walk.darts_dropUntil_subset_darts l h)) y
      (g.walk.support_dropUntil_subset_support l)
  -- Erasing loops preserves avoidance and cannot add new vertices or darts.
  let q := p.toPath.val
  have j : SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support g.walk := fun _ h =>
    sub (p.support_toPath_subset_support h)
  exact
    ⟨({ label := g.label, walk := q, path := p.toPath.property,
        follows := fun d C => D d (p.darts_toPath_subset_darts C)
        clean := fun v hv => g.clean v (j hv), track_avoids := g.track_avoids,
        internal_darts := fun e he => g.internal_darts e (j he) }), rfl, j, fun e he l =>
      B e he (p.support_toPath_subset_support l)⟩
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
variable {y : I → V} (L : Ladder G A B y)

lemma exists_separator_missing_source_track [OrderBot I] (O : IsFree G A B)
    (r : Cardinal.aleph0 < cof I) {Ψ : Set I} (st : IsStationary Ψ) (a : Ψ → A)
    (N : Function.Injective a) (T : ∀ i, (a i).val ∉ Set.range (L.start i.val)) :
    ∃ (S : Set (L.AuxVertex ∅ Ψ)) (l : Ψ),
      (∀ (x : Ψ) (j : L.fresh) (q : L.auxGraph.Walk (.source x) (.sink j)),
          Follows (L.step a ∅) q → ∃ v ∈ SimpleGraph.Walk.support q, v ∈ S) ∧
        A ⊆ roofSet G B (L.boundaryCut a S) ∧
          Disjoint (L.track (a l).val) (L.boundaryCut a S) ∧
            ∃ g : ∀ c : ↥(S \ ⋃ i, L.starts (Ψ := Ψ) ∅ i), L.ApproachPath a S c.val,
              (∀ c e,
                  e ∈ L.trackDarts ∅ (a (g c).label).val →
                    .dart e ∉ SimpleGraph.Walk.support (g c).walk) ∧
                (∀ c v,
                    v ∈ SimpleGraph.Walk.support (g c).walk →
                      L.vertexLabel a ∅ v ≠ .inl (a l).val) ∧
                  ∀ b c,
                    b ≠ c →
                      ∀ u ∈ SimpleGraph.Walk.support (g b).walk,
                        u ≠ b.val →
                          ∀ v ∈ SimpleGraph.Walk.support (g c).walk,
                            v ≠ c.val → L.vertexLabel a ∅ u ≠ L.vertexLabel a ∅ v := by
  have ⟨S, P, E, nx, g, R⟩ := L.exists_separator_with_label_disjoint_paths a r N T ∅
  let K := S \ ⋃ i, L.starts (Ψ := Ψ) ∅ i
  -- Shorten each approach path to avoid its own source track without introducing new labels.
  choose h lab sub own using fun c : K =>
    (g c).exists_subpath_avoiding_source_track c.property.left
      ((fun eq => c.property.right (Set.mem_iUnion.mpr ⟨_, (g c).label, rfl, eq⟩)))
  have d (b c : K) (ne : b ≠ c) (u) (hu : u ∈ SimpleGraph.Walk.support (h b).walk)
    (V : u ≠ b.val) (v) (W : v ∈ SimpleGraph.Walk.support (h c).walk) (k : v ≠ c.val) :=
    R b c ne u (sub b hu) V v (sub c W) k
  -- Find a club of labels missed by all the shortened walks.
  have ⟨C, hC, U⟩ :=
    not_isStationary_iff.mp
      (L.not_stationary_labels_of_disjoint_walks a r N E _ _ (fun c => (h c).walk)
        (fun c => c.property.left) (fun c => (h c).follows)
        (by
          intro b c ne
          apply Set.disjoint_left.mpr
          intro z hb Z
          by_cases n : z = b.val
          · exact ne (Subtype.ext (n.symm.trans ((h c).clean z Z (n ▸ b.property.left))))
          by_cases Q : z = c.val
          · exact n ((h b).clean z hb (Q ▸ c.property.left))
          exact d b c ne z hb n z Z Q rfl))
  have ⟨D, hD, o⟩ := not_isStationary_iff.mp nx
  -- Intersect the two clubs with the stationary set to avoid the paths and the source cut.
  have ⟨i, hi, h₁, h₂⟩ := st (hC.inter r.ne' hD)
  let l : Ψ := ⟨i, hi⟩
  refine ⟨S, l, P, L.sources_subset_roof_boundaryCut a O S, ?_, h, own, ?_, d⟩
  · apply Set.disjoint_left.mpr
    intro z Y hb
    rcases hb.left with dep | ⟨t, stable⟩
    · have ⟨w, ⟨v, M, F⟩, H⟩ := dep.left
      have ⟨j, p, fw, k⟩ :=
        L.mem_live_of_step a (fun mem => Set.disjoint_left.mp o ⟨l, rfl, mem⟩ h₂) M
          ⟨z, Y, w, F, H⟩
      have ⟨v, W, hs⟩ := P l j p fw
      exact k v W hs
    · exact
        (L.track_subset_roof_sdiff_of_notMem_range (a l).property
              (L.notMem_range_start_of_le (le_max_left i t)
                ((L.wave i).sources_subset_roof (Or.inl (a l).property)) (T l))
              Y).right
          (stable (max i t) (le_max_right ..))
  · intro c v X eq
    exact Set.disjoint_left.mp U ⟨l, rfl, c, v, X, eq⟩ h₁
end Ladder
end CardinalInduction
end Web
end PaperLib.Menger
end

end
