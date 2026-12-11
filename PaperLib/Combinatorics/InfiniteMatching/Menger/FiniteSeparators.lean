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

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite separators, compactness and free webs

Finite induced subgraphs give packings with small separators. Compactness transfers
finite constraints on their supports to the ambient graph. A missed source in a
free web admits a finite augmentation.

## Main definitions

* `DisjointPathsAndSeparator`
* `IsFree`
* `HasLinkage`

## Main results

* `IsFree.exists_augmentation_of_missed_source`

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

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

/-- The walks in a family have pairwise disjoint vertex supports. -/
abbrev DisjointWalks {I : Type z} {a b : I → V} (p : ∀ i, G.Walk (a i) (b i)) :=
  Pairwise fun i j ↦ Disjoint {x | x ∈ (p i).support} {x | x ∈ (p j).support}

/-- A directed relation on the vertices of a graph. -/
abbrev VertexRelation (V : Type z) :=
  V → V → Prop

namespace Compactness

/-- Finite graphs admit disjoint paths and a separator no larger than the family. -/
private def FiniteDuality : Prop :=
  ∀ (V : Type z) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Set V),
    let paths : Set (Finset V) :=
      {s |
        ∃ a ∈ A,
          ∃ b ∈ B,
            ∃ p : SimpleGraph.Walk G a b,
              p.IsPath ∧ (SimpleGraph.Walk.support p).toFinset = s}
    ∃ (F : Finset (Finset V)) (C : Finset V),
      ↑F ⊆ paths ∧
        (F : Set (Finset V)).Pairwise Disjoint ∧
          C.card ≤ F.card ∧ ∀ s ∈ paths, ∃ v ∈ C, v ∈ s

private lemma exists_packing_separator_on_finset (i : FiniteDuality.{z}) [DecidableEq V]
    (G : SimpleGraph V) (A B : Set V) (U : Finset V) :
    let P : Set (Finset V) :=
      {s |
        ∃ a ∈ A,
          ∃ b ∈ B,
            ∃ p : SimpleGraph.Walk G a b,
              p.IsPath ∧ (SimpleGraph.Walk.support p).toFinset = s}
    ∃ (F : Finset (Finset V)) (C : Finset V),
      (∀ s ∈ F, s ∈ P ∧ s ⊆ U) ∧
        (F : Set (Finset V)).Pairwise Disjoint ∧
          C ⊆ U ∧ C.card ≤ F.card ∧ ∀ s ∈ P, s ⊆ U → ∃ v ∈ C, v ∈ s := by
  intro P
  -- Transport supports and the separator along the inclusion of the induced graph.
  let f : G.induce (U : Set V) ↪g G := SimpleGraph.Embedding.induce _
  let e : U ↪ V := ⟨val, val_injective⟩
  let d : Finset U ↪ Finset V := ⟨_, Finset.map_injective e⟩
  have c {a b : U} (p : (G.induce (U : Set V)).Walk a b) :
    (SimpleGraph.Walk.support (p.map f.toHom)).toFinset =
      (SimpleGraph.Walk.support p).toFinset.map e := by
    ext v
    simp only [SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map,
      Finset.mem_map]
    rfl
  have j (s : Finset U) : s.map e ⊆ U := by
    intro v y
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp y
    exact u.property
  have ⟨F, C, L, K, r, k⟩ := i U (G.induce U) (Set.preimage val A) (Set.preimage val B)
  refine ⟨F.map d, C.map e, ?_, ?_, j C, by simpa using r, ?_⟩
  · intro s D
    obtain ⟨t, z, rfl⟩ := Finset.mem_map.mp D
    obtain ⟨a, ha, b, hb, p, E, rfl⟩ := L z
    exact ⟨⟨a.val, ha, b.val, hb, _, E.map f.injective, c p⟩, j _⟩
  · intro s D t z H
    obtain ⟨N, n, rfl⟩ := Finset.mem_map.mp D
    obtain ⟨M, m, rfl⟩ := Finset.mem_map.mp z
    exact (Finset.disjoint_map e).mpr (K n m (fun h => H (congrArg d h)))
  -- A path supported in U lifts to the induced graph, where the separator meets it.
  · rintro s ⟨a, ha, b, hb, p, E, rfl⟩ hsU
    have I (v) (y : v ∈ SimpleGraph.Walk.support p) := hsU (List.mem_toFinset.mpr y)
    let q := p.induce U I
    have J := p.map_induce I
    have ⟨v, l, y⟩ :=
      k _
        ⟨_, ha, _, hb, q,
          (SimpleGraph.Walk.isPath_map_iff_of_injective f.injective).mp (J.symm ▸ E), rfl⟩
    refine ⟨v.val, Finset.mem_map.mpr ⟨v, l, rfl⟩, ?_⟩
    exact
      ((congrArg (fun w : SimpleGraph.Walk G a b => (SimpleGraph.Walk.support w).toFinset)
                J.symm).trans
            (c q)).symm ▸
        Finset.mem_map.mpr ⟨v, y, rfl⟩

private lemma exists_finset_of_intersecting_members (M : Set (Finset V)) (g : M.Pairwise Disjoint)
    (U : Finset V) : ∃ D : Finset (Finset V), ∀ d, d ∈ D ↔ d ∈ M ∧ ¬Disjoint d U := by
  let a (v : V) : Set (Finset V) := {d | d ∈ M ∧ v ∈ d}
  have b (v : V) : (a v).Finite := by
    apply Set.Subsingleton.finite
    intro d h e f
    by_contra c
    exact Finset.disjoint_left.mp (g h.left f.left c) h.right f.right
  refine ⟨(U.finite_toSet.biUnion (fun v _ => b v)).toFinset, fun d => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, SetLike.mem_coe, exists_prop, a,
    Set.mem_ofPred_eq, Finset.not_disjoint_iff]
  grind

open scoped Classical in
private lemma exists_selection_hitting_finite_subfamily (P M : Set (Finset V)) (J : M ⊆ P)
    (G : ∀ d ∈ M, d.Nonempty) (E : M.Pairwise Disjoint)
    (m :
      ∀ D F : Finset (Finset V),
        ↑D ⊆ M →
          ↑F ⊆ P →
            (F : Set (Finset V)).Pairwise Disjoint →
              (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) → F.card ≤ D.card)
    (g :
      ∀ U : Finset V,
        ∃ (F : Finset (Finset V)) (C : Finset V),
          (∀ s ∈ F, s ∈ P ∧ s ⊆ U) ∧
            (F : Set (Finset V)).Pairwise Disjoint ∧
              C ⊆ U ∧ C.card ≤ F.card ∧ ∀ s ∈ P, s ⊆ U → ∃ v ∈ C, v ∈ s)
    (T : Finset P) : ∃ f : ∀ i : M, ↥i.val, ∀ s ∈ T, ∃ i : M, (f i).val ∈ s.val := by
  let W := T.biUnion (fun s => s.val)
  have ⟨D, I⟩ := exists_finset_of_intersecting_members M E W
  have a : (D : Set (Finset V)) ⊆ M := fun d h => ((I d).mp h).left
  have ⟨F, C, H, r, _, t, c⟩ := g (W ∪ D.biUnion id)
  have k (d) (y : d ∈ D) :=
    c d (J (a y)) ((fun v w => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, y, w⟩)))
  choose f hfC hfd using k
  let b (i : M) : ↥i.val := if h : _ then ⟨_, hfd i.val h⟩ else ⟨_,
    (G i.val i.property).choose_spec⟩
  refine ⟨b, ?_⟩
  intro s z
  have ⟨v, o, w⟩ :=
    c s.val s.property (fun v w => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, z, w⟩))
  obtain ⟨d, y, rfl⟩ :=
    (Finset.surj_on_of_inj_on_of_card_le f hfC
        (fun d e h₁ h₂ h => by
          by_contra q
          exact Finset.disjoint_left.mp (E (a h₁) (a h₂) q) (hfd d h₁) (h ▸ hfd e h₂))
        (by
          apply t.trans (m D F a (fun s z => (H s z).left) r ?_)
          intro d A x s z
          refine Finset.disjoint_left.mpr (fun {v} w hvs => ?_)
          rcases Finset.mem_union.mp ((H s z).right hvs) with hw | hpacked
          · exact x ((I d).mpr ⟨A, Finset.not_disjoint_iff.mpr ⟨v, w, hw⟩⟩)
          · have ⟨e, y, n⟩ := Finset.mem_biUnion.mp hpacked
            exact Finset.disjoint_left.mp (E A (a y) (fun h => x (h ▸ y))) w n))
      v o
  exact ⟨⟨d, a y⟩, by simpa [b, y] using w⟩

private lemma exists_selection_of_finite_hitting (P M : Set (Finset V)) (o : M.Pairwise Disjoint)
    (b : ∀ T : Finset P, ∃ f : ∀ i : M, ↥i.val, ∀ s ∈ T, ∃ i : M, (f i).val ∈ s.val) :
    ∃ f : ∀ i : M, ↥i.val, ∀ s : P, ∃ i : M, (f i).val ∈ s.val := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let X := (i : M) → ↥i.val
  let a (s : P) : Set X := {f | ∃ i : M, (f i).val ∈ s.val}
  have e : (⋂ s, a s).Nonempty := by
    apply
      CompactSpace.iInter_nonempty
        (fun (s : P) =>
          by
          have ⟨D, l⟩ := exists_finset_of_intersecting_members M o s.val
          let c (d : D) : M := ⟨d.val, ((l _).mp d.property).left⟩
          have j : a s = ⋃ d : D, {f : X | (f (c d)).val ∈ s.val} := by
            ext f
            constructor
            · rintro ⟨i, hi⟩
              exact
                Set.mem_iUnion.mpr
                  ⟨⟨i.val, ((l i.val).mpr ⟨i.property, Finset.not_disjoint_iff.mpr ⟨_,
                    (f i).property, hi⟩⟩)⟩, hi⟩
            · intro h
              have ⟨d, m⟩ := Set.mem_iUnion.mp h
              exact ⟨c d, m⟩
          rw [j]
          apply isClosed_iUnion_of_finite
          intro d
          exact
            s.val.finite_toSet.isClosed.preimage
              (continuous_subtype_val.comp (continuous_apply _)))
    intro T
    have ⟨f, k⟩ := b T
    exact ⟨f, Set.mem_iInter₂.mpr k⟩
  have ⟨f, k⟩ := e
  exact ⟨f, Set.mem_iInter.mp k⟩

/-- A separator consists of one vertex from each of a family of disjoint paths. -/
@[expose] def DisjointPathsAndSeparator (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ (ι : Type z) (a b : ι → V) (p : ∀ i, SimpleGraph.Walk G (a i) (b i)) (S : Set V),
    (∀ i, a i ∈ A) ∧
      (∀ i, b i ∈ B) ∧
        (∀ i, (p i).IsPath) ∧
          (DisjointWalks p) ∧
            S ⊆ {v | ∃ i, v ∈ SimpleGraph.Walk.support (p i)} ∧
              (∀ i, ∃! v, v ∈ S ∧ v ∈ SimpleGraph.Walk.support (p i)) ∧
                ∀ a' ∈ A,
                  ∀ b' ∈ B,
                    ∀ q : SimpleGraph.Walk G a' b',
                      q.IsPath → ∃ v ∈ SimpleGraph.Walk.support q, v ∈ S

/-- Each element is the finite vertex set of a path from a source to a target. -/
@[expose] def pathSupports [DecidableEq V] (G : SimpleGraph V) (A B : Set V) : Set (Finset V) :=
  {s |
    ∃ a ∈ A,
      ∃ b ∈ B,
        ∃ p : SimpleGraph.Walk G a b, p.IsPath ∧ (SimpleGraph.Walk.support p).toFinset = s}
end Compactness

namespace FiniteCase
open SimpleGraph
variable {I : Type*} (G : SimpleGraph V) (A B : Set V)

/-- Steps allow adjacency, waiting, departure from indices and return at targets. -/
private def AugmentedStep : V ⊕ I → V ⊕ I → Prop
  | .inl x, .inl y => x = y ∨ G.Adj x y
  | .inr _, .inl y => y ∈ A
  | .inl x, .inr _ => x ∈ B
  | .inr _, .inr _ => False

/-- Every walk from a source to a target meets the given finite set. -/
private def SeparatesWalks (C : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ w : SimpleGraph.Walk G a b, ∃ v ∈ SimpleGraph.Walk.support w, v ∈ C

private lemma separatesWalks_sdiff_of_neighbors [DecidableEq V] (X Y : Finset V)
    (ha : ∀ x ∈ A, x ∈ Y) (hb : ∀ x ∈ B, x ∉ X) (k : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) :
    SeparatesWalks G A B (Y \ X) := by
  intro a f b d w
  have c {u v : V} (w : SimpleGraph.Walk G u v) (i : u ∈ Y) (h : v ∉ X) :
    ∃ z ∈ SimpleGraph.Walk.support w, z ∈ Y \ X := by
    induction w with
    | nil => exact ⟨_, Walk.start_mem_support _, Finset.mem_sdiff.mpr ⟨i, h⟩⟩
    | @cons u t v e w ih =>
      by_cases g : u ∈ X
      · grind
      · exact ⟨u, Walk.start_mem_support _, Finset.mem_sdiff.mpr ⟨i, g⟩⟩
  exact c w (ha a f) (hb b d)

open scoped Classical in
private lemma exists_injective_augmentedStep [Finite V] (k : ℕ)
    (d : ∀ C, SeparatesWalks G A B C → k ≤ C.card) :
    ∃ f : V ⊕ Fin k → V ⊕ Fin k, Function.Injective f ∧ ∀ x, AugmentedStep G A B x (f x) := by
  let := Fintype.ofFinite V
  let t (x : V ⊕ Fin k) := Finset.univ.filter (AugmentedStep G A B x)
  have e (s : Finset (V ⊕ Fin k)) : s.card ≤ (s.biUnion t).card := by
    let N := s.biUnion t
    have a {x y} (l : x ∈ s) (h) : y ∈ N :=
      Finset.mem_biUnion.mpr ⟨x, l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have c : s.toLeft ⊆ N.toLeft := fun x l =>
      Finset.mem_toLeft.mpr (a (Finset.mem_toLeft.mp l) (Or.inl rfl))
    have m := Finset.card_le_card c
    have o := s.card_toLeft_add_card_toRight
    have n := N.card_toLeft_add_card_toRight
    -- Write the Hall inequality using the left and right parts of the neighborhood N.
    change s.card ≤ N.card
    rcases s.toRight.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · grind
    have v : s.toRight.card ≤ k := by simpa using s.toRight.card_le_univ
    by_cases hb : ∃ x ∈ B, x ∈ s.toLeft
    · have ⟨x, l, b⟩ := hb
      simp [(Finset.eq_univ_of_forall fun j =>
            Finset.mem_toRight.mpr (a (Finset.mem_toLeft.mp b) l))] at n
      omega
    · have h :=
        d _
          (separatesWalks_sdiff_of_neighbors G A B _ _
            (fun y hy => Finset.mem_toLeft.mpr (a (Finset.mem_toRight.mp hi) hy))
            (fun x l b => hb ⟨x, l, b⟩)
            (fun x l y he => Finset.mem_toLeft.mpr (a (Finset.mem_toLeft.mp l) (Or.inr he))))
      have q := Finset.card_sdiff_add_card_eq_card c
      omega
  have ⟨f, r, p⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp e
  exact ⟨f, r, fun x => (Finset.mem_filter.mp (p x)).right⟩

/-- A vertex is reached by iterating the map from an index through vertices. -/
private inductive OrbitTrace (f : V ⊕ I → V ⊕ I) (i : I) : V → Prop where
  | start {v} : f (.inr i) = .inl v → OrbitTrace f i v
  | step {u v} : OrbitTrace f i u → f (.inl u) = .inl v → OrbitTrace f i v

private lemma OrbitTrace.index_eq_of_injective {f : V ⊕ I → V ⊕ I} (a : Function.Injective f)
    {i j : I} {v : V} (hi : OrbitTrace f i v) (b : OrbitTrace f j v) : i = j := by
  induction hi with
  | start h =>
    cases b with
    | start h' => exact Sum.inr.inj (a (h.trans h'.symm))
    | step _ h' => cases a (h.trans h'.symm)
  | step hp h ih =>
    cases b with
    | start h' => cases a (h.trans h'.symm)
    | step hq h' =>
      cases Sum.inl.inj (a (h.trans h'.symm))
      exact ih hq

private lemma exists_walk_of_orbitTrace {f : V ⊕ I → V ⊕ I} (h : ∀ x, AugmentedStep G A B x (f x))
    {i : I} {v : V} (d : OrbitTrace f i v) :
    ∃ a ∈ A,
      ∃ w : SimpleGraph.Walk G a v, ∀ z ∈ SimpleGraph.Walk.support w, OrbitTrace f i z := by
  have b {x y} (e : f x = y) := e ▸ h x
  induction d with
  | start he =>
    refine ⟨_, b he, .nil, ?_⟩
    simpa using OrbitTrace.start he
  | @step u v hp he ih =>
    have ⟨a, ha, w, c⟩ := ih
    rcases b he with rfl | hadj
    · exact ⟨a, ha, w, c⟩
    · refine ⟨a, ha, w.append hadj.toWalk, fun z hz => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hz with hz | hz
      · exact c z hz
      · have : z = u ∨ z = v := by simpa using hz
        rcases this with rfl | rfl
        · exact hp
        · exact hp.step he
end FiniteCase

namespace FiniteCase

open scoped Classical in
private lemma finiteMenger : Compactness.FiniteDuality.{z} := by
  intro V _ _ G A B P
  -- The minimum separator size determines how many auxiliary vertices to add.
  let g (k : ℕ) := ∃ C : Finset V, SeparatesWalks G A B C ∧ C.card = k
  have n : ∃ k, g k :=
    ⟨_, Finset.univ, fun a _ _ _ w => ⟨a, w.start_mem_support, Finset.mem_univ _⟩, rfl⟩
  let k := Nat.find n
  obtain ⟨C, hc, hcsize⟩ : g k := Nat.find_spec n
  have ⟨f, y, m⟩ :=
    exists_injective_augmentedStep G A B k (fun C h => Nat.find_min' n ⟨C, h, rfl⟩)
  -- Each auxiliary orbit must hit B before it can return to its starting vertex.
  have l (i) : ∃ s ∈ P, s.Nonempty ∧ ∀ v ∈ s, OrbitTrace f i v := by
    have ⟨v, r, E⟩ :=
      (show ∃ v ∈ B, OrbitTrace f i v from
        by
        have b {x y} (e : f x = y) := e ▸ m x
        by_contra o
        have a (n : ℕ) : ∃ v, f^[n + 1] (.inr i) = .inl v ∧ OrbitTrace f i v := by
          induction n with
          | zero =>
            cases he : f (.inr i) with
            | inl v => exact ⟨v, he, .start he⟩
            | inr j => exact False.elim (b he)
          | succ n ih =>
            have ⟨u, k, d⟩ := ih
            rw [Function.iterate_succ_apply', k]
            cases he : f (.inl u) with
            | inl v => exact ⟨v, rfl, d.step he⟩
            | inr j => exact (o ⟨u, b he, d⟩).elim
        have ⟨n, c, l⟩ := Function.mem_periodicPts.mp (y.mem_periodicPts (.inr i))
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.ne'
        have ⟨v, g, _⟩ := a m
        cases g.symm.trans l)
    have ⟨a, ha, w, D⟩ := exists_walk_of_orbitTrace G A B m E
    let p := w.toPath
    exact
      ⟨_, ⟨a, ha, v, r, p.val, p.property, rfl⟩, ⟨a, List.mem_toFinset.mpr p.val.start_mem_support⟩,
        fun z hz => D z (w.support_toPath_subset_support (List.mem_toFinset.mp hz))⟩
  -- An intersection of two traces would identify their starting indices by injectivity.
  choose s hs hn htrace using l
  have c {i j : Fin k} {v : V} (h : v ∈ s i) (F : v ∈ s j) : i = j :=
    OrbitTrace.index_eq_of_injective y (htrace i v h) (htrace j v F)
  have o : Function.Injective s := by
    intro i j u
    have ⟨v, r⟩ := hn i
    exact c r (u ▸ r)
  refine ⟨Finset.univ.image s, C, ?_, ?_, ?_, ?_⟩
  · grind
  · intro d x e u t
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp x
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp u
    exact Finset.disjoint_left.mpr (fun {v} r hv' => t (congrArg s (c r hv')))
  · simp [Finset.card_image_of_injective _ o, hcsize]
  · rintro d ⟨a, ha, b, hb, w, _, rfl⟩
    have ⟨v, r, q⟩ := hc a ha b hb w
    exact ⟨v, q, List.mem_toFinset.mpr r⟩
end FiniteCase

namespace Web
open SimpleGraph Compactness

/-- Every wave uses all sources as starting vertices. -/
@[expose] def IsFree (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ (T : Set V) (b : T → V) (q : ∀ t : T, SimpleGraph.Walk G (b t) t.val),
    (∀ t, b t ∈ A) →
      (∀ t, (q t).IsPath) →
        (∀ t,
            (∀ x ∈ (SimpleGraph.Walk.support (q t)).tail, x ∉ A) ∧
              ∀ x ∈ (SimpleGraph.Walk.support (q t)).dropLast, x ∉ B) →
          (DisjointWalks q) →
            (∀ u ∈ A,
                ∀ v ∈ B,
                  ∀ w : SimpleGraph.Walk G u v,
                    w.IsPath → ∃ x ∈ SimpleGraph.Walk.support w, x ∈ T) →
              ∀ x ∈ A, ∃ t, b t = x

/-- Pairwise disjoint walks link every source to the target set. -/
@[expose] def HasLinkage (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ (b : A → V) (p : ∀ a : A, SimpleGraph.Walk G a.val (b a)),
    (∀ a, b a ∈ B) ∧ (DisjointWalks p)
end Web
open SimpleGraph

namespace Web

section
open Compactness

open scoped Classical in
lemma exists_path_avoiding_other_sources {u t : V} (w : SimpleGraph.Walk G u t) (m : u ∈ A)
    (l : w.IsPath) :
    ∃ x ∈ A,
      ∃ q : SimpleGraph.Walk G x t,
        q.IsPath ∧
          SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support w ∧
            ∀ y ∈ (SimpleGraph.Walk.support q).tail, y ∉ A := by
  have h :
    ∃ n,
      (∃ x ∈ A,
        ∃ q : SimpleGraph.Walk G x t,
          q.IsPath ∧
            SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support w ∧ q.length = n) :=
    ⟨_, u, m, w, l, List.Subset.refl _, rfl⟩
  have ⟨x, k, q, e, c, i⟩ := Nat.find_spec h
  refine ⟨x, k, q, e, c, ?_⟩
  intro y f p
  have b := List.mem_of_mem_tail f
  have d : y ≠ x := by
    rintro rfl
    exact (List.nodup_cons.mp (by simpa using e.support_nodup)).left f
  have j := q.length_dropUntil_lt_length b d
  have g :=
    Nat.find_min' h
      (⟨y, p, _, e.dropUntil b, fun _ hm => c (q.support_dropUntil_subset_support b hm),
        rfl⟩)
  omega

lemma IsFree.exists_start_eq_of_wave {I : Type z} (k : IsFree G A B) (a b : I → V)
    (p : ∀ i, SimpleGraph.Walk G (a i) (b i)) (ha : ∀ i, a i ∈ A) (n : ∀ i, (p i).IsPath)
    (r :
      ∀ i,
        (∀ x ∈ (SimpleGraph.Walk.support (p i)).tail, x ∉ A) ∧
          ∀ x ∈ (SimpleGraph.Walk.support (p i)).dropLast, x ∉ B)
    (o : (DisjointWalks p))
    (m :
      ∀ x ∈ A,
        ∀ y ∈ B,
          ∀ w : SimpleGraph.Walk G x y,
            w.IsPath → ∃ v ∈ SimpleGraph.Walk.support w, v ∈ Set.range b) :
    ∀ x ∈ A, ∃ i, a i = x := by
  let c (t : Set.range b) := t.property.choose
  let q (t : Set.range b) := (p (c t)).copy rfl t.property.choose_spec
  have d (t) : SimpleGraph.Walk.support (q t) = SimpleGraph.Walk.support (p _) :=
    SimpleGraph.Walk.support_copy ..
  intro x j
  have ⟨t, l⟩ :=
    (k _ _ q (fun t => ha _) (fun t => by simpa [q] using n (c t)) (fun t => d t ▸ r _)
        (fun {s t} hst =>
          by
          -- Reindexing at the chosen endpoint changes only the types of the paths.
          change
            Disjoint {v | v ∈ SimpleGraph.Walk.support (q s)}
              {v | v ∈ SimpleGraph.Walk.support (q t)}
          rw [d, d]
          exact
            o
              (fun h =>
                hst
                  (Subtype.ext
                    (s.property.choose_spec.symm.trans
                      ((congrArg b h).trans t.property.choose_spec)))))
        m)
      x j
  exact ⟨c t, l⟩

open scoped Classical in
lemma IsFree.exists_mem_support_of_separating_walks {I : Type z} (H : IsFree G A B)
    {a t : I → V} (p : ∀ i, SimpleGraph.Walk G (a i) (t i)) (ha : ∀ i, a i ∈ A)
    (dis : DisjointWalks p)
    (cut :
      ∀ u ∈ A,
        ∀ v ∈ B,
          ∀ w : SimpleGraph.Walk G u v,
            w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ Set.range t)
    {x : V} (hx : x ∈ A) : ∃ i, x ∈ SimpleGraph.Walk.support (p i) := by
  choose y src q simple sub first using fun i =>
    exists_path_avoiding_other_sources _ (ha i) (p i).toPath.property
  have within (i : I) {z} (m : z ∈ SimpleGraph.Walk.support (q i)) :=
    (p i).support_toPath_subset_support (sub i m)
  have last (i : I) (z) (m : z ∈ (SimpleGraph.Walk.support (q i)).dropLast) : z ∉ B := by
    intro hb
    have nd : ((SimpleGraph.Walk.support (q i)).dropLast ++ [t i]).Nodup := by
      simpa using (simple i).support_nodup
    have g := List.dropLast_subset _ m
    obtain ⟨_, hit, j, rfl⟩ := cut _ (src i) _ hb _ ((simple i).takeUntil g)
    by_cases eq : i = j
    · subst j
      exact
        Walk.endpoint_notMem_support_takeUntil (simple i) g
          (fun e => List.disjoint_of_nodup_append nd m (by simp [e])) hit
    · exact
        Set.disjoint_left.mp (dis eq)
          (within i ((q i).support_takeUntil_subset_support g hit)) (p j).end_mem_support
  have ⟨i, eq⟩ :=
    H.exists_start_eq_of_wave y t q src simple (fun i => ⟨first i, last i⟩)
      (fun {i j} ne =>
        Set.disjoint_left.mpr fun _ h k =>
          Set.disjoint_left.mp (dis ne) (within i h) (within j k))
      cut x hx
  exact ⟨i, eq ▸ within i (q i).start_mem_support⟩

lemma IsFree.induce_compl_of_subset_sources (Z : IsFree G A B) (D : Set V) (hD : D ⊆ A) :
    IsFree (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B) := by
  intro T b q hb hp W hd hs x X
  let R := Dᶜ
  let a : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  -- Adjoin a trivial path at every deleted source to lift the wave to G.
  let N : D ⊕ T → V := Sum.elim val (fun t => (b t).val)
  let M : D ⊕ T → V := Sum.elim val (fun t => t.val.val)
  let K : ∀ i, SimpleGraph.Walk G (N i) (M i)
    | .inl _ => .nil
    | .inr t => (q t).map a.toHom
  have f (t : T) :
    SimpleGraph.Walk.support (K (.inr t)) = (SimpleGraph.Walk.support (q t)).map val :=
    SimpleGraph.Walk.support_map ..
  have sub (t : T) {v} (h : v ∈ SimpleGraph.Walk.support (K (.inr t))) : v ∉ D := by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (f t ▸ h)
    exact y.property
  have n :=
    Z.exists_start_eq_of_wave N M K
      (fun i => by
        cases i with
        | inl d => exact hD d.property
        | inr t => exact hb t)
      (fun i => by
        cases i with
        | inl d => exact Walk.IsPath.nil
        | inr t => exact (hp t).map a.injective)
      (fun i => by
        cases i with
        | inl d =>
          -- The trivial path has singleton support, so both truncated lists are empty.
          change (∀ x ∈ ([d.val]).tail, x ∉ A) ∧ ∀ x ∈ ([d.val]).dropLast, x ∉ B
          simp
        | inr t =>
          rw [f, ← List.map_tail, ← List.map_dropLast]
          constructor
          · grind
          · intro y Q
            obtain ⟨u, J, rfl⟩ := List.mem_map.mp Q
            exact (W t).right u J)
      (by
        intro i j L
        apply Set.disjoint_left.mpr
        intro v hi O
        cases i with
        | inl d =>
          have I : v = d.val := by simpa [K, N, M] using hi
          subst v
          cases j with
          | inl e => exact L (congrArg Sum.inl (Subtype.ext (by simpa [K, N, M] using O)))
          | inr t => exact sub t O d.property
        | inr s =>
          cases j with
          | inl d => exact sub s hi ((by simpa [K, N, M] using O) ▸ d.property)
          | inr t =>
            have ⟨u, E, C⟩ := List.mem_map.mp (f s ▸ hi)
            have ⟨w, p, o⟩ := List.mem_map.mp (f t ▸ O)
            have I := Subtype.ext (C.trans o.symm)
            exact Set.disjoint_left.mp (hd (fun I => L (congrArg Sum.inr I))) E (I ▸ p))
      (by
        intro u U v S w Y
        -- Either the path meets a deleted source or it descends to the induced graph.
        by_cases c : ∃ z ∈ SimpleGraph.Walk.support w, z ∈ D
        · have ⟨z, P, J⟩ := c
          exact ⟨z, P, .inl ⟨z, J⟩, rfl⟩
        · have m (z) (P : z ∈ SimpleGraph.Walk.support w) : z ∈ R := fun J => c ⟨z, P, J⟩
          have k := w.map_induce m
          have ⟨r, hr, F⟩ :=
            hs _ U _ S (w.induce R m)
              ((SimpleGraph.Walk.isPath_map_iff_of_injective a.injective).mp (k.symm ▸ Y))
          refine ⟨r.val, ?_, .inr ⟨r, F⟩, rfl⟩
          exact
            ((congrArg (fun y : SimpleGraph.Walk G u v => SimpleGraph.Walk.support y)
                      k.symm).trans
                  (SimpleGraph.Walk.support_map ..)).symm ▸
              List.mem_map.mpr ⟨r, hr, rfl⟩)
  first
  | omega
  | grind (splits := 2)

/-- These path supports reach a target without meeting any other source. -/
@[expose] def pathOptions [DecidableEq V] (G : SimpleGraph V) (A B : Set V) (a : A) :
    Set (Finset V) :=
  {s |
    ∃ b ∈ B,
      ∃ p : SimpleGraph.Walk G a.val b,
        p.IsPath ∧ (SimpleGraph.Walk.support p).toFinset = s ∧ ∀ x ∈ s, x ∈ A → x = a.val}

/-- A path avoiding other sources can be deleted while preserving unhinderedness. -/
@[expose] def HasRemovablePath (G : SimpleGraph V) (A B : Set V) (a : A) : Prop :=
  ∃ b ∈ B,
    ∃ p : SimpleGraph.Walk G a.val b,
      p.IsPath ∧
        (∀ x ∈ SimpleGraph.Walk.support p, x ∈ A → x = a.val) ∧
          IsFree (G.induce {x | x ∉ SimpleGraph.Walk.support p}) (Set.preimage val A)
            (Set.preimage val B)
open Set

/-- The web remains unhindered after the given vertices are deleted. -/
@[expose] def IsFreeAfterDeleting (G : SimpleGraph V) (A B D : Set V) : Prop :=
  IsFree (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B)

/-- The region is connected and finite subsets containing its root are removable. -/
structure IsSafeRegion (G : SimpleGraph V) (A B : Set V) (a : A) (T : Set V) : Prop where
  root : a.val ∈ T
  only : ∀ x ∈ T, x ∈ A → x = a.val
  reachable :
    ∀ x ∈ T, ∃ p : SimpleGraph.Walk G a.val x, ∀ z ∈ SimpleGraph.Walk.support p, z ∈ T
  free : ∀ D ⊆ T, a.val ∈ D → D.Finite → IsFreeAfterDeleting G A B D

private lemma IsSafeRegion.singleton (a : A) (b : IsFree G A B) : IsSafeRegion G A B a { a.val }
    where
  root := rfl
  only := fun _ hx _ => hx
  reachable := by
    rintro x (rfl : x = a.val)
    exact ⟨.nil, by simp⟩
  free := fun D hD _ _ =>
    b.induce_compl_of_subset_sources D (hD.trans (Set.singleton_subset_iff.mpr a.property))

lemma IsFree.exists_maximal_safeRegion (h : IsFree G A B) (a : A) :
    ∃ T, Maximal (IsSafeRegion G A B a) T := by
  have ⟨T, _, j⟩ :=
    zorn_subset_nonempty ({T | IsSafeRegion G A B a T})
      (fun c hc chain hne => by
        have ⟨s, g⟩ := hne
        refine ⟨_, ?_, fun _ e => Set.subset_sUnion_of_mem e⟩
        refine ⟨Set.subset_sUnion_of_mem g (hc g).root, ?_, ?_, ?_⟩
        · rintro x ⟨t, e, hx⟩
          exact (hc e).only _ hx
        · rintro x ⟨t, e, hx⟩
          have ⟨p, i⟩ := (hc e).reachable x hx
          exact ⟨p, fun z hz => Set.subset_sUnion_of_mem e (i z hz)⟩
        · intro D k ha f
          have ⟨t, e, d⟩ :=
            chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ⟨s, g⟩ f k
          exact (hc e).free D d ha f)
      _ (IsSafeRegion.singleton a h)
  exact ⟨T, j⟩

lemma IsSafeRegion.exists_finite_obstruction_of_adj {T : Set V} {a : A}
    (c : Maximal (IsSafeRegion G A B a) T) {u x : V} (m : u ∈ T) (d : G.Adj u x) (j : x ∉ T)
    (q : x ∉ A) : ∃ F ⊆ T, F.Finite ∧ a.val ∈ F ∧ ¬IsFreeAfterDeleting G A B (insert x F) := by
  have ⟨g, o⟩ := c
  by_contra! n
  apply j
  apply o (y := insert x T) _ (subset_insert _ _) (Set.mem_insert _ _)
  refine ⟨mem_insert_of_mem _ g.root, ?_, ?_, ?_⟩
  · rintro z (rfl | hz) hzA
    · exact (q hzA).elim
    · exact g.only z hz hzA
  · rintro z (rfl | hz)
    · have ⟨p, i⟩ := g.reachable u m
      refine ⟨p.concat d, ?_⟩
      intro y f
      rw [Walk.support_concat] at f
      grind (splits := 3)
    · have ⟨p, i⟩ := g.reachable z hz
      exact ⟨p, fun y f => mem_insert_of_mem _ (i y f)⟩
  · intro D l ha k
    by_cases b : x ∈ D
    · have e : a.val ∈ D \ { x } := ⟨ha, fun he => j (he ▸ g.root)⟩
      have h :=
        n _
          (by
            intro y f
            exact (l f.left).resolve_left f.right)
          k.sdiff e
      rwa [insert_sdiff_singleton, insert_eq_of_mem b] at h
    · apply g.free D _ ha k
      intro y f
      exact (l f).resolve_left (fun he => b (he ▸ f))

private lemma avoids_of_exit_separation {Q T : Set V} (hb : Disjoint Q B)
    (d :
      ∀ x ∈ Q,
        ∀ y ∉ Q,
          G.Adj x y →
            ∀ b ∈ B,
              ∀ w : SimpleGraph.Walk G y b,
                (∀ z ∈ SimpleGraph.Walk.support w, z ∉ Q) →
                  ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T)
    {a b : V} (w : SimpleGraph.Walk G a b) (i : b ∈ B)
    (k : ∀ z ∈ SimpleGraph.Walk.support w, z ∉ T) :
    ∀ z ∈ SimpleGraph.Walk.support w, z ∉ Q := by
  induction w with
  | nil => simpa using (fun h => Set.disjoint_left.mp hb h i)
  | @cons x y b hxy w
    ih =>
    have e := ih i (fun z f => k z (List.mem_cons_of_mem _ f))
    have g : x ∉ Q := by
      intro g
      have ⟨z, f, j⟩ := d x g y (e y w.start_mem_support) hxy b i w e
      exact (fun z f => k z (List.mem_cons_of_mem _ f)) z f j
    first
    | omega
    | grind (splits := 2)

lemma separates_of_exit_separation {Q T : Set V} (hb : Disjoint Q B)
    (c :
      ∀ x ∈ Q,
        ∀ y ∉ Q,
          G.Adj x y →
            ∀ b ∈ B,
              ∀ w : SimpleGraph.Walk G y b,
                (∀ z ∈ SimpleGraph.Walk.support w, z ∉ Q) →
                  ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T)
    (e :
      ∀ a ∈ A \ Q,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b,
            (∀ z ∈ SimpleGraph.Walk.support w, z ∉ Q) →
              ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T) :
    ∀ a ∈ A,
      ∀ b ∈ B, ∀ w : SimpleGraph.Walk G a b, ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T := by
  intro a ha b f w
  by_contra! h
  have d := avoids_of_exit_separation hb c w f h
  have ⟨z, g, i⟩ := e a ⟨ha, d a w.start_mem_support⟩ b f w d
  exact h z g i

lemma IsFree.exists_augmentation_of_missed_source [DecidableEq V] (W : IsFree G A B)
    (M : Set (Finset V)) (S : M ⊆ pathSupports G A B) (Q : M.Pairwise Disjoint) {x : V}
    (T : x ∈ A) (r : ∀ s ∈ M, x ∉ s) :
    ∃ D F : Finset (Finset V),
      ↑D ⊆ M ∧
        ↑F ⊆ pathSupports G A B ∧
          (F : Set (Finset V)).Pairwise Disjoint ∧
            (∀ d ∈ M, d ∉ D → ∀ s ∈ F, Disjoint d s) ∧ D.card < F.card := by
  by_contra! e
  choose a ha b hb p hp he using (fun (i : M) => S i.property)
  have mem (i : M) (z : V) : z ∈ SimpleGraph.Walk.support (p i) ↔ z ∈ i.val := by
    rw [← he, List.mem_toFinset]
  have P (s) (I : s ∈ M) : s.Nonempty := by
    let i : M := ⟨s, I⟩
    exact ⟨a i, (mem i _).mp (p i).start_mem_support⟩
  have ⟨f, Y⟩ :=
    exists_selection_of_finite_hitting _ M Q
      (exists_selection_hitting_finite_subfamily _ M S P Q e
        (exists_packing_separator_on_finset PaperLib.Menger.FiniteCase.finiteMenger G A B))
  let t (i : M) := (f i).val
  let q (i : M) := (p i).takeUntil _ ((mem i _).mpr (f i).property)
  have ⟨i, hit⟩ :=
    W.exists_mem_support_of_separating_walks q ha
      (fun {i j} ne =>
        Set.disjoint_left.mpr fun _ h k =>
          Finset.disjoint_left.mp (Q i.property j.property (fun e => ne (Subtype.ext e)))
            ((mem i _).mp ((p i).support_takeUntil_subset_support _ h))
            ((mem j _).mp ((p j).support_takeUntil_subset_support _ k)))
      (by
        intro u N v U w L
        have ⟨i, hi⟩ := Y ⟨_, u, N, v, U, w, L, rfl⟩
        exact ⟨t i, List.mem_toFinset.mp hi, i, rfl⟩)
      T
  exact r i i.property ((mem i _).mp ((p i).support_takeUntil_subset_support _ hit))
open Cardinal Order Set

section
variable {α : Type z} [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α]

lemma isClub_diagonalInter (j : Cardinal.aleph0 < cof α) (C : α → Set α)
    (e : ∀ i, IsClub (C i)) : IsClub {x | ∀ i < x, x ∈ C i} := by
  constructor
  · have m : {x | ∀ i < x, x ∈ C i} = ⋂ i, (Iic i ∪ C i) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_Iic]
      grind (splits := 3)
    rw [m]
    exact .iInter fun i => (DirSupClosed.Iic i).union (e i).dirSupClosed
  · intro a
    have : Nonempty α := ⟨a⟩
    let := WellFoundedLT.toOrderBot α
    let := WellFoundedLT.conditionallyCompleteLinearOrderBot α
    have d (x : α) : IsClub (⋂ i : Iio x, C i) := by
      apply IsClub.iInter (ι := ↥(Iio x)) j.ne' _ (fun i => e i.val)
      simp
    choose f hf hge using fun x => (d x).isCofinal x
    let g : ℕ → α := Nat.rec a (fun _ x => f x)
    have mono := monotone_nat_of_le_succ (fun n => hge (g n))
    have b : BddAbove (Set.range g) := by
      refine .of_not_isCofinal fun hg => (Order.cof_le hg).not_gt (j.trans_le' ?_)
      simpa using mk_range_le_lift (f := g)
    refine ⟨_, ?_, le_csSup b ⟨0, rfl⟩⟩
    intro i hi
    obtain ⟨_, ⟨k, rfl⟩, l⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) hi
    apply (e i).isLUB_mem (t := Set.range (fun n => g (k + n + 1))) _ (Set.range_nonempty _)
    · apply (isLUB_csSup (Set.range_nonempty g) b).of_isCofinalFor
      · rintro _ ⟨n, rfl⟩
        exact ⟨k + n + 1, rfl⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, mono (show n ≤ k + n + 1 by omega)⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_iInter.mp (hf _) ⟨i, l.trans_le (mono (by omega))⟩

lemma exists_stationary_fiber_of_regressive (b : Cardinal.aleph0 < cof α) {S : Set α}
    (e : IsStationary S) (f : S → α) (d : ∀ s, f s < s.val) :
    ∃ i, IsStationary {x | ∃ s : S, s.val = x ∧ f s = i} := by
  by_contra! h
  choose C hc hd using fun i => not_isStationary_iff.mp (h i)
  have ⟨x, c, a⟩ := e (isClub_diagonalInter b C hc)
  let s : S := ⟨x, c⟩
  exact Set.disjoint_left.mp (hd _) ⟨s, rfl, rfl⟩ (a _ (d s))
end

end
end Web
end PaperLib.Menger
end

end
