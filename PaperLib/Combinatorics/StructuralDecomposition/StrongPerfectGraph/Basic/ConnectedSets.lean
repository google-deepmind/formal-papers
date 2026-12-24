/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs

/-!
# Small facts about connected sets

This file collects facts about connected and anticonnected sets of vertices: single vertices and
pairs, isolated vertices, growing the set, and reachability inside a set.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Two distinct nonadjacent vertices do not form a connected set. -/
theorem not_connectedSet_pair {W : Type*} {H : SimpleGraph W} {a b : W} (hab : a ≠ b)
    (hn : ¬ H.Adj a b) : ¬ ConnectedSet H {a, b} := by
  intro hc
  obtain ⟨w⟩ := hc ⟨a, by simp⟩ ⟨b, by simp⟩
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart {⟨a, by simp⟩} rfl (by simpa using hab.symm)
  rw [Set.mem_singleton_iff] at hd hd'
  have hadj := d.adj
  rw [hd, SimpleGraph.induce_adj] at hadj
  rcases d.snd.property with h | h
  · exact hd' (Subtype.ext h)
  · exact hn (h ▸ hadj)

/-- A set with one vertex is anticonnected. -/
theorem anticonnectedSet_singleton {V : Type*} {G : SimpleGraph V} (x : V) :
    AnticonnectedSet G ({x} : Set V) := by
  intro a b
  have h : a = b := Subtype.ext (a.property.trans b.property.symm)
  rw [h]

/-- Two vertices of a connected set can reach each other inside every larger set. -/
theorem ConnectedSet.reachable_of_subset {V : Type*} (Γ : SimpleGraph V) {S S' : Set V} (hSS' :
    S ⊆ S')
    (hS : ConnectedSet Γ S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (ha' : a ∈ S') (hb' : b ∈ S') :
    (Γ.induce S').Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ :=
  (hS ⟨a, ha⟩ ⟨b, hb⟩).map
    ({ toFun := fun z => ⟨(z : V), hSS' z.property⟩, map_rel' := fun h => h } :
      Γ.induce S →g Γ.induce S')

/-- Walking inside `C ⊆ P ∪ Q` from a vertex of `P` can never leave `P`, when `P` is
anticomplete to `Q`. -/
theorem mem_of_walk_of_anticomplete {V : Type*} {G : SimpleGraph V} {P Q C : Set V} (hPQ :
    G.IsAntiCompleteBetween P Q) (hsub : C ⊆ P ∪ Q) :
    ∀ {a b : ↥C}, (G.induce C).Walk a b → (a : V) ∈ P → (b : V) ∈ P := by
  intro a b w
  induction w with
  | nil => exact id
  | @cons x y _ hadj _ ih =>
      intro hx
      refine ih ?_
      have hadj' : G.Adj (x : V) (y : V) := hadj
      rcases hsub y.property with hy | hy
      · exact hy
      · exact absurd hadj' (hPQ hx hy)

/-- Two vertices that reach each other inside a set also reach each other inside every larger set.
-/
theorem reachable_induce_mono {V : Type*} {G : SimpleGraph V} {S X : Set V} (hSX : S ⊆ X) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hr : (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce X).Reachable ⟨x, hSX hx⟩ ⟨y, hSX hy⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun z => ⟨z.val, hSX z.property⟩, fun {_ _} hab => hab⟩ : (G.induce S) →g (G.induce X)) p⟩

/-- A singleton is connected. -/
theorem connectedSet_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    ConnectedSet G ({v} : Set V) := by
  intro a b
  exact (Subtype.ext (a.property.trans b.property.symm) ▸ SimpleGraph.Reachable.refl a)

/-- Two nonadjacent vertices form an anticonnected set. -/
theorem anticonnectedSet_pair {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : ¬ G.Adj x y) :
    AnticonnectedSet G ({x, y} : Set V) := by
  intro u v
  by_cases huv : u = v
  · subst v; exact SimpleGraph.Reachable.refl u
  · refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
      ((SimpleGraph.compl_adj G u v).2 ⟨fun he => huv (Subtype.ext he), ?_⟩))
    have huM := u.property; have hvM := v.property
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huM hvM
    rcases huM with hu | hu <;> rcases hvM with hv | hv
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv
    · simpa [hu, hv] using hxy
    · simpa [hu, hv] using fun h => hxy h.symm
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv

/-- A vertex without neighbours reaches only itself. -/
theorem eq_of_reachable_isolated {W : Type*} {H : SimpleGraph W} {a b : W}
    (hiso : ∀ z, ¬ H.Adj a z) (h : H.Reachable a b) : a = b := by
  obtain ⟨wk⟩ := h
  cases wk with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (hiso _)

/-- If no edge of `H` leaves `E` inside `D`, a walk of `H|D` starting in `E` stays in `E`. -/
theorem mem_of_walk_of_closed {V : Type*} {H : SimpleGraph V} {D E : Set V}
    (hclosed : ∀ a ∈ E, ∀ b ∈ D, H.Adj a b → b ∈ E)
    {x y : ↥D} (p : (H.induce D).Walk x y) (hx : (x : V) ∈ E) : (y : V) ∈ E := by
  revert hx
  induction p with
  | nil => exact id
  | @cons a b _ hab _ ih => exact fun ha => ih (hclosed _ ha _ b.property hab)

/-- A vertex of `X` with no neighbours in `X` forms a singleton component of `X`. -/
theorem isComponent_singleton_of_isolated {V : Type*} {H : SimpleGraph V} {X : Set V} {z : V}
    (hzX : z ∈ X) (hiso : ∀ x ∈ X, ¬ H.Adj z x) :
    IsComponent H X ({z} : Set V) := by
  refine ⟨Set.singleton_subset_iff.mpr hzX, ?_, ?_⟩
  · intro a b
    have hab : a = b := Subtype.ext (by simpa using a.property.trans b.property.symm)
    rw [hab]
  · intro D hzD hDX hDcon
    apply Set.Subset.antisymm
    · intro y hyD
      have hr := hDcon ⟨z, hzD rfl⟩ ⟨y, hyD⟩
      have heq : (⟨z, hzD rfl⟩ : ↥D) = ⟨y, hyD⟩ :=
        eq_of_reachable_isolated
          (H := H.induce D)
          (fun q h => hiso q.val (hDX q.property) h) hr
      simpa using (congrArg Subtype.val heq).symm
    · exact hzD

/-- **A connected set contained in the union of two anticomplete sets lies inside one of
them.** -/
theorem connectedSet_subset_of_anticomplete {V : Type*} {G : SimpleGraph V} {P Q C : Set V} (hPQ :
    G.IsAntiCompleteBetween P Q)
    (hC : ConnectedSet G C) (hsub : C ⊆ P ∪ Q) {x : V} (hx : x ∈ C) (hxP : x ∈ P) :
    C ⊆ P :=
  fun _ hy => mem_of_walk_of_anticomplete hPQ hsub (hC ⟨x, hx⟩ ⟨_, hy⟩).some hxP

/-- A set containing two distinct vertices one of which has no neighbour inside it is not
connected. -/
theorem not_connectedSet_of_isolated {W : Type*} {H : SimpleGraph W} {X : Set W} {a b : W}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hiso : ∀ z ∈ X, ¬ H.Adj a z) :
    ¬ ConnectedSet H X := by
  intro h
  have h' : (⟨a, ha⟩ : ↥X) = ⟨b, hb⟩ :=
    eq_of_reachable_isolated (fun z hz => hiso z.val z.property hz) (h ⟨a, ha⟩ ⟨b, hb⟩)
  exact hab (congrArg Subtype.val h')

/-- If `D ⊆ S ∪ T`, the sets `S` and `T` are complete to each other, and `D` meets both `S` and `T`,
then `D` is not anticonnected. In the complement there is no edge from `S` to `T`, so a walk of the
complement inside `D` that starts in `S` never reaches `T`. -/
theorem not_anticonnectedSet_of_meets {V : Type*} {G : SimpleGraph V} {S T D : Set V}
    (hsub : D ⊆ S ∪ T) (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    {a b : V} (haD : a ∈ D) (haS : a ∈ S) (hbD : b ∈ D) (hbT : b ∈ T) :
    ¬ AnticonnectedSet G D := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨a, haD⟩ ⟨b, hbD⟩
  have hstay : ∀ u ∈ S, ∀ v ∈ D, Gᶜ.Adj u v → v ∈ S := by
    intro u hu v hv hadj
    rcases hsub hv with h | h
    · exact h
    · exact absurd (hc u hu v h) hadj.2
  exact G.irrefl (hc b (mem_of_walk_of_closed hstay p haS) b hbT)

/-! ### Reachability inside a prescribed set of vertices -/

/-- `ReachableIn H X a b` says that `a` and `b` lie in `X` and are joined by a walk of `H` whose
vertices all lie in `X`. -/
@[expose] def ReachableIn (H : SimpleGraph W) (X : Set W) (a b : W) : Prop :=
  ∃ (ha : a ∈ X) (hb : b ∈ X), (H.induce X).Reachable ⟨a, ha⟩ ⟨b, hb⟩

section ReachableIn

variable {H : SimpleGraph W} {X : Set W} {a b c : W}

/-- The first vertex lies in `X`. -/
theorem ReachableIn.mem_left (h : ReachableIn H X a b) : a ∈ X := by
  obtain ⟨ha, -, -⟩ := h; exact ha

/-- The second vertex lies in `X`. -/
theorem ReachableIn.mem_right (h : ReachableIn H X a b) : b ∈ X := by
  obtain ⟨-, hb, -⟩ := h; exact hb

/-- Every vertex of `X` reaches itself inside `X`. -/
theorem ReachableIn.refl (ha : a ∈ X) : ReachableIn H X a a :=
  ⟨ha, ha, SimpleGraph.Reachable.refl _⟩

/-- Reaching inside `X` is symmetric. -/
theorem ReachableIn.symm (h : ReachableIn H X a b) : ReachableIn H X b a := by
  obtain ⟨ha, hb, hr⟩ := h
  exact ⟨hb, ha, hr.symm⟩

/-- Reaching inside `X` is transitive. -/
theorem ReachableIn.trans (h₁ : ReachableIn H X a b) (h₂ : ReachableIn H X b c) :
    ReachableIn H X a c := by
  obtain ⟨ha, hb, hr₁⟩ := h₁
  obtain ⟨hb', hc, hr₂⟩ := h₂
  exact ⟨ha, hc, hr₁.trans hr₂⟩

/-- Two adjacent vertices of `X` reach each other inside `X`. -/
theorem ReachableIn.of_adj (ha : a ∈ X) (hb : b ∈ X) (hadj : H.Adj a b) : ReachableIn H X a b :=
  ⟨ha, hb, SimpleGraph.Adj.reachable hadj⟩

end ReachableIn

end PaperLib.PerfectGraph
