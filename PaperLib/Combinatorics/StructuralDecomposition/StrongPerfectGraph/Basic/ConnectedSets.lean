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

This file collects facts about connected and anticonnected sets of vertices. The first part is about
reaching a vertex from another one inside a given set. The second part is about single vertices and
pairs, isolated vertices, and neighbours inside a connected set.

## Main definitions

* `ReachableIn`: two vertices of a set are joined by a walk inside the set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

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

/-- In the cycle on five vertices, `0` reaches `2` inside `{0, 1, 2}`, along the path `0-1-2`. -/
example : ReachableIn (SimpleGraph.cycleGraph 5) {0, 1, 2} 0 2 :=
  (ReachableIn.of_adj (b := 1) (by simp) (by simp) (by decide)).trans
    (ReachableIn.of_adj (by simp) (by simp) (by decide))

/-- Vertices that reach each other inside `X` also do so in a larger graph and inside a larger
set. -/
theorem ReachableIn.mono {K : SimpleGraph W} {Y : Set W} (hHK : H ≤ K) (hXY : X ⊆ Y)
    (h : ReachableIn H X a b) : ReachableIn K Y a b := by
  obtain ⟨ha, hb, hr⟩ := h
  exact ⟨hXY ha, hXY hb,
    (hr.map (H.induceHomOfLE hXY).toHom).mono (SimpleGraph.comap_monotone _ hHK)⟩

/-- Any two vertices of a connected subset of `X` reach each other inside `X`. -/
theorem ConnectedSet.reachableIn {C : Set W} (hC : ConnectedSet H C) (hCX : C ⊆ X) (ha : a ∈ C)
    (hb : b ∈ C) : ReachableIn H X a b :=
  .mono le_rfl hCX ⟨ha, hb, hC ⟨a, ha⟩ ⟨b, hb⟩⟩

/-- If any two vertices of `X` reach each other inside `X`, then `X` is connected. -/
theorem connectedSet_of_forall_reachableIn (h : ∀ a ∈ X, ∀ b ∈ X, ReachableIn H X a b) :
    ConnectedSet H X :=
  fun a b => (h a a.property b b.property).choose_spec.choose_spec

/-- If every vertex of `X` reaches `b` inside `X`, then `X` is connected. -/
theorem connectedSet_of_reachableIn (h : ∀ a ∈ X, ReachableIn H X a b) : ConnectedSet H X :=
  connectedSet_of_forall_reachableIn fun a ha c hc => (h a ha).trans (h c hc).symm

/-- If `a` reaches `b` inside `X`, and `C` contains `a` but not `b`, then some edge inside `X`
leaves `C`. -/
theorem ReachableIn.exists_adj_of_mem_of_notMem {C : Set W} (h : ReachableIn H X a b) (ha : a ∈ C)
    (hb : b ∉ C) : ∃ c ∈ X, c ∈ C ∧ ∃ d ∈ X, d ∉ C ∧ H.Adj c d := by
  obtain ⟨_, _, ⟨p⟩⟩ := h
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart {z | (z : W) ∈ C} ha hb
  exact ⟨_, d.fst.property, hd, _, d.snd.property, hd', d.adj⟩

/-- If no edge inside `X` leaves `C`, then every vertex that a vertex of `C` reaches inside `X` lies
in `C`. -/
theorem ReachableIn.mem_of_closed {C : Set W} (h : ReachableIn H X a b)
    (hC : ∀ c ∈ C, ∀ d ∈ X, H.Adj c d → d ∈ C) (ha : a ∈ C) : b ∈ C := by
  by_contra hb
  obtain ⟨c, -, hc, d, hdX, hd, hcd⟩ := h.exists_adj_of_mem_of_notMem ha hb
  exact hd (hC c hc d hdX hcd)

/-- Let `a` and `b` reach each other inside `X`, and let `a` lie outside `D`. Then they reach each
other inside `X \ D`, or `a` reaches a neighbour of `D` inside `X \ D`. -/
theorem ReachableIn.sdiff_or_exists_adj {D : Set W} (h : ReachableIn H X a b) (ha : a ∉ D) :
    ReachableIn H (X \ D) a b ∨ ∃ c, ReachableIn H (X \ D) a c ∧ ∃ d ∈ D, H.Adj c d := by
  refine or_iff_not_imp_left.mpr fun hab => ?_
  obtain ⟨c, -, hc, d, hdX, hd, hcd⟩ := h.exists_adj_of_mem_of_notMem
    (C := {c | ReachableIn H (X \ D) a c}) (ReachableIn.refl ⟨h.mem_left, ha⟩) hab
  exact ⟨c, hc, d, by_contra fun hdD =>
    hd (ReachableIn.trans hc (.of_adj hc.mem_right ⟨hdX, hdD⟩ hcd)), hcd⟩

/-- Let `a` and `b` reach each other inside `X`, and let `b` lie in `D`. Then `a` reaches a vertex
of `D` inside `X` without passing through any other vertex of `D`. -/
theorem ReachableIn.exists_first_mem {D : Set W} (h : ReachableIn H X a b) (hb : b ∈ D) :
    ∃ d ∈ X ∩ D, ReachableIn H (insert d (X \ D)) a d := by
  by_cases ha : a ∈ D
  · exact ⟨a, ⟨h.mem_left, ha⟩, .refl (Set.mem_insert _ _)⟩
  obtain ⟨c, -, hc, d, hdX, hd, hcd⟩ := h.exists_adj_of_mem_of_notMem
    (C := {c | ReachableIn H (X \ D) a c}) (.refl ⟨h.mem_left, ha⟩) fun h => h.mem_right.2 hb
  have hc' := ReachableIn.mono le_rfl (Set.subset_insert d (X \ D)) hc
  exact ⟨d, ⟨hdX, by_contra fun hdD => hd (hc.trans (.of_adj hc.mem_right ⟨hdX, hdD⟩ hcd))⟩,
    hc'.trans (.of_adj hc'.mem_right (Set.mem_insert _ _) hcd)⟩

/-- Let `f` map the vertices of `A` into `X` so that adjacent vertices of `A` go to vertices that
reach each other inside `X`. If `x` and `y` reach each other inside `A`, then their images reach
each other inside `X`. -/
theorem ReachableIn.map {U : Type*} {K : SimpleGraph U} {A : Set U} {x y : U}
    (h : ReachableIn K A x y) (f : U → W) (hmem : ∀ z ∈ A, f z ∈ X)
    (hedge : ∀ z ∈ A, ∀ w ∈ A, K.Adj z w → ReachableIn H X (f z) (f w)) :
    ReachableIn H X (f x) (f y) :=
  (h.mem_of_closed (C := {z | z ∈ A ∧ ReachableIn H X (f x) (f z)})
    (fun c hc d hd hcd => ⟨hd, hc.2.trans (hedge c hc.1 d hd hcd)⟩)
    ⟨h.mem_left, .refl (hmem x h.mem_left)⟩).2

/-- Vertices that reach each other inside `X` are joined by a walk whose vertices all lie in `X`. -/
theorem ReachableIn.exists_walk (h : ReachableIn H X a b) :
    ∃ p : H.Walk a b, ∀ t ∈ p.support, t ∈ X := by
  obtain ⟨_, _, ⟨p⟩⟩ := h
  refine ⟨p.map (⟨(↑), id⟩ : H.induce X →g H), fun t ht => ?_⟩
  rw [SimpleGraph.Walk.support_map] at ht
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp ht
  exact z.property

end ReachableIn

/-! ### Connected and anticonnected sets -/

variable {V : Type*} {G : SimpleGraph V}

/-- A set with one vertex is connected. -/
theorem connectedSet_singleton (G : SimpleGraph V) (v : V) : ConnectedSet G ({v} : Set V) :=
  SimpleGraph.Preconnected.of_subsingleton

/-- A connected set of `G` is anticonnected in `Ḡ`. -/
theorem ConnectedSet.anticonnectedSet_compl {S : Set V} (h : ConnectedSet G S) :
    AnticonnectedSet Gᶜ S := by
  rwa [AnticonnectedSet, compl_compl]

/-- A set with one vertex is anticonnected. -/
theorem anticonnectedSet_singleton (x : V) : AnticonnectedSet G ({x} : Set V) :=
  connectedSet_singleton Gᶜ x

/-- Two nonadjacent vertices form an anticonnected set. -/
theorem anticonnectedSet_pair {x y : V} (hxy : ¬ G.Adj x y) :
    AnticonnectedSet G ({x, y} : Set V) := by
  rcases eq_or_ne x y with rfl | hne
  · simpa using anticonnectedSet_singleton x
  · exact (SimpleGraph.induce_pair_connected_of_adj (G := Gᶜ) ⟨hne, hxy⟩).preconnected

/-- Two sets that are complete to each other in `G` are anticomplete to each other in `Gᶜ`. -/
theorem anticomplete_compl_of_complete {S T : Set V} (h : G.IsCompleteBetween S T) :
    Gᶜ.IsAntiCompleteBetween S T :=
  fun _ hx _ hy hadj => hadj.2 (h hx hy)

/-- If a connected set is contained in the union of two anticomplete sets `P` and `Q` and meets `P`,
then it is contained in `P`. -/
theorem connectedSet_subset_of_anticomplete {P Q C : Set V} (hPQ : G.IsAntiCompleteBetween P Q)
    (hC : ConnectedSet G C) (hsub : C ⊆ P ∪ Q) {x : V} (hx : x ∈ C) (hxP : x ∈ P) : C ⊆ P :=
  fun _ hy => (hC.reachableIn subset_rfl hx hy).mem_of_closed
    (fun _ ha _ hb hab => (hsub hb).resolve_right fun hbQ => hPQ ha hbQ hab) hxP

/-- In a connected set, a vertex has a neighbour in the set as soon as the set has another vertex.
-/
theorem ConnectedSet.exists_adj {S : Set V} (hS : ConnectedSet G S) {u w : V} (hu : u ∈ S)
    (hw : w ∈ S) (hne : u ≠ w) : ∃ v ∈ S, G.Adj u v := by
  obtain ⟨_, -, rfl, v, hv, -, huv⟩ :=
    (hS.reachableIn subset_rfl hu hw).exists_adj_of_mem_of_notMem (C := {u}) rfl hne.symm
  exact ⟨v, hv, huv⟩

/-- A set containing two distinct vertices one of which has no neighbour inside it is not
connected. -/
theorem not_connectedSet_of_isolated {W : Type*} {H : SimpleGraph W} {X : Set W} {a b : W}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hiso : ∀ z ∈ X, ¬ H.Adj a z) :
    ¬ ConnectedSet H X :=
  fun h => let ⟨v, hv, hav⟩ := h.exists_adj ha hb hab; hiso v hv hav

/-- A vertex without neighbours in a connected set `A` with at least two vertices is not in `A`. -/
theorem ConnectedSet.notMem_of_vertexAnticomplete {A : Set V} {a b v : V} (hA : ConnectedSet G A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hv : VertexAnticomplete G v A) : v ∉ A := fun hvA =>
  (eq_or_ne v a).elim (fun h => not_connectedSet_of_isolated hvA hb (h ▸ hab) hv hA)
    fun h => not_connectedSet_of_isolated hvA ha h hv hA

/-- A set that is not connected is nonempty. -/
theorem nonempty_of_not_connected {A : Set V} (h : ¬ ConnectedSet G A) : A.Nonempty :=
  by_contra fun hA => h fun p => (hA ⟨p, p.property⟩).elim

/-- Two distinct nonadjacent vertices do not form a connected set. -/
theorem not_connectedSet_pair {W : Type*} {H : SimpleGraph W} {a b : W} (hab : a ≠ b)
    (hn : ¬ H.Adj a b) : ¬ ConnectedSet H {a, b} :=
  not_connectedSet_of_isolated (Or.inl rfl) (Or.inr rfl) hab (by simpa using hn)

/-- In an anticonnected set, a vertex has a nonneighbour in the set as soon as the set has another
vertex. -/
theorem AnticonnectedSet.exists_not_adj {S : Set V} (hS : AnticonnectedSet G S) {u w : V}
    (hu : u ∈ S) (hw : w ∈ S) (hne : u ≠ w) : ∃ v ∈ S, v ≠ u ∧ ¬ G.Adj u v :=
  let ⟨v, hv, hadj⟩ := hS.exists_adj (G := Gᶜ) hu hw hne
  ⟨v, hv, Ne.symm hadj.1, hadj.2⟩

/-- A vertex of an anticonnected set is not complete to the rest of the set, unless the rest is
empty. -/
theorem AnticonnectedSet.not_vertexComplete_sdiff_singleton {S : Set V} (hS : AnticonnectedSet G S)
    {u : V} (hu : u ∈ S) (hne : (S \ {u}).Nonempty) : ¬ VertexComplete G u (S \ {u}) := by
  obtain ⟨w, hw, hwu⟩ := hne
  obtain ⟨v, hv, hvu, hadj⟩ := hS.exists_not_adj hu hw (Ne.symm hwu)
  exact fun h => hadj (h v ⟨hv, hvu⟩)

/-- If `D ⊆ S ∪ T`, the sets `S` and `T` are complete to each other, and `D` meets both `S` and `T`,
then `D` is not anticonnected. In the complement there is no edge from `S` to `T`, so a walk of the
complement inside `D` that starts in `S` never reaches `T`. -/
theorem not_anticonnectedSet_of_meets {S T D : Set V} (hsub : D ⊆ S ∪ T)
    (hc : G.IsCompleteBetween S T) {a b : V} (haD : a ∈ D) (haS : a ∈ S) (hbD : b ∈ D)
    (hbT : b ∈ T) : ¬ AnticonnectedSet G D :=
  fun h => G.irrefl (hc (connectedSet_subset_of_anticomplete (anticomplete_compl_of_complete hc) h
    hsub haD haS hbD) hbT)

/-- The union of two nonempty anticomplete sets is anticonnected. -/
theorem anticonnectedSet_union_of_anticomplete {P Q : Set V} (hPQ : G.IsAntiCompleteBetween P Q)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) : AnticonnectedSet G (P ∪ Q) := by
  obtain ⟨p, hp⟩ := hPne
  obtain ⟨q, hq⟩ := hQne
  have hreach : ∀ x ∈ P, ∀ y ∈ Q, ReachableIn Gᶜ (P ∪ Q) x y := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · exact .refl (Or.inl hx)
    · exact .of_adj (Or.inl hx) (Or.inr hy) ⟨hne, hPQ hx hy⟩
  exact connectedSet_of_reachableIn (b := q) fun x hx =>
    hx.elim (hreach x · q hq) fun hx => (hreach p hp x hx).symm.trans (hreach p hp q hq)

end PaperLib.PerfectGraph
