/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Menger.SplitNetwork
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# From routes in the network to walks in the graph

To prove the two-vertex form of Menger's theorem with flows, each vertex `x` is split into an
in-copy and an out-copy joined by an internal arc, and each edge `xy` gives an arc from the out-copy
of `x` to the in-copy of `y`. A route of arcs from the out-copy of `u` to the in-copy of `v`, using
only arcs of positive capacity, gives a walk from `u` to `v` in the graph. This file proves this and
records which vertices the walk visits: `u` and the targets of the edge arcs of the route.

## Main definitions

* `edgeTargets`: the targets of the edge arcs

## Main results

* `exists_walk_of_route`: the walk

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The list of target vertices `y` of the graph-edge arcs `.inr (x, y)` occurring in a route
of the vertex-split network. -/
@[expose] def edgeTargets {U : Type*} : List (SplitArc U) → List U
  | [] => []
  | .inl _ :: r => edgeTargets r
  | .inr xy :: r => xy.2 :: edgeTargets r

/-- The empty route has no edge targets. -/
@[simp] theorem edgeTargets_nil {U : Type*} : edgeTargets ([] : List (SplitArc U)) = [] := rfl
/-- An internal arc adds no edge target. -/
@[simp] theorem edgeTargets_split {U : Type*} (x : U) (r : List (SplitArc U)) :
    edgeTargets (Sum.inl x :: r) = edgeTargets r := rfl
/-- The edge arc from `x` to `y` adds the target `y`. -/
@[simp] theorem edgeTargets_edge {U : Type*} (x y : U) (r : List (SplitArc U)) :
    edgeTargets (Sum.inr (x, y) :: r) = y :: edgeTargets r := rfl

/-- Predicate expressing that an arc of the vertex-split network is valid in `G`: always true
for vertex-split arcs `.inl x`, and adjacency `G.Adj xy.1 xy.2` for edge arcs `.inr xy`. -/
private def Usable {U : Type*} (G : SimpleGraph U) : SplitArc U → Prop
  | .inl _ => True
  | .inr xy => G.Adj xy.1 xy.2

/-- Singleton base case for `route_list_data`. -/
private theorem route_list_data_singleton
    {U : Type*} (G : SimpleGraph U) {u v : U} {a : SplitArc U}
    (hfirst : ∃ a', ([a] : List (SplitArc U)).head? = some a' ∧ splitTail a' = (u, true))
    (hlast : ∃ a', ([a] : List (SplitArc U)).getLast? = some a' ∧ splitHead a' = (v, false))
    (hcap : ∀ x ∈ ([a] : List (SplitArc U)), Usable G x) :
    (u :: edgeTargets [a]).head? = some u ∧
    (u :: edgeTargets [a]).getLast? = some v ∧
    (u :: edgeTargets [a]).IsChain G.Adj ∧
    ∀ w ∈ u :: edgeTargets [a], w ≠ u → w ≠ v → Sum.inl w ∈ ([a] : List (SplitArc U)) := by
  obtain ⟨a', ha', htail⟩ := hfirst
  simp only [List.head?_singleton, Option.some.injEq] at ha'
  subst a'
  obtain ⟨a', ha', hhead⟩ := hlast
  simp only [List.getLast?_singleton, Option.some.injEq] at ha'
  subst a'
  cases a with
  | inl x =>
      have := congrArg Prod.snd htail
      simp [splitTail] at this
  | inr xy =>
      rcases xy with ⟨x, y⟩
      have hxu : x = u := congrArg Prod.fst htail
      have hyv : y = v := congrArg Prod.fst hhead
      subst x
      subst y
      have hadj : G.Adj u v := by
        have hc := hcap (Sum.inr (u, v)) (by simp)
        simpa [Usable] using hc
      refine ⟨by simp, by simp, ?_, ?_⟩
      · simpa using hadj
      · intro w hw hwu hwv
        simp only [edgeTargets_edge, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact (hwu rfl).elim
        · simp only [edgeTargets_nil, List.not_mem_nil, or_false] at hw
          exact (hwv hw).elim

/-- A nonempty usable route from `(u, true)` to `(v, false)` induces a `G`-chain from `u` to `v`
whose internal vertices all appear as internal arcs in the route. -/
private theorem route_list_data
    {U : Type*} [Finite U] (G : SimpleGraph U) (u v : U) :
    ∀ ρ : List (SplitArc U),
      ρ ≠ [] →
      (∃ a, ρ.head? = some a ∧ splitTail a = (u, true)) →
      (∃ a, ρ.getLast? = some a ∧ splitHead a = (v, false)) →
      (∀ ab ∈ ρ.zip ρ.tail, splitHead ab.1 = splitTail ab.2) →
      (∀ a ∈ ρ, Usable G a) →
      (u :: edgeTargets ρ).head? = some u ∧
      (u :: edgeTargets ρ).getLast? = some v ∧
      (u :: edgeTargets ρ).IsChain G.Adj ∧
      ∀ w ∈ u :: edgeTargets ρ, w ≠ u → w ≠ v → Sum.inl w ∈ ρ := by
  have := Fintype.ofFinite U
  classical
  intro ρ
  induction ρ using List.twoStepInduction generalizing u v with
  | nil => simp
  | singleton a =>
      intro _ hfirst hlast _ hcap
      exact route_list_data_singleton G hfirst hlast hcap
  | cons_cons a b r ihr ihr₂ =>
      intro _ hfirst hlast hlink hcap
      obtain ⟨a', ha', htaila⟩ := hfirst
      simp only [List.head?_cons, Option.some.injEq] at ha'
      subst a'
      cases a with
      | inl x =>
          have := congrArg Prod.snd htaila
          simp [splitTail] at this
      | inr xy =>
          rcases xy with ⟨x, y⟩
          have hxu : x = u := congrArg Prod.fst htaila
          subst x
          have hab : splitHead (Sum.inr (u, y)) = splitTail b :=
            hlink (Sum.inr (u, y), b) (by simp)
          cases b with
          | inr zw =>
              have := congrArg Prod.snd hab
              simp [splitHead, splitTail] at this
          | inl z =>
              have hzy : z = y := (congrArg Prod.fst hab).symm
              subst z
              have huy : G.Adj u y := by
                have hc := hcap (Sum.inr (u, y)) (by simp)
                simpa [Usable] using hc
              cases r with
              | nil =>
                  obtain ⟨a', ha', hheada'⟩ := hlast
                  simp only [List.getLast?_cons,
                    Option.some.injEq] at ha'
                  subst a'
                  simp [splitHead] at hheada'
              | cons c r' =>
                  have hbc : splitHead (Sum.inl y) = splitTail c :=
                    hlink (Sum.inl y, c) (by simp)
                  have htailc : splitTail c = (y, true) := hbc.symm
                  have hrestne : c :: r' ≠ [] := by simp
                  have hrestlast : ∃ d, (c :: r').getLast? = some d ∧
                      splitHead d = (v, false) := by
                    simpa using hlast
                  have hrestlink : ∀ de ∈ (c :: r').zip (c :: r').tail,
                      splitHead de.1 = splitTail de.2 := by
                    intro de hde
                    exact hlink de (by simpa using Or.inr (Or.inr hde))
                  have hrestcap : ∀ d ∈ c :: r', Usable G d := by
                    intro d hd
                    exact hcap d (by simp [hd])
                  have hrestfirst : ∃ d, (c :: r').head? = some d ∧
                      splitTail d = (y, true) := ⟨c, rfl, htailc⟩
                  have hrec := ihr y v (by simp) hrestfirst hrestlast hrestlink hrestcap
                  rcases hrec with ⟨hheadP, hlastP, hchainP, hinterP⟩
                  refine ⟨by simp, ?_, ?_, ?_⟩
                  · simpa using hlastP
                  · exact hchainP.cons_cons huy
                  · intro w hw hwu hwv
                    simp only [edgeTargets_edge, edgeTargets_split, List.mem_cons] at hw
                    rcases hw with hwu' | hw
                    · exact (hwu hwu').elim
                    · rcases hw with hwy | hw
                      · subst w
                        simp
                      · have hwP : w ∈ y :: edgeTargets (c :: r') := by simp [hw]
                        by_cases hwy : w = y
                        · subst w
                          simp
                        · have := hinterP w hwP hwy hwv
                          simp [this]

/-- A `G`-chain from `u` to `v` is the vertex support of a walk from `u` to `v` in `G`. -/
private theorem exists_walk_support_eq_of_chain
    {U : Type*} (G : SimpleGraph U) :
    ∀ (P : List U) (u v : U),
      P.head? = some u → P.getLast? = some v → P.IsChain G.Adj →
      ∃ p : G.Walk u v, p.support = P := by
  intro P
  induction P with
  | nil => intro u v hu; simp at hu
  | cons x r ih =>
      intro u v hu hv hchain
      have hux : u = x := by simpa using hu.symm
      subst u
      cases r with
      | nil =>
          have hvx : v = x := by simpa using hv.symm
          subst v
          exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | cons y r' =>
          have hxy : G.Adj x y := (List.isChain_cons_cons.mp hchain).1
          have htail : (y :: r').IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
          obtain ⟨q, hq⟩ := ih y v (by simp) (by simpa using hv) htail
          exact ⟨SimpleGraph.Walk.cons hxy q, by simp [hq]⟩

/-- A nonempty route of arcs of positive capacity, starting at the out-copy of `u`, ending at the
in-copy of `v`, with each arc starting where the previous one ends, gives a walk from `u` to `v`
whose support is `u` followed by the edge targets of the route. Every vertex of the walk other than
`u` and `v` has its internal arc in the route. -/
theorem exists_walk_of_route
    {U : Type*} [Finite U] (G : SimpleGraph U) (u v : U)
    (ρ : List (SplitArc U)) (ρne : ρ ≠ [])
    (hfirst : ∃ a, ρ.head? = some a ∧ splitTail a = (u, true))
    (hlast : ∃ a, ρ.getLast? = some a ∧ splitHead a = (v, false))
    (hlink : ∀ ab ∈ ρ.zip ρ.tail, splitHead ab.1 = splitTail ab.2)
    (hcap : ∀ a ∈ ρ, 0 < splitCapacity G u v a) :
    ∃ p : G.Walk u v,
      p.support = u :: edgeTargets ρ ∧
      ∀ w ∈ p.support, w ≠ u → w ≠ v → Sum.inl w ∈ ρ := by
  have := Fintype.ofFinite U
  have husable : ∀ a ∈ ρ, Usable G a := by
    intro a ha
    have hc := hcap a ha
    cases a with
    | inl x => trivial
    | inr xy =>
        by_contra hn
        have hn' : ¬ G.Adj xy.1 xy.2 := by simpa [Usable] using hn
        simp [splitCapacity, hn'] at hc
  obtain ⟨hhead, hlastP, hchain, hinter⟩ :=
    route_list_data G u v ρ ρne hfirst hlast hlink husable
  obtain ⟨p, hp⟩ := exists_walk_support_eq_of_chain G _ u v hhead hlastP hchain
  exact ⟨p, hp, fun w hw => hinter w (hp ▸ hw)⟩

end PaperLib.PerfectGraph
