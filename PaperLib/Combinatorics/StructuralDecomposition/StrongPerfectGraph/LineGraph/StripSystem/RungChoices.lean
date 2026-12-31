/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.TypeStar

/-!
# Choosing one rung for every edge

Let `(S, N)` be a `J`-strip system. Many arguments choose a rung for every edge of `J`, where the
rung for `vu` is the reverse of the rung for `uv`, and they need this choice to have some property
on every edge. If every edge has a rung with the property, and the property survives reversing the
rung, then such a choice exists: order the vertices of `J`, choose a rung for each edge from its
smaller to its larger end, and reverse these rungs for the other direction. The file uses this three
times. A choice can pass through all vertices of a set that has at most one vertex in each strip. It
can meet a set `D` on every edge whose strip meets `D`. And it can be changed on one edge to any
other rung there. Changing the rungs one edge at a time leads from any choice to any other. So if a
property holds for one choice and fails for another, then it holds for one of two choices that
differ on a single edge and fails for the other. At the end, the file reads saturation on choices of
rungs. A set `X` saturates the strip system exactly when, for every choice of rungs and every vertex
`u` of `J`, at most one vertex of the chosen rungs in `N u` lies outside `X`.

## Main results

* `IsJStripSystem.exists_rungChoice_through`: a choice through given vertices
* `IsJStripSystem.exists_rungChoice_through_pair`: a choice through two vertices in the strips of
  different edges
* `IsJStripSystem.exists_rungChoice_meeting`: a choice that meets a set on every edge where this is
  possible
* `IsJStripSystem.exists_rungChoice_replacing`: changing one rung of a choice
* `exists_adjacent_rungChoices`: two choices that differ on one edge
* `IsJStripSystem.saturatesStripSystem_iff_rungChoice`: saturation read on choices of rungs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V} {R : U → U → List V}

/-- In a `J`-strip system, the reverse of an `ab`-rung is a `ba`-rung. -/
private theorem isUVRung_reverse (hSN : IsJStripSystem G J S N) {a b : U} {L : List V}
    (hL : IsUVRung G J S N a b L) : IsUVRung G J S N b a L.reverse := by
  obtain ⟨hab, hsub, s, t, hpath, hs, ht⟩ := hL
  refine ⟨hab.symm, ?_, t, s, hpath.reverse, ?_, ?_⟩ <;> intro x hx <;>
    rw [List.mem_reverse] at hx
  · exact (hSN.symm a b hab).subset (hsub x hx)
  · exact ht x hx
  · exact hs x hx

/-- In a `J`-strip system, suppose that every edge `ab` of `J` has an `ab`-rung `L` with `P a b L`,
and that `P a b L` gives `P b a L.reverse`. Then some choice of rungs `R` has `P a b (R a b)` for
every edge `ab`. -/
private theorem exists_rungChoice [Finite U] (hSN : IsJStripSystem G J S N)
    (P : U → U → List V → Prop)
    (hP : ∀ a b : U, J.Adj a b → ∃ L : List V, IsUVRung G J S N a b L ∧ P a b L)
    (hrev : ∀ a b : U, J.Adj a b → ∀ L : List V, P a b L → P b a L.reverse) :
    ∃ R : U → U → List V, RungChoice G J S N R ∧ ∀ a b : U, J.Adj a b → P a b (R a b) := by
  classical
  -- number the vertices of `J`, to give every edge a direction
  obtain ⟨f, hf⟩ : ∃ f : U → Fin (Nat.card U), Function.Injective f :=
    ⟨_, (Finite.equivFin U).injective⟩
  have hex : ∀ a b : U, ∃ L : List V, J.Adj a b → IsUVRung G J S N a b L ∧ P a b L := by
    intro a b
    by_cases hab : J.Adj a b
    · obtain ⟨L, hL⟩ := hP a b hab
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h => absurd h hab⟩
  choose C hC using hex
  have hkey : ∀ a b : U, J.Adj a b →
      IsUVRung G J S N a b (if f a ≤ f b then C a b else (C b a).reverse) ∧
        P a b (if f a ≤ f b then C a b else (C b a).reverse) := by
    intro a b hab
    split_ifs with h
    · exact hC a b hab
    · obtain ⟨hL, hPL⟩ := hC b a hab.symm
      exact ⟨isUVRung_reverse hSN hL, hrev b a hab.symm _ hPL⟩
  refine ⟨fun a b => if f a ≤ f b then C a b else (C b a).reverse,
    ⟨fun a b hab => (hkey a b hab).1, fun a b hab => ?_⟩, fun a b hab => (hkey a b hab).2⟩
  have hne : f a ≠ f b := fun h => hab.ne (hf h)
  by_cases h : f a ≤ f b
  · have h' : ¬ f b ≤ f a := fun h' => hne (le_antisymm h h')
    simp [h, h']
  · simp [h, le_of_not_ge h]

/-- In a `J`-strip system, if the set `D` has at most one vertex in every strip, then some choice of
rungs passes through all vertices of `D` that lie in strips. -/
theorem IsJStripSystem.exists_rungChoice_through [Finite U] (hSN : IsJStripSystem G J S N)
    (D : Set V) (hD : ∀ a b : U, J.Adj a b → (D ∩ S a b).Subsingleton) :
    ∃ R : U → U → List V, RungChoice G J S N R ∧
      ∀ a b : U, J.Adj a b → ∀ x ∈ D, x ∈ S a b → x ∈ R a b := by
  refine exists_rungChoice hSN (fun a b L => ∀ x ∈ D, x ∈ S a b → x ∈ L) (fun a b hab => ?_)
    fun a b hab L hL x hxD hxS =>
      List.mem_reverse.mpr (hL x hxD ((hSN.symm a b hab).superset hxS))
  rcases (D ∩ S a b).eq_empty_or_nonempty with he | ⟨x, hxD, hxS⟩
  · obtain ⟨L, hL⟩ := hSN.exists_uvRung hab
    exact ⟨L, hL, fun y hyD hyS => (Set.eq_empty_iff_forall_notMem.mp he y ⟨hyD, hyS⟩).elim⟩
  · obtain ⟨L, hL, hxL⟩ := hSN.exists_rung a b hab x hxS
    exact ⟨L, hL, fun y hyD hyS => hD a b hab ⟨hxD, hxS⟩ ⟨hyD, hyS⟩ ▸ hxL⟩

/-- In a `J`-strip system, for vertices `x` and `y` in the strips of two different edges `ab` and
`cd`, some choice of rungs has `x` on the rung for `ab` and `y` on the rung for `cd`. -/
theorem IsJStripSystem.exists_rungChoice_through_pair [Finite U] (hSN : IsJStripSystem G J S N)
    {a b c d : U} (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d)) {x y : V}
    (hx : x ∈ S a b) (hy : y ∈ S c d) :
    ∃ R : U → U → List V, RungChoice G J S N R ∧ x ∈ R a b ∧ y ∈ R c d := by
  have hoff : ∀ p q : U, J.Adj p q → x ∈ S p q → y ∉ S p q := fun p q hpq hxS hyS =>
    hne ((hSN.edge_eq_of_mem_strips hab hpq hx hxS).trans
      (hSN.edge_eq_of_mem_strips hpq hcd hyS hy))
  obtain ⟨R, hR, hRD⟩ := hSN.exists_rungChoice_through {x, y} (by
    rintro p q hpq z ⟨rfl | rfl, hz⟩ z' ⟨rfl | rfl, hz'⟩
    exacts [rfl, absurd hz' (hoff p q hpq hz), absurd hz (hoff p q hpq hz'), rfl])
  exact ⟨R, hR, hRD a b hab x (Or.inl rfl) hx, hRD c d hcd y (Or.inr rfl) hy⟩

/-- In a `J`-strip system, for any set `D`, some choice of rungs meets `D` on every edge whose strip
meets `D`. -/
theorem IsJStripSystem.exists_rungChoice_meeting [Finite U] (hSN : IsJStripSystem G J S N)
    (D : Set V) : ∃ R : U → U → List V, RungChoice G J S N R ∧
      ∀ a b : U, J.Adj a b → (D ∩ S a b).Nonempty → ∃ x ∈ D, x ∈ R a b := by
  refine exists_rungChoice hSN (fun a b L => (D ∩ S a b).Nonempty → ∃ x ∈ D, x ∈ L)
    (fun a b hab => ?_) fun a b hab L hL hne => ?_
  · by_cases hne : (D ∩ S a b).Nonempty
    · obtain ⟨x, hxD, hxS⟩ := hne
      obtain ⟨L, hL, hxL⟩ := hSN.exists_rung a b hab x hxS
      exact ⟨L, hL, fun _ => ⟨x, hxD, hxL⟩⟩
    · obtain ⟨L, hL⟩ := hSN.exists_uvRung hab
      exact ⟨L, hL, fun h => absurd h hne⟩
  · obtain ⟨x, hxD, hxL⟩ := hL (by rwa [hSN.symm a b hab])
    exact ⟨x, hxD, List.mem_reverse.mpr hxL⟩

/-- Let `R` be a choice of rungs and let `L` be a `uv`-rung. Then some choice of rungs is `L` on
`uv` and agrees with `R` on every other edge. -/
theorem IsJStripSystem.exists_rungChoice_replacing [Finite U] (hSN : IsJStripSystem G J S N)
    (hR : RungChoice G J S N R) {u v : U} {L : List V} (hL : IsUVRung G J S N u v L) :
    ∃ R' : U → U → List V, RungChoice G J S N R' ∧ R' u v = L ∧
      ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → R' a b = R a b := by
  have huv : u ≠ v := (hL.adj).ne
  refine (exists_rungChoice hSN
    (fun a b M => (a = u ∧ b = v → M = L) ∧ (a = v ∧ b = u → M = L.reverse) ∧
      (s(a, b) ≠ s(u, v) → M = R a b))
    (fun a b hab => ?_) fun a b hab M ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, ?_⟩).imp fun R' ⟨hR', hP⟩ =>
      ⟨hR', (hP u v (hL.adj)).1 ⟨rfl, rfl⟩, fun a b hab => (hP a b hab).2.2⟩
  · by_cases h₁ : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h₁
      exact ⟨L, hL, fun _ => rfl, fun h => absurd h.1 huv, fun h => absurd rfl h⟩
    by_cases h₂ : a = v ∧ b = u
    · obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨L.reverse, isUVRung_reverse hSN hL, fun h => absurd h h₁, fun _ => rfl,
        fun h => absurd Sym2.eq_swap h⟩
    · exact ⟨R a b, hR.isUVRung a b hab, fun h => absurd h h₁, fun h => absurd h h₂, fun _ => rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [h₂ ⟨rfl, rfl⟩, List.reverse_reverse]
  · rintro ⟨rfl, rfl⟩
    rw [h₁ ⟨rfl, rfl⟩]
  · intro h
    rw [h₃ (by rwa [Sym2.eq_swap]), hR.reverse a b hab]

/-- In a choice of rungs, the rungs `R u v` and `R v u` have the same length. -/
theorem RungChoice.pathLength_symm (hR : RungChoice G J S N R) {u v : U} (huv : J.Adj u v) :
    pathLength (R v u) = pathLength (R u v) := by
  rw [hR.reverse u v huv, pathLength_reverse]

/-- Let `R` be a choice of rungs. If a vertex of some chosen rung lies in the strip `S u v`, then it
lies on `R u v`. -/
theorem RungChoice.mem_of_mem_strip (hR : RungChoice G J S N R) (hSN : IsJStripSystem G J S N)
    {x : V} (hx : x ∈ rungUnion J R) {u v : U} (huv : J.Adj u v) (hxS : x ∈ S u v) :
    x ∈ R u v := by
  obtain ⟨a, b, hab, hxR⟩ := mem_rungUnion.mp hx
  rcases Sym2.eq_iff.mp (hSN.edge_eq_of_mem_strips hab huv
    ((hR.isUVRung a b hab).mem_strip x hxR) hxS) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxR
  · rw [hR.reverse a b hab]
    exact List.mem_reverse.mpr hxR

/-- Let `R` be a choice of rungs. If a vertex of some chosen rung lies in `N u`, then it lies on the
rung of some edge at `u`. -/
theorem RungChoice.exists_mem_of_mem_N (hR : RungChoice G J S N R) (hSN : IsJStripSystem G J S N)
    {x : V} (hx : x ∈ rungUnion J R) {u : U} (hxN : x ∈ N u) : ∃ v : U, J.Adj u v ∧ x ∈ R u v := by
  obtain ⟨v, huv, -, hxS⟩ := hSN.mem_Nuv_of_mem_N hxN
  exact ⟨v, huv, hR.mem_of_mem_strip hSN hx huv hxS⟩

/-- The set of vertices on the chosen rungs depends only on the rungs of the edges of `J`. -/
theorem rungUnion_congr {R R' : U → U → List V} (h : ∀ u v : U, J.Adj u v → R u v = R' u v) :
    rungUnion J R = rungUnion J R' := by
  ext x
  simp only [mem_rungUnion]
  exact exists_congr fun u => exists_congr fun v => and_congr_right fun huv => by rw [h u v huv]

/-- Let `P` be a property of choices of rungs that depends only on the rungs of the edges of `J`. If
`P` holds for one choice of rungs and fails for another, then there are two choices of rungs that
differ on only one edge of `J`, such that `P` holds for the first and fails for the second. -/
theorem exists_adjacent_rungChoices [Finite U] {P : (U → U → List V) → Prop}
    (hP : ∀ R R' : U → U → List V, (∀ u v : U, J.Adj u v → R u v = R' u v) → P R → P R')
    {R₀ R₁ : U → U → List V} (hR₀ : RungChoice G J S N R₀) (hR₁ : RungChoice G J S N R₁)
    (h₀ : P R₀) (h₁ : ¬ P R₁) :
    ∃ (a b : U) (R R' : U → U → List V), J.Adj a b ∧ RungChoice G J S N R ∧
      RungChoice G J S N R' ∧ P R ∧ ¬ P R' ∧
      ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v := by
  have := Fintype.ofFinite U
  classical
  by_contra hno
  -- take the rungs of `R₁` on the edges in `A` and the rungs of `R₀` on the other edges
  let F : Finset (Sym2 U) → U → U → List V := fun A u v => if s(u, v) ∈ A then R₁ u v else R₀ u v
  have hF : ∀ A : Finset (Sym2 U), RungChoice G J S N (F A) := by
    refine fun A => ⟨fun u v huv => ?_, fun u v huv => ?_⟩
    · dsimp only [F]
      split_ifs
      · exact hR₁.isUVRung u v huv
      · exact hR₀.isUVRung u v huv
    · dsimp only [F]
      rw [Sym2.eq_swap]
      split_ifs
      · exact hR₁.reverse u v huv
      · exact hR₀.reverse u v huv
  have hempty : F ∅ = R₀ := by
    funext u v
    simp [F]
  have huniv : F Finset.univ = R₁ := by
    funext u v
    simp [F]
  have hall : ∀ A : Finset (Sym2 U), P (F A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact hempty ▸ h₀
    | insert e A _ ih =>
      obtain ⟨a, b, rfl⟩ : ∃ a b : U, e = s(a, b) := Sym2.ind (fun a b => ⟨a, b, rfl⟩) e
      have hoff : ∀ u v : U, s(u, v) ≠ s(a, b) → F A u v = F (insert s(a, b) A) u v := by
        intro u v h
        simp only [F, Finset.mem_insert, h, false_or]
      by_cases hab : J.Adj a b
      · by_contra hnot
        exact hno ⟨a, b, F A, F (insert s(a, b) A), hab, hF _, hF _, ih, hnot,
          fun u v _ h => hoff u v h⟩
      · refine hP _ _ (fun u v huv => hoff u v fun h => hab ?_) ih
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
  have h := hall Finset.univ
  rw [huniv] at h
  exact h₁ h

/-! ## Saturation -/

/-- If `X` saturates the strip system, then so does its part inside the system. -/
theorem SaturatesStripSystem.inter_vertices {X : Set V} (h : SaturatesStripSystem J S N X) :
    SaturatesStripSystem J S N (X ∩ stripSystemVertices J S) := fun u =>
  (h u).anti fun _ ⟨huv, hv⟩ => ⟨huv, fun hX => hv (Set.subset_inter hX
    (stripSystemNuv_subset_strip.trans (strip_subset_vertices huv)))⟩

/-- A set that contains a saturating set is saturating. -/
theorem SaturatesStripSystem.mono {X Y : Set V} (h : SaturatesStripSystem J S N X) (hXY : X ⊆ Y) :
    SaturatesStripSystem J S N Y := fun u =>
  (h u).anti fun _ ⟨huv, hv⟩ => ⟨huv, fun hX => hv (hX.trans hXY)⟩

/-- The set `X` saturates the strip system exactly when, for every choice of rungs and every vertex
`u` of `J`, at most one vertex of the chosen rungs in `N u` lies outside `X`. -/
theorem IsJStripSystem.saturatesStripSystem_iff_rungChoice [Finite U] (hSN : IsJStripSystem G J S N)
    {X : Set V} : SaturatesStripSystem J S N X ↔ ∀ R : U → U → List V, RungChoice G J S N R →
      ∀ u : U, ((N u ∩ rungUnion J R) \ X).Subsingleton := by
  constructor
  · rintro hsat R hR u x ⟨⟨hxN, hxR⟩, hxX⟩ y ⟨⟨hyN, hyR⟩, hyX⟩
    obtain ⟨v, huv, hxv⟩ := hR.exists_mem_of_mem_N hSN hxR hxN
    obtain ⟨w, huw, hyw⟩ := hR.exists_mem_of_mem_N hSN hyR hyN
    have hvw : v = w := hsat u
      ⟨huv, fun h => hxX (h ⟨hxN, (hR.isUVRung u v huv).mem_strip x hxv⟩)⟩
      ⟨huw, fun h => hyX (h ⟨hyN, (hR.isUVRung u w huw).mem_strip y hyw⟩)⟩
    subst hvw
    -- both vertices are the end in `N u` of the same rung
    obtain ⟨s, -, -, -, hs⟩ := (hR.isUVRung u _ huv).exists_head
    exact (hs x hxv hxN).trans (hs y hyw hyN).symm
  · rintro h u v ⟨huv, hv⟩ w ⟨huw, hw⟩
    obtain ⟨x, ⟨hxN, hxS⟩, hxX⟩ := Set.not_subset.mp hv
    obtain ⟨y, ⟨hyN, hyS⟩, hyX⟩ := Set.not_subset.mp hw
    by_contra hvw
    -- take a choice of rungs through `x` and `y`
    obtain ⟨R, hR, hxR, hyR⟩ := hSN.exists_rungChoice_through_pair huv huw
      (fun e => hvw (Sym2.congr_right.mp e)) hxS hyS
    have hxy : x = y := h R hR u ⟨⟨hxN, mem_rungUnion.mpr ⟨u, v, huv, hxR⟩⟩, hxX⟩
      ⟨⟨hyN, mem_rungUnion.mpr ⟨u, w, huw, hyR⟩⟩, hyX⟩
    subst hxy
    exact hvw (hSN.eq_of_mem_stripSystemNuv huv huw ⟨hxN, hxS⟩ ⟨hyN, hyS⟩)

end PaperLib.PerfectGraph
