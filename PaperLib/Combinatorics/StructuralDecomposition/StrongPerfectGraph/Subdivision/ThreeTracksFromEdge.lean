/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Menger.TwoConnectedTracks
import Mathlib.Tactic.TypeStar

/-!
# Three tracks between adjacent vertices

This file shows that in a 3-connected graph, two adjacent vertices are joined by three internally
disjoint tracks whose first edges are the edge itself and two other prescribed edges. It is used to
find prisms in appearances of line graphs.

## Main results

* `exists_three_tracks_of_adj`: three tracks between adjacent vertices with prescribed first edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict the incident edges of `c` in `J` to the two edges `cx` and `cy`. -/
private def restrictIncident {U : Type*} (J : SimpleGraph U) (c x y : U) : SimpleGraph U where
  Adj a b := J.Adj a b ∧ (a = c → b = x ∨ b = y) ∧ (b = c → a = x ∨ a = y)
  symm := by
    refine ⟨?_⟩
    rintro a b ⟨hJ, ha, hb⟩
    exact ⟨hJ.symm, hb, ha⟩
  loopless := ⟨fun a h => J.irrefl h.1⟩

/-- Adjacency in `restrictIncident J c x y`. -/
private theorem restrictIncident_adj {U : Type*} (J : SimpleGraph U) (c x y a b : U) :
    (restrictIncident J c x y).Adj a b ↔
      J.Adj a b ∧ (a = c → b = x ∨ b = y) ∧ (b = c → a = x ∨ a = y) :=
  Iff.rfl

/-- Restricting incident edges at `c` produces a subgraph of `J`. -/
private theorem restrictIncident_le {U : Type*} (J : SimpleGraph U) (c x y : U) :
    restrictIncident J c x y ≤ J := fun _ _ hab => hab.1

/-- On any vertex set not containing `c`, `restrictIncident J c x y` agrees with `J`. -/
private theorem restrictIncident_induce_eq {U : Type*} (J : SimpleGraph U) (c x y : U)
    (A : Set U) (hc : c ∉ A) : (restrictIncident J c x y).induce A = J.induce A := by
  ext a b
  simp only [restrictIncident, SimpleGraph.induce_adj]
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_, ?_⟩
    · intro hac
      exact (hc (hac ▸ a.property)).elim
    · intro hbc
      exact (hc (hbc ▸ b.property)).elim

/-- Attaching a vertex adjacent to a connected induced subgraph preserves connectedness. -/
private theorem connected_induce_insert {U : Type*} (G : SimpleGraph U) (A : Set U) (c : U)
    (hA : (G.induce A).Connected) (x : U) (hxA : x ∈ A) (hcx : G.Adj c x) :
    (G.induce (insert c A)).Connected := by
  classical
  have hincl : ∀ a : U, a ∈ A → a ∈ insert c A :=
    fun a ha => Set.mem_insert_of_mem _ ha
  have hcmem : c ∈ insert c A := Set.mem_insert _ _
  let φ : (G.induce A) →g (G.induce (insert c A)) :=
    ⟨fun z => ⟨z.val, hincl z.val z.property⟩, fun {_ _} h => h⟩
  have key : ∀ a : ↥(insert c A), (G.induce (insert c A)).Reachable ⟨c, hcmem⟩ a := by
    rintro ⟨a, ha⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · exact SimpleGraph.Reachable.refl _
    · have hstep : (G.induce (insert c A)).Adj ⟨c, hcmem⟩ ⟨x, hincl x hxA⟩ := hcx
      have hr : (G.induce A).Reachable ⟨x, hxA⟩ ⟨a, ha'⟩ := hA.preconnected _ _
      exact hstep.reachable.trans (hr.map φ)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨c, hcmem⟩, key⟩

/-- Restricting a 3-connected graph to two incident edges at `c` remains 2-connected. -/
private theorem isKConnected_two_restrictIncident {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : IsKConnected J 3) {c x y : U} (hx : J.Adj c x) (hy : J.Adj c y) (hxy : x ≠ y) :
    IsKConnected (restrictIncident J c x y) 2 := by
  classical
  refine isKConnected_iff_of_finite.mpr ⟨by have hcard := hJ.lt_card; omega, ?_⟩
  intro S hS
  by_cases hcS : c ∈ S
  · rw [restrictIncident_induce_eq J c x y Sᶜ (fun hcSc => hcSc hcS)]
    exact hJ.connected_induce_compl S (by omega)
  · set T : Set U := insert c S with hTdef
    have hTcard : T.ncard < 3 := by
      have hle := Set.ncard_insert_le c S
      rw [hTdef]
      omega
    have hTconn : ((restrictIncident J c x y).induce Tᶜ).Connected := by
      rw [restrictIncident_induce_eq J c x y Tᶜ (fun hcT => hcT (Set.mem_insert c S))]
      exact hJ.connected_induce_compl T hTcard
    have hxyS : x ∉ S ∨ y ∉ S := by
      by_contra hboth
      push Not at hboth
      have hsub : ({x, y} : Set U) ⊆ S := by
        intro z hz
        rcases hz with hz | hz
        · exact hz ▸ hboth.1
        · rw [Set.mem_singleton_iff] at hz
          exact hz ▸ hboth.2
      have hle := Set.ncard_le_ncard hsub S.toFinite
      rw [Set.ncard_pair hxy] at hle
      omega
    obtain ⟨z, hzT, hcz⟩ :
        ∃ z : U, z ∈ Tᶜ ∧ (restrictIncident J c x y).Adj c z := by
      rcases hxyS with hxS | hyS
      · refine ⟨x, ?_, ?_⟩
        · intro hxT
          rcases Set.mem_insert_iff.mp hxT with hxc | hxS'
          · exact hx.ne' hxc
          · exact hxS hxS'
        · apply (restrictIncident_adj J c x y c x).mpr
          refine ⟨hx, fun _ => Or.inl rfl, fun hxc => (hx.ne' hxc).elim⟩
      · refine ⟨y, ?_, ?_⟩
        · intro hyT
          rcases Set.mem_insert_iff.mp hyT with hyc | hyS'
          · exact hy.ne' hyc
          · exact hyS hyS'
        · apply (restrictIncident_adj J c x y c y).mpr
          refine ⟨hy, fun _ => Or.inr rfl, fun hyc => (hy.ne' hyc).elim⟩
    have hScompl : (Sᶜ : Set U) = insert c Tᶜ := by
      ext v
      constructor
      · intro hv
        by_cases hvc : v = c
        · exact Set.mem_insert_iff.mpr (Or.inl hvc)
        · refine Set.mem_insert_iff.mpr (Or.inr ?_)
          intro hvT
          rcases Set.mem_insert_iff.mp hvT with hvc' | hvS
          · exact hvc hvc'
          · exact hv hvS
      · intro hv
        rcases Set.mem_insert_iff.mp hv with rfl | hvT
        · exact hcS
        · intro hvS
          exact hvT (Set.mem_insert_of_mem c hvS)
    rw [hScompl]
    exact connected_induce_insert _ _ _ hTconn z hzT hcz

/-- A track between distinct vertices starts with its first vertex followed by an adjacent one. -/
private theorem exists_second_vertex_of_track {U : Type*} {G : SimpleGraph U} {c₁ c₂ : U}
    (hne : c₁ ≠ c₂) {R : List U} (hR : IsTrackFrom G R c₁ c₂) :
    ∃ (w : U) (rest : List U), R = c₁ :: w :: rest ∧ G.Adj c₁ w := by
  obtain ⟨hRlist, hRhead, hRlast⟩ := hR
  match R, hRhead with
  | a :: t, hRhead =>
    have hac : a = c₁ := by
      rw [List.head?_cons, Option.some_inj] at hRhead
      exact hRhead
    subst a
    match t with
    | [] =>
      rw [List.getLast?_singleton, Option.some_inj] at hRlast
      exact absurd hRlast hne
    | b :: t' =>
      refine ⟨b, t', rfl, ?_⟩
      simpa using hRlist.2.2 0 (by simp)

/-- Let `c₁, c₂` be adjacent vertices of a 3-connected graph `J`, and let `e, f` be distinct edges
at `c₁` other than `c₁c₂`. Then there are three tracks of `J` from `c₁` to `c₂`, pairwise disjoint
except for their ends, whose first edges are `c₁c₂`, `e` and `f`. -/
theorem exists_three_tracks_of_adj {U : Type*} [Finite U] (J : SimpleGraph U) (hJ :
    IsKConnected J 3)
    (c₁ c₂ : U) (hc : J.Adj c₁ c₂) (e f : Sym2 U)
    (he : e ∈ J.edgeSet) (hf : f ∈ J.edgeSet)
    (hec₁ : c₁ ∈ e) (hfc₁ : c₁ ∈ f)
    (hec : e ≠ s(c₁, c₂)) (hfc : f ≠ s(c₁, c₂)) (hef : e ≠ f) :
    ∃ Q₁ Q₂ Q₃ : List U,
      IsTrackFrom J Q₁ c₁ c₂ ∧ IsTrackFrom J Q₂ c₁ c₂ ∧ IsTrackFrom J Q₃ c₁ c₂ ∧
      (∀ v ∈ Q₁, v ∈ Q₂ → v = c₁ ∨ v = c₂) ∧
      (∀ v ∈ Q₁, v ∈ Q₃ → v = c₁ ∨ v = c₂) ∧
      (∀ v ∈ Q₂, v ∈ Q₃ → v = c₁ ∨ v = c₂) ∧
      (∃ (w : U) (rest : List U), Q₁ = c₁ :: w :: rest ∧ s(c₁, w) = s(c₁, c₂)) ∧
      (∃ (w : U) (rest : List U), Q₂ = c₁ :: w :: rest ∧ s(c₁, w) = e) ∧
      (∃ (w : U) (rest : List U), Q₃ = c₁ :: w :: rest ∧ s(c₁, w) = f) := by
  classical
  obtain ⟨x, hxe⟩ := Sym2.mem_iff_exists.mp hec₁
  obtain ⟨y, hyf⟩ := Sym2.mem_iff_exists.mp hfc₁
  have hax : J.Adj c₁ x := by
    have hxeJ : s(c₁, x) ∈ J.edgeSet := hxe ▸ he
    exact hxeJ
  have hay : J.Adj c₁ y := by
    have hyfJ : s(c₁, y) ∈ J.edgeSet := hyf ▸ hf
    exact hyfJ
  have hxc₂ : x ≠ c₂ := by
    rintro rfl
    exact hec hxe
  have hyc₂ : y ≠ c₂ := by
    rintro rfl
    exact hfc hyf
  have hxy : x ≠ y := by
    rintro rfl
    exact hef (hxe.trans hyf.symm)
  set J' : SimpleGraph U := restrictIncident J c₁ x y with hJ'def
  have hJ'2 : IsKConnected J' 2 := isKConnected_two_restrictIncident hJ hax hay hxy
  obtain ⟨P, Q, _hPQ, hP, hQ, hdisj⟩ :=
    exists_two_internally_disjoint_tracks J' c₁ c₂ hc.ne hJ'2
  obtain ⟨p2, prest, hPeq, hPadj⟩ := exists_second_vertex_of_track hc.ne hP
  obtain ⟨q2, qrest, hQeq, hQadj⟩ := exists_second_vertex_of_track hc.ne hQ
  have hp2xy : p2 = x ∨ p2 = y :=
    ((restrictIncident_adj J c₁ x y c₁ p2).mp (by simpa [hJ'def] using hPadj)).2.1 rfl
  have hq2xy : q2 = x ∨ q2 = y :=
    ((restrictIncident_adj J c₁ x y c₁ q2).mp (by simpa [hJ'def] using hQadj)).2.1 rfl
  have hp2c₁ : p2 ≠ c₁ := (hPadj.ne).symm
  have hp2c₂ : p2 ≠ c₂ := by
    rcases hp2xy with rfl | rfl
    · exact hxc₂
    · exact hyc₂
  have hp2mem : p2 ∈ P := by
    rw [hPeq]
    simp
  have hq2mem : q2 ∈ Q := by
    rw [hQeq]
    simp
  have hp2q2 : p2 ≠ q2 := by
    intro hpq
    rcases hdisj p2 hp2mem (hpq ▸ hq2mem) with hcase₁ | hcase₂
    · exact hp2c₁ hcase₁
    · exact hp2c₂ hcase₂
  have hJ'leJ : J' ≤ J := by
    simpa only [hJ'def] using restrictIncident_le J c₁ x y
  have lift : ∀ R : List U, IsTrackFrom J' R c₁ c₂ → IsTrackFrom J R c₁ c₂ := by
    intro R hR
    rcases hR with ⟨⟨hRne, hRnodup, hRadj⟩, hRhead, hRlast⟩
    refine ⟨⟨hRne, hRnodup, ?_⟩, hRhead, hRlast⟩
    intro i hi
    exact hJ'leJ (hRadj i hi)
  have hPJ : IsTrackFrom J P c₁ c₂ := lift P hP
  have hQJ : IsTrackFrom J Q c₁ c₂ := lift Q hQ
  have hedge : IsTrackFrom J [c₁, c₂] c₁ c₂ := by
    refine ⟨⟨by simp, by simp [hc.ne], ?_⟩, rfl, rfl⟩
    intro i hi
    have hi0 : i = 0 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst i
    simpa using hc
  have htriv : ∀ (R : List U), ∀ v ∈ [c₁, c₂], v ∈ R → v = c₁ ∨ v = c₂ := by
    intro R v hv _
    simpa using hv
  rcases hp2xy with hpx | hpy
  · have hqy : q2 = y := by
      rcases hq2xy with hqx | hqy
      · exact absurd (hpx.trans hqx.symm) hp2q2
      · exact hqy
    refine ⟨[c₁, c₂], P, Q, hedge, hPJ, hQJ, htriv P, htriv Q, hdisj,
      ⟨c₂, [], rfl, rfl⟩, ⟨p2, prest, hPeq, ?_⟩, ⟨q2, qrest, hQeq, ?_⟩⟩
    · rw [hpx, hxe]
    · rw [hqy, hyf]
  · have hqx : q2 = x := by
      rcases hq2xy with hqx | hqy
      · exact hqx
      · exact absurd (hpy.trans hqy.symm) hp2q2
    refine ⟨[c₁, c₂], Q, P, hedge, hQJ, hPJ, htriv Q, htriv P,
      (fun v hvQ hvP => hdisj v hvP hvQ),
      ⟨c₂, [], rfl, rfl⟩, ⟨q2, qrest, hQeq, ?_⟩, ⟨p2, prest, hPeq, ?_⟩⟩
    · rw [hqx, hxe]
    · rw [hpy, hyf]

end PaperLib.PerfectGraph
