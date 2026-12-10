/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.Branches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A zero-length rung from a degenerate choice

Let `(S, N)` be a `J`-strip system with `J` 3-connected. Suppose one choice of rungs forms a
nondegenerate appearance of `J` and another forms a degenerate one. This file shows that some edge
`uv` of `J` has a rung of length zero in the second choice and a longer rung in the first. For each
choice, the rungs match the branches of `H`, and a rung has length zero exactly when its branch is a
single edge. A degenerate appearance has single-edge branches that form a cycle through the four
branch-vertices, and a nondegenerate one does not, so one of these branches differs.

## Main results

* `exists_branch_dictionary_of_formsLineGraph`: rungs and branches
* `exists_zero_rung_of_degenerate`: the zero-length rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

section Aux

variable {W : Type*}

private theorem subsingleton_setOf_mem_of_length_one {l : List W} (h : l.length = 1) :
    {z : W | z ∈ l}.Subsingleton := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have : i = 0 := by omega
  have : j = 0 := by omega
  simp_all

private theorem length_one_of_subsingleton_setOf_mem {l : List W} (hne : l ≠ []) (hnd : l.Nodup)
    (hs : {z : W | z ∈ l}.Subsingleton) : l.length = 1 := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  by_contra hcon
  have h2 : 2 ≤ l.length := by omega
  have h0 : l[0]'(by omega) ∈ l := List.getElem_mem _
  have h1 : l[1]'(by omega) ∈ l := List.getElem_mem _
  have := hs h0 h1
  have := hnd.getElem_inj_iff.mp this
  omega

/-- The only edge of the two-vertex track `[x, y]` is `xy`. -/
theorem trackEdges_list_pair (x y : W) : trackEdges [x, y] = ({s(x, y)} : Set (Sym2 W)) := by
  ext e
  simp only [trackEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    rfl
  · rintro rfl
    exact ⟨0, by simp, rfl⟩

private theorem trackEdges_subset_edgeSet {H : SimpleGraph W} {q : List W}
    (hq : IsTrackList H q) : trackEdges q ⊆ H.edgeSet := by
  rintro e ⟨i, hi, rfl⟩
  exact hq.adj i hi

private theorem length_le_two_of_trackEdges_subsingleton {H : SimpleGraph W} {q : List W}
    (hq : IsTrackList H q) (hs : (trackEdges q).Subsingleton) : q.length ≤ 2 := by
  by_contra hcon
  have h3 : 3 ≤ q.length := by omega
  have h1 : s(q[0]'(by omega), q[1]'(by omega)) ∈ trackEdges q := ⟨0, by omega, rfl⟩
  have h2 : s(q[1]'(by omega), q[2]'(by omega)) ∈ trackEdges q := ⟨1, by omega, rfl⟩
  have he := hs h1 h2
  rcases Sym2.eq_iff.mp he with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact absurd (hq.nodup.getElem_inj_iff.mp e1) (by omega)
  · exact absurd (hq.nodup.getElem_inj_iff.mp e1) (by omega)

/-- A track from `a` to `b` with two vertices is the list `[a, b]`. -/
theorem eq_pair_of_length_two {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) (hlen : q.length = 2) : q = [a, b] := by
  have h0 := track_head hq (by omega)
  have h1 := track_last hq hlen
  refine List.ext_getElem (by simp [hlen]) ?_
  intro i hi hi'
  simp only [List.length_cons, List.length_nil] at hi'
  interval_cases i
  · simpa using h0
  · simpa using h1

private theorem two_le_length_of_trackFrom_ne {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) (hab : a ≠ b) : 2 ≤ q.length := by
  by_contra hcon
  have hne : q ≠ [] := hq.ne_nil
  have hpos : 0 < q.length := List.length_pos_of_ne_nil hne
  have hlen : q.length = 1 := by omega
  have h0 : q[0]'(by omega) = a := track_head hq (by omega)
  have hlast : q.getLast? = some (q[0]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, (by omega : q.length - 1 = 0),
      List.getElem?_eq_getElem (by omega)]
  rw [hq.getLast?_eq] at hlast
  exact hab (h0 ▸ (Option.some_injective _ hlast).symm ▸ rfl)

private theorem three_le_length_of_mem_trackInterior {q : List W} {w : W}
    (h : w ∈ trackInterior q) : 3 ≤ q.length := by
  rw [mem_trackInterior_iff] at h
  obtain ⟨j, hj, -⟩ := h
  omega

end Aux

section Core

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)`. Then there are an injective map `ι` from the vertices of `J` onto the branch-vertices of `H`
and branches `B u v` from `ι u` to `ι v` for the edges `uv` of `J`, with two properties. The rung `R
u v` has length zero exactly when `B u v` is the single edge `[ι u, ι v]`. Every branch of `H` has
the same edges as some `B u v`. -/
theorem exists_branch_dictionary_of_formsLineGraph {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V) (hForms : FormsLineGraph G J S N R H) :
    ∃ (ι : U → W) (B : U → U → List W),
      Function.Injective ι ∧ Set.range ι = branchVertices H ∧
      (∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v)) ∧
      (∀ u v : U, J.Adj u v → (pathLength (R u v) = 0 ↔ B u v = [ι u, ι v])) ∧
      (∀ q : List W, IsBranch H q →
        ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨φ⟩ := hForms.2.2
  obtain ⟨ι, B, hιinj, hrange, hbranch, himg, hsurj⟩ :=
    exists_branch_dictionary_of_iso G J hJ S N hSN H R hForms φ
  refine ⟨ι, B, hιinj, hrange, hbranch, ?_, hsurj⟩
  intro u v huv
  obtain ⟨-, s, t, hpath, -, -, -⟩ := hForms.1 u v huv
  have hRne : R u v ≠ [] := hpath.ne_nil
  have hRnd : (R u v).Nodup := hpath.nodup
  have hιne : ι u ≠ ι v := fun h => huv.ne (hιinj h)
  have htrack : IsTrackList H (B u v) := (hbranch u v huv).2.isTrackList
  have h2le : 2 ≤ (B u v).length := two_le_length_of_trackFrom_ne (hbranch u v huv).2 hιne
  have hsub := himg u v huv
  constructor
  · intro hzero
    have hlen1 : (R u v).length = 1 := by
      have hp : 0 < (R u v).length := List.length_pos_of_ne_nil hRne
      simp only [pathLength] at hzero
      omega
    have hRsub : {z : V | z ∈ R u v}.Subsingleton := subsingleton_setOf_mem_of_length_one hlen1
    have hEsub : (trackEdges (B u v)).Subsingleton := by
      intro e₁ h₁ e₂ h₂
      have he₁ : e₁ ∈ H.edgeSet := trackEdges_subset_edgeSet htrack h₁
      have he₂ : e₂ ∈ H.edgeSet := trackEdges_subset_edgeSet htrack h₂
      have hm₁ : (↑(φ ⟨e₁, he₁⟩) : V) ∈ {z : V | z ∈ R u v} := by
        rw [← hsub]; exact ⟨e₁, he₁, h₁, rfl⟩
      have hm₂ : (↑(φ ⟨e₂, he₂⟩) : V) ∈ {z : V | z ∈ R u v} := by
        rw [← hsub]; exact ⟨e₂, he₂, h₂, rfl⟩
      exact congrArg Subtype.val (φ.injective (Subtype.ext (hRsub hm₁ hm₂)))
    have hle := length_le_two_of_trackEdges_subsingleton htrack hEsub
    exact eq_pair_of_length_two (hbranch u v huv).2 (by omega)
  · intro hpair
    have hE : trackEdges (B u v) = ({s(ι u, ι v)} : Set (Sym2 W)) := by
      rw [hpair]; exact trackEdges_list_pair _ _
    have hRsub : {z : V | z ∈ R u v}.Subsingleton := by
      rw [← hsub]
      rintro x ⟨e₁, he₁, hm₁, rfl⟩ y ⟨e₂, he₂, hm₂, rfl⟩
      rw [hE, Set.mem_singleton_iff] at hm₁ hm₂
      subst hm₁
      subst hm₂
      rfl
    have := length_one_of_subsingleton_setOf_mem hRne hRnd hRsub
    simp only [pathLength, this]

/-- Suppose `B u v` is a branch from `ι u` to `ι v` for every edge `uv` of `J`, and `R u v` has
length zero exactly when `B u v = [ι u, ι v]`. If `R u v` has length zero, then `ι u` and `ι v` are
adjacent in `H`. -/
theorem adj_of_zero_length_rung {V U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {R : U → U → List V} {ι : U → W} {B : U → U → List W}
    (hbranch : ∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v))
    (hdict : ∀ u v : U, J.Adj u v → (pathLength (R u v) = 0 ↔ B u v = [ι u, ι v]))
    {u v : U} (huv : J.Adj u v) (h : pathLength (R u v) = 0) : H.Adj (ι u) (ι v) := by
  have hpair := (hdict u v huv).mp h
  have htl : IsTrackList H (B u v) := (hbranch u v huv).2.isTrackList
  rw [hpair] at htl
  simpa using htl.adj 0 (by simp)

/-- Conversely, an edge of `H` joining two branch-vertices is a branch of `H`, hence carries a
rung of length `0`. -/
private theorem edge_to_zero_rung {V U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {R : U → U → List V} {ι : U → W} {B : U → U → List W}
    (hbranch : ∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v))
    (hdict : ∀ u v : U, J.Adj u v → (pathLength (R u v) = 0 ↔ B u v = [ι u, ι v]))
    (hsurj : ∀ q : List W, IsBranch H q →
      ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v))
    (hιinj : Function.Injective ι)
    {x y : W} (hxy : H.Adj x y) (hx : x ∈ branchVertices H) (hy : y ∈ branchVertices H) :
    ∃ p q : U, J.Adj p q ∧ pathLength (R p q) = 0 ∧ s(ι p, ι q) = s(x, y) := by
  have hne : x ≠ y := hxy.ne
  have htrackxy : IsTrackFrom H [x, y] x y := by
    refine ⟨⟨by simp, by simp [hne], ?_⟩, rfl, rfl⟩
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    simpa using hxy
  have hbr : IsBranch H [x, y] := by
    refine isBranch_of_ends_branch htrackxy hne ?_ hx hy
    intro w hw
    simp [trackInterior] at hw
  obtain ⟨p, q, hpq, hEeq⟩ := hsurj [x, y] hbr
  have hE : trackEdges (B p q) = ({s(x, y)} : Set (Sym2 W)) := by
    rw [← hEeq, trackEdges_list_pair]
  have hsub : (trackEdges (B p q)).Subsingleton := by
    rw [hE]; exact Set.subsingleton_singleton
  have hle := length_le_two_of_trackEdges_subsingleton (hbranch p q hpq).2.isTrackList hsub
  have hιne : ι p ≠ ι q := fun h => hpq.ne (hιinj h)
  have h2 := two_le_length_of_trackFrom_ne (hbranch p q hpq).2 hιne
  have hpair : B p q = [ι p, ι q] := eq_pair_of_length_two (hbranch p q hpq).2 (by omega)
  refine ⟨p, q, hpq, (hdict p q hpq).mpr hpair, ?_⟩
  rw [hpair, trackEdges_list_pair] at hE
  exact Set.singleton_eq_singleton_iff.mp hE

end Core

/-- If `J ≃g K₄` and every zero-length rung of `Rd` is also a zero-length rung of `Rn`, then a
degenerate four-cycle of branch-vertices in `H'` transports to one in `H`. -/
private theorem degenerate_k4_of_zero_rungs {V U : Type*} [Finite U]
    {J : SimpleGraph U} {n n' : ℕ} {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    {Rn Rd : U → U → List V} {ι : U → Fin n} {B : U → U → List (Fin n)}
    {ι' : U → Fin n'} {B' : U → U → List (Fin n')}
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hzero : ∀ u v : U, J.Adj u v → pathLength (Rd u v) = 0 → pathLength (Rn u v) = 0)
    (hιinj : Function.Injective ι) (hrange : Set.range ι = branchVertices H)
    (hbranch : ∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v))
    (hdictH : ∀ u v : U, J.Adj u v → (pathLength (Rn u v) = 0 ↔ B u v = [ι u, ι v]))
    (hι'inj : Function.Injective ι') (hrange' : Set.range ι' = branchVertices H')
    (hbranch' : ∀ u v : U, J.Adj u v → IsBranch H' (B' u v) ∧ IsTrackFrom H' (B' u v) (ι' u) (ι' v))
    (hdictH' : ∀ u v : U, J.Adj u v → (pathLength (Rd u v) = 0 ↔ B' u v = [ι' u, ι' v]))
    (hsurj' : ∀ q : List (Fin n'), IsBranch H' q →
      ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B' u v))
    (hdegK4 : ∃ a b c d : Fin n', [a, b, c, d].Nodup ∧
      H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c d ∧ H'.Adj d a ∧
      branchVertices H' ⊆ {a, b, c, d}) :
    ∃ a b c d : Fin n, [a, b, c, d].Nodup ∧
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a ∧
      branchVertices H ⊆ {a, b, c, d} := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda, hbvsub⟩ := hdegK4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true, not_or, or_false] at hnd
  obtain ⟨⟨hab1, hac1, had1⟩, ⟨hbc1, hbd1⟩, hcd1⟩ := hnd
  have hcardU : Fintype.card U = 4 := by
    obtain ⟨e⟩ := hK4; simpa using Fintype.card_congr e.toEquiv
  have hncard4 : ({a, b, c, d} : Set (Fin n')).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab1, hac1, had1]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hbc1, hbd1]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hcd1]) (Set.toFinite _), Set.ncard_singleton]
  have hrangeEq : Set.range ι' = ({a, b, c, d} : Set (Fin n')) := by
    refine Set.eq_of_subset_of_ncard_le (hrange' ▸ hbvsub) ?_ (Set.toFinite _)
    rw [hncard4, Set.ncard_range_of_injective hι'inj, Nat.card_eq_fintype_card, hcardU]
  have hbv' : ∀ z ∈ ({a, b, c, d} : Set (Fin n')), z ∈ branchVertices H' := fun z hz => by
    rw [← hrange', hrangeEq]; exact hz
  obtain ⟨ua, hua⟩ : a ∈ Set.range ι' := by rw [hrangeEq]; simp
  obtain ⟨ub, hub⟩ : b ∈ Set.range ι' := by rw [hrangeEq]; simp
  obtain ⟨uc, huc⟩ : c ∈ Set.range ι' := by rw [hrangeEq]; simp
  obtain ⟨ud, hud⟩ : d ∈ Set.range ι' := by rw [hrangeEq]; simp
  have step : ∀ x y : Fin n', H'.Adj x y → ∀ ux uy : U, ι' ux = x → ι' uy = y →
      x ∈ branchVertices H' → y ∈ branchVertices H' → H.Adj (ι ux) (ι uy) := by
    intro x y hxy ux uy hux huy hxb hyb
    obtain ⟨p, q, hpq, hzeroD, hs⟩ := edge_to_zero_rung hbranch' hdictH' hsurj' hι'inj hxy hxb hyb
    have hHadj := adj_of_zero_length_rung hbranch hdictH hpq (hzero p q hpq hzeroD)
    rw [← hux, ← huy] at hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hι'inj h1, ← hι'inj h2]; exact hHadj
    · rw [← hι'inj h1, ← hι'inj h2]; exact hHadj.symm
  have hA := step a b hab ua ub hua hub (hbv' a (by simp)) (hbv' b (by simp))
  have hB := step b c hbc ub uc hub huc (hbv' b (by simp)) (hbv' c (by simp))
  have hC := step c d hcd uc ud huc hud (hbv' c (by simp)) (hbv' d (by simp))
  have hD := step d a hda ud ua hud hua (hbv' d (by simp)) (hbv' a (by simp))
  have huab : ua ≠ ub := fun h => hab1 (by rw [← hua, ← hub, h])
  have huac : ua ≠ uc := fun h => hac1 (by rw [← hua, ← huc, h])
  have huad : ua ≠ ud := fun h => had1 (by rw [← hua, ← hud, h])
  have hubc : ub ≠ uc := fun h => hbc1 (by rw [← hub, ← huc, h])
  have hubd : ub ≠ ud := fun h => hbd1 (by rw [← hub, ← hud, h])
  have hucd : uc ≠ ud := fun h => hcd1 (by rw [← huc, ← hud, h])
  refine ⟨ι ua, ι ub, ι uc, ι ud, ?_, hA, hB, hC, hD, ?_⟩
  · simp [hιinj.eq_iff, huab, huac, huad, hubc, hubd, hucd]
  · intro w hw
    rw [← hrange] at hw
    obtain ⟨u, rfl⟩ := hw
    have hmem : ι' u ∈ ({a, b, c, d} : Set (Fin n')) := hrangeEq ▸ ⟨u, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h | h
    · exact Or.inl (by rw [hι'inj (h.trans hua.symm)])
    · exact Or.inr (Or.inl (by rw [hι'inj (h.trans hub.symm)]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hι'inj (h.trans huc.symm)])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hι'inj (h.trans hud.symm)])))

/-- If `J` and `H'` are both isomorphic to `K₃,₃` and every zero-length rung of `Rd` is also a
zero-length rung of `Rn`, then `H` is isomorphic to `K₃,₃`. -/
private theorem iso_k33_of_zero_rungs {V U : Type*} [Finite U]
    {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {n n' : ℕ} {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    (hsubH : IsSubdivision J H)
    {Rn Rd : U → U → List V} {ι : U → Fin n} {B : U → U → List (Fin n)}
    {ι' : U → Fin n'} {B' : U → U → List (Fin n')}
    (hK33J : Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hK33H' : Nonempty (H' ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (hzero : ∀ u v : U, J.Adj u v → pathLength (Rd u v) = 0 → pathLength (Rn u v) = 0)
    (hιinj : Function.Injective ι) (hrange : Set.range ι = branchVertices H)
    (hbranch : ∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v))
    (hdictH : ∀ u v : U, J.Adj u v → (pathLength (Rn u v) = 0 ↔ B u v = [ι u, ι v]))
    (hsurj : ∀ q : List (Fin n), IsBranch H q →
      ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v))
    (hι'inj : Function.Injective ι') (hrange' : Set.range ι' = branchVertices H')
    (hbranch' : ∀ u v : U, J.Adj u v → IsBranch H' (B' u v) ∧ IsTrackFrom H' (B' u v) (ι' u) (ι' v))
    (hdictH' : ∀ u v : U, J.Adj u v → (pathLength (Rd u v) = 0 ↔ B' u v = [ι' u, ι' v])) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨eJ⟩ := hK33J
  obtain ⟨eH'⟩ := hK33H'
  have hcard : Fintype.card U = Fintype.card (Fin n') := by
    rw [Fintype.card_congr eJ.toEquiv, Fintype.card_congr eH'.toEquiv]
  have hbij : Function.Bijective ι' :=
    (Fintype.bijective_iff_injective_and_card ι').mpr ⟨hι'inj, hcard⟩
  have hbvuniv : branchVertices H' = (Set.univ : Set (Fin n')) := by
    rw [← hrange', hbij.2.range_eq]
  have hallN : ∀ p q : U, J.Adj p q → pathLength (Rn p q) = 0 := by
    intro p q hpq
    refine hzero p q hpq ?_
    obtain ⟨hbr', htf'⟩ := hbranch' p q hpq
    have hlen : (B' p q).length ≤ 2 := by
      by_contra hc
      exact hbr'.2.1 _ (mem_trackInterior_getElem (B' p q) 0 (by omega))
        (hbvuniv ▸ Set.mem_univ _)
    have h2 := two_le_length_of_trackFrom_ne htf' (fun h => hpq.ne (hι'inj h))
    exact (hdictH' p q hpq).mpr (eq_pair_of_length_two htf' (by omega))
  obtain ⟨ι₀, T, hι₀inj, htrack0, hlen0, hrev0, hdisj0, hnew0, hcover0, hedges0⟩ := hsubH
  have hdegJ : ∀ u : U, 3 ≤ (J.neighborSet u).ncard := three_le_degree_of_three_connected J hJ
  have hrange0 : Set.range ι₀ = branchVertices H :=
    Set.Subset.antisymm (range_subset_branchVertices hι₀inj htrack0 hlen0 hdisj0 hnew0 hdegJ)
      (branchVertices_subset_range htrack0 hrev0 hdisj0 hcover0 hedges0)
  have hTshort : ∀ p q : U, J.Adj p q → (T p q).length ≤ 2 := by
    intro p q hpq
    have hbr : IsBranch H (T p q) := isBranch_of_ends_branch (htrack0 p q hpq)
      (fun h => hpq.ne (hι₀inj h)) (fun w hw => hrange0 ▸ hnew0 p q hpq w hw)
      (hrange0 ▸ ⟨p, rfl⟩) (hrange0 ▸ ⟨q, rfl⟩)
    obtain ⟨x, y, hxy, hEq⟩ := hsurj (T p q) hbr
    have hBpair : B x y = [ι x, ι y] := (hdictH x y hxy).mp (hallN x y hxy)
    have hsub : (trackEdges (T p q)).Subsingleton := by
      rw [hEq, hBpair, trackEdges_list_pair]; exact Set.subsingleton_singleton
    exact length_le_two_of_trackEdges_subsingleton (htrack0 p q hpq).isTrackList hsub
  have hιsurj : Function.Surjective ι := by
    intro w
    rcases hcover0 w with ⟨u, rfl⟩ | ⟨p, q, hpq, hw⟩
    · have hmem : ι₀ u ∈ Set.range ι := by rw [hrange, ← hrange0]; exact ⟨u, rfl⟩
      exact hmem
    · have h1 := three_le_length_of_mem_trackInterior hw
      have h2 := hTshort p q hpq
      omega
  have hadj_iff : ∀ x y : U, H.Adj (ι x) (ι y) ↔ J.Adj x y := fun x y =>
    ⟨fun h => by
      obtain ⟨p, q, hpq, -, hs⟩ := edge_to_zero_rung hbranch hdictH hsurj hιinj h
        (hrange ▸ ⟨x, rfl⟩) (hrange ▸ ⟨y, rfl⟩)
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hιinj h1, ← hιinj h2]; exact hpq
      · rw [← hιinj h2, ← hιinj h1]; exact hpq.symm,
    fun h => adj_of_zero_length_rung hbranch hdictH h (hallN x y h)⟩
  let eqv : J ≃g H :=
    { toEquiv := Equiv.ofBijective ι ⟨hιinj, hιsurj⟩
      map_rel_iff' := @fun x y => hadj_iff x y }
  exact ⟨eqv.symm.trans eJ⟩

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected. If a choice of rungs forms a
nondegenerate appearance of `J` and another choice forms a degenerate appearance, then for some edge
`uv` of `J` the second choice has a rung of length zero and the first has a rung of length at least
one. -/
theorem exists_zero_rung_of_degenerate {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    {n n' : ℕ} {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    {Rn Rd : U → U → List V}
    (hforms : FormsLineGraph G J S N Rn H) (hnondeg : NondegenerateAppearance J H)
    (hforms' : FormsLineGraph G J S N Rd H') (hdeg : DegenerateAppearance J H') :
    ∃ u v : U, J.Adj u v ∧ pathLength (Rd u v) = 0 ∧ 1 ≤ pathLength (Rn u v) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  by_contra hcontra
  push Not at hcontra
  have hzero : ∀ u v : U, J.Adj u v → pathLength (Rd u v) = 0 → pathLength (Rn u v) = 0 :=
    fun u v huv h => by have := hcontra u v huv h; omega
  obtain ⟨ι, B, hιinj, hrange, hbranch, hdictH, hsurj⟩ :=
    exists_branch_dictionary_of_formsLineGraph G J hJ S N hSN H Rn hforms
  obtain ⟨ι', B', hι'inj, hrange', hbranch', hdictH', hsurj'⟩ :=
    exists_branch_dictionary_of_formsLineGraph G J hJ S N hSN H' Rd hforms'
  apply hnondeg
  rcases hdeg with ⟨hK4, hdegK4⟩ | ⟨hnK4, hK33J, hK33H'⟩
  · exact Or.inl ⟨hK4, degenerate_k4_of_zero_rungs hK4 hzero hιinj hrange hbranch hdictH
      hι'inj hrange' hbranch' hdictH' hsurj' hdegK4⟩
  · obtain ⟨-, ⟨hsubH, -⟩, -⟩ := hforms
    exact Or.inr ⟨hnK4, hK33J, iso_k33_of_zero_rungs hJ hsubH hK33J hK33H' hzero hιinj hrange
      hbranch hdictH hsurj hι'inj hrange' hbranch' hdictH'⟩

end PaperLib.PerfectGraph
