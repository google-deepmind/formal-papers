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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about end cliques and rungs

This file collects facts used to build the balanced skew partition in the overshadowed appearance
argument. It covers the cliques at branch-vertices, the ends and middle of a rung, and connected
sets split by a separation.

## Main results

* `sep_split`: a connected set inside two anticomplete sets lies in one of them
* `rung_meets_end_cliques_once`: a rung meets each end clique in one vertex
* `exists_even_rung_path`: an even path through the appearance that avoids the end cliques
* `not_connectedSet_of_split`: a set split into two anticomplete parts is not connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### A separation lemma -/

/-- If there is no `Γ`-edge between `P` and `Q`, then any `Γ`-connected subset of `P ∪ Q`
lies entirely inside `P` or entirely inside `Q`. -/
theorem sep_split {V : Type*} (Γ : SimpleGraph V) (P Q D : Set V)
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, ¬ Γ.Adj p q)
    (hD : D ⊆ P ∪ Q) (hconn : (Γ.induce D).Preconnected) :
    (∀ x ∈ D, x ∈ P) ∨ (∀ x ∈ D, x ∈ Q) := by
  classical
  by_cases hall : ∀ x ∈ D, x ∈ P
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨d, hdD, hdP⟩ := hall
    have hdQ : d ∈ Q := (hD hdD).resolve_left hdP
    right
    have key : ∀ (a b : ↥D), (Γ.induce D).Walk a b → ((a : V) ∈ Q → (b : V) ∈ Q) := by
      intro a b w
      induction w with
      | nil => exact fun h => h
      | @cons x y z hxy w ih =>
        intro hx
        refine ih ?_
        rcases hD y.2 with hyP | hyQ
        · exact absurd hxy.symm (hsep (y : V) hyP (x : V) hx)
        · exact hyQ
    intro x hxD
    obtain ⟨w⟩ := hconn ⟨d, hdD⟩ ⟨x, hxD⟩
    exact key _ _ w hdQ

/-! ### Elementary facts about `vertexStar` -/

variable {V W : Type*}

/-- Two edges of `H` with the same image under the appearance are equal. -/
theorem appearance_image_injective {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (h : (↑(φ ⟨e, he⟩) : V) = (↑(φ ⟨f, hf⟩) : V)) : e = f := by
  have h1 : (⟨e, he⟩ : H.edgeSet) = ⟨f, hf⟩ := φ.injective (Subtype.ext h)
  exact congrArg Subtype.val h1

/-- The clique `vertexStar` at a vertex lies in the appearance. -/
theorem nset_subset_K (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) : vertexStar G H K φ c ⊆ K := by
  rintro x ⟨e, he, -, rfl⟩
  exact Subtype.coe_prop _

private theorem mem_nset (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) {e : Sym2 W} (he : e ∈ H.edgeSet) (hce : c ∈ e) :
    (↑(φ ⟨e, he⟩) : V) ∈ vertexStar G H K φ c := ⟨e, he, ⟨he, hce⟩, rfl⟩

/-- `N_c` is a clique of `G`: two distinct edges of `H` at `c` meet, so are adjacent in `L(H)`. -/
theorem nset_clique (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) :
    ∀ x ∈ vertexStar G H K φ c, ∀ y ∈ vertexStar G H K φ c, x ≠ y → G.Adj x y := by
  rintro x ⟨e, he, hec, rfl⟩ y ⟨f, hf, hfc, rfl⟩ hne
  have hEne : (⟨e, he⟩ : H.edgeSet) ≠ ⟨f, hf⟩ := fun hcon => hne (by rw [hcon])
  have hadj : H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨hEne, c, hec.2, hfc.2⟩
  exact φ.map_rel_iff.mpr hadj

/-- A branch-vertex `c` gives at least two distinct vertices of `N_c`. -/
theorem nset_two [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) (hc : c ∈ branchVertices H) :
    ∃ x y, x ∈ vertexStar G H K φ c ∧ y ∈ vertexStar G H K φ c ∧ x ≠ y := by
  classical
  have hcard : 3 ≤ (H.neighborSet c).ncard := (mem_branchVertices_iff.mp hc)
  obtain ⟨w₁, hw₁⟩ : (H.neighborSet c).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hdiff : (H.neighborSet c \ {w₁}).ncard = (H.neighborSet c).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hw₁
  obtain ⟨w₂, hw₂⟩ : (H.neighborSet c \ {w₁}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hne : w₁ ≠ w₂ := fun h => hw₂.2 (by rw [← h]; rfl)
  have he₁ : s(c, w₁) ∈ H.edgeSet := hw₁
  have he₂ : s(c, w₂) ∈ H.edgeSet := hw₂.1
  refine ⟨_, _, mem_nset G H K φ c he₁ (by simp), mem_nset G H K φ c he₂ (by simp), ?_⟩
  intro hcon
  have := appearance_image_injective φ he₁ he₂ hcon
  exact hne (Sym2.congr_right.mp this)

/-! ### Bipartite parity along a track -/

/-- Along a track of a bipartite graph the colour alternates. -/
private theorem track_colour {H : SimpleGraph W} (col : H.Coloring (Fin 2)) {q : List W}
    (hq : IsTrackList H q) :
    ∀ (i : ℕ) (hi : i < q.length) (h0 : 0 < q.length),
      ((col (q[i]'hi) : ℕ) + i) % 2 = ((col (q[0]'h0) : ℕ)) % 2 := by
  intro i
  induction i with
  | zero => intro hi h0; simp
  | succ n ih =>
    intro hi h0
    have hn : n < q.length := by omega
    have hprev := ih hn h0
    have hadj : H.Adj (q[n]'hn) (q[n + 1]'hi) := hq.adj n (by omega)
    have hcol : col (q[n]'hn) ≠ col (q[n + 1]'hi) := col.valid hadj
    have hne : ((col (q[n]'hn) : ℕ)) ≠ ((col (q[n + 1]'hi) : ℕ)) := fun h => hcol (Fin.ext h)
    have b1 : ((col (q[n]'hn) : ℕ)) < 2 := (col (q[n]'hn)).isLt
    have b2 : ((col (q[n + 1]'hi) : ℕ)) < 2 := (col (q[n + 1]'hi)).isLt
    omega

/-! ### List end lemmas -/

private theorem head_getElem' {α : Type*} {l : List α} {a : α} (h : l.head? = some a)
    (h0 : 0 < l.length) : l[0]'h0 = a := by
  cases l with
  | nil => simp at h0
  | cons x t => simp only [List.head?_cons, Option.some.injEq] at h; simpa using h

private theorem last_getElem' {α : Type*} {l : List α} {b : α} (h : l.getLast? = some b)
    (h0 : 0 < l.length) : l[l.length - 1]'(by omega) = b := by
  have hne : l ≠ [] := by intro hc; subst hc; simp at h0
  have h1 : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [h] at h1
  have h2 : b = l.getLast hne := Option.some_injective _ h1
  rw [h2]
  exact (List.getLast_eq_getElem hne).symm

/-! ### Parity of a track in a bipartite host -/

private theorem colour_ends {H : SimpleGraph W} (col : H.Coloring (Fin 2)) {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) :
    ((col b : ℕ) + trackLength q) % 2 = ((col a : ℕ)) % 2 := by
  have h0 : 0 < q.length := List.length_pos_iff.mpr hfrom.ne_nil
  have ha : q[0]'h0 = a := head_getElem' hfrom.head?_eq h0
  have hb : q[q.length - 1]'(by omega) = b := last_getElem' hfrom.getLast?_eq h0
  have hcol := track_colour col hfrom.isTrackList (q.length - 1) (by omega) h0
  rw [ha, hb] at hcol
  simpa [trackLength] using hcol

/-- The two ends of an odd track have different colours. -/
theorem colour_ne_of_odd {H : SimpleGraph W} (col : H.Coloring (Fin 2)) {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) (hodd : Odd (trackLength q)) : col a ≠ col b := by
  have h := colour_ends col hfrom
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at h
  intro hcon
  rw [hcon] at h
  omega

private theorem track_odd_of_colour_ne {H : SimpleGraph W} (col : H.Coloring (Fin 2)) {q : List W}
    {a b : W} (hfrom : IsTrackFrom H q a b) (hne : col a ≠ col b) : Odd (trackLength q) := by
  have h := colour_ends col hfrom
  have hne' : ((col a : Fin 2) : ℕ) ≠ ((col b : Fin 2) : ℕ) := fun hh => hne (Fin.ext hh)
  rcases Nat.even_or_odd (trackLength q) with hev | ho
  · exfalso
    obtain ⟨k, hk⟩ := hev
    rw [hk] at h
    omega
  · exact ho

private theorem no_common_neighbour {H : SimpleGraph W} (col : H.Coloring (Fin 2)) {a b : W}
    (hne : col a ≠ col b) (z : W) (h1 : H.Adj a z) (h2 : H.Adj b z) : False := by
  have c1 : ((col a : Fin 2) : ℕ) ≠ ((col z : Fin 2) : ℕ) := fun hh => col.valid h1 (Fin.ext hh)
  have c2 : ((col b : Fin 2) : ℕ) ≠ ((col z : Fin 2) : ℕ) := fun hh => col.valid h2 (Fin.ext hh)
  have c3 : ((col a : Fin 2) : ℕ) ≠ ((col b : Fin 2) : ℕ) := fun hh => hne (Fin.ext hh)
  have b1 : ((col a : Fin 2) : ℕ) < 2 := (col a).isLt
  have b2 : ((col b : Fin 2) : ℕ) < 2 := (col b).isLt
  have b3 : ((col z : Fin 2) : ℕ) < 2 := (col z).isLt
  omega

/-- If `c₁` and `c₂` are nonadjacent and have different colours, then their cliques are
anticomplete. An edge at `c₁` and an edge at `c₂` cannot meet. -/
theorem nset_anticomplete {H : SimpleGraph W} (col : H.Coloring (Fin 2)) (G : SimpleGraph V)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) {c₁ c₂ : W}
    (hcol : col c₁ ≠ col c₂) (hnadj : ¬ H.Adj c₁ c₂) :
    G.IsAntiCompleteBetween (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) := by
  rintro x ⟨e, he, hec, rfl⟩ y ⟨f, hf, hfc, rfl⟩ hadj
  have hne : c₁ ≠ c₂ := fun h => hcol (by rw [h])
  have hlg : H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := φ.map_rel_iff.mp hadj
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hlg
  obtain ⟨-, z, hze, hzf⟩ := hlg
  by_cases hz1 : z = c₁
  · subst hz1
    have hfe : f = s(z, c₂) := (Sym2.mem_and_mem_iff hne).mp ⟨hzf, hfc.2⟩
    rw [hfe] at hf
    exact hnadj hf
  · by_cases hz2 : z = c₂
    · subst hz2
      have hee : e = s(c₁, z) := (Sym2.mem_and_mem_iff hne).mp ⟨hec.2, hze⟩
      rw [hee] at he
      exact hnadj he
    · have he' : e = s(c₁, z) := (Sym2.mem_and_mem_iff (Ne.symm hz1)).mp ⟨hec.2, hze⟩
      have hf' : f = s(c₂, z) := (Sym2.mem_and_mem_iff (Ne.symm hz2)).mp ⟨hfc.2, hzf⟩
      refine no_common_neighbour col hcol z ?_ ?_
      · rw [he'] at he; exact he
      · rw [hf'] at hf; exact hf

/-! ### The edges of a track at its two ends -/

private theorem first_edge_mem {q : List W} (h1 : 1 < q.length) :
    s(q[0]'(by omega), q[1]'h1) ∈ trackEdges q := ⟨0, h1, rfl⟩

private theorem last_edge_mem {q : List W} (h1 : 1 < q.length) :
    s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) ∈ trackEdges q := by
  have hidx : q.length - 2 + 1 = q.length - 1 := by omega
  refine ⟨q.length - 2, by omega, ?_⟩
  congr 1
  exact (getElem_eq_of_index_eq q hidx
    (by omega) (by omega)).symm

private theorem trackEdges_eq_first {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b)
    (h1 : 1 < q.length) {e : Sym2 W} (he : e ∈ trackEdges q) (hae : a ∈ e) :
    e = s(q[0]'(by omega), q[1]'h1) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd : q.Nodup := hfrom.nodup
  have ha : q[0]'(by omega : 0 < q.length) = a := head_getElem' hfrom.head?_eq (by omega)
  have hdisj : a = q[i]'(by omega) ∨ a = q[i + 1]'hi := by simpa using hae
  have hi0 : i = 0 := by
    rcases hdisj with h | h
    · have hq : q[i]'(by omega) = q[0]'(by omega : 0 < q.length) := by rw [← h, ha]
      exact hnd.getElem_inj_iff.mp hq
    · have hq : q[i + 1]'hi = q[0]'(by omega : 0 < q.length) := by rw [← h, ha]
      have := hnd.getElem_inj_iff.mp hq
      omega
  subst hi0
  rfl

private theorem trackEdges_eq_last {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b)
    (h1 : 1 < q.length) {e : Sym2 W} (he : e ∈ trackEdges q) (hbe : b ∈ e) :
    e = s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd : q.Nodup := hfrom.nodup
  have hb : q[q.length - 1]'(by omega) = b := last_getElem' hfrom.getLast?_eq (by omega)
  have hdisj : b = q[i]'(by omega) ∨ b = q[i + 1]'hi := by simpa using hbe
  have hi0 : i = q.length - 2 := by
    rcases hdisj with h | h
    · have hq : q[i]'(by omega) = q[q.length - 1]'(by omega : q.length - 1 < q.length) := by
        rw [← h, hb]
      have := hnd.getElem_inj_iff.mp hq
      omega
    · have hq : q[i + 1]'hi = q[q.length - 1]'(by omega : q.length - 1 < q.length) := by
        rw [← h, hb]
      have := hnd.getElem_inj_iff.mp hq
      omega
  subst hi0
  have hidx : q.length - 2 + 1 = q.length - 1 := by omega
  congr 1
  exact getElem_eq_of_index_eq q hidx
    (by omega) (by omega)

/-- The edges of a track are edges of the host graph. -/
theorem isTrackList_trackEdges_subset {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q) :
    trackEdges q ⊆ H.edgeSet := by
  rintro e ⟨i, hi, rfl⟩
  exact hq.adj i hi

private theorem exists_first_edge {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b)
    (h1 : 1 < q.length) : ∃ e, e ∈ trackEdges q ∧ a ∈ e := by
  refine ⟨s(q[0]'(by omega), q[1]'h1), first_edge_mem h1, ?_⟩
  have ha : q[0]'(by omega : 0 < q.length) = a := head_getElem' hfrom.head?_eq (by omega)
  rw [← ha]
  simp

private theorem exists_last_edge {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b)
    (h1 : 1 < q.length) : ∃ e, e ∈ trackEdges q ∧ b ∈ e := by
  refine ⟨s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)), last_edge_mem h1, ?_⟩
  have hb : q[q.length - 1]'(by omega) = b := last_getElem' hfrom.getLast?_eq (by omega)
  rw [← hb]
  simp

private theorem trackEdges_first_unique {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) (h1 : 1 < q.length) {e f : Sym2 W}
    (he : e ∈ trackEdges q) (hf : f ∈ trackEdges q) (hae : a ∈ e) (haf : a ∈ f) : e = f := by
  rw [trackEdges_eq_first hfrom h1 he hae, trackEdges_eq_first hfrom h1 hf haf]

private theorem trackEdges_last_unique {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) (h1 : 1 < q.length) {e f : Sym2 W}
    (he : e ∈ trackEdges q) (hf : f ∈ trackEdges q) (hbe : b ∈ e) (hbf : b ∈ f) : e = f := by
  rw [trackEdges_eq_last hfrom h1 he hbe, trackEdges_eq_last hfrom h1 hf hbf]

/-! ### The two ends of the rung -/

/-- The rung of a branch from `c₁` to `c₂` meets each of the cliques at `c₁` and `c₂` in exactly one
vertex. -/
theorem rung_meets_end_cliques_once (G : SimpleGraph V) {H : SimpleGraph W} (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) {B : List W} {c₁ c₂ : W} (hfrom : IsTrackFrom H B c₁ c₂)
    (h1 : 1 < B.length) (Rset : Set V)
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)}) :
    ∃ r₁ r₂ : V, vertexStar G H K φ c₁ ∩ Rset = {r₁} ∧ vertexStar G H K φ c₂ ∩ Rset = {r₂} := by
  classical
  obtain ⟨e₁, he₁mem, he₁c⟩ := exists_first_edge hfrom h1
  obtain ⟨e₂, he₂mem, he₂c⟩ := exists_last_edge hfrom h1
  have he₁E : e₁ ∈ H.edgeSet := isTrackList_trackEdges_subset hfrom.isTrackList he₁mem
  have he₂E : e₂ ∈ H.edgeSet := isTrackList_trackEdges_subset hfrom.isTrackList he₂mem
  refine ⟨(↑(φ ⟨e₁, he₁E⟩) : V), (↑(φ ⟨e₂, he₂E⟩) : V), ?_, ?_⟩
  · apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact ⟨mem_nset G H K φ c₁ he₁E he₁c, by rw [hRset]; exact ⟨e₁, he₁E, he₁mem, rfl⟩⟩
    · rintro x ⟨⟨f, hf, hfc, rfl⟩, hxR⟩
      rw [hRset] at hxR
      obtain ⟨g, hg, hgmem, hxg⟩ := hxR
      have hfg : f = g := appearance_image_injective φ hf hg hxg
      subst hfg
      have : f = e₁ := trackEdges_first_unique hfrom h1 hgmem he₁mem hfc.2 he₁c
      subst this
      rfl
  · apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact ⟨mem_nset G H K φ c₂ he₂E he₂c, by rw [hRset]; exact ⟨e₂, he₂E, he₂mem, rfl⟩⟩
    · rintro x ⟨⟨f, hf, hfc, rfl⟩, hxR⟩
      rw [hRset] at hxR
      obtain ⟨g, hg, hgmem, hxg⟩ := hxR
      have hfg : f = g := appearance_image_injective φ hf hg hxg
      subst hfg
      have : f = e₂ := trackEdges_last_unique hfrom h1 hgmem he₂mem hfc.2 he₂c
      subst this
      rfl

/-! ### Vertices of `L(H)` off `Nc₁ ∪ Nc₂` -/

/-- If `c` is not an end of the edge `e`, then the image of `e` is not in the clique at `c`. -/
theorem not_mem_nset_of_not_mem (G : SimpleGraph V) {H : SimpleGraph W} (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) {e : Sym2 W} (he : e ∈ H.edgeSet) (hce : c ∉ e) :
    (↑(φ ⟨e, he⟩) : V) ∉ vertexStar G H K φ c := by
  rintro ⟨f, hf, hfc, hxf⟩
  exact hce ((appearance_image_injective φ he hf hxf) ▸ hfc.2)

private theorem middle_edge_not_first {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) {i : ℕ} (hi : i + 1 < q.length) (hi0 : i ≠ 0) :
    a ∉ s(q[i]'(by omega), q[i + 1]'hi) := by
  intro hmem
  have hnd : q.Nodup := hfrom.nodup
  have ha : q[0]'(by omega : 0 < q.length) = a := head_getElem' hfrom.head?_eq (by omega)
  have hdisj : a = q[i]'(by omega) ∨ a = q[i + 1]'hi := by simpa using hmem
  rcases hdisj with h | h
  · have hq : q[i]'(by omega) = q[0]'(by omega : 0 < q.length) := by rw [← h, ha]
    exact hi0 (hnd.getElem_inj_iff.mp hq)
  · have hq : q[i + 1]'hi = q[0]'(by omega : 0 < q.length) := by rw [← h, ha]
    have := hnd.getElem_inj_iff.mp hq
    omega

private theorem middle_edge_not_last {H : SimpleGraph W} {q : List W} {a b : W}
    (hfrom : IsTrackFrom H q a b) {i : ℕ} (hi : i + 1 < q.length) (hil : i + 1 ≠ q.length - 1) :
    b ∉ s(q[i]'(by omega), q[i + 1]'hi) := by
  intro hmem
  have hnd : q.Nodup := hfrom.nodup
  have hb : q[q.length - 1]'(by omega) = b := last_getElem' hfrom.getLast?_eq (by omega)
  have hdisj : b = q[i]'(by omega) ∨ b = q[i + 1]'hi := by simpa using hmem
  rcases hdisj with h | h
  · have hq : q[i]'(by omega) = q[q.length - 1]'(by omega : q.length - 1 < q.length) := by
      rw [← h, hb]
    have := hnd.getElem_inj_iff.mp hq
    omega
  · have hq : q[i + 1]'hi = q[q.length - 1]'(by omega : q.length - 1 < q.length) := by
      rw [← h, hb]
    exact hil (hnd.getElem_inj_iff.mp hq)

/-- A track of length at least three has an edge that avoids both ends. So the rung has a vertex
outside the two end cliques. -/
theorem exists_rung_middle {H : SimpleGraph W} {B : List W} {c₁ c₂ : W}
    (hfrom : IsTrackFrom H B c₁ c₂) (hlen : 3 ≤ trackLength B) :
    ∃ e, e ∈ trackEdges B ∧ c₁ ∉ e ∧ c₂ ∉ e := by
  have hB : 4 ≤ B.length := by simp only [trackLength] at hlen; omega
  refine ⟨s(B[1]'(by omega), B[1 + 1]'(by omega)), ⟨1, by omega, rfl⟩, ?_, ?_⟩
  · exact middle_edge_not_first hfrom (by omega) (by omega)
  · exact middle_edge_not_last hfrom (by omega) (by omega)

/-- If `J` is 3-connected, some edge of `H` is off the branch from `c₁` to `c₂` and avoids both
ends. So `L(H)` has a vertex off the rung and outside the two end cliques. -/
theorem exists_far_edge {U : Type*} [Finite U] [Finite W] {J : SimpleGraph U}
    {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H) {B : List W}
    {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hc₁ : c₁ ∈ branchVertices H) (hc₂ : c₂ ∈ branchVertices H) (hne : c₁ ≠ c₂) :
    ∃ g, g ∈ H.edgeSet ∧ g ∉ trackEdges B ∧ c₁ ∉ g ∧ c₂ ∉ g := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨ι, T, hinj, htrack, hlenT, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hinj htrack
        hlenT
      hdisj hnew hdeg
  have hbr : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev
        hdisj
      hcover hedges
  obtain ⟨a, ha⟩ := hbr hc₁
  obtain ⟨b, hb⟩ := hbr hc₂
  have hab : a ≠ b := by rintro rfl; exact hne (ha.symm.trans hb)
  have hcard : 3 < Fintype.card U := hJ.lt_card.trans_eq Nat.card_eq_fintype_card
  have hsc : ({a, b} : Set U).ncard ≤ 2 := by
    have h1 : ({a, b} : Set U).ncard ≤ ({b} : Set U).ncard + 1 := Set.ncard_insert_le _ _
    simpa using h1
  have hcompl : 2 ≤ ((({a, b} : Set U))ᶜ).ncard := by
    have h1 := Set.ncard_add_ncard_compl ({a, b} : Set U)
    rw [Nat.card_eq_fintype_card] at h1
    omega
  have hconn := hJ.connected_induce_compl ({a, b} : Set U) (by omega)
  obtain ⟨d, hd⟩ : ((({a, b} : Set U))ᶜ).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hdiff : (((({a, b} : Set U))ᶜ) \ {d}).ncard = ((({a, b} : Set U))ᶜ).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hd
  obtain ⟨d', hd'⟩ : (((({a, b} : Set U))ᶜ) \ {d}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hdd' : d ≠ d' := fun h => hd'.2 (by rw [← h]; rfl)
  have hsne : (⟨d, hd⟩ : ↥((({a, b} : Set U))ᶜ)) ≠ ⟨d', hd'.1⟩ := fun h =>
    hdd' (congrArg Subtype.val h)
  obtain ⟨cc, hcadj⟩ :=
      exists_adj_of_reachable
    (hconn.preconnected ⟨d, hd⟩ ⟨d', hd'.1⟩) hsne
  have huv : J.Adj d (cc : U) := hcadj
  have hdna : d ≠ a := fun h => hd (by rw [h]; exact Or.inl rfl)
  have hdnb : d ≠ b := fun h => hd (by rw [h]; exact Or.inr rfl)
  have hcna : (cc : U) ≠ a := fun h => cc.2 (by rw [h]; exact Or.inl rfl)
  have hcnb : (cc : U) ≠ b := fun h => cc.2 (by rw [h]; exact Or.inr rfl)
  -- the first edge of the track of `H` attached to the edge `d (cc)` of `J`
  have hqfrom : IsTrackFrom H (T d (cc : U)) (ι d) (ι (cc : U)) := htrack _ _ huv
  have hq2 : 2 ≤ (T d (cc : U)).length := by
    have := hlenT _ _ huv; simp only [trackLength] at this; omega
  have hadj01 : H.Adj ((T d (cc : U))[0]'(by omega)) ((T d (cc : U))[1]'(by omega)) :=
    hqfrom.adj 0 (by omega)
  have h0 : (T d (cc : U))[0]'(by omega) = ι d := head_getElem' hqfrom.head?_eq (by omega)
  set x : W := (T d (cc : U))[1]'(by omega) with hxdef
  have hg : s(ι d, x) ∈ H.edgeSet := by rw [← h0]; exact hadj01
  -- `x` is not an image of `ι` unless it is `ι (cc)`
  have hxcase : x ∉ Set.range ι ∨ x = ι (cc : U) := by
    by_cases hint : x ∈ trackInterior (T d (cc : U))
    · exact Or.inl (hnew d (cc : U) huv x hint)
    · rcases mem_ends_of_mem hqfrom.head?_eq
          hqfrom.getLast?_eq
        (List.getElem_mem (by omega)) hint with h | h
      · exfalso
        have hnd : (T d (cc : U)).Nodup := hqfrom.nodup
        have h10 : x = (T d (cc : U))[0]'(by omega) := by rw [h0]; exact h
        have h10' : (T d (cc : U))[1]'(by omega) = (T d (cc : U))[0]'(by omega) := h10
        exact absurd (hnd.getElem_inj_iff.mp h10') (by omega)
      · exact Or.inr h
  have hxa : x ≠ ι a := by
    rcases hxcase with h | h
    · exact fun hc => h ⟨a, hc.symm⟩
    · rw [h]; exact fun hc => hcna (hinj hc)
  have hxb : x ≠ ι b := by
    rcases hxcase with h | h
    · exact fun hc => h ⟨b, hc.symm⟩
    · rw [h]; exact fun hc => hcnb (hinj hc)
  refine ⟨s(ι d, x), hg, ?_, ?_, ?_⟩
  · -- not an edge of `B`
    rintro ⟨i, hi, heq⟩
    have hmem : ι d ∈ s((B)[i]'(by omega), (B)[i + 1]'hi) := by rw [← heq]; simp
    have hdB : ι d ∈ B := by
      rcases Sym2.mem_iff.mp hmem with h | h <;> rw [h] <;> exact List.getElem_mem _
    have hdint : ι d ∉ trackInterior B := fun hc => hbranch.2.1 _ hc (hrange ⟨d, rfl⟩)
    rcases mem_ends_of_mem hfrom.head?_eq hfrom.getLast?_eq
        hdB
      hdint with h | h
    · exact hdna (hinj (h.trans ha.symm))
    · exact hdnb (hinj (h.trans hb.symm))
  · rw [← ha]
    intro hc
    rcases Sym2.mem_iff.mp hc with h | h
    · exact hdna (hinj h.symm)
    · exact hxa h.symm
  · rw [← hb]
    intro hc
    rcases Sym2.mem_iff.mp hc with h | h
    · exact hdnb (hinj h.symm)
    · exact hxb h.symm

/-! ### A branch of a subdivision is one of the subdivision's tracks -/

/-- An end of an edge of a track is a vertex of the track. -/
theorem vertex_mem_track_of_edge_mem {q : List W} {e : Sym2 W} (he : e ∈ trackEdges q) {w : W}
    (hw : w ∈ e) : w ∈ q := by
  obtain ⟨i, hi, rfl⟩ := he
  rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> exact List.getElem_mem _

private theorem mem_trackInterior_of_not_range {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W}
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    {u v : U} (huv : J.Adj u v) {w : W} (hw : w ∈ T u v) (hnr : w ∉ Set.range ι) :
    w ∈ trackInterior (T u v) := by
  by_contra hcon
  rcases mem_ends_of_mem (htrack u v huv).head?_eq
    (htrack u v huv).getLast?_eq hw hcon with h | h
  · exact hnr ⟨u, h.symm⟩
  · exact hnr ⟨v, h.symm⟩

private theorem trackEdges_eq_of_sym2_eq' {U : Type*} {J : SimpleGraph U} {T : U → U → List W}
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    {u v u' v' : U} (huv : J.Adj u v) (h : s(u, v) = s(u', v')) :
    trackEdges (T u' v') = trackEdges (T u v) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [hrev _ _ huv, trackEdges_reverse]

private theorem branch_eq_track {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W}
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hdisj : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hedges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    (hrange : Set.range ι ⊆ branchVertices H) (hbrsub : branchVertices H ⊆ Set.range ι)
    {B : List W} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hc₁ : c₁ ∈ branchVertices H) (hc₂ : c₂ ∈ branchVertices H) (hne : c₁ ≠ c₂)
    (hlen : 2 ≤ trackLength B) :
    ∃ u v : U, J.Adj u v ∧ ι u = c₁ ∧ ι v = c₂ ∧ trackEdges (T u v) = trackEdges B := by
  classical
  have hL : 3 ≤ B.length := by simp only [trackLength] at hlen; omega
  -- every edge of `B` lies on some track of the subdivision
  have hlab : ∀ (i : ℕ) (hi : i + 1 < B.length),
      ∃ u v : U, J.Adj u v ∧ s(B[i]'(by omega), B[i + 1]'hi) ∈ trackEdges (T u v) := by
    intro i hi
    have hmem : s(B[i]'(by omega), B[i + 1]'hi) ∈ H.edgeSet := hfrom.adj i hi
    rw [hedges] at hmem
    simpa using hmem
  obtain ⟨u₀, v₀, huv₀, he₀⟩ := hlab 0 (by omega)
  -- all edges of `B` lie on the same track
  have hall : ∀ (i : ℕ) (hi : i + 1 < B.length),
      s(B[i]'(by omega), B[i + 1]'hi) ∈ trackEdges (T u₀ v₀) := by
    intro i
    induction i with
    | zero => intro hi; exact he₀
    | succ n ih =>
      intro hi
      have hn : n + 1 < B.length := by omega
      have hprev := ih hn
      obtain ⟨u, v, huv, he⟩ := hlab (n + 1) hi
      -- the shared vertex `B[n+1]` is internal to `B`, hence not a branch-vertex
      have hwint : B[n + 1]'hn ∈ trackInterior B :=
        mem_trackInterior_getElem B n
            (by omega)
      have hwnb : B[n + 1]'hn ∉ branchVertices H := hbranch.2.1 _ hwint
      have hwnr : B[n + 1]'hn ∉ Set.range ι := fun hc => hwnb (hrange hc)
      have hw₀ : B[n + 1]'hn ∈ T u₀ v₀ := vertex_mem_track_of_edge_mem hprev (by simp)
      have hw₁ : B[n + 1]'hn ∈ T u v := vertex_mem_track_of_edge_mem he (by simp)
      have hi₀ : B[n + 1]'hn ∈ trackInterior (T u₀ v₀) :=
        mem_trackInterior_of_not_range htrack huv₀ hw₀ hwnr
      have hsame : s(u₀, v₀) = s(u, v) := by
        by_contra hcon
        exact hdisj u₀ v₀ u v huv₀ huv hcon _ hi₀ hw₁
      rw [trackEdges_eq_of_sym2_eq' hrev huv₀ hsame] at he
      exact he
  -- hence `trackEdges B ⊆ trackEdges (T u₀ v₀)`, and every vertex of `B` lies on that track
  have hsubE : trackEdges B ⊆ trackEdges (T u₀ v₀) := by
    rintro e ⟨i, hi, rfl⟩
    exact hall i hi
  have hsubV : ∀ w ∈ B, w ∈ T u₀ v₀ := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    by_cases hlast : i + 1 < B.length
    · exact vertex_mem_track_of_edge_mem (hall i hlast) (by simp)
    · have hi' : i = B.length - 1 := by omega
      subst hi'
      refine vertex_mem_track_of_edge_mem (hall (B.length - 2) (by omega)) ?_
      have hidx : B.length - 2 + 1 = B.length - 1 := by omega
      rw [getElem_eq_of_index_eq B hidx
        (by omega) (by omega)]
      simp
  -- maximality of the branch
  have hTint : ∀ w ∈ trackInterior (T u₀ v₀), w ∉ branchVertices H := fun w hw hcon =>
    hnew u₀ v₀ huv₀ w hw (hbrsub hcon)
  have hmax : trackEdges (T u₀ v₀) = trackEdges B :=
    hbranch.2.2 (T u₀ v₀) (htrack u₀ v₀ huv₀).isTrackList hTint hsubE hsubV
  -- identify the two ends
  have hends : ∀ c : W, c ∈ B → c ∈ branchVertices H → c = ι u₀ ∨ c = ι v₀ := by
    intro c hcB hcb
    have hcT : c ∈ T u₀ v₀ := hsubV c hcB
    have hcint : c ∉ trackInterior (T u₀ v₀) := fun hcon =>
      hnew u₀ v₀ huv₀ c hcon (hbrsub hcb)
    exact mem_ends_of_mem
        (htrack u₀ v₀ huv₀).head?_eq
      (htrack u₀ v₀ huv₀).getLast?_eq hcT hcint
  have hc₁B : c₁ ∈ B := List.mem_of_mem_head? hfrom.head?_eq
  have hc₂B : c₂ ∈ B := List.mem_of_mem_getLast? hfrom.getLast?_eq
  rcases hends c₁ hc₁B hc₁ with h1 | h1 <;> rcases hends c₂ hc₂B hc₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨u₀, v₀, huv₀, h1.symm, h2.symm, hmax⟩
  · refine ⟨v₀, u₀, huv₀.symm, h1.symm, h2.symm, ?_⟩
    rw [hrev u₀ v₀ huv₀, trackEdges_reverse]
    exact hmax
  · exact absurd (h1.trans h2.symm) hne

/-! ### Prefixes and suffixes of a track -/

private theorem trackEdges_subset_of_prefix {pre suf : List W} :
    trackEdges pre ⊆ trackEdges (pre ++ suf) := by
  rintro e ⟨i, hi, rfl⟩
  refine ⟨i, by simp only [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

private theorem trackEdges_subset_of_suffix {pre suf : List W} :
    trackEdges suf ⊆ trackEdges (pre ++ suf) := by
  rintro e ⟨i, hi, rfl⟩
  refine ⟨pre.length + i, by simp only [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  congr 2
  omega

/-! ### Reshaping `expandTracks` so its first and last blocks are whole tracks -/

section Expand

variable {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

private theorem expandTracks_cons_cons' (hS : SubdivWitness J H ι T) (x y : U) (rest : List U)
    (hxy : J.Adj x y) (hch : List.IsChain J.Adj (y :: rest)) :
    expandTracks ι T (x :: y :: rest) = T x y ++ (expandTracks ι T (y :: rest)).tail := by
  have hlast : (T x y).dropLast ++ [ι y] = T x y :=
    List.dropLast_append_getLast? (ι y) (hS.track_getLast? hxy)
  have hhead : (expandTracks ι T (y :: rest)).head? = some (ι y) := by
    rw [expandTracks_head? hS (y :: rest) hch]; rfl
  have hsplit : expandTracks ι T (y :: rest) = ι y :: (expandTracks ι T (y :: rest)).tail :=
    (List.cons_head?_tail hhead).symm
  calc expandTracks ι T (x :: y :: rest)
      = (T x y).dropLast ++ expandTracks ι T (y :: rest) := expandTracks_cons_cons x y rest
    _ = (T x y).dropLast ++ (ι y :: (expandTracks ι T (y :: rest)).tail) := by rw [← hsplit]
    _ = ((T x y).dropLast ++ [ι y]) ++ (expandTracks ι T (y :: rest)).tail := by simp
    _ = T x y ++ (expandTracks ι T (y :: rest)).tail := by rw [hlast]

private theorem trackEdges_expand_prefix (hS : SubdivWitness J H ι T) {x y : U} {rest : List U}
    (hxy : J.Adj x y) (hch : List.IsChain J.Adj (y :: rest)) :
    trackEdges (T x y) ⊆ trackEdges (expandTracks ι T (x :: y :: rest)) := by
  rw [expandTracks_cons_cons' hS x y rest hxy hch]
  exact trackEdges_subset_of_prefix

private theorem trackEdges_expand_suffix (hS : SubdivWitness J H ι T) {q : List U} {z x : U}
    (hz : q.getLast? = some z) (hch : List.IsChain J.Adj (q ++ [x])) (hzx : J.Adj z x) :
    trackEdges (T z x) ⊆ trackEdges (expandTracks ι T (q ++ [x])) := by
  have hq : List.IsChain J.Adj q := (List.isChain_append.mp hch).1
  have hEq := expandTracks_append_singleton hS q z x hz hch
  have hElast : (expandTracks ι T q).getLast? = some (ι z) := by
    rw [expandTracks_getLast? hS q hq, hz]; rfl
  have hdrop : (expandTracks ι T q).dropLast ++ [ι z] = expandTracks ι T q :=
    List.dropLast_append_getLast? (ι z) hElast
  have hTsplit : T z x = ι z :: (T z x).tail :=
    (List.cons_head?_tail (hS.track_head? hzx)).symm
  have hstep : expandTracks ι T (q ++ [x]) = (expandTracks ι T q).dropLast ++ T z x := by
    calc expandTracks ι T (q ++ [x]) = expandTracks ι T q ++ (T z x).tail := hEq
      _ = ((expandTracks ι T q).dropLast ++ [ι z]) ++ (T z x).tail := by rw [hdrop]
      _ = (expandTracks ι T q).dropLast ++ (ι z :: (T z x).tail) := by simp
      _ = (expandTracks ι T q).dropLast ++ T z x := by rw [← hTsplit]
  rw [hstep]
  exact trackEdges_subset_of_suffix

end Expand

/-! ### A track of `J` from `a` to `b` with prescribed first and last edges -/

section JTrack

variable {U : Type*} [Fintype U] {J : SimpleGraph U}

omit [Fintype U] in
/-- A connected set contains a track between any two of its vertices. -/
private theorem exists_track_in_connected (S : Set U) (hS : ConnectedSet J S) {v w : U}
    (hv : v ∈ S) (hw : w ∈ S) :
    ∃ P : List U, IsTrackFrom J P v w ∧ ∀ x ∈ P, x ∈ S := by
  obtain ⟨a, ha, b, hb, P, hP, hPS, -, -⟩ :=
    exists_track_meeting_sets_only_at_ends J S {v} {w} hS
      ⟨v, rfl⟩ ⟨w, rfl⟩ (Set.singleton_subset_iff.mpr hv) (Set.singleton_subset_iff.mpr hw)
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact ⟨P, hP, hPS⟩

omit [Fintype U] in
private theorem exists_J_track [Finite U] (hJ : IsKConnected J 3) {a b v w : U} (hab : a ≠ b)
    (hav : J.Adj a v) (hbw : J.Adj b w) (hvb : v ≠ b) (hwa : w ≠ a) :
    ∃ t : List U, IsTrackFrom J (a :: (v :: t ++ [b])) a b ∧ (v :: t).getLast? = some w := by
  classical
  have hva : v ≠ a := (hav.ne).symm
  have hwb : w ≠ b := (hbw.ne).symm
  have hcard : ({a, b} : Set U).ncard < 3 := by
    have h1 : ({a, b} : Set U).ncard ≤ ({b} : Set U).ncard + 1 := Set.ncard_insert_le _ _
    simp only [Set.ncard_singleton] at h1
    omega
  have hconn : ConnectedSet J (({a, b} : Set U)ᶜ) :=
      (hJ.connected_induce_compl _ hcard).preconnected
  have hvS : v ∈ (({a, b} : Set U))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => h.elim hva hvb
  have hwS : w ∈ (({a, b} : Set U))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => h.elim hwa hwb
  obtain ⟨P, hP, hPS⟩ := exists_track_in_connected _ hconn hvS hwS
  have hPa : a ∉ P := fun h => (hPS a h) (Or.inl rfl)
  have hPb : b ∉ P := fun h => (hPS b h) (Or.inr rfl)
  obtain ⟨t, rfl⟩ : ∃ t, P = v :: t := by
    cases P with
    | nil => exact absurd rfl hP.ne_nil
    | cons c s =>
      have hc : c = v := by
        have h := hP.head?_eq
        simp only [List.head?_cons, Option.some_inj] at h
        exact h
      exact ⟨s, by rw [hc]⟩
  refine ⟨t, ?_, hP.getLast?_eq⟩
  -- glue `[a, v]` on the front
  have hav' : IsTrackFrom J [a, v] a v := by
    refine ⟨⟨by simp, by simp [hva.symm], ?_⟩, by simp, by simp⟩
    intro i hi
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this
    simpa using hav
  have hglue1 : IsTrackFrom J ([a, v] ++ (v :: t).tail) a w := by
    refine (isTrackFrom_append_tail J [a, v]
        (v :: t) a v w hav' hP
      ?_).1
    intro z hz1 hz2
    rcases (by simpa using hz1 : z = a ∨ z = v) with rfl | rfl
    · exact absurd hz2 hPa
    · rfl
  have hR1 : ([a, v] ++ (v :: t).tail) = a :: v :: t := by simp
  rw [hR1] at hglue1
  -- glue `[w, b]` on the back
  have hwb' : IsTrackFrom J [w, b] w b := by
    refine ⟨⟨by simp, by simp [hwb], ?_⟩, by simp, by simp⟩
    intro i hi
    have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst this
    simpa using hbw.symm
  have hglue2 : IsTrackFrom J ((a :: v :: t) ++ [w, b].tail) a b := by
    refine (isTrackFrom_append_tail J (a :: v :: t) [w, b] a w b
      hglue1 hwb' ?_).1
    intro z hz1 hz2
    rcases (by simpa using hz2 : z = w ∨ z = b) with hzw | hzb
    · exact hzw
    · exfalso
      subst hzb
      rcases (by simpa using hz1 : z = a ∨ z = v ∨ z ∈ t) with h | h | h
      · exact hab h.symm
      · exact hvb h.symm
      · exact hPb (by simp [h])
  have hR2 : ((a :: v :: t) ++ [w, b].tail) = a :: (v :: t ++ [b]) := by simp
  rw [hR2] at hglue2
  exact hglue2

end JTrack

/-! ### The corresponding track of `H` -/

section HTrack

variable {U : Type*} [Fintype U] {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W}
  {T : U → U → List W}

omit [Fintype U] in
private theorem exists_H_track_pinned [Finite U] (hS : SubdivWitness J H ι T)
    (hJ : IsKConnected J 3)
    {a b v w : U} (hab : a ≠ b) (habe : J.Adj a b) (hav : J.Adj a v) (hbw : J.Adj b w)
    (hvb : v ≠ b) (hwa : w ≠ a) :
    ∃ τ : List W, IsTrackFrom H τ (ι a) (ι b) ∧ 2 ≤ τ.length ∧
      trackEdges (T a v) ⊆ trackEdges τ ∧ trackEdges (T b w) ⊆ trackEdges τ ∧
      (∀ z ∈ T a b, z ∈ τ → z = ι a ∨ z = ι b) := by
  obtain ⟨t, hτJ, hlastP⟩ := exists_J_track hJ hab hav hbw hvb hwa
  have hchJ : List.IsChain J.Adj (a :: (v :: t ++ [b])) :=
    List.isChain_iff_getElem.mpr hτJ.adj
  refine ⟨expandTracks ι T (a :: (v :: t ++ [b])), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact expandTracks_ne_nil hS hchJ (by simp)
  · exact expandTracks_nodup hS _ hchJ hτJ.nodup
  · exact List.isChain_iff_getElem.mp (expandTracks_isChain hS _ hchJ)
  · rw [expandTracks_head? hS _ hchJ, hτJ.head?_eq]; rfl
  · rw [expandTracks_getLast? hS _ hchJ, hτJ.getLast?_eq]; rfl
  · exact two_le_expandTracks_length hS hchJ (by simp)
  · exact trackEdges_expand_prefix hS hav hchJ.tail
  · have hq : (a :: v :: t).getLast? = some w := by
      rw [List.getLast?_cons_of_ne_nil (by simp)]
      exact hlastP
    have hsub : trackEdges (T w b) ⊆ trackEdges (expandTracks ι T (a :: (v :: t ++ [b]))) :=
      trackEdges_expand_suffix hS hq hchJ hbw.symm
    have heq : trackEdges (T b w) = trackEdges (T w b) := by
      rw [hS.rev b w hbw, trackEdges_reverse]
    rw [heq]
    exact hsub
  · have hbase : IsTrackFrom J [a, b] a b := by
      refine ⟨⟨by simp, by simp [habe.ne], ?_⟩, by simp, by simp⟩
      intro i hi
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst i
      simpa using habe
    have hbaseExpand : expandTracks ι T [a, b] = T a b := by
      have h := expandTracks_cons_cons' hS a b [] habe (by simp)
      simpa using h
    have hmeetJ : ∀ z ∈ [a, b], z ∈ a :: (v :: t ++ [b]) → z = a ∨ z = b := by
      intro z hz _
      simpa using hz
    have habAvoid : s(a, b) ∉ trackEdges (a :: (v :: t ++ [b])) := by
      intro he
      have hfirst := trackEdges_eq_first hτJ (by simp) he (by simp)
      have heq : s(a, b) = s(a, v) := by simpa using hfirst
      exact hvb (Sym2.congr_right.mp heq).symm
    have hmeet :=
      expandTracks_meet_only_ends
        hS hbase hτJ hmeetJ (Or.inr habAvoid)
    intro z hzB hzτ
    exact hmeet z (by rw [hbaseExpand]; exact hzB) hzτ

end HTrack

/-! ### Locating an edge of `H` at a branch-vertex on one of the subdivision's tracks -/

section Locate

variable {U : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

private theorem edge_at_branch_vertex (hι : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hnew : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hedges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    {x : U} {e : Sym2 W} (he : e ∈ H.edgeSet) (hce : ι x ∈ e) :
    ∃ y : U, J.Adj x y ∧ e ∈ trackEdges (T x y) := by
  rw [hedges] at he
  simp only [Set.mem_iUnion] at he
  obtain ⟨p, q, hpq, hmem⟩ := he
  have hcT : ι x ∈ T p q := vertex_mem_track_of_edge_mem hmem hce
  have hcint : ι x ∉ trackInterior (T p q) := fun hcon =>
    hnew p q hpq _ hcon ⟨x, rfl⟩
  rcases mem_ends_of_mem (htrack p q hpq).head?_eq (htrack p q hpq).getLast?_eq hcT hcint
    with h | h
  · have : x = p := hι h
    subst this
    exact ⟨q, hpq, hmem⟩
  · have : x = q := hι h
    subst this
    refine ⟨p, hpq.symm, ?_⟩
    rw [hrev _ _ hpq, trackEdges_reverse]
    exact hmem

end Locate

/-! ### An even path between the two cliques

Two vertices of `Nc₁ ∪ Nc₂` are joined by a path in `L(H)` with no other vertex in `Nc₁ ∪ Nc₂`,
and this path is even since `H` is bipartite. -/

section EvenPath

variable {U : Type*} [Fintype U] [Finite W]

omit [Finite W] in
/-- Interior vertices of `trackRung` avoid the end cliques at both endpoints of the track. -/
private theorem trackRung_interior_avoids_nset (G : SimpleGraph V) {H : SimpleGraph W}
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) {τ : List W} {c₁ c₂ : W}
    (hτfrom : IsTrackFrom H τ c₁ c₂) (x : V)
    (hx : x ∈ interior (trackRung φ τ hτfrom.isTrackList)) :
    x ∉ vertexStar G H K φ c₁ ∧ x ∉ vertexStar G H K φ c₂ := by
  have hlenp : (trackRung φ τ hτfrom.isTrackList).length = trackLength τ :=
    trackRung_length φ τ hτfrom.isTrackList
  obtain ⟨j, hj, hjx⟩ := (mem_trackInterior_iff (trackRung φ τ hτfrom.isTrackList) x).mp hx
  have hjp : j + 2 < trackLength τ := by rw [hlenp] at hj; exact hj
  have hjτ : j + 1 + 1 < τ.length := by simp only [trackLength] at hjp; omega
  have heτ : s(τ[j + 1]'(by omega), τ[j + 1 + 1]'hjτ) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hτfrom.isTrackList (j + 1) hjτ
  have hbound : j + 1 < (trackRung φ τ hτfrom.isTrackList).length := by rw [hlenp]; omega
  have hxeq : x = (↑(φ ⟨s(τ[j + 1]'(by omega), τ[j + 1 + 1]'hjτ), heτ⟩) : V) := by
    rw [← hjx]
    exact trackRung_getElem φ τ hτfrom.isTrackList (j + 1) hbound hjτ heτ
  have hnc₁ : c₁ ∉ s(τ[j + 1]'(by omega), τ[j + 1 + 1]'hjτ) :=
    middle_edge_not_first hτfrom hjτ (by omega)
  have hnc₂ : c₂ ∉ s(τ[j + 1]'(by omega), τ[j + 1 + 1]'hjτ) := by
    refine middle_edge_not_last hτfrom hjτ ?_
    simp only [trackLength] at hjp
    omega
  rw [hxeq]
  exact ⟨not_mem_nset_of_not_mem G K φ c₁ heτ hnc₁, not_mem_nset_of_not_mem G K φ c₂ heτ hnc₂⟩

omit [Finite W] in
/-- A branch edge incident to an endpoint `c` of `τ`, distinct from the track edge `e₀` of `τ` at
`c`, lies off the rung and is adjacent on the rung only to the image of `e₀`. -/
private theorem branch_edge_meets_trackRung_only_at_end (G : SimpleGraph V) {H : SimpleGraph W}
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) {τ B : List W} {c c' : W}
    (hτlist : IsTrackList H τ) (hcne : c ≠ c') (hnadj : ¬ H.Adj c c')
    (hBτ : ∀ z ∈ B, z ∈ τ → z = c ∨ z = c')
    {e₀ : Sym2 W} (he₀ : e₀ ∈ H.edgeSet) (hce₀ : c ∈ e₀)
    (heq_end : ∀ g ∈ trackEdges τ, c ∈ g → g = e₀)
    {f : Sym2 W} (hf : f ∈ H.edgeSet) (hfB : f ∈ trackEdges B) (hcf : c ∈ f) (hfe₀ : f ≠ e₀) :
    (↑(φ ⟨f, hf⟩) : V) ∉ trackRung φ τ hτlist ∧
      G.Adj (↑(φ ⟨f, hf⟩) : V) (↑(φ ⟨e₀, he₀⟩) : V) ∧
      ∀ x ∈ trackRung φ τ hτlist, x ≠ (↑(φ ⟨e₀, he₀⟩) : V) → ¬ G.Adj (↑(φ ⟨f, hf⟩) : V) x := by
  have hnotmem : (↑(φ ⟨f, hf⟩) : V) ∉ trackRung φ τ hτlist := by
    intro hmem
    obtain ⟨g, hg, hgτ, hfg⟩ := (mem_trackRung_iff φ hτlist).mp hmem
    have heq : f = g := appearance_image_injective φ hf hg hfg
    exact hfe₀ (heq.trans (heq_end g hgτ (heq ▸ hcf)))
  have hadj : G.Adj (↑(φ ⟨f, hf⟩) : V) (↑(φ ⟨e₀, he₀⟩) : V) := by
    apply φ.map_rel_iff.mpr
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨fun h => hfe₀ (congrArg Subtype.val h), c, hcf, hce₀⟩
  refine ⟨hnotmem, hadj, ?_⟩
  intro x hx hxend hfx
  obtain ⟨g, hg, hgτ, hxg⟩ := (mem_trackRung_iff φ hτlist).mp hx
  have hline : H.lineGraph.Adj ⟨f, hf⟩ ⟨g, hg⟩ := φ.map_rel_iff.mp (by simpa [hxg] using hfx)
  obtain ⟨-, z, hzf, hzg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hline
  have hzB : z ∈ B := vertex_mem_track_of_edge_mem hfB hzf
  have hzτ : z ∈ τ := vertex_mem_track_of_edge_mem hgτ hzg
  rcases hBτ z hzB hzτ with hzc | hzc'
  · subst hzc
    apply hxend
    rw [hxg]
    exact congrArg (fun e : H.edgeSet => (↑(φ e) : V)) (Subtype.ext (heq_end g hgτ hzg))
  · rw [hzc'] at hzf
    have hfends : f = s(c, c') := (Sym2.mem_and_mem_iff hcne).mp ⟨hcf, hzf⟩
    exact hnadj (by rwa [← H.mem_edgeSet, ← hfends])

omit [Fintype U] in
/-- Let `B` be a branch of length at least two from `c₁` to `c₂`, with ends of different colours,
and let `e₁, e₂` be edges at `c₁, c₂` not in `B`. Then there is an even induced path of length at
least two in the appearance from the image of `e₁` to the image of `e₂`. Its interior avoids both
end cliques, and each edge of `B` at `cᵢ` is off the path and adjacent on it only to the image of
`eᵢ`. -/
theorem exists_even_rung_path [Finite U] (G : SimpleGraph V) {J : SimpleGraph U} {H : SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H) (col : H.Coloring (Fin 2))
    (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    {B : List W} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hcol : col c₁ ≠ col c₂)
    (hc₁b : c₁ ∈ branchVertices H) (hc₂b : c₂ ∈ branchVertices H) (hc₁₂ : c₁ ≠ c₂)
    (hBlen : 2 ≤ trackLength B)
    {e₁ e₂ : Sym2 W} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet)
    (hc₁e : c₁ ∈ e₁) (hc₂e : c₂ ∈ e₂)
    (hn₁ : e₁ ∉ trackEdges B) (hn₂ : e₂ ∉ trackEdges B) :
    ∃ p : List V, IsPathFrom G p (↑(φ ⟨e₁, he₁⟩) : V) (↑(φ ⟨e₂, he₂⟩) : V) ∧
      Even (pathLength p) ∧ 2 ≤ pathLength p ∧ (∀ x ∈ p, x ∈ K) ∧
      (∀ x ∈ interior p, x ∉ vertexStar G H K φ c₁ ∧ x ∉ vertexStar G H K φ c₂) ∧
      (∀ (f : Sym2 W) (hf : f ∈ H.edgeSet), f ∈ trackEdges B → c₁ ∈ f → f ≠ e₁ →
        (↑(φ ⟨f, hf⟩) : V) ∉ p ∧
        G.Adj (↑(φ ⟨f, hf⟩) : V) (↑(φ ⟨e₁, he₁⟩) : V) ∧
        ∀ x ∈ p, x ≠ (↑(φ ⟨e₁, he₁⟩) : V) → ¬ G.Adj (↑(φ ⟨f, hf⟩) : V) x) ∧
      (∀ (f : Sym2 W) (hf : f ∈ H.edgeSet), f ∈ trackEdges B → c₂ ∈ f → f ≠ e₂ →
        (↑(φ ⟨f, hf⟩) : V) ∉ p ∧
        G.Adj (↑(φ ⟨f, hf⟩) : V) (↑(φ ⟨e₂, he₂⟩) : V) ∧
        ∀ x ∈ p, x ≠ (↑(φ ⟨e₂, he₂⟩) : V) → ¬ G.Adj (↑(φ ⟨f, hf⟩) : V) x) := by
  classical
  have hsub0 : IsSubdivision J H := hsub
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlenT, hrev, hdisj, hnew⟩
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hrange : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlenT hdisj hnew hdeg
  have hbrsub : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev hdisj hcover hedges
  obtain ⟨a, b, hab, ha, hb, hTB⟩ :=
    branch_eq_track htrack hrev hdisj hnew hedges hrange hbrsub hbranch hfrom hc₁b hc₂b hc₁₂ hBlen
  obtain ⟨v, hav, he₁T⟩ := edge_at_branch_vertex hι htrack hrev hnew hedges he₁ (ha ▸ hc₁e)
  obtain ⟨w, hbw, he₂T⟩ := edge_at_branch_vertex hι htrack hrev hnew hedges he₂ (hb ▸ hc₂e)
  have hvb : v ≠ b := by rintro rfl; exact hn₁ (hTB ▸ he₁T)
  have hwa : w ≠ a := by
    intro hwa'
    refine hn₂ ?_
    rw [← hTB, ← trackEdges_reverse (T a b), ← hrev a b hab]
    exact hwa' ▸ he₂T
  obtain ⟨τ, hτfrom, hτlen, hτ1, hτ2, hBτ⟩ :=
    exists_H_track_pinned hS hJ hab.ne hab hav hbw hvb hwa
  have hτfrom' : IsTrackFrom H τ c₁ c₂ := by rw [← ha, ← hb]; exact hτfrom
  obtain ⟨-, -, -, hnadj⟩ := branchEnds_ne_and_not_adj J hJ H hsub0 B c₁ c₂ hbranch hfrom hBlen
  have hτlist : IsTrackList H τ := hτfrom'.isTrackList
  have h1τ : 1 < τ.length := by omega
  have hfe : e₁ = s(τ[0]'(by omega), τ[1]'h1τ) :=
    trackEdges_eq_first hτfrom' h1τ (hτ1 he₁T) hc₁e
  have hle : e₂ = s(τ[τ.length - 2]'(by omega), τ[τ.length - 1]'(by omega)) :=
    trackEdges_eq_last hτfrom' h1τ (hτ2 he₂T) hc₂e
  have hleq : τ[τ.length - 2 + 1]'(by omega) = τ[τ.length - 1]'(by omega) :=
    getElem_eq_of_index_eq τ (by omega) (by omega) (by omega)
  have hle' : e₂ = s(τ[τ.length - 2]'(by omega), τ[τ.length - 2 + 1]'(by omega)) := by
    rw [hleq]; exact hle
  have hlenp : (trackRung φ τ hτlist).length = trackLength τ := trackRung_length φ τ hτlist
  have hτL : 1 ≤ trackLength τ := by simp only [trackLength]; omega
  have hlp : 0 < (trackRung φ τ hτlist).length := by rw [hlenp]; simp only [trackLength]; omega
  have hlp2 : τ.length - 2 < (trackRung φ τ hτlist).length := by
    rw [hlenp]; simp only [trackLength]; omega
  have hτthree : 3 ≤ τ.length := by
    by_contra hlt
    have hτtwo : τ.length = 2 := by omega
    have hfirst : τ[0]'(by omega) = c₁ := head_getElem' hτfrom'.head?_eq (by omega)
    have hlast : τ[1]'(by omega) = c₂ := by
      have h := last_getElem' hτfrom'.getLast?_eq (by omega)
      simpa [hτtwo] using h
    exact hnadj (by rw [← hfirst, ← hlast]; exact hτlist.adj 0 (by omega))
  have hBτ' : ∀ z ∈ T a b, z ∈ τ → z = c₁ ∨ z = c₂ := by
    intro z hzB hzτ
    simpa [ha, hb] using hBτ z hzB hzτ
  refine ⟨trackRung φ τ hτlist, ⟨trackRung_isPathList φ τ hτlist hτL, ?_, ?_⟩,
    ?_, ?_, trackRung_subset_K φ τ hτlist, trackRung_interior_avoids_nset G K φ hτfrom', ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlp]
    congr 1
    rw [trackRung_getElem φ τ hτlist 0 hlp h1τ (hfe ▸ he₁)]
    exact congrArg (fun z : H.edgeSet => (↑(φ z) : V)) (Subtype.ext hfe.symm)
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    have hidx3 : (trackRung φ τ hτlist).length - 1 = τ.length - 2 := by
      rw [hlenp]; simp only [trackLength]; omega
    rw [getElem_eq_of_index_eq _ hidx3 (by omega) hlp2,
      trackRung_getElem φ τ hτlist (τ.length - 2) hlp2 (by omega) (hle' ▸ he₂)]
    exact congrArg (fun z : H.edgeSet => (↑(φ z) : V)) (Subtype.ext hle'.symm)
  · obtain ⟨k, hk⟩ := track_odd_of_colour_ne col hτfrom' hcol
    exact ⟨k, by simp only [pathLength, hlenp, hk]; omega⟩
  · obtain ⟨k, hk⟩ := track_odd_of_colour_ne col hτfrom' hcol
    have hTLtwo : 2 ≤ trackLength τ := by simp only [trackLength]; omega
    simp only [pathLength]
    rw [hlenp, hk]
    omega
  · intro f hf hfB hcf hfe₁
    exact branch_edge_meets_trackRung_only_at_end G K φ hτlist hc₁₂ hnadj hBτ' he₁ hc₁e
      (fun g hgτ hcg => (trackEdges_eq_first hτfrom' h1τ hgτ hcg).trans hfe.symm)
      hf (hTB ▸ hfB) hcf hfe₁
  · intro f hf hfB hcf hfe₂
    exact branch_edge_meets_trackRung_only_at_end G K φ hτlist hc₁₂.symm (fun h => hnadj h.symm)
      (fun z hzB hzτ => (hBτ' z hzB hzτ).symm) he₂ hc₂e
      (fun g hgτ hcg => (trackEdges_eq_last hτfrom' h1τ hgτ hcg).trans hle.symm)
      hf (hTB ▸ hfB) hcf hfe₂

end EvenPath

/-! ### Small set-theoretic helpers for the skew partition -/

section SetHelpers

variable {V : Type*}

private theorem reachable_of_subset (Γ : SimpleGraph V) {S S' : Set V} (hSS' : S ⊆ S')
    (hS : ConnectedSet Γ S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (ha' : a ∈ S') (hb' : b ∈ S') :
    (Γ.induce S').Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  exact (hS ⟨a, ha⟩ ⟨b, hb⟩).map
    ({ toFun := fun z => ⟨(z : V), hSS' z.2⟩, map_rel' := fun h => h } :
      Γ.induce S →g Γ.induce S')

/-- A set split into two nonempty mutually anticomplete pieces is not connected. -/
theorem not_connectedSet_of_split (Γ : SimpleGraph V) (P Q : Set V)
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, ¬ Γ.Adj p q) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hPQ : Disjoint P Q) : ¬ ConnectedSet Γ (P ∪ Q) := by
  intro hconn
  rcases sep_split Γ P Q (P ∪ Q) hsep (subset_rfl) hconn with h | h
  · obtain ⟨q, hq⟩ := hQ
    exact Set.disjoint_left.mp hPQ (h q (Or.inr hq)) hq
  · obtain ⟨p, hp⟩ := hP
    exact Set.disjoint_left.mp hPQ hp (h p (Or.inl hp))

/-- Adding to an anticonnected set a vertex with a nonneighbour in the set keeps it anticonnected.
-/
theorem anticonnectedSet_union_singleton_of_not_adj (Γ : SimpleGraph V) (Y : Set V)
    (hY : AnticonnectedSet Γ Y) {v y₀ : V} (hy₀ : y₀ ∈ Y) (hnadj : ¬ Γ.Adj v y₀)
    (hvy : v ≠ y₀) : AnticonnectedSet Γ (Y ∪ {v}) := by
  have hsub : Y ⊆ Y ∪ {v} := Set.subset_union_left
  have hy₀' : y₀ ∈ Y ∪ {v} := Or.inl hy₀
  have hv' : v ∈ Y ∪ {v} := Or.inr rfl
  have key : ∀ a : ↥(Y ∪ {v} : Set V), (Γᶜ.induce (Y ∪ {v})).Reachable a ⟨y₀, hy₀'⟩ := by
    rintro ⟨a, ha⟩
    have haM : a ∈ Y ∪ ({v} : Set V) := ha
    rcases ha with haY | hav
    · exact reachable_of_subset Γᶜ hsub hY haY hy₀ _ hy₀'
    · have hav' : a = v := hav
      exact SimpleGraph.Adj.reachable
        ((SimpleGraph.induce_adj ..).mpr ((SimpleGraph.compl_adj Γ a y₀).mpr
          ⟨hav' ▸ hvy, hav' ▸ hnadj⟩))
  intro a b
  exact (key a).trans (key b).symm

end SetHelpers

/-! ### More about `N_c` -/

section NSetMore

variable {V W : Type*}

/-- `Nc₁` and `Nc₂` are disjoint when `c₁c₂` is not an edge: a common vertex would be an edge of
`H` containing both `c₁` and `c₂`. -/
theorem nset_disjoint (G : SimpleGraph V) {H : SimpleGraph W} (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) {c₁ c₂ : W} (hne : c₁ ≠ c₂) (hnadj : ¬ H.Adj c₁ c₂) :
    ∀ x, x ∈ vertexStar G H K φ c₁ → x ∉ vertexStar G H K φ c₂ := by
  rintro x ⟨e, he, hec, rfl⟩ ⟨f, hf, hfc, hxf⟩
  have hef : e = f := appearance_image_injective φ he hf hxf
  subst hef
  have hE : e = s(c₁, c₂) := (Sym2.mem_and_mem_iff hne).mp ⟨hec.2, hfc.2⟩
  rw [hE] at he
  exact hnadj he

/-- A branch-vertex `c` has `≥ 3` incident edges, so `N_c` has a vertex different from any
prescribed `r`. -/
theorem nset_ne [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (c : W) (hc : c ∈ branchVertices H) (r : V) :
    ∃ x, x ∈ vertexStar G H K φ c ∧ x ≠ r := by
  classical
  have hcard : 3 ≤ (H.neighborSet c).ncard := (mem_branchVertices_iff.mp hc)
  obtain ⟨w₁, hw₁⟩ : (H.neighborSet c).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hd1 : (H.neighborSet c \ {w₁}).ncard = (H.neighborSet c).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hw₁
  obtain ⟨w₂, hw₂⟩ : (H.neighborSet c \ {w₁}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hne12 : w₁ ≠ w₂ := fun h => hw₂.2 (by rw [← h]; rfl)
  have he₁ : s(c, w₁) ∈ H.edgeSet := hw₁
  have he₂ : s(c, w₂) ∈ H.edgeSet := hw₂.1
  have hx₁ : (↑(φ ⟨s(c, w₁), he₁⟩) : V) ∈ vertexStar G H K φ c := mem_nset G H K φ c he₁ (by simp)
  have hx₂ : (↑(φ ⟨s(c, w₂), he₂⟩) : V) ∈ vertexStar G H K φ c := mem_nset G H K φ c he₂ (by simp)
  have hxne : (↑(φ ⟨s(c, w₁), he₁⟩) : V) ≠ (↑(φ ⟨s(c, w₂), he₂⟩) : V) := by
    intro hcon
    exact hne12 (Sym2.congr_right.mp (appearance_image_injective φ he₁ he₂ hcon))
  by_cases h : (↑(φ ⟨s(c, w₁), he₁⟩) : V) = r
  · exact ⟨_, hx₂, fun hcon => hxne (h.trans hcon.symm)⟩
  · exact ⟨_, hx₁, h⟩

end NSetMore

/-! ### Two list utilities -/

section ListUtil

variable {V : Type*}

/-- An interior vertex of a path is a vertex of the path. -/
theorem mem_of_mem_interior {p : List V} {x : V} (h : x ∈ interior p) : x ∈ p :=
  List.tail_subset _ (List.dropLast_subset _ h)

/-- Four distinct vertices with exactly the three consecutive adjacencies form an induced path. -/
theorem isPathList_of_four_vertices (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (had : ¬ G.Adj a d)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    IsPathList G [a, b, c, d] := by
  have hba : G.Adj b a := hab.symm
  have hcb : G.Adj c b := hbc.symm
  have hdc : G.Adj d c := hcd.symm
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  have hdb : ¬ G.Adj d b := fun h => hbd h.symm
  have hda : ¬ G.Adj d a := fun h => had h.symm
  refine ⟨by simp, by simp [h1, h2, h3, h4, h5, h6], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hac, hbd, had, hba, hcb, hdc, hca, hdb, hda]

end ListUtil

end PaperLib.PerfectGraph
end
