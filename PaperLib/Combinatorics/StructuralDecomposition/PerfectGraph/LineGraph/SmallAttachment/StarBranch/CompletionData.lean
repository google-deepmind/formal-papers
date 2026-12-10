/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.InducedPathEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.RungCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.HoleCompletion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackWithFirstEdge
import Mathlib.Tactic.TypeStar

/-!
# Building the two completions

This file turns two tracks of `H` out of `c` into the paths `S₁` and `S₂` of `L(H)`. It also builds
the path from the far rung end to `s₁` that runs back along the rung and then through `F`. The
result is the data of `TwoTrackCompletion`.

## Main results

* `exists_completion_data`: the paths that make up a `TwoTrackCompletion`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- Rungs of two tracks with no common edge are disjoint sets of vertices of `G`. -/
private theorem image_disjoint {A B : Set (Sym2 (Fin n))} (hAB : ∀ g ∈ A, g ∉ B) :
    ∀ x ∈ edgeImage φ A, x ∉ edgeImage φ B := by
  rintro x ⟨e, he, heA, rfl⟩ ⟨f, hf, hfB, hxf⟩
  have hef : e = f := congrArg Subtype.val (φ.injective (Subtype.ext hxf))
  exact hAB e heA (hef ▸ hfB)

/-- The only vertex of the rung of a track that lies in the star of its first end is the first
vertex of the rung. -/
private theorem rung_meet_star_first {N : Fin n → Set V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    {tk : List (Fin n)} {a b : Fin n} (htk : IsTrackFrom H tk a b) (htk2 : 2 ≤ tk.length)
    {x : V} (hx : x ∈ edgeImage φ (trackEdges tk)) (hxa : x ∈ N a) :
    x = firstRungVertex φ tk htk.isTrackList htk2 := by
  obtain ⟨g, hg, hgt, rfl⟩ := hx
  rw [hstar a] at hxa
  obtain ⟨g', hg', hg'c, hxg'⟩ := hxa
  have hgg' : g = g' := congrArg Subtype.val (φ.injective (Subtype.ext hxg'))
  have hcg : a ∈ g := hgg' ▸ hg'c.2
  have := edge_eq_firstTrackEdge htk htk2 hgt hcg
  exact congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext this)

/-- The only vertex of the rung of a track that lies in the star of its last end is the last
vertex of the rung. -/
private theorem rung_meet_star_last {N : Fin n → Set V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    {tk : List (Fin n)} {a b : Fin n} (htk : IsTrackFrom H tk a b) (htk2 : 2 ≤ tk.length)
    {x : V} (hx : x ∈ edgeImage φ (trackEdges tk)) (hxb : x ∈ N b) :
    x = lastRungVertex φ tk htk.isTrackList htk2 := by
  obtain ⟨g, hg, hgt, rfl⟩ := hx
  rw [hstar b] at hxb
  obtain ⟨g', hg', hg'c, hxg'⟩ := hxb
  have hgg' : g = g' := congrArg Subtype.val (φ.injective (Subtype.ext hxg'))
  have hcg : b ∈ g := hgg' ▸ hg'c.2
  have := edge_eq_lastTrackEdge htk htk2 hgt hcg
  exact congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext this)

/-- The vertex of `G` attached to the first edge of a track is the image of that edge. -/
private theorem firstRungVertex_eq {tk : List (Fin n)} (htk : IsTrackList H tk)
    (htk2 : 2 ≤ tk.length)
    {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hfe : firstTrackEdge tk htk2 = e) :
    firstRungVertex φ tk htk htk2 = (φ ⟨e, he⟩ : V) :=
  congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext hfe)

/-- The vertex of `G` attached to the last edge of a track is the image of that edge. -/
private theorem lastRungVertex_eq {tk : List (Fin n)} (htk : IsTrackList H tk)
    (htk2 : 2 ≤ tk.length)
    {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hfe : lastTrackEdge tk htk2 = e) :
    lastRungVertex φ tk htk htk2 = (φ ⟨e, he⟩ : V) :=
  congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext hfe)

/-- The branch `Q` has at least three vertices, since its rung has two distinct ends. -/
private theorem three_le_length_branch {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {N : Fin n → Set V} {c : Fin n} {r t : V} {b : Fin n} {Q : List (Fin n)} (hQ2 : 2 ≤ Q.length)
    {R' : List V} (hR'set : {x : V | x ∈ R'} = edgeImage φ (trackEdges Q))
    (hNcR : N c ∩ {x : V | x ∈ R'} = {r}) (hrt : r ≠ t) (hNbt : N b ∩ {x : V | x ∈ R'} = {t}) :
    3 ≤ Q.length := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  have hQlen : Q.length = 2 := by omega
  have hrmem : r ∈ edgeImage φ (trackEdges Q) := by
    rw [← hR'set]
    have : r ∈ ({r} : Set V) := rfl
    rw [← hNcR] at this
    exact this.2
  have htmem : t ∈ edgeImage φ (trackEdges Q) := by
    rw [← hR'set]
    have : t ∈ ({t} : Set V) := rfl
    rw [← hNbt] at this
    exact this.2
  obtain ⟨g, hg, hgQ, hrg⟩ := hrmem
  obtain ⟨g', hg', hg'Q, htg⟩ := htmem
  obtain ⟨i, hi, hgi⟩ := hgQ
  obtain ⟨i', hi', hgi'⟩ := hg'Q
  have hi0 : i = 0 := by omega
  have hi'0 : i' = 0 := by omega
  subst hi0; subst hi'0
  apply hrt
  rw [hrg, htg]
  exact congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext (hgi.trans hgi'.symm))

/-- A vertex of the appearance off the rung of `q` meets the rung only in `r` or in `t`. -/
private theorem mem_rung_of_adj_of_not_mem {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {N : Fin n → Set V} {c : Fin n} {q : List (Fin n)} {r t : V}
    (hstar : ∀ (d : Fin n), N d = edgeImage φ (incidentEdges H d)) {b : Fin n} {Q : List (Fin n)}
    (hQb : IsBranch H Q) (hQfrom : IsTrackFrom H Q c b) (hQeq : trackEdges Q = trackEdges q)
    {R' : List V} (hR'q : {x : V | x ∈ R'} = edgeImage φ (trackEdges q))
    (hNcR : N c ∩ {x : V | x ∈ R'} = {r}) (hNbt : N b ∩ {x : V | x ∈ R'} = {t}) :
    ∀ x ∈ K, x ∉ edgeImage φ (trackEdges q) → ∀ y ∈ edgeImage φ (trackEdges q), G.Adj x y →
      x ∈ N c ∧ y = r ∨ x ∈ N b ∧ y = t := by
  have := Fintype.ofFinite V
  classical
  intro x hxK hxR y hy hadj
  have hy' : y ∈ edgeImage φ (trackEdges Q) := by rw [hQeq]; exact hy
  have hxR' : x ∉ edgeImage φ (trackEdges Q) := by rw [hQeq]; exact hxR
  have hyR' : y ∈ {z : V | z ∈ R'} := by rw [hR'q]; exact hy
  rcases mem_end_star_of_adj_rung hstar hQb hQfrom hxK hxR' hy' hadj with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, ?_⟩
    have hmem : y ∈ N c ∩ {z : V | z ∈ R'} := ⟨h2, hyR'⟩
    rw [hNcR] at hmem
    exact hmem
  · refine Or.inr ⟨h1, ?_⟩
    have hmem : y ∈ N b ∩ {z : V | z ∈ R'} := ⟨h2, hyR'⟩
    rw [hNbt] at hmem
    exact hmem

open Classical in
/-- The list `Ct`, the end of the rung followed by the reversed path, is a path from `t` to `p₁`. -/
private theorem isPathFrom_Ct {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t : V} (hPnotK : ∀ x ∈ P, x ∉ K) {R' : List V}
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) {k : ℕ}
    (hkdef : k = Nat.findGreatest (fun (j : ℕ) => ∃ (hj : j < R'.length),
      G.Adj p₂ R'[j]) (R'.length - 1)) (hkM : k < R'.length) (hadjk : G.Adj p₂ R'[k])
    (hkmax : ∀ (j : ℕ) (hj : j < R'.length), k < j → ¬G.Adj p₂ R'[j]) {Bfull : List V}
    (hBmem : ∀ (x : V), x ∈ Bfull ↔ ∃ (j : ℕ) (hj : j < R'.length), k ≤ j ∧
      j ≤ R'.length - 1 ∧ R'[j] = x) (hBrung : ∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q))
    (hBne_r : ∀ x ∈ Bfull, x ≠ r) {Ct : List V} (hCtdef : Ct = Bfull.reverse ++ P.reverse)
    (hBrev : IsPathFrom G Bfull.reverse t R'[k]) (hPrev : IsPathFrom G P.reverse p₂ p₁) :
    IsPathList G Ct ∧ Ct.head? = some t ∧ Ct.getLast? = some p₁ := by
  rw [hCtdef]
  refine glue_path hBrev hPrev ?_ ?_
  · intro x hx hmem
    rw [List.mem_reverse] at hx hmem
    exact hPnotK x hmem (image_subset (hBrung x hx))
  · intro x hx y hy
    rw [List.mem_reverse] at hx hy
    have hxR := hBrung x hx
    have hxK : x ∈ K := image_subset hxR
    have hxr : x ≠ r := hBne_r x hx
    constructor
    · intro hadj
      rcases edges_except_overlap h hoverlap y hy x hxK hxr hadj.symm with
        ⟨hy1, hx1⟩ | ⟨hy2, hx2⟩
      · exact absurd (hoverlap ⟨hx1.1, hxR⟩) hxr
      · refine ⟨?_, hy2⟩
        obtain ⟨j, hj, hjk, hjM, hjx⟩ := (hBmem x).mp hx
        have hnk : ¬ k < j := fun hlt =>
          hkmax j hj hlt (by rw [hjx, ← hy2]; exact hadj.symm)
        have hjeq : j = k := by omega
        rw [← hjx]
        exact getElem_eq_of_index_eq R' hjeq hj hkM
    · rintro ⟨hxk, hyp⟩
      rw [hxk, hyp]
      exact hadjk.symm

open Classical in
/-- The only edges between `S₁` and the middle path are `t y₀` and `s₁ p₁`. -/
private theorem adj_iff_S₁_middle {V : Type*} {G : SimpleGraph V}
    {m n : ℕ} {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t s₁ : V} (ha : G.Adj p₁ s₁) {b : Fin n}
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) {tk₁ : List (Fin n)}
    (htk₁ : IsTrackFrom H tk₁ c b)
    (hcross_rung : ∀ x ∈ K, x ∉ edgeImage φ (trackEdges q) → ∀ y ∈ edgeImage φ (trackEdges q),
      G.Adj x y → x ∈ N c ∧ y = r ∨ x ∈ N b ∧ y = t) (hA₁K : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∈ K)
    (hA₁disj : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∉ edgeImage φ (trackEdges q))
    (hA₁star : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∈ N c → x = s₁)
    (htR : t ∈ edgeImage φ (trackEdges q)) {Bfull : List V}
    (hBrung : ∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q)) (hBne_r : ∀ x ∈ Bfull, x ≠ r)
    (hrR : r ∈ edgeImage φ (trackEdges q)) (hts₁ : t ≠ s₁) {Ct : List V}
    (hCtmem : ∀ x ∈ Ct, x ∈ Bfull ∨ x ∈ P) (hCttail : ∀ x ∈ Ct.tail, x ∈ Ct ∧ x ≠ t) {y₀ : V}
    (hy0adj : ∀ y ∈ Ct.tail, G.Adj t y ↔ y = y₀) :
    ∀ x ∈ trackRung φ tk₁ htk₁.left ++ [t], ∀ y ∈ Ct.tail, G.Adj x y ↔ x = t ∧ y = y₀ ∨ x = s₁ ∧
      y = p₁ := by
  intro x hx y hy
  obtain ⟨hyCt, hyt⟩ := hCttail y hy
  rcases List.mem_append.mp hx with hxA | hxtt
  · have hxK := hA₁K x hxA
    have hxR := hA₁disj x hxA
    have hxnet : x ≠ t := fun hh => hxR (hh ▸ htR)
    have hxner : x ≠ r := fun hh => hxR (hh ▸ hrR)
    constructor
    · intro hadj
      rcases hCtmem y hyCt with hb | hp
      · exfalso
        rcases hcross_rung x hxK hxR y (hBrung y hb) hadj with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hBne_r y hb h2
        · exact hyt h2
      · rcases edges_except_overlap h hoverlap y hp x hxK hxner hadj.symm with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨hA₁star x hxA h2.1, h1⟩
        · exact absurd h2.1 hxR
    · rintro (⟨hh, -⟩ | ⟨hh, hyy⟩)
      · exact absurd hh hxnet
      · rw [hh, hyy]; exact ha.symm
  · have hxt : x = t := List.eq_of_mem_singleton hxtt
    subst hxt
    constructor
    · intro hadj
      exact Or.inl ⟨rfl, (hy0adj y hy).mp hadj⟩
    · rintro (⟨-, hyy⟩ | ⟨hh, -⟩)
      · exact (hy0adj y hy).mpr hyy
      · exact absurd hh hts₁

open Classical in
/-- The only edges between `S₂` and the longer middle path are `t y₀` and `s₂ s₁`. -/
private theorem adj_iff_S₂_middle {V : Type*} {G : SimpleGraph V}
    {m n : ℕ} {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t s₁ s₂ : V} (hna : ¬G.Adj p₁ s₂) {b : Fin n} (hrt : r ≠ t)
    {e₁ : Sym2 (Fin n)} {he₁ : e₁ ∈ H.edgeSet} (hs₁eq : s₁ = ↑(φ ⟨e₁, he₁⟩))
    {e₂ : Sym2 (Fin n)} {he₂ : e₂ ∈ H.edgeSet} (hs₂eq : s₂ = ↑(φ ⟨e₂, he₂⟩))
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) {tk₂ : List (Fin n)}
    (htk₂ : IsTrackFrom H tk₂ c b) (htk₂f : ∀ g ∈ trackEdges tk₂, g ≠ e₂ → ∀ w ∈ g, w ∉ e₁)
    (hcross_rung : ∀ x ∈ K, x ∉ edgeImage φ (trackEdges q) → ∀ y ∈ edgeImage φ (trackEdges q),
      G.Adj x y → x ∈ N c ∧ y = r ∨ x ∈ N b ∧ y = t)
    (hs₁noR : ∀ y ∈ edgeImage φ (trackEdges q), y ≠ r → ¬G.Adj s₁ y)
    (hA₂mem : ∀ (x : V), x ∈ trackRung φ tk₂ htk₂.left ↔ x ∈ edgeImage φ (trackEdges tk₂))
    (hA₂K : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∈ K)
    (hA₂disj : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∉ edgeImage φ (trackEdges q))
    (hA₂star : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∈ N c → x = s₂)
    (htR : t ∈ edgeImage φ (trackEdges q)) {Bfull : List V}
    (hBrung : ∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q)) (hBne_r : ∀ x ∈ Bfull, x ≠ r)
    (hrR : r ∈ edgeImage φ (trackEdges q)) (hts₂ : t ≠ s₂) {Ct : List V}
    (hCtmem : ∀ x ∈ Ct, x ∈ Bfull ∨ x ∈ P) (hCttail : ∀ x ∈ Ct.tail, x ∈ Ct ∧ x ≠ t) {y₀ : V}
    (hy0adj : ∀ y ∈ Ct.tail, G.Adj t y ↔ y = y₀) (hs₁notCt : s₁ ∉ Ct) (hs₁ney₀ : s₁ ≠ y₀)
    (hs₂s₁adj : G.Adj s₂ s₁) :
    ∀ x ∈ trackRung φ tk₂ htk₂.left ++ [t], ∀ y ∈ Ct.tail ++ [s₁], G.Adj x y ↔ x = t ∧ y = y₀ ∨
      x = s₂ ∧ y = s₁ := by
  intro x hx y hy
  rcases List.mem_append.mp hy with hyt' | hys
  · obtain ⟨hyCt, hyt⟩ := hCttail y hyt'
    have hynes₁ : y ≠ s₁ := fun hh => hs₁notCt (hh ▸ hyCt)
    rcases List.mem_append.mp hx with hxA | hxtt
    · have hxK := hA₂K x hxA
      have hxR := hA₂disj x hxA
      have hxnet : x ≠ t := fun hh => hxR (hh ▸ htR)
      have hxner : x ≠ r := fun hh => hxR (hh ▸ hrR)
      constructor
      · intro hadj
        exfalso
        rcases hCtmem y hyCt with hb | hp
        · rcases hcross_rung x hxK hxR y (hBrung y hb) hadj with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact hBne_r y hb h2
          · exact hyt h2
        · rcases edges_except_overlap h hoverlap y hp x hxK hxner hadj.symm with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · apply hna
            rw [← hA₂star x hxA h2.1, ← h1]
            exact hadj.symm
          · exact hxR h2.1
      · rintro (⟨hh, -⟩ | ⟨-, hh⟩)
        · exact absurd hh hxnet
        · exact absurd hh hynes₁
    · have hxt : x = t := List.eq_of_mem_singleton hxtt
      subst hxt
      constructor
      · intro hadj
        exact Or.inl ⟨rfl, (hy0adj y hyt').mp hadj⟩
      · rintro (⟨-, hyy⟩ | ⟨hh, -⟩)
        · exact (hy0adj y hyt').mpr hyy
        · exact absurd hh hts₂
  · have hys₁ : y = s₁ := List.eq_of_mem_singleton hys
    subst hys₁
    rcases List.mem_append.mp hx with hxA | hxtt
    · constructor
      · intro hadj
        refine Or.inr ⟨?_, rfl⟩
        obtain ⟨g, hg, hgt, hxg⟩ := (hA₂mem x).mp hxA
        have hadj' : G.Adj (↑(φ ⟨g, hg⟩) : V) (↑(φ ⟨e₁, he₁⟩) : V) := by
          rw [← hxg, ← hs₁eq]; exact hadj
        obtain ⟨-, z, hzg, hze⟩ :=
          SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_rel_iff.mp hadj')
        have hge₂ : g = e₂ := by
          by_contra hcon
          exact htk₂f g hgt hcon z hzg hze
        refine hxg.trans (?_ : (↑(φ ⟨g, hg⟩) : V) = s₂)
        rw [hs₂eq]
        exact congrArg (fun z : H.edgeSet => (φ z : V)) (Subtype.ext hge₂)
      · rintro (⟨-, hyy⟩ | ⟨hh, -⟩)
        · exact absurd hyy hs₁ney₀
        · rw [hh]; exact hs₂s₁adj
    · have hxt : x = t := List.eq_of_mem_singleton hxtt
      subst hxt
      constructor
      · intro hadj
        exact absurd hadj.symm (hs₁noR _ htR (Ne.symm hrt))
      · rintro (⟨-, hyy⟩ | ⟨hh, -⟩)
        · exact absurd hyy hs₁ney₀
        · exact absurd hh hts₂

open Classical in
/-- From the rung `R'` and the attachment path `P`, taking the rung segment after the last
neighbour of `p₂` and appending `P.reverse` produces a path `Ct` from `t` to `p₁` of length at
least three. -/
private theorem exists_middle_path_from_far_end {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t : V} (hPnotK : ∀ x ∈ P, x ∉ K) {R' : List V} (hR'pos : 0 < R'.length)
    (hR'q : {x : V | x ∈ R'} = edgeImage φ (trackEdges q)) (hrNc : r ∈ N c)
    (hR'0 : R'[0] = r) (hrt : r ≠ t) (hR'path : IsPathFrom G R' r t)
    (hR'l : R'[R'.length - 1] = t) (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) :
    ∃ (Bfull Ct : List V) (y₀ : V),
      (∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q)) ∧ (∀ x ∈ Bfull, x ≠ r) ∧
      (∀ x ∈ Ct, x ∈ Bfull ∨ x ∈ P) ∧ IsPathFrom G Ct t p₁ ∧ 3 ≤ Ct.length ∧
      (∃ lt : List V, Ct = t :: lt) ∧ (∀ x ∈ Ct.tail, x ∈ Ct ∧ x ≠ t) ∧
      y₀ ∈ Ct ∧ (∀ y ∈ Ct.tail, G.Adj t y ↔ y = y₀) ∧ IsPathFrom G Ct.tail y₀ p₁ ∧
      ∀ h1 : 1 < Ct.length, Ct[1]'h1 = y₀ := by
  have hM2 : 2 ≤ R'.length := by
    by_contra hcon
    apply hrt
    rw [← hR'0, ← hR'l]
    exact getElem_eq_of_index_eq R' (by omega) (by omega) (by omega)
  have hM1 : R'.length - 1 < R'.length := by omega
  obtain ⟨w, hw, hpw⟩ := last_outside_star h
  have hwR' : w ∈ R' := by
    have hmem : w ∈ {z : V | z ∈ R'} := by rw [hR'q]; exact hw.1
    exact hmem
  obtain ⟨j₀, hj₀, hj₀w⟩ := List.getElem_of_mem hwR'
  have hj₀pos : 1 ≤ j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with hz | hpos
    · subst hz; exact absurd (hj₀w ▸ hR'0 ▸ hrNc) hw.2
    · exact hpos
  obtain ⟨k, hkdef⟩ : ∃ z : ℕ,
      z = Nat.findGreatest (fun j => ∃ hj : j < R'.length, G.Adj p₂ (R'[j]'hj))
        (R'.length - 1) := ⟨_, rfl⟩
  have hPj₀ : ∃ hj : j₀ < R'.length, G.Adj p₂ (R'[j₀]'hj) := ⟨hj₀, by rw [hj₀w]; exact hpw⟩
  have hkle : k ≤ R'.length - 1 := by rw [hkdef]; exact Nat.findGreatest_le _
  have hkge : j₀ ≤ k := by rw [hkdef]; exact Nat.le_findGreatest (by omega) hPj₀
  have hkM : k < R'.length := by omega
  have hadjk : G.Adj p₂ (R'[k]'hkM) := by
    have hspec : ∃ hj : k < R'.length, G.Adj p₂ (R'[k]'hj) := by
      rw [hkdef]
      exact Nat.findGreatest_spec (P := fun i => ∃ hi : i < R'.length, G.Adj p₂ (R'[i]'hi))
        (m := j₀) (by omega) hPj₀
    exact hspec.2
  have hkmax : ∀ (j : ℕ) (hj : j < R'.length), k < j → ¬ G.Adj p₂ (R'[j]'hj) := fun j hj hkj hadj =>
    Nat.findGreatest_is_greatest (P := fun i => ∃ hi : i < R'.length, G.Adj p₂ (R'[i]'hi))
      (by rw [← hkdef]; exact hkj) (by omega) ⟨hj, hadj⟩
  obtain ⟨Bfull, hBdef⟩ : ∃ z : List V, z = (R'.drop k).take (R'.length - 1 - k + 1) := ⟨_, rfl⟩
  have hBpath : IsPathFrom G Bfull (R'[k]'hkM) t := by
    rw [hBdef, ← hR'l]; exact isPathFrom_slice' hR'path.isPathList hkle hM1
  have hBlen : 1 ≤ Bfull.length := by rw [hBdef, length_slice R' hkle hM1]; omega
  have hBmem : ∀ x : V, x ∈ Bfull ↔
      ∃ (j : ℕ) (hj : j < R'.length), k ≤ j ∧ j ≤ R'.length - 1 ∧ R'[j]'hj = x := fun x => by
    rw [hBdef]; exact mem_slice_iff R' hkle hM1
  have hBrung : ∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q) := by
    intro x hx
    obtain ⟨j, hj, -, -, hjx⟩ := (hBmem x).mp hx
    exact hR'q ▸ (hjx ▸ List.getElem_mem hj)
  have hBne_r : ∀ x ∈ Bfull, x ≠ r := by
    intro x hx hcon
    obtain ⟨j, hj, hjk, -, hjx⟩ := (hBmem x).mp hx
    have : j = 0 := hR'path.nodup.getElem_inj_iff.mp (by rw [hjx, hcon, hR'0])
    omega
  obtain ⟨Ct, hCtdef⟩ : ∃ z : List V, z = Bfull.reverse ++ P.reverse := ⟨_, rfl⟩
  have hPlen : 2 ≤ P.length := StarBranchContext.two_le_length h
  have hCtmem : ∀ x : V, x ∈ Ct → x ∈ Bfull ∨ x ∈ P := fun x hx => by
    rwa [hCtdef, List.mem_append, List.mem_reverse, List.mem_reverse] at hx
  have hCtpath : IsPathFrom G Ct t p₁ :=
    isPathFrom_Ct h hPnotK hoverlap hkdef hkM hadjk hkmax hBmem hBrung hBne_r hCtdef
      (isPathFrom_reverse hBpath) (isPathFrom_reverse (StarBranchContext.isPathFrom_ends h))
  have hCtlen : 3 ≤ Ct.length := by
    rw [hCtdef]; simp only [List.length_append, List.length_reverse]; omega
  obtain ⟨lt, hCtl⟩ : ∃ l : List V, Ct = t :: l :=
    ⟨Ct.tail, (List.cons_head?_tail hCtpath.head?_eq).symm⟩
  have htnotin : t ∉ Ct.tail := by
    have hnd := hCtpath.nodup; rw [hCtl] at hnd ⊢; exact (List.nodup_cons.mp hnd).1
  have hCttail : ∀ x ∈ Ct.tail, x ∈ Ct ∧ x ≠ t := fun x hx =>
    ⟨List.mem_of_mem_tail hx, fun hcon => htnotin (hcon ▸ hx)⟩
  have hCt0 : Ct[0]'(by omega) = t := getElem_zero_of_head? hCtpath.head?_eq (by omega)
  obtain ⟨y₀, hy₀def⟩ : ∃ z : V, z = Ct[1]'(by omega) := ⟨_, rfl⟩
  have hy0adj : ∀ y ∈ Ct.tail, (G.Adj t y ↔ y = y₀) := by
    intro y hy
    obtain ⟨hyCt, hyt⟩ := hCttail y hy
    obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hyCt
    have hi0 : i ≠ 0 := by rintro rfl; exact hyt (hiy.symm.trans hCt0)
    constructor
    · intro hadj
      rw [← hCt0, ← hiy] at hadj
      have hidx := (path_adj_iff hCtpath.isPathList (by omega) hi).mp hadj
      have hi1 : i = 1 := by omega
      subst hi1; exact hiy.symm.trans hy₀def.symm
    · intro hyy
      rw [hyy, hy₀def, ← hCt0]
      exact (path_adj_iff hCtpath.isPathList (by omega) (by omega : 1 < Ct.length)).mpr (by omega)
  exact ⟨Bfull, Ct, y₀, hBrung, hBne_r, hCtmem, hCtpath, hCtlen, ⟨lt, hCtl⟩, hCttail,
    hy₀def ▸ List.getElem_mem _, hy0adj,
    hy₀def ▸ isPathFrom_tail_of_two_le_length hCtpath (by omega), fun _ => hy₀def.symm⟩

open Classical in
/-- Appending `s₁` to `Ct.tail` yields a path from `y₀` to `s₁` avoiding `t`. -/
private theorem isPathFrom_Ct_tail_append_s₁ {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t s₁ : V} (hs₁ : s₁ ∈ N c \ {r}) (ha : G.Adj p₁ s₁) (hPnotK : ∀ x ∈ P, x ∉ K)
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) (hs₁K : s₁ ∈ K)
    (hs₁R : s₁ ∉ edgeImage φ (trackEdges q))
    (hs₁noR : ∀ y ∈ edgeImage φ (trackEdges q), y ≠ r → ¬G.Adj s₁ y)
    {Bfull Ct : List V} {y₀ : V} (hBrung : ∀ x ∈ Bfull, x ∈ edgeImage φ (trackEdges q))
    (hBne_r : ∀ x ∈ Bfull, x ≠ r) (hCtmem : ∀ x ∈ Ct, x ∈ Bfull ∨ x ∈ P)
    (hCtpath : IsPathFrom G Ct t p₁) (hCtlen : 3 ≤ Ct.length)
    (hCtl : ∃ lt : List V, Ct = t :: lt) (hy₀mem : y₀ ∈ Ct)
    (hCt1 : ∀ h1 : 1 < Ct.length, Ct[1]'h1 = y₀) :
    s₁ ∉ Ct ∧ s₁ ≠ y₀ ∧ IsPathFrom G (Ct.tail ++ [s₁]) y₀ s₁ := by
  have hsings : IsPathFrom G [s₁] s₁ s₁ := ⟨isPathList_singleton G s₁, rfl, rfl⟩
  have hs₁notCt : s₁ ∉ Ct := by
    intro hx
    rcases hCtmem s₁ hx with hb | hp
    · exact hs₁R (hBrung s₁ hb)
    · exact hPnotK s₁ hp hs₁K
  have hs₁ney₀ : s₁ ≠ y₀ := fun hh => hs₁notCt (hh ▸ hy₀mem)
  have hCt2path : IsPathFrom G (Ct ++ [s₁]) t s₁ := by
    refine glue_path hCtpath hsings (fun x hx hmem =>
      hs₁notCt ((List.eq_of_mem_singleton hmem) ▸ hx)) ?_
    intro x hx y hy
    have hyeq : y = s₁ := List.eq_of_mem_singleton hy
    subst hyeq
    constructor
    · intro hadj
      rcases hCtmem x hx with hb | hp
      · exact absurd hadj.symm (hs₁noR x (hBrung x hb) (hBne_r x hb))
      · rcases edges_except_overlap h hoverlap x hp y hs₁K hs₁.2 hadj with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact ⟨h1, rfl⟩
        · exact absurd h2.1 hs₁R
    · rintro ⟨hxp, -⟩; rw [hxp]; exact ha
  have hCt2len : (Ct ++ [s₁]).length = Ct.length + 1 := by simp
  obtain ⟨lt, hlt⟩ := hCtl
  have htailapp : (Ct ++ [s₁]).tail = Ct.tail ++ [s₁] := by rw [hlt]; rfl
  refine ⟨hs₁notCt, hs₁ney₀, ?_⟩
  rw [← htailapp]
  have hh := isPathFrom_tail_of_two_le_length hCt2path (by omega : 2 ≤ (Ct ++ [s₁]).length)
  have hidx : (Ct ++ [s₁])[1]'(by omega) = y₀ := by
    rw [List.getElem_append_left (by omega : 1 < Ct.length), hCt1 (by omega)]
  rwa [hidx] at hh

open Classical in
/-- The last step: given the two tracks from the star vertex and their rung paths `S₁, S₂` to `t`,
the segment of the rung after the last attachment of `p₂`, together with `P`, gives the middle path,
and all the conditions hold. -/
private theorem completion_data_of_tracks {V : Type*}
    {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {r t s₁ s₂ : V} (hs₁ : s₁ ∈ N c \ {r}) (hs₂ : s₂ ∈ N c \ {r}) (ha : G.Adj p₁ s₁)
    (hna : ¬G.Adj p₁ s₂) (hstar : ∀ (d : Fin n), N d = edgeImage φ (incidentEdges H d))
    (hPnotK : ∀ x ∈ P, x ∉ K) {b : Fin n} {R' : List V} (hR'pos : 0 < R'.length)
    (hR'q : {x : V | x ∈ R'} = edgeImage φ (trackEdges q)) (hNcR : N c ∩ {x : V | x ∈ R'} = {r})
    (hrNc : r ∈ N c) (hR'0 : R'[0] = r) (hrt : r ≠ t) (hR'path : IsPathFrom G R' r t)
    (hR'l : R'[R'.length - 1] = t) {e₁ : Sym2 (Fin n)} {he₁ : e₁ ∈ H.edgeSet}
    (hs₁eq : s₁ = ↑(φ ⟨e₁, he₁⟩)) {e₂ : Sym2 (Fin n)} {he₂ : e₂ ∈ H.edgeSet}
    (hs₂eq : s₂ = ↑(φ ⟨e₂, he₂⟩)) (hs₁s₂ : s₁ ≠ s₂)
    (hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r}) {tk₁ : List (Fin n)}
    (htk₁2 : 2 ≤ tk₁.length) (htk₁ : IsTrackFrom H tk₁ c b) {tk₂ : List (Fin n)}
    (htk₂2 : 2 ≤ tk₂.length) (htk₂ : IsTrackFrom H tk₂ c b)
    (htk₂f : ∀ g ∈ trackEdges tk₂, g ≠ e₂ → ∀ w ∈ g, w ∉ e₁)
    (hcross_rung : ∀ x ∈ K, x ∉ edgeImage φ (trackEdges q) → ∀ y ∈ edgeImage φ (trackEdges q),
      G.Adj x y → x ∈ N c ∧ y = r ∨ x ∈ N b ∧ y = t) (hs₁K : s₁ ∈ K)
    (hs₁R : s₁ ∉ edgeImage φ (trackEdges q)) (hs₂R : s₂ ∉ edgeImage φ (trackEdges q))
    (hs₁noR : ∀ y ∈ edgeImage φ (trackEdges q), y ≠ r → ¬G.Adj s₁ y)
    (hA₂mem : ∀ (x : V), x ∈ trackRung φ tk₂ htk₂.left ↔ x ∈ edgeImage φ (trackEdges tk₂))
    (hA₁K : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∈ K) (hA₂K : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∈ K)
    (hA₁disj : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∉ edgeImage φ (trackEdges q))
    (hA₂disj : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∉ edgeImage φ (trackEdges q))
    (hA₁star : ∀ x ∈ trackRung φ tk₁ htk₁.left, x ∈ N c → x = s₁)
    (hA₂star : ∀ x ∈ trackRung φ tk₂ htk₂.left, x ∈ N c → x = s₂)
    (htR : t ∈ edgeImage φ (trackEdges q))
    (hS₁path : IsPathFrom G (trackRung φ tk₁ htk₁.left ++ [t]) s₁ t)
    (hS₂path : IsPathFrom G (trackRung φ tk₂ htk₂.left ++ [t]) s₂ t) :
    ∃ (S₁ : List V) (S₂ : List V) (Qm : List V) (y₀ : V) (y₁ : V), IsPathFrom G S₁ s₁ t ∧
      IsPathFrom G S₂ s₂ t ∧ IsPathFrom G Qm y₀ y₁ ∧ IsPathFrom G (Qm ++ [s₁]) y₀ s₁ ∧ (∀ x ∈ S₁,
      x ∉ Qm) ∧ (∀ x ∈ S₂, x ∉ Qm ++ [s₁]) ∧ (∀ x ∈ S₁, ∀ y ∈ Qm, G.Adj x y ↔ x = t ∧ y = y₀ ∨
      x = s₁ ∧ y = y₁) ∧ (∀ x ∈ S₂, ∀ y ∈ Qm ++ [s₁], G.Adj x y ↔ x = t ∧ y = y₀ ∨ x = s₂ ∧
      y = s₁) ∧ 4 ≤ S₁.length + Qm.length ∧ 4 ≤ S₂.length + (Qm ++ [s₁]).length ∧
      S₁.length % 2 = S₂.length % 2 := by
  obtain ⟨Bfull, Ct, y₀, hBrung, hBne_r, hCtmem, hCtpath, hCtlen, hCtl, hCttail, hy₀mem,
    hy0adj, hQmpath, hCt1⟩ :=
    exists_middle_path_from_far_end h hPnotK hR'pos hR'q hrNc hR'0 hrt hR'path hR'l hoverlap
  have hrR : r ∈ edgeImage φ (trackEdges q) := by
    rw [← hR'q]; have hmem : r ∈ ({r} : Set V) := rfl; rw [← hNcR] at hmem; exact hmem.2
  have hts₁ : t ≠ s₁ := fun hh => hs₁R (hh ▸ htR)
  have hts₂ : t ≠ s₂ := fun hh => hs₂R (hh ▸ htR)
  obtain ⟨hs₁notCt, hs₁ney₀, hlongpath⟩ :=
    isPathFrom_Ct_tail_append_s₁ h hs₁ ha hPnotK hoverlap hs₁K hs₁R hs₁noR
      hBrung hBne_r hCtmem hCtpath hCtlen hCtl hy₀mem hCt1
  have hs₂s₁adj : G.Adj s₂ s₁ := star_adj hstar c hs₂.1 hs₁.1 (Ne.symm hs₁s₂)
  refine ⟨trackRung φ tk₁ htk₁.1 ++ [t], trackRung φ tk₂ htk₂.1 ++ [t], Ct.tail, y₀, p₁,
    hS₁path, hS₂path, hQmpath, hlongpath, ?_, ?_,
    adj_iff_S₁_middle h ha hoverlap htk₁ hcross_rung hA₁K hA₁disj hA₁star htR hBrung hBne_r
      hrR hts₁ hCtmem hCttail hy0adj,
    adj_iff_S₂_middle h hna hrt hs₁eq hs₂eq hoverlap htk₂ htk₂f hcross_rung hs₁noR hA₂mem hA₂K
      hA₂disj hA₂star htR hBrung hBne_r hrR hts₂ hCtmem hCttail hy0adj hs₁notCt hs₁ney₀ hs₂s₁adj,
    ?_, ?_, ?_⟩
  · intro x hx hmem
    obtain ⟨hxCt, hxt⟩ := hCttail x hmem
    rcases List.mem_append.mp hx with hxA | hxtt
    · rcases hCtmem x hxCt with hb | hp
      · exact hA₁disj x hxA (hBrung x hb)
      · exact hPnotK x hp (hA₁K x hxA)
    · exact hxt (List.eq_of_mem_singleton hxtt)
  · intro x hx hmem
    rcases List.mem_append.mp hmem with hm | hm
    · obtain ⟨hxCt, hxt⟩ := hCttail x hm
      rcases List.mem_append.mp hx with hxA | hxtt
      · rcases hCtmem x hxCt with hb | hp
        · exact hA₂disj x hxA (hBrung x hb)
        · exact hPnotK x hp (hA₂K x hxA)
      · exact hxt (List.eq_of_mem_singleton hxtt)
    · have hxs : x = s₁ := List.eq_of_mem_singleton hm
      rcases List.mem_append.mp hx with hxA | hxtt
      · exact hs₁s₂ (hxs.symm.trans (hA₂star x hxA (hxs ▸ hs₁.1)))
      · exact hts₁ ((List.eq_of_mem_singleton hxtt).symm.trans hxs)
  · have h1 : (trackRung φ tk₁ htk₁.1 ++ [t]).length = trackLength tk₁ + 1 := by
      simp [trackRung_length]
    have h2 : Ct.tail.length = Ct.length - 1 := by simp
    simp only [trackLength] at h1
    omega
  · have h1 : (trackRung φ tk₂ htk₂.1 ++ [t]).length = trackLength tk₂ + 1 := by
      simp [trackRung_length]
    have h2 : (Ct.tail ++ [s₁]).length = Ct.length - 1 + 1 := by simp
    simp only [trackLength] at h1
    omega
  · obtain ⟨-, -, ⟨-, hbip⟩, -⟩ := h.ready
    obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
    have hpar : Even (trackLength tk₁) ↔ Even (trackLength tk₂) :=
      (even_trackLength_iff col htk₁).trans (even_trackLength_iff col htk₂).symm
    have h1 : (trackRung φ tk₁ htk₁.1 ++ [t]).length = trackLength tk₁ + 1 := by
      simp [trackRung_length]
    have h2 : (trackRung φ tk₂ htk₂.1 ++ [t]).length = trackLength tk₂ + 1 := by
      simp [trackRung_length]
    rw [Nat.even_iff, Nat.even_iff] at hpar
    simp only [trackLength] at hpar h1 h2
    omega

/-- Align the rung `R'` of the oriented branch `Q` with the given path `R` so both run from `r`
to `t`, with `r ≠ t`. -/
private theorem rung_ends_match_branch {V : Type*} [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {J : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {N : Fin n → Set V} {F : Set V} {P : List V}
    {p₁ p₂ : V} {c : Fin n} {q : List (Fin n)} (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    {R : List V} {r t : V} (hR : IsPathFrom G R r t)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hinter : N c ∩ {x : V | x ∈ R} = {r}) {b : Fin n} {Q : List (Fin n)}
    (hQfrom : IsTrackFrom H Q c b) (hQ2 : 2 ≤ Q.length) (hQeq : trackEdges Q = trackEdges q) :
    ∃ (R' : List V) (hR'pos : 0 < R'.length),
      IsPathFrom G R' r t ∧ {x : V | x ∈ R'} = edgeImage φ (trackEdges q) ∧
      N c ∩ {x : V | x ∈ R'} = {r} ∧ N b ∩ {x : V | x ∈ R'} = {t} ∧
      r ∈ N c ∧ R'[0]'hR'pos = r ∧ R'[R'.length - 1]'(by omega) = t ∧ r ≠ t := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨R', r', s', hR'path, hR'set, hNc', hNb'⟩ := rung_intersections h hQfrom hQ2
  have hR'q : {x : V | x ∈ R'} = edgeImage φ (trackEdges q) := by rw [hR'set, hQeq]
  have hsame : ∀ x : V, x ∈ R ↔ x ∈ R' := fun x =>
    ⟨fun hx => (Set.ext_iff.mp (hRset.trans hR'q.symm) x).mp hx,
      fun hx => (Set.ext_iff.mp (hR'q.trans hRset.symm) x).mp hx⟩
  have hrr' : r = r' := by
    have h1 : N c ∩ {x : V | x ∈ R} = N c ∩ {x : V | x ∈ R'} := by rw [hRset, hR'q]
    rw [hinter, hNc'] at h1
    exact Set.singleton_injective h1
  subst hrr'
  have hrNc : r ∈ N c := by
    have hmem : r ∈ ({r} : Set V) := rfl; rw [← hNc'] at hmem; exact hmem.1
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  have hR'pos : 0 < R'.length := path_length_pos hR'path.isPathList
  have hR0 : R[0]'hRpos = r := getElem_zero_of_head? hR.head?_eq hRpos
  have hRl : R[R.length - 1]'(by omega) = t := getElem_last_of_getLast? hR.getLast?_eq hRpos
  have hR'0 : R'[0]'hR'pos = r := getElem_zero_of_head? hR'path.head?_eq hR'pos
  have hR'l : R'[R'.length - 1]'(by omega) = s' :=
    getElem_last_of_getLast? hR'path.getLast?_eq hR'pos
  have hrt : r ≠ t := by
    obtain ⟨x, hx, -⟩ := last_outside_star h
    have hxR : x ∈ R := by
      have hmem : x ∈ {y : V | y ∈ R} := by rw [hRset]; exact hx.1
      exact hmem
    have hxr : x ≠ r := fun hh => hx.2 (hh ▸ hrNc)
    intro hcon
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxR
    have h1 : R.length = 1 := by
      by_contra hlen
      have : (0 : ℕ) = R.length - 1 := hR.nodup.getElem_inj_iff.mp (by rw [hR0, hRl, hcon])
      omega
    have hi0 : i = 0 := by omega
    subst hi0
    exact hxr (hix.symm.trans hR0)
  have hts' : t = s' := by
    rcases end_mem_ends hR.isPathList hR'path.isPathList hRpos hR'pos hsame
        (x := t) (Or.inr hRl.symm) with hh | hh
    · exact absurd (hh.trans hR'0).symm hrt
    · exact hh.trans hR'l
  subst hts'
  exact ⟨R', hR'pos, hR'path, hR'q, hNc', hNb', hrNc, hR'0, hR'l, hrt⟩

/-- Appending the far end `t` of the branch rung to a side track rung yields a path from its start
vertex `s` to `t`, disjoint from the branch rung and meeting `N c` only at `s`. -/
private theorem side_track_rung_to_far_end {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {N : Fin n → Set V} {c b : Fin n} {q Q tk : List (Fin n)} {r t s : V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    (hQeq : trackEdges Q = trackEdges q) (hrt : r ≠ t)
    (htk : IsTrackFrom H tk c b) (htk2 : 2 ≤ tk.length)
    {e : Sym2 (Fin n)} (he : e ∈ H.edgeSet) (hseq : s = ↑(φ ⟨e, he⟩))
    (hfe : firstTrackEdge tk htk2 = e) (htkQ : ∀ g ∈ trackEdges tk, g ∉ trackEdges Q)
    (hcross_rung : ∀ x ∈ K, x ∉ edgeImage φ (trackEdges q) → ∀ y ∈ edgeImage φ (trackEdges q),
      G.Adj x y → x ∈ N c ∧ y = r ∨ x ∈ N b ∧ y = t)
    (htNb : t ∈ N b) (htR : t ∈ edgeImage φ (trackEdges q)) :
    (∀ x ∈ trackRung φ tk htk.isTrackList, x ∈ K) ∧
    (∀ x ∈ trackRung φ tk htk.isTrackList, x ∉ edgeImage φ (trackEdges q)) ∧
    (∀ x ∈ trackRung φ tk htk.isTrackList, x ∈ N c → x = s) ∧
    IsPathFrom G (trackRung φ tk htk.isTrackList ++ [t]) s t := by
  have hfirst : firstRungVertex φ tk htk.isTrackList htk2 = s := by
    rw [firstRungVertex_eq htk.isTrackList htk2 he hfe]; exact hseq.symm
  have hpath : IsPathFrom G (trackRung φ tk htk.isTrackList) s
      (lastRungVertex φ tk htk.isTrackList htk2) := by
    have hp := trackRung_isPathFrom_ends φ htk htk2
    rwa [hfirst] at hp
  have hmem : ∀ x : V, x ∈ trackRung φ tk htk.isTrackList ↔ x ∈ edgeImage φ (trackEdges tk) :=
    fun x => mem_trackRung_iff φ htk.isTrackList
  have hK : ∀ x ∈ trackRung φ tk htk.isTrackList, x ∈ K := trackRung_subset_K φ tk htk.isTrackList
  have hdisj : ∀ x ∈ trackRung φ tk htk.isTrackList, x ∉ edgeImage φ (trackEdges q) :=
    fun x hx hcon => image_disjoint htkQ x ((hmem x).mp hx) (hQeq.symm ▸ hcon)
  have hstar_s : ∀ x ∈ trackRung φ tk htk.isTrackList, x ∈ N c → x = s := fun x hx hxc => by
    rw [← hfirst]; exact rung_meet_star_first hstar htk htk2 ((hmem x).mp hx) hxc
  have hlastNb : lastRungVertex φ tk htk.isTrackList htk2 ∈ N b := by
    rw [hstar b]
    exact ⟨lastTrackEdge tk htk2, lastTrackEdge_mem htk.isTrackList htk2,
      ⟨lastTrackEdge_mem htk.isTrackList htk2, lastTrackEdge_contains htk htk2⟩, rfl⟩
  have hfadj : G.Adj (lastRungVertex φ tk htk.isTrackList htk2) t :=
    star_adj hstar b hlastNb htNb (fun hcon =>
      hdisj _ (lastRungVertex_mem φ htk.isTrackList htk2) (hcon ▸ htR))
  have hAt : ∀ x ∈ trackRung φ tk htk.isTrackList, G.Adj x t →
      x = lastRungVertex φ tk htk.isTrackList htk2 := by
    intro x hx hadj
    rcases hcross_rung x (hK x hx) (hdisj x hx) t htR hadj with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2.symm hrt
    · exact rung_meet_star_last hstar htk htk2 ((hmem x).mp hx) h1
  refine ⟨hK, hdisj, hstar_s, glue_path hpath ⟨isPathList_singleton G t, rfl, rfl⟩
    (fun x hx hm => hdisj x hx ((List.eq_of_mem_singleton hm) ▸ htR)) ?_⟩
  intro x hx y hy
  have hyt : y = t := List.eq_of_mem_singleton hy
  subst hyt
  exact ⟨fun hadj => ⟨hAt x hx hadj, rfl⟩, fun hh => hh.1 ▸ hfadj⟩

/-- In the setting of `exists_twoTrackCompletion`, there are paths `S₁` from `s₁` to `t` and `S₂`
from `s₂` to `t` of the same parity, and a path through `F` and the rung, with the disjointness and
edge conditions that make up `TwoTrackCompletion`. -/
theorem exists_completion_data [Finite V] (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∈ q) (R : List V) (r t : V)
    (hR : IsPathFrom G R r t)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hinter : N c ∩ {x : V | x ∈ R} = {r})
    (s₁ s₂ : V) (hs₁ : s₁ ∈ N c \ {r}) (hs₂ : s₂ ∈ N c \ {r})
    (ha : G.Adj p₁ s₁) (hna : ¬ G.Adj p₁ s₂) :
    ∃ (S₁ S₂ Qm : List V) (y₀ y₁ : V),
      IsPathFrom G S₁ s₁ t ∧ IsPathFrom G S₂ s₂ t ∧ IsPathFrom G Qm y₀ y₁ ∧
      IsPathFrom G (Qm ++ [s₁]) y₀ s₁ ∧
      (∀ x ∈ S₁, x ∉ Qm) ∧ (∀ x ∈ S₂, x ∉ Qm ++ [s₁]) ∧
      (∀ x ∈ S₁, ∀ y ∈ Qm, (G.Adj x y ↔ (x = t ∧ y = y₀) ∨ (x = s₁ ∧ y = y₁))) ∧
      (∀ x ∈ S₂, ∀ y ∈ Qm ++ [s₁],
        (G.Adj x y ↔ (x = t ∧ y = y₀) ∨ (x = s₂ ∧ y = s₁))) ∧
      4 ≤ S₁.length + Qm.length ∧ 4 ≤ S₂.length + (Qm ++ [s₁]).length ∧
      S₁.length % 2 = S₂.length % 2 := by
  classical
  have := Fintype.ofFinite V
  have hstar := StarBranchContext.star_eq h
  obtain ⟨-, hJ, ⟨hsub, -⟩, -, hFK, -⟩ := h.ready
  have hPnotK : ∀ x ∈ P, x ∉ K := fun x hx =>
    hFK (by rw [← StarBranchContext.vertexSet_eq h]; exact hx)
  obtain ⟨b, Q, hQb, hQfrom, hQeq, hbB⟩ := orient_incident h hcq
  have hQ2 : 2 ≤ Q.length := by
    have he := firstTrackEdge_mem_trackEdges (branch_two_le_length h)
    rw [← hQeq] at he; obtain ⟨i, hi, -⟩ := he; omega
  obtain ⟨R', hR'pos, hR'path, hR'q, hNcR, hNbt, hrNc, hR'0, hR'l, hrt⟩ :=
    rung_ends_match_branch h hR hRset hinter hQfrom hQ2 hQeq
  obtain ⟨e₁, he₁, hce₁, hs₁eq⟩ : s₁ ∈ edgeImage φ (incidentEdges H c) := hstar c ▸ hs₁.1
  obtain ⟨e₂, he₂, hce₂, hs₂eq⟩ : s₂ ∈ edgeImage φ (incidentEdges H c) := hstar c ▸ hs₂.1
  have hs₁s₂ : s₁ ≠ s₂ := by rintro rfl; exact hna ha
  have he₁₂ : e₁ ≠ e₂ := by rintro rfl; exact hs₁s₂ (hs₁eq.trans hs₂eq.symm)
  have hoverlap : N c ∩ edgeImage φ (trackEdges q) ⊆ {r} := by rw [← hR'q, hNcR]
  have hnotrung : ∀ x : V, x ∈ N c → x ≠ r → x ∉ edgeImage φ (trackEdges q) :=
    fun x hxc hxr hxR => hxr (hoverlap ⟨hxc, hxR⟩)
  have he₁Q : e₁ ∉ trackEdges Q := fun hcon =>
    hnotrung s₁ hs₁.1 hs₁.2 ⟨e₁, he₁, hQeq ▸ hcon, hs₁eq⟩
  have he₂Q : e₂ ∉ trackEdges Q := fun hcon =>
    hnotrung s₂ hs₂.1 hs₂.2 ⟨e₂, he₂, hQeq ▸ hcon, hs₂eq⟩
  obtain ⟨tk₁, htk₁2, htk₁, hfe₁, htk₁Q, -⟩ :=
    exists_side_track hJ hsub hQb hQfrom hQ2 h.star hbB he₁ he₂ hce₁.2 hce₂.2 he₁₂ he₁Q he₂Q
  obtain ⟨tk₂, htk₂2, htk₂, hfe₂, htk₂Q, htk₂f⟩ :=
    exists_side_track hJ hsub hQb hQfrom hQ2 h.star hbB he₂ he₁ hce₂.2 hce₁.2 (Ne.symm he₁₂)
      he₂Q he₁Q
  have hbe₁ : b ∉ e₁ := end_not_mem_edge hJ hsub hQb hQfrom hQ2 h.star hbB he₁ hce₁.2 he₁Q
  have hs₁Nb : s₁ ∉ N b := by
    rw [hstar b]
    rintro ⟨g, hg, hgb, hgs⟩
    have hgg : e₁ = g := congrArg Subtype.val (φ.injective (Subtype.ext (hs₁eq.symm.trans hgs)))
    exact hbe₁ (hgg ▸ hgb.2)
  have hcross_rung := mem_rung_of_adj_of_not_mem hstar hQb hQfrom hQeq hR'q hNcR hNbt
  have hs₁K : s₁ ∈ K := StarBranchContext.star_subset h c hs₁.1
  have hs₁R : s₁ ∉ edgeImage φ (trackEdges q) := hnotrung s₁ hs₁.1 hs₁.2
  have hs₂R : s₂ ∉ edgeImage φ (trackEdges q) := hnotrung s₂ hs₂.1 hs₂.2
  have hs₁noR : ∀ y ∈ edgeImage φ (trackEdges q), y ≠ r → ¬ G.Adj s₁ y := by
    intro y hy hyr hadj
    rcases hcross_rung s₁ hs₁K hs₁R y hy hadj with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hyr h2
    · exact hs₁Nb h1
  have htNb : t ∈ N b := by
    have hmem : t ∈ ({t} : Set V) := rfl; rw [← hNbt] at hmem; exact hmem.1
  have htR : t ∈ edgeImage φ (trackEdges q) := by
    rw [← hR'q]; have hmem : t ∈ ({t} : Set V) := rfl; rw [← hNbt] at hmem; exact hmem.2
  obtain ⟨hA₁K, hA₁disj, hA₁star, hS₁path⟩ :=
    side_track_rung_to_far_end hstar hQeq hrt htk₁ htk₁2 he₁ hs₁eq hfe₁ htk₁Q hcross_rung htNb htR
  obtain ⟨hA₂K, hA₂disj, hA₂star, hS₂path⟩ :=
    side_track_rung_to_far_end hstar hQeq hrt htk₂ htk₂2 he₂ hs₂eq hfe₂ htk₂Q hcross_rung htNb htR
  exact completion_data_of_tracks h hs₁ hs₂ ha hna hstar hPnotK hR'pos hR'q hNcR hrNc hR'0 hrt
    hR'path hR'l hs₁eq hs₂eq hs₁s₂ hoverlap htk₁2 htk₁ htk₂2 htk₂ htk₂f hcross_rung hs₁K hs₁R hs₂R
    hs₁noR (fun _ => mem_trackRung_iff φ htk₂.isTrackList) hA₁K hA₂K hA₁disj hA₂disj hA₁star
    hA₂star htR hS₁path hS₂path

end PaperLib.PerfectGraph
