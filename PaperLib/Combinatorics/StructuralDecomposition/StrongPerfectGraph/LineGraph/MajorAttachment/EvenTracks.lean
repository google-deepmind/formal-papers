/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Even tracks without edges of a class

Let `X`, `X₁` and `X₂` be the three classes of edges of a bipartite subdivision `H` of a 3-connected
graph `J`. When the antipath of statement 6.1 is even, every edge of `X₁` meets every edge of `X₂`.
In addition, an even track `M` with no edge in a class `S`, but with edges of `S` before and after
it, meets every edge of `S`. Here `S` is `X`, `X ∪ X₁` or `X ∪ X₂`.

This file proves that an edge of `S` even contains an end of `M`. If it met `M` only in an internal
vertex `z`, then a shorter part of `M` would be such a track as well, unless both parts of `M` at
`z` are odd. In that case the two edges of `M` at `z` lie in `X₁` and `X₂`, and both parts of `M`
have length one. This is not allowed by the fact on tracks with four edges. As a consequence, no
vertex has three disjoint arms that reach `X` when two of the arms do not start in `X`.

## Main results

* `EvenClasses.mem_or_mem`: every edge of `S` contains an end of an even gap
* `EvenClasses.not_disjoint_arms`: of three disjoint arms that reach `X`, two start in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {X X₁ X₂ S : Set (Sym2 W)} {M N : List W} {a c p q t v x y z : W}

/-- A gap read backwards is a gap. -/
theorem IsEvenGap.symm (h : IsEvenGap H S M x y a c) : IsEvenGap H S M.reverse y x c a where
  track := h.track.reverse
  even := by simpa [pathLength] using h.even
  ne := h.ne.symm
  disjoint := trackEdges_reverse M ▸ h.disjoint
  first := Sym2.eq_swap ▸ h.last
  last := Sym2.eq_swap ▸ h.first
  first_notMem := by simpa using h.last_notMem
  last_notMem := by simpa using h.first_notMem
  ends_ne := h.ends_ne.symm

namespace EvenClasses

/-- The sets `X₁` and `X₂` can be exchanged. -/
theorem symm (h : EvenClasses J H ι T X X₁ X₂) : EvenClasses J H ι T X X₂ X₁ where
  toEdgeClasses := h.toEdgeClasses.symm
  meets := fun e₁ h₁ e₂ h₂ hd => h.meets e₂ h₂ e₁ h₁ fun z hz => hd z hz.symm
  no_alternating := fun a x z y c hnd hax hxz hzy hyc => h.no_alternating c y z x a
    (by simpa using List.nodup_reverse.mpr hnd) (Sym2.eq_swap ▸ hyc) (Sym2.eq_swap ▸ hzy)
    (Sym2.eq_swap ▸ hxz) (Sym2.eq_swap ▸ hax)
  hits := fun S hS => h.hits S (hS.imp_right Or.symm)

/-- A track of odd length consists of a track of even length and one more edge at the end. -/
private theorem exists_even_init (hM : IsTrackFrom H M x y) (hodd : Odd (pathLength M)) :
    ∃ (p : W) (N : List W), IsTrackFrom H N x p ∧ Even (pathLength N) ∧ (∀ w ∈ N, w ∈ M ∧ w ≠ y) ∧
      trackEdges M = insert s(y, p) (trackEdges N) := by
  simp only [pathLength, Nat.odd_iff, Nat.even_iff] at hodd ⊢
  obtain ⟨p, N, hN, hlen, hmem⟩ := hM.exists_without_last (by omega)
  have := List.length_pos_of_ne_nil hN.ne_nil
  exact ⟨p, N, hN, by omega, hmem⟩

/-- Let `M` be an even gap for `S` that ends in `y`, and let `N` be an even gap for a larger class
that uses only vertices of `M`. Then `N` contains `y`, since it meets the edge of `S` after `M`. -/
private theorem last_mem (h : EvenClasses J H ι T X X₁ X₂) {S' : Set (Sym2 W)}
    (hS : S' = X ∨ S' = X ∪ X₁ ∨ S' = X ∪ X₂) (hSS : S ⊆ S') (hM : IsEvenGap H S M x y a c)
    {b d : W} (hN : IsEvenGap H S' N p q b d) (hNM : ∀ w ∈ N, w ∈ M) : y ∈ N := by
  obtain ⟨w, hw, hw'⟩ := h.hits S' hS N p q b d hN _ (hSS hM.last)
  rcases Sym2.mem_iff.mp hw' with rfl | rfl
  exacts [hw, (hM.last_notMem (hNM _ hw)).elim]

/-- Let `M` be an even gap for `S`, and let `N` be an odd first part of `M` that ends in `z`. Then
no edge of `S` joins `z` to a vertex of `N` other than the first one. -/
private theorem chord_notMem (h : EvenClasses J H ι T X X₁ X₂)
    (hS : S = X ∨ S = X ∪ X₁ ∨ S = X ∪ X₂) (hM : IsEvenGap H S M x y a c)
    (hN : IsTrackFrom H N x z) (hNM : ∀ w ∈ N, w ∈ M) (hNE : trackEdges N ⊆ trackEdges M)
    (hy : y ∉ N) (hodd : Odd (pathLength N)) (hzt : s(z, t) ∈ S) (hadj : H.Adj z t) (htx : t ≠ x) :
    t ∉ N := by
  intro ht
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
  obtain ⟨A, D, hA, hD, hAD, hlen, hE, hmem⟩ := hN.exists_split ht
  have hDodd : ¬ Even (pathLength D) := fun he =>
    col.valid hadj ((hD.even_pathLength_iff col).mp he).symm
  have hAeven : Even (pathLength A) := by grind
  have hsub : ∀ w ∈ A, w ∈ N := fun w hw => (hmem w).mpr (Or.inl hw)
  have hzA : z ∉ A := fun hz => hadj.ne (hAD z hz (List.mem_of_getLast? hD.getLast?_eq))
  exact hy (hsub y (h.last_mem hS le_rfl hM (N := A) (p := x) (q := t) (b := a) (d := z)
    ⟨hA, hAeven, htx.symm, hM.disjoint.mono_right ((Set.subset_union_left.trans hE.ge).trans hNE),
      hM.first, Sym2.eq_swap ▸ hzt, fun ha => hM.first_notMem (hNM _ (hsub _ ha)), hzA,
      fun haz => hM.first_notMem (hNM _ (haz ▸ List.mem_of_getLast? hN.getLast?_eq))⟩
    fun w hw => hNM w (hsub w hw)))

/-- Let `M` be an even gap for `X`, and let `N` be an even first part of `M` that ends in `p`. If
`p` has an edge in `X₁` to a vertex `z` of `M`, and `z` has an edge in `X₂` to a vertex outside `N`,
then `N` has length zero. -/
private theorem eq_of_mem_classes (h : EvenClasses J H ι T X X₁ X₂) (hM : IsEvenGap H X M x y a c)
    (hN : IsTrackFrom H N x p) (hNM : ∀ w ∈ N, w ∈ M) (hNE : trackEdges N ⊆ trackEdges M)
    (hy : y ∉ N) (heven : Even (pathLength N)) (hz : z ∈ M) (hzN : z ∉ N) (hqN : q ∉ N)
    (hzp : s(z, p) ∈ X₁) (hzq : s(z, q) ∈ X₂) : p = x := by
  by_contra hpx
  refine hy (h.last_mem (S' := X ∪ X₁) (by simp) Set.subset_union_left hM (N := N) (p := x) (q := p)
    (b := a) (d := z) ⟨hN, heven, Ne.symm hpx, Set.disjoint_union_left.mpr
      ⟨hM.disjoint.mono_right hNE, Set.disjoint_left.mpr fun e he heN => ?_⟩, Or.inl hM.first,
      Or.inr (Sym2.eq_swap ▸ hzp), fun ha => hM.first_notMem (hNM _ ha), hzN,
      fun haz => hM.first_notMem (haz ▸ hz)⟩ hNM)
  refine h.meets e he _ hzq fun w hw => ?_
  rcases Sym2.mem_iff.mp hw.2 with rfl | rfl
  exacts [hzN (ends_mem_of_mem_trackEdges heN hw.1), hqN (ends_mem_of_mem_trackEdges heN hw.1)]

/-- Let `z` split an even gap `M` for `S` into two tracks `A` and `D` of even length, neither of
which has length zero. Then no edge of `S` contains `z`, since `A` or `D` would be an even gap that
misses the edge of `S` at the other end of `M`. -/
private theorem not_even_split (h : EvenClasses J H ι T X X₁ X₂)
    (hS : S = X ∨ S = X ∪ X₁ ∨ S = X ∪ X₂) (hM : IsEvenGap H S M x y a c) {A D : List W}
    (hA : IsTrackFrom H A x z) (hD : IsTrackFrom H D z y) (hAD : ∀ w ∈ A, w ∈ D → w = z)
    (hE : trackEdges M = trackEdges A ∪ trackEdges D) (hmem : ∀ w, w ∈ M ↔ w ∈ A ∨ w ∈ D)
    (hxz : x ≠ z) (hyz : y ≠ z) (hf : s(z, t) ∈ S) (hadj : H.Adj z t)
    (heven : Even (pathLength A)) (heven' : Even (pathLength D)) : False := by
  have hyA : y ∉ A := fun hy => hyz (hAD y hy (List.mem_of_getLast? hD.getLast?_eq))
  have hxD : x ∉ D := fun hx => hxz (hAD x (List.mem_of_head? hA.head?_eq) hx)
  have hAM : ∀ w ∈ A, w ∈ M := fun w hw => (hmem w).mpr (Or.inl hw)
  have hDM : ∀ w ∈ D, w ∈ M := fun w hw => (hmem w).mpr (Or.inr hw)
  by_cases ht : t ∈ A ∨ t = a
  · have hgap : IsEvenGap H S D z y t c := ⟨hD, heven', Ne.symm hyz,
      hM.disjoint.mono_right (hE ▸ Set.subset_union_right), Sym2.eq_swap ▸ hf, hM.last, ?_,
      fun hc => hM.last_notMem (hDM c hc), ?_⟩
    · exact hxD (by simpa using h.last_mem hS le_rfl hM.symm hgap.symm (by simpa using hDM))
    · rcases ht with ht | rfl
      exacts [fun ht' => hadj.ne' (hAD t ht ht'), fun ht => hM.first_notMem (hDM _ ht)]
    · rcases ht with ht | rfl
      exacts [fun htc => hM.last_notMem (hAM _ (htc ▸ ht)), hM.ends_ne]
  · rw [not_or] at ht
    exact hyA (h.last_mem hS le_rfl hM ⟨hA, heven, hxz,
      hM.disjoint.mono_right (hE ▸ Set.subset_union_left), hM.first, hf,
      fun ha => hM.first_notMem (hAM a ha), ht.1, Ne.symm ht.2⟩ hAM)

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Let `S` be `X`, `X ∪ X₁` or
`X ∪ X₂`. Every edge of `S` contains one of the two ends of an even gap for `S`. -/
theorem mem_or_mem (h : EvenClasses J H ι T X X₁ X₂) (hS : S = X ∨ S = X ∪ X₁ ∨ S = X ∪ X₂)
    (hM : IsEvenGap H S M x y a c) {f : Sym2 W} (hf : f ∈ S) : x ∈ f ∨ y ∈ f := by
  by_contra! hne
  -- suppose that `f` misses both ends. Then it has another vertex `z` of the track `M`
  obtain ⟨z, hz, hzf⟩ := h.hits S hS M x y a c hM f hf
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hzf
  simp only [Sym2.mem_iff, not_or] at hne
  obtain ⟨⟨hxz, hxt⟩, hyz, hyt⟩ := hne
  have hadj : H.Adj z t := by
    refine h.subset (a := s(z, t)) ?_
    rcases hS with rfl | rfl | rfl <;> simp only [Set.mem_union] at hf ⊢ <;> tauto
  -- split `M` at `z` into `A` and `D`
  obtain ⟨A, D, hA, hD, hAD, hlen, hE, hmem⟩ := hM.track.exists_split hz
  have hyD : y ∈ D := List.mem_of_getLast? hD.getLast?_eq
  have hxA : x ∈ A := List.mem_of_head? hA.head?_eq
  have hzA : z ∈ A := List.mem_of_getLast? hA.getLast?_eq
  have hzD : z ∈ D := List.mem_of_head? hD.head?_eq
  have hyA : y ∉ A := fun hy => hyz (hAD y hy hyD)
  have hxD : x ∉ D := fun hx => hxz (hAD x hxA hx)
  have hAM : ∀ w ∈ A, w ∈ M := fun w hw => (hmem w).mpr (Or.inl hw)
  have hDM : ∀ w ∈ D, w ∈ M := fun w hw => (hmem w).mpr (Or.inr hw)
  have hEA : trackEdges A ⊆ trackEdges M := hE ▸ Set.subset_union_left
  have hED : trackEdges D ⊆ trackEdges M := hE ▸ Set.subset_union_right
  have hDA := Nat.even_add.mp (hlen ▸ hM.even)
  -- the two parts cannot both be even, so both are odd, and the other end `t` of `f` is not on `M`
  rcases Nat.even_or_odd (pathLength A) with heven | hodd
  · exact (h.not_even_split hS hM hA hD hAD hE hmem hxz hyz hf hadj heven (hDA.mp heven)).elim
  have hDodd : Odd (pathLength D.reverse) := by
    simpa only [pathLength_reverse] using
      Nat.not_even_iff_odd.mp (mt hDA.mpr (Nat.not_even_iff_odd.mpr hodd))
  have htA := h.chord_notMem hS hM hA hAM hEA hyA hodd hf hadj (Ne.symm hxt)
  have htD : t ∉ D := by
    simpa using h.chord_notMem hS hM.symm hD.reverse (by simpa using hDM)
      (by simpa only [trackEdges_reverse] using hED) (by simpa using hxD)
      hDodd hf hadj (Ne.symm hyt)
  -- let `p` and `q` be the neighbours of `z` on `M`. Without its edge at `z`, each part is even
  obtain ⟨p, A', hA', hA'even, hmemA, hEA'⟩ := exists_even_init hA hodd
  obtain ⟨q, D', hD', hD'even, hmemD, hED'⟩ := exists_even_init hD.reverse hDodd
  rw [trackEdges_reverse] at hED'
  have hpA := (hmemA p (List.mem_of_getLast? hA'.getLast?_eq))
  have hqD := (hmemD q (List.mem_of_getLast? hD'.getLast?_eq))
  rw [List.mem_reverse] at hqD
  have hpq : p ≠ q := fun h => hpA.2 (hAD p hpA.1 (h ▸ hqD.1))
  have hzpM : s(z, p) ∈ trackEdges M := hEA (hEA' ▸ Set.mem_insert _ _)
  have hzqM : s(z, q) ∈ trackEdges M := hED (hED' ▸ Set.mem_insert _ _)
  have hzp := hM.track.isTrackList.trackEdges_subset_edgeSet hzpM
  have hzq := hM.track.isTrackList.trackEdges_subset_edgeSet hzqM
  have hzpS := Set.disjoint_right.mp hM.disjoint hzpM
  have hzqS := Set.disjoint_right.mp hM.disjoint hzqM
  -- the vertex `z` has the neighbours `t`, `p` and `q`, so it is a branch-vertex
  have hb : z ∈ branchVertices H := mem_branchVertices_of_three_adj hadj hzp hzq
    (fun h => htA (h ▸ hpA.1)) (fun h => htD (h ▸ hqD.1)) hpq
  -- for `S = X`, the edges `zp` and `zq` are not in `X₁` and `X₂`. Otherwise `a, p, z, q, c`
  -- contradict the condition `no_alternating`
  have key : ∀ {X₁ X₂}, EvenClasses J H ι T X X₁ X₂ → S = X → s(z, p) ∈ X₁ → s(z, q) ∉ X₂ := by
    rintro X₁ X₂ h rfl h₁ h₂
    obtain rfl := h.eq_of_mem_classes hM hA' (fun w hw => hAM w (hmemA w hw).1)
      ((hEA' ▸ Set.subset_insert _ _).trans hEA) (fun hy => hyA (hmemA y hy).1) hA'even hz
      (fun hz => (hmemA z hz).2 rfl) (fun hq => hqD.2 (hAD q (hmemA q hq).1 hqD.1)) h₁ h₂
    obtain rfl := h.symm.eq_of_mem_classes hM.symm hD'
      (fun w hw => List.mem_reverse.mpr (hDM w (List.mem_reverse.mp (hmemD w hw).1)))
      (trackEdges_reverse M ▸ (hED' ▸ Set.subset_insert _ _).trans hED)
      (fun hx => hxD (List.mem_reverse.mp (hmemD _ hx).1)) hD'even (List.mem_reverse.mpr hz)
      (fun hz => (hmemD z hz).2 rfl)
      (fun hp => hpA.2 (hAD _ hpA.1 (List.mem_reverse.mp (hmemD _ hp).1))) h₂ h₁
    have := hM.first_notMem
    have := hM.last_notMem
    have := hM.ends_ne
    exact h.no_alternating a p z q c (by grind) hM.first (Sym2.eq_swap ▸ h₁) h₂ hM.last
  have hz₁ : s(z, p) ∈ H.incidenceSet z := ⟨hzp, Sym2.mem_mk_left _ _⟩
  have hz₂ : s(z, q) ∈ H.incidenceSet z := ⟨hzq, Sym2.mem_mk_left _ _⟩
  have hne : s(z, p) ≠ s(z, q) := hpq ∘ Sym2.congr_right.mp
  -- in all three cases, two edges at `z` outside `S` contradict a condition at the branch-vertex
  -- `z`
  rcases hS with rfl | rfl | rfl
  · rcases h.mem_of_notMem hb hz₁ hz₂ hne hzpS hzqS with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    exacts [key h rfl h₁ h₂, key h.symm rfl h₂ h₁]
  · exact hne (h.saturates₁ z hb ⟨hz₁, hzpS⟩ ⟨hz₂, hzqS⟩)
  · exact hne (h.saturates₂ z hb ⟨hz₁, hzpS⟩ ⟨hz₂, hzqS⟩)

/-- Let `P` and `Q` be two tracks from `v` with no other common vertex. Let `M` and `N` be the parts
of `P` and `Q` before their first edges in `X`. If `M` and `N` together have even length, then every
edge of `X` contains the end of `M` or the end of `N`. -/
private theorem mem_or_mem_of_arms (h : EvenClasses J H ι T X X₁ X₂) {M N P Q : List W}
    (hM : IsTrackFrom H M v x) (hN : IsTrackFrom H N v y) (hMP : ∀ z ∈ M, z ∈ P)
    (hNQ : ∀ z ∈ N, z ∈ Q) (hPQ : ∀ z ∈ P, z ∈ Q → z = v) (hMX : Disjoint X (trackEdges M))
    (hNX : Disjoint X (trackEdges N)) (hxa : s(x, a) ∈ X) (hyc : s(y, c) ∈ X) (haM : a ∉ M)
    (hcN : c ∉ N) (haP : a ∈ P) (hcQ : c ∈ Q) (hxv : x ≠ v)
    (heven : Even (pathLength M + pathLength N)) {f : Sym2 W} (hf : f ∈ X) : x ∈ f ∨ y ∈ f := by
  have hvM : v ∈ M := List.mem_of_head? hM.head?_eq
  have hvN : v ∈ N := List.mem_of_head? hN.head?_eq
  obtain ⟨q, hq, hlen, hE, hmem⟩ := hM.reverse.exists_join hN fun z hz hz' =>
    hPQ z (hMP z (List.mem_reverse.mp hz)) (hNQ z hz')
  simp only [List.mem_reverse] at hmem
  refine h.mem_or_mem (Or.inl rfl) (M := q) (a := a) (c := c) ⟨hq, ?_, ?_, ?_, Sym2.eq_swap ▸ hxa,
    hyc, fun ha => ?_, fun hc => ?_, ?_⟩ hf
  · rw [hlen]
    simpa [pathLength] using heven
  · rintro rfl
    exact hxv (hPQ x (hMP x (List.mem_of_getLast? hM.getLast?_eq))
      (hNQ x (List.mem_of_getLast? hN.getLast?_eq)))
  · rw [hE, trackEdges_reverse]
    exact Set.disjoint_union_right.mpr ⟨hMX, hNX⟩
  · rcases (hmem a).mp ha with ha | ha
    exacts [haM ha, haM (hPQ a haP (hNQ a ha) ▸ hvM)]
  · rcases (hmem c).mp hc with hc | hc
    exacts [hcN (hPQ c (hMP c hc) hcQ ▸ hvN), hcN hc]
  · rintro rfl
    exact haM (hPQ a haP hcQ ▸ hvM)

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Let three tracks from `v` have
no other common vertex, and let each of them have an edge in `X`. Then the first edge of one of the
first two tracks lies in `X`. Two of the parts before the first edges in `X` have lengths of the
same parity, so together they are an even gap. The first edge in `X` of the third track does not
contain an end of this gap. -/
theorem not_disjoint_arms (h : EvenClasses J H ι T X X₁ X₂) {P₁ P₂ P₃ : List W} {w₁ w₂ w₃ : W}
    (h₁ : IsTrackFrom H P₁ v w₁) (h₂ : IsTrackFrom H P₂ v w₂) (h₃ : IsTrackFrom H P₃ v w₃)
    (h₁₂ : ∀ z ∈ P₁, z ∈ P₂ → z = v) (h₁₃ : ∀ z ∈ P₁, z ∈ P₃ → z = v)
    (h₂₃ : ∀ z ∈ P₂, z ∈ P₃ → z = v) (hX₁ : ¬ Disjoint X (trackEdges P₁))
    (hX₂ : ¬ Disjoint X (trackEdges P₂)) (hX₃ : ¬ Disjoint X (trackEdges P₃)) {e₁ e₂ : Sym2 W}
    (he₁ : e₁ ∈ trackEdges P₁) (hv₁ : v ∈ e₁) (he₂ : e₂ ∈ trackEdges P₂) (hv₂ : v ∈ e₂)
    (heX : e₁ ∉ X) : e₂ ∈ X := by
  by_contra heX'
  obtain ⟨M₁, x₁, c₁, hM₁, hMX₁, hxc₁, hP₁, hc₁, hsub₁⟩ := h₁.exists_first_edge hX₁
  obtain ⟨M₂, x₂, c₂, hM₂, hMX₂, hxc₂, hP₂, hc₂, hsub₂⟩ := h₂.exists_first_edge hX₂
  obtain ⟨M₃, x₃, c₃, hM₃, hMX₃, hxc₃, hP₃, hc₃, hsub₃⟩ := h₃.exists_first_edge hX₃
  have hx₁ : x₁ ≠ v := by
    rintro rfl
    exact heX (h₁.edge_eq_of_first_mem hP₁ he₁ (Sym2.mem_mk_left _ _) hv₁ ▸ hxc₁)
  have hx₂ : x₂ ≠ v := by
    rintro rfl
    exact heX' (h₂.edge_eq_of_first_mem hP₂ he₂ (Sym2.mem_mk_left _ _) hv₂ ▸ hxc₂)
  have hends : ∀ {P : List W} {x c : W}, s(x, c) ∈ trackEdges P → ∀ z, z ∈ s(x, c) → z ∈ P :=
    fun h z hz => ends_mem_of_mem_trackEdges h hz
  have hc : ∀ {M : List W} {x c : W}, IsTrackFrom H M v x → c ∉ M → x ≠ v → v ∉ s(x, c) := by
    intro M x c hM hc hx hv
    rcases Sym2.mem_iff.mp hv with hv | rfl
    exacts [hx hv.symm, hc (List.mem_of_head? hM.head?_eq)]
  have ha : ∀ {P : List W} {x c : W}, s(x, c) ∈ trackEdges P → c ∈ P :=
    fun h => hends h _ (by simp)
  have hm₁ := hsub₁ x₁ (List.mem_of_getLast? hM₁.getLast?_eq)
  have hm₂ := hsub₂ x₂ (List.mem_of_getLast? hM₂.getLast?_eq)
  have hm₃ := hsub₃ x₃ (List.mem_of_getLast? hM₃.getLast?_eq)
  obtain he | he | he : Even (pathLength M₁ + pathLength M₂) ∨
      Even (pathLength M₁ + pathLength M₃) ∨ Even (pathLength M₂ + pathLength M₃) := by
    simp only [Nat.even_iff]
    omega
  · rcases h.mem_or_mem_of_arms hM₁ hM₂ hsub₁ hsub₂ h₁₂ hMX₁ hMX₂ hxc₁ hxc₂ hc₁ hc₂ (ha hP₁)
      (ha hP₂) hx₁ he hxc₃ with hx | hx
    exacts [hx₁ (h₁₃ _ hm₁ (hends hP₃ _ hx)), hx₂ (h₂₃ _ hm₂ (hends hP₃ _ hx))]
  · rcases h.mem_or_mem_of_arms hM₁ hM₃ hsub₁ hsub₃ h₁₃ hMX₁ hMX₃ hxc₁ hxc₃ hc₁ hc₃ (ha hP₁)
      (ha hP₃) hx₁ he hxc₂ with hx | hx
    exacts [hx₁ (h₁₂ _ hm₁ (hends hP₂ _ hx)), hc hM₂ hc₂ hx₂ (h₂₃ _ (hends hP₂ _ hx) hm₃ ▸ hx)]
  · rcases h.mem_or_mem_of_arms hM₂ hM₃ hsub₂ hsub₃ h₂₃ hMX₂ hMX₃ hxc₂ hxc₃ hc₂ hc₃ (ha hP₂)
      (ha hP₃) hx₂ he hxc₁ with hx | hx
    exacts [hx₂ (h₁₂ _ (hends hP₁ _ hx) hm₂), hc hM₁ hc₁ hx₁ (h₁₃ _ (hends hP₁ _ hx) hm₃ ▸ hx)]

end EvenClasses

end PaperLib.PerfectGraph
