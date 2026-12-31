/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Nonlocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Link
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.NewPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.PathParity
import Mathlib.Tactic.TypeStar

/-!
# Local attachments

In a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew partition, take a
maximal hyperprism and a connected set `F` that avoids it. This file shows that `F` is local: its
attachments are contained in one strip, or in `A`, or in `B`.

Suppose this fails, and let `F` be a minimal connected set that is not local. All its attachments
are in `A` or in `B`. By minimality `F` consists of the vertices of a path `f`, and if `a ∈ A` and
`b ∈ B` are attachments in different strips, then `a` sees only one end of `f`, and `b` sees only
the other end.

If all attachments in `A` are in one strip, then `f` together with one of these attachments can be
added to that strip. The same holds for `B`. In the remaining case `f` is a link.

## Main results

* `HyperprismSetup.not_isNonlocal`: no connected set outside the hyperprism is nonlocal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B F : Set V} {f p : List V}
  {s t u v x y : V} {i j k : Fin 3}

/-- The path `f` from `s` to `t` avoids the strips, its attachments are in `A` and `B`, and two
attachments `a ∈ A` and `b ∈ B` in different strips see different ends of `f` and nothing else. -/
private structure IsConnector (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) (f : List V)
    (s t : V) : Prop where
  /-- The list `f` is a path from `s` to `t`. -/
  isPathFrom : IsPathFrom G f s t
  /-- The path avoids the strips. -/
  notMem : ∀ z ∈ f, ∀ i, z ∉ S i
  /-- The attachments of the path are in `A` or `B`. -/
  mem_union : ∀ z ∈ f, ∀ i, ∀ w ∈ S i, G.Adj z w → w ∈ A ∪ B
  /-- Two attachments in `A` and `B` in different strips see different ends of the path. -/
  seesOnly : ∀ ⦃i j⦄, i ≠ j → ∀ a ∈ S i, a ∈ A → ∀ b ∈ S j, b ∈ B → (∃ z ∈ f, G.Adj z a) →
    (∃ z ∈ f, G.Adj z b) →
    (SeesOnly G f s a ∧ SeesOnly G f t b) ∨ (SeesOnly G f t a ∧ SeesOnly G f s b)

/-- The vertex `u` of the set `A` lies in the strip `S i`, and `s` is its only neighbour on `f`. -/
private structure AttachesAt (G : SimpleGraph V) (S : Fin 3 → Set V) (A : Set V) (f : List V)
    (i : Fin 3) (u s : V) : Prop where
  /-- The vertex lies in the strip. -/
  mem : u ∈ S i
  /-- The vertex lies in the set `A`. -/
  mem_end : u ∈ A
  /-- The vertex has exactly one neighbour on the path. -/
  seesOnly : SeesOnly G f s u

/-- Reversing the path does not change its attachments. -/
private theorem AttachesAt.reverse (hu : AttachesAt G S A f i u s) :
    AttachesAt G S A f.reverse i u s :=
  ⟨hu.mem, hu.mem_end, hu.seesOnly.reverse⟩

namespace IsConnector

/-- The sets `A` and `B` can be exchanged. -/
private theorem swap (hf : IsConnector G S A B f s t) : IsConnector G S B A f s t where
  isPathFrom := hf.isPathFrom
  notMem := hf.notMem
  mem_union z hz i w hw hzw := (hf.mem_union z hz i w hw hzw).symm
  seesOnly _ _ hij a ha haB b hb hbA hfa hfb := (hf.seesOnly hij.symm b hb hbA a ha haB hfb hfa
    ).symm.imp And.symm And.symm

/-- The path can be reversed. -/
private theorem reverse (hf : IsConnector G S A B f s t) : IsConnector G S A B f.reverse t s where
  isPathFrom := hf.isPathFrom.reverse
  notMem z hz := hf.notMem z (List.mem_reverse.mp hz)
  mem_union z hz := hf.mem_union z (List.mem_reverse.mp hz)
  seesOnly _ _ hij a ha haA b hb hbB hfa hfb := by
    simp only [List.mem_reverse] at hfa hfb
    exact (hf.seesOnly hij a ha haA b hb hbB hfa hfb).symm.imp
      (And.imp SeesOnly.reverse SeesOnly.reverse) (And.imp SeesOnly.reverse SeesOnly.reverse)

/-- A vertex that sees only `s` is adjacent to `s`. -/
private theorem adj_left (hf : IsConnector G S A B f s t) (h : SeesOnly G f s u) : G.Adj s u :=
  ((h.adj_iff s hf.isPathFrom.ends_mem.1).mpr rfl).symm

/-- If a vertex sees only `s` and only `t`, then `s = t`. -/
private theorem eq_of_seesOnly (hf : IsConnector G S A B f s t) (h : SeesOnly G f s u)
    (h' : SeesOnly G f t u) : s = t :=
  (h'.adj_iff s hf.isPathFrom.ends_mem.1).mp (hf.adj_left h).symm

/-- If a vertex `u ∈ A` of the strip `S i` sees only `s`, then every attachment in `B` in another
strip sees only `t`. -/
private theorem seesOnly_right (hf : IsConnector G S A B f s t) (hij : i ≠ j)
    (hu : AttachesAt G S A f i u s) (hv : v ∈ S j) (hvB : v ∈ B) (hfv : ∃ z ∈ f, G.Adj z v) :
    SeesOnly G f t v := by
  have hs := hf.isPathFrom.ends_mem.1
  rcases hf.seesOnly hij u hu.mem hu.mem_end v hv hvB ⟨s, hs, hf.adj_left hu.seesOnly⟩ hfv
    with h | h
  exacts [h.2, hf.eq_of_seesOnly hu.seesOnly h.1 ▸ h.2]

/-! ### Attachments in `A` in one strip -/

/-- Let all attachments in `A` be in the strip `S i`. Then `t` sees the last vertex of every rung in
another strip `S k`, if it sees a vertex of `B` in the third strip. -/
private theorem adj_of_attachments (hf : IsConnector G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hu : AttachesAt G S A f i u s)
    (hi : ∀ k, ∀ a ∈ S k, a ∈ A → (∃ z ∈ f, G.Adj z a) → k = i) (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) (hv : v ∈ S j) (hvB : v ∈ B) (htv : G.Adj t v) (hp : IsRung G (S k) A B p x y) :
    G.Adj t y := by
  obtain ⟨hs, ht⟩ := hf.isPathFrom.ends_mem
  have hvt := hf.seesOnly_right hji.symm hu hv hvB ⟨t, ht, htv⟩
  -- edges between the path and a rung of another strip than `S i`
  have hmeets : ∀ {l q x y}, IsRung G (S l) A B q x y → l ≠ i →
      MeetsRungAtEnds G f s t q x y := fun {l q x y} hq hl => by
    refine ⟨hf.isPathFrom, fun z hz hzq => hf.notMem z hz l (hq.subset hzq),
      fun z hz w hw hzw => ?_⟩
    have hwS := hq.subset hw
    rcases hf.mem_union z hz _ w hwS hzw with hwA | hwB
    · exact absurd (hi _ w hwS hwA ⟨z, hz, hzw⟩) hl
    · exact Or.inr ⟨((hf.seesOnly_right hl.symm hu hwS hwB ⟨z, hz, hzw⟩).adj_iff z hz).mp hzw.symm,
        (hq.mem_b_iff hw).mp hwB⟩
  have hsx : ∀ {l q x y}, IsRung G (S l) A B q x y → l ≠ i → ¬ G.Adj s x := fun hq hl hsx =>
    hl (hi _ _ hq.left_mem hq.a_mem ⟨s, hs, hsx⟩)
  by_contra hty
  obtain ⟨q, x', hq⟩ := h.exists_rung_of_mem_b hv hvB
  have h1 := h.odd_length_iff hG hp (hmeets hp hki)
    (Or.inr ⟨i, hki.symm, u, hu.mem, hu.mem_end, hu.seesOnly⟩)
    (Or.inr ⟨j, hjk, v, hv, hvB, hvt⟩)
  have h2 := h.odd_length_iff hG hq (hmeets hq hji)
    (Or.inr ⟨i, hji.symm, u, hu.mem, hu.mem_end, hu.seesOnly⟩) (Or.inl htv)
  have := hsx hp hki
  have := hsx hq hji
  tauto

/-- If all attachments in `A` are in one strip and there is an attachment in `B` in another strip,
then the hyperprism is not maximal. -/
private theorem false_of_attachments [Finite V] (hf : IsConnector G S A B f s t)
    (h : IsMaximalHyperprism G S A B) (hG : IsBerge G) (hu : AttachesAt G S A f i u s)
    (hi : ∀ k, ∀ a ∈ S k, a ∈ A → (∃ z ∈ f, G.Adj z a) → k = i) (hij : i ≠ j)
    (hv : AttachesAt G S B f j v t) : False := by
  obtain ⟨hs, ht⟩ := hf.isPathFrom.ends_mem
  have huf := hu.seesOnly.notMem
  have hvt' : G.Adj t v := ((hv.seesOnly.adj_iff t ht).mpr rfl).symm
  have hty : ∀ {k p x y}, IsRung G (S k) A B p x y → k ≠ i → G.Adj t y := by
    intro k p x y hp hk
    obtain ⟨n, hni, hnj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    obtain ⟨R, a, b, hR⟩ := h.exists_rungs
    have hn := hf.adj_of_attachments h.toIsHyperprism hG hu hi hij.symm hni hnj.symm hv.mem
      hv.mem_end hvt' (hR n)
    by_cases hkj : j = k
    · subst hkj
      exact hf.adj_of_attachments h.toIsHyperprism hG hu hi hni hk hnj (hR n).right_mem
        (hR n).b_mem hn hp
    · exact hf.adj_of_attachments h.toIsHyperprism hG hu hi hij.symm hk hkj hv.mem hv.mem_end
        hvt' hp
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  refine h.false_of_path (row := fun k _ => k) (r := i)
    (hf.isPathFrom.cons_of_seesOnly hu.seesOnly) (fun he => huf (he ▸ ht))
    ⟨s, List.mem_cons_of_mem _ hs, hf.notMem s hs⟩ (fun k _ => ⟨k, R k, a k, b k, hR k, rfl⟩)
    (fun _ _ _ _ _ _ _ _ _ hne => absurd rfl hne) fun k p x y hp hk z hz w hw => ?_
  have huB := Set.disjoint_left.mp h.disjoint_ends hu.mem_end
  rcases List.mem_cons.mp hz with rfl | hz
  · rw [h.adj_iff (Ne.symm hk) z hu.mem w (hp.subset hw), hp.mem_a_iff hw]
    have hzt : z ≠ t := fun he => huf (he ▸ ht)
    simp [hu.mem_end, huB, hzt]
  · have hzu : z ≠ u := fun he => huf (he ▸ hz)
    refine ⟨fun hzw => Or.inr ?_, ?_⟩
    · have hwB := (hf.mem_union z hz k w (hp.subset hw) hzw).resolve_left fun hwA =>
        hk (hi k w (hp.subset hw) hwA ⟨z, hz, hzw⟩)
      exact ⟨((hf.seesOnly_right (Ne.symm hk) hu (hp.subset hw) hwB ⟨z, hz, hzw⟩).adj_iff z
        hz).mp hzw.symm, (hp.mem_b_iff hw).mp hwB⟩
    · rintro (⟨he, -⟩ | ⟨rfl, rfl⟩)
      exacts [absurd he hzu, hty hp hk]

/-! ### Attachments in two strips -/

/-- Let `u ∈ A` and `b ∈ B` in the strip `S i` see only `s`, and let `a ∈ A` and `v ∈ B` in the
strip `S j` see only `t`. Then `s = t`. Otherwise no vertex of the third strip has a neighbour on
the path, and its rungs show that the path has an odd number of vertices. But the path forms a hole
with `u` and `a`. -/
private theorem eq_of_crossed (hf : IsConnector G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hij : i ≠ j) (hu : AttachesAt G S A f i u s) {b : V}
    (hb : AttachesAt G S B f i b s) {a : V} (ha : AttachesAt G S A f j a t)
    (hv : AttachesAt G S B f j v t) : s = t := by
  by_contra hst
  obtain ⟨n, hni, hnj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨R, a', b', hR⟩ := h.exists_rungs
  have key : ∀ z ∈ f, ∀ w ∈ S n, ¬ G.Adj z w := by
    intro z hz w hw hzw
    have hfw : ∃ z ∈ f, G.Adj z w := ⟨z, hz, hzw⟩
    rcases hf.mem_union z hz n w hw hzw with hwA | hwB
    · have h1 := hf.reverse.swap.seesOnly_right hnj.symm hv.reverse hw hwA
        (by simpa using hfw)
      have h2 := hf.swap.seesOnly_right hni.symm hb hw hwA hfw
      exact hst (hf.eq_of_seesOnly (by simpa using h1.reverse) h2)
    · have h1 := hf.seesOnly_right hni.symm hu hw hwB hfw
      have h2 := hf.reverse.seesOnly_right hnj.symm ha.reverse hw hwB (by simpa using hfw)
      exact hst (hf.eq_of_seesOnly (by simpa using h2.reverse) h1)
  obtain ⟨hs, ht⟩ := hf.isPathFrom.ends_mem
  have hodd := (h.odd_length_iff hG (hR n)
    ⟨hf.isPathFrom, fun z hz hzp => hf.notMem z hz n ((hR n).subset hzp),
      fun z hz w hw hzw => absurd hzw (key z hz w ((hR n).subset hw))⟩
    (Or.inr ⟨i, hni.symm, u, hu.mem, hu.mem_end, hu.seesOnly⟩)
    (Or.inr ⟨j, hnj.symm, v, hv.mem, hv.mem_end, hv.seesOnly⟩)).mpr
    (iff_of_false (key s hs _ (hR n).left_mem) (key t ht _ (hR n).right_mem))
  have hua : G.Adj u a := (h.adj_iff hij u hu.mem a ha.mem).mpr (Or.inl ⟨hu.mem_end, ha.mem_end⟩)
  have heven := even_length_add_of_ends_joined hG hf.isPathFrom (isPathFrom_pair hua)
    (fun z hz hzp => (List.mem_pair.mp hzp).elim (fun he => hu.seesOnly.notMem (he ▸ hz))
      fun he => ha.seesOnly.notMem (he ▸ hz))
    (fun z hz w hw => ?_) (by simpa using hf.isPathFrom.two_le_length_of_ends_ne hst)
  · exact Nat.not_even_iff_odd.mpr hodd ((Nat.even_add.mp heven).mpr even_two)
  · rcases List.mem_pair.mp hw with rfl | rfl
    · rw [G.adj_comm, hu.seesOnly.adj_iff z hz]
      simp [hua.ne]
    · rw [G.adj_comm, ha.seesOnly.adj_iff z hz]
      simp [hua.ne']

/-- Let `u ∈ A` in `S i` see only `s`, let `v ∈ B` in `S j` see only `t`, where `i ≠ j`, and let
there be an attachment in `B` outside `S j`. Then every attachment in `A` sees only `s`. -/
private theorem seesOnly_left (hf : IsConnector G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hij : i ≠ j) (hu : AttachesAt G S A f i u s) (hv : AttachesAt G S B f j v t)
    (hB : ∃ l ≠ j, ∃ b ∈ S l, b ∈ B ∧ ∃ z ∈ f, G.Adj z b) {a : V} (ha : a ∈ S k) (haA : a ∈ A)
    (hfa : ∃ z ∈ f, G.Adj z a) : SeesOnly G f s a := by
  by_cases hkj : k = j
  · subst hkj
    obtain ⟨l, hl, b, hb, hbB, hfb⟩ := hB
    rcases hf.seesOnly hl.symm a ha haA b hb hbB hfa hfb with hc | ⟨hat, hbs⟩
    · exact hc.1
    · have hst : s = t := by
        by_cases hli : l = i
        · subst hli
          exact hf.eq_of_crossed h hG hij hu ⟨hb, hbB, hbs⟩ ⟨ha, haA, hat⟩ hv
        · exact hf.eq_of_seesOnly hbs (hf.seesOnly_right (Ne.symm hli) hu hb hbB hfb)
      exact hst ▸ hat
  · have := hf.reverse.swap.seesOnly_right (Ne.symm hkj) hv.reverse ha haA
      (by simpa using hfa)
    simpa using this.reverse

/-- A maximal hyperprism has no connector with attachments `u ∈ A` and `v ∈ B` in different strips.
-/
private theorem false_of_isConnector [Finite V] (hf : IsConnector G S A B f s t)
    (h : HyperprismSetup G S A B) (hij : i ≠ j) (hu : AttachesAt G S A f i u s)
    (hv : AttachesAt G S B f j v t) : False := by
  have hG := h.isBerge
  obtain ⟨hs, ht⟩ := hf.isPathFrom.ends_mem
  have hr := hf.reverse.swap
  by_cases hA : ∀ k, ∀ a ∈ S k, a ∈ A → (∃ z ∈ f, G.Adj z a) → k = i
  · exact hf.false_of_attachments h.toIsMaximalHyperprism hG hu hA hij hv
  by_cases hB : ∀ k, ∀ b ∈ S k, b ∈ B → (∃ z ∈ f, G.Adj z b) → k = j
  · exact hr.false_of_attachments h.toIsMaximalHyperprism.swap hG hv.reverse (by simpa using hB)
      hij.symm hu.reverse
  push Not at hA hB
  obtain ⟨k, a, ha, haA, hfa, hk⟩ := hA
  obtain ⟨l, b, hb, hbB, hfb, hl⟩ := hB
  have hall : ∀ {n a}, a ∈ S n → a ∈ A → (∃ z ∈ f, G.Adj z a) → SeesOnly G f s a :=
    hf.seesOnly_left h.toIsHyperprism hG hij hu hv ⟨l, hl, b, hb, hbB, hfb⟩
  have hbll : ∀ {n b}, b ∈ S n → b ∈ B → (∃ z ∈ f, G.Adj z b) → SeesOnly G f t b := by
    intro n b hb hbB hfb
    have := hr.seesOnly_left h.toIsHyperprism.swap hG hij.symm hv.reverse hu.reverse
      ⟨k, hk, a, ha, haA, by simpa using hfa⟩ hb hbB (by simpa using hfb)
    simpa using this.reverse
  -- so the path is a link
  refine h.not_isHyperprismLink (f := f) (s := s) (t := t)
    ⟨hf.isPathFrom, hf.notMem, fun z hz n w hw hzw => ?_, fun n => ?_, fun n => ?_⟩
  · refine (hf.mem_union z hz n w hw hzw).imp (fun hwA => ⟨?_, hwA⟩) fun hwB => ⟨?_, hwB⟩
    exacts [((hall hw hwA ⟨z, hz, hzw⟩).adj_iff z hz).mp hzw.symm,
      ((hbll hw hwB ⟨z, hz, hzw⟩).adj_iff z hz).mp hzw.symm]
  · by_cases hn : i = n
    exacts [⟨k, hn ▸ hk, a, ha, haA, hf.adj_left (hall ha haA hfa)⟩,
      ⟨i, hn, u, hu.mem, hu.mem_end, hf.adj_left hu.seesOnly⟩]
  · by_cases hn : j = n
    exacts [⟨l, hn ▸ hl, b, hb, hbB, (((hbll hb hbB hfb).adj_iff t ht).mpr rfl).symm⟩,
      ⟨j, hn, v, hv.mem, hv.mem_end, ((hv.seesOnly.adj_iff t ht).mpr rfl).symm⟩]

end IsConnector

/-! ### Minimal nonlocal sets -/

/-- Let `F` be a minimal connected nonlocal set with all attachments in `A` or `B`. Then a path that
covers `F` is a connector. -/
private theorem isConnector_of_subset (h : IsHyperprism G S A B) (hF : IsMinimalNonlocal G S F)
    (hAB : ∀ i, ∀ w ∈ S i, (∃ z ∈ F, G.Adj z w) → w ∈ A ∪ B) (hf : IsPathFrom G f s t)
    (hfF : ∀ z ∈ f, z ∈ F) : IsConnector G S A B f s t := by
  obtain ⟨hs, ht⟩ := hf.ends_mem
  refine ⟨hf, fun z hz => hF.notMem (hfF z hz),
    fun z hz i w hw hzw => hAB i w hw ⟨z, hfF z hz, hzw⟩,
    fun i j hij a ha haA b hb hbB hfa hfb => ?_⟩
  have hab : ¬ G.Adj a b := fun hab => ((h.adj_iff hij a ha b hb).mp hab).elim
    (fun hc => Set.disjoint_left.mp h.disjoint_ends hc.2 hbB)
    fun hc => Set.disjoint_left.mp h.disjoint_ends haA hc.1
  have haf : a ∉ f := fun hc => hF.notMem (hfF a hc) i ha
  have hbf : b ∉ f := fun hc => hF.notMem (hfF b hc) j hb
  -- if both see the path without one of its vertices, then `F` is not minimal
  have hmin : ∀ c ∈ f, ConnectedSet G ({z | z ∈ f} \ {c}) →
      SeesOnly G f c a ∨ SeesOnly G f c b := by
    intro c hc hconn
    by_contra! ⟨ha', hb'⟩
    have hsee : ∀ {w}, w ∉ f → (∃ z ∈ f, G.Adj z w) → ¬ SeesOnly G f c w →
        ∃ z ∈ {z | z ∈ f} \ {c}, G.Adj z w := by
      rintro w hwf ⟨z, hz, hzw⟩ hw
      by_contra! hno
      have hzc : ∀ z ∈ f, G.Adj w z → z = c := fun z hz hwz => by
        by_contra hne
        exact hno z ⟨hz, hne⟩ hwz.symm
      exact hw ⟨hwf, fun z' hz' => ⟨hzc z' hz', fun he => he ▸ hzc z hz hzw.symm ▸ hzw.symm⟩⟩
    exact (hF.subset (F' := {z | z ∈ f} \ {c}) (fun z hz => hfF z hz.1) hconn
      ⟨i, j, hij, a, ha, b, hb, hab, hsee haf hfa ha', hsee hbf hfb hb'⟩ (hfF c hc)).2 rfl
  have h1 := hmin s hs hf.connectedSet_sdiff_first
  have h2 := hmin t ht hf.connectedSet_sdiff_last
  by_cases hst : s = t
  · -- a path from `s` to `s` has only one vertex
    subst hst
    have hone : ∀ z ∈ f, z = s := fun z hz => by simpa [hf.eq_singleton_of_self] using hz
    have hsee : ∀ {w}, w ∉ f → (∃ z ∈ f, G.Adj z w) → SeesOnly G f s w := by
      rintro w hwf ⟨z, hz, hzw⟩
      refine ⟨hwf, fun z' hz' => ?_⟩
      rw [hone z' hz', ← hone z hz]
      exact iff_of_true hzw.symm rfl
    exact Or.inl ⟨hsee haf hfa, hsee hbf hfb⟩
  · have hne : ∀ w, ¬ (SeesOnly G f s w ∧ SeesOnly G f t w) := fun w hw =>
      hst ((hw.2.adj_iff s hs).mp ((hw.1.adj_iff s hs).mpr rfl))
    have := hne a
    have := hne b
    tauto

/-- In a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew partition, let
`F` be a connected set that avoids a maximal hyperprism. Then `F` is not nonlocal. -/
theorem HyperprismSetup.not_isNonlocal [Finite V] (h : HyperprismSetup G S A B)
    (hF : ConnectedSet G F) (hFS : ∀ z ∈ F, ∀ i, z ∉ S i) : ¬ IsNonlocal G S F := by
  intro hn
  obtain ⟨F, hF⟩ := hn.exists_isMinimalNonlocal hF hFS
  have hAB : ∀ i, ∀ w ∈ S i, (∃ z ∈ F, G.Adj z w) → w ∈ A ∪ B := fun i w hw hfw =>
    h.mem_union_of_adj hF hw hfw
  -- two attachments in different strips, one in `A` and one in `B`
  obtain ⟨i, j, hij, u, hu, huA, v, hv, hvB, hfu, hfv⟩ : ∃ i j, i ≠ j ∧ ∃ u ∈ S i, u ∈ A ∧
      ∃ v ∈ S j, v ∈ B ∧ (∃ z ∈ F, G.Adj z u) ∧ ∃ z ∈ F, G.Adj z v := by
    obtain ⟨i, j, hij, u, hu, v, hv, huv, hfu, hfv⟩ := hF.isNonlocal
    rw [h.adj_iff hij u hu v hv] at huv
    rcases hAB i u hu hfu with huA | huB <;> rcases hAB j v hv hfv with hvA | hvB
    exacts [absurd (Or.inl ⟨huA, hvA⟩) huv, ⟨i, j, hij, u, hu, huA, v, hv, hvB, hfu, hfv⟩,
      ⟨j, i, hij.symm, v, hv, hvA, u, hu, huB, hfv, hfu⟩, absurd (Or.inr ⟨huB, hvB⟩) huv]
  obtain ⟨s, hs, hsu⟩ := hfu
  obtain ⟨t, ht, htv⟩ := hfv
  obtain ⟨f, hf, hfF⟩ := hF.connectedSet.exists_isPathFrom hs ht
  obtain ⟨hs', ht'⟩ := hf.ends_mem
  have hc := isConnector_of_subset h.toIsHyperprism hF hAB hf hfF
  rcases hc.seesOnly hij u hu huA v hv hvB ⟨s, hs', hsu⟩ ⟨t, ht', htv⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hc.false_of_isConnector h hij ⟨hu, huA, h1⟩ ⟨hv, hvB, h2⟩
  · exact hc.reverse.false_of_isConnector h hij ⟨hu, huA, h1.reverse⟩ ⟨hv, hvB, h2.reverse⟩

end PaperLib.PerfectGraph
