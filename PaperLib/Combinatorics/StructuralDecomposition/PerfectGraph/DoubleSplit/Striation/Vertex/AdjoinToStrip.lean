/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import Mathlib.Tactic.TypeStar

/-!
# Adding a vertex to an end of a strip

Let `f` be a vertex off a strip `(A, C, B)` with a neighbour, other than the end `a ∈ A`, on a rung
from `a`. This file shows that `(A ∪ {f}, C, B)` is again a strip. If `f` has the same neighbours as
a vertex of `A` on an antistrip, then the new strip is parallel or co-parallel to that antistrip
whenever the old one is. The same holds at the other end. Finally, if a strip of a striation in a
Berge graph is replaced by a larger strip with the same relations to all antistrips, then the rungs
of the new strip are odd. A new rung lies in a twist with a rung of another strip and two antirungs,
so it is a path of a knot, and the paths of a knot in a Berge graph are odd.

## Main results

* `isStrip_adjoin_left`: the enlarged triple is a strip
* `odd_rungs_of_replacement`: the new rungs are odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Two `IsPathFrom` witnesses for the same list have the same endpoints. -/
private theorem end_eq_of_same_path {G : SimpleGraph V} {p : List V} {a b c d : V}
    (h : IsPathFrom G p a b) (h' : IsPathFrom G p c d) : a = c ∧ b = d := by
  constructor
  · exact Option.some.inj (h.2.1.symm.trans h'.2.1)
  · exact Option.some.inj (h.2.2.symm.trans h'.2.2)

omit [Fintype V] [DecidableEq V] in
/-- In a duplicate-free list with head `u`, membership in the tail means membership and `≠ u`. -/
private theorem mem_tail_iff_of_nodup {l : List V} (hnd : l.Nodup) {x u : V}
    (hh : l.head? = some u) : x ∈ l.tail ↔ (x ∈ l ∧ x ≠ u) := by
  cases l with
  | nil => simp at hh
  | cons c t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst c
      rw [List.nodup_cons] at hnd
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun h => hnd.1 (h ▸ hx)⟩
      · rintro ⟨hx | hx, hne⟩
        · exact absurd hx hne
        · exact hx

omit [Fintype V] [DecidableEq V] in
/-- An old rung remains a rung after a new vertex is added to its first end class. -/
private theorem old_rung_left {G : SimpleGraph V} {A C B : Set V} {f : V} {p : List V}
    (hf : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V))
    (hp : IsSRung G (A, C, B) p) : IsSRung G (A ∪ {f}, C, B) p := by
  obtain ⟨a, b, hpath, ha, hb, htail, hdrop, hint⟩ := hp
  refine ⟨a, b, hpath, Or.inl ha, hb, ?_, hdrop, hint⟩
  intro z hz hznew
  rcases hznew with hzA | rfl
  · exact htail z hz hzA
  · exact hf (mem_stripVertices_of_isSRung
      ⟨a, b, hpath, ha, hb, htail, hdrop, hint⟩ (List.mem_of_mem_tail hz))

omit [DecidableEq V] [Fintype V] in
/-- A neighbour of `f` away from the first end of a rung gives a new rung beginning at `f`.
The last neighbour is used so that the resulting suffix is induced after `f` is prepended. -/
private theorem new_rung_left [Finite V] {G : SimpleGraph V} {A C B : Set V} {f a b : V}
    {p : List V}
    (hf : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V))
    (hp : IsSRung G (A, C, B) p) (hpab : IsPathFrom G p a b)
    (hnear : ∃ z ∈ ({z : V | z ∈ p} \ {a} : Set V), G.Adj f z) :
    ∃ q : List V, IsSRung G (A ∪ {f}, C, B) q ∧ f ∈ q := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a', b', hpath, haA, hbB, htail, hdrop, hint⟩ := hp
  have hend := end_eq_of_same_path hpath hpab
  rw [hend.1] at haA
  rw [hend.2] at hbB
  obtain ⟨z, ⟨hzP, hza⟩, hfz⟩ := hnear
  obtain ⟨k, hk, hq, hfhead, hsub, hunique, haiff, hmax⟩ :=
    exists_last_attachment hpab ⟨z, hzP, hfz⟩
  have hpos : 0 < p.length := path_length_pos hpab.1
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := id hpab
  obtain ⟨t, ht, htz⟩ := List.getElem_of_mem hzP
  have ht0 : t ≠ 0 := by
    intro htzero
    subst t
    have hzero : p[0]'ht = a := getElem_zero_of_head? hpab.2.1 ht
    exact hza (htz.symm.trans hzero)
  have htk : t ≤ k := by
    apply hmax t ht
    rwa [htz]
  have hkpos : 0 < k := by omega
  have hka : p[k]'hk ≠ a := by
    intro hka
    have hzero : p[0]'hpos = a := getElem_zero_of_head? hpab.2.1 hpos
    have : k = 0 := hnd.getElem_inj_iff.mp (hka.trans hzero.symm)
    omega
  have hfnq : f ∉ p.drop k := by
    intro hmem
    exact hf (mem_stripVertices_of_isSRung
      ⟨a, b, hpab, haA, hbB, htail, hdrop, hint⟩ (hsub f hmem))
  have hnewpath : IsPathFrom G (f :: p.drop k) f b :=
    isPathFrom_cons hq hfhead hfnq
      (fun y hy hyhead hadj => hyhead (hunique y hy hadj))
  refine ⟨f :: p.drop k, ?_, by simp⟩
  refine ⟨f, b, hnewpath, Or.inr rfl, hbB, ?_, ?_, ?_⟩
  · intro y hy hyA
    simp only [List.tail_cons] at hy
    rcases hyA with hyA | rfl
    · have hyna : y ≠ a := fun hya => hka (haiff.mp (hya ▸ hy))
      exact htail y ((mem_tail_iff_of_nodup hnd hpab.2.1).mpr ⟨hsub y hy, hyna⟩) hyA
    · exact hfnq hy
  · intro y hy hyB
    obtain ⟨⟨hnewne, hnewnd, -⟩, -, hnewlt⟩ := hnewpath
    have hyall : y ∈ f :: p.drop k := List.mem_of_mem_dropLast hy
    have hnewlast : (f :: p.drop k).getLast hnewne = b := by
      have hh := List.getLast?_eq_some_getLast (l := f :: p.drop k) hnewne
      rw [hnewlt] at hh
      exact Option.some.inj hh.symm
    have hyb : y ≠ b := by
      have hh := (mem_dropLast_iff hnewnd hnewne).mp hy |>.2
      rwa [hnewlast] at hh
    simp only [List.mem_cons] at hyall
    rcases hyall with hyf | hyq
    · apply hf
      dsimp only [stripVertices]
      rw [← hyf]
      exact Or.inl (Or.inr hyB)
    · have hynlast : y ≠ p.getLast (path_ne_nil hpab.1) := by
        have hlast : p.getLast (path_ne_nil hpab.1) = b := by
          have hh := List.getLast?_eq_some_getLast (l := p) (path_ne_nil hpab.1)
          exact Option.some.inj (hh.symm.trans hpab.2.2)
        simpa only [hlast] using hyb
      exact hdrop y ((mem_dropLast_iff hnd (path_ne_nil hpab.1)).mpr
        ⟨hsub y hyq, hynlast⟩) hyB
  · intro y hy
    have hyq : y ∈ (p.drop k).dropLast := hy
    obtain ⟨⟨hqne, hqnd, -⟩, -, hqlt⟩ := hq
    have hyall : y ∈ p.drop k := List.mem_of_mem_dropLast hyq
    have hynb : y ≠ b := by
      have hlast : (p.drop k).getLast hqne = b := by
        have hh := List.getLast?_eq_some_getLast (l := p.drop k) hqne
        rw [hqlt] at hh
        exact Option.some.inj hh.symm
      have := (mem_dropLast_iff hqnd hqne).mp hyq |>.2
      rwa [hlast] at this
    apply hint y
    exact (mem_interior_iff_of_pathFrom hpab).mpr
      ⟨hsub y hyall, fun hya => hka (haiff.mp (hya ▸ hyall)), hynb⟩

omit [DecidableEq V] [Fintype V] in
/-- Adding `f` to the first end class preserves the strip axioms when `f` has a neighbour away
from that end on one old rung. -/
theorem isStrip_adjoin_left [Finite V] {G : SimpleGraph V} {A C B : Set V} {f a b : V} {p : List V}
    (hS : IsStrip G (A, C, B))
    (hf : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V))
    (hp : IsSRung G (A, C, B) p) (hpab : IsPathFrom G p a b)
    (hnear : ∃ z ∈ ({z : V | z ∈ p} \ {a} : Set V), G.Adj f z) :
    IsStrip G (A ∪ {f}, C, B) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAB, hAC, hBC, hA, hB, hcover⟩ := hS
  obtain ⟨q, hq, hfq⟩ := new_rung_left hf hp hpab hnear
  have hfA : f ∉ A := fun h => hf (Or.inl (Or.inl h))
  have hfB : f ∉ B := fun h => hf (Or.inl (Or.inr h))
  have hfC : f ∉ C := fun h => hf (Or.inr h)
  refine ⟨Set.disjoint_union_left.mpr ⟨hAB, Set.disjoint_singleton_left.mpr hfB⟩,
    Set.disjoint_union_left.mpr ⟨hAC, Set.disjoint_singleton_left.mpr hfC⟩,
    hBC, hA.mono Set.subset_union_left, hB, ?_⟩
  intro z hz
  by_cases hzf : z = f
  · subst z
    exact ⟨q, hq, hfq⟩
  · have hzold : z ∈ A ∪ B ∪ C := by
      rcases hz with ((hzA | rfl) | hzB) | hzC
      · exact Or.inl (Or.inl hzA)
      · exact absurd rfl hzf
      · exact Or.inl (Or.inr hzB)
      · exact Or.inr hzC
    obtain ⟨r, hr, hzr⟩ := hcover z hzold
    exact ⟨r, old_rung_left hf hr, hzr⟩

omit [Fintype V] [DecidableEq V] in
/-- If `f` copies a vertex of the first end class on `V(T)`, adding `f` preserves parallelity. -/
theorem parallel_adjoin_left {G : SimpleGraph V} {A C B : Set V}
    {T : Set V × Set V × Set V} {f a : V} (ha : a ∈ A)
    (hcopy : ∀ z ∈ stripVertices T, G.Adj f z ↔ G.Adj a z)
    (h : ParallelStripAntistrip G (A, C, B) T) :
    ParallelStripAntistrip G (A ∪ {f}, C, B) T := by
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨⟨hAX, hBY⟩, hXBC, hYAC⟩ := h
  refine ⟨⟨?_, hBY⟩, hXBC, ?_⟩
  · intro v hv z hz
    rcases hv with hv | rfl
    · exact hAX hv hz
    · exact (hcopy z (by dsimp only [stripVertices]; rcases hz with hz | hz <;> tauto)).mpr
        (hAX ha hz)
  · intro y hy z hz
    rcases hz with (hzA | rfl) | hzC
    · exact hYAC hy (Or.inl hzA)
    · intro hyf
      exact hYAC hy (Or.inl ha)
        ((hcopy y (by dsimp only [stripVertices]; exact Or.inl (Or.inr hy))).mp hyf.symm).symm
    · exact hYAC hy (Or.inr hzC)

omit [DecidableEq V] [Fintype V] in
/-- The co-parallel version of `parallel_adjoin_left`. -/
theorem coParallel_adjoin_left [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {T : Set V × Set V × Set V} {f a : V} (ha : a ∈ A)
    (hcopy : ∀ z ∈ stripVertices T, G.Adj f z ↔ G.Adj a z)
    (h : CoParallel G (A, C, B) T) : CoParallel G (A ∪ {f}, C, B) T := by
  classical
  have := Fintype.ofFinite V
  apply parallel_adjoin_left ha _ h
  intro z hz
  exact hcopy z (by simpa using hz)

omit [DecidableEq V] [Fintype V] in
/-- The mirror of `isStrip_adjoin_left`, adding `f` to the last end class. -/
theorem isStrip_adjoin_right [Finite V] {G : SimpleGraph V} {A C B : Set V} {f a b : V} {p : List V}
    (hS : IsStrip G (A, C, B))
    (hf : f ∉ stripVertices ((A, C, B) : Set V × Set V × Set V))
    (hp : IsSRung G (A, C, B) p) (hpab : IsPathFrom G p a b)
    (hnear : ∃ z ∈ ({z : V | z ∈ p} \ {b} : Set V), G.Adj f z) :
    IsStrip G (A, C, B ∪ {f}) := by
  classical
  have := Fintype.ofFinite V
  have hSr : IsStrip G (B, C, A) := by
    simpa only [reverseStrip] using isStrip_reverseStrip hS
  have hfr : f ∉ stripVertices ((B, C, A) : Set V × Set V × Set V) := by
    intro hmem
    apply hf
    dsimp only [stripVertices] at hmem ⊢
    rcases hmem with (hB | hA) | hC
    · exact Or.inl (Or.inr hB)
    · exact Or.inl (Or.inl hA)
    · exact Or.inr hC
  have hpr : IsSRung G (B, C, A) p.reverse := by
    simpa only [reverseStrip] using isSRung_reverse hp
  have hpba : IsPathFrom G p.reverse b a := isPathFrom_reverse hpab
  have hnear' : ∃ z ∈ ({z : V | z ∈ p.reverse} \ {b} : Set V), G.Adj f z := by
    obtain ⟨z, ⟨hz, hzb⟩, hfz⟩ := hnear
    exact ⟨z, ⟨List.mem_reverse.mpr hz, hzb⟩, hfz⟩
  have hnew := isStrip_adjoin_left hSr hfr hpr hpba hnear'
  have hrev := isStrip_reverseStrip hnew
  simpa only [reverseStrip] using hrev

omit [Fintype V] [DecidableEq V] in
/-- If `f` copies a vertex of the last end class on `V(T)`, adding `f` preserves parallelity. -/
theorem parallel_adjoin_right {G : SimpleGraph V} {A C B : Set V}
    {T : Set V × Set V × Set V} {f b : V} (hb : b ∈ B)
    (hcopy : ∀ z ∈ stripVertices T, G.Adj f z ↔ G.Adj b z)
    (h : ParallelStripAntistrip G (A, C, B) T) :
    ParallelStripAntistrip G (A, C, B ∪ {f}) T := by
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨⟨hAX, hBY⟩, hXBC, hYAC⟩ := h
  refine ⟨⟨hAX, ?_⟩, ?_, hYAC⟩
  · intro v hv z hz
    rcases hv with hv | rfl
    · exact hBY hv hz
    · apply (hcopy z ?_).mpr (hBY hb hz)
      dsimp only [stripVertices]
      rcases hz with hz | hz
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
  · intro x hx z hz
    rcases hz with (hzB | rfl) | hzC
    · exact hXBC hx (Or.inl hzB)
    · intro hxf
      exact hXBC hx (Or.inl hb)
        ((hcopy x (by dsimp only [stripVertices]; exact Or.inl (Or.inl hx))).mp hxf.symm).symm
    · exact hXBC hx (Or.inr hzC)

omit [DecidableEq V] [Fintype V] in
/-- The co-parallel version of `parallel_adjoin_right`. -/
theorem coParallel_adjoin_right [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {T : Set V × Set V × Set V} {f b : V} (hb : b ∈ B)
    (hcopy : ∀ z ∈ stripVertices T, G.Adj f z ↔ G.Adj b z)
    (h : CoParallel G (A, C, B) T) : CoParallel G (A, C, B ∪ {f}) T := by
  classical
  have := Fintype.ofFinite V
  apply parallel_adjoin_right hb _ h
  intro z hz
  exact hcopy z (by simpa using hz)

omit [Fintype V] [DecidableEq V] in
/-- The construction behind `KnotFromTwist.exists_knot_of_twist`, with the four structural
pieces supplied directly instead of through a full striation.  This form is needed while the
odd-rung clause of an enlarged striation is still being proved. -/
private theorem exists_knot_of_twist_data {G : SimpleGraph V}
    {S₁ S₂ T₁ T₂ : Set V × Set V × Set V} {P₁ P₂ Q₁ Q₂ : List V}
    (hS₁ : IsStrip G S₁) (hS₂ : IsStrip G S₂)
    (hT₁ : IsAntistrip G T₁) (hT₂ : IsAntistrip G T₂)
    (dS : Disjoint (stripVertices S₁) (stripVertices S₂))
    (dT : Disjoint (stripVertices T₁) (stripVertices T₂))
    (d11 : Disjoint (stripVertices S₁) (stripVertices T₁))
    (d12 : Disjoint (stripVertices S₁) (stripVertices T₂))
    (d21 : Disjoint (stripVertices S₂) (stripVertices T₁))
    (d22 : Disjoint (stripVertices S₂) (stripVertices T₂))
    (hanti : G.IsAntiCompleteBetween (stripVertices S₁) (stripVertices S₂))
    (hcomp : G.IsCompleteBetween (stripVertices T₁) (stripVertices T₂))
    (htw : IsTwist G S₁ S₂ T₁ T₂)
    (hP₁ : IsSRung G S₁ P₁) (hP₂ : IsSRung G S₂ P₂)
    (hQ₁ : IsSRung Gᶜ T₁ Q₁) (hQ₂ : IsSRung Gᶜ T₂ Q₂)
    (lP₁ : 1 ≤ pathLength P₁) (lP₂ : 1 ≤ pathLength P₂)
    (lQ₁ : 1 ≤ pathLength Q₁) (lQ₂ : 1 ≤ pathLength Q₂) :
    ∃ P₂' Q₁' Q₂' : List V,
      (P₂' = P₂ ∨ P₂' = P₂.reverse) ∧
      (Q₁' = Q₁ ∨ Q₁' = Q₁.reverse) ∧
      (Q₂' = Q₂ ∨ Q₂' = Q₂.reverse) ∧ IsKnot G P₁ P₂' Q₁' Q₂' := by
  have app : ∀ (S₂' T₁' T₂' : Set V × Set V × Set V) (P₂' Q₁' Q₂' : List V),
      IsStrip G S₂' → IsAntistrip G T₁' → IsAntistrip G T₂' →
      stripVertices S₂' = stripVertices S₂ →
      stripVertices T₁' = stripVertices T₁ →
      stripVertices T₂' = stripVertices T₂ →
      IsSRung G S₂' P₂' → IsSRung Gᶜ T₁' Q₁' → IsSRung Gᶜ T₂' Q₂' →
      1 ≤ pathLength P₂' → 1 ≤ pathLength Q₁' → 1 ≤ pathLength Q₂' →
      ParallelStripAntistrip G S₁ T₁' → ParallelStripAntistrip G S₁ T₂' →
      ParallelStripAntistrip G S₂' T₁' → CoParallel G S₂' T₂' →
      IsKnot G P₁ P₂' Q₁' Q₂' := by
    intro S₂' T₁' T₂' P₂' Q₁' Q₂' hs2 ht1 ht2 e1 e2 e3 r1 r2 r3 l1 l2 l3
      p11 p12 p21 p22
    refine isKnot_of_parallel_config hS₁ hs2 ht1 ht2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      p11 p12 p21 p22 hP₁ r1 r2 r3 lP₁ l1 l2 l3
    · rw [e1]; exact dS
    · rw [e2, e3]; exact dT
    · rw [e2]; exact d11
    · rw [e3]; exact d12
    · rw [e1, e2]; exact d21
    · rw [e1, e3]; exact d22
    · rw [e1]; exact hanti
    · rw [e2, e3]; exact hcomp
  have rs2 : IsStrip G (reverseStrip S₂) := isStrip_reverseStrip hS₂
  have rt1 : IsAntistrip G (reverseStrip T₁) := isAntistrip_reverseStrip hT₁
  have rt2 : IsAntistrip G (reverseStrip T₂) := isAntistrip_reverseStrip hT₂
  have rrP₂ : IsSRung G (reverseStrip S₂) P₂.reverse := isSRung_reverse hP₂
  have rrQ₁ : IsSRung Gᶜ (reverseStrip T₁) Q₁.reverse := isSRung_reverse hQ₁
  have rrQ₂ : IsSRung Gᶜ (reverseStrip T₂) Q₂.reverse := isSRung_reverse hQ₂
  have rlP₂ : 1 ≤ pathLength P₂.reverse := by rwa [pathLength_reverse]
  have rlQ₁ : 1 ≤ pathLength Q₁.reverse := by rwa [pathLength_reverse]
  have rlQ₂ : 1 ≤ pathLength Q₂.reverse := by rwa [pathLength_reverse]
  rcases htw with ⟨hag, hdis⟩ | ⟨hag, hdis⟩
  · rcases hag with ⟨b11, b21⟩ | ⟨b11, b21⟩ <;> rcases hdis with ⟨b12, b22⟩ | ⟨b12, b22⟩
    · exact ⟨P₂, Q₁, Q₂, Or.inl rfl, Or.inl rfl, Or.inl rfl,
        app S₂ T₁ T₂ P₂ Q₁ Q₂ hS₂ hT₁ hT₂ rfl rfl rfl hP₂ hQ₁ hQ₂ lP₂ lQ₁ lQ₂
          b11 b12 b21 b22⟩
    · exact ⟨P₂, Q₁, Q₂.reverse, Or.inl rfl, Or.inl rfl, Or.inr rfl,
        app S₂ T₁ (reverseStrip T₂) P₂ Q₁ Q₂.reverse hS₂ hT₁ rt2 rfl rfl
          (stripVertices_reverseStrip _) hP₂ hQ₁ rrQ₂ lP₂ lQ₁ rlQ₂
          b11 ((parallel_reverseStrip_right _ _).mpr b12) b21
          ((coParallel_reverseStrip_right _ _).mpr b22)⟩
    · exact ⟨P₂, Q₁.reverse, Q₂, Or.inl rfl, Or.inr rfl, Or.inl rfl,
        app S₂ (reverseStrip T₁) T₂ P₂ Q₁.reverse Q₂ hS₂ rt1 hT₂ rfl
          (stripVertices_reverseStrip _) rfl hP₂ rrQ₁ hQ₂ lP₂ rlQ₁ lQ₂
          ((parallel_reverseStrip_right _ _).mpr b11) b12
          ((parallel_reverseStrip_right _ _).mpr b21) b22⟩
    · exact ⟨P₂, Q₁.reverse, Q₂.reverse, Or.inl rfl, Or.inr rfl, Or.inr rfl,
        app S₂ (reverseStrip T₁) (reverseStrip T₂) P₂ Q₁.reverse Q₂.reverse hS₂ rt1 rt2 rfl
          (stripVertices_reverseStrip _) (stripVertices_reverseStrip _)
          hP₂ rrQ₁ rrQ₂ lP₂ rlQ₁ rlQ₂
          ((parallel_reverseStrip_right _ _).mpr b11)
          ((parallel_reverseStrip_right _ _).mpr b12)
          ((parallel_reverseStrip_right _ _).mpr b21)
          ((coParallel_reverseStrip_right _ _).mpr b22)⟩
  · rcases hag with ⟨b12, b22⟩ | ⟨b12, b22⟩ <;> rcases hdis with ⟨b11, b21⟩ | ⟨b11, b21⟩
    · exact ⟨P₂.reverse, Q₁, Q₂, Or.inr rfl, Or.inl rfl, Or.inl rfl,
        app (reverseStrip S₂) T₁ T₂ P₂.reverse Q₁ Q₂ rs2 hT₁ hT₂
          (stripVertices_reverseStrip _) rfl rfl rrP₂ hQ₁ hQ₂ rlP₂ lQ₁ lQ₂
          b11 b12 ((parallel_reverseStrip_left _ _).mpr b21)
          ((coParallel_reverseStrip_left _ _).mpr b22)⟩
    · exact ⟨P₂.reverse, Q₁.reverse, Q₂, Or.inr rfl, Or.inr rfl, Or.inl rfl,
        app (reverseStrip S₂) (reverseStrip T₁) T₂ P₂.reverse Q₁.reverse Q₂ rs2 rt1 hT₂
          (stripVertices_reverseStrip _) (stripVertices_reverseStrip _)
              rfl
          rrP₂ rrQ₁ hQ₂ rlP₂ rlQ₁ lQ₂
          ((parallel_reverseStrip_right _ _).mpr b11) b12
          ((parallel_reverseStrip_left _ _).mpr
            ((coParallel_reverseStrip_right _ _).mpr b21))
          ((coParallel_reverseStrip_left _ _).mpr b22)⟩
    · exact ⟨P₂.reverse, Q₁, Q₂.reverse, Or.inr rfl, Or.inl rfl, Or.inr rfl,
        app (reverseStrip S₂) T₁ (reverseStrip T₂) P₂.reverse Q₁ Q₂.reverse rs2 hT₁ rt2
          (stripVertices_reverseStrip _) rfl
              (stripVertices_reverseStrip _)
          rrP₂ hQ₁ rrQ₂ rlP₂ lQ₁ rlQ₂ b11
          ((parallel_reverseStrip_right _ _).mpr b12)
          ((parallel_reverseStrip_left _ _).mpr b21)
          ((coParallel_reverseStrip_left _ _).mpr
            ((coParallel_reverseStrip_right _ _).mpr b22))⟩
    · exact ⟨P₂.reverse, Q₁.reverse, Q₂.reverse, Or.inr rfl, Or.inr rfl, Or.inr rfl,
        app (reverseStrip S₂) (reverseStrip T₁) (reverseStrip T₂)
          P₂.reverse Q₁.reverse Q₂.reverse rs2 rt1 rt2
          (stripVertices_reverseStrip _) (stripVertices_reverseStrip _)
          (stripVertices_reverseStrip _) rrP₂ rrQ₁ rrQ₂ rlP₂ rlQ₁ rlQ₂
          ((parallel_reverseStrip_right _ _).mpr b11)
          ((parallel_reverseStrip_right _ _).mpr b12)
          ((parallel_reverseStrip_left _ _).mpr
            ((coParallel_reverseStrip_right _ _).mpr b21))
          ((coParallel_reverseStrip_left _ _).mpr
            ((coParallel_reverseStrip_right _ _).mpr b22))⟩

omit [Fintype V] [DecidableEq V] in
/-- Every rung of a strip has length at least one because the two end sets are disjoint. -/
private theorem one_le_pathLength_of_rung {G : SimpleGraph V}
    {R : Set V × Set V × Set V} {p : List V} (hR : IsStrip G R) (hp : IsSRung G R p) :
    1 ≤ pathLength p := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨hAB, -, -, -, -, -⟩ := hR
  obtain ⟨a, b, hpath, ha, hb, -⟩ := hp
  by_contra hnot
  have hlen : p.length = 1 := by
    have hpos := path_length_pos hpath.1
    simp only [pathLength] at hnot
    omega
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
  subst p
  have hza : z = a := Option.some.inj (by simpa using hpath.2.1)
  have hzb : z = b := Option.some.inj (by simpa using hpath.2.2)
  exact Set.disjoint_left.mp hAB ha (hza.symm.trans hzb ▸ hb)

omit [Fintype V] [DecidableEq V] in
/-- Swapping the two strips preserves being a twist. -/
private theorem isTwist_swap_strips {G : SimpleGraph V}
    {S₁ S₂ T₁ T₂ : Set V × Set V × Set V}
    (ht : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₂ S₁ T₁ T₂ := by
  rcases ht with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inl ⟨h1.2, h1.1⟩, Or.inr ⟨h2.2, h2.1⟩⟩
  · exact Or.inl ⟨Or.inl ⟨h1.2, h1.1⟩, Or.inl ⟨h2.2, h2.1⟩⟩
  · exact Or.inl ⟨Or.inr ⟨h1.2, h1.1⟩, Or.inr ⟨h2.2, h2.1⟩⟩
  · exact Or.inl ⟨Or.inr ⟨h1.2, h1.1⟩, Or.inl ⟨h2.2, h2.1⟩⟩
  · exact Or.inr ⟨Or.inl ⟨h1.2, h1.1⟩, Or.inr ⟨h2.2, h2.1⟩⟩
  · exact Or.inr ⟨Or.inl ⟨h1.2, h1.1⟩, Or.inl ⟨h2.2, h2.1⟩⟩
  · exact Or.inr ⟨Or.inr ⟨h1.2, h1.1⟩, Or.inr ⟨h2.2, h2.1⟩⟩
  · exact Or.inr ⟨Or.inr ⟨h1.2, h1.1⟩, Or.inl ⟨h2.2, h2.1⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Replacing the first strip preserves a twist when parallel and co-parallel relations hold. -/
private theorem isTwist_replace_left {G : SimpleGraph V}
    {S₁ R S₂ T₁ T₂ : Set V × Set V × Set V}
    (hp₁ : ParallelStripAntistrip G S₁ T₁ → ParallelStripAntistrip G R T₁)
    (hp₂ : ParallelStripAntistrip G S₁ T₂ → ParallelStripAntistrip G R T₂)
    (hc₁ : CoParallel G S₁ T₁ → CoParallel G R T₁)
    (hc₂ : CoParallel G S₁ T₂ → CoParallel G R T₂)
    (ht : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G R S₂ T₁ T₂ := by
  rcases ht with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inl ⟨hp₁ h1.1, h1.2⟩, Or.inl ⟨hp₂ h2.1, h2.2⟩⟩
  · exact Or.inl ⟨Or.inl ⟨hp₁ h1.1, h1.2⟩, Or.inr ⟨hc₂ h2.1, h2.2⟩⟩
  · exact Or.inl ⟨Or.inr ⟨hc₁ h1.1, h1.2⟩, Or.inl ⟨hp₂ h2.1, h2.2⟩⟩
  · exact Or.inl ⟨Or.inr ⟨hc₁ h1.1, h1.2⟩, Or.inr ⟨hc₂ h2.1, h2.2⟩⟩
  · exact Or.inr ⟨Or.inl ⟨hp₂ h1.1, h1.2⟩, Or.inl ⟨hp₁ h2.1, h2.2⟩⟩
  · exact Or.inr ⟨Or.inl ⟨hp₂ h1.1, h1.2⟩, Or.inr ⟨hc₁ h2.1, h2.2⟩⟩
  · exact Or.inr ⟨Or.inr ⟨hc₂ h1.1, h1.2⟩, Or.inl ⟨hp₁ h2.1, h2.2⟩⟩
  · exact Or.inr ⟨Or.inr ⟨hc₂ h1.1, h1.2⟩, Or.inr ⟨hc₁ h2.1, h2.2⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation of a Berge graph and `f` a vertex off it with no neighbour in strips
other than `Sᵢ`. Let `R` be a strip with vertex set `V(Sᵢ) ∪ {f}` that is parallel to every
antistrip that `Sᵢ` is parallel to, and co-parallel to every antistrip that `Sᵢ` is co-parallel to.
Then every rung of `R` has odd length. -/
theorem odd_rungs_of_replacement [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hL : IsStriation G S T) {f : V} (hfL : f ∉ striationVertices S T)
    (i : Fin m) (R : Set V × Set V × Set V) (hR : IsStrip G R)
    (hverts : stripVertices R = stripVertices (S i) ∪ {f})
    (hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete G f (stripVertices (S k)))
    (hpar : ∀ j : Fin n, ParallelStripAntistrip G (S i) (T j) →
      ParallelStripAntistrip G R (T j))
    (hco : ∀ j : Fin n, CoParallel G (S i) (T j) → CoParallel G R (T j)) :
    ∀ p : List V, IsSRung G R p → Odd (pathLength p) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hstrips, hantis, hdisjS, hdisjT, hdisjST, hoddS, hoddT, hm2, -,
    hantiS, hcompT_L, -, htwS, -⟩ := hL
  intro p hp
  obtain ⟨i', hii'⟩ : ∃ i' : Fin m, i ≠ i' := by
    by_cases hi : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have : (i : ℕ) = 1 := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      exact hi (congrArg Fin.val h)
  obtain ⟨j, j', hjj', htw⟩ : ∃ j j' : Fin n, j ≠ j' ∧
      IsTwist G (S i) (S i') (T j) (T j') := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact htwS i i' hlt
    · exact absurd heq hii'
    · obtain ⟨j, j', hjj', ht⟩ := htwS i' i hgt
      exact ⟨j, j', hjj', isTwist_swap_strips ht⟩
  have htwR : IsTwist G R (S i') (T j) (T j') :=
    isTwist_replace_left (hpar j) (hpar j') (hco j) (hco j') htw
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : List V, IsSRung G (S i') p₂ := by
    obtain ⟨-, -, -, ⟨a, ha⟩, -, hcov⟩ := hstrips i'
    obtain ⟨p₂, hp₂, -⟩ := hcov a (Set.mem_union_left _ (Set.mem_union_left _ ha))
    exact ⟨p₂, hp₂⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : List V, IsSRung Gᶜ (T j) q₁ := by
    obtain ⟨-, -, -, ⟨x, hx⟩, -, hcov⟩ := hantis j
    obtain ⟨q₁, hq₁, -⟩ := hcov x (Set.mem_union_left _ (Set.mem_union_left _ hx))
    exact ⟨q₁, hq₁⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : List V, IsSRung Gᶜ (T j') q₂ := by
    obtain ⟨-, -, -, ⟨x, hx⟩, -, hcov⟩ := hantis j'
    obtain ⟨q₂, hq₂, -⟩ := hcov x (Set.mem_union_left _ (Set.mem_union_left _ hx))
    exact ⟨q₂, hq₂⟩
  have oldDisjS : Disjoint (stripVertices (S i)) (stripVertices (S i')) :=
    hdisjS i i' hii'
  have dS : Disjoint (stripVertices R) (stripVertices (S i')) := by
    rw [hverts]
    refine Set.disjoint_union_left.mpr ⟨oldDisjS, Set.disjoint_singleton_left.mpr ?_⟩
    intro hfmem
    exact hfL (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i', hfmem⟩))
  have dT : Disjoint (stripVertices (T j)) (stripVertices (T j')) :=
    hdisjT j j' hjj'
  have disjRT : ∀ k : Fin n, Disjoint (stripVertices R) (stripVertices (T k)) := by
    intro k
    rw [hverts]
    refine Set.disjoint_union_left.mpr ⟨hdisjST i k, Set.disjoint_singleton_left.mpr ?_⟩
    intro hfmem
    exact hfL (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, hfmem⟩))
  have hantiOld : G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S i')) := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact hantiS i i' hlt
    · exact absurd heq hii'
    · exact (hantiS i' i hgt).symm
  have hantiR : G.IsAntiCompleteBetween (stripVertices R) (stripVertices (S i')) := by
    rw [hverts]
    intro z hz w hw
    rcases hz with hz | rfl
    · exact hantiOld hz hw
    · exact hfanti i' hii' w hw
  have hcompT : G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j')) := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact hcompT_L j j' hlt
    · exact absurd heq hjj'
    · exact (hcompT_L j' j hgt).symm
  have oddPos : ∀ {k : ℕ}, Odd k → 1 ≤ k := by rintro k ⟨t, rfl⟩; omega
  obtain ⟨p₂', q₁', q₂', -, -, -, hknot⟩ := exists_knot_of_twist_data hR (hstrips i')
    (hantis j) (hantis j') dS dT (disjRT j) (disjRT j')
    (hdisjST i' j) (hdisjST i' j') hantiR hcompT htwR hp hp₂ hq₁ hq₂
    (one_le_pathLength_of_rung hR hp)
    (oddPos (hoddS i' p₂ hp₂))
    (oddPos (hoddT j q₁ hq₁))
    (oddPos (hoddT j' q₂ hq₂))
  exact (odd_and_short_of_isKnot G hG p p₂' q₁' q₂' hknot).1.1

end PaperLib.PerfectGraph
