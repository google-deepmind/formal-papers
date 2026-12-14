/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.RungSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Regrouping the halves of the strips

When each strip of a hyperprism is split into a primed and a double primed half, the pieces can be
put together into a new hyperprism. Its first strip is the primed half of strip zero, its second
strip is the union of the primed halves of the other strips, and its third strip is the union of all
the double primed halves. This file proves that the result is a hyperprism with the same vertices.

## Main definitions

* `regroupA`: the regrouped `A`-sets
* `regroupB`: the regrouped `B`-sets
* `regroupC`: the regrouped `C`-sets

## Main results

* `isHyperprism_regroup`: the regrouped sets form a hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The three rows obtained by putting the first primed strip in row zero, the other
two primed strips in row one, and all three double-primed strips in row two. -/
@[expose] def regroupA {V : Type*} (A P : Fin 3 → Set V) : Fin 3 → Set V := fun r =>
  if r = 0 then P 0
  else if r = 1 then P 1 ∪ P 2
  else (A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)

/-- The regrouped `B`-sets: `Q 0` in row zero, `Q 1 ∪ Q 2` in row one, and the three
double-primed complements `B i \ Q i` in row two. -/
@[expose] def regroupB {V : Type*} (B Q : Fin 3 → Set V) : Fin 3 → Set V := fun r =>
  if r = 0 then Q 0
  else if r = 1 then Q 1 ∪ Q 2
  else (B 0 \ Q 0) ∪ (B 1 \ Q 1) ∪ (B 2 \ Q 2)

/-- The regrouped `C`-sets: `primeRungInteriors` of strip zero in row zero, the union of
`primeRungInteriors` of strips one and two in row one, and the union of all `otherRungInteriors` in
row two. -/
@[expose] def regroupC {V : Type*} (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V) :
    Fin 3 → Set V := fun r =>
  if r = 0 then primeRungInteriors G A B C P Q 0
  else if r = 1 then primeRungInteriors G A B C P Q 1 ∪ primeRungInteriors G A B C P Q 2
  else otherRungInteriors G A B C P Q 0 ∪ otherRungInteriors G A B C P Q 1 ∪
    otherRungInteriors G A B C P Q 2

/-- Every vertex in a regrouped `A`-set belongs to some original `A`-set. -/
private theorem mem_regroupA_old
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hs : IsRungSplit G A B C P Q) {r : Fin 3} {x : V}
    (hx : x ∈ regroupA A P r) : ∃ i : Fin 3, x ∈ A i := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simp only [regroupA, ↓reduceIte] at hx
    exact ⟨0, hs.P_subset_A 0 hx⟩
  · simp only [regroupA, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨1, hs.P_subset_A 1 hx⟩
    · exact ⟨2, hs.P_subset_A 2 hx⟩
  · simp only [regroupA, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨0, hx.1⟩
    · exact ⟨1, hx.1⟩
    · exact ⟨2, hx.1⟩

/-- Every vertex in a regrouped `B`-set belongs to some original `B`-set. -/
private theorem mem_regroupB_old
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hs : IsRungSplit G A B C P Q) {r : Fin 3} {x : V}
    (hx : x ∈ regroupB B Q r) : ∃ i : Fin 3, x ∈ B i := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simp only [regroupB, ↓reduceIte] at hx
    exact ⟨0, hs.Q_subset_B 0 hx⟩
  · simp only [regroupB, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨1, hs.Q_subset_B 1 hx⟩
    · exact ⟨2, hs.Q_subset_B 2 hx⟩
  · simp only [regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨0, hx.1⟩
    · exact ⟨1, hx.1⟩
    · exact ⟨2, hx.1⟩

/-- Every vertex in a regrouped `C`-set belongs to some original `C`-set. -/
private theorem mem_regroupC_old
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    {r : Fin 3} {x : V} (hx : x ∈ regroupC G A B C P Q r) :
    ∃ i : Fin 3, x ∈ C i := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simp only [regroupC, ↓reduceIte] at hx
    exact ⟨0, primeRungInteriors_subset 0 hx⟩
  · simp only [regroupC, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨1, primeRungInteriors_subset 1 hx⟩
    · exact ⟨2, primeRungInteriors_subset 2 hx⟩
  · simp only [regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨0, otherRungInteriors_subset 0 hx⟩
    · exact ⟨1, otherRungInteriors_subset 1 hx⟩
    · exact ⟨2, otherRungInteriors_subset 2 hx⟩

/-- Regrouping only moves old vertices between rows; it does not change their union. -/
theorem hyperVerts_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q) :
    hyperVerts (regroupA A P) (regroupB B Q) (regroupC G A B C P Q) =
      hyperVerts A B C := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := mem_hyperVerts_iff.mp hx
    rcases hr with (hr | hr) | hr
    · obtain ⟨i, hi⟩ := mem_regroupA_old hs hr
      exact mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl hi)⟩
    · obtain ⟨i, hi⟩ := mem_regroupB_old hs hr
      exact mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inr hi)⟩
    · obtain ⟨i, hi⟩ := mem_regroupC_old hr
      exact mem_hyperVerts_iff.mpr ⟨i, Or.inr hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases hi with (hi | hi) | hi
    · by_cases hp : x ∈ P 0
      · exact mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inl (by
          simp only [regroupA, ↓reduceIte]; exact hp))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inl (by
          simp only [regroupA, Fin.reduceEq, ↓reduceIte, Set.mem_union]
          exact Or.inl (Or.inl ⟨hi, hp⟩)))⟩
    · by_cases hq : x ∈ Q 0
      · exact mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inr (by
          simp only [regroupB, ↓reduceIte]; exact hq))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inr (by
          simp only [regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union]
          exact Or.inl (Or.inl ⟨hi, hq⟩)))⟩
    · rw [C_eq_primeRungInteriors_union hH hs 0] at hi
      rcases hi with hi | hi
      · exact mem_hyperVerts_iff.mpr ⟨0, Or.inr (by simp only [regroupC, ↓reduceIte]; exact hi)⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inr (by
          simp only [regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union]; exact Or.inl (Or.inl hi))⟩
    · by_cases hp : x ∈ P 1
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inl (by
          simp only [regroupA, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inl hp))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inl (by
          simp only [regroupA, Fin.reduceEq, ↓reduceIte, Set.mem_union]
          exact Or.inl (Or.inr ⟨hi, hp⟩)))⟩
    · by_cases hq : x ∈ Q 1
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inr (by
          simp only [regroupB, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inl hq))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inr (by
          simp only [regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union]
          exact Or.inl (Or.inr ⟨hi, hq⟩)))⟩
    · rw [C_eq_primeRungInteriors_union hH hs 1] at hi
      rcases hi with hi | hi
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inr (by
          simp only [regroupC, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inl hi)⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inr (by
          simp only [regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union]; exact Or.inl (Or.inr hi))⟩
    · by_cases hp : x ∈ P 2
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inl (by
          simp only [regroupA, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inr hp))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inl (by
          simp only [regroupA, Fin.reduceEq, ↓reduceIte, Set.mem_union]; exact Or.inr ⟨hi, hp⟩))⟩
    · by_cases hq : x ∈ Q 2
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inl (Or.inr (by
          simp only [regroupB, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inr hq))⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inl (Or.inr (by
          simp only [regroupB, Fin.reduceEq, ↓reduceIte, Set.mem_union]; exact Or.inr ⟨hi, hq⟩))⟩
    · rw [C_eq_primeRungInteriors_union hH hs 2] at hi
      rcases hi with hi | hi
      · exact mem_hyperVerts_iff.mpr ⟨1, Or.inr (by
          simp only [regroupC, one_ne_zero, ↓reduceIte, Set.mem_union]; exact Or.inr hi)⟩
      · exact mem_hyperVerts_iff.mpr ⟨2, Or.inr (by
          simp only [regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union]; exact Or.inr hi)⟩

/-- Regrouping a pairwise disjoint family split into two disjoint parts per index stays pairwise
disjoint. -/
private theorem pairwise_disjoint_regroup_family
    {V : Type*} {X Y Z : Fin 3 → Set V}
    (hX : ∀ i j : Fin 3, i ≠ j → Disjoint (X i) (X j))
    (hYX : ∀ i, Y i ⊆ X i) (hZX : ∀ i, Z i ⊆ X i)
    (hYZ : ∀ i, Disjoint (Y i) (Z i)) :
    let F : Fin 3 → Set V := fun r =>
      if r = 0 then Y 0 else if r = 1 then Y 1 ∪ Y 2 else Z 0 ∪ Z 1 ∪ Z 2
    ∀ r s : Fin 3, r ≠ s → Disjoint (F r) (F s) := by
  have hYdisjZ : ∀ {i j : Fin 3} {x : V}, x ∈ Y i → x ∈ Z j → False := by
    intro i j x hy hz
    by_cases hij : i = j
    · subst hij
      exact Set.disjoint_left.mp (hYZ i) hy hz
    · exact Set.disjoint_left.mp (hX i j hij) (hYX i hy) (hZX j hz)
  intro F r s hrs
  rw [Set.disjoint_left]
  intro x hr hsx
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
  all_goals try exact absurd rfl hrs
  all_goals simp only [F, Fin.reduceEq, one_ne_zero, ↓reduceIte, Set.mem_union] at hr hsx
  · rcases hsx with hsx | hsx
    · exact Set.disjoint_left.mp (hX 0 1 (by decide)) (hYX 0 hr) (hYX 1 hsx)
    · exact Set.disjoint_left.mp (hX 0 2 (by decide)) (hYX 0 hr) (hYX 2 hsx)
  · rcases hsx with (hsx | hsx) | hsx <;> exact hYdisjZ hr hsx
  · rcases hr with hr | hr
    · exact Set.disjoint_left.mp (hX 1 0 (by decide)) (hYX 1 hr) (hYX 0 hsx)
    · exact Set.disjoint_left.mp (hX 2 0 (by decide)) (hYX 2 hr) (hYX 0 hsx)
  · rcases hr with hr | hr <;> rcases hsx with (hsx | hsx) | hsx <;> exact hYdisjZ hr hsx
  · rcases hr with (hr | hr) | hr <;> exact hYdisjZ hsx hr
  · rcases hr with (hr | hr) | hr <;> rcases hsx with hsx | hsx <;> exact hYdisjZ hsx hr

/-- Each regrouped row has nonempty `A`, `B`, and `C` sets. -/
private theorem nonempty_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hG : IsBerge G) (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    (hP0 : (P 0).Nonempty) (hP12 : (P 1 ∪ P 2).Nonempty)
    (hD : ((A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)).Nonempty) :
    ∀ r : Fin 3,
      (regroupA A P r).Nonempty ∧ (regroupB B Q r).Nonempty ∧
      (regroupC G A B C P Q r).Nonempty := by
  intro r
  rcases fin3_cases r with rfl | rfl | rfl
  · obtain ⟨hQ0, hC0⟩ := nonempty_of_P_nonempty hG hH hs hP0
    simp only [regroupA, regroupB, regroupC, ↓reduceIte]
    exact ⟨hP0, hQ0, hC0⟩
  · simp only [regroupA, regroupB, regroupC, one_ne_zero, ↓reduceIte]
    obtain ⟨a, ha | ha⟩ := hP12
    · obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := nonempty_of_P_nonempty hG hH hs ⟨a, ha⟩
      exact ⟨⟨a, Or.inl ha⟩, ⟨b, Or.inl hb⟩, ⟨c, Or.inl hc⟩⟩
    · obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := nonempty_of_P_nonempty hG hH hs ⟨a, ha⟩
      exact ⟨⟨a, Or.inr ha⟩, ⟨b, Or.inr hb⟩, ⟨c, Or.inr hc⟩⟩
  · simp only [regroupA, regroupB, regroupC, Fin.reduceEq, ↓reduceIte]
    obtain ⟨a, (ha | ha) | ha⟩ := hD
    · obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := nonempty_of_notP_nonempty hG hH hs ⟨a, ha⟩
      exact ⟨⟨a, Or.inl (Or.inl ha)⟩, ⟨b, Or.inl (Or.inl hb)⟩, ⟨c, Or.inl (Or.inl hc)⟩⟩
    · obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := nonempty_of_notP_nonempty hG hH hs ⟨a, ha⟩
      exact ⟨⟨a, Or.inl (Or.inr ha)⟩, ⟨b, Or.inl (Or.inr hb)⟩, ⟨c, Or.inl (Or.inr hc)⟩⟩
    · obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := nonempty_of_notP_nonempty hG hH hs ⟨a, ha⟩
      exact ⟨⟨a, Or.inr ha⟩, ⟨b, Or.inr hb⟩, ⟨c, Or.inr hc⟩⟩

/-- Regrouped end sets (`regroupA` or `regroupB`) are pairwise complete across rows. -/
private theorem complete_regroup_ends
    {V : Type*} {G : SimpleGraph V} {X Y : Fin 3 → Set V}
    (hYX : ∀ i, Y i ⊆ X i)
    (hXcomp : ∀ {i j : Fin 3}, i ≠ j → G.IsCompleteBetween (X i) (X j))
    (hYcomp : ∀ i : Fin 3, G.IsCompleteBetween (Y i) (X i \ Y i)) :
    ∀ r s : Fin 3, r < s → G.IsCompleteBetween (regroupA X Y r) (regroupA X Y s) := by
  intro r s hrs x hx y hy
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
  all_goals try omega
  all_goals simp only [regroupA, Fin.reduceEq, one_ne_zero, ↓reduceIte, Set.mem_union] at hx hy
  · rcases hy with hy | hy
    · exact hXcomp (by decide : (0 : Fin 3) ≠ 1) (hYX 0 hx) (hYX 1 hy)
    · exact hXcomp (by decide : (0 : Fin 3) ≠ 2) (hYX 0 hx) (hYX 2 hy)
  · rcases hy with (hy | hy) | hy
    · exact hYcomp 0 hx hy
    · exact hXcomp (by decide : (0 : Fin 3) ≠ 1) (hYX 0 hx) hy.1
    · exact hXcomp (by decide : (0 : Fin 3) ≠ 2) (hYX 0 hx) hy.1
  · rcases hx with hx | hx
    · rcases hy with (hy | hy) | hy
      · exact (hXcomp (by decide : (0 : Fin 3) ≠ 1) hy.1 (hYX 1 hx)).symm
      · exact hYcomp 1 hx hy
      · exact hXcomp (by decide : (1 : Fin 3) ≠ 2) (hYX 1 hx) hy.1
    · rcases hy with (hy | hy) | hy
      · exact (hXcomp (by decide : (0 : Fin 3) ≠ 2) hy.1 (hYX 2 hx)).symm
      · exact (hXcomp (by decide : (1 : Fin 3) ≠ 2) hy.1 (hYX 2 hx)).symm
      · exact hYcomp 2 hx hy

/-- An edge between distinct primed strips joins `P i` to `P j` or `Q i` to `Q j`. -/
private theorem cross_prime_prime_of_rungSplit
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {i j : Fin 3} {x y : V} (hij : i ≠ j)
    (hx : x ∈ P i ∪ Q i ∪ primeRungInteriors G A B C P Q i)
    (hy : y ∈ P j ∪ Q j ∪ primeRungInteriors G A B C P Q j) (hadj : G.Adj x y) :
    (x ∈ P i ∧ y ∈ P j) ∨ (x ∈ Q i ∧ y ∈ Q j) := by
  have ⟨_, hAB, hAC, hBC, _, _, _, _, _, _⟩ := hH
  have memOld : ∀ {k : Fin 3} {v : V},
      v ∈ P k ∪ Q k ∪ primeRungInteriors G A B C P Q k → v ∈ A k ∪ B k ∪ C k := by
    rintro k v ((hv | hv) | hv)
    · exact Or.inl (Or.inl (hs.P_subset_A k hv))
    · exact Or.inl (Or.inr (hs.Q_subset_B k hv))
    · exact Or.inr (primeRungInteriors_subset k hv)
  have toP : ∀ {k : Fin 3} {v : V},
      v ∈ P k ∪ Q k ∪ primeRungInteriors G A B C P Q k → v ∈ A k → v ∈ P k := by
    rintro k v ((hv | hv) | hv) hvA
    · exact hv
    · exact (Set.disjoint_left.mp (hAB k k) hvA (hs.Q_subset_B k hv)).elim
    · exact (Set.disjoint_left.mp (hAC k k) hvA (primeRungInteriors_subset k hv)).elim
  have toQ : ∀ {k : Fin 3} {v : V},
      v ∈ P k ∪ Q k ∪ primeRungInteriors G A B C P Q k → v ∈ B k → v ∈ Q k := by
    rintro k v ((hv | hv) | hv) hvB
    · exact (Set.disjoint_left.mp (hAB k k) (hs.P_subset_A k hv) hvB).elim
    · exact hv
    · exact (Set.disjoint_left.mp (hBC k k) hvB (primeRungInteriors_subset k hv)).elim
  rcases adj_cross_of_isHyperprism hH hij (memOld hx) (memOld hy) hadj with haa | hbb
  · exact Or.inl ⟨toP hx haa.1, toP hy haa.2⟩
  · exact Or.inr ⟨toQ hx hbb.1, toQ hy hbb.2⟩

/-- An edge from a primed strip to a double-primed strip joins `P i` to `A j \ P j` or `Q i` to
`B j \ Q j`. -/
private theorem cross_prime_double_of_rungSplit
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {i j : Fin 3} {x y : V}
    (hx : x ∈ P i ∪ Q i ∪ primeRungInteriors G A B C P Q i)
    (hy : y ∈ (A j \ P j) ∪ (B j \ Q j) ∪ otherRungInteriors G A B C P Q j) (hadj : G.Adj x y) :
    (x ∈ P i ∧ y ∈ A j \ P j) ∨ (x ∈ Q i ∧ y ∈ B j \ Q j) := by
  have ⟨_, hAB, hAC, hBC, _, _, _, _, _, _⟩ := hH
  have hyOld : y ∈ A j ∪ B j ∪ C j := by
    rcases hy with (hy | hy) | hy
    · exact Or.inl (Or.inl hy.1)
    · exact Or.inl (Or.inr hy.1)
    · exact Or.inr (otherRungInteriors_subset j hy)
  rcases hx with (hxP | hxQ) | hxC
  · rcases hy with (hyA | hyB) | hyC
    · exact Or.inl ⟨hxP, hyA⟩
    · exfalso
      by_cases hij : i = j
      · subst hij; exact no_edge_prime_dprime hH hs i (Or.inl hxP) (Or.inr hyB) hadj
      · rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inl (hs.P_subset_A i hxP))) hyOld
          hadj with h | h
        · exact Set.disjoint_left.mp (hAB j j) h.2 hyB.1
        · exact Set.disjoint_left.mp (hAB i i) (hs.P_subset_A i hxP) h.1
    · exfalso
      by_cases hij : i = j
      · subst hij; exact no_edge_prime_dprime hH hs i (Or.inl hxP) (Or.inl hyC) hadj
      · rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inl (hs.P_subset_A i hxP))) hyOld
          hadj with h | h
        · exact Set.disjoint_left.mp (hAC j j) h.2 (otherRungInteriors_subset j hyC)
        · exact Set.disjoint_left.mp (hAB i i) (hs.P_subset_A i hxP) h.1
  · rcases hy with (hyA | hyB) | hyC
    · exfalso
      by_cases hij : i = j
      · subst hij; exact no_edge_dprime_prime hH hs i (Or.inl hyA) (Or.inr hxQ) hadj.symm
      · rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inr (hs.Q_subset_B i hxQ))) hyOld
          hadj with h | h
        · exact Set.disjoint_left.mp (hAB i i) h.1 (hs.Q_subset_B i hxQ)
        · exact Set.disjoint_left.mp (hAB j j) hyA.1 h.2
    · exact Or.inr ⟨hxQ, hyB⟩
    · exfalso
      by_cases hij : i = j
      · subst hij; exact no_edge_dprime_prime hH hs i (Or.inr hyC) (Or.inr hxQ) hadj.symm
      · rcases adj_cross_of_isHyperprism hH hij (Or.inl (Or.inr (hs.Q_subset_B i hxQ))) hyOld
          hadj with h | h
        · exact Set.disjoint_left.mp (hAB i i) h.1 (hs.Q_subset_B i hxQ)
        · exact Set.disjoint_left.mp (hBC j j) h.2 (otherRungInteriors_subset j hyC)
  · exfalso
    by_cases hij : i = j
    · subst hij
      rcases hy with (hyA | hyB) | hyC
      · exact no_edge_dprime_prime hH hs i (Or.inl hyA) (Or.inl hxC) hadj.symm
      · exact no_edge_prime_dprime hH hs i (Or.inr hxC) (Or.inr hyB) hadj
      · exact no_edge_prime_dprime hH hs i (Or.inr hxC) (Or.inl hyC) hadj
    · rcases adj_cross_of_isHyperprism hH hij (Or.inr (primeRungInteriors_subset i hxC)) hyOld
        hadj with h | h
      · exact Set.disjoint_left.mp (hAC i i) h.1 (primeRungInteriors_subset i hxC)
      · exact Set.disjoint_left.mp (hBC i i) h.1 (primeRungInteriors_subset i hxC)

/-- A vertex in row `r ≠ 2` comes from some primed strip `i` whose sets embed into row `r`. -/
private theorem prime_strip_of_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    {r : Fin 3} {x : V} (hr : r ≠ 2)
    (hx : x ∈ regroupA A P r ∪ regroupB B Q r ∪ regroupC G A B C P Q r) :
    ∃ i : Fin 3, x ∈ P i ∪ Q i ∪ primeRungInteriors G A B C P Q i ∧
      P i ⊆ regroupA A P r ∧ Q i ⊆ regroupB B Q r ∧
      primeRungInteriors G A B C P Q i ⊆ regroupC G A B C P Q r := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simp only [regroupA, regroupB, regroupC, ↓reduceIte] at hx ⊢
    exact ⟨0, hx, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
  · simp only [regroupA, regroupB, regroupC, one_ne_zero, ↓reduceIte, Set.mem_union] at hx
    have h1 : P 1 ⊆ regroupA A P 1 ∧ Q 1 ⊆ regroupB B Q 1 ∧
        primeRungInteriors G A B C P Q 1 ⊆ regroupC G A B C P Q 1 := by
      simp only [regroupA, regroupB, regroupC, one_ne_zero, ↓reduceIte]
      exact ⟨Set.subset_union_left, Set.subset_union_left, Set.subset_union_left⟩
    have h2 : P 2 ⊆ regroupA A P 1 ∧ Q 2 ⊆ regroupB B Q 1 ∧
        primeRungInteriors G A B C P Q 2 ⊆ regroupC G A B C P Q 1 := by
      simp only [regroupA, regroupB, regroupC, one_ne_zero, ↓reduceIte]
      exact ⟨Set.subset_union_right, Set.subset_union_right, Set.subset_union_right⟩
    rcases hx with ((hx | hx) | (hx | hx)) | (hx | hx)
    · exact ⟨1, Or.inl (Or.inl hx), h1⟩
    · exact ⟨2, Or.inl (Or.inl hx), h2⟩
    · exact ⟨1, Or.inl (Or.inr hx), h1⟩
    · exact ⟨2, Or.inl (Or.inr hx), h2⟩
    · exact ⟨1, Or.inr hx, h1⟩
    · exact ⟨2, Or.inr hx, h2⟩
  · exact absurd rfl hr

/-- A vertex in row `2` comes from some double-primed strip `j` whose sets embed into row `2`. -/
private theorem double_strip_of_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    {y : V}
    (hy : y ∈ regroupA A P 2 ∪ regroupB B Q 2 ∪ regroupC G A B C P Q 2) :
    ∃ j : Fin 3, y ∈ (A j \ P j) ∪ (B j \ Q j) ∪ otherRungInteriors G A B C P Q j ∧
      (A j \ P j) ⊆ regroupA A P 2 ∧ (B j \ Q j) ⊆ regroupB B Q 2 ∧
      otherRungInteriors G A B C P Q j ⊆ regroupC G A B C P Q 2 := by
  have h0 : A 0 \ P 0 ⊆ regroupA A P 2 ∧ B 0 \ Q 0 ⊆ regroupB B Q 2 ∧
      otherRungInteriors G A B C P Q 0 ⊆ regroupC G A B C P Q 2 := by
    simp only [regroupA, regroupB, regroupC, Fin.reduceEq, ↓reduceIte]
    exact ⟨Set.subset_union_left.trans Set.subset_union_left,
      Set.subset_union_left.trans Set.subset_union_left,
      Set.subset_union_left.trans Set.subset_union_left⟩
  have h1 : A 1 \ P 1 ⊆ regroupA A P 2 ∧ B 1 \ Q 1 ⊆ regroupB B Q 2 ∧
      otherRungInteriors G A B C P Q 1 ⊆ regroupC G A B C P Q 2 := by
    simp only [regroupA, regroupB, regroupC, Fin.reduceEq, ↓reduceIte]
    exact ⟨Set.subset_union_right.trans Set.subset_union_left,
      Set.subset_union_right.trans Set.subset_union_left,
      Set.subset_union_right.trans Set.subset_union_left⟩
  have h2 : A 2 \ P 2 ⊆ regroupA A P 2 ∧ B 2 \ Q 2 ⊆ regroupB B Q 2 ∧
      otherRungInteriors G A B C P Q 2 ⊆ regroupC G A B C P Q 2 := by
    simp only [regroupA, regroupB, regroupC, Fin.reduceEq, ↓reduceIte]
    exact ⟨Set.subset_union_right, Set.subset_union_right, Set.subset_union_right⟩
  simp only [regroupA, regroupB, regroupC, Fin.reduceEq, ↓reduceIte, Set.mem_union] at hy
  rcases hy with (((hy | hy) | hy) | ((hy | hy) | hy)) | ((hy | hy) | hy)
  · exact ⟨0, Or.inl (Or.inl hy), h0⟩
  · exact ⟨1, Or.inl (Or.inl hy), h1⟩
  · exact ⟨2, Or.inl (Or.inl hy), h2⟩
  · exact ⟨0, Or.inl (Or.inr hy), h0⟩
  · exact ⟨1, Or.inl (Or.inr hy), h1⟩
  · exact ⟨2, Or.inl (Or.inr hy), h2⟩
  · exact ⟨0, Or.inr hy, h0⟩
  · exact ⟨1, Or.inr hy, h1⟩
  · exact ⟨2, Or.inr hy, h2⟩

/-- Cross-strip adjacency holds between every pair of regrouped rows. -/
private theorem between_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    (hPA : ∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i))
    (hQB : ∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i)) :
    let A' := regroupA A P
    let B' := regroupB B Q
    let C' := regroupC G A B C P Q
    ∀ r s : Fin 3, r < s →
      G.IsCompleteBetween (A' r) (A' s) ∧ G.IsCompleteBetween (B' r) (B' s) ∧
      ∀ x ∈ A' r ∪ B' r ∪ C' r, ∀ y ∈ A' s ∪ B' s ∪ C' s,
        G.Adj x y → (x ∈ A' r ∧ y ∈ A' s) ∨ (x ∈ B' r ∧ y ∈ B' s) := by
  intro A' B' C' r s hrs
  refine ⟨complete_regroup_ends hs.P_subset_A (fun h => complete_A hH h) hPA r s hrs,
    complete_regroup_ends hs.Q_subset_B (fun h => complete_B hH h) hQB r s hrs, ?_⟩
  intro x hx y hy hadj
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl
  all_goals try omega
  · obtain ⟨j, hyj, hjA, hjB, -⟩ := prime_strip_of_regroup (by decide : (1 : Fin 3) ≠ 2) hy
    have hj0 : 0 ≠ j := by
      rintro rfl
      have hyS : y ∈ A 1 ∪ B 1 ∪ C 1 ∨ y ∈ A 2 ∪ B 2 ∪ C 2 := by
        simp only [A', B', C', regroupA, regroupB, regroupC, one_ne_zero, ↓reduceIte,
          Set.mem_union] at hy
        rcases hy with ((h | h) | (h | h)) | (h | h)
        · exact Or.inl (Or.inl (Or.inl (hs.P_subset_A 1 h)))
        · exact Or.inr (Or.inl (Or.inl (hs.P_subset_A 2 h)))
        · exact Or.inl (Or.inl (Or.inr (hs.Q_subset_B 1 h)))
        · exact Or.inr (Or.inl (Or.inr (hs.Q_subset_B 2 h)))
        · exact Or.inl (Or.inr (primeRungInteriors_subset 1 h))
        · exact Or.inr (Or.inr (primeRungInteriors_subset 2 h))
      have hy0 : y ∈ A 0 ∪ B 0 ∪ C 0 := by
        rcases hyj with (h | h) | h
        · exact Or.inl (Or.inl (hs.P_subset_A 0 h))
        · exact Or.inl (Or.inr (hs.Q_subset_B 0 h))
        · exact Or.inr (primeRungInteriors_subset 0 h)
      rcases hyS with hy1 | hy2
      · exact notMem_strip_of_isHyperprism hH (by decide : (0 : Fin 3) ≠ 1) hy0 hy1
      · exact notMem_strip_of_isHyperprism hH (by decide : (0 : Fin 3) ≠ 2) hy0 hy2
    have hx0 : x ∈ P 0 ∪ Q 0 ∪ primeRungInteriors G A B C P Q 0 := by
      simpa only [A', B', C', regroupA, regroupB, regroupC, ↓reduceIte] using hx
    rcases cross_prime_prime_of_rungSplit hH hs hj0 hx0 hyj hadj with h | h
    · exact Or.inl ⟨by simpa only [A', regroupA, ↓reduceIte] using h.1, hjA h.2⟩
    · exact Or.inr ⟨by simpa only [B', regroupB, ↓reduceIte] using h.1, hjB h.2⟩
  · obtain ⟨i, hxi, hiA, hiB, -⟩ := prime_strip_of_regroup (by decide : (0 : Fin 3) ≠ 2) hx
    obtain ⟨j, hyj, hjA, hjB, -⟩ := double_strip_of_regroup hy
    rcases cross_prime_double_of_rungSplit hH hs hxi hyj hadj with h | h
    · exact Or.inl ⟨hiA h.1, hjA h.2⟩
    · exact Or.inr ⟨hiB h.1, hjB h.2⟩
  · obtain ⟨i, hxi, hiA, hiB, -⟩ := prime_strip_of_regroup (by decide : (1 : Fin 3) ≠ 2) hx
    obtain ⟨j, hyj, hjA, hjB, -⟩ := double_strip_of_regroup hy
    rcases cross_prime_double_of_rungSplit hH hs hxi hyj hadj with h | h
    · exact Or.inl ⟨hiA h.1, hjA h.2⟩
    · exact Or.inr ⟨hiB h.1, hjB h.2⟩

/-- Every vertex of a regrouped row lies on a rung of that row. -/
private theorem cover_regroup
    {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q) :
    let A' := regroupA A P
    let B' := regroupB B Q
    let C' := regroupC G A B C P Q
    ∀ r : Fin 3, ∀ x ∈ A' r ∪ B' r ∪ C' r,
      ∃ p : List V, IsRungOfHyperprism G A' B' C' r p ∧ x ∈ p := by
  intro A' B' C' r x hx
  by_cases hr : r = 2
  · subst hr
    obtain ⟨i, hxi, hiA, hiB, hiC⟩ := double_strip_of_regroup hx
    have hcov : ∃ (p : List V) (a b : V), IsRungFrom G A B C i p a b ∧
        a ∈ A i \ P i ∧ b ∈ B i \ Q i ∧ x ∈ p := by
      rcases hxi with (hxi | hxi) | hxi
      · obtain ⟨p, b, hp, hb⟩ := exists_rung_dprime_of_notMem_P hH hs hxi.1 hxi.2
        have ⟨_, hbB, hppath, _⟩ := hp
        exact ⟨p, x, b, hp, hxi, ⟨hbB, hb⟩, mem_of_head?_eq_some hppath.2.1⟩
      · obtain ⟨p, a, hp, ha⟩ := exists_rung_dprime_of_notMem_Q hH hs hxi.1 hxi.2
        have ⟨haA, _, hppath, _⟩ := hp
        exact ⟨p, a, x, hp, ⟨haA, ha⟩, hxi, mem_of_getLast?_eq_some hppath.2.2⟩
      · obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hxi
        have ⟨haA, hbB, _, _⟩ := hp
        exact ⟨p, a, b, hp, ⟨haA, ha⟩, ⟨hbB, hb⟩, interior_subset hxp⟩
    obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hcov
    have ⟨_, _, hppath, _⟩ := hp
    refine ⟨p, ⟨a, b, hiA ha, hiB hb, hppath, ?_⟩, hxp⟩
    intro z hz
    exact hiC ⟨p, a, b, hp, ha.2, hb.2, hz⟩
  · obtain ⟨i, hxi, hiA, hiB, hiC⟩ := prime_strip_of_regroup hr hx
    have hcov : ∃ (p : List V) (a b : V), IsRungFrom G A B C i p a b ∧
        a ∈ P i ∧ b ∈ Q i ∧ x ∈ p := by
      rcases hxi with (hxi | hxi) | hxi
      · obtain ⟨p, b, hp, hb⟩ := exists_rung_prime_of_mem_P hH hs hxi
        have ⟨_, _, hppath, _⟩ := hp
        exact ⟨p, x, b, hp, hxi, hb, mem_of_head?_eq_some hppath.2.1⟩
      · obtain ⟨p, a, hp, ha⟩ := exists_rung_prime_of_mem_Q hH hs hxi
        have ⟨_, _, hppath, _⟩ := hp
        exact ⟨p, a, x, hp, ha, hxi, mem_of_getLast?_eq_some hppath.2.2⟩
      · obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hxi
        exact ⟨p, a, b, hp, ha, hb, interior_subset hxp⟩
    obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hcov
    have ⟨_, _, hppath, _⟩ := hp
    refine ⟨p, ⟨a, b, hiA ha, hiB hb, hppath, ?_⟩, hxp⟩
    intro z hz
    exact hiC ⟨p, a, b, hp, ha, hb, hz⟩

/-- Let a hyperprism be split by `P ⊆ A` and `Q ⊆ B` into primed and double primed halves. If each
`P i` is complete to `A i \ P i`, each `Q i` is complete to `B i \ Q i`, and the needed halves are
nonempty, then the regrouped sets form a hyperprism. -/
theorem isHyperprism_regroup
    {V : Type*}
    (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V)
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q)
    (hPA : ∀ i : Fin 3, G.IsCompleteBetween (P i) (A i \ P i))
    (hQB : ∀ i : Fin 3, G.IsCompleteBetween (Q i) (B i \ Q i))
    (hP0 : (P 0).Nonempty) (hP12 : (P 1 ∪ P 2).Nonempty)
    (hD : ((A 0 \ P 0) ∪ (A 1 \ P 1) ∪ (A 2 \ P 2)).Nonempty) :
    IsHyperprism G (regroupA A P) (regroupB B Q) (regroupC G A B C P Q) := by
  have ⟨_, hABold, hACold, hBCold, hAAold, hBBold, hCCold, _, _, _⟩ := hH
  let A' := regroupA A P
  let B' := regroupB B Q
  let C' := regroupC G A B C P Q
  have hAB : ∀ r s : Fin 3, Disjoint (A' r) (B' s) := fun r s =>
    Set.disjoint_left.mpr fun _ hxA hxB => by
      obtain ⟨i, hi⟩ := mem_regroupA_old hs hxA
      obtain ⟨j, hj⟩ := mem_regroupB_old hs hxB
      exact Set.disjoint_left.mp (hABold i j) hi hj
  have hAC : ∀ r s : Fin 3, Disjoint (A' r) (C' s) := fun r s =>
    Set.disjoint_left.mpr fun _ hxA hxC => by
      obtain ⟨i, hi⟩ := mem_regroupA_old hs hxA
      obtain ⟨j, hj⟩ := mem_regroupC_old hxC
      exact Set.disjoint_left.mp (hACold i j) hi hj
  have hBC : ∀ r s : Fin 3, Disjoint (B' r) (C' s) := fun r s =>
    Set.disjoint_left.mpr fun _ hxB hxC => by
      obtain ⟨i, hi⟩ := mem_regroupB_old hs hxB
      obtain ⟨j, hj⟩ := mem_regroupC_old hxC
      exact Set.disjoint_left.mp (hBCold i j) hi hj
  have hAA := pairwise_disjoint_regroup_family hAAold hs.P_subset_A (fun _ => Set.sdiff_subset)
    (fun _ => disjoint_sdiff_self_right)
  have hBB := pairwise_disjoint_regroup_family hBBold hs.Q_subset_B (fun _ => Set.sdiff_subset)
    (fun _ => disjoint_sdiff_self_right)
  have hCC := pairwise_disjoint_regroup_family hCCold primeRungInteriors_subset
    otherRungInteriors_subset (disjoint_primeRungInteriors_otherRungInteriors hH hs)
  have heven : ∃ p : List V, IsRungOfHyperprism G A' B' C' 0 p ∧ Even (pathLength p) := by
    obtain ⟨a, ha⟩ := hP0
    obtain ⟨p, b, hp, hb⟩ := exists_rung_prime_of_mem_P hH hs ha
    have ⟨_, _, hppath, _⟩ := hp
    refine ⟨p, ⟨a, b, ?_, ?_, hppath, ?_⟩, rung_even hG hH hp⟩
    · simp only [A', regroupA, ↓reduceIte]; exact ha
    · simp only [B', regroupB, ↓reduceIte]; exact hb
    · intro z hz
      simp only [C', regroupC, ↓reduceIte]
      exact ⟨p, a, b, hp, ha, hb, hz⟩
  exact ⟨nonempty_regroup hG hH hs hP0 hP12 hD, hAB, hAC, hBC, hAA, hBB, hCC,
    between_regroup hH hs hPA hQB, cover_regroup hH hs, heven⟩

end PaperLib.PerfectGraph
