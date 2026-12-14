/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A twist with four rungs is a knot

In a striation, two strips and two antistrips can form a twist. This file shows that any rung of
each strip and any antirung of each antistrip then form a knot, after reversing some of the four
lists. It also records how reversing a strip or antistrip changes parallel and co-parallel pairs.

## Main results

* `isKnot_of_parallel_config`: the oriented case
* `exists_knot_of_twist`: a twist gives a knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Membership in the tail of a repetition-free list -/

/-- An element lies in the tail of a duplicate-free list with head `u` if and only if it belongs
to the list and differs from `u`. -/
private theorem mem_tail_iff_of_nodup {l : List V} (hnd : l.Nodup) {x u : V}
    (hh : l.head? = some u) : x ∈ l.tail ↔ (x ∈ l ∧ x ≠ u) := by
  cases l with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.nodup_cons] at hnd
    simp only [List.tail_cons, List.mem_cons]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun h => hnd.1 (h ▸ hx)⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1

/-! ### Vertices of a rung -/

/-- Every vertex of a path with named ends is one of the two ends or an interior vertex. -/
private theorem mem_ends_or_interior {G : SimpleGraph V} {C : Set V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hint : ∀ v ∈ interior p, v ∈ C)
    {u : V} (hu : u ∈ p) : u = a ∨ u = b ∨ u ∈ C := by
  by_cases h1 : u = a
  · exact Or.inl h1
  by_cases h2 : u = b
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (hint u ((mem_interior_iff_of_pathFrom hp).mpr ⟨hu, h1, h2⟩)))

/-- Repackaging of `IsSRung G (A, C, B) p`: the ends, and the trichotomy every vertex of the
rung satisfies. -/
theorem isSRung_trichotomy {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsSRung G (A, C, B) p) :
    ∃ a b : V, IsPathFrom G p a b ∧ a ∈ A ∧ b ∈ B ∧
      (∀ u ∈ p, u = a ∨ u = b ∨ u ∈ C) := by
  obtain ⟨a, b, hpath, ha, hb, _, _, hint⟩ := h
  exact ⟨a, b, hpath, ha, hb, fun u hu => mem_ends_or_interior hpath hint hu⟩

/-- **Every vertex of an `S`-rung lies in `V(S)`.** -/
theorem mem_stripVertices_of_isSRung {G : SimpleGraph V} {S : Set V × Set V × Set V}
    {p : List V} (h : IsSRung G S p) {u : V} (hu : u ∈ p) : u ∈ stripVertices S := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨a, b, _, ha, hb, htri⟩ := isSRung_trichotomy h
  simp only [stripVertices, Set.mem_union]
  rcases htri u hu with rfl | rfl | h'
  · exact Or.inl (Or.inl ha)
  · exact Or.inl (Or.inr hb)
  · exact Or.inr h'

/-! ### Reversing a strip -/

/-- Reversing a strip twice gives the strip back. -/
@[simp] theorem reverseStrip_reverseStrip (S : Set V × Set V × Set V) :
    reverseStrip (reverseStrip S) = S := by
  obtain ⟨A, C, B⟩ := S; rfl

/-- Reversing a strip does not change its vertex set. -/
@[simp] theorem stripVertices_reverseStrip (S : Set V × Set V × Set V) :
    stripVertices (reverseStrip S) = stripVertices S := by
  obtain ⟨A, C, B⟩ := S
  simp only [reverseStrip, stripVertices]
  ext v
  simp only [Set.mem_union]
  tauto

/-- **Reversing a strip swaps the roles of the two end-sets**: the rungs of the reversed strip
are the reversed rungs. -/
theorem isSRung_reverse {G : SimpleGraph V} {S : Set V × Set V × Set V} {p : List V}
    (h : IsSRung G S p) : IsSRung G (reverseStrip S) p.reverse := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨a, b, hpath, ha, hb, htail, hdrop, hint⟩ := h
  have hnd : p.Nodup := hpath.1.nodup
  have hne : p ≠ [] := hpath.1.ne_nil
  have hndr : p.reverse.Nodup := by simpa using hnd
  have hner : p.reverse ≠ [] := by simpa using hne
  have hlast : p.getLast hne = b := by
    have := List.getLast?_eq_some_getLast (l := p) hne
    rw [hpath.2.2] at this
    exact (Option.some.injEq _ _ ▸ this).symm
  have hrhead : p.reverse.head? = some b := by rw [List.head?_reverse]; exact hpath.2.2
  have hrlast : p.reverse.getLast hner = a := by
    have h1 : p.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact hpath.2.1
    have := List.getLast?_eq_some_getLast (l := p.reverse) hner
    rw [h1] at this
    exact (Option.some.injEq _ _ ▸ this).symm
  refine ⟨b, a, isPathFrom_reverse hpath, hb, ha, ?_, ?_, ?_⟩
  · -- no later vertex of `p.reverse` lies in `B`
    intro v hv
    obtain ⟨hv1, hv2⟩ := (mem_tail_iff_of_nodup hndr hrhead).mp hv
    refine hdrop v ((mem_dropLast_iff hnd hne).mpr ⟨List.mem_reverse.mp hv1, ?_⟩)
    rw [hlast]; exact hv2
  · -- no earlier vertex of `p.reverse` lies in `A`
    intro v hv
    obtain ⟨hv1, hv2⟩ := (mem_dropLast_iff hndr hner).mp hv
    rw [hrlast] at hv2
    exact htail v ((mem_tail_iff_of_nodup hnd hpath.2.1).mpr ⟨List.mem_reverse.mp hv1, hv2⟩)
  · -- the interior is reversal-invariant
    intro v hv
    exact hint v (mem_interior_reverse.mp hv)

/-- The reverse of a strip is a strip. -/
theorem isStrip_reverseStrip {G : SimpleGraph V} {S : Set V × Set V × Set V}
    (h : IsStrip G S) : IsStrip G (reverseStrip S) := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨hAB, hAC, hBC, hA, hB, hcov⟩ := h
  refine ⟨hAB.symm, hBC, hAC, hB, hA, ?_⟩
  intro v hv
  have hv' : v ∈ A ∪ B ∪ C := by
    simp only [Set.mem_union] at hv ⊢; tauto
  obtain ⟨p, hp, hvp⟩ := hcov v hv'
  exact ⟨p.reverse, by simpa [reverseStrip] using isSRung_reverse hp,
    List.mem_reverse.mpr hvp⟩

/-- The reverse of an antistrip is an antistrip. -/
theorem isAntistrip_reverseStrip {G : SimpleGraph V} {T : Set V × Set V × Set V}
    (h : IsAntistrip G T) : IsAntistrip G (reverseStrip T) := isStrip_reverseStrip h

/-! ### Parallel and co-parallel under reversal -/

/-- Reversing the **strip** toggles parallel and co-parallel. -/
theorem parallel_reverseStrip_left {G : SimpleGraph V} (S T : Set V × Set V × Set V) :
    ParallelStripAntistrip G (reverseStrip S) T ↔ CoParallel G S T := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨X, Z, Y⟩ := T
  simp only [reverseStrip, CoParallel, ParallelStripAntistrip]
  tauto

/-- Reversing the **antistrip** toggles parallel and co-parallel; this direction is the
definition of `CoParallel`. -/
theorem parallel_reverseStrip_right {G : SimpleGraph V} (S T : Set V × Set V × Set V) :
    ParallelStripAntistrip G S (reverseStrip T) ↔ CoParallel G S T := Iff.rfl

/-- Reversing the antistrip turns a co-parallel pair into a parallel pair. -/
theorem coParallel_reverseStrip_right {G : SimpleGraph V} (S T : Set V × Set V × Set V) :
    CoParallel G S (reverseStrip T) ↔ ParallelStripAntistrip G S T := by
  rw [CoParallel, reverseStrip_reverseStrip]

/-- Reversing the strip turns a co-parallel pair into a parallel pair. -/
theorem coParallel_reverseStrip_left {G : SimpleGraph V} (S T : Set V × Set V × Set V) :
    CoParallel G (reverseStrip S) T ↔ ParallelStripAntistrip G S T := by
  rw [CoParallel, parallel_reverseStrip_left, coParallel_reverseStrip_right]

/-! ### Reading off the edges and nonedges of a parallel pair

These two lemmas are used three times in the parallel orientation and once, with `X` and `Y`
exchanged, in the co-parallel orientation to form the twisted clause of `IsKnot`. -/

/-- For a rung `a-p-b` of `S = (A, C, B)` parallel to the antistrip `(X, Z, Y)` with `x ∈ X`,
`y ∈ Y`: `ax` is an edge because `A` is complete to `X ∪ Z`; `by` is an edge because `B` is
complete to `Y ∪ Z`; `ay` is a nonedge because `Y` is anticomplete to `A ∪ C`; `bx` is a
nonedge because `X` is anticomplete to `B ∪ C`; and an interior vertex of `p` lies in `C`,
which both `X` and `Y` are anticomplete to. -/
private theorem edges_of_parallel {G : SimpleGraph V} {A C B X Z Y : Set V}
    {p : List V} {a b x y : V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hXY : Disjoint X Y)
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ X) (hy : y ∈ Y)
    (htri : ∀ u ∈ p, u = a ∨ u = b ∨ u ∈ C)
    (cA : G.IsCompleteBetween A (X ∪ Z)) (cB : G.IsCompleteBetween B (Y ∪ Z))
    (aX : G.IsAntiCompleteBetween X (B ∪ C)) (aY : G.IsAntiCompleteBetween Y (A ∪ C))
    (u : V) (hu : u ∈ p) (w : V) (hw : w = x ∨ w = y) :
    (G.Adj u w ↔ ((u = a ∧ w = x) ∨ (u = b ∧ w = y))) := by
  have hab : a ≠ b := fun h => Set.disjoint_left.mp hAB ha (h ▸ hb)
  have hxy : x ≠ y := fun h => Set.disjoint_left.mp hXY hx (h ▸ hy)
  have hCa : ∀ {v : V}, v ∈ C → v ≠ a := fun hv h =>
    Set.disjoint_right.mp hAC hv (h ▸ ha)
  have hCb : ∀ {v : V}, v ∈ C → v ≠ b := fun hv h =>
    Set.disjoint_right.mp hBC hv (h ▸ hb)
  rcases hw with rfl | rfl
  · -- `w = x`
    rcases htri u hu with rfl | rfl | huC
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => cA ha (Set.mem_union_left Z hx)⟩
    · refine ⟨fun hadj => absurd hadj (fun h => aX hx (Set.mem_union_left C hb) h.symm), ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm hab
      · exact absurd h hxy
    · refine ⟨fun hadj =>
        absurd hadj (fun h => aX hx (Set.mem_union_right B huC) h.symm), ?_⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h (hCa huC)
      · exact absurd h (hCb huC)
  · -- `w = y`
    rcases htri u hu with rfl | rfl | huC
    · refine ⟨fun hadj => absurd hadj (fun h => aY hy (Set.mem_union_left C ha) h.symm), ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h.symm hxy
      · exact absurd h hab
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cB hb (Set.mem_union_left Z hy)⟩
    · refine ⟨fun hadj =>
        absurd hadj (fun h => aY hy (Set.mem_union_right A huC) h.symm), ?_⟩
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h (hCa huC)
      · exact absurd h (hCb huC)

/-- For an antirung `x-q-y` of `(X, Z, Y)` and a strip `(A, C, B)` parallel to it: `a` is complete
to `X ∪ Z`, which contains `x` and the whole interior of `q`, and `a` is non-adjacent to `y`;
`b` is complete to `Y ∪ Z` and non-adjacent to `x`. -/
private theorem nonedges_of_parallel {G : SimpleGraph V} {A C B X Z Y : Set V}
    {q : List V} {a b x y : V}
    (hAB : Disjoint A B) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ X) (hy : y ∈ Y)
    (htri : ∀ u ∈ q, u = x ∨ u = y ∨ u ∈ Z)
    (cA : G.IsCompleteBetween A (X ∪ Z)) (cB : G.IsCompleteBetween B (Y ∪ Z))
    (aX : G.IsAntiCompleteBetween X (B ∪ C)) (aY : G.IsAntiCompleteBetween Y (A ∪ C))
    (u : V) (hu : u ∈ q) (w : V) (hw : w = a ∨ w = b) :
    (¬ G.Adj u w ↔ ((w = a ∧ u = y) ∨ (w = b ∧ u = x))) := by
  have hab : a ≠ b := fun h => Set.disjoint_left.mp hAB ha (h ▸ hb)
  have hxy : x ≠ y := fun h => Set.disjoint_left.mp hXY hx (h ▸ hy)
  have hZx : ∀ {v : V}, v ∈ Z → v ≠ x := fun hv h =>
    Set.disjoint_right.mp hXZ hv (h ▸ hx)
  have hZy : ∀ {v : V}, v ∈ Z → v ≠ y := fun hv h =>
    Set.disjoint_right.mp hYZ hv (h ▸ hy)
  rcases hw with rfl | rfl
  · -- `w = a`
    rcases htri u hu with rfl | rfl | huZ
    · refine ⟨fun hn => absurd (cA ha (Set.mem_union_left Z hx)).symm hn, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h hxy
      · exact absurd h hab
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => aY hy (Set.mem_union_left C ha)⟩
    · refine ⟨fun hn => absurd (cA ha (Set.mem_union_right X huZ)).symm hn, ?_⟩
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (hZy huZ)
      · exact absurd h hab
  · -- `w = b`
    rcases htri u hu with rfl | rfl | huZ
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => aX hx (Set.mem_union_left C hb)⟩
    · refine ⟨fun hn => absurd (cB hb (Set.mem_union_left Z hy)).symm hn, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hab.symm
      · exact absurd h hxy.symm
    · refine ⟨fun hn => absurd (cB hb (Set.mem_union_right Y huZ)).symm hn, ?_⟩
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hab.symm
      · exact absurd h (hZx huZ)

/-- Set-membership wrapper around `edges_of_parallel`. -/
private theorem edges_of_parallel_pair {G : SimpleGraph V} {A C B X Z Y : Set V}
    {p : List V} {a b x y : V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hXY : Disjoint X Y)
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ X) (hy : y ∈ Y)
    (htri : ∀ u ∈ p, u = a ∨ u = b ∨ u ∈ C)
    (cA : G.IsCompleteBetween A (X ∪ Z)) (cB : G.IsCompleteBetween B (Y ∪ Z))
    (aX : G.IsAntiCompleteBetween X (B ∪ C)) (aY : G.IsAntiCompleteBetween Y (A ∪ C)) :
    ∀ u ∈ p, ∀ w ∈ ({x, y} : Set V),
      (G.Adj u w ↔ ((u = a ∧ w = x) ∨ (u = b ∧ w = y))) := fun u hu w hw =>
  edges_of_parallel hAB hAC hBC hXY ha hb hx hy htri cA cB aX aY u hu w
    (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw)

/-- Set-membership wrapper around `nonedges_of_parallel`. -/
private theorem nonedges_of_parallel_pair {G : SimpleGraph V} {A C B X Z Y : Set V}
    {q : List V} {a b x y : V}
    (hAB : Disjoint A B) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ X) (hy : y ∈ Y)
    (htri : ∀ u ∈ q, u = x ∨ u = y ∨ u ∈ Z)
    (cA : G.IsCompleteBetween A (X ∪ Z)) (cB : G.IsCompleteBetween B (Y ∪ Z))
    (aX : G.IsAntiCompleteBetween X (B ∪ C)) (aY : G.IsAntiCompleteBetween Y (A ∪ C)) :
    ∀ u ∈ q, ∀ w ∈ ({a, b} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = y) ∨ (w = b ∧ u = x))) := fun u hu w hw =>
  nonedges_of_parallel hAB hXY hXZ hYZ ha hb hx hy htri cA cB aX aY u hu w
    (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw)

/-! ### The oriented case -/

/-- Let `S₁, S₂` be disjoint strips and `T₁, T₂` disjoint antistrips, all four pairwise disjoint,
with `S₁` and `S₂` parallel to `T₁`, and `S₁` parallel and `S₂` co-parallel to `T₂`. Then any rungs
`P₁, P₂` of the strips and antirungs `Q₁, Q₂` of the antistrips form a knot. -/
theorem isKnot_of_parallel_config {G : SimpleGraph V}
    {S₁ S₂ T₁ T₂ : Set V × Set V × Set V} {P₁ P₂ Q₁ Q₂ : List V}
    (hS₁ : IsStrip G S₁) (hS₂ : IsStrip G S₂)
    (hT₁ : IsAntistrip G T₁) (hT₂ : IsAntistrip G T₂)
    (hdisjS : Disjoint (stripVertices S₁) (stripVertices S₂))
    (hdisjT : Disjoint (stripVertices T₁) (stripVertices T₂))
    (hdisj11 : Disjoint (stripVertices S₁) (stripVertices T₁))
    (hdisj12 : Disjoint (stripVertices S₁) (stripVertices T₂))
    (hdisj21 : Disjoint (stripVertices S₂) (stripVertices T₁))
    (hdisj22 : Disjoint (stripVertices S₂) (stripVertices T₂))
    (hSanti : G.IsAntiCompleteBetween (stripVertices S₁) (stripVertices S₂))
    (hTcomp : G.IsCompleteBetween (stripVertices T₁) (stripVertices T₂))
    (h11 : ParallelStripAntistrip G S₁ T₁)
    (h12 : ParallelStripAntistrip G S₁ T₂)
    (h21 : ParallelStripAntistrip G S₂ T₁)
    (h22 : CoParallel G S₂ T₂)
    (hP₁ : IsSRung G S₁ P₁) (hP₂ : IsSRung G S₂ P₂)
    (hQ₁ : IsSRung Gᶜ T₁ Q₁) (hQ₂ : IsSRung Gᶜ T₂ Q₂)
    (hlP₁ : 1 ≤ pathLength P₁) (hlP₂ : 1 ≤ pathLength P₂)
    (hlQ₁ : 1 ≤ pathLength Q₁) (hlQ₂ : 1 ≤ pathLength Q₂) :
    IsKnot G P₁ P₂ Q₁ Q₂ := by
  have memP₁ : ∀ u ∈ P₁, u ∈ stripVertices S₁ := fun _ => mem_stripVertices_of_isSRung hP₁
  have memP₂ : ∀ u ∈ P₂, u ∈ stripVertices S₂ := fun _ => mem_stripVertices_of_isSRung hP₂
  have memQ₁ : ∀ u ∈ Q₁, u ∈ stripVertices T₁ := fun _ => mem_stripVertices_of_isSRung hQ₁
  have memQ₂ : ∀ u ∈ Q₂, u ∈ stripVertices T₂ := fun _ => mem_stripVertices_of_isSRung hQ₂
  have dP₁P₂ : ∀ v ∈ P₁, v ∉ P₂ := fun v hv hv' =>
    Set.disjoint_left.mp hdisjS (memP₁ v hv) (memP₂ v hv')
  have dP₁Q₁ : ∀ v ∈ P₁, v ∉ Q₁ := fun v hv hv' =>
    Set.disjoint_left.mp hdisj11 (memP₁ v hv) (memQ₁ v hv')
  have dP₁Q₂ : ∀ v ∈ P₁, v ∉ Q₂ := fun v hv hv' =>
    Set.disjoint_left.mp hdisj12 (memP₁ v hv) (memQ₂ v hv')
  have dP₂Q₁ : ∀ v ∈ P₂, v ∉ Q₁ := fun v hv hv' =>
    Set.disjoint_left.mp hdisj21 (memP₂ v hv) (memQ₁ v hv')
  have dP₂Q₂ : ∀ v ∈ P₂, v ∉ Q₂ := fun v hv hv' =>
    Set.disjoint_left.mp hdisj22 (memP₂ v hv) (memQ₂ v hv')
  have dQ₁Q₂ : ∀ v ∈ Q₁, v ∉ Q₂ := fun v hv hv' =>
    Set.disjoint_left.mp hdisjT (memQ₁ v hv) (memQ₂ v hv')
  have hanti : G.IsAntiCompleteBetween {v : V | v ∈ P₁} {v : V | v ∈ P₂} :=
    fun u hu w hw => hSanti (memP₁ u hu) (memP₂ w hw)
  have hcomp : G.IsCompleteBetween {v : V | v ∈ Q₁} {v : V | v ∈ Q₂} :=
    fun u hu w hw => hTcomp (memQ₁ u hu) (memQ₂ w hw)
  clear hdisjS hdisjT hdisj11 hdisj12 hdisj21 hdisj22 hSanti hTcomp memP₁ memP₂ memQ₁ memQ₂
  obtain ⟨A₁, C₁, B₁⟩ := S₁; obtain ⟨A₂, C₂, B₂⟩ := S₂
  obtain ⟨X₁, Z₁, Y₁⟩ := T₁; obtain ⟨X₂, Z₂, Y₂⟩ := T₂
  obtain ⟨a₁, b₁, hpa₁, ha₁, hb₁, tri₁⟩ := isSRung_trichotomy hP₁
  obtain ⟨a₂, b₂, hpa₂, ha₂, hb₂, tri₂⟩ := isSRung_trichotomy hP₂
  obtain ⟨x₁, y₁, hqa₁, hx₁, hy₁, triq₁⟩ := isSRung_trichotomy hQ₁
  obtain ⟨x₂, y₂, hqa₂, hx₂, hy₂, triq₂⟩ := isSRung_trichotomy hQ₂
  obtain ⟨hAB₁, hAC₁, hBC₁, -, -, -⟩ := hS₁
  obtain ⟨hAB₂, hAC₂, hBC₂, -, -, -⟩ := hS₂
  obtain ⟨hXY₁, hXZ₁, hYZ₁, -, -, -⟩ := hT₁
  obtain ⟨hXY₂, hXZ₂, hYZ₂, -, -, -⟩ := hT₂
  obtain ⟨⟨cA₁, cB₁⟩, ⟨aX₁, aY₁⟩⟩ := h11
  obtain ⟨⟨cA₁', cB₁'⟩, ⟨aX₂', aY₂'⟩⟩ := h12
  obtain ⟨⟨cA₂, cB₂⟩, ⟨aX₁', aY₁'⟩⟩ := h21
  simp only [CoParallel, reverseStrip] at h22
  obtain ⟨⟨cA₂', cB₂'⟩, ⟨aY₂'', aX₂''⟩⟩ := h22
  have triq₂' : ∀ u ∈ Q₂, u = y₂ ∨ u = x₂ ∨ u ∈ Z₂ := fun u hu => by
    rcases triq₂ u hu with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  exact ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hpa₁, hpa₂, hqa₁, hqa₂,
    dP₁P₂, dP₁Q₁, dP₁Q₂, dP₂Q₁, dP₂Q₂, dQ₁Q₂, hlP₁, hlP₂, hlQ₁, hlQ₂, hanti, hcomp,
    edges_of_parallel_pair hAB₁ hAC₁ hBC₁ hXY₁ ha₁ hb₁ hx₁ hy₁ tri₁ cA₁ cB₁ aX₁ aY₁,
    edges_of_parallel_pair hAB₁ hAC₁ hBC₁ hXY₂ ha₁ hb₁ hx₂ hy₂ tri₁ cA₁' cB₁' aX₂' aY₂',
    edges_of_parallel_pair hAB₂ hAC₂ hBC₂ hXY₁ ha₂ hb₂ hx₁ hy₁ tri₂ cA₂ cB₂ aX₁' aY₁',
    fun u hu w hw => edges_of_parallel hAB₂ hAC₂ hBC₂ hXY₂.symm ha₂ hb₂ hy₂ hx₂ tri₂
      cA₂' cB₂' aY₂'' aX₂'' u hu w
      (Or.symm (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hw)),
    nonedges_of_parallel_pair hAB₁ hXY₁ hXZ₁ hYZ₁ ha₁ hb₁ hx₁ hy₁ triq₁ cA₁ cB₁ aX₁ aY₁,
    nonedges_of_parallel_pair hAB₁ hXY₂ hXZ₂ hYZ₂ ha₁ hb₁ hx₂ hy₂ triq₂ cA₁' cB₁' aX₂' aY₂',
    nonedges_of_parallel_pair hAB₂ hXY₁ hXZ₁ hYZ₁ ha₂ hb₂ hx₁ hy₁ triq₁ cA₂ cB₂ aX₁' aY₁',
    nonedges_of_parallel_pair hAB₂ hXY₂.symm hYZ₂ hXZ₂ ha₂ hb₂ hy₂ hx₂ triq₂' cA₂' cB₂' aY₂'' aX₂''⟩

/-! ### The form a striation hands you -/

/-- When `S₁, S₂` agree on `T₁` and disagree on `T₂`, reversing at most `Q₁` and `Q₂` produces a
knot. -/
private theorem exists_knot_of_agree_first {G : SimpleGraph V}
    {S₁ S₂ T₁ T₂ : Set V × Set V × Set V} {P₁ P₂ Q₁ Q₂ : List V}
    (hS₁ : IsStrip G S₁) (hS₂ : IsStrip G S₂)
    (hT₁ : IsAntistrip G T₁) (hT₂ : IsAntistrip G T₂)
    (hdisjS : Disjoint (stripVertices S₁) (stripVertices S₂))
    (hdisjT : Disjoint (stripVertices T₁) (stripVertices T₂))
    (hdisj11 : Disjoint (stripVertices S₁) (stripVertices T₁))
    (hdisj12 : Disjoint (stripVertices S₁) (stripVertices T₂))
    (hdisj21 : Disjoint (stripVertices S₂) (stripVertices T₁))
    (hdisj22 : Disjoint (stripVertices S₂) (stripVertices T₂))
    (hSanti : G.IsAntiCompleteBetween (stripVertices S₁) (stripVertices S₂))
    (hTcomp : G.IsCompleteBetween (stripVertices T₁) (stripVertices T₂))
    (hP₁ : IsSRung G S₁ P₁) (hP₂ : IsSRung G S₂ P₂)
    (hQ₁ : IsSRung Gᶜ T₁ Q₁) (hQ₂ : IsSRung Gᶜ T₂ Q₂)
    (hlP₁ : 1 ≤ pathLength P₁) (hlP₂ : 1 ≤ pathLength P₂)
    (hlQ₁ : 1 ≤ pathLength Q₁) (hlQ₂ : 1 ≤ pathLength Q₂)
    (hag : AgreeOn G S₁ S₂ T₁)
    (hdis : (ParallelStripAntistrip G S₁ T₂ ∧ CoParallel G S₂ T₂) ∨
      (CoParallel G S₁ T₂ ∧ ParallelStripAntistrip G S₂ T₂)) :
    ∃ Q₁' Q₂' : List V,
      (Q₁' = Q₁ ∨ Q₁' = Q₁.reverse) ∧ (Q₂' = Q₂ ∨ Q₂' = Q₂.reverse) ∧
      IsKnot G P₁ P₂ Q₁' Q₂' := by
  have app : ∀ (T₁' T₂' : Set V × Set V × Set V) (Q₁' Q₂' : List V),
      IsAntistrip G T₁' → IsAntistrip G T₂' →
      stripVertices T₁' = stripVertices T₁ → stripVertices T₂' = stripVertices T₂ →
      IsSRung Gᶜ T₁' Q₁' → IsSRung Gᶜ T₂' Q₂' →
      1 ≤ pathLength Q₁' → 1 ≤ pathLength Q₂' →
      ParallelStripAntistrip G S₁ T₁' → ParallelStripAntistrip G S₁ T₂' →
      ParallelStripAntistrip G S₂ T₁' → CoParallel G S₂ T₂' →
      IsKnot G P₁ P₂ Q₁' Q₂' := fun T₁' T₂' Q₁' Q₂' ht1 ht2 e1 e2 r1 r2 l1 l2 p11 p12 p21 p22 =>
    isKnot_of_parallel_config hS₁ hS₂ ht1 ht2 hdisjS (by rw [e1, e2]; exact hdisjT)
      (by rw [e1]; exact hdisj11) (by rw [e2]; exact hdisj12)
      (by rw [e1]; exact hdisj21) (by rw [e2]; exact hdisj22)
      hSanti (by rw [e1, e2]; exact hTcomp) p11 p12 p21 p22 hP₁ hP₂ r1 r2 hlP₁ hlP₂ l1 l2
  have rt1 := isAntistrip_reverseStrip hT₁
  have rt2 := isAntistrip_reverseStrip hT₂
  have rrQ₁ := isSRung_reverse hQ₁
  have rrQ₂ := isSRung_reverse hQ₂
  have rlQ₁ : 1 ≤ pathLength Q₁.reverse := by rwa [pathLength_reverse]
  have rlQ₂ : 1 ≤ pathLength Q₂.reverse := by rwa [pathLength_reverse]
  rcases hag with ⟨b11, b21⟩ | ⟨b11, b21⟩ <;> rcases hdis with ⟨b12, b22⟩ | ⟨b12, b22⟩
  · exact ⟨Q₁, Q₂, Or.inl rfl, Or.inl rfl,
      app T₁ T₂ Q₁ Q₂ hT₁ hT₂ rfl rfl hQ₁ hQ₂ hlQ₁ hlQ₂ b11 b12 b21 b22⟩
  · exact ⟨Q₁, Q₂.reverse, Or.inl rfl, Or.inr rfl,
      app T₁ (reverseStrip T₂) Q₁ Q₂.reverse hT₁ rt2 rfl (stripVertices_reverseStrip _)
        hQ₁ rrQ₂ hlQ₁ rlQ₂ b11 ((parallel_reverseStrip_right _ _).mpr b12)
        b21 ((coParallel_reverseStrip_right _ _).mpr b22)⟩
  · exact ⟨Q₁.reverse, Q₂, Or.inr rfl, Or.inl rfl,
      app (reverseStrip T₁) T₂ Q₁.reverse Q₂ rt1 hT₂ (stripVertices_reverseStrip _) rfl
        rrQ₁ hQ₂ rlQ₁ hlQ₂ ((parallel_reverseStrip_right _ _).mpr b11) b12
        ((parallel_reverseStrip_right _ _).mpr b21) b22⟩
  · exact ⟨Q₁.reverse, Q₂.reverse, Or.inr rfl, Or.inr rfl,
      app (reverseStrip T₁) (reverseStrip T₂) Q₁.reverse Q₂.reverse rt1 rt2
        (stripVertices_reverseStrip _) (stripVertices_reverseStrip _) rrQ₁ rrQ₂ rlQ₁ rlQ₂
        ((parallel_reverseStrip_right _ _).mpr b11) ((parallel_reverseStrip_right _ _).mpr b12)
        ((parallel_reverseStrip_right _ _).mpr b21) ((coParallel_reverseStrip_right _ _).mpr b22)⟩

/-- Let `(S, T)` be a striation in which `S i, S i'` and `T j, T j'` form a twist. Then for any
rungs `P₁, P₂` of `S i, S i'` and antirungs `Q₁, Q₂` of `T j, T j'`, some choice of these four
lists, each possibly reversed, forms a knot. -/
theorem exists_knot_of_twist {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {i i' : Fin m} {j j' : Fin n}
    (hii : i ≠ i') (hjj : j ≠ j')
    (htw : IsTwist G (S i) (S i') (T j) (T j'))
    {P₁ P₂ Q₁ Q₂ : List V}
    (hP₁ : IsSRung G (S i) P₁) (hP₂ : IsSRung G (S i') P₂)
    (hQ₁ : IsSRung Gᶜ (T j) Q₁) (hQ₂ : IsSRung Gᶜ (T j') Q₂) :
    ∃ P₁' P₂' Q₁' Q₂' : List V,
      (P₁' = P₁ ∨ P₁' = P₁.reverse) ∧ (P₂' = P₂ ∨ P₂' = P₂.reverse) ∧
      (Q₁' = Q₁ ∨ Q₁' = Q₁.reverse) ∧ (Q₂' = Q₂ ∨ Q₂' = Q₂.reverse) ∧
      IsKnot G P₁' P₂' Q₁' Q₂' := by
  obtain ⟨hstrip, hantis, hdS, hdT, hdST, hoddS, hoddT, -, -, hantic, hcompl, -, -, -⟩ := hL
  have oddPos : ∀ {k : ℕ}, Odd k → 1 ≤ k := by rintro k ⟨t, rfl⟩; omega
  have hlP₁ : 1 ≤ pathLength P₁ := oddPos (hoddS i P₁ hP₁)
  have hlP₂ : 1 ≤ pathLength P₂ := oddPos (hoddS i' P₂ hP₂)
  have hlQ₁ : 1 ≤ pathLength Q₁ := oddPos (hoddT j Q₁ hQ₁)
  have hlQ₂ : 1 ≤ pathLength Q₂ := oddPos (hoddT j' Q₂ hQ₂)
  have hSanti : G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S i')) := by
    rcases lt_trichotomy i i' with h | h | h
    · exact hantic i i' h
    · exact absurd h hii
    · exact (hantic i' i h).symm
  have hTcomp : G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j')) := by
    rcases lt_trichotomy j j' with h | h | h
    · exact hcompl j j' h
    · exact absurd h hjj
    · exact (hcompl j' j h).symm
  rcases htw with ⟨hag, hdis⟩ | ⟨hag, hdis⟩
  · obtain ⟨Q₁', Q₂', h1, h2, hknot⟩ := exists_knot_of_agree_first (hstrip i) (hstrip i')
      (hantis j) (hantis j') (hdS i i' hii) (hdT j j' hjj) (hdST i j) (hdST i j') (hdST i' j)
      (hdST i' j') hSanti hTcomp hP₁ hP₂ hQ₁ hQ₂ hlP₁ hlP₂ hlQ₁ hlQ₂ hag hdis
    exact ⟨P₁, P₂, Q₁', Q₂', Or.inl rfl, Or.inl rfl, h1, h2, hknot⟩
  · have hV := stripVertices_reverseStrip (S i')
    have hag' : AgreeOn G (S i) (reverseStrip (S i')) (T j) := by
      rcases hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, (parallel_reverseStrip_left _ _).mpr h2⟩
      · exact Or.inr ⟨h1, (coParallel_reverseStrip_left _ _).mpr h2⟩
    have hdis' : (ParallelStripAntistrip G (S i) (T j') ∧
        CoParallel G (reverseStrip (S i')) (T j')) ∨
        (CoParallel G (S i) (T j') ∧ ParallelStripAntistrip G (reverseStrip (S i')) (T j')) := by
      rcases hag with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, (coParallel_reverseStrip_left _ _).mpr h2⟩
      · exact Or.inr ⟨h1, (parallel_reverseStrip_left _ _).mpr h2⟩
    obtain ⟨Q₁', Q₂', h1, h2, hknot⟩ := exists_knot_of_agree_first (hstrip i)
      (isStrip_reverseStrip (hstrip i')) (hantis j) (hantis j') (hV.symm ▸ hdS i i' hii)
      (hdT j j' hjj) (hdST i j) (hdST i j') (hV.symm ▸ hdST i' j) (hV.symm ▸ hdST i' j')
      (hV.symm ▸ hSanti) hTcomp hP₁ (isSRung_reverse hP₂) hQ₁ hQ₂ hlP₁
      (by rwa [pathLength_reverse]) hlQ₁ hlQ₂ hag' hdis'
    exact ⟨P₁, P₂.reverse, Q₁', Q₂', Or.inl rfl, Or.inr rfl, h1, h2, hknot⟩

end PaperLib.PerfectGraph
