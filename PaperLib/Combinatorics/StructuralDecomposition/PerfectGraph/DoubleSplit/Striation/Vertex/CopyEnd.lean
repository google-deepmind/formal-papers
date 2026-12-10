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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.SingleVertexKnot
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.TwistThroughStrip
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that copies a rung end on all antistrips

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `f` be a vertex off a striation whose neighbours meet
at most one strip and contain no whole antirung. Let `u` on a rung `P` and `w` on an antirung be
nonadjacent neighbours of `f`. This file shows that `f` has the same neighbours on every antistrip
as one end of `P`, and has a neighbour on `P` other than that end. For each antistrip, a twist
through the strip of `P`, the antistrip of `w` and that antistrip gives a knot. The attachment
theorem for knots, applied to `{f}`, then says that `f` copies an end of `P` on both antirungs. The
antirung of `w` is used every time, so the copied end is the same for all antistrips.

## Main results

* `copy_one_end_on_all_antistrips`: one end is copied on every antistrip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Membership in a list is unchanged when the list is reversed. -/
private theorem mem_iff_of_rev {l l' : List V} (h : l' = l ∨ l' = l.reverse) (v : V) :
    v ∈ l' ↔ v ∈ l := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact List.mem_reverse

omit [Fintype V] [DecidableEq V] in
/-- Every strip contains at least one rung. -/
private theorem exists_rung {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (h : IsStrip G R) : ∃ p : List V, IsSRung G R p := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, -, -, ⟨a, ha⟩, -, hcov⟩ := h
  obtain ⟨p, hp, -⟩ := hcov a (Set.mem_union_left _ (Set.mem_union_left _ ha))
  exact ⟨p, hp⟩

omit [Fintype V] [DecidableEq V] in
/-- Two `IsPathFrom` witnesses for the same list have the same endpoints. -/
private theorem end_eq_of_same_path {G : SimpleGraph V} {p : List V} {a b c d : V}
    (h : IsPathFrom G p a b) (h' : IsPathFrom G p c d) : a = c ∧ b = d := by
  constructor
  · exact Option.some.inj (h.2.1.symm.trans h'.2.1)
  · exact Option.some.inj (h.2.2.symm.trans h'.2.2)

omit [DecidableEq V] [Fintype V] in
/-- Propagate an end-copying relation from one antirung to any antirung of another antistrip. -/
private theorem propagate_end_copy_to_antirung [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {f a b side : V} {i : Fin m} {jb jt : Fin n} {P Qb Qt : List V}
    (hG : IsBerge G)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (hL : IsStriation G S T)
    (hP : IsSRung G (S i) P) (hPab : IsPathFrom G P a b)
    (hsideab : side = a ∨ side = b)
    (hnear : ∃ p ∈ ({v : V | v ∈ P} \ {side} : Set V), G.Adj f p)
    (no_second : ∀ {i' : Fin m} (_hii' : i ≠ i') {R R' : List V},
      IsSRung G (S i') R → (R' = R ∨ R' = R.reverse) → ∀ z ∈ R', ¬ G.Adj f z)
    (outside_knot : ∀ {i' : Fin m} {j₁ j₂ : Fin n} {P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂' : List V},
      IsSRung G (S i') P₂ → IsSRung Gᶜ (T j₁) Q₁ → IsSRung Gᶜ (T j₂) Q₂ →
      (P₁' = P ∨ P₁' = P.reverse) → (P₂' = P₂ ∨ P₂' = P₂.reverse) →
      (Q₁' = Q₁ ∨ Q₁' = Q₁.reverse) → (Q₂' = Q₂ ∨ Q₂' = Q₂.reverse) →
      f ∉ ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪
        {v : V | v ∈ Q₂'} : Set V))
    (normalized_nonneighbor : ∀ {k : Fin n} {R R' : List V},
      IsSRung Gᶜ (T k) R → (R' = R ∨ R' = R.reverse) → ∃ z ∈ R', ¬ G.Adj f z)
    (hbt : jb ≠ jt) (hQb : IsSRung Gᶜ (T jb) Qb) (hQt : IsSRung Gᶜ (T jt) Qt)
    (hmatchb : ∀ z ∈ Qb, G.Adj f z ↔ G.Adj side z) :
    ∀ z ∈ Qt, G.Adj f z ↔ G.Adj side z := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨it, hiit, htwi⟩ := exists_twist_with_fixed_strip hL i hbt
  obtain ⟨Pt, hPt⟩ := exists_rung (hL.1 it)
  obtain ⟨P1, P2, Q1, Q2, rP1, rP2, rQ1, rQ2, hkn⟩ :=
    exists_knot_of_twist hL hiit hbt htwi hP hPt hQb hQt
  obtain ⟨c, d, c2, d2, x, y, x2, y2, hp1', hp2', hq1', hq2',
    -, -, -, -, -, -, lc, -, lx, -, -, -, EE, -, -, -, -, -, -, -⟩ := id hkn
  have hcd : c ≠ d := isPathFrom_ends_ne hp1' lc
  have hxy : x ≠ y := isPathFrom_ends_ne hq1' lx
  have hsidecd : side = c ∨ side = d := by
    rcases rP1 with rfl | rfl
    · have he := end_eq_of_same_path hp1' hPab
      rcases hsideab with rfl | rfl
      · exact Or.inl he.1.symm
      · exact Or.inr he.2.symm
    · have he := end_eq_of_same_path hp1' (isPathFrom_reverse hPab)
      rcases hsideab with rfl | rfl
      · exact Or.inr he.2.symm
      · exact Or.inl he.1.symm
  obtain ⟨p, hpP, hfp⟩ := hnear
  have hpP1 : p ∈ P1 := (mem_iff_of_rev rP1 p).mpr hpP.1
  have hxQ1 : x ∈ Q1 := (isPathFrom_ends_mem hq1').1
  have hyQ1 : y ∈ Q1 := (isPathFrom_ends_mem hq1').2
  have hbad1 : ∃ p ∈ P1, ∃ q ∈ Q1, G.Adj f p ∧ G.Adj f q ∧ ¬ G.Adj p q := by
    rcases hsidecd with hs | hs
    · refine ⟨p, hpP1, x, hxQ1, hfp, ?_, ?_⟩
      · exact (hmatchb x ((mem_iff_of_rev rQ1 x).mp hxQ1)).2
          (hs ▸ (EE c (isPathFrom_ends_mem hp1').1 x (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
      · intro hadj
        rcases (EE p hpP1 x (by simp)).1 hadj with ⟨hpc, -⟩ | ⟨hpd, hxy'⟩
        · exact hpP.2 (hpc.trans hs.symm)
        · exact hxy hxy'
    · refine ⟨p, hpP1, y, hyQ1, hfp, ?_, ?_⟩
      · exact (hmatchb y ((mem_iff_of_rev rQ1 y).mp hyQ1)).2
          (hs ▸ (EE d (isPathFrom_ends_mem hp1').2 y (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
      · intro hadj
        rcases (EE p hpP1 y (by simp)).1 hadj with ⟨hpc, hyx⟩ | ⟨hpd, -⟩
        · exact hxy hyx.symm
        · exact hpP.2 (hpd.trans hs.symm)
  have hres := singleton_forces_end_copy hG P1 P2 Q1 Q2
    c d c2 d2 x y x2 y2 f hkn hp1' hp2' hq1' hq2' hnoenl hnoover hnoovercompl
    (outside_knot hPt hQb hQt rP1 rP2 rQ1 rQ2) hbad1
    (no_second hiit hPt rP2) (normalized_nonneighbor hQb rQ1)
    (normalized_nonneighbor hQt rQ2)
  intro z hz
  have hzQ2 : z ∈ Q2 := (mem_iff_of_rev rQ2 z).mpr hz
  rcases hsidecd with hs | hs
  · rcases hres with ⟨-, hm⟩ | ⟨-, hm⟩
    · simpa only [hs] using hm z (Or.inr hzQ2)
    · have hfx : G.Adj f x := (hmatchb x ((mem_iff_of_rev rQ1 x).mp hxQ1)).2
          (hs ▸ (EE c (isPathFrom_ends_mem hp1').1 x (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
      have hdx : ¬ G.Adj d x := by
        intro hdx
        rcases (EE d (isPathFrom_ends_mem hp1').2 x (by simp)).1 hdx with
          ⟨hdc, -⟩ | ⟨-, hxy'⟩
        · exact hcd hdc.symm
        · exact hxy hxy'
      exact (hdx ((hm x (Or.inl hxQ1)).1 hfx)).elim
  · rcases hres with ⟨-, hm⟩ | ⟨-, hm⟩
    · have hfy : G.Adj f y := (hmatchb y ((mem_iff_of_rev rQ1 y).mp hyQ1)).2
          (hs ▸ (EE d (isPathFrom_ends_mem hp1').2 y (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
      have hcy : ¬ G.Adj c y := by
        intro hcy
        rcases (EE c (isPathFrom_ends_mem hp1').1 y (by simp)).1 hcy with
          ⟨-, hyx⟩ | ⟨hcd', -⟩
        · exact hxy hyx.symm
        · exact hcd hcd'
      exact (hcy ((hm y (Or.inl hyQ1)).1 hfy)).elim
    · simpa only [hs] using hm z (Or.inr hzQ2)

omit [Fintype V] [DecidableEq V] in
/-- A vertex outside a striation lies outside any knot formed from its rungs and antirungs. -/
private theorem notMem_knot_of_notMem_striation {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (hfL : f ∉ striationVertices S T) {i i' : Fin m} {j₁ j₂ : Fin n}
    {P P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂' : List V}
    (hP : IsSRung G (S i) P) (hP₂ : IsSRung G (S i') P₂)
    (hQ₁ : IsSRung Gᶜ (T j₁) Q₁) (hQ₂ : IsSRung Gᶜ (T j₂) Q₂)
    (rP₁ : P₁' = P ∨ P₁' = P.reverse) (rP₂ : P₂' = P₂ ∨ P₂' = P₂.reverse)
    (rQ₁ : Q₁' = Q₁ ∨ Q₁' = Q₁.reverse) (rQ₂ : Q₂' = Q₂ ∨ Q₂' = Q₂.reverse) :
    f ∉ ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪
      {v : V | v ∈ Q₂'} : Set V) := by
  intro hmem
  apply hfL
  rcases hmem with ((hp | hp) | hq) | hq
  · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i,
      mem_stripVertices_of_isSRung hP ((mem_iff_of_rev rP₁ f).mp hp)⟩)
  · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i',
      mem_stripVertices_of_isSRung hP₂ ((mem_iff_of_rev rP₂ f).mp hp)⟩)
  · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j₁,
      mem_stripVertices_of_isSRung hQ₁ ((mem_iff_of_rev rQ₁ f).mp hq)⟩)
  · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j₂,
      mem_stripVertices_of_isSRung hQ₂ ((mem_iff_of_rev rQ₂ f).mp hq)⟩)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `f` be off the striation `(S, T)`, suppose no
antirung lies inside the set `X` of neighbours of `f` in the striation, and suppose `X` meets at
most one strip. Let `P` be a rung from `a` to `b` of a strip, and `Q` an antirung of an antistrip.
If `u ∈ P` and `w ∈ Q` are nonadjacent neighbours of `f`, then for one end of `P`, say `a`, the
vertex `f` has a neighbour in `P` other than `a` and has the same neighbours as `a` on every
antistrip. -/
theorem copy_one_end_on_all_antistrips [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {f u w a b : V} {i : Fin m} {j : Fin n} {P Q : List V}
    (hG : IsBerge G)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (hL : IsStriation G S T) (hfL : f ∉ striationVertices S T)
    (hanti : ∀ (k : Fin n) (R : List V), IsSRung Gᶜ (T k) R →
      ∃ v ∈ R, v ∉ G.neighborSet f ∩ striationVertices S T)
    (hone : ∀ k k' : Fin m,
      ((G.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S k)).Nonempty →
      ((G.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S k')).Nonempty → k = k')
    (hP : IsSRung G (S i) P) (hPab : IsPathFrom G P a b)
    (hQ : IsSRung Gᶜ (T j) Q) (huP : u ∈ P) (hwQ : w ∈ Q)
    (hfu : G.Adj f u) (hfw : G.Adj f w) (huw : ¬ G.Adj u w) :
    ((∃ p ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj f p) ∧
      ∀ k : Fin n, ∀ z ∈ stripVertices (T k), (G.Adj f z ↔ G.Adj a z)) ∨
    ((∃ p ∈ ({v : V | v ∈ P} \ {b} : Set V), G.Adj f p) ∧
      ∀ k : Fin n, ∀ z ∈ stripVertices (T k), (G.Adj f z ↔ G.Adj b z)) := by
  have := Fintype.ofFinite V
  classical
  have hXi : ((G.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i)).Nonempty :=
    ⟨u, ⟨hfu, Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, mem_stripVertices_of_isSRung hP huP⟩)⟩,
      mem_stripVertices_of_isSRung hP huP⟩
  have no_second : ∀ {i' : Fin m} (_hii' : i ≠ i') {R R' : List V},
      IsSRung G (S i') R → (R' = R ∨ R' = R.reverse) → ∀ z ∈ R', ¬ G.Adj f z := by
    intro i' hii' R R' hR hrev z hz hadj
    have hzS : z ∈ stripVertices (S i') :=
      mem_stripVertices_of_isSRung hR ((mem_iff_of_rev hrev z).mp hz)
    exact hii' (hone i i' hXi
      ⟨z, ⟨hadj, Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i', hzS⟩)⟩, hzS⟩)
  have outside_knot := fun {i' j₁ j₂ P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂'} hP₂ hQ₁ hQ₂ rP₁ rP₂ rQ₁ rQ₂ =>
    notMem_knot_of_notMem_striation hfL hP (i' := i') (j₁ := j₁) (j₂ := j₂)
      (P₂ := P₂) (Q₁ := Q₁) (Q₂ := Q₂) (P₁' := P₁') (P₂' := P₂') (Q₁' := Q₁') (Q₂' := Q₂')
      hP₂ hQ₁ hQ₂ rP₁ rP₂ rQ₁ rQ₂
  have normalized_nonneighbor : ∀ {k : Fin n} {R R' : List V},
      IsSRung Gᶜ (T k) R → (R' = R ∨ R' = R.reverse) → ∃ z ∈ R', ¬ G.Adj f z := by
    intro k R R' hR hrev
    obtain ⟨z, hzR, hznot⟩ := hanti k R hR
    exact ⟨z, (mem_iff_of_rev hrev z).mpr hzR, fun hadj =>
      hznot ⟨hadj, Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨k, mem_stripVertices_of_isSRung hR hzR⟩)⟩⟩
  obtain ⟨hstrips, hantis, -, -, -, -, -, -, hn2, -⟩ := id hL
  obtain ⟨j', hjj'⟩ : ∃ j' : Fin n, j ≠ j' := by
    by_cases hj : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have : (j : ℕ) = 1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => hj (congrArg Fin.val h)⟩
  obtain ⟨Q', hQ'⟩ := exists_rung (hantis j' : IsStrip Gᶜ (T j'))
  obtain ⟨i', hii', htw⟩ := exists_twist_with_fixed_strip hL i hjj'
  obtain ⟨P₂, hP₂⟩ := exists_rung (hstrips i')
  obtain ⟨P₁n, P₂n, Q₁n, Q₂n, rP₁, rP₂, rQ₁, rQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htw hP hP₂ hQ hQ'
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂, -⟩ := id hknot
  have hfirst : (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a) := by
    rcases rP₁ with rfl | rfl
    · exact Or.inl (end_eq_of_same_path hp₁ hPab)
    · exact Or.inr (end_eq_of_same_path hp₁ (isPathFrom_reverse hPab))
  have hcopy0 := singleton_forces_end_copy hG P₁n P₂n Q₁n Q₂n
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ f hknot hp₁ hp₂ hq₁ hq₂ hnoenl hnoover hnoovercompl
    (outside_knot hP₂ hQ hQ' rP₁ rP₂ rQ₁ rQ₂)
    ⟨u, (mem_iff_of_rev rP₁ u).mpr huP, w, (mem_iff_of_rev rQ₁ w).mpr hwQ, hfu, hfw, huw⟩
    (no_second hii' hP₂ rP₂) (normalized_nonneighbor hQ rQ₁) (normalized_nonneighbor hQ' rQ₂)
  obtain ⟨side, hnear, hmatchQ, hmatchQ', hsideab⟩ : ∃ side : V,
      (∃ p ∈ ({v : V | v ∈ P} \ {side} : Set V), G.Adj f p) ∧
      (∀ z ∈ Q, G.Adj f z ↔ G.Adj side z) ∧ (∀ z ∈ Q', G.Adj f z ↔ G.Adj side z) ∧
      (side = a ∨ side = b) := by
    rcases hcopy0 with ⟨⟨p, hp, hadj⟩, hmatch⟩ | ⟨⟨p, hp, hadj⟩, hmatch⟩
    · exact ⟨a₁, ⟨p, ⟨(mem_iff_of_rev rP₁ p).mp hp.1, hp.2⟩, hadj⟩,
        fun z hz => hmatch z (Or.inl ((mem_iff_of_rev rQ₁ z).mpr hz)),
        fun z hz => hmatch z (Or.inr ((mem_iff_of_rev rQ₂ z).mpr hz)),
        hfirst.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
    · exact ⟨b₁, ⟨p, ⟨(mem_iff_of_rev rP₁ p).mp hp.1, hp.2⟩, hadj⟩,
        fun z hz => hmatch z (Or.inl ((mem_iff_of_rev rQ₁ z).mpr hz)),
        fun z hz => hmatch z (Or.inr ((mem_iff_of_rev rQ₂ z).mpr hz)),
        hfirst.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  have hall : ∀ k : Fin n, ∀ z ∈ stripVertices (T k), G.Adj f z ↔ G.Adj side z := by
    intro k z hz
    obtain ⟨-, -, -, -, -, hcov⟩ := hantis k
    obtain ⟨R, hR, hzR⟩ := hcov z hz
    by_cases hkj : k = j
    · subst k
      exact propagate_end_copy_to_antirung hG hnoenl hnoover hnoovercompl hL hP hPab hsideab hnear
        no_second outside_knot normalized_nonneighbor hjj'.symm hQ' hR hmatchQ' z hzR
    · exact propagate_end_copy_to_antirung hG hnoenl hnoover hnoovercompl hL hP hPab hsideab hnear
        no_second outside_knot normalized_nonneighbor (Ne.symm hkj) hQ hR hmatchQ z hzR
  rcases hsideab with rfl | rfl
  · exact Or.inl ⟨hnear, hall⟩
  · exact Or.inr ⟨hnear, hall⟩

end PaperLib.PerfectGraph
