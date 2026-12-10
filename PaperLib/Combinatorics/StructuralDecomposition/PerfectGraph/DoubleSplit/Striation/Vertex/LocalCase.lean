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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.AdjoinContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.CopyEnd
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that misses every antirung

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `(S, T)` be a maximal striation, let `f` be a vertex
off it, and let `X` be the set of neighbours of `f` in the striation. The vertex attachment theorem
for striations says that `X` is local or resolves the striation. This file proves the local case: if
no antirung lies inside `X`, then `X` is local. First, for every rung `P` and every antirung `Q`,
the set `X` meets `P` or misses a vertex of `Q`. Otherwise a twist through them gives a knot. After
taking complements we may assume, by the result on knots in Berge graphs, that the antipath has
length one, and then `f` closes an odd hole with the rung. Second, `X` meets at most one strip.
Otherwise two rungs that meet `X` give a knot that violates the attachment theorem for knots with `F
= {f}`. Last, the part of `X` in strips is complete to the part in antistrips. Otherwise `f` copies
one end of a rung on every antistrip, and adding `f` to that end gives a larger striation.

## Main definitions

* `MaximalStriationVertexHypotheses`: the hypotheses on `G`, the striation and `f`

## Main results

* `meets_rung_or_misses_antirung`: every rung is met or every antirung is missed
* `eq_of_neighbours_meet_strips`: at most one strip is met
* `neighbours_complete_strips_to_antistrips`: the two parts are complete
* `localForStriation_of_antirungs`: the neighbours are local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The hypothesis package -/

/-- The hypotheses on a vertex `f` and a striation `(S, T)`. The graph `G` is Berge, no
`K₄`-enlargement appears in `G` or its complement, neither `G` nor its complement has an
overshadowed appearance of `K₄`, `(S, T)` is a maximal striation, and `f` is not in it. -/
@[expose] def MaximalStriationVertexHypotheses (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (f : V) : Prop :=
  IsBerge Gx ∧
  (¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
    IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J')) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gx.induce K'),
    IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gxᶜ.induce K'),
    IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ) ∧
  MaximalStriation Gx S T ∧
  f ∉ striationVertices S T

omit [Fintype V] [DecidableEq V] in
/-- The hypotheses still hold when `G` is replaced by its complement and the strips and antistrips
are exchanged. -/
theorem MaximalStriationVertexHypotheses.compl {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (h : MaximalStriationVertexHypotheses Gx S T f) : MaximalStriationVertexHypotheses Gxᶜ T S
        f := by
  obtain ⟨hB, henl, hov, hovc, hmax, hf⟩ := h
  have hcc : Gxᶜᶜ = Gx := compl_compl Gx
  refine ⟨hB.compl, ?_, hovc, ?_,
    maximalStriation_compl hmax, ?_⟩
  · rintro ⟨k, J', hJ, hA⟩
    refine henl ⟨k, J', hJ, ?_⟩
    rcases hA with h | h
    · exact Or.inr h
    · exact Or.inl (hcc ▸ h)
  · rw [hcc]; exact hov
  · rwa [striationVertices_swap S T]

/-! ### Small pieces used by the claims -/

section Helpers

variable {V' : Type*}

/-- Membership does not see a reversal. -/
private theorem mem_iff_of_rev {l l' : List V'} (h : l' = l ∨ l' = l.reverse) (v : V') :
    v ∈ l' ↔ v ∈ l := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact List.mem_reverse

/-- Every vertex of a strip lies on a rung. -/
private theorem exists_rung_through {G : SimpleGraph V'} {S : Set V' × Set V' × Set V'}
    (h : IsStrip G S) {v : V'} (hv : v ∈ stripVertices S) :
    ∃ p : List V', IsSRung G S p ∧ v ∈ p := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨-, -, -, -, -, hcov⟩ := h
  exact hcov v hv

/-- A strip has at least one rung because its first end set is nonempty. -/
private theorem exists_rung {G : SimpleGraph V'} {S : Set V' × Set V' × Set V'}
    (h : IsStrip G S) : ∃ p : List V', IsSRung G S p := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨-, -, -, ⟨a, ha⟩, -, hcov⟩ := h
  obtain ⟨p, hp, -⟩ := hcov a (Set.mem_union_left _ (Set.mem_union_left _ ha))
  exact ⟨p, hp⟩

/-- Exchanging the two strips preserves being a twist. -/
private theorem isTwist_swap {G : SimpleGraph V'} {S₁ S₂ T₁ T₂ : Set V' × Set V' × Set V'}
    (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₂ S₁ T₁ T₂ := by
  simp only [IsTwist, AgreeOn] at h ⊢
  tauto

/-- Every pair of distinct strips forms a twist with some pair of distinct antistrips. -/
private theorem exists_twist_of_ne {G : SimpleGraph V'} {m n : ℕ}
    {S : Fin m → Set V' × Set V' × Set V'} {T : Fin n → Set V' × Set V' × Set V'}
    (hL : IsStriation G S T) {i i' : Fin m} (hii : i ≠ i') :
    ∃ j j' : Fin n, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htwS, -⟩ := hL
  rcases lt_trichotomy i i' with h | h | h
  · exact htwS i i' h
  · exact absurd h hii
  · obtain ⟨j, j', hjj, ht⟩ := htwS i' i h
    exact ⟨j, j', hjj, isTwist_swap ht⟩

/-- Given two covering predicates on `Fin n` with one mixed pair, every index has a partner. -/
private theorem twist_partner_abstract {n : ℕ} (Ag Ds : Fin n → Prop)
    (hcover : ∀ k, Ag k ∨ Ds k) {c d : Fin n} (hcd : c ≠ d)
    (htw : (Ag c ∧ Ds d) ∨ (Ag d ∧ Ds c)) (j : Fin n) :
    ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
  have main : ∀ c d : Fin n, c ≠ d → Ag c → Ds d →
      ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
    intro c d hcd hc hd
    by_cases hjd : j = d
    · refine ⟨c, ?_, Or.inr ⟨hc, by rw [hjd]; exact hd⟩⟩
      rw [hjd]; exact hcd.symm
    · rcases hcover j with hj | hj
      · exact ⟨d, hjd, Or.inl ⟨hj, hd⟩⟩
      · by_cases hjc : j = c
        · exact ⟨d, hjd, Or.inl ⟨by rw [hjc]; exact hc, hd⟩⟩
        · exact ⟨c, hjc, Or.inr ⟨hc, hj⟩⟩
  rcases htw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main c d hcd h1 h2
  · exact main d c hcd.symm h1 h2

/-- A path of length `1` is the two-element list of its ends. -/
private theorem eq_pair_of_pathLength_one {G : SimpleGraph V'} {p : List V'} {u v : V'}
    (h : IsPathFrom G p u v) (hl : pathLength p = 1) : p = [u, v] := by
  have hpos : 0 < p.length := path_length_pos h.1
  have h2 : p.length = 2 := by
    simp only [pathLength] at hl; omega
  obtain ⟨s, t, rfl⟩ := exists_eq_pair_of_length_eq_two h2
  have hs : s = u := by simpa using h.2.1
  have ht : t = v := by simpa using h.2.2
  rw [hs, ht]

/-- A vertex missing an odd path `P` and complete to a nonedge `Q` creates an odd hole. -/
private theorem odd_hole_contradiction {G : SimpleGraph V'} (hG : IsBerge G)
    {P Q : List V'} {a b x y g : V'}
    (hP : IsPathFrom G P a b) (hPodd : Odd (pathLength P)) (hPlen : 1 ≤ pathLength P)
    (hQeq : Q = [x, y]) (hxy : ¬ G.Adj x y) (hxyne : x ≠ y)
    (hE : ∀ u ∈ P, ∀ w ∈ ({x, y} : Set V'), (G.Adj u w ↔ ((u = a ∧ w = x) ∨ (u = b ∧ w = y))))
    (hPQ : ∀ v ∈ P, v ∉ Q)
    (hgP : ∀ v ∈ P, ¬ G.Adj g v) (hgQ : ∀ v ∈ Q, G.Adj g v) (hgnP : g ∉ P) : False := by
  have haP : a ∈ P := (isPathFrom_ends_mem hP).1
  have hbP : b ∈ P := (isPathFrom_ends_mem hP).2
  have hxQ : x ∈ Q := by rw [hQeq]; simp
  have hyQ : y ∈ Q := by rw [hQeq]; simp
  have hxP : x ∉ P := fun h => hPQ x h hxQ
  have hyP : y ∉ P := fun h => hPQ y h hyQ
  have hax : G.Adj a x := (hE a haP x (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)
  have hby : G.Adj b y := (hE b hbP y (by simp)).mpr (Or.inr ⟨rfl, rfl⟩)
  have hxother : ∀ z ∈ P, z ≠ a → ¬ G.Adj x z := by
    intro z hz hza hadj
    rcases (hE z hz x (by simp)).mp hadj.symm with ⟨h, -⟩ | ⟨-, h⟩
    · exact hza h
    · exact hxyne h
  have hyother : ∀ z ∈ P, z ≠ b → ¬ G.Adj y z := by
    intro z hz hzb hadj
    rcases (hE z hz y (by simp)).mp hadj.symm with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxyne h.symm
    · exact hzb h
  have hq : IsPathFrom G (x :: (P ++ [y])) x y :=
    isPathFrom_cons_concat hP hax.symm hby.symm hxy hxyne hxP hyP hxother hyother
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hglen : 2 ≤ pathLength (x :: (P ++ [y])) := by
    rw [pathLength_cons_append_singleton]; omega
  have hgx : G.Adj g x := hgQ x hxQ
  have hgy : G.Adj g y := hgQ y hyQ
  have hgnq : g ∉ (x :: (P ++ [y])) := by
    intro hmem
    have h' : g = x ∨ g ∈ P ∨ g = y := by simpa using hmem
    rcases h' with h | h | h
    · rw [h] at hgx; exact G.irrefl hgx
    · exact hgnP h
    · rw [h] at hgy; exact G.irrefl hgy
  have hint : ∀ z ∈ interior (x :: (P ++ [y])), ¬ G.Adj g z := by
    intro z hz
    have hzP : z ∈ P := by
      simp only [interior, List.tail_cons] at hz
      rwa [List.dropLast_concat] at hz
    exact hgP z hzP
  have hhole : IsHoleList G (g :: (x :: (P ++ [y]))) :=
    isHoleList_of_path_add_vertex hq hglen hgx hgy hgnq hint
  have hev := hG.even_of_isHoleList hhole
  rw [holeLength_cons g (by simp),
    pathLength_cons_append_singleton] at hev
  obtain ⟨t, ht⟩ := hev
  obtain ⟨k, hk⟩ := hPodd
  omega

end Helpers

/-! ### Rungs and antirungs -/

omit [DecidableEq V] [Fintype V] in
/-- A vertex `f` anticomplete to `P₁'` and complete to `Q₁'` contradicts a Berge knot. -/
private theorem false_of_vertex_anti_path_comp_antipath {Gx : SimpleGraph V} (hB : IsBerge Gx)
    {P₁' Q₁' : List V} {a₁ b₁ x₁ y₁ f : V}
    (hpa₁ : IsPathFrom Gx P₁' a₁ b₁) (hqa₁ : IsPathFrom Gxᶜ Q₁' x₁ y₁)
    (d1q1 : ∀ v ∈ P₁', v ∉ Q₁')
    (lP1 : 1 ≤ pathLength P₁') (lQ1 : 1 ≤ pathLength Q₁')
    (oP1 : Odd (pathLength P₁')) (oQ1 : Odd (pathLength Q₁'))
    (hE11 : ∀ u ∈ P₁', ∀ w ∈ ({x₁, y₁} : Set V),
      Gx.Adj u w ↔ (u = a₁ ∧ w = x₁) ∨ (u = b₁ ∧ w = y₁))
    (hN11 : ∀ u ∈ Q₁', ∀ w ∈ ({a₁, b₁} : Set V),
      ¬ Gx.Adj u w ↔ (w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))
    (hfP' : ∀ v ∈ P₁', ¬ Gx.Adj f v) (hfQ' : ∀ v ∈ Q₁', Gx.Adj f v)
    (hfnP : f ∉ P₁') (hfnQ : f ∉ Q₁')
    (hdich : pathLength P₁' = 1 ∨ pathLength Q₁' = 1) : False := by
  have ha₁P : a₁ ∈ P₁' := (isPathFrom_ends_mem hpa₁).1
  have hb₁P : b₁ ∈ P₁' := (isPathFrom_ends_mem hpa₁).2
  rcases hdich with hp1 | hq1
  · have hQrev : IsPathFrom Gxᶜ Q₁'.reverse y₁ x₁ := isPathFrom_reverse hqa₁
    have hPeq : P₁' = [a₁, b₁] := eq_pair_of_pathLength_one hpa₁ hp1
    have habadj : Gx.Adj a₁ b₁ := isPathFrom_ends_adj_of_length_one hpa₁ hp1
    refine odd_hole_contradiction (g := f) hB.compl hQrev ?_ ?_ hPeq ?_ habadj.ne ?_ ?_ ?_ ?_ ?_
    · rw [pathLength_reverse]; exact oQ1
    · rw [pathLength_reverse]; exact lQ1
    · exact fun h => ((SimpleGraph.compl_adj Gx a₁ b₁).mp h).2 habadj
    · intro u hu w hw
      have huQ : u ∈ Q₁' := List.mem_reverse.mp hu
      have hwP : w ∈ P₁' := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact ha₁P
        · exact hb₁P
      have hne : u ≠ w := fun h => d1q1 w hwP (by rw [← h]; exact huQ)
      constructor
      · intro h
        rcases (hN11 u huQ w hw).mp ((SimpleGraph.compl_adj Gx u w).mp h).2 with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
      · intro h
        refine (SimpleGraph.compl_adj Gx u w).mpr ⟨hne, (hN11 u huQ w hw).mpr ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
    · exact fun v hv hv' => d1q1 v hv' (List.mem_reverse.mp hv)
    · exact fun v hv h =>
        ((SimpleGraph.compl_adj Gx f v).mp h).2 (hfQ' v (List.mem_reverse.mp hv))
    · exact fun v hv => (SimpleGraph.compl_adj Gx f v).mpr
        ⟨fun h => hfnP (by rw [h]; exact hv), hfP' v hv⟩
    · exact fun h => hfnQ (List.mem_reverse.mp h)
  · have hQeq : Q₁' = [x₁, y₁] := eq_pair_of_pathLength_one hqa₁ hq1
    have hxyadj : Gxᶜ.Adj x₁ y₁ := isPathFrom_ends_adj_of_length_one hqa₁ hq1
    exact odd_hole_contradiction hB hpa₁ oP1 lP1 hQeq
      (fun h => ((SimpleGraph.compl_adj Gx x₁ y₁).mp hxyadj).2 h)
      ((SimpleGraph.compl_adj Gx x₁ y₁).mp hxyadj).1
      hE11 d1q1 hfP' hfQ' hfnP

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationVertexHypotheses`, let `X` be the set of neighbours of `f` in the
striation. For every rung `P` of a strip and every antirung `Q` of an antistrip, the set `X` meets
`P` or some vertex of `Q` is not in `X`. -/
theorem meets_rung_or_misses_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (hs : MaximalStriationVertexHypotheses Gx S T f) (i : Fin m) (j : Fin n) (P Q : List V)
    (hP : IsSRung Gx (S i) P) (hQ : IsSRung Gxᶜ (T j) Q) :
    (∃ v ∈ P, v ∈ Gx.neighborSet f ∩ striationVertices S T) ∨
      (∃ v ∈ Q, v ∉ Gx.neighborSet f ∩ striationVertices S T) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hB, -, -, -, hmax, hf⟩ := hs
  have hL : IsStriation Gx S T := hmax.1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  push Not at hc1 hc2
  have hfP : ∀ v ∈ P, ¬ Gx.Adj f v := by
    intro v hv hadj
    exact hc1 v hv ⟨hadj, mem_striationVertices_of_isSRung (T := T) hP hv⟩
  have hfQ : ∀ v ∈ Q, Gx.Adj f v := fun v hv => (hc2 v hv).1
  obtain ⟨hstrips, hantis, -, -, -, -, -, hm2, -, -, -, hpar, -⟩ := id hL
  obtain ⟨i', hii'⟩ : ∃ i' : Fin m, i ≠ i' := by
    by_cases h : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun hc => ?_⟩
      have h1 : (i : ℕ) = 1 := by rw [hc]
      omega
    · refine ⟨⟨0, by omega⟩, fun hc => ?_⟩
      have h1 : (i : ℕ) = 0 := by rw [hc]
      omega
  obtain ⟨c, d, hcd, htwcd⟩ := exists_twist_of_ne hL hii'
  have hcover : ∀ k : Fin n, AgreeOn Gx (S i) (S i') (T k) ∨
      ((ParallelStripAntistrip Gx (S i) (T k) ∧ CoParallel Gx (S i') (T k)) ∨
        (CoParallel Gx (S i) (T k) ∧ ParallelStripAntistrip Gx (S i') (T k))) := by
    intro k
    rcases hpar i k with h | h <;> rcases hpar i' k with h' | h' <;>
      simp only [AgreeOn] <;> tauto
  obtain ⟨j', hjj', htw⟩ :=
    twist_partner_abstract (fun k => AgreeOn Gx (S i) (S i') (T k))
      (fun k => (ParallelStripAntistrip Gx (S i) (T k) ∧ CoParallel Gx (S i') (T k)) ∨
        (CoParallel Gx (S i) (T k) ∧ ParallelStripAntistrip Gx (S i') (T k)))
      hcover hcd htwcd j
  obtain ⟨P₂, hP₂⟩ := exists_rung (hstrips i')
  obtain ⟨Q₂, hQ₂⟩ := exists_rung (hantis j')
  obtain ⟨P₁', P₂', Q₁', Q₂', rP₁, rP₂, rQ₁, rQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htw hP hP₂ hQ hQ₂
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hpa₁, -, hqa₁, -,
    -, d1q1, -, -, -, -, lP1, -, lQ1, -, -, -,
    hE11, -, -, -, hN11, -, -, -⟩ := id hknot
  obtain ⟨⟨oP1, -, oQ1, -⟩, hdich⟩ :=
    odd_and_short_of_isKnot Gx hB P₁' P₂' Q₁' Q₂' hknot
  exact false_of_vertex_anti_path_comp_antipath hB hpa₁ hqa₁ d1q1 lP1 lQ1 oP1 oQ1 hE11 hN11
    (fun v hv => hfP v ((mem_iff_of_rev rP₁ v).mp hv))
    (fun v hv => hfQ v ((mem_iff_of_rev rQ₁ v).mp hv))
    (fun h => hf (mem_striationVertices_of_isSRung (T := T) hP ((mem_iff_of_rev rP₁ f).mp h)))
    (fun h => hf (mem_striationVertices_of_isSRung' (S := S) hQ ((mem_iff_of_rev rQ₁ f).mp h)))
    (hdich.imp And.left And.left)

/-! ### At most one strip -/

omit [DecidableEq V] [Fintype V] in
/-- A vertex off a knot cannot be adjacent to vertices on both paths while missing a vertex on each
antipath. -/
private theorem false_of_vertex_meets_both_knot_paths [Finite V] {Gx : SimpleGraph V}
    (hB : IsBerge Gx)
    (henl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hov : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hovc : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    {P₁' P₂' Q₁' Q₂' : List V} (hknot : IsKnot Gx P₁' P₂' Q₁' Q₂')
    {f u u' v₁ v₂ : V}
    (hfnot : f ∉ ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪
      {v : V | v ∈ Q₂'} : Set V))
    (huP' : u ∈ P₁') (hu'P' : u' ∈ P₂') (huadj : Gx.Adj f u) (hu'adj : Gx.Adj f u')
    (hv₁Q' : v₁ ∈ Q₁') (hv₂Q' : v₂ ∈ Q₂') (hv₁n : ¬ Gx.Adj f v₁) (hv₂n : ¬ Gx.Adj f v₂) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hpa₁, hpa₂, hqa₁, hqa₂,
    -, -, -, -, -, -, -, -, -, -, hantiPP, hcompQQ, -⟩ := id hknot
  have hK : KnotInduces P₁' P₂' Q₁' Q₂'
      ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'}) := rfl
  have hFsub : ({f} : Set V) ⊆ ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪
      {v : V | v ∈ Q₂'} : Set V)ᶜ := by
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hfnot
  have hFconn : ConnectedSet Gx ({f} : Set V) := by
    intro z w
    have hzw : z = w :=
      Subtype.ext ((Set.mem_singleton_iff.mp z.2).trans (Set.mem_singleton_iff.mp w.2).symm)
    subst hzw; exact SimpleGraph.Reachable.refl z
  have huatt : u ∈ attachments Gx ({f} : Set V)
      ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'}) :=
    ⟨Or.inl (Or.inl (Or.inl huP')), f, rfl, huadj.symm⟩
  have hu'att : u' ∈ attachments Gx ({f} : Set V)
      ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'}) :=
    ⟨Or.inl (Or.inl (Or.inr hu'P')), f, rfl, hu'adj.symm⟩
  have hFattach : ¬ LocalForKnot Gx P₁' P₂' Q₁' Q₂'
      (attachments Gx ({f} : Set V)
        ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'})) := by
    rintro ⟨hd | hd, -, -, -⟩
    · exact Set.disjoint_left.mp hd huatt huP'
    · exact Set.disjoint_left.mp hd hu'att hu'P'
  have hout := attachment_outcomes_of_nonlocal_knot Gx hB P₁' P₂' Q₁' Q₂'
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hpa₁ hpa₂ hqa₁ hqa₂ _ hK henl hov hovc
    ({f} : Set V) hFsub hFconn hFattach
  have ha₁P : a₁ ∈ P₁' := (isPathFrom_ends_mem hpa₁).1
  have hb₁P : b₁ ∈ P₁' := (isPathFrom_ends_mem hpa₁).2
  have ha₂P : a₂ ∈ P₂' := (isPathFrom_ends_mem hpa₂).1
  have hb₂P : b₂ ∈ P₂' := (isPathFrom_ends_mem hpa₂).2
  have hx₁Q : x₁ ∈ Q₁' := (isPathFrom_ends_mem hqa₁).1
  have hy₁Q : y₁ ∈ Q₁' := (isPathFrom_ends_mem hqa₁).2
  have hx₂Q : x₂ ∈ Q₂' := (isPathFrom_ends_mem hqa₂).1
  have hy₂Q : y₂ ∈ Q₂' := (isPathFrom_ends_mem hqa₂).2
  rcases hout with h1 | h2 | h3 | h4
  · obtain ⟨g, hg, hres⟩ := h1
    rw [Set.mem_singleton_iff] at hg; subst hg
    rcases hres.1 with hsub | hsub
    · exact hv₁n (hsub hv₁Q').1
    · exact hv₂n (hsub hv₂Q').1
  · obtain ⟨a, P, P', hcase, R, r₁, r₂, hR, hRF, hsame, -, -, -⟩ := h2
    have hr₁ : r₁ = f := Set.mem_singleton_iff.mp (hRF r₁ (mem_of_head?_eq_some hR.2.1))
    subst hr₁
    rcases hcase with hc | hc | hc | hc <;>
      simp only [Prod.mk.injEq] at hc <;> obtain ⟨rfl, rfl, rfl⟩ := hc
    · exact hantiPP ha₁P hu'P'
        ((hsame u' (Set.mem_union_left _ (Set.mem_union_left _ hu'P'))).mp hu'adj)
    · exact hantiPP hb₁P hu'P'
        ((hsame u' (Set.mem_union_left _ (Set.mem_union_left _ hu'P'))).mp hu'adj)
    · exact hantiPP huP' ha₂P
        (((hsame u (Set.mem_union_left _ (Set.mem_union_left _ huP'))).mp huadj).symm)
    · exact hantiPP huP' hb₂P
        (((hsame u (Set.mem_union_left _ (Set.mem_union_left _ huP'))).mp huadj).symm)
  · obtain ⟨a, b, P, P', -, R, r₁, r₂, hR, hRF, hodd, -, -, -, -⟩ := h3
    have hlen : R.length ≤ 1 := by
      by_contra hc; push Not at hc
      have h0 : R[0]'(by omega) = f :=
        Set.mem_singleton_iff.mp (hRF _ (List.getElem_mem (by omega)))
      have h1 : R[1]'(by omega) = f :=
        Set.mem_singleton_iff.mp (hRF _ (List.getElem_mem (by omega)))
      exact path_ne_of_ne_index hR.1 (by omega) (by omega)
        (by omega : (0 : ℕ) ≠ 1) (h0.trans h1.symm)
    have : pathLength R = 0 := by simp only [pathLength]; omega
    rw [this] at hodd; simp at hodd
  · obtain ⟨x, y, Q', hcase, g, hg, hsame, -⟩ := h4
    rw [Set.mem_singleton_iff] at hg; subst hg
    rcases hcase with hc | hc | hc | hc <;>
      simp only [Prod.mk.injEq] at hc <;> obtain ⟨rfl, rfl, rfl⟩ := hc
    · exact hv₂n ((hsame v₂ (Set.mem_union_right _ hv₂Q')).mpr (hcompQQ hx₁Q hv₂Q'))
    · exact hv₂n ((hsame v₂ (Set.mem_union_right _ hv₂Q')).mpr (hcompQQ hy₁Q hv₂Q'))
    · exact hv₁n ((hsame v₁ (Set.mem_union_right _ hv₁Q')).mpr (hcompQQ hv₁Q' hx₂Q).symm)
    · exact hv₁n ((hsame v₁ (Set.mem_union_right _ hv₁Q')).mpr (hcompQQ hv₁Q' hy₂Q).symm)

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationVertexHypotheses`, let `X` be the set of neighbours of `f` in the
striation, and suppose no antirung lies inside `X`. If `X` meets the strips `Sᵢ` and `Sᵢ'`, then `i
= i'`. -/
theorem eq_of_neighbours_meet_strips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (hs : MaximalStriationVertexHypotheses Gx S T f)
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ Gx.neighborSet f ∩ striationVertices S T)
    (i i' : Fin m)
    (hi : ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i)).Nonempty)
    (hi' : ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i')).Nonempty) :
    i = i' := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hB, henl, hov, hovc, hmax, hf⟩ := hs
  have hL : IsStriation Gx S T := hmax.1
  by_contra hne
  obtain ⟨u, huX, huS⟩ := hi
  obtain ⟨u', hu'X, hu'S⟩ := hi'
  obtain ⟨P₁, hP₁, huP⟩ := exists_rung_through (hL.1 i) huS
  obtain ⟨P₂, hP₂, hu'P⟩ := exists_rung_through (hL.1 i') hu'S
  obtain ⟨j, j', hjj, htw⟩ := exists_twist_of_ne hL hne
  obtain ⟨Q₁, hQ₁⟩ := exists_rung (hL.2.1 j)
  obtain ⟨Q₂, hQ₂⟩ := exists_rung (hL.2.1 j')
  obtain ⟨P₁', P₂', Q₁', Q₂', rP₁, rP₂, rQ₁, rQ₂, hknot⟩ :=
    exists_knot_of_twist hL hne hjj htw hP₁ hP₂ hQ₁ hQ₂
  have hmemL : ∀ v : V, (v ∈ P₁' ∨ v ∈ P₂' ∨ v ∈ Q₁' ∨ v ∈ Q₂') →
      v ∈ striationVertices S T := by
    rintro v (hv | hv | hv | hv)
    · exact mem_striationVertices_of_isSRung (T := T) hP₁ ((mem_iff_of_rev rP₁ v).mp hv)
    · exact mem_striationVertices_of_isSRung (T := T) hP₂ ((mem_iff_of_rev rP₂ v).mp hv)
    · exact mem_striationVertices_of_isSRung' (S := S) hQ₁ ((mem_iff_of_rev rQ₁ v).mp hv)
    · exact mem_striationVertices_of_isSRung' (S := S) hQ₂ ((mem_iff_of_rev rQ₂ v).mp hv)
  have hfnot : f ∉ ({v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪
      {v : V | v ∈ Q₂'} : Set V) := by
    rintro (((h | h) | h) | h)
    · exact hf (hmemL f (Or.inl h))
    · exact hf (hmemL f (Or.inr (Or.inl h)))
    · exact hf (hmemL f (Or.inr (Or.inr (Or.inl h))))
    · exact hf (hmemL f (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨v₁, hv₁Q, hv₁X⟩ := hanti j Q₁ hQ₁
  obtain ⟨v₂, hv₂Q, hv₂X⟩ := hanti j' Q₂ hQ₂
  have hv₁Q' : v₁ ∈ Q₁' := (mem_iff_of_rev rQ₁ v₁).mpr hv₁Q
  have hv₂Q' : v₂ ∈ Q₂' := (mem_iff_of_rev rQ₂ v₂).mpr hv₂Q
  exact false_of_vertex_meets_both_knot_paths hB henl hov hovc hknot hfnot
    ((mem_iff_of_rev rP₁ u).mpr huP) ((mem_iff_of_rev rP₂ u').mpr hu'P) huX.1 hu'X.1
    hv₁Q' hv₂Q' (fun h => hv₁X ⟨h, hmemL v₁ (Or.inr (Or.inr (Or.inl hv₁Q')))⟩)
    (fun h => hv₂X ⟨h, hmemL v₂ (Or.inr (Or.inr (Or.inr hv₂Q')))⟩)

/-! ### Completeness between strip and antistrip neighbours -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationVertexHypotheses`, let `X` be the set of neighbours of `f` in the
striation. Suppose no antirung lies inside `X` and `X` meets at most one strip. Then the vertices of
`X` in strips are complete to the vertices of `X` in antistrips. -/
theorem neighbours_complete_strips_to_antistrips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (hs : MaximalStriationVertexHypotheses Gx S T f)
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ Gx.neighborSet f ∩ striationVertices S T)
    (hone : ∀ i i' : Fin m,
      ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i') :
    Gx.IsCompleteBetween
      ((Gx.neighborSet f ∩ striationVertices S T) ∩ (⋃ i : Fin m, stripVertices (S i)))
      ((Gx.neighborSet f ∩ striationVertices S T) ∩
        (⋃ j : Fin n, stripVertices (T j))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, hnoenl, hnoover, hnoovercompl, hmax, hfL⟩ := hs
  intro u hu w hw
  obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu.2
  obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hw.2
  obtain ⟨hstrips, hantis, -⟩ := id hmax.1
  obtain ⟨P, hP, huP⟩ := exists_rung_through (hstrips i) hui
  obtain ⟨Q, hQ, hwQ⟩ := exists_rung_through (hantis j) hwj
  obtain ⟨a, b, hPab, ha, hb, -, -, -⟩ := id hP
  by_contra huw
  have hcopy := copy_one_end_on_all_antistrips hG hnoenl hnoover
    hnoovercompl hmax.1 hfL hanti hone hP hPab hQ huP hwQ hu.1.1 hw.1.1 huw
  have hXi : ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S i)).Nonempty :=
    ⟨u, hu.1, hui⟩
  have hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete Gx f (stripVertices (S k)) := by
    intro k hik z hz hfz
    have hXk : ((Gx.neighborSet f ∩ striationVertices S T) ∩ stripVertices (S k)).Nonempty :=
      ⟨z, ⟨hfz, Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k, hz⟩)⟩, hz⟩
    exact hik (hone i k hXi hXk)
  rcases hSi : S i with ⟨A, C, B⟩
  rcases hcopy with ⟨hnear, hcopy⟩ | ⟨hnear, hcopy⟩
  · have haA : a ∈ A := by simpa [hSi] using ha
    exact adjoin_left_contradiction hG hmax hfL i hSi hP hPab haA hnear hcopy hfanti
  · have hbB : b ∈ B := by simpa [hSi] using hb
    exact adjoin_right_contradiction hG hmax hfL i hSi hP hPab hbB hnear hcopy hfanti

/-! ### Locality when every antirung is missed -/

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationVertexHypotheses`, if no antirung lies inside the set of neighbours of
`f` in the striation, then that set is local for the striation. -/
theorem localForStriation_of_antirungs [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {f : V}
    (hs : MaximalStriationVertexHypotheses Gx S T f)
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ Gx.neighborSet f ∩ striationVertices S T) :
    LocalForStriation Gx S T (Gx.neighborSet f ∩ striationVertices S T) :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  ⟨fun i i' hi hi' => eq_of_neighbours_meet_strips hs hanti i i' hi hi', hanti,
    neighbours_complete_strips_to_antistrips hs hanti (fun i i' hi hi' =>
        eq_of_neighbours_meet_strips hs hanti i i' hi hi')⟩

end PaperLib.PerfectGraph
