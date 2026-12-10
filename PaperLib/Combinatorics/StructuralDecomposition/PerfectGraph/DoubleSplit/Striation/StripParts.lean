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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# The parts of a strip

A strip or antistrip is a triple `(A, C, B)`. This file names its three parts and records simple
facts: the vertex set is their union, the two end sets are nonempty and disjoint, every vertex lies
on a rung, and a strip has at least two vertices. It also uses the result on knots in Berge graphs.
Every strip and antistrip lie in a common twist, which gives a knot, so if one antirung is longer
than one edge, every rung is a single edge. As a consequence, a vertex of the middle set of an
antistrip is adjacent to every vertex of every strip. A two-vertex strip with odd rungs has only
single-edge rungs, and a strip whose rungs are single edges has an empty middle set.

## Main definitions

* `leftPart`: the first end set
* `middlePart`: the middle set
* `rightPart`: the last end set

## Main results

* `all_rungs_one_of_long_antirung`: a long antirung makes every rung short
* `middle_vertex_complete_strip`: middle vertices of antistrips see every strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The left end set `A` of a strip or antistrip triple `(A, C, B)`. -/
@[expose] def leftPart (R : Set V × Set V × Set V) : Set V := R.1
/-- The middle set `C` of a strip or antistrip triple `(A, C, B)`. -/
@[expose] def middlePart (R : Set V × Set V × Set V) : Set V := R.2.1
/-- The right end set `B` of a strip or antistrip triple `(A, C, B)`. -/
@[expose] def rightPart (R : Set V × Set V × Set V) : Set V := R.2.2

/-- The vertex set of a triple is the union of its three parts. -/
theorem stripVertices_eq_parts (R : Set V × Set V × Set V) :
    stripVertices R = leftPart R ∪ rightPart R ∪ middlePart R := by
  obtain ⟨A, C, B⟩ := R
  rfl

/-- The first end set lies in the vertex set. -/
theorem leftPart_subset_stripVertices (R : Set V × Set V × Set V) :
    leftPart R ⊆ stripVertices R := by
  obtain ⟨A, C, B⟩ := R
  exact fun _ h => Or.inl (Or.inl h)

/-- The last end set lies in the vertex set. -/
theorem rightPart_subset_stripVertices (R : Set V × Set V × Set V) :
    rightPart R ⊆ stripVertices R := by
  obtain ⟨A, C, B⟩ := R
  exact fun _ h => Or.inl (Or.inr h)

/-- The middle set lies in the vertex set. -/
theorem middlePart_subset_stripVertices (R : Set V × Set V × Set V) :
    middlePart R ⊆ stripVertices R := by
  obtain ⟨A, C, B⟩ := R
  exact fun _ h => Or.inr h

/-- The first end set of a strip is nonempty. -/
theorem leftPart_nonempty {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (hR : IsStrip G R) : (leftPart R).Nonempty := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, -, -, hA, -⟩ := hR
  exact hA

/-- The last end set of a strip is nonempty. -/
theorem rightPart_nonempty {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (hR : IsStrip G R) : (rightPart R).Nonempty := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, -, -, -, hB, -⟩ := hR
  exact hB

/-- The two end sets of a strip are disjoint. -/
theorem disjoint_leftPart_rightPart {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (hR : IsStrip G R) : Disjoint (leftPart R) (rightPart R) := by
  obtain ⟨A, C, B⟩ := R
  exact hR.1

/-- Every strip contains a distinct left and right end. -/
theorem two_le_strip_ncard [Finite V] {G : SimpleGraph V}
    {R : Set V × Set V × Set V} (hR : IsStrip G R) :
    2 ≤ (stripVertices R).ncard := by
  obtain ⟨x, hx⟩ := leftPart_nonempty hR
  obtain ⟨y, hy⟩ := rightPart_nonempty hR
  have hxy : x ≠ y := by
    intro h
    subst y
    exact Set.disjoint_left.mp (disjoint_leftPart_rightPart hR) hx hy
  have hsub : ({x, y} : Set V) ⊆ stripVertices R := by
    intro z hz
    rcases hz with h | h
    · exact leftPart_subset_stripVertices R (h ▸ hx)
    · exact rightPart_subset_stripVertices R (h ▸ hy)
  rw [← Set.ncard_pair hxy]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Every vertex of a strip lies on a rung. -/
theorem exists_rung_mem_of_isStrip {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (hR : IsStrip G R) {v : V} (hv : v ∈ stripVertices R) :
    ∃ p : List V, IsSRung G R p ∧ v ∈ p := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, -, -, -, -, hcov⟩ := hR
  exact hcov v hv

/-- Every strip has a rung. -/
theorem exists_rung_of_isStrip {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (hR : IsStrip G R) : ∃ p : List V, IsSRung G R p := by
  obtain ⟨a, ha⟩ := leftPart_nonempty hR
  obtain ⟨p, hp, -⟩ := exists_rung_mem_of_isStrip hR (leftPart_subset_stripVertices R ha)
  exact ⟨p, hp⟩

/-- The vertex set of a rung is connected and is contained in its strip. -/
theorem rung_connected_subset {G : SimpleGraph V} {R : Set V × Set V × Set V}
    {p : List V} (hp : IsSRung G R p) :
    ConnectedSet G {v : V | v ∈ p} ∧ {v : V | v ∈ p} ⊆ stripVertices R := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨a, b, hab, ha, hb, htail, hdrop, hint⟩ := hp
  refine ⟨connectedSet_setOf_mem_of_isPathList hab.1, ?_⟩
  intro v hv
  by_cases hva : v = a
  · exact Or.inl (Or.inl (hva ▸ ha))
  by_cases hvb : v = b
  · exact Or.inl (Or.inr (hvb ▸ hb))
  · exact Or.inr (hint v ((mem_interior_iff_of_pathFrom
        hab).2
      ⟨hv, hva, hvb⟩))

/-- If every rung of a strip has length one, then its middle set is empty. -/
theorem middlePart_eq_empty_of_rungs_one {G : SimpleGraph V}
    {R : Set V × Set V × Set V} (hR : IsStrip G R)
    (hone : ∀ p : List V, IsSRung G R p → pathLength p = 1) :
    middlePart R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro z hz
  obtain ⟨p, hp, hzp⟩ := exists_rung_mem_of_isStrip hR (middlePart_subset_stripVertices R hz)
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, hdAC, hdBC, -⟩ := hR
  obtain ⟨a, b, hab, ha, hb, htail, hdrop, hint⟩ := hp
  have hzint : z ∈ interior p := by
    refine (mem_interior_iff_of_pathFrom hab).2
        ⟨hzp, ?_, ?_⟩
    · intro h; subst h; exact (Set.disjoint_left.mp hdAC ha) hz
    · intro h; subst h; exact (Set.disjoint_left.mp hdBC hb) hz
  have hlen := length_interior p
  have hpone := hone p ⟨a, b, hab, ha, hb, htail, hdrop, hint⟩
  simp only [pathLength] at hpone
  have hplen : p.length = 2 := by omega
  rw [hplen] at hlen
  have : (interior p).length = 0 := by omega
  rw [List.length_eq_zero_iff.mp this] at hzint
  simp at hzint

/-- A twist is unchanged when the two strips are exchanged. -/
private theorem isTwist_swap {G : SimpleGraph V} {S₁ S₂ T₁ T₂ : Set V × Set V × Set V}
    (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₂ S₁ T₁ T₂ := by
  simp only [IsTwist, AgreeOn] at h ⊢
  tauto

/-- The row-twist axiom, without an ordering condition on the two row indices. -/
private theorem exists_twist_of_ne {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {i i' : Fin m} (hii : i ≠ i') :
    ∃ j j' : Fin n, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htwS, -⟩ := hL
  rcases lt_trichotomy i i' with h | h | h
  · exact htwS i i' h
  · exact absurd h hii
  · obtain ⟨j, j', hjj, ht⟩ := htwS i' i h
    exact ⟨j, j', hjj, isTwist_swap ht⟩

/-- Given two covering predicates `Ag` and `Ds` with one mixed pair, every index has a partner. -/
private theorem twist_partner_abstract {n : ℕ} (Ag Ds : Fin n → Prop)
    (hcover : ∀ k, Ag k ∨ Ds k) {c d : Fin n} (hcd : c ≠ d)
    (htw : (Ag c ∧ Ds d) ∨ (Ag d ∧ Ds c)) (j : Fin n) :
    ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
  have main : ∀ c d : Fin n, c ≠ d → Ag c → Ds d →
      ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
    intro c d hcd hc hd
    by_cases hjd : j = d
    · refine ⟨c, ?_, Or.inr ⟨hc, by rw [hjd]; exact hd⟩⟩
      rw [hjd]
      exact hcd.symm
    · rcases hcover j with hj | hj
      · exact ⟨d, hjd, Or.inl ⟨hj, hd⟩⟩
      · by_cases hjc : j = c
        · exact ⟨d, hjd, Or.inl ⟨by rw [hjc]; exact hc, hd⟩⟩
        · exact ⟨c, hjc, Or.inr ⟨hc, hj⟩⟩
  rcases htw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main c d hcd h1 h2
  · exact main d c hcd.symm h1 h2

/-- Once a pair of strips has one twist, every antistrip has a twist partner for that pair. -/
private theorem twist_partner {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {i i' : Fin m} (hii : i ≠ i') (j : Fin n) :
    ∃ j' : Fin n, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpar, -⟩ := id hL
  let Ag : Fin n → Prop := fun k => AgreeOn G (S i) (S i') (T k)
  let Ds : Fin n → Prop := fun k =>
    (ParallelStripAntistrip G (S i) (T k) ∧ CoParallel G (S i') (T k)) ∨
    (CoParallel G (S i) (T k) ∧ ParallelStripAntistrip G (S i') (T k))
  have hcover : ∀ k, Ag k ∨ Ds k := by
    intro k
    rcases hpar i k with hi | hi <;> rcases hpar i' k with hi' | hi'
    · exact Or.inl (Or.inl ⟨hi, hi'⟩)
    · exact Or.inr (Or.inl ⟨hi, hi'⟩)
    · exact Or.inr (Or.inr ⟨hi, hi'⟩)
    · exact Or.inl (Or.inr ⟨hi, hi'⟩)
  obtain ⟨c, d, hcd, htw⟩ := exists_twist_of_ne hL hii
  have htw' : (Ag c ∧ Ds d) ∨ (Ag d ∧ Ds c) := by
    simpa only [Ag, Ds, IsTwist] using htw
  obtain ⟨j', hjj, hjtw⟩ := twist_partner_abstract Ag Ds hcover hcd htw' j
  exact ⟨j', hjj, by simpa only [Ag, Ds, IsTwist] using hjtw⟩

/-- Every strip-antistrip corner belongs to a twist. -/
private theorem exists_twist_at_corner {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) (i : Fin m) (j : Fin n) :
    ∃ i' : Fin m, ∃ j' : Fin n,
      i ≠ i' ∧ j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, hm, -⟩ := id hL
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  obtain ⟨i', hii⟩ : ∃ i' : Fin m, i ≠ i' := by
    by_cases h : i = ⟨0, h0⟩
    · exact ⟨⟨1, h1⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, h0⟩, h⟩
  obtain ⟨j', hjj, htw⟩ := twist_partner hL hii j
  exact ⟨i', j', hii, hjj, htw⟩

/-- Let `G` be Berge with a striation. If some antirung does not have length one, then every rung of
every strip has length one. -/
theorem all_rungs_one_of_long_antirung
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hL : IsStriation G S T) {j : Fin n} {Q : List V}
    (hQ : IsSRung Gᶜ (T j) Q) (hQlong : pathLength Q ≠ 1) :
    ∀ (i : Fin m) (P : List V), IsSRung G (S i) P → pathLength P = 1 := by
  classical
  have := Fintype.ofFinite V
  intro i P hP
  obtain ⟨i', j', hii, hjj, htw⟩ := exists_twist_at_corner hL i j
  obtain ⟨P', hP'⟩ := exists_rung_of_isStrip (hL.1 i')
  obtain ⟨Q', hQ'⟩ := exists_rung_of_isStrip (hL.2.1 j')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii hjj htw hP hP' hQ
        hQ'
  rcases (odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot).2
      with h | h
  · rcases eP₁ with rfl | rfl
    · exact h.1
    · simpa only [pathLength_reverse] using h.1
  · have hQ₁one : pathLength Q₁ = 1 := h.1
    rcases eQ₁ with rfl | rfl
    · exact absurd hQ₁one hQlong
    · rw [pathLength_reverse] at hQ₁one
      exact absurd hQ₁one hQlong

/-- The complement of `all_rungs_one_of_long_antirung`. -/
private theorem all_antirungs_one_of_long_rung
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hL : IsStriation G S T) {i : Fin m} {P : List V}
    (hP : IsSRung G (S i) P) (hPlong : pathLength P ≠ 1) :
    ∀ (j : Fin n) (Q : List V), IsSRung Gᶜ (T j) Q → pathLength Q = 1 := by
  classical
  have := Fintype.ofFinite V
  have hGc : IsBerge Gᶜ := hG.compl
  have hLc : IsStriation Gᶜ T S :=
      isStriation_compl hL
  intro j Q hQ
  have hP' : IsSRung (Gᶜ)ᶜ (S i) P := by
    rwa [compl_compl]
  exact all_rungs_one_of_long_antirung hGc hLc hP' hPlong j Q hQ

/-- A two-vertex strip has no middle vertex, so each of its odd rungs is one edge. -/
theorem rung_one_of_strip_ncard_two [Finite V] {G : SimpleGraph V}
    {S₀ : Set V × Set V × Set V}
    (hS : IsStrip G S₀) (hcard : (stripVertices S₀).ncard = 2)
    (hodd : ∀ p : List V, IsSRung G S₀ p → Odd (pathLength p))
    {p : List V} (hp : IsSRung G S₀ p) : pathLength p = 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, C, B⟩ := S₀
  obtain ⟨hAB, hAC, hBC, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := hS
  have hxy : x ≠ y := by
    intro h
    subst y
    exact Set.disjoint_left.mp hAB hx hy
  have hpair : ({x, y} : Set V) ⊆ A ∪ B ∪ C := by
    intro z hz
    rcases hz with h | h
    · exact Or.inl (Or.inl (h ▸ hx))
    · exact Or.inl (Or.inr (h ▸ hy))
  have hcard' : (A ∪ B ∪ C).ncard = 2 := by
    simpa only [stripVertices] using hcard
  have hwhole : A ∪ B ∪ C = ({x, y} : Set V) :=
    (Set.eq_of_subset_of_ncard_le hpair
      (le_of_eq (by rw [hcard', Set.ncard_pair hxy])) (Set.toFinite _)).symm
  have hCempty : C = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)
    have hzpair : z ∈ ({x, y} : Set V) := by
      rw [← hwhole]
      exact Or.inr hz
    rcases hzpair with hzx | hzy
    · subst z
      exact Set.disjoint_left.mp hAC hx hz
    · subst z
      exact Set.disjoint_left.mp hBC hy hz
  obtain ⟨a, b, hpab, ha, hb, htail, hdrop, hint⟩ := hp
  have hinterior : (interior p).length = 0 := by
    rcases hq : interior p with _ | ⟨w, ws⟩
    · simp
    · exfalso
      have hw : w ∈ interior p := by rw [hq]; simp
      have hwC := hint w hw
      rw [hCempty] at hwC
      exact hwC
  have hpodd := hodd p ⟨a, b, hpab, ha, hb, htail, hdrop, hint⟩
  rw [length_interior] at hinterior
  have hplen := length_eq_pathLength_add_one hpab.1
  rw [Nat.odd_iff] at hpodd
  omega

/-- Let `G` be Berge with a striation. A vertex of the middle set of an antistrip is adjacent to
every vertex of every strip, since its antirung is long and so every rung is a single edge. -/
theorem middle_vertex_complete_strip
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hG : IsBerge G) (hL : IsStriation G S T) (i : Fin m) (j : Fin n)
    {z : V} (hz : z ∈ middlePart (T j)) :
    ∀ v ∈ stripVertices (S i), G.Adj z v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hstrips, hantis, -, -, -, -, -, -, -, -, -, hpar, -⟩ := id hL
  obtain ⟨Q, hQ, hzQ⟩ := exists_rung_mem_of_isStrip (hantis j)
    (middlePart_subset_stripVertices _ hz)
  obtain ⟨c, d, hQcd, hc, hd, hQtail, hQdrop, hQint⟩ := hQ
  have hzc : z ≠ c := by
    intro h
    subst c
    obtain ⟨X, Z, Y⟩ := T j
    obtain ⟨-, hdXZ, -⟩ := hantis j
    exact Set.disjoint_left.mp hdXZ hc hz
  have hzd : z ≠ d := by
    intro h
    subst d
    obtain ⟨X, Z, Y⟩ := T j
    obtain ⟨-, -, hdYZ, -⟩ := hantis j
    exact Set.disjoint_left.mp hdYZ hd hz
  have hzint : z ∈ interior Q :=
    (mem_interior_iff_of_pathFrom hQcd).mpr
      ⟨hzQ, hzc, hzd⟩
  have hQlong : pathLength Q ≠ 1 := by
    intro hone
    have hpos := List.length_pos_of_mem hzint
    rw [length_interior] at hpos
    have hlen := length_eq_pathLength_add_one hQcd.1
    omega
  have hSedge := all_rungs_one_of_long_antirung hG hL
    ⟨c, d, hQcd, hc, hd, hQtail, hQdrop, hQint⟩ hQlong
  intro v hv
  obtain ⟨P, hP, hvP⟩ := exists_rung_mem_of_isStrip (hstrips i) hv
  obtain ⟨a, b, hPab, ha, hb, hPtail, hPdrop, hPint⟩ := hP
  have hPone := hSedge i P ⟨a, b, hPab, ha, hb, hPtail, hPdrop, hPint⟩
  have hPlen : P.length = 2 := by
    rw [pathLength.eq_1] at hPone
    omega
  obtain ⟨x, y, hPxy⟩ := exists_eq_pair_of_length_eq_two hPlen
  have hxa : x = a := by rw [hPxy] at hPab; simpa using hPab.2.1
  have hyb : y = b := by rw [hPxy] at hPab; simpa using hPab.2.2
  rw [hPxy, hxa, hyb] at hvP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvP
  rcases hvP with hva | hvb
  · subst v
    rcases hpar i j with hp | hcpar
    · exact (hp.1.1 ha (Set.mem_union_right _ hz)).symm
    · exact (hcpar.1.1 ha (Set.mem_union_right _ hz)).symm
  · subst v
    rcases hpar i j with hp | hcpar
    · exact (hp.1.2 hb (Set.mem_union_right _ hz)).symm
    · exact (hcpar.1.2 hb (Set.mem_union_right _ hz)).symm

end PaperLib.PerfectGraph
