/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.ForbiddenSubgraphs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The van Rooij–Wilf Characterization of Line Graphs

Formalization of the van Rooij–Wilf Theorem (1965) for arbitrary simple graphs `G` (finite or
infinite) on canonical Mathlib `SimpleGraph` carriers under standard Lean axioms: a simple graph `G`
is a line graph if and only if `G` is claw-free and no two odd triangles of `G` share an edge in an
induced diamond (`PaperLib.SimpleGraph.IsVanRooijWilf G`).

The sufficiency proof reduces to connected components and constructs an explicit Krausz clique
partition (`PaperLib.SimpleGraph.IsVanRooijWilf.exists_isKrauszPartition`): components containing
two even triangles sharing an edge in an induced diamond embed into $L(K_4)$, while all other
components are partitioned by maximal odd-triangle cliques
`{a, b} ∪ {c | PaperLib.SimpleGraph.IsOddTriangleTriple G a b c}` and remaining single edges.

## Main declarations

- **Even triangle triples**: `PaperLib.SimpleGraph.IsEvenTriangleTriple`,
  `PaperLib.SimpleGraph.isEvenTriangleTriple_def`, `PaperLib.SimpleGraph.isEvenTriangleTriple_iff`,
  `PaperLib.SimpleGraph.IsEvenTriangleTriple.symm_ab`,
  `PaperLib.SimpleGraph.IsEvenTriangleTriple.symm_bc`,
  `PaperLib.SimpleGraph.IsEvenTriangleTriple.symm_ac`.
- **van Rooij–Wilf theorem**: `PaperLib.SimpleGraph.IsVanRooijWilf.exists_isKrauszPartition`,
  `PaperLib.SimpleGraph.IsVanRooijWilf.isLineGraph`,
  `PaperLib.SimpleGraph.isLineGraph_iff_isVanRooijWilf`.
- **Witnesses**: `PaperLib.SimpleGraph.isVanRooijWilf_bot`,
  `PaperLib.SimpleGraph.isVanRooijWilf_cycleGraph_four`,
  `PaperLib.SimpleGraph.isVanRooijWilf_deleteEdges_top_four`,
  `PaperLib.SimpleGraph.isLineGraph_deleteEdges_top_four`.

## References

* A. C. M. van Rooij and H. S. Wilf, *The interchange graph of a finite graph*, Acta Mathematica
  Academiae Scientiarum Hungaricae (1965), DOI `10.1007/bf01904834`.
* Lowell W. Beineke, *Characterizations of derived graphs*, Journal of Combinatorial Theory
  (1970), DOI `10.1016/s0021-9800(70)80019-9`.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer Berlin Heidelberg
  (2017), DOI `10.1007/978-3-662-53622-3`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
* Hany Ibrahim, Peter Tittmann, *Edge Contraction and Line Graphs*, arXiv:2212.10354 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Even Triangle Triples and Claw-Free / Odd-Triangle Helpers -/

section EvenTriangles

variable {V : Type*}

/-- A triple `(a, b, c)` of vertices in `G` forms an **even triangle** if `{a, b, c}` is a triangle
in `G` that is not an odd triangle, i.e., every vertex `x` of `G` is adjacent to `0` or `2`
vertices of `{a, b, c}`. -/
@[expose]
def IsEvenTriangleTriple (G : SimpleGraph V) (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ ¬ IsOddTriangleTriple G a b c

lemma isEvenTriangleTriple_def (G : SimpleGraph V) (a b c : V) :
    IsEvenTriangleTriple G a b c =
      (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ ¬ IsOddTriangleTriple G a b c) := rfl

@[grind =] lemma isEvenTriangleTriple_iff (G : SimpleGraph V) (a b c : V) :
    IsEvenTriangleTriple G a b c ↔
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ ¬ IsOddTriangleTriple G a b c := Iff.rfl

/-- Symmetry of `IsEvenTriangleTriple` swapping the first two vertices. -/
lemma IsEvenTriangleTriple.symm_ab {G : SimpleGraph V} {a b c : V}
    (h : IsEvenTriangleTriple G a b c) : IsEvenTriangleTriple G b a c :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun ho ↦ h.2.2.2 ho.symm_ab⟩

/-- Symmetry of `IsEvenTriangleTriple` swapping the last two vertices. -/
lemma IsEvenTriangleTriple.symm_bc {G : SimpleGraph V} {a b c : V}
    (h : IsEvenTriangleTriple G a b c) : IsEvenTriangleTriple G a c b :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun ho ↦ h.2.2.2 ho.symm_bc⟩

/-- Symmetry of `IsEvenTriangleTriple` swapping the first and third vertices. -/
lemma IsEvenTriangleTriple.symm_ac {G : SimpleGraph V} {a b c : V}
    (h : IsEvenTriangleTriple G a b c) : IsEvenTriangleTriple G c b a :=
  h.symm_ab.symm_bc.symm_ab

private lemma IsEvenTriangleTriple.adj_cases {G : SimpleGraph V} {a b c : V}
    (h : IsEvenTriangleTriple G a b c) (x : V) :
    (¬ G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj x c) ∨
    (G.Adj x a ∧ G.Adj x b ∧ ¬ G.Adj x c) ∨
    (G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c) ∨
    (¬ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) := by
  rcases h with ⟨hab, hac, hbc, hnot⟩
  by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b <;> by_cases hc : G.Adj x c
  · exact absurd ⟨hab, hac, hbc, x, Or.inl ⟨ha, hb, hc⟩⟩ hnot
  · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
  · exact absurd ⟨hab, hac, hbc, x, Or.inr (Or.inl ⟨ha, hb, hc⟩)⟩ hnot
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))
  · exact absurd ⟨hab, hac, hbc, x, Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))⟩ hnot
  · exact absurd ⟨hab, hac, hbc, x, Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))⟩ hnot
  · exact Or.inl ⟨ha, hb, hc⟩

private lemma isOddTriangleTriple_of_k4 {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : G.Adj d a) (hdb : G.Adj d b) (hdc : G.Adj d c) :
    IsOddTriangleTriple G a b c :=
  ⟨hab, hac, hbc, d, Or.inl ⟨hda, hdb, hdc⟩⟩

private lemma adj_of_three_neighbors {G : SimpleGraph V} (hcf : G.IsClawFree)
    {v x y z : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hvz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  classical
  by_contra! hna
  rcases hna with ⟨hnxy, hnxz, hnyz⟩
  let t : Finset V := {x, y, z}
  have hcard : t.card = 3 := by simp [t, Finset.card_insert_of_notMem, hxy, hxz, hyz]
  have hsub : (t : Set V) ⊆ G.neighborSet v := fun w hw ↦ by
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hind : G.IsIndepSet (t : Set V) := fun p hp q hq hpq hadj ↦ by
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact hpq rfl | exact hnxy hadj | exact hnxy hadj.symm
      | exact hnxz hadj | exact hnxz hadj.symm | exact hnyz hadj | exact hnyz hadj.symm
  exact (isClawFree_iff G).mp hcf v t hsub ⟨hind, hcard⟩

private lemma mem_of_walk_closed {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) {u v : V} (p : G.Walk u v) (hu : u ∈ S) : v ∈ S :=
  match p with
  | .nil => hu
  | .cons hadj q => mem_of_walk_closed hclosed q (hclosed _ hu _ hadj)

end EvenTriangles

/-! ### 2. Case A: Connected Graphs with a Double Even Diamond -/

section DoubleEvenDiamond

private def octAdj (i j : Fin 6) : Bool :=
  i != j && !((i == 2 && j == 3) || (i == 3 && j == 2) ||
    (i == 1 && j == 4) || (i == 4 && j == 1) ||
    (i == 0 && j == 5) || (i == 5 && j == 0))

private def octMem (k : Fin 4) (p : Fin 6) : Bool :=
  match k with
  | ⟨0, _⟩ => p == 0 || p == 1 || p == 3
  | ⟨1, _⟩ => p == 0 || p == 2 || p == 4
  | ⟨2, _⟩ => p == 1 || p == 2 || p == 5
  | ⟨3, _⟩ => p == 3 || p == 4 || p == 5

private lemma octMem_clique : ∀ (k : Fin 4) (p q : Fin 6),
    octMem k p = true → octMem k q = true → p ≠ q → octAdj p q = true := by decide

private lemma octMem_edge_unique : ∀ (p q : Fin 6), octAdj p q = true →
    ∃! k : Fin 4, octMem k p = true ∧ octMem k q = true := by
  change ∀ (p q : Fin 6), octAdj p q = true → ∃ k : Fin 4,
    (octMem k p = true ∧ octMem k q = true) ∧
      ∀ j : Fin 4, octMem j p = true ∧ octMem j q = true → j = k
  decide

private lemma octMem_at_most_two (p : Fin 6) : ∀ i j k : Fin 4,
    octMem i p = true → octMem j p = true → octMem k p = true → i = j ∨ i = k ∨ j = k := by
  fin_cases p <;> decide

private def vrwApexA {V : Type*} (G : SimpleGraph V) (a b c d x : V) : Prop :=
  x ≠ b ∧ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d

private lemma vrwApexA_outside {V : Type*} {G : SimpleGraph V} {a b c d v : V}
    (hG : IsVanRooijWilf G) (hcd : c ≠ d) (hncd : ¬ G.Adj c d)
    (habc : IsEvenTriangleTriple G a b c) (habd : IsEvenTriangleTriple G a b d)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
    (¬ G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v c ∧ ¬ G.Adj v d) ∨
    vrwApexA G a b c d v ∨ vrwApexA G b a c d v := by
  rcases habc.adj_cases v with ⟨hna, hnb, hnc⟩ | ⟨ha, hb, hnc⟩ | ⟨ha, hnb, hc⟩ | ⟨hna, hb, hc⟩
  · rcases habd.adj_cases v with ⟨_, _, hnd⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩ | ⟨_, hb', _⟩
    · exact Or.inl ⟨hna, hnb, hnc, hnd⟩
    all_goals first | exact absurd ha' hna | exact absurd hb' hnb
  · exfalso
    rcases habd.adj_cases v with ⟨hna', _, _⟩ | ⟨_, _, hnd⟩ | ⟨_, hnb', _⟩ | ⟨hna', _, _⟩
    · exact hna' ha
    · rcases adj_of_three_neighbors hG.1 habc.2.1 habd.2.1 ha.symm hcd hvc.symm hvd.symm with
        h | h | h
      · exact hncd h
      · exact hnc h.symm
      · exact hnd h.symm
    · exact hnb' hb
    · exact hna' ha
  · rcases habd.adj_cases v with ⟨hna', _, _⟩ | ⟨_, hb', _⟩ | ⟨_, _, hd⟩ | ⟨hna', _, _⟩
    · exact absurd ha hna'
    · exact absurd hb' hnb
    · exact Or.inr (Or.inl ⟨hvb, ha, hnb, hc, hd⟩)
    · exact absurd ha hna'
  · rcases habd.adj_cases v with ⟨_, hnb', _⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩ | ⟨_, _, hd⟩
    · exact absurd hb hnb'
    · exact absurd ha' hna
    · exact absurd ha' hna
    · exact Or.inr (Or.inr ⟨hva, hb, hna, hc, hd⟩)

private lemma vrwApexA_unique {V : Type*} {G : SimpleGraph V} {a b c d x₁ x₂ : V}
    (hG : IsVanRooijWilf G) (hcd : c ≠ d) (hncd : ¬ G.Adj c d)
    (habc : IsEvenTriangleTriple G a b c) (habd : IsEvenTriangleTriple G a b d)
    (hx₁ : vrwApexA G a b c d x₁) (hx₂ : vrwApexA G a b c d x₂) : x₁ = x₂ := by
  by_contra hne
  by_cases hadj : G.Adj x₁ x₂
  · have hod1 : IsOddTriangleTriple G a x₁ c :=
      isOddTriangleTriple_of_k4 hx₁.2.1.symm habc.2.1 hx₁.2.2.2.1 hx₂.2.1 hadj.symm hx₂.2.2.2.1
    have hod2 : IsOddTriangleTriple G a x₁ d :=
      isOddTriangleTriple_of_k4 hx₁.2.1.symm habd.2.1 hx₁.2.2.2.2 hx₂.2.1 hadj.symm hx₂.2.2.2.2
    exact hncd (hG.2 hod1 hod2 hcd)
  · rcases adj_of_three_neighbors hG.1 habc.2.2.1.symm hx₁.2.2.2.1.symm hx₂.2.2.2.1.symm
      hx₁.1.symm hx₂.1.symm hne with h | h | h
    · exact hx₁.2.2.1 h.symm
    · exact hx₂.2.2.1 h.symm
    · exact hadj h

private lemma vrwApexA_adj_symm {V : Type*} {G : SimpleGraph V} {a b c d x y : V}
    (hG : IsVanRooijWilf G) (hcd : c ≠ d) (hncd : ¬ G.Adj c d)
    (habc : IsEvenTriangleTriple G a b c) (habd : IsEvenTriangleTriple G a b d)
    (hx : vrwApexA G a b c d x) (hy : vrwApexA G b a c d y) : G.Adj x y := by
  by_contra hnxy
  have hod1 : IsOddTriangleTriple G a x c :=
    ⟨hx.2.1.symm, habc.2.1, hx.2.2.2.1, y,
      Or.inr (Or.inr (Or.inr ⟨hy.2.2.1, fun h ↦ hnxy h.symm, hy.2.2.2.1⟩))⟩
  have hod2 : IsOddTriangleTriple G a x d :=
    ⟨hx.2.1.symm, habd.2.1, hx.2.2.2.2, y,
      Or.inr (Or.inr (Or.inr ⟨hy.2.2.1, fun h ↦ hnxy h.symm, hy.2.2.2.2⟩))⟩
  exact hncd (hG.2 hod1 hod2 hcd)

private lemma exists_isKrauszPartition_of_doubleEvenDiamond {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsVanRooijWilf G) {a b c d : V}
    (hcd : c ≠ d) (hncd : ¬ G.Adj c d)
    (habc : IsEvenTriangleTriple G a b c) (habd : IsEvenTriangleTriple G a b d) :
    ∃ ℐ : Set (Set V), IsKrauszPartition G ℐ := by
  classical
  have ⟨hab, hac, hbc, _⟩ := habc
  have ⟨_, had, hbd, _⟩ := habd
  let S₀ : Set V :=
    {v | v = a ∨ v = b ∨ v = c ∨ v = d ∨ vrwApexA G a b c d v ∨ vrwApexA G b a c d v}
  have hclosed : ∀ u ∈ S₀, ∀ w, G.Adj u w → w ∈ S₀ := by
    intro u hu w huw
    by_contra hw
    have hwa : w ≠ a := fun h ↦ hw (Or.inl h)
    have hwb : w ≠ b := fun h ↦ hw (Or.inr (Or.inl h))
    have hwc : w ≠ c := fun h ↦ hw (Or.inr (Or.inr (Or.inl h)))
    have hwd : w ≠ d := fun h ↦ hw (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rcases vrwApexA_outside hG hcd hncd habc habd hwa hwb hwc hwd with
      ⟨hnwa, hnwb, hnwc, hnwd⟩ | hwx | hwy
    · have hclaw : ∀ {z : V}, G.Adj z c → G.Adj z d → G.Adj z w → False := fun hzc hzd hzw ↦ by
        rcases adj_of_three_neighbors hG.1 hzc hzd hzw hcd hwc.symm hwd.symm with h | h | h
        · exact hncd h
        · exact hnwc h.symm
        · exact hnwd h.symm
      rcases hu with rfl | rfl | rfl | rfl | hux | huy
      · exact hnwa huw.symm
      · exact hnwb huw.symm
      · exact hnwc huw.symm
      · exact hnwd huw.symm
      · exact hclaw hux.2.2.2.1 hux.2.2.2.2 huw
      · exact hclaw huy.2.2.2.1 huy.2.2.2.2 huw
    · exact hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwx)))))
    · exact hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hwy)))))
  have hall : ∀ v : V, v ∈ S₀ := fun v ↦
    let ⟨p⟩ := hconn a v; mem_of_walk_closed hclosed p (Or.inl rfl)
  let tag : V → Fin 6 := fun v ↦
    if v = a then 0 else if v = b then 1 else if v = c then 2
    else if v = d then 3 else if vrwApexA G a b c d v then 4 else 5
  have htag_a : tag a = 0 := by simp [tag]
  have htag_b : tag b = 1 := by simp [tag, hab.ne.symm]
  have htag_c : tag c = 2 := by simp [tag, hac.ne.symm, hbc.ne.symm]
  have htag_d : tag d = 3 := by simp [tag, had.ne.symm, hbd.ne.symm, hcd.symm]
  have htag_x : ∀ {v : V}, vrwApexA G a b c d v → tag v = 4 := fun hv ↦ by
    simp [tag, hv.2.1.ne, hv.1, hv.2.2.2.1.ne, hv.2.2.2.2.ne, hv]
  have htag_y : ∀ {v : V}, vrwApexA G b a c d v → tag v = 5 := fun {v} hv ↦ by
    have hnx : ¬ vrwApexA G a b c d v := fun hx ↦ hv.2.2.1 hx.2.1
    simp [tag, hv.1, hv.2.1.ne, hv.2.2.2.1.ne, hv.2.2.2.2.ne, hnx]
  have htag_inj : Function.Injective tag := by
    intro u v huv
    rcases hall u with rfl | rfl | rfl | rfl | hux | huy <;>
      rcases hall v with rfl | rfl | rfl | rfl | hvx | hvy
    all_goals
      (try rw [htag_a] at huv); (try rw [htag_b] at huv)
      (try rw [htag_c] at huv); (try rw [htag_d] at huv)
      (try rw [htag_x hux] at huv); (try rw [htag_x hvx] at huv)
      (try rw [htag_y huy] at huv); (try rw [htag_y hvy] at huv)
    all_goals first
      | exact absurd huv (by decide)
      | exact vrwApexA_unique hG hcd hncd habc habd hux hvx
      | exact vrwApexA_unique hG hcd hncd habc.symm_ab habd.symm_ab huy hvy
  have htag_adj : ∀ u v : V, G.Adj u v ↔ octAdj (tag u) (tag v) = true := by
    intro u v
    rcases hall u with rfl | rfl | rfl | rfl | hux | huy <;>
      rcases hall v with rfl | rfl | rfl | rfl | hvx | hvy
    all_goals
      (try rw [htag_a]); (try rw [htag_b]); (try rw [htag_c]); (try rw [htag_d])
      (try rw [htag_x hux]); (try rw [htag_x hvx]); (try rw [htag_y huy]); (try rw [htag_y hvy])
    all_goals first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hac (by decide) | exact iff_of_true hac.symm (by decide)
      | exact iff_of_true had (by decide) | exact iff_of_true had.symm (by decide)
      | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
      | exact iff_of_true hbd (by decide) | exact iff_of_true hbd.symm (by decide)
      | exact iff_of_false hncd (by decide) | exact iff_of_false (fun h ↦ hncd h.symm) (by decide)
      | exact iff_of_true hux.2.1 (by decide) | exact iff_of_true hvx.2.1.symm (by decide)
      | exact iff_of_false hux.2.2.1 (by decide)
      | exact iff_of_false (fun h ↦ hvx.2.2.1 h.symm) (by decide)
      | exact iff_of_true hux.2.2.2.1 (by decide) | exact iff_of_true hvx.2.2.2.1.symm (by decide)
      | exact iff_of_true hux.2.2.2.2 (by decide) | exact iff_of_true hvx.2.2.2.2.symm (by decide)
      | exact iff_of_true huy.2.1 (by decide) | exact iff_of_true hvy.2.1.symm (by decide)
      | exact iff_of_false huy.2.2.1 (by decide)
      | exact iff_of_false (fun h ↦ hvy.2.2.1 h.symm) (by decide)
      | exact iff_of_true huy.2.2.2.1 (by decide) | exact iff_of_true hvy.2.2.2.1.symm (by decide)
      | exact iff_of_true huy.2.2.2.2 (by decide) | exact iff_of_true hvy.2.2.2.2.symm (by decide)
      | exact iff_of_true (vrwApexA_adj_symm hG hcd hncd habc habd hux hvy) (by decide)
      | exact iff_of_true (vrwApexA_adj_symm hG hcd hncd habc habd hvx huy).symm (by decide)
      | (have heq := vrwApexA_unique hG hcd hncd habc habd hux hvx; cases heq;
          exact iff_of_false (G.loopless.irrefl _) (by decide))
      | (have heq := vrwApexA_unique hG hcd hncd habc.symm_ab habd.symm_ab huy hvy; cases heq;
          exact iff_of_false (G.loopless.irrefl _) (by decide))
  let C : Fin 4 → Set V := fun k ↦ {v | octMem k (tag v) = true}
  refine exists_isKrauszPartition_of_indexed_cliques C ?_ ?_ ?_
  · intro k u hu v hv huv
    exact (htag_adj u v).mpr (octMem_clique k (tag u) (tag v) hu hv (htag_inj.ne huv))
  · intro u v huv
    exact octMem_edge_unique (tag u) (tag v) ((htag_adj u v).mp huv)
  · intro v i j k hi hj hk
    exact octMem_at_most_two (tag v) i j k hi hj hk

end DoubleEvenDiamond

/-! ### 3. Case B: Graphs Without a Double Even Diamond -/

section NoDoubleEvenDiamond

private def InOddTri {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ c, IsOddTriangleTriple G a b c

private lemma InOddTri.adj {V : Type*} {G : SimpleGraph V} {a b : V} (h : InOddTri G a b) :
    G.Adj a b :=
  let ⟨_, hc⟩ := h; hc.1

private lemma InOddTri.symm {V : Type*} {G : SimpleGraph V} {a b : V} (h : InOddTri G a b) :
    InOddTri G b a :=
  let ⟨c, hc⟩ := h; ⟨c, hc.symm_ab⟩

private def oddClique {V : Type*} (G : SimpleGraph V) (a b : V) : Set V :=
  {a, b} ∪ {c | IsOddTriangleTriple G a b c}

private lemma oddClique_isClique {V : Type*} {G : SimpleGraph V} (hG : IsVanRooijWilf G)
    {a b : V} (hab : InOddTri G a b) : G.IsClique (oddClique G a b) := by
  intro x hx y hy hxy
  rcases hx with (rfl | rfl) | hx <;> rcases hy with (rfl | rfl) | hy
  all_goals first
    | exact absurd rfl hxy | exact hab.adj | exact hab.adj.symm
    | exact hy.2.1 | exact hy.2.2.1 | exact hx.2.1.symm | exact hx.2.2.1.symm | exact hG.2 hx hy hxy

private lemma exists_two_avoid_pair {V : Type*} {p₀ p₁ p₂ p₃ : V}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) (u v : V) :
    ∃ r s : V, r ∈ ({p₀, p₁, p₂, p₃} : Set V) ∧ s ∈ ({p₀, p₁, p₂, p₃} : Set V) ∧
      r ≠ s ∧ r ≠ u ∧ r ≠ v ∧ s ≠ u ∧ s ≠ v := by
  classical
  let s : Finset V := {p₀, p₁, p₂, p₃}
  have hs : s.card = 4 := by simp [s, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  have huv_le : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have hcard : 1 < (s \ {u, v}).card := by have := Finset.le_card_sdiff {u, v} s; omega
  obtain ⟨r, hr, t, ht, hrt⟩ := Finset.one_lt_card.mp hcard
  simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr ht
  exact ⟨r, t, hr.1, ht.1, hrt, hr.2.1, hr.2.2, ht.2.1, ht.2.2⟩

private lemma oddClique_subset_and_inOddTri {V : Type*} {G : SimpleGraph V}
    (hG : IsVanRooijWilf G) {a b u v : V} (hab : InOddTri G a b)
    (hu : u ∈ oddClique G a b) (hv : v ∈ oddClique G a b) (huv : u ≠ v) :
    InOddTri G u v ∧ oddClique G a b ⊆ oddClique G u v := by
  have hcl := oddClique_isClique hG hab
  obtain ⟨c₀, hc₀⟩ := hab
  have ha_mem : a ∈ oddClique G a b := Or.inl (Or.inl rfl)
  have hb_mem : b ∈ oddClique G a b := Or.inl (Or.inr rfl)
  have hc₀_mem : c₀ ∈ oddClique G a b := Or.inr hc₀
  by_cases h4 : ∃ d ∈ oddClique G a b, d ≠ a ∧ d ≠ b ∧ d ≠ c₀
  · obtain ⟨d, hd_mem, hda, hdb, hdc₀⟩ := h4
    obtain ⟨r, s, hr4, hs4, hrs, hru, hrv, hsu, hsv⟩ :=
      exists_two_avoid_pair hc₀.1.ne hc₀.2.1.ne hda.symm hc₀.2.2.1.ne hdb.symm hdc₀.symm u v
    have hr_mem : r ∈ oddClique G a b := by rcases hr4 with rfl | rfl | rfl | rfl <;> assumption
    have hs_mem : s ∈ oddClique G a b := by rcases hs4 with rfl | rfl | rfl | rfl <;> assumption
    have hod_r : IsOddTriangleTriple G u v r :=
      isOddTriangleTriple_of_k4 (hcl hu hv huv) (hcl hu hr_mem hru.symm) (hcl hv hr_mem hrv.symm)
        (hcl hs_mem hu hsu) (hcl hs_mem hv hsv) (hcl hs_mem hr_mem hrs.symm)
    refine ⟨⟨r, hod_r⟩, fun z hz ↦ ?_⟩
    by_cases hzu : z = u
    · exact Or.inl (Or.inl hzu)
    · by_cases hzv : z = v
      · exact Or.inl (Or.inr hzv)
      · by_cases hzr : z = r
        · exact hzr ▸ Or.inr hod_r
        · exact Or.inr (isOddTriangleTriple_of_k4 (hcl hu hv huv) (hcl hu hz (Ne.symm hzu))
            (hcl hv hz (Ne.symm hzv)) (hcl hr_mem hu hru) (hcl hr_mem hv hrv)
            (hcl hr_mem hz (Ne.symm hzr)))
  · push Not at h4
    have hu3 : u = a ∨ u = b ∨ u = c₀ := by by_contra! h; exact h.2.2 (h4 u hu h.1 h.2.1)
    have hv3 : v = a ∨ v = b ∨ v = c₀ := by by_contra! h; exact h.2.2 (h4 v hv h.1 h.2.1)
    have hsub3 : oddClique G a b ⊆ ({a, b, c₀} : Set V) := fun z hz ↦ by
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr (Or.inl hzb)
        · exact Or.inr (Or.inr (h4 z hz hza hzb))
    have htri3 : ∀ {x y w : V}, IsOddTriangleTriple G x y w →
        ({a, b, c₀} : Set V) ⊆ ({x, y, w} : Set V) →
        InOddTri G x y ∧ oddClique G a b ⊆ oddClique G x y :=
      fun hxyw hperm ↦ ⟨⟨_, hxyw⟩, hsub3.trans fun z hz ↦ by
        rcases hperm hz with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hxyw⟩
    rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact htri3 hc₀ fun _ hz ↦ hz
    · exact htri3 hc₀.symm_bc fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
    · exact htri3 hc₀.symm_ab fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
    · exact absurd rfl huv
    · exact htri3 hc₀.symm_ab.symm_bc fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
    · exact htri3 hc₀.symm_ac.symm_bc fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
    · exact htri3 hc₀.symm_ac fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
    · exact absurd rfl huv

private lemma oddClique_eq_of_mem {V : Type*} {G : SimpleGraph V} (hG : IsVanRooijWilf G)
    {a b u v : V} (hab : InOddTri G a b)
    (hu : u ∈ oddClique G a b) (hv : v ∈ oddClique G a b) (huv : u ≠ v) :
    InOddTri G u v ∧ oddClique G u v = oddClique G a b := by
  obtain ⟨huv_odd, hsub1⟩ := oddClique_subset_and_inOddTri hG hab hu hv huv
  obtain ⟨_, hsub2⟩ := oddClique_subset_and_inOddTri hG huv_odd
    (hsub1 (Or.inl (Or.inl rfl))) (hsub1 (Or.inl (Or.inr rfl))) hab.adj.ne
  exact ⟨huv_odd, Set.Subset.antisymm hsub2 hsub1⟩

private lemma exists_isKrauszPartition_of_no_doubleEvenDiamond {V : Type u} {G : SimpleGraph V}
    (hG : IsVanRooijWilf G)
    (hnoEE : ¬ ∃ a b c d : V, c ≠ d ∧ ¬ G.Adj c d ∧
      IsEvenTriangleTriple G a b c ∧ IsEvenTriangleTriple G a b d) :
    ∃ ℐ : Set (Set V), IsKrauszPartition G ℐ := by
  classical
  let 𝒮 : Set (Set V) :=
    {S | (∃ a b, InOddTri G a b ∧ S = oddClique G a b) ∨
         (∃ a b, G.Adj a b ∧ ¬ InOddTri G a b ∧ S = {a, b})}
  have hcl : ∀ s : 𝒮, G.IsClique s.val := by
    rintro ⟨S, ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, _, rfl⟩⟩
    · exact oddClique_isClique hG hab
    · intro x hx y hy hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first | exact absurd rfl hxy | exact hab | exact hab.symm
  have hedge_char : ∀ {S : Set V}, S ∈ 𝒮 → ∀ {u v : V}, u ≠ v → u ∈ S → v ∈ S →
      (InOddTri G u v ∧ S = oddClique G u v) ∨ (¬ InOddTri G u v ∧ S = {u, v}) := by
    rintro S (⟨a, b, hab, rfl⟩ | ⟨a, b, _, hno, rfl⟩) u v huv hu hv
    · exact Or.inl ⟨(oddClique_eq_of_mem hG hab hu hv huv).1,
        (oddClique_eq_of_mem hG hab hu hv huv).2.symm⟩
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inr ⟨hno, rfl⟩
      · exact Or.inr ⟨fun h ↦ hno h.symm, by ext z; simp [or_comm]⟩
      · exact absurd rfl huv
  have hedge : ∀ ⦃u v : V⦄, G.Adj u v → ∃! s : 𝒮, u ∈ s.val ∧ v ∈ s.val := by
    intro u v huv
    by_cases hodd : InOddTri G u v
    · refine ⟨⟨oddClique G u v, Or.inl ⟨u, v, hodd, rfl⟩⟩,
        ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)⟩, fun s ⟨hus, hvs⟩ ↦ Subtype.ext ?_⟩
      exact (hedge_char s.property huv.ne hus hvs).elim And.right fun h ↦ absurd hodd h.1
    · refine ⟨⟨{u, v}, Or.inr ⟨u, v, huv, hodd, rfl⟩⟩, ⟨Or.inl rfl, Or.inr rfl⟩,
        fun s ⟨hus, hvs⟩ ↦ Subtype.ext ?_⟩
      exact (hedge_char s.property huv.ne hus hvs).elim (fun h ↦ absurd h.1 hodd) And.right
  have hex_other : ∀ (s : 𝒮) (v : V), ∃ x ∈ s.val, x ≠ v := by
    rintro ⟨S, ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, _, rfl⟩⟩ v
    · exact if hva : v = a then ⟨b, Or.inl (Or.inr rfl), hva ▸ hab.adj.ne.symm⟩
        else ⟨a, Or.inl (Or.inl rfl), Ne.symm hva⟩
    · exact if hva : v = a then ⟨b, Or.inr rfl, hva ▸ hab.ne.symm⟩
        else ⟨a, Or.inl rfl, Ne.symm hva⟩
  have hnot_mem : ∀ {v : V} {s s' : 𝒮} {x : V}, s ≠ s' → v ∈ s.val → v ∈ s'.val →
      x ∈ s'.val → x ≠ v → x ∉ s.val := fun hne hvs hvs' hxs' hxv hxs ↦ by
    obtain ⟨_, _, huniq⟩ := hedge (hcl _ hvs' hxs' hxv.symm)
    exact hne ((huniq _ ⟨hvs, hxs⟩).trans (huniq _ ⟨hvs', hxs'⟩).symm)
  have hnot_three : ∀ (v : V) (s₁ s₂ s₃ : 𝒮) (x₁ x₂ x₃ : V),
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → v ∈ s₁.val → v ∈ s₂.val → v ∈ s₃.val →
      x₁ ∈ s₁.val → x₂ ∈ s₂.val → x₃ ∈ s₃.val → x₁ ≠ v → x₂ ≠ v → x₃ ≠ v → ¬ G.Adj x₁ x₂ := by
    intro v s₁ s₂ s₃ x₁ x₂ x₃ h12 h13 h23 hv1 hv2 hv3 hx1 hx2 hx3 hx1v hx2v hx3v hadj12
    have hvx1 : G.Adj v x₁ := hcl s₁ hv1 hx1 hx1v.symm
    have hvx2 : G.Adj v x₂ := hcl s₂ hv2 hx2 hx2v.symm
    have hvx3 : G.Adj v x₃ := hcl s₃ hv3 hx3 hx3v.symm
    have hnot_odd : ∀ {s s' : 𝒮} {x y : V}, s ≠ s' → v ∈ s.val → v ∈ s'.val →
        x ∈ s.val → y ∈ s'.val → x ≠ v → y ≠ v → ¬ IsOddTriangleTriple G v x y := by
      intro s s' x y hne hvs hvs' hxs hys' hxv hyv hod
      rcases hedge_char s.property hxv.symm hvs hxs with ⟨_, heq⟩ | ⟨hno, _⟩
      · exact hnot_mem hne hvs hvs' hys' hyv (heq ▸ Or.inr hod)
      · exact hno ⟨y, hod⟩
    have hx23 : x₂ ≠ x₃ := fun h ↦ hnot_mem h23 hv2 hv3 hx3 hx3v (h ▸ hx2)
    have hx13 : x₁ ≠ x₃ := fun h ↦ hnot_mem h13 hv1 hv3 hx3 hx3v (h ▸ hx1)
    have heven12 : IsEvenTriangleTriple G v x₁ x₂ :=
      ⟨hvx1, hvx2, hadj12, hnot_odd h12 hv1 hv2 hx1 hx2 hx1v hx2v⟩
    rcases heven12.adj_cases x₃ with ⟨hnv, _, _⟩ | ⟨_, h31, hn32⟩ | ⟨_, hn31, h32⟩ | ⟨hnv, _, _⟩
    · exact hnv hvx3.symm
    · exact hnoEE ⟨v, x₁, x₂, x₃, hx23, fun h ↦ hn32 h.symm, heven12,
        ⟨hvx1, hvx3, h31.symm, hnot_odd h13 hv1 hv3 hx1 hx3 hx1v hx3v⟩⟩
    · exact hnoEE ⟨v, x₂, x₁, x₃, hx13, fun h ↦ hn31 h.symm, heven12.symm_bc,
        ⟨hvx2, hvx3, h32.symm, hnot_odd h23 hv2 hv3 hx2 hx3 hx2v hx3v⟩⟩
    · exact hnv hvx3.symm
  refine exists_isKrauszPartition_of_indexed_cliques Subtype.val hcl hedge ?_
  intro v s₁ s₂ s₃ hv1 hv2 hv3
  by_contra! hne
  rcases hne with ⟨h12, h13, h23⟩
  obtain ⟨x₁, hx1, hx1v⟩ := hex_other s₁ v
  obtain ⟨x₂, hx2, hx2v⟩ := hex_other s₂ v
  obtain ⟨x₃, hx3, hx3v⟩ := hex_other s₃ v
  have hx12 : x₁ ≠ x₂ := fun h ↦ hnot_mem h12 hv1 hv2 hx2 hx2v (h ▸ hx1)
  have hx13 : x₁ ≠ x₃ := fun h ↦ hnot_mem h13 hv1 hv3 hx3 hx3v (h ▸ hx1)
  have hx23 : x₂ ≠ x₃ := fun h ↦ hnot_mem h23 hv2 hv3 hx3 hx3v (h ▸ hx2)
  rcases adj_of_three_neighbors hG.1 (hcl s₁ hv1 hx1 hx1v.symm) (hcl s₂ hv2 hx2 hx2v.symm)
      (hcl s₃ hv3 hx3 hx3v.symm) hx12 hx13 hx23 with h | h | h
  · exact hnot_three v s₁ s₂ s₃ x₁ x₂ x₃ h12 h13 h23 hv1 hv2 hv3 hx1 hx2 hx3 hx1v hx2v hx3v h
  · exact hnot_three v s₁ s₃ s₂ x₁ x₃ x₂ h13 h12 h23.symm hv1 hv3 hv2 hx1 hx3 hx2 hx1v hx3v hx2v h
  · exact hnot_three v s₂ s₃ s₁ x₂ x₃ x₁ h23 h12.symm h13.symm hv2 hv3 hv1 hx2 hx3 hx1
      hx2v hx3v hx1v h

end NoDoubleEvenDiamond

/-! ### 4. The van Rooij–Wilf Theorem -/

section MainTheorem

private lemma exists_isKrauszPartition_of_connected_isVanRooijWilf {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) (hG : IsVanRooijWilf G) :
    ∃ ℐ : Set (Set V), IsKrauszPartition G ℐ := by
  by_cases hEE : ∃ a b c d : V, c ≠ d ∧ ¬ G.Adj c d ∧
      IsEvenTriangleTriple G a b c ∧ IsEvenTriangleTriple G a b d
  · obtain ⟨a, b, c, d, hcd, hncd, habc, habd⟩ := hEE
    exact exists_isKrauszPartition_of_doubleEvenDiamond hconn hG hcd hncd habc habd
  · exact exists_isKrauszPartition_of_no_doubleEvenDiamond hG hEE

/-- Every simple graph (finite or infinite) satisfying the van Rooij–Wilf condition admits a
Krausz clique partition. -/
theorem IsVanRooijWilf.exists_isKrauszPartition {V : Type u} {G : SimpleGraph V}
    (hG : IsVanRooijWilf G) : ∃ ℐ : Set (Set V), IsKrauszPartition G ℐ := by
  classical
  have hcomp : ∀ K : G.ConnectedComponent,
      ∃ ℐ : Set (Set K.supp), IsKrauszPartition K.toSimpleGraph ℐ := fun K ↦
    exists_isKrauszPartition_of_connected_isVanRooijWilf K.connected_toSimpleGraph
      (Embedding.isVanRooijWilf (_root_.SimpleGraph.Embedding.induce K.supp) hG)
  choose ℐK hℐK using hcomp
  refine exists_isKrauszPartition_of_indexed_cliques
    (ι := Σ K : G.ConnectedComponent, ℐK K) (fun p ↦ Subtype.val '' p.2.val) ?_ ?_ ?_
  · rintro ⟨K, C, hC⟩ x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ hxy
    exact (hℐK K).isClique hC hu hv (fun h ↦ hxy (congrArg Subtype.val h))
  · intro u v huv
    obtain ⟨K, huK⟩ : ∃ K : G.ConnectedComponent, u ∈ K.supp := ⟨G.connectedComponentMk u, rfl⟩
    have hvK : v ∈ K.supp := (K.mem_supp_congr_adj huv).mp huK
    obtain ⟨C, ⟨hC, hui, hvi⟩, huniq⟩ := (hℐK K).existsUnique_mem (u := ⟨u, huK⟩) (v := ⟨v, hvK⟩)
      huv
    refine ⟨⟨K, ⟨C, hC⟩⟩, ⟨⟨⟨u, huK⟩, hui, rfl⟩, ⟨⟨v, hvK⟩, hvi, rfl⟩⟩, ?_⟩
    rintro ⟨K', ⟨C', hC'⟩⟩ ⟨⟨u', hu', huq⟩, ⟨v', hv', hveq⟩⟩
    have hKK' : K = K' :=
        huK.symm.trans ((congrArg G.connectedComponentMk huq.symm).trans u'.property)
    cases hKK'
    have hu'_eq : u' = ⟨u, huK⟩ := Subtype.ext huq
    have hv'_eq : v' = ⟨v, hvK⟩ := Subtype.ext hveq
    exact congrArg (Sigma.mk K) (Subtype.ext (huniq C' ⟨hC', hu'_eq ▸ hu', hv'_eq ▸ hv'⟩))
  · rintro v ⟨K₁, ⟨C₁, hC₁⟩⟩ ⟨K₂, ⟨C₂, hC₂⟩⟩ ⟨K₃, ⟨C₃, hC₃⟩⟩
      ⟨u₁, hu₁, h1⟩ ⟨u₂, hu₂, h2⟩ ⟨u₃, hu₃, h3⟩
    have h12 : K₁ = K₂ :=
      u₁.property.symm.trans ((congrArg G.connectedComponentMk
          (h1.trans h2.symm)).trans u₂.property)
    cases h12
    have h13 : K₁ = K₃ :=
      u₁.property.symm.trans ((congrArg G.connectedComponentMk
          (h1.trans h3.symm)).trans u₃.property)
    cases h13
    have hu2' : u₂ = u₁ := Subtype.ext (h2.trans h1.symm)
    have hu3' : u₃ = u₁ := Subtype.ext (h3.trans h1.symm)
    rcases (hℐK K₁).mem_triple_eq hC₁ hu₁ hC₂ (hu2' ▸ hu₂) hC₃ (hu3' ▸ hu₃) with
      h | h | h
    · exact Or.inl (congrArg (Sigma.mk K₁) (Subtype.ext h))
    · exact Or.inr (Or.inl (congrArg (Sigma.mk K₁) (Subtype.ext h)))
    · exact Or.inr (Or.inr (congrArg (Sigma.mk K₁) (Subtype.ext h)))

/-- Sufficiency direction of the van Rooij–Wilf theorem: every simple graph (finite or infinite)
satisfying `IsVanRooijWilf` is a line graph. -/
theorem IsVanRooijWilf.isLineGraph {V : Type u} {G : SimpleGraph V} (hG : IsVanRooijWilf G) :
    IsLineGraph G :=
  (isLineGraph_iff_exists_isKrauszPartition G).mpr hG.exists_isKrauszPartition

/-- **The van Rooij–Wilf Theorem (1965)**: a simple graph `G` (finite or infinite) is a line graph
if and only if `G` is claw-free and whenever two odd triangles share an edge, their opposite
vertices are adjacent (`IsVanRooijWilf G`). -/
theorem isLineGraph_iff_isVanRooijWilf {V : Type u} (G : SimpleGraph V) :
    IsLineGraph G ↔ IsVanRooijWilf G :=
  ⟨IsLineGraph.isVanRooijWilf, IsVanRooijWilf.isLineGraph⟩

end MainTheorem

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Every edgeless graph satisfies the van Rooij–Wilf condition. -/
theorem isVanRooijWilf_bot (V : Type*) : IsVanRooijWilf (⊥ : SimpleGraph V) :=
  isLineGraph_bot.isVanRooijWilf

/-- The `4`-cycle `cycleGraph 4` satisfies the van Rooij–Wilf condition. -/
theorem isVanRooijWilf_cycleGraph_four : IsVanRooijWilf (cycleGraph 4) :=
  isLineGraph_cycleGraph_four.isVanRooijWilf

private def diamAdj (p q : Fin 4) : Bool :=
  p != q && !((p == 2 && q == 3) || (p == 3 && q == 2))

private lemma diamAdj_no_claw (v1 : Fin 4) :
    ∀ (v2 v3 : Fin 4), v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      ¬ diamAdj v1 v2 = true → ¬ diamAdj v1 v3 = true → False := by
  fin_cases v1 <;> decide

private lemma diamAdj_no_odd_tri (a : Fin 4) :
    ∀ (b c x : Fin 4), diamAdj a b = true → diamAdj a c = true → diamAdj b c = true →
      ((diamAdj x a = true ∧ diamAdj x b = true ∧ diamAdj x c = true) ∨
       (diamAdj x a = true ∧ ¬ diamAdj x b = true ∧ ¬ diamAdj x c = true) ∨
       (¬ diamAdj x a = true ∧ diamAdj x b = true ∧ ¬ diamAdj x c = true) ∨
       (¬ diamAdj x a = true ∧ ¬ diamAdj x b = true ∧ diamAdj x c = true)) → False := by
  fin_cases a <;> decide

/-- The diamond graph $(K_4 - e)$ obtained by deleting edge `{2, 3}` from `⊤ : SimpleGraph (Fin 4)`
satisfies the van Rooij–Wilf condition (its two shared-edge triangles `{0, 1, 2}` and `{0, 1, 3}`
are both even). -/
theorem isVanRooijWilf_deleteEdges_top_four :
    IsVanRooijWilf ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) := by
  have hadj : ∀ p q : Fin 4,
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).Adj p q ↔ diamAdj p q = true := by
    intro p q; fin_cases p <;> fin_cases q <;> simp [diamAdj, deleteEdges_adj, Sym2.eq]
  refine ⟨?_, fun a b c _ ⟨hab, hac, hbc, x, hx⟩ _ _ ↦ ?_⟩
  · rw [isClawFree_iff_isInducedSubgraphFree_beinekeL1, isInducedSubgraphFree_iff, isEmpty_iff]
    intro f
    exact diamAdj_no_claw (f 1) (f 2) (f 3) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp ((hadj _ _).mpr h)) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp ((hadj _ _).mpr h)) (by decide))
  · simp only [hadj] at hab hac hbc hx
    exact (diamAdj_no_odd_tri a b c x hab hac hbc hx).elim

/-- The diamond graph `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}` is a line graph, obtained
directly from the sufficiency direction of the van Rooij–Wilf theorem. -/
theorem isLineGraph_deleteEdges_top_four :
    IsLineGraph ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) :=
  isVanRooijWilf_deleteEdges_top_four.isLineGraph

end Witnesses

end PaperLib.SimpleGraph
