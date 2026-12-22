/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Combinatorics.SimpleGraph.CyclePowerGraph
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Four-Vertex Cuts, Uncrossing, and Degree-Four Neighborhoods

This module develops 4-vertex cut uncrossing machinery, existence of degree-4 vertices outside
an excluded vertex set `U₀` of cardinality at most `3`, and local degree-4 neighborhood
classification for finite 4-vertex-connected simple graphs under standard Lean axioms:

1. **4-vertex cuts (`FourCut`) and crossing-link uncrossing**: finite separation refutation,
   `FourCut` symmetry, minimal-side connectedness (`FourCut.connected_induce_A_of_min`), lifting
   non-4-contractible edges (`exists_fourCut_of_not_isVertexConnected_contractEdge`), crossing-link
   identities, zero-corner-neighbor bounds, and minimal-fragment uncrossing
   (`not_badEdge_touching_min_fourCut`).
2. **Degree-4 vertices outside an excluded triple**: existence of `z ∈ degFourFinset G` outside
   `U₀` whenever `U₀.card ≤ 3`, every `FourCut` side meets `V \ U₀`, and every edge not
   contained in `U₀` lies in a `FourCut` separator (`exists_mem_degFourFinset_notMem`), together
   with the canonical `U₀ = ∅` Martinov specialization (`nonempty_degFourFinset`).
3. **Degree-4 neighborhood classification and 6-vertex cycle squares**: exclusion of triangles,
   degree-3 stars, and isolated-plus-edge configurations (`not_isolated_and_edge_in_neighborSet`),
   classification into `IsC4At` or `IsP4At` (`c4_or_p4_of_deg_two_in_neighbor`), `P₄`-step
   propagation (`p4_step_neighbor`, `forall_isP4At_of_isP4At`), and the 6-vertex isomorphism
   `G ≃g (SimpleGraph.cycleGraph 6).graphPower 2` from any `C₄`-neighborhood
   (`iso_cyclePowerSix_of_isC4At`).

## Main definitions

* `FourCut`: a 4-vertex cut `(A, T, B)` of a finite simple graph `G`.
* `degFourFinset`: the finset of vertices of `G` of degree `4`.
* `IsP4At`, `IsC4At`: predicates asserting that `G.neighborFinset z` induces `P₄` or `C₄`.

## Main results

* `exists_fourCut_of_not_isVertexConnected_contractEdge`, `FourCut.connected_induce_A_of_min`.
* `not_badEdge_touching_min_fourCut`, `exists_mem_degFourFinset_notMem`, `nonempty_degFourFinset`.
* `not_isolated_and_edge_in_neighborSet`, `c4_or_p4_of_deg_two_in_neighbor`, `p4_step_neighbor`,
  `forall_isP4At_of_isP4At`, `iso_cyclePowerSix_of_isC4At`.

## References

* N. Martinov, *Uncontractable 4-connected graphs*, Journal of Graph Theory 6 (1982), no. 3,
  343–344, DOI `10.1002/jgt.3190060310`.
* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

/-! ### 1. Finite Separation Refutation and 4-Vertex Cuts -/

section FinsetHelpers

variable {V : Type*} [DecidableEq V]

/-- A 4-vertex-connected graph admits no vertex cut of cardinality less than `4`. -/
theorem not_sep_of_isVertexConnected_four {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) {X S : Finset V} {x₀ y₀ : V}
    (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∉ X ∪ S) (hXS : Disjoint X S) (hS : S.card < 4)
    (hclosed : ∀ x ∈ X, ∀ z : V, G.Adj x z → z ∈ X ∪ S) : False := by
  let Sc : Set V := (S : Set V)ᶜ
  have hs_lt : (S : Set V).encard < 4 := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS
  obtain ⟨p⟩ := (SimpleGraph.isVertexConnected_iff.mp h4).2 hs_lt
    ⟨x₀, Finset.disjoint_left.mp hXS hx₀⟩ ⟨y₀, fun h ↦ hy₀ (Finset.mem_union_right _ h)⟩
  have hwalk : ∀ {a b : Sc} (_ : (G.induce Sc).Walk a b), a.val ∈ X → b.val ∈ X := by
    intro a b q hstart; induction q with
    | nil => exact hstart
    | @cons u w _ hadj _ ih =>
      exact ih ((Finset.mem_union.mp (hclosed u.val hstart w.val hadj)).resolve_right w.property)
  exact hy₀ (Finset.mem_union_left _ (hwalk p hx₀))

private lemma subset_union_of_closed_card_lt_four {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) {K S : Finset V} {x₀ : V} (hx₀ : x₀ ∈ K)
    (hKS : Disjoint K S) (hS : S.card < 4)
    (hclosed : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∪ S) (v : V) : v ∈ K ∪ S := by
  by_contra hv; exact not_sep_of_isVertexConnected_four h4 hx₀ hv hKS hS hclosed

private lemma card_triple_le (a b c : V) : ({a, b, c} : Finset V).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

private lemma quad_subset {a b c d : V} {S : Finset V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : ({a, b, c, d} : Finset V) ⊆ S := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma quad_swap23 (a b c d : V) : ({a, c, b, d} : Finset V) = {a, b, c, d} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma quad_pairwise_ne_of_card_four {p₁ p₂ p₃ p₄ : V}
    (h : ({p₁, p₂, p₃, p₄} : Finset V).card = 4) :
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  have c2 := card_triple_le p₂ p₃ p₄
  have c3 := Finset.card_insert_le p₃ ({p₄} : Finset V)
  have hp1 : p₁ ∉ ({p₂, p₃, p₄} : Finset V) := fun hm ↦ by
    rw [Finset.insert_eq_of_mem hm] at h; omega
  have hp2 : p₂ ∉ ({p₃, p₄} : Finset V) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem hp1, Finset.insert_eq_of_mem hm] at h
    simp only [Finset.card_singleton] at c3; omega
  have hp3 : p₃ ∉ ({p₄} : Finset V) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem hp1, Finset.card_insert_of_notMem hp2,
      Finset.insert_eq_of_mem hm, Finset.card_singleton] at h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hp3; tauto

private lemma eq_quad_of_mem_card_four {S : Finset V} (hcard : S.card = 4) {p₁ p₂ p₃ p₄ : V}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hp₄ : p₄ ∈ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) : S = {p₁, p₂, p₃, p₄} := by
  have hq4 : ({p₁, p₂, p₃, p₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact (Finset.eq_of_subset_of_card_le (quad_subset hp₁ hp₂ hp₃ hp₄) (by omega)).symm

private lemma exists_fourth_of_three_mem_card_four {S : Finset V} (hcard : S.card = 4)
    {p₁ p₂ p₃ : V} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    ∃ p₄ ∈ S, p₁ ≠ p₄ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧ S = {p₁, p₂, p₃, p₄} := by
  let T₃ : Finset V := {p₁, p₂, p₃}
  have hsub : T₃ ⊆ S := fun x hx ↦ by
    simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : T₃.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hsdiff : (S \ T₃).card = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨p₄, hp₄⟩ := Finset.card_eq_one.mp hsdiff
  obtain ⟨hp₄S, hp₄_not⟩ := Finset.mem_sdiff.mp (hp₄ ▸ Finset.mem_singleton_self p₄)
  have h14 : p₁ ≠ p₄ := fun h ↦ hp₄_not (h ▸ by simp [T₃])
  have h24 : p₂ ≠ p₄ := fun h ↦ hp₄_not (h ▸ by simp [T₃])
  have h34 : p₃ ≠ p₄ := fun h ↦ hp₄_not (h ▸ by simp [T₃])
  exact ⟨p₄, hp₄S, h14, h24, h34,
    eq_quad_of_mem_card_four hcard hp₁ hp₂ hp₃ hp₄S h12 h13 h14 h23 h24 h34⟩

end FinsetHelpers

section FintypeHelpers

variable {V : Type*} [Fintype V]

/-- The finset of vertices of `G` of degree `4`. -/
def degFourFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun z ↦ G.degree z = 4

/-- Membership in `degFourFinset G` characterizes vertices of degree `4`. -/
@[simp]
theorem mem_degFourFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} :
    z ∈ degFourFinset G ↔ G.degree z = 4 := by
  simp only [degFourFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_neighborFinset_of_mem_degFourFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (hz : z ∈ degFourFinset G) : (G.neighborFinset z).card = 4 := by
  rw [G.card_neighborFinset_eq_degree]; exact mem_degFourFinset_iff.mp hz

private lemma mem_degFourFinset_of_card_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V} (h : (G.neighborFinset z).card = 4) : z ∈ degFourFinset G := by
  rw [mem_degFourFinset_iff, ← G.card_neighborFinset_eq_degree]; exact h

/-- If every degree-4 neighborhood has maximum degree at most `1` and every incident edge at `x`
has a common `degFourFinset G`-neighbor, then every neighbor of `x` has degree `4`. -/
theorem subset_degFour_of_forall_adj_exists_common {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax1 : ∀ z ∈ degFourFinset G, ∀ a b c : V,
      G.Adj z a → G.Adj z b → G.Adj z c → G.Adj b a → G.Adj b c → a = c)
    {x : V} (hcom : ∀ y : V, G.Adj x y → ∃ z ∈ degFourFinset G, G.Adj z x ∧ G.Adj z y)
    {w : V} (hxw : G.Adj x w) : w ∈ degFourFinset G := by
  obtain ⟨z, hz, hzx, hzw⟩ := hcom w hxw
  obtain ⟨z', hz', hzx', hzz'⟩ := hcom z hzx.symm
  exact hmax1 z hz w x z' hzw hzx hzz'.symm hxw hzx'.symm ▸ hz'

end FintypeHelpers

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 4-vertex cut `(A, T, B)` partitioning `V` with `T.card = 4` and no `A`-`B` edges. -/
structure FourCut (G : SimpleGraph V) where
  /-- Left shore of the 4-vertex cut. -/
  A : Finset V
  /-- Four-vertex separator between `A` and `B`. -/
  T : Finset V
  /-- Right shore of the 4-vertex cut. -/
  B : Finset V
  disj_AT : Disjoint A T
  disj_AB : Disjoint A B
  disj_TB : Disjoint T B
  union_eq : A ∪ T ∪ B = Finset.univ
  card_T : T.card = 4
  nonempty_A : A.Nonempty
  nonempty_B : B.Nonempty
  no_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Symmetry of a `FourCut` exchanging sides `A` and `B`. -/
def FourCut.symm {G : SimpleGraph V} (C : FourCut G) : FourCut G where
  A := C.B; T := C.T; B := C.A
  disj_AT := C.disj_TB.symm; disj_AB := C.disj_AB.symm; disj_TB := C.disj_AT.symm
  union_eq := by rw [← C.union_eq]; ext v; simp only [Finset.mem_union]; tauto
  card_T := C.card_T; nonempty_A := C.nonempty_B; nonempty_B := C.nonempty_A
  no_adj := fun b hb a ha hadj ↦ C.no_adj a ha b hb hadj.symm

/-- Side `A` of `C.symm` is `C.B`. -/
@[simp]
theorem FourCut.symm_A {G : SimpleGraph V} (C : FourCut G) : C.symm.A = C.B := by cases C; rfl

/-- Separator `T` of `C.symm` is `C.T`. -/
@[simp]
theorem FourCut.symm_T {G : SimpleGraph V} (C : FourCut G) : C.symm.T = C.T := by cases C; rfl

/-- Side `B` of `C.symm` is `C.A`. -/
@[simp]
theorem FourCut.symm_B {G : SimpleGraph V} (C : FourCut G) : C.symm.B = C.A := by cases C; rfl

/-- Swapping the sides of a `FourCut` twice is the identity. -/
@[simp]
theorem FourCut.symm_symm {G : SimpleGraph V} (C : FourCut G) : C.symm.symm = C := by cases C; rfl

private lemma FourCut.card_sum {G : SimpleGraph V} (C : FourCut G) :
    C.A.card + 4 + C.B.card = Fintype.card V := by
  have h1 : Disjoint (C.A ∪ C.T) C.B := Finset.disjoint_union_left.mpr ⟨C.disj_AB, C.disj_TB⟩
  have hu := congrArg Finset.card C.union_eq
  rwa [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint C.disj_AT,
    C.card_T, Finset.card_univ] at hu

/-- Every vertex belongs to `C.A`, `C.T`, or `C.B`. -/
theorem FourCut.mem_cases {G : SimpleGraph V} (C : FourCut G) (v : V) :
    v ∈ C.A ∨ v ∈ C.T ∨ v ∈ C.B := by
  rcases Finset.mem_union.mp (C.union_eq.symm ▸ Finset.mem_univ v) with hAT | hB
  · exact (Finset.mem_union.mp hAT).imp_right Or.inl
  · exact Or.inr (Or.inr hB)

/-- Any neighbor of `a ∈ C.A` belongs to `C.A ∪ C.T`. -/
theorem FourCut.adj_mem_union_T {G : SimpleGraph V} (C : FourCut G) {a z : V}
    (ha : a ∈ C.A) (hadj : G.Adj a z) : z ∈ C.A ∪ C.T :=
  (C.mem_cases z).elim (Finset.mem_union_left _) fun h ↦
    h.elim (Finset.mem_union_right _) fun hzB ↦ (C.no_adj a ha z hzB hadj).elim

private lemma FourCut.orient_notMem_A {G : SimpleGraph V} (C₀ : FourCut G) {u v : V}
    (huv : G.Adj u v) : ∃ C : FourCut G, C.T = C₀.T ∧ u ∉ C.A ∧ v ∉ C.A := by
  by_cases huA : u ∈ C₀.A
  · exact ⟨C₀.symm, rfl, Finset.disjoint_left.mp C₀.disj_AB huA,
      fun hvB ↦ C₀.no_adj u huA v hvB huv⟩
  · by_cases hvA : v ∈ C₀.A
    · exact ⟨C₀.symm, rfl, fun huB ↦ C₀.no_adj v hvA u huB huv.symm,
        Finset.disjoint_left.mp C₀.disj_AB hvA⟩
    · exact ⟨C₀, rfl, huA, hvA⟩

/-- Every vertex of `C.T` in a 4-vertex-connected graph has a neighbor in `C.A`. -/
theorem FourCut.exists_adj_A {G : SimpleGraph V} (C : FourCut G)
    (h4 : G.IsVertexConnected 4) {t : V} (ht : t ∈ C.T) : ∃ a ∈ C.A, G.Adj t a := by
  by_contra! hno
  obtain ⟨a₀, ha₀⟩ := C.nonempty_A; obtain ⟨b₀, hb₀⟩ := C.nonempty_B
  refine not_sep_of_isVertexConnected_four h4 ha₀
    (fun hm ↦ (Finset.mem_union.mp hm).elim (fun h ↦ Finset.disjoint_left.mp C.disj_AB h hb₀)
      fun h ↦ Finset.disjoint_left.mp C.disj_TB (Finset.mem_of_mem_erase h) hb₀)
    (C.disj_AT.mono_right (Finset.erase_subset t C.T))
    (by rw [Finset.card_erase_of_mem ht, C.card_T]; omega) fun x hx z hxz ↦ ?_
  rcases Finset.mem_union.mp (C.adj_mem_union_T hx hxz) with hzA | hzT
  · exact Finset.mem_union_left _ hzA
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hno x hx (h ▸ hxz.symm), hzT⟩)

private lemma FourCut.exists_adj_B {G : SimpleGraph V} (C : FourCut G)
    (h4 : G.IsVertexConnected 4) {t : V} (ht : t ∈ C.T) : ∃ b ∈ C.B, G.Adj t b :=
  C.symm.exists_adj_A h4 ht

/-- When `C.A.card = 1`, the unique vertex of `C.A` is adjacent to every vertex of `C.T`. -/
theorem FourCut.adj_of_card_A_eq_one {G : SimpleGraph V} (C : FourCut G)
    (h4 : G.IsVertexConnected 4) (h1 : C.A.card = 1) {a t : V}
    (ha : a ∈ C.A) (ht : t ∈ C.T) : G.Adj a t := by
  obtain ⟨a', ha', hadj⟩ := C.exists_adj_A h4 ht
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  exact ((Finset.mem_singleton.mp (hz ▸ ha)).trans
    (Finset.mem_singleton.mp (hz ▸ ha')).symm) ▸ hadj.symm

/-- When `C.A.card = 1`, the neighborhood of `a ∈ C.A` equals `C.T`. -/
theorem FourCut.neighborFinset_of_card_A_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : FourCut G) (h4 : G.IsVertexConnected 4) (h1 : C.A.card = 1) {a : V} (ha : a ∈ C.A) :
    G.neighborFinset a = C.T := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have haz : a = z := Finset.mem_singleton.mp (hz ▸ ha)
  ext w; rw [G.mem_neighborFinset a w]
  exact ⟨fun hadj ↦ (Finset.mem_union.mp (C.adj_mem_union_T ha hadj)).resolve_left fun hwA ↦
    hadj.ne (haz.trans (Finset.mem_singleton.mp (hz ▸ hwA)).symm),
    C.adj_of_card_A_eq_one h4 h1 ha⟩

private lemma FourCut.two_le_card_A_of_not_adj {G : SimpleGraph V} (C : FourCut G)
    (h4 : G.IsVertexConnected 4) {z q t : V} (hz : z ∈ C.T) (ht : t ∈ C.T)
    (hq_only : ∀ a ∈ C.A, G.Adj z a → a = q) (hnot : ¬ G.Adj q t) : 2 ≤ C.A.card := by
  have hpos := C.nonempty_A.card_pos; by_contra! hlt
  obtain ⟨a, ha, hza⟩ := C.exists_adj_A h4 hz
  exact hnot (hq_only a ha hza ▸ C.adj_of_card_A_eq_one h4 (by omega) ha ht)

private def fourCutMkSdiff {G : SimpleGraph V} {A T : Finset V}
    (hAT : Disjoint A T) (hT : T.card = 4) (hA : A.Nonempty)
    (hB : (Finset.univ \ (A ∪ T)).Nonempty)
    (hno : ∀ a ∈ A, ∀ b ∈ Finset.univ \ (A ∪ T), ¬ G.Adj a b) : FourCut G where
  A := A; T := T; B := Finset.univ \ (A ∪ T); disj_AT := hAT
  disj_AB := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
  disj_TB := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hx)
  union_eq := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  card_T := hT; nonempty_A := hA; nonempty_B := hB; no_adj := hno

/-- If contracting `s(x, y)` breaks 4-connectivity on `6 ≤ |V|`, `{x, y}` lies in a `FourCut`. -/
theorem exists_fourCut_of_not_isVertexConnected_contractEdge {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (hV6 : 6 ≤ Fintype.card V) {x y : V}
    (hxy : G.Adj x y) (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected 4) :
    ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T := by
  classical
  let π := SimpleGraph.contractProj s(x, y)
  have hcardQ : 4 + 1 ≤ ENat.card (Quotient (SimpleGraph.edgeSetoid s(x, y))) := by
    have hnat := hxy.natCard_quotient_edgeSetoid_add_one
    rw [Nat.card_eq_fintype_card (α := V)] at hnat
    rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : 5 ≤ Nat.card _)
  rw [SimpleGraph.isVertexConnected_iff] at hnot; push Not at hnot
  obtain ⟨S, hS_lt, hnot_pre⟩ := hnot hcardQ
  let Sc : Set (Quotient (SimpleGraph.edgeSetoid s(x, y))) := Sᶜ
  have hnot_all : ¬ ∀ (c₁ c₂ : Sc),
      ((G.contractEdge s(x, y)).induce Sc).Reachable c₁ c₂ := hnot_pre
  push Not at hnot_all
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hnot_reach⟩ := hnot_all
  obtain ⟨u₁, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨u₂, rfl⟩ := Quotient.exists_rep c₂
  let T : Finset V := Finset.univ.filter fun v ↦ π v ∈ S
  let Tc : Set V := (T : Set V)ᶜ
  have hu₁T : u₁ ∈ Tc := by simp [Tc, T, show π u₁ ∉ S from hc₁]
  have hu₂T : u₂ ∈ Tc := by simp [Tc, T, show π u₂ ∉ S from hc₂]
  have hlift : ¬ (G.induce Tc).Reachable ⟨u₁, hu₁T⟩ ⟨u₂, hu₂T⟩ := by
    rintro ⟨p⟩; apply hnot_reach
    let f : Tc → Sc := fun a ↦ ⟨π a.val, fun h ↦ a.property (by simp [T, h])⟩
    have hstep : ∀ {a b : Tc} (_ : (G.induce Tc).Walk a b),
        ((G.contractEdge s(x, y)).induce Sc).Reachable (f a) (f b) := by
      intro a b q; induction q with
      | nil => exact .refl _
      | @cons v₁ v₂ _ hadj _ ih =>
        by_cases heq : π v₁.val = π v₂.val
        · exact (Subtype.ext heq : f v₁ = f v₂) ▸ ih
        · exact (SimpleGraph.Adj.reachable (G := (G.contractEdge s(x, y)).induce Sc)
            (SimpleGraph.contractEdge_adj_iff.mpr ⟨heq, v₁.val, v₂.val, hadj, rfl, rfl⟩)).trans ih
    exact hstep p
  have hT_ge4 : 4 ≤ T.card := by
    by_contra! hlt
    have henc : (T : Set V).encard < 4 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
    exact hlift ((SimpleGraph.isVertexConnected_iff.mp h4).2 henc ⟨u₁, hu₁T⟩ ⟨u₂, hu₂T⟩)
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS_lt.trans_le le_top)
  have hS_ncard : S.ncard ≤ 3 := by
    rw [← hS_fin.cast_ncard_eq] at hS_lt; norm_cast at hS_lt; omega
  have hinj : Set.InjOn π ((T.erase y : Finset V) : Set V) := fun a ha b hb hab ↦
    (SimpleGraph.contractProj_eq_iff.mp hab).elim id fun hp ↦
      (Sym2.eq_iff.mp hp).elim (fun ⟨_, h⟩ ↦ ((Finset.mem_erase.mp hb).1 h).elim)
        fun ⟨h, _⟩ ↦ ((Finset.mem_erase.mp ha).1 h).elim
  have herase_le : (T.erase y).card ≤ 3 := by
    have h1 : ((T.erase y : Finset V) : Set V).ncard ≤ S.ncard := by
      rw [← hinj.ncard_image]
      exact Set.ncard_le_ncard
        (by rintro _ ⟨a, ha, rfl⟩; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2)
        hS_fin
    rw [Set.ncard_coe_finset] at h1; omega
  have hyT : y ∈ T := by by_contra hy; rw [Finset.erase_eq_of_notMem hy] at herase_le; omega
  have hT_card : T.card = 4 := by have := Finset.card_erase_of_mem hyT; omega
  have hπxy : π x = π y := SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
    rw [hπxy]; exact (Finset.mem_filter.mp hyT).2⟩
  let A : Finset V := Finset.univ.filter fun w ↦
    ∃ hw : w ∈ Tc, (G.induce Tc).Reachable ⟨u₁, hu₁T⟩ ⟨w, hw⟩
  have hdisj_AT : Disjoint A T := Finset.disjoint_left.mpr fun _ hwA hwT ↦
    let ⟨_, hw_not, _⟩ := Finset.mem_filter.mp hwA; hw_not hwT
  have hu₁A : u₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁T, .refl _⟩
  have hu₂B : u₂ ∈ Finset.univ \ (A ∪ T) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₂, fun hm ↦
    (Finset.mem_union.mp hm).elim (fun hA ↦ let ⟨_, _, hr⟩ := Finset.mem_filter.mp hA; hlift hr)
      hu₂T⟩
  refine ⟨fourCutMkSdiff hdisj_AT hT_card ⟨u₁, hu₁A⟩ ⟨u₂, hu₂B⟩ fun a ha b hb hadj ↦ ?_,
    hxT, hyT⟩
  have hbT : b ∈ Tc := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ h)
  obtain ⟨_, haT, hr⟩ := Finset.mem_filter.mp ha
  exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ b, hbT, hr.trans (SimpleGraph.Adj.reachable (G := G.induce Tc) hadj)⟩))

/-- A `FourCut` minimizing `C.A.card` for fixed separator `C.T` has connected `G[C.A]`. -/
theorem FourCut.connected_induce_A_of_min {G : SimpleGraph V} (C : FourCut G)
    (hmin : ∀ C' : FourCut G, C'.T = C.T → C.A.card ≤ C'.A.card) :
    (G.induce (C.A : Set V)).Connected := by
  classical
  obtain ⟨a₀, ha₀⟩ := C.nonempty_A
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u w ↦ ?_, ⟨⟨a₀, ha₀⟩⟩⟩
  by_contra hnot
  let A' : Finset V := C.A.filter fun x ↦
    ∃ hx : x ∈ C.A, (G.induce (C.A : Set V)).Reachable u ⟨x, hx⟩
  have huA' : u.val ∈ A' := Finset.mem_filter.mpr ⟨u.property, u.property, .refl _⟩
  have hw_not : w.val ∉ A' := fun hw ↦ let ⟨_, _, hr⟩ := Finset.mem_filter.mp hw; hnot hr
  have hsub : A' ⊆ C.A := Finset.filter_subset _ _
  have hlt : A'.card < C.A.card := Finset.card_lt_card ⟨hsub, fun h ↦ hw_not (h w.property)⟩
  obtain ⟨b₀, hb₀⟩ := C.nonempty_B
  have hb₀B' : b₀ ∈ Finset.univ \ (A' ∪ C.T) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₀, fun h ↦
    (Finset.mem_union.mp h).elim (fun hA' ↦ Finset.disjoint_left.mp C.disj_AB (hsub hA') hb₀)
      fun hT ↦ Finset.disjoint_left.mp C.disj_TB hT hb₀⟩
  let C' : FourCut G := fourCutMkSdiff (C.disj_AT.mono_left hsub) C.card_T
    ⟨u.val, huA'⟩ ⟨b₀, hb₀B'⟩ fun x hx y hy hxy ↦ by
      rcases Finset.mem_union.mp (C.adj_mem_union_T (hsub hx) hxy) with hyA | hyT
      · obtain ⟨_, hxA, hrx⟩ := Finset.mem_filter.mp hx
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hyA, hyA, hrx.trans (SimpleGraph.Adj.reachable (G := G.induce (C.A : Set V)) hxy)⟩))
      · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hyT)
  exact not_le_of_gt hlt (hmin C' rfl)

/-! ### 2. Crossing Links, Zero-Corner-Neighbor Bound, and Uncrossing -/

private def linkAC {G : SimpleGraph V} (C₁ C₂ : FourCut G) : Finset V :=
  (C₁.A ∩ C₂.T) ∪ (C₁.T ∩ C₂.T) ∪ (C₁.T ∩ C₂.A)

private lemma card_linkAC_eq {G : SimpleGraph V} (C₁ C₂ : FourCut G) :
    (linkAC C₁ C₂).card =
      (C₁.A ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.A).card := by
  have d1 : Disjoint (C₁.A ∩ C₂.T) (C₁.T ∩ C₂.T) :=
    C₁.disj_AT.mono Finset.inter_subset_left Finset.inter_subset_left
  have d2 : Disjoint ((C₁.A ∩ C₂.T) ∪ (C₁.T ∩ C₂.T)) (C₁.T ∩ C₂.A) :=
    Finset.disjoint_union_left.mpr
      ⟨C₂.disj_AT.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
       C₂.disj_AT.symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  dsimp only [linkAC]
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]

private lemma card_row_split {G : SimpleGraph V} (S : Finset V) (C : FourCut G) :
    (S ∩ C.A).card + (S ∩ C.T).card + (S ∩ C.B).card = S.card := by
  have d1 : Disjoint (S ∩ C.A) (S ∩ C.T) :=
    C.disj_AT.mono Finset.inter_subset_right Finset.inter_subset_right
  have d2 : Disjoint ((S ∩ C.A) ∪ (S ∩ C.T)) (S ∩ C.B) :=
    Finset.disjoint_union_left.mpr
      ⟨C.disj_AB.mono Finset.inter_subset_right Finset.inter_subset_right,
       C.disj_TB.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
  congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim And.left And.left) And.left,
    fun hv ↦ (C.mem_cases v).elim (fun hA ↦ Or.inl (Or.inl ⟨hv, hA⟩))
      fun hTB ↦ hTB.elim (fun hT ↦ Or.inl (Or.inr ⟨hv, hT⟩)) fun hB ↦ Or.inr ⟨hv, hB⟩⟩

private lemma fourCut_grid_eqs {G : SimpleGraph V} (C₁ C₂ : FourCut G) :
    (C₁.A ∩ C₂.A).card + (C₁.A ∩ C₂.T).card + (C₁.A ∩ C₂.B).card = C₁.A.card ∧
    (C₁.T ∩ C₂.A).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.B).card = 4 ∧
    (C₁.B ∩ C₂.A).card + (C₁.B ∩ C₂.T).card + (C₁.B ∩ C₂.B).card = C₁.B.card ∧
    (C₁.A ∩ C₂.A).card + (C₁.T ∩ C₂.A).card + (C₁.B ∩ C₂.A).card = C₂.A.card ∧
    (C₁.A ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.B ∩ C₂.T).card = 4 ∧
    (C₁.A ∩ C₂.B).card + (C₁.T ∩ C₂.B).card + (C₁.B ∩ C₂.B).card = C₂.B.card ∧
    (linkAC C₁ C₂).card = (C₁.A ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.A).card ∧
    (linkAC C₁.symm C₂.symm).card =
      (C₁.B ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.B).card ∧
    (linkAC C₁ C₂.symm).card = (C₁.A ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.B).card ∧
    (linkAC C₁.symm C₂).card = (C₁.B ∩ C₂.T).card + (C₁.T ∩ C₂.T).card + (C₁.T ∩ C₂.A).card := by
  have col : ∀ S : Finset V, (C₁.A ∩ S).card + (C₁.T ∩ S).card + (C₁.B ∩ S).card = S.card :=
    fun S ↦ by simpa only [Finset.inter_comm _ S] using card_row_split S C₁
  exact ⟨card_row_split C₁.A C₂, C₁.card_T ▸ card_row_split C₁.T C₂, card_row_split C₁.B C₂,
    col C₂.A, C₂.card_T ▸ col C₂.T, col C₂.B, card_linkAC_eq C₁ C₂,
    card_linkAC_eq C₁.symm C₂.symm, card_linkAC_eq C₁ C₂.symm, card_linkAC_eq C₁.symm C₂⟩

private lemma corner_disj_linkAC {G : SimpleGraph V} (C₁ C₂ : FourCut G) :
    Disjoint (C₁.A ∩ C₂.A) (linkAC C₁ C₂) :=
  Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr
      ⟨C₂.disj_AT.mono Finset.inter_subset_right Finset.inter_subset_right,
       C₁.disj_AT.mono Finset.inter_subset_left Finset.inter_subset_left⟩,
     C₁.disj_AT.mono Finset.inter_subset_left Finset.inter_subset_left⟩

private lemma corner_adj_mem_linkAC {G : SimpleGraph V} (C₁ C₂ : FourCut G) {x z : V}
    (hx : x ∈ C₁.A ∩ C₂.A) (hadj : G.Adj x z) : z ∈ (C₁.A ∩ C₂.A) ∪ linkAC C₁ C₂ := by
  have h1 := C₁.adj_mem_union_T (Finset.mem_inter.mp hx).1 hadj
  have h2 := C₂.adj_mem_union_T (Finset.mem_inter.mp hx).2 hadj
  simp only [linkAC, Finset.mem_union, Finset.mem_inter] at h1 h2 ⊢; tauto

private lemma exists_notMem_corner_union_linkAC {G : SimpleGraph V} (C₁ C₂ : FourCut G) :
    ∃ b₀ : V, b₀ ∉ (C₁.A ∩ C₂.A) ∪ linkAC C₁ C₂ := by
  obtain ⟨b₀, hb₀⟩ := C₁.nonempty_B
  have hbA := Finset.disjoint_right.mp C₁.disj_AB hb₀
  have hbT := Finset.disjoint_right.mp C₁.disj_TB hb₀
  exact ⟨b₀, by simp only [linkAC, Finset.mem_union, Finset.mem_inter]; tauto⟩

private lemma four_le_card_linkAC {G : SimpleGraph V} (h4 : G.IsVertexConnected 4)
    (C₁ C₂ : FourCut G) (hne : (C₁.A ∩ C₂.A).Nonempty) : 4 ≤ (linkAC C₁ C₂).card := by
  by_contra! hlt
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨b₀, hb₀⟩ := exists_notMem_corner_union_linkAC C₁ C₂
  exact not_sep_of_isVertexConnected_four h4 hx₀ hb₀ (corner_disj_linkAC C₁ C₂) hlt
    fun _ hx _ hadj ↦ corner_adj_mem_linkAC C₁ C₂ hx hadj

private def fourCutOfLinkAC {G : SimpleGraph V} (C₁ C₂ : FourCut G)
    (hne : (C₁.A ∩ C₂.A).Nonempty) (hcard : (linkAC C₁ C₂).card = 4) : FourCut G :=
  have hb : (Finset.univ \ ((C₁.A ∩ C₂.A) ∪ linkAC C₁ C₂)).Nonempty :=
    let ⟨b₀, hb₀⟩ := exists_notMem_corner_union_linkAC C₁ C₂;
    ⟨b₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₀, hb₀⟩⟩
  fourCutMkSdiff (corner_disj_linkAC C₁ C₂) hcard hne hb
    fun _ hx _ hy hxy ↦ (Finset.mem_sdiff.mp hy).2 (corner_adj_mem_linkAC C₁ C₂ hx hxy)

@[simp]
private lemma fourCutOfLinkAC_A {G : SimpleGraph V} (C₁ C₂ : FourCut G)
    (hne : (C₁.A ∩ C₂.A).Nonempty) (hc : (linkAC C₁ C₂).card = 4) :
    (fourCutOfLinkAC C₁ C₂ hne hc).A = C₁.A ∩ C₂.A := rfl

@[simp]
private lemma fourCutOfLinkAC_T {G : SimpleGraph V} (C₁ C₂ : FourCut G)
    (hne : (C₁.A ∩ C₂.A).Nonempty) (hc : (linkAC C₁ C₂).card = 4) :
    (fourCutOfLinkAC C₁ C₂ hne hc).T = linkAC C₁ C₂ := rfl

private lemma five_le_card_linkAC_of_no_adj {G : SimpleGraph V} (h4 : G.IsVertexConnected 4)
    (C₁ C₂ : FourCut G) {z : V} (hz1 : z ∈ C₁.T) (hz2 : z ∈ C₂.T)
    (hne : (C₁.A ∩ C₂.A).Nonempty) (hno : ∀ w ∈ C₁.A ∩ C₂.A, ¬ G.Adj z w) :
    5 ≤ (linkAC C₁ C₂).card := by
  have hzL : z ∈ linkAC C₁ C₂ :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hz2⟩))
  by_contra! hlt
  have herase_lt : ((linkAC C₁ C₂).erase z).card < 4 := by
    rw [Finset.card_erase_of_mem hzL]; omega
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨b₀, hb₀⟩ := exists_notMem_corner_union_linkAC C₁ C₂
  refine not_sep_of_isVertexConnected_four h4 hx₀
    (fun h ↦ hb₀ (Finset.union_subset_union_right (Finset.erase_subset _ _) h))
    ((corner_disj_linkAC C₁ C₂).mono_right (Finset.erase_subset _ _)) herase_lt fun x hx w hxw ↦ ?_
  rcases Finset.mem_union.mp (corner_adj_mem_linkAC C₁ C₂ hx hxw) with hwAA | hwL
  · exact Finset.mem_union_left _ hwAA
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hno x hx (h ▸ hxw.symm), hwL⟩)

/-- Minimal-fragment uncrossing: no `Bad`-edge with an endpoint in `C.A` can lie in a `FourCut`. -/
theorem not_badEdge_touching_min_fourCut {G : SimpleGraph V} (h4 : G.IsVertexConnected 4)
    {Bad : V → V → Prop} {C : FourCut G} {m : ℕ} (hCA : C.A.card = m)
    (hmin : ∀ C' : FourCut G, (∃ x ∈ C'.T, ∃ y ∈ C'.T, G.Adj x y ∧ Bad x y) → m ≤ C'.A.card)
    {x₀ y₀ : V} (hx₀ : x₀ ∈ C.T) (hy₀ : y₀ ∈ C.T) (hxy₀ : G.Adj x₀ y₀) (hbad₀ : Bad x₀ y₀)
    {u₁ v₁ : V} (hu₁ : u₁ ∈ C.A) (hv₁ : v₁ ∈ C.A ∪ C.T) (hm_or : (v₁ ∈ C.T ∧ 2 ≤ m) ∨ 3 ≤ m)
    (huv₁ : G.Adj u₁ v₁) (hbad₁ : Bad u₁ v₁)
    (hex : ∃ C' : FourCut G, u₁ ∈ C'.T ∧ v₁ ∈ C'.T) : False := by
  obtain ⟨C₀', hu₁', hv₁'⟩ := hex
  obtain ⟨C', hC'T, hx₀_notA', hy₀_notA'⟩ := C₀'.orient_notMem_A hxy₀
  have hu₁T' : u₁ ∈ C'.T := hC'T ▸ hu₁'; have hv₁T' : v₁ ∈ C'.T := hC'T ▸ hv₁'
  have hm_CB : m ≤ C.B.card := hmin C.symm ⟨x₀, hx₀, y₀, hy₀, hxy₀, hbad₀⟩
  have hm_C'A : m ≤ C'.A.card := hmin C' ⟨u₁, hu₁T', v₁, hv₁T', huv₁, hbad₁⟩
  have hm_C'B : m ≤ C'.B.card := hmin C'.symm ⟨u₁, hu₁T', v₁, hv₁T', huv₁, hbad₁⟩
  have hAT' : 1 ≤ (C.A ∩ C'.T).card :=
    Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨hu₁, hu₁T'⟩⟩
  have hm_extra : (1 ≤ (C.T ∩ C'.T).card ∧ 2 ≤ m) ∨ 3 ≤ m :=
    hm_or.imp_left fun ⟨hvT, hm2⟩ ↦
      ⟨Finset.card_pos.mpr ⟨v₁, Finset.mem_inter.mpr ⟨hvT, hv₁T'⟩⟩, hm2⟩
  have _hAT'_TT' : 2 ≤ (C.A ∩ C'.T).card + (C.T ∩ C'.T).card := by
    rw [← Finset.card_union_of_disjoint
      (C.disj_AT.mono Finset.inter_subset_left Finset.inter_subset_left)]
    refine Finset.card_pair huv₁.ne ▸ Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu₁, hu₁T'⟩)
    · rw [Finset.mem_singleton.mp hz']
      exact (Finset.mem_union.mp hv₁).elim
        (fun hvA ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvA, hv₁T'⟩))
        fun hvT ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvT, hv₁T'⟩)
  have _hTT'_TB' : 2 ≤ (C.T ∩ C'.T).card + (C.T ∩ C'.B).card := by
    rw [← Finset.card_union_of_disjoint
      (C'.disj_TB.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hmem : ∀ {w : V}, w ∈ C.T → w ∉ C'.A → w ∈ (C.T ∩ C'.T) ∪ (C.T ∩ C'.B) := fun hwT hnot ↦
      (C'.mem_cases _).elim (fun h ↦ (hnot h).elim) fun h ↦ h.elim
        (fun hT ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwT, hT⟩))
        fun hB ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwT, hB⟩)
    refine Finset.card_pair hxy₀.ne ▸ Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hmem hx₀ hx₀_notA'
    · exact Finset.mem_singleton.mp hz' ▸ hmem hy₀ hy₀_notA'
  have huv_in : ∀ D : FourCut G, D.T = C'.T → u₁ ∈ linkAC C D ∧ v₁ ∈ linkAC C D := fun D hT ↦
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu₁, hT ▸ hu₁T'⟩)),
     (Finset.mem_union.mp hv₁).elim
      (fun hA ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hA, hT ▸ hv₁T'⟩)))
      fun hT1 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hT1, hT ▸ hv₁T'⟩))⟩
  obtain ⟨hrA, hrT, hrB, hcA, hcT, hcB, hL_AC, hL_BD, hL_AD, hL_BC⟩ := fourCut_grid_eqs C C'
  have hAC_5 : 0 < (C.A ∩ C'.A).card → 5 ≤ (linkAC C C').card := fun hp ↦ by
    have hne := Finset.card_pos.mp hp; have h4L := four_le_card_linkAC h4 C C' hne
    by_contra! hlt5
    have hle := hmin (fourCutOfLinkAC C C' hne (by omega))
      ⟨u₁, by simpa using (huv_in C' rfl).1, v₁, by simpa using (huv_in C' rfl).2, huv₁, hbad₁⟩
    rw [fourCutOfLinkAC_A] at hle; omega
  have hAD_5 : 0 < (C.A ∩ C'.B).card → 5 ≤ (linkAC C C'.symm).card := fun hp ↦ by
    have hne : (C.A ∩ C'.symm.A).Nonempty := Finset.card_pos.mp hp
    have h4L := four_le_card_linkAC h4 C C'.symm hne
    by_contra! hlt5
    have hle := hmin (fourCutOfLinkAC C C'.symm hne (by omega))
      ⟨u₁, by simpa using (huv_in C'.symm rfl).1, v₁, by simpa using (huv_in C'.symm rfl).2,
       huv₁, hbad₁⟩
    rw [fourCutOfLinkAC_A] at hle; change m ≤ (C.A ∩ C'.B).card at hle; omega
  have hBC_4 : 0 < (C.B ∩ C'.A).card → 4 ≤ (linkAC C.symm C').card := fun hp ↦
    four_le_card_linkAC h4 C.symm C' (Finset.card_pos.mp hp)
  have hBD_4 : 0 < (C.B ∩ C'.B).card → 4 ≤ (linkAC C.symm C'.symm).card := fun hp ↦
    four_le_card_linkAC h4 C.symm C'.symm (Finset.card_pos.mp hp)
  omega

private lemma one_le_card_inter_T_of_no_adj {G : SimpleGraph V} (h4 : G.IsVertexConnected 4)
    (D₁ D₂ : FourCut G) {z : V} (hz1 : z ∈ D₁.T)
    (hAA : ∀ w ∈ D₁.A ∩ D₂.A, ¬ G.Adj z w) (hAB : ∀ w ∈ D₁.A ∩ D₂.B, ¬ G.Adj z w) :
    1 ≤ (D₁.A ∩ D₂.T).card := by
  obtain ⟨a₁, ha₁, hza₁⟩ := D₁.exists_adj_A h4 hz1
  refine Finset.card_pos.mpr ⟨a₁, (D₂.mem_cases a₁).elim
    (fun h ↦ (hAA a₁ (Finset.mem_inter.mpr ⟨ha₁, h⟩) hza₁).elim) fun h ↦ h.elim
      (fun hT ↦ Finset.mem_inter.mpr ⟨ha₁, hT⟩)
      fun hB ↦ (hAB a₁ (Finset.mem_inter.mpr ⟨ha₁, hB⟩) hza₁).elim⟩

private lemma exists_side_card_one_of_three_zero_corners {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (C₁ C₂ : FourCut G) {z : V} (hz1 : z ∈ C₁.T) (hz2 : z ∈ C₂.T)
    (hAA : ∀ w ∈ C₁.A ∩ C₂.A, ¬ G.Adj z w) (hAB : ∀ w ∈ C₁.A ∩ C₂.B, ¬ G.Adj z w)
    (hBA : ∀ w ∈ C₁.B ∩ C₂.A, ¬ G.Adj z w) :
    C₁.A.card = 1 ∨ C₁.B.card = 1 ∨ C₂.A.card = 1 ∨ C₂.B.card = 1 := by
  have hpA1 := C₁.nonempty_A.card_pos; have hpB1 := C₁.nonempty_B.card_pos
  have hpA2 := C₂.nonempty_A.card_pos; have hpB2 := C₂.nonempty_B.card_pos
  by_contra! hall
  have hAT := one_le_card_inter_T_of_no_adj h4 C₁ C₂ hz1 hAA hAB
  have hTA : 1 ≤ (C₁.T ∩ C₂.A).card := Finset.inter_comm C₂.A C₁.T ▸
    one_le_card_inter_T_of_no_adj h4 C₂ C₁ hz2
      (fun w hw ↦ hAA w (Finset.inter_comm C₂.A C₁.A ▸ hw))
      (fun w hw ↦ hBA w (Finset.inter_comm C₂.A C₁.B ▸ hw))
  have hTT : 1 ≤ (C₁.T ∩ C₂.T).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
  have h5_AA (hp : 0 < (C₁.A ∩ C₂.A).card) :=
    five_le_card_linkAC_of_no_adj h4 C₁ C₂ hz1 hz2 (Finset.card_pos.mp hp) hAA
  have h5_AB (hp : 0 < (C₁.A ∩ C₂.B).card) :=
    five_le_card_linkAC_of_no_adj h4 C₁ C₂.symm hz1 hz2 (Finset.card_pos.mp hp) hAB
  have h5_BA (hp : 0 < (C₁.B ∩ C₂.A).card) :=
    five_le_card_linkAC_of_no_adj h4 C₁.symm C₂ hz1 hz2 (Finset.card_pos.mp hp) hBA
  have h4_BB (hp : 0 < (C₁.B ∩ C₂.B).card) :=
    four_le_card_linkAC h4 C₁.symm C₂.symm (Finset.card_pos.mp hp)
  obtain ⟨hrA, hrT, hrB, hcA, hcT, hcB, hL_AA, hL_BB, hL_AB, hL_BA⟩ := fourCut_grid_eqs C₁ C₂
  omega

private lemma side_card_one_of_four_zero_corners {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) (C₁ C₂ : FourCut G) {z : V} (hz1 : z ∈ C₁.T) (hz2 : z ∈ C₂.T)
    (hAA : ∀ w ∈ C₁.A ∩ C₂.A, ¬ G.Adj z w) (hAB : ∀ w ∈ C₁.A ∩ C₂.B, ¬ G.Adj z w)
    (hBA : ∀ w ∈ C₁.B ∩ C₂.A, ¬ G.Adj z w) (hBB : ∀ w ∈ C₁.B ∩ C₂.B, ¬ G.Adj z w) :
    (C₁.A.card = 1 ∨ C₁.B.card = 1) ∧ (C₂.A.card = 1 ∨ C₂.B.card = 1) := by
  have hleft : ∀ D₁ D₂ : FourCut G, z ∈ D₁.T → z ∈ D₂.T →
      (∀ w ∈ D₁.A ∩ D₂.A, ¬ G.Adj z w) → (∀ w ∈ D₁.A ∩ D₂.B, ¬ G.Adj z w) →
      (∀ w ∈ D₁.B ∩ D₂.A, ¬ G.Adj z w) → (∀ w ∈ D₁.B ∩ D₂.B, ¬ G.Adj z w) →
      D₁.A.card = 1 ∨ D₁.B.card = 1 := fun D₁ D₂ hDz1 hDz2 dAA dAB dBA dBB ↦ by
    have hpA := D₁.nonempty_A.card_pos; have hpB := D₁.nonempty_B.card_pos
    by_contra! hboth
    have hAT := one_le_card_inter_T_of_no_adj h4 D₁ D₂ hDz1 dAA dAB
    have _hBT := one_le_card_inter_T_of_no_adj h4 D₁.symm D₂ hDz1 dBA dBB
    have hTA : 1 ≤ (D₁.T ∩ D₂.A).card := Finset.inter_comm D₂.A D₁.T ▸
      one_le_card_inter_T_of_no_adj h4 D₂ D₁ hDz2
        (fun w hw ↦ dAA w (Finset.inter_comm D₂.A D₁.A ▸ hw))
        (fun w hw ↦ dBA w (Finset.inter_comm D₂.A D₁.B ▸ hw))
    have hTB : 1 ≤ (D₁.T ∩ D₂.B).card := Finset.inter_comm D₂.B D₁.T ▸
      one_le_card_inter_T_of_no_adj h4 D₂.symm D₁ hDz2
        (fun w hw ↦ dAB w (Finset.inter_comm D₂.B D₁.A ▸ hw))
        (fun w hw ↦ dBB w (Finset.inter_comm D₂.B D₁.B ▸ hw))
    have hTT : 1 ≤ (D₁.T ∩ D₂.T).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hDz1, hDz2⟩⟩
    have h5_AA (hp : 0 < (D₁.A ∩ D₂.A).card) :=
      five_le_card_linkAC_of_no_adj h4 D₁ D₂ hDz1 hDz2 (Finset.card_pos.mp hp) dAA
    have h5_AB (hp : 0 < (D₁.A ∩ D₂.B).card) :=
      five_le_card_linkAC_of_no_adj h4 D₁ D₂.symm hDz1 hDz2 (Finset.card_pos.mp hp) dAB
    have h5_BA (hp : 0 < (D₁.B ∩ D₂.A).card) :=
      five_le_card_linkAC_of_no_adj h4 D₁.symm D₂ hDz1 hDz2 (Finset.card_pos.mp hp) dBA
    have h5_BB (hp : 0 < (D₁.B ∩ D₂.B).card) :=
      five_le_card_linkAC_of_no_adj h4 D₁.symm D₂.symm hDz1 hDz2 (Finset.card_pos.mp hp) dBB
    obtain ⟨hrA, hrT, hrB, _, hcT, _, hL_AA, hL_BB, hL_AB, hL_BA⟩ := fourCut_grid_eqs D₁ D₂
    omega
  exact ⟨hleft C₁ C₂ hz1 hz2 hAA hAB hBA hBB, hleft C₂ C₁ hz2 hz1
    (fun w hw ↦ hAA w (Finset.inter_comm C₂.A C₁.A ▸ hw))
    (fun w hw ↦ hBA w (Finset.inter_comm C₂.A C₁.B ▸ hw))
    (fun w hw ↦ hAB w (Finset.inter_comm C₂.B C₁.A ▸ hw))
    (fun w hw ↦ hBB w (Finset.inter_comm C₂.B C₁.B ▸ hw))⟩

/-! ### 3. Degree-Four Vertices Outside an Excluded Set -/

private lemma exists_edge_sdiff_to_T {G : SimpleGraph V} (h4 : G.IsVertexConnected 4)
    {U₀ : Finset V} (hU3 : U₀.card ≤ 3) (hside : ∀ C : FourCut G, (C.A \ U₀).Nonempty)
    (C : FourCut G) : ∃ a ∈ C.A \ U₀, ∃ t ∈ C.T, G.Adj a t := by
  by_contra! hno
  obtain ⟨a₀, ha₀⟩ := hside C; obtain ⟨b₀, hb₀⟩ := C.nonempty_B
  let S : Finset V := C.A ∩ U₀
  have hdisj : Disjoint (C.A \ U₀) S :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hb₀_not : b₀ ∉ (C.A \ U₀) ∪ S := fun hm ↦ Finset.disjoint_left.mp C.disj_AB
    ((Finset.mem_union.mp hm).elim (fun h ↦ Finset.sdiff_subset h)
      fun h ↦ Finset.inter_subset_left h) hb₀
  have hScard : S.card < 4 :=
    lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) (by omega)
  refine not_sep_of_isVertexConnected_four h4 ha₀ hb₀_not hdisj hScard fun x hx z hxz ↦ ?_
  rcases Finset.mem_union.mp (C.adj_mem_union_T (Finset.sdiff_subset hx) hxz) with hzA | hzT
  · exact if hzU : z ∈ U₀ then Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzA, hzU⟩)
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzA, hzU⟩)
  · exact (hno x hx z hzT hxz).elim

/-- Existence of a `FourCut` minimizing `C.A.card` among cuts satisfying `P`. -/
theorem exists_min_fourCut {G : SimpleGraph V} {P : FourCut G → Prop}
    (hex : ∃ C : FourCut G, P C) :
    ∃ C : FourCut G, P C ∧ ∀ C' : FourCut G, P C' → C.A.card ≤ C'.A.card := by
  classical
  let p : ℕ → Prop := fun k ↦ ∃ C : FourCut G, P C ∧ C.A.card = k
  have hp : ∃ k, p k := let ⟨C, hC⟩ := hex; ⟨C.A.card, C, hC, rfl⟩
  obtain ⟨C, hPC, hcard⟩ := Nat.find_spec hp
  exact ⟨C, hPC, fun C' hPC' ↦ hcard ▸ Nat.find_min' hp ⟨C', hPC', rfl⟩⟩

/-- In a finite 4-vertex-connected simple graph `G` with an excluded set `U₀` of size at most
`3` such that every `FourCut` shore leaves a vertex outside `U₀` and every edge not contained in
`U₀` lies in the separator of a `FourCut`, `G` has a vertex of degree `4` outside `U₀`. -/
theorem exists_mem_degFourFinset_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {U₀ : Finset V} (hU3 : U₀.card ≤ 3)
    (hside : ∀ C : FourCut G, (C.A \ U₀).Nonempty)
    (hcut : ∀ x y : V, G.Adj x y → ¬ ({x, y} : Finset V) ⊆ U₀ →
      ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T) :
    ∃ z ∈ degFourFinset G, z ∉ U₀ := by
  have hV5 : 5 ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using h4.add_one_le_natCard (n := 4)
  have hex_v : (Finset.univ \ U₀).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub; have hle := Finset.card_le_card hsub; rw [Finset.card_univ] at hle; omega
  obtain ⟨v₀, hv₀⟩ := hex_v
  have hv₀_deg : 4 ≤ (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have hnot_sub₀ : ¬ ({v₀, w₀} : Finset V) ⊆ U₀ := fun h ↦
    (Finset.mem_sdiff.mp hv₀).2 (h (Finset.mem_insert_self v₀ {w₀}))
  have hadj₀ : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hw₀
  obtain ⟨C_init, hv₀T, hw₀T⟩ := hcut v₀ w₀ hadj₀ hnot_sub₀
  let Bad : V → V → Prop := fun x y ↦ ¬ ({x, y} : Finset V) ⊆ U₀
  obtain ⟨C, ⟨x₀, hx₀, y₀, hy₀, hxy₀, hbad₀⟩, hmin⟩ :=
    exists_min_fourCut (P := fun C' : FourCut G ↦ ∃ x ∈ C'.T, ∃ y ∈ C'.T, G.Adj x y ∧ Bad x y)
      ⟨C_init, v₀, hv₀T, w₀, hw₀T, hadj₀, hnot_sub₀⟩
  have hcard1 : C.A.card = 1 := by
    have hpos := C.nonempty_A.card_pos; by_contra! hne1
    obtain ⟨a, ha, t, ht, hat⟩ := exists_edge_sdiff_to_T h4 hU3 hside C
    have hbad_at : Bad a t := fun hsub ↦
      (Finset.mem_sdiff.mp ha).2 (hsub (Finset.mem_insert_self a {t}))
    exact not_badEdge_touching_min_fourCut h4 rfl hmin hx₀ hy₀ hxy₀ hbad₀
      (Finset.sdiff_subset ha) (Finset.mem_union_right _ ht) (Or.inl ⟨ht, by omega⟩)
      hat hbad_at (hcut a t hat hbad_at)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
  have hN_eq := C.neighborFinset_of_card_A_eq_one h4 hcard1 (hz ▸ Finset.mem_singleton_self z)
  obtain ⟨u, hu⟩ := hside C
  have huz : u = z := Finset.mem_singleton.mp (hz ▸ (Finset.mem_sdiff.mp hu).1)
  exact ⟨z, mem_degFourFinset_of_card_neighborFinset (hN_eq.symm ▸ C.card_T),
    huz ▸ (Finset.mem_sdiff.mp hu).2⟩

/-- In a finite 4-vertex-connected simple graph `G` where every edge lies in the separator of a
`FourCut`, `G` has at least one vertex of degree `4`. -/
theorem nonempty_degFourFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hcut : ∀ x y : V, G.Adj x y → ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T) :
    (degFourFinset G).Nonempty :=
  let ⟨z, hz, _⟩ := exists_mem_degFourFinset_notMem h4 (U₀ := ∅) (Nat.zero_le 3)
    (fun C ↦ by rw [Finset.sdiff_empty]; exact C.nonempty_A) fun x y hxy _ ↦ hcut x y hxy
  ⟨z, hz⟩

/-! ### 4. Degree-4 Neighborhood Classification and Cycle-Square Isomorphisms -/

private lemma fourCut_of_p3_on_other_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z d a b c : V} (hN : G.neighborFinset z = {d, a, b, c})
    (hab : G.Adj a b) (hbc : G.Adj b c) (C₀ : FourCut G) (hz : z ∈ C₀.T) (hd : d ∈ C₀.T) :
    ∃ C : FourCut G, z ∈ C.T ∧ d ∈ C.T ∧ b ∈ C.T ∧ a ∈ C.A ∧ c ∈ C.B ∧
      (∀ w ∈ C.A, G.Adj z w → w = a) ∧ (∀ w ∈ C.B, G.Adj z w → w = c) := by
  have hmem_abc : ∀ {w : V}, w ∉ C₀.T → G.Adj z w → w = a ∨ w = b ∨ w = c := by
    intro w hwT hzw
    have hwN : w ∈ ({d, a, b, c} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
    exact hwN.resolve_left fun h ↦ hwT (h ▸ hd)
  obtain ⟨x, hxA, hzx⟩ := C₀.exists_adj_A h4 hz; obtain ⟨y, hyB, hzy⟩ := C₀.exists_adj_B h4 hz
  have hx_notT : x ∉ C₀.T := Finset.disjoint_left.mp C₀.disj_AT hxA
  have hy_notT : y ∉ C₀.T := Finset.disjoint_right.mp C₀.disj_TB hyB
  have hb_notA : b ∉ C₀.A := fun hbA ↦ by
    rcases hmem_abc hy_notT hzy with rfl | rfl | rfl
    · exact C₀.no_adj b hbA y hyB hab.symm
    · exact Finset.disjoint_left.mp C₀.disj_AB hbA hyB
    · exact C₀.no_adj b hbA y hyB hbc
  have hb_notB : b ∉ C₀.B := fun hbB ↦ by
    rcases hmem_abc hx_notT hzx with rfl | rfl | rfl
    · exact C₀.no_adj x hxA b hbB hab
    · exact Finset.disjoint_left.mp C₀.disj_AB hxA hbB
    · exact C₀.no_adj x hxA b hbB hbc.symm
  have hbT : b ∈ C₀.T := (C₀.mem_cases b).elim (fun h ↦ (hb_notA h).elim)
    fun h ↦ h.elim id fun hB ↦ (hb_notB hB).elim
  have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp C₀.disj_AB hxA (h ▸ hyB)
  have hunique : ∀ (C : FourCut G), C.T = C₀.T → a ∈ C.A → c ∈ C.B →
      (∀ w ∈ C.A, G.Adj z w → w = a) ∧ (∀ w ∈ C.B, G.Adj z w → w = c) := fun C hCT haC hcC ↦
    ⟨fun w hw hzw ↦ (hmem_abc (hCT ▸ Finset.disjoint_left.mp C.disj_AT hw) hzw).elim id fun h ↦
      h.elim (fun hb ↦ (Finset.disjoint_left.mp C.disj_AT hw (hCT ▸ hb ▸ hbT)).elim)
        fun hc ↦ (Finset.disjoint_left.mp C.disj_AB hw (hc ▸ hcC)).elim,
     fun w hw hzw ↦ (hmem_abc (hCT ▸ Finset.disjoint_right.mp C.disj_TB hw) hzw).elim
      (fun ha ↦ (Finset.disjoint_left.mp C.disj_AB (ha ▸ haC) hw).elim) fun h ↦
        h.elim (fun hb ↦ (Finset.disjoint_right.mp C.disj_TB hw (hCT ▸ hb ▸ hbT)).elim) id⟩
  rcases hmem_abc hx_notT hzx with rfl | rfl | rfl
  · rcases hmem_abc hy_notT hzy with rfl | rfl | rfl
    · exact (hxy_ne rfl).elim
    · exact (hb_notB hyB).elim
    · exact ⟨C₀, hz, hd, hbT, hxA, hyB, hunique C₀ rfl hxA hyB⟩
  · exact (hb_notA hxA).elim
  · rcases hmem_abc hy_notT hzy with rfl | rfl | rfl
    · exact ⟨C₀.symm, hz, hd, hbT, hyB, hxA, hunique C₀.symm rfl hyB hxA⟩
    · exact (hb_notB hyB).elim
    · exact (hxy_ne rfl).elim

private lemma not_triangle_in_neighborSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z a b c : V} (hz : z ∈ degFourFinset G)
    (hcut : ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  obtain ⟨d, hdS, _, _, _, hN⟩ := exists_fourth_of_three_mem_card_four
    (card_neighborFinset_of_mem_degFourFinset hz) ((G.mem_neighborFinset z a).mpr hza)
    ((G.mem_neighborFinset z b).mpr hzb) ((G.mem_neighborFinset z c).mpr hzc) hab.ne hac.ne hbc.ne
  have hN' : G.neighborFinset z = {d, a, b, c} := by
    rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨C₀, hzT, hdT⟩ := hcut d ((G.mem_neighborFinset z d).mp hdS)
  obtain ⟨C, _, _, _, haA, hcB, _⟩ := fourCut_of_p3_on_other_three h4 hN' hab hbc C₀ hzT hdT
  exact C.no_adj a haA c hcB hac

private lemma not_three_neighbors_in_neighborSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z p₁ p₂ p₃ p₄ : V} (hz : z ∈ degFourFinset G)
    (hcut : ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    (hz1 : G.Adj z p₁) (hz2 : G.Adj z p₂) (hz3 : G.Adj z p₃) (hz4 : G.Adj z p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (h12 : G.Adj p₁ p₂) (h13 : G.Adj p₁ p₃) (h14 : G.Adj p₁ p₄) : False := by
  have hn23 : ¬ G.Adj p₂ p₃ := fun h ↦ not_triangle_in_neighborSet h4 hz hcut hz1 hz2 hz3 h12 h h13
  have hn24 : ¬ G.Adj p₂ p₄ := fun h ↦ not_triangle_in_neighborSet h4 hz hcut hz1 hz2 hz4 h12 h h14
  have hn34 : ¬ G.Adj p₃ p₄ := fun h ↦ not_triangle_in_neighborSet h4 hz hcut hz1 hz3 hz4 h13 h h14
  have hN := eq_quad_of_mem_card_four (card_neighborFinset_of_mem_degFourFinset hz)
    ((G.mem_neighborFinset z p₁).mpr hz1) ((G.mem_neighborFinset z p₂).mpr hz2)
    ((G.mem_neighborFinset z p₃).mpr hz3) ((G.mem_neighborFinset z p₄).mpr hz4)
    h12.ne h13.ne h14.ne h23 h24 h34
  have hN2 : G.neighborFinset z = {p₂, p₃, p₁, p₄} := by
    rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hN3 : G.neighborFinset z = {p₃, p₂, p₁, p₄} := by
    rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨C₂₀, hzT2, hp2T⟩ := hcut p₂ hz2
  obtain ⟨C₂, hzT2, hp2T, _, _, _, hA2_u, hB2_u⟩ :=
    fourCut_of_p3_on_other_three h4 hN2 h13.symm h14 C₂₀ hzT2 hp2T
  obtain ⟨C₃₀, hzT3, hp3T⟩ := hcut p₃ hz3
  obtain ⟨C₃, hzT3, hp3T, _, _, _, hA3_u, hB3_u⟩ :=
    fourCut_of_p3_on_other_three h4 hN3 h12.symm h14 C₃₀ hzT3 hp3T
  have g1 := C₂.two_le_card_A_of_not_adj h4 hzT2 hp2T hA2_u (fun h ↦ hn23 h.symm)
  have g2 : 2 ≤ C₂.B.card :=
    C₂.symm.two_le_card_A_of_not_adj h4 hzT2 hp2T hB2_u (fun h ↦ hn24 h.symm)
  have g3 := C₃.two_le_card_A_of_not_adj h4 hzT3 hp3T hA3_u hn23
  have g4 : 2 ≤ C₃.B.card :=
    C₃.symm.two_le_card_A_of_not_adj h4 hzT3 hp3T hB3_u (fun h ↦ hn34 h.symm)
  have hones := exists_side_card_one_of_three_zero_corners h4 C₂ C₃ hzT2 hzT3
    (fun w hw hzw ↦ h23 ((hA3_u w (Finset.mem_inter.mp hw).2 hzw).symm.trans
      (hA2_u w (Finset.mem_inter.mp hw).1 hzw)))
    (fun w hw hzw ↦ h34 ((hA2_u w (Finset.mem_inter.mp hw).1 hzw).symm.trans
      (hB3_u w (Finset.mem_inter.mp hw).2 hzw)))
    (fun w hw hzw ↦ h24 ((hA3_u w (Finset.mem_inter.mp hw).2 hzw).symm.trans
      (hB2_u w (Finset.mem_inter.mp hw).1 hzw)))
  omega

/-- For `z ∈ degFourFinset G` whose incident edges lie in `FourCut` separators, `G[N_G(z)]`
cannot contain both an edge and an isolated vertex. -/
theorem not_isolated_and_edge_in_neighborSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z p₁ p₂ p₄ : V} (hz : z ∈ degFourFinset G)
    (hcut : ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    (hz1 : G.Adj z p₁) (hz2 : G.Adj z p₂) (hz4 : G.Adj z p₄)
    (h12 : G.Adj p₁ p₂) (hiso4 : ∀ w, G.Adj z w → ¬ G.Adj p₄ w) : False := by
  have h14 : p₁ ≠ p₄ := fun h ↦ hiso4 p₂ hz2 (h ▸ h12)
  have h24 : p₂ ≠ p₄ := fun h ↦ hiso4 p₁ hz1 (h ▸ h12.symm)
  obtain ⟨p₃, hp₃S, h13, h23, h34_symm, _⟩ := exists_fourth_of_three_mem_card_four
    (card_neighborFinset_of_mem_degFourFinset hz) ((G.mem_neighborFinset z p₁).mpr hz1)
    ((G.mem_neighborFinset z p₂).mpr hz2) ((G.mem_neighborFinset z p₄).mpr hz4) h12.ne h14 h24
  have hz3 : G.Adj z p₃ := (G.mem_neighborFinset z p₃).mp hp₃S
  have hN := eq_quad_of_mem_card_four (card_neighborFinset_of_mem_degFourFinset hz)
    ((G.mem_neighborFinset z p₁).mpr hz1) ((G.mem_neighborFinset z p₂).mpr hz2)
    hp₃S ((G.mem_neighborFinset z p₄).mpr hz4) h12.ne h13 h14 h23 h24 h34_symm.symm
  have hiso_ge2 : ∀ (C : FourCut G) {q : V}, z ∈ C.T → q ∈ C.T →
      (∀ w, G.Adj z w → ¬ G.Adj q w) → 2 ≤ C.A.card ∧ 2 ≤ C.B.card := fun C q hzT hqT hq ↦ by
    have hs : ∀ D : FourCut G, z ∈ D.T → q ∈ D.T → 2 ≤ D.A.card := fun D hzD hqD ↦ by
      have hp := D.nonempty_A.card_pos; by_contra! hlt
      obtain ⟨a, ha, hza⟩ := D.exists_adj_A h4 hzD
      exact hq a hza (D.adj_of_card_A_eq_one h4 (by omega) ha hqD).symm
    exact ⟨hs C hzT hqT, hs C.symm hzT hqT⟩
  by_cases h3_any : G.Adj p₃ p₁ ∨ G.Adj p₃ p₂
  · obtain ⟨a, b, c, hN4, hab, hbc, hnot_ac, hza⟩ : ∃ a b c : V,
        G.neighborFinset z = {p₄, a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧ G.Adj z a := by
      rcases h3_any with h31 | h32
      · exact ⟨p₃, p₁, p₂, by rw [hN]; ext v; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto, h31, h12,
          fun h ↦ not_triangle_in_neighborSet h4 hz hcut hz1 hz2 hz3 h12 h.symm h31.symm, hz3⟩
      · exact ⟨p₁, p₂, p₃, by rw [hN]; ext v; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto, h12, h32.symm,
          fun h ↦ not_triangle_in_neighborSet h4 hz hcut hz1 hz2 hz3 h12 h32.symm h, hz1⟩
    obtain ⟨C₄₀, hzT4, hp4T⟩ := hcut p₄ hz4
    obtain ⟨C₄, hzT4, hp4T, hbT4, _, _, hA4_u, hB4_u⟩ :=
      fourCut_of_p3_on_other_three h4 hN4 hab hbc C₄₀ hzT4 hp4T
    obtain ⟨hgeA4, hgeB4⟩ := hiso_ge2 C₄ hzT4 hp4T hiso4
    obtain ⟨C₁₀, hzT1, haT1⟩ := hcut a hza
    let C₁' : FourCut G := if c ∈ C₁₀.A then C₁₀.symm else C₁₀
    have hzT1' : z ∈ C₁'.T := by dsimp [C₁']; split_ifs <;> exact hzT1
    have haT1' : a ∈ C₁'.T := by dsimp [C₁']; split_ifs <;> exact haT1
    have hc_notA1' : c ∉ C₁'.A := by
      dsimp [C₁']; split_ifs with hcA
      · exact Finset.disjoint_left.mp C₁₀.disj_AB hcA
      · exact hcA
    have hmem_N : ∀ {w : V}, G.Adj z w → w = p₄ ∨ w = a ∨ w = b ∨ w = c := fun {w} hzw ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (hN4 ▸ (G.mem_neighborFinset z w).mpr hzw : w ∈ ({p₄, a, b, c} : Finset V))
    have hones := exists_side_card_one_of_three_zero_corners h4 C₁' C₄ hzT1' hzT4
      (fun w hw hzw ↦ Finset.disjoint_left.mp C₁'.disj_AT (Finset.mem_inter.mp hw).1
        (hA4_u w (Finset.mem_inter.mp hw).2 hzw ▸ haT1'))
      (fun w hw hzw ↦ hc_notA1' (hB4_u w (Finset.mem_inter.mp hw).2 hzw ▸
        (Finset.mem_inter.mp hw).1))
      (fun w hw hzw ↦ Finset.disjoint_right.mp C₁'.disj_TB (Finset.mem_inter.mp hw).1
        (hA4_u w (Finset.mem_inter.mp hw).2 hzw ▸ haT1'))
    obtain ⟨D₁, hzD1, haD1, hD1_one⟩ : ∃ D₁ : FourCut G, z ∈ D₁.T ∧ a ∈ D₁.T ∧ D₁.A.card = 1 := by
      rcases hones with h1 | h1 | h1 | h1 <;>
        first | exact ⟨C₁', hzT1', haT1', h1⟩ | exact ⟨C₁'.symm, hzT1', haT1', h1⟩ | omega
    obtain ⟨q, hqA, hzq⟩ := D₁.exists_adj_A h4 hzD1
    have hqa : G.Adj q a := D₁.adj_of_card_A_eq_one h4 hD1_one hqA haD1
    have hqb : q = b := (hmem_N hzq).elim (fun h ↦ (hiso4 a hza (h ▸ hqa)).elim) fun h ↦
      h.elim (fun h ↦ (hqa.ne h).elim) fun h ↦ h.elim id fun h ↦ (hnot_ac (h ▸ hqa).symm).elim
    subst hqb
    have hc_notA : c ∉ D₁.A := fun hcA ↦ by
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hD1_one
      exact hbc.ne ((Finset.mem_singleton.mp (hr ▸ hqA)).trans
        (Finset.mem_singleton.mp (hr ▸ hcA)).symm)
    have hcD1 : c ∈ D₁.T := (D₁.mem_cases c).elim (fun h ↦ (hc_notA h).elim)
      fun h ↦ h.elim id fun hcB ↦ (D₁.no_adj q hqA c hcB hbc).elim
    have h4z : ∀ {S₁ S₂ : Finset V}, Disjoint S₁ D₁.T → Disjoint S₂ C₄.T →
        ∀ w ∈ S₁ ∩ S₂, ¬ G.Adj z w := fun hd1 hd2 w hw hzw ↦ by
      have hw1 := Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hw).1
      have hw2 := Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hw).2
      rcases hmem_N hzw with rfl | rfl | rfl | rfl <;> first
        | exact hw2 hp4T | exact hw1 haD1 | exact hw2 hbT4 | exact hw1 hcD1
    obtain ⟨_, h4_one⟩ := side_card_one_of_four_zero_corners h4 D₁ C₄ hzD1 hzT4
      (h4z D₁.disj_AT C₄.disj_AT) (h4z D₁.disj_AT C₄.disj_TB.symm)
      (h4z D₁.disj_TB.symm C₄.disj_AT) (h4z D₁.disj_TB.symm C₄.disj_TB.symm)
    rcases h4_one with h | h <;> omega
  · push Not at h3_any
    have hiso3 : ∀ w, G.Adj z w → ¬ G.Adj p₃ w := fun w hzw hadj ↦ by
      have hw : w ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr hzw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> (first
        | exact h3_any.1 hadj | exact h3_any.2 hadj
        | exact hadj.ne rfl | exact hiso4 p₃ hz3 hadj.symm)
    obtain ⟨C₃₀, hzT3, hp3T⟩ := hcut p₃ hz3
    obtain ⟨C₄₀, hzT4, hp4T⟩ := hcut p₄ hz4
    obtain ⟨C₃, hT3, hp1_3, hp2_3⟩ := C₃₀.orient_notMem_A h12
    obtain ⟨C₄, hT4, hp1_4, hp2_4⟩ := C₄₀.orient_notMem_A h12
    have hz3' : z ∈ C₃.T := hT3 ▸ hzT3; have hp3' : p₃ ∈ C₃.T := hT3 ▸ hp3T
    have hz4' : z ∈ C₄.T := hT4 ▸ hzT4; have hp4' : p₄ ∈ C₄.T := hT4 ▸ hp4T
    obtain ⟨hgeA3, hgeB3⟩ := hiso_ge2 C₃ hz3' hp3' hiso3
    obtain ⟨hgeA4, hgeB4⟩ := hiso_ge2 C₄ hz4' hp4' hiso4
    have hzp : ∀ {S₁ S₂ : Finset V}, Disjoint S₁ C₃.T → Disjoint S₂ C₄.T →
        (p₁ ∉ S₁ ∧ p₂ ∉ S₁ ∨ p₁ ∉ S₂ ∧ p₂ ∉ S₂) → ∀ w ∈ S₁ ∩ S₂, ¬ G.Adj z w :=
      fun hd1 hd2 hnot w hw hzw ↦ by
        have hw1 := (Finset.mem_inter.mp hw).1; have hw2 := (Finset.mem_inter.mp hw).2
        have hm : w ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr hzw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hnot.elim (fun h ↦ h.1 hw1) fun h ↦ h.1 hw2
        · exact hnot.elim (fun h ↦ h.2 hw1) fun h ↦ h.2 hw2
        · exact Finset.disjoint_left.mp hd1 hw1 hp3'
        · exact Finset.disjoint_left.mp hd2 hw2 hp4'
    have hones := exists_side_card_one_of_three_zero_corners h4 C₃ C₄ hz3' hz4'
      (hzp C₃.disj_AT C₄.disj_AT (Or.inl ⟨hp1_3, hp2_3⟩))
      (hzp C₃.disj_AT C₄.disj_TB.symm (Or.inl ⟨hp1_3, hp2_3⟩))
      (hzp C₃.disj_TB.symm C₄.disj_AT (Or.inr ⟨hp1_4, hp2_4⟩))
    rcases hones with h | h | h | h <;> omega

/-- Predicate that `G.neighborFinset z` is `{p₁, p₂, p₃, p₄}` inducing the path `p₁-p₂-p₃-p₄`. -/
def IsP4At (G : SimpleGraph V) [DecidableRel G.Adj] (z p₁ p₂ p₃ p₄ : V) : Prop :=
  G.neighborFinset z = {p₁, p₂, p₃, p₄} ∧
    G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ ∧ G.Adj p₃ p₄ ∧
    ¬ G.Adj p₁ p₃ ∧ ¬ G.Adj p₂ p₄ ∧ ¬ G.Adj p₁ p₄

/-- Predicate that `G.neighborFinset z` is `{p₁, p₂, p₃, p₄}` inducing the 4-cycle
`p₁-p₂-p₃-p₄-p₁` with distinct opposite vertices `p₁ ≠ p₃` and `p₂ ≠ p₄`. -/
def IsC4At (G : SimpleGraph V) [DecidableRel G.Adj] (z p₁ p₂ p₃ p₄ : V) : Prop :=
  G.neighborFinset z = {p₁, p₂, p₃, p₄} ∧
    G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ ∧ G.Adj p₃ p₄ ∧ G.Adj p₄ p₁ ∧
    ¬ G.Adj p₁ p₃ ∧ ¬ G.Adj p₂ p₄ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₄

/-- Unfolding characterization of `IsP4At`. -/
theorem isP4At_iff {G : SimpleGraph V} [DecidableRel G.Adj] {z p₁ p₂ p₃ p₄ : V} :
    IsP4At G z p₁ p₂ p₃ p₄ ↔
      G.neighborFinset z = {p₁, p₂, p₃, p₄} ∧
        G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ ∧ G.Adj p₃ p₄ ∧
        ¬ G.Adj p₁ p₃ ∧ ¬ G.Adj p₂ p₄ ∧ ¬ G.Adj p₁ p₄ := Iff.rfl

/-- Unfolding characterization of `IsC4At`. -/
theorem isC4At_iff {G : SimpleGraph V} [DecidableRel G.Adj] {z p₁ p₂ p₃ p₄ : V} :
    IsC4At G z p₁ p₂ p₃ p₄ ↔
      G.neighborFinset z = {p₁, p₂, p₃, p₄} ∧
        G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ ∧ G.Adj p₃ p₄ ∧ G.Adj p₄ p₁ ∧
        ¬ G.Adj p₁ p₃ ∧ ¬ G.Adj p₂ p₄ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₄ := Iff.rfl

/-- Reversing the path order `(p₁, p₂, p₃, p₄)` preserves `IsP4At`. -/
theorem IsP4At.rev {G : SimpleGraph V} [DecidableRel G.Adj] {z p₁ p₂ p₃ p₄ : V}
    (h : IsP4At G z p₁ p₂ p₃ p₄) : IsP4At G z p₄ p₃ p₂ p₁ :=
  ⟨by rw [h.1]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
   h.2.2.2.1.symm, h.2.2.1.symm, h.2.1.symm, fun x ↦ h.2.2.2.2.2.1 x.symm,
   fun x ↦ h.2.2.2.2.1 x.symm, fun x ↦ h.2.2.2.2.2.2 x.symm⟩

private lemma IsC4At.flip13 {G : SimpleGraph V} [DecidableRel G.Adj] {z p₁ p₂ p₃ p₄ : V}
    (h : IsC4At G z p₁ p₂ p₃ p₄) : IsC4At G z p₃ p₂ p₁ p₄ := by
  obtain ⟨hN, h12, h23, h34, h41, h13, h24, h13ne, h24ne⟩ := h
  exact ⟨by rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    h23.symm, h12.symm, h41.symm, h34.symm, fun x ↦ h13 x.symm, h24, h13ne.symm, h24ne⟩

private lemma IsC4At.flip24 {G : SimpleGraph V} [DecidableRel G.Adj] {z p₁ p₂ p₃ p₄ : V}
    (h : IsC4At G z p₁ p₂ p₃ p₄) : IsC4At G z p₁ p₄ p₃ p₂ := by
  obtain ⟨hN, h12, h23, h34, h41, h13, h24, h13ne, h24ne⟩ := h
  exact ⟨by rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    h41.symm, h34.symm, h23.symm, h12.symm, h13, fun x ↦ h24 x.symm, h13ne, h24ne.symm⟩

private lemma p4_internal_mem_degFour {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z p₁ p₂ p₃ p₄ : V}
    (hcut : ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    (hp4 : IsP4At G z p₁ p₂ p₃ p₄) : p₂ ∈ degFourFinset G ∧ p₃ ∈ degFourFinset G := by
  obtain ⟨hN, h12, h23, h34, _, _, hnot14⟩ := hp4
  have hz1 : G.Adj z p₁ := (G.mem_neighborFinset z p₁).mp (hN ▸ by simp)
  have hz4 : G.Adj z p₄ := (G.mem_neighborFinset z p₄).mp (hN ▸ by simp)
  have hN4 : G.neighborFinset z = {p₄, p₁, p₂, p₃} := by
    rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨C₁₀, hzT1, hp1T⟩ := hcut p₁ hz1
  obtain ⟨C₁, hzT1, hp1T, hp3T1, hp2A1, _, _, hB1_u⟩ :=
    fourCut_of_p3_on_other_three h4 hN h23 h34 C₁₀ hzT1 hp1T
  obtain ⟨C₄₀, hzT4, hp4T⟩ := hcut p₄ hz4
  obtain ⟨C₄, hzT4, hp4T, hp2T4, _, hp3B4, hA4_u, _⟩ :=
    fourCut_of_p3_on_other_three h4 hN4 h12 h23 C₄₀ hzT4 hp4T
  have g1 : 2 ≤ C₁.B.card :=
    C₁.symm.two_le_card_A_of_not_adj h4 hzT1 hp1T hB1_u (fun h ↦ hnot14 h.symm)
  have g4 := C₄.two_le_card_A_of_not_adj h4 hzT4 hp4T hA4_u hnot14
  have hzero : ∀ {S₁ S₂ : Finset V}, Disjoint S₁ C₁.T → Disjoint S₂ C₄.T →
      ∀ w ∈ S₁ ∩ S₂, ¬ G.Adj z w := fun hd1 hd2 w hw hzw ↦ by
    have hw1 := Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hw).1
    have hw2 := Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hw).2
    have hm : w ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      first | exact hw1 hp1T | exact hw2 hp2T4 | exact hw1 hp3T1 | exact hw2 hp4T
  obtain ⟨h1_one, h4_one⟩ := side_card_one_of_four_zero_corners h4 C₁ C₄ hzT1 hzT4
    (hzero C₁.disj_AT C₄.disj_AT) (hzero C₁.disj_AT C₄.disj_TB.symm)
    (hzero C₁.disj_TB.symm C₄.disj_AT) (hzero C₁.disj_TB.symm C₄.disj_TB.symm)
  have hNp2 := C₁.neighborFinset_of_card_A_eq_one h4 (h1_one.resolve_right (by omega)) hp2A1
  have hNp3 := C₄.symm.neighborFinset_of_card_A_eq_one h4 (h4_one.resolve_left (by omega)) hp3B4
  exact ⟨mem_degFourFinset_of_card_neighborFinset (hNp2.symm ▸ C₁.card_T),
    mem_degFourFinset_of_card_neighborFinset (hNp3.symm ▸ C₄.symm.card_T)⟩

/-- Any vertex of degree at least `2` inside `G[N_G(z)]` (`z ∈ degFourFinset G`) forces `C₄` or
`P₄`, provided every edge incident to `z` lies in the separator of a `FourCut`. -/
theorem c4_or_p4_of_deg_two_in_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {z a b c : V} (hz : z ∈ degFourFinset G)
    (hcut : ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hac_ne : a ≠ c) (hba : G.Adj b a) (hbc : G.Adj b c) :
    (∃ d, IsC4At G z a b c d) ∨ (∃ d, IsP4At G z a b c d) ∨ (∃ d, IsP4At G z c b a d) := by
  have hnot_ac : ¬ G.Adj a c := fun h ↦
    not_triangle_in_neighborSet h4 hz hcut hza hzb hzc hba.symm hbc h
  obtain ⟨d, hdS, had_ne, hbd_ne, hcd_ne, hN⟩ := exists_fourth_of_three_mem_card_four
    (card_neighborFinset_of_mem_degFourFinset hz) ((G.mem_neighborFinset z a).mpr hza)
    ((G.mem_neighborFinset z b).mpr hzb) ((G.mem_neighborFinset z c).mpr hzc)
    hba.ne.symm hac_ne hbc.ne
  have hzd : G.Adj z d := (G.mem_neighborFinset z d).mp hdS
  have hnot_bd : ¬ G.Adj b d := fun hbd ↦
    not_three_neighbors_in_neighborSet h4 hz hcut hzb hza hzc hzd hac_ne had_ne hcd_ne hba hbc hbd
  have hd_any : G.Adj d a ∨ G.Adj d c := by
    by_contra! hnone
    refine not_isolated_and_edge_in_neighborSet h4 hz hcut hza hzb hzd hba.symm fun w hzw hdw ↦ ?_
    have hw : w ∈ ({a, b, c, d} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact hnone.1 hdw | exact hnot_bd hdw.symm | exact hnone.2 hdw | exact hdw.ne rfl
  by_cases hda : G.Adj d a
  · by_cases hdc : G.Adj d c
    · exact Or.inl ⟨d, hN, hba.symm, hbc, hdc.symm, hda, hnot_ac, hnot_bd, hac_ne, hbd_ne⟩
    · refine Or.inr (Or.inr ⟨d, ?_, hbc.symm, hba, hda.symm,
        fun h ↦ hnot_ac h.symm, hnot_bd, fun h ↦ hdc h.symm⟩)
      rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact Or.inr (Or.inl ⟨d, hN, hba.symm, hbc, (hd_any.resolve_left hda).symm,
      hnot_ac, hnot_bd, fun h ↦ hda h.symm⟩)

/-- Stepping from `v` to an internal `P₄`-neighbor `p₂` preserves degree `4` and `IsP4At`,
provided every edge incident to a vertex of degree `4` lies in the separator of a `FourCut`. -/
theorem p4_step_neighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hcut : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    {v p₁ p₂ p₃ p₄ : V} (hv : v ∈ degFourFinset G) (hp4 : IsP4At G v p₁ p₂ p₃ p₄) :
    p₂ ∈ degFourFinset G ∧ ∃ q, IsP4At G p₂ q p₁ v p₃ := by
  obtain ⟨hp2_d4, hp3_d4⟩ := p4_internal_mem_degFour h4 (hcut v hv) hp4
  obtain ⟨hNv, h12, h23, h34, hnot13, hnot24, hnot14⟩ := hp4
  obtain ⟨_, h13_ne, _, _, h24_ne, _⟩ :=
    quad_pairwise_ne_of_card_four (hNv ▸ card_neighborFinset_of_mem_degFourFinset hv)
  have hvr : ∀ w ∈ ({p₁, p₂, p₃, p₄} : Finset V), G.Adj v w := fun w hw ↦
    (G.mem_neighborFinset v w).mp (hNv ▸ hw)
  have hv1 := hvr p₁ (by simp); have hv2 := hvr p₂ (by simp)
  have hv3 := hvr p₃ (by simp); have hv4 := hvr p₄ (by simp)
  have hrefute_3q : ∀ {q : V}, G.neighborFinset p₂ = {p₁, v, p₃, q} → G.Adj p₃ q → False := by
    intro q hNp2 h3q
    obtain ⟨_, _, _, _, hvq_ne, _⟩ :=
      quad_pairwise_ne_of_card_four (hNp2 ▸ card_neighborFinset_of_mem_degFourFinset hp2_d4)
    have hp2q_ne : p₂ ≠ q := ((G.mem_neighborFinset p₂ q).mp (hNp2 ▸ by simp)).ne
    have hp4q_ne : p₄ ≠ q := fun h ↦ hnot24 (h ▸ (G.mem_neighborFinset p₂ q).mp (hNp2 ▸ by simp))
    have hNp3 : G.neighborFinset p₃ = {v, p₂, p₄, q} := eq_quad_of_mem_card_four
      (card_neighborFinset_of_mem_degFourFinset hp3_d4) ((G.mem_neighborFinset p₃ v).mpr hv3.symm)
      ((G.mem_neighborFinset p₃ p₂).mpr h23.symm) ((G.mem_neighborFinset p₃ p₄).mpr h34)
      ((G.mem_neighborFinset p₃ q).mpr h3q) hv2.ne hv4.ne hvq_ne h24_ne hp2q_ne hp4q_ne
    let K : Finset V := {v, p₂, p₃}; let S : Finset V := {p₁, p₄, q}
    have hKS_disj : Disjoint K S := Finset.disjoint_left.mpr fun x hxK hxS ↦ by
      simp only [K, S, Finset.mem_insert, Finset.mem_singleton] at hxK hxS
      rcases hxK with rfl | rfl | rfl
      · exact hxS.elim hv1.ne fun h ↦ h.elim hv4.ne hvq_ne
      · exact hxS.elim h12.ne.symm fun h ↦ h.elim h24_ne hp2q_ne
      · exact hxS.elim h13_ne.symm fun h ↦ h.elim h34.ne h3q.ne
    have hK_closed : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∪ S := fun x hx y hxy ↦ by
      have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact quad_subset (by simp [S]) (by simp [K]) (by simp [K]) (by simp [S]) (hNv ▸ hyN)
      · rcases Finset.mem_insert.mp hx2 with rfl | hx3
        · exact quad_subset (by simp [S]) (by simp [K]) (by simp [K]) (by simp [S]) (hNp2 ▸ hyN)
        · rw [Finset.mem_singleton.mp hx3, hNp3] at hyN
          exact quad_subset (by simp [K]) (by simp [K]) (by simp [S]) (by simp [S]) hyN
    have huniv := subset_union_of_closed_card_lt_four h4 (by simp [K] : v ∈ K)
      hKS_disj (lt_of_le_of_lt (card_triple_le p₁ p₄ q) (by decide)) hK_closed
    have hp1_sub : G.neighborFinset p₁ ⊆ {v, p₂, q} := fun y hy ↦ by
      have hadj : G.Adj p₁ y := (G.mem_neighborFinset p₁ y).mp hy
      have hyKS := huniv y
      simp only [K, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyKS ⊢
      rcases hyKS with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact (hnot13 hadj).elim |
          exact (hadj.ne rfl).elim | exact (hnot14 hadj).elim | exact Or.inr (Or.inr rfl)
    have hp1_deg4 : 4 ≤ (G.neighborFinset p₁).card := by
      rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree p₁
    have hle := (Finset.card_le_card hp1_sub).trans (card_triple_le v p₂ q); omega
  rcases c4_or_p4_of_deg_two_in_neighbor h4 hp2_d4 (hcut p₂ hp2_d4)
      h12.symm hv2.symm h23 h13_ne hv1 hv3 with
    ⟨q, hc4⟩ | ⟨q, hp4_bad⟩ | ⟨q, hp4_good⟩ <;>
    first | exact (hrefute_3q hc4.1 hc4.2.2.2.1).elim |
      exact (hrefute_3q hp4_bad.1 hp4_bad.2.2.2.1).elim | exact ⟨hp2_d4, q, hp4_good.rev⟩

/-- Connectedness propagation: if a single vertex in `degFourFinset G` has a `P₄` neighborhood
and every edge incident to a degree-4 vertex lies in a `FourCut` separator, then every vertex of
`G` lies in `degFourFinset G` and has a `P₄` neighborhood. -/
theorem forall_isP4At_of_isP4At {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hcut : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    {z₀ q₁ q₂ q₃ q₄ : V} (hz₀ : z₀ ∈ degFourFinset G) (hp4₀ : IsP4At G z₀ q₁ q₂ q₃ q₄)
    (x : V) :
    x ∈ degFourFinset G ∧ ∃ p₁ p₂ p₃ p₄, IsP4At G x p₁ p₂ p₃ p₄ := by
  let HasP4 : V → Prop := fun w ↦ w ∈ degFourFinset G ∧ ∃ p₁ p₂ p₃ p₄, IsP4At G w p₁ p₂ p₃ p₄
  have hP4_closed : ∀ u y : V, HasP4 u → G.Adj u y → HasP4 y := by
    intro u y ⟨hu_d4, p₁, p₂, p₃, p₄, hp4⟩ huy
    obtain ⟨hp2_d4, q, hp4_p2⟩ := p4_step_neighbor h4 hcut hu_d4 hp4
    obtain ⟨hp3_d4, r, hp4_p3⟩ := p4_step_neighbor h4 hcut hu_d4 hp4.rev
    obtain ⟨hp1_d4, s, hp4_p1⟩ := p4_step_neighbor h4 hcut hp2_d4 hp4_p2
    obtain ⟨hp4_d4, t, hp4_p4⟩ := p4_step_neighbor h4 hcut hp3_d4 hp4_p3
    have hy : y ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hp4.1 ▸ (G.mem_neighborFinset u y).mpr huy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hp1_d4, s, q, p₂, u, hp4_p1⟩
    · exact ⟨hp2_d4, q, p₁, u, p₃, hp4_p2⟩
    · exact ⟨hp3_d4, r, p₄, u, p₂, hp4_p3⟩
    · exact ⟨hp4_d4, t, r, p₃, u, hp4_p4⟩
  have hconnG : G.Connected := h4.connected (by decide)
  obtain ⟨p⟩ := hconnG.preconnected z₀ x
  have hwalk : ∀ {u w : V} (_ : G.Walk u w), HasP4 u → HasP4 w := by
    intro u w q hu; induction q with
    | nil => exact hu
    | @cons a b _ hadj _ ih => exact ih (hP4_closed a b hu hadj)
  exact hwalk p ⟨hz₀, q₁, q₂, q₃, q₄, hp4₀⟩

private lemma iso_cyclePowerSix_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hcut : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    {z p₁ p₂ p₃ p₄ w w' : V} (hc4 : IsC4At G z p₁ p₂ p₃ p₄)
    (C₁ C₂ : FourCut G) (hT1 : C₁.T = {z, p₁, p₃, w}) (hA1_1 : C₁.A.card = 1)
    (hp2A1 : p₂ ∈ C₁.A) (hp4B1 : p₄ ∈ C₁.B)
    (hT2 : C₂.T = {z, p₂, p₄, w'}) (hA2_1 : C₂.A.card = 1)
    (hp1A2 : p₁ ∈ C₂.A) (hp3B2 : p₃ ∈ C₂.B) (hnzw : ¬ G.Adj z w) :
    Fintype.card V = 6 ∧ Nonempty (G ≃g (SimpleGraph.cycleGraph 6).graphPower 2) := by
  obtain ⟨hN, h12, h23, h34, h41, hnot13, hnot24, h13_ne, h24_ne⟩ := hc4
  obtain ⟨_, _, hzw, _, hp1w, hp3w⟩ := quad_pairwise_ne_of_card_four (hT1 ▸ C₁.card_T)
  have hzr : ∀ v ∈ ({p₁, p₂, p₃, p₄} : Finset V), G.Adj z v := fun v hv ↦
    (G.mem_neighborFinset z v).mp (hN ▸ hv)
  have hz1 := hzr p₁ (by simp); have hz2 := hzr p₂ (by simp)
  have hz3 := hzr p₃ (by simp); have hz4 := hzr p₄ (by simp)
  have hp2w_ne : p₂ ≠ w := fun h ↦ Finset.disjoint_left.mp C₁.disj_AT hp2A1 (h ▸ hT1 ▸ by simp)
  have hp4w_ne : p₄ ≠ w := fun h ↦ Finset.disjoint_right.mp C₁.disj_TB hp4B1 (h ▸ hT1 ▸ by simp)
  have hNp2 : G.neighborFinset p₂ = {z, p₁, p₃, w} :=
    hT1 ▸ C₁.neighborFinset_of_card_A_eq_one h4 hA1_1 hp2A1
  have hNp1 : G.neighborFinset p₁ = {z, p₂, p₄, w'} :=
    hT2 ▸ C₂.neighborFinset_of_card_A_eq_one h4 hA2_1 hp1A2
  by_cases hww' : w = w'
  · subst hww'
    have hzT1 : z ∈ C₁.T := hT1 ▸ (by simp); have hzT2 : z ∈ C₂.T := hT2 ▸ (by simp)
    have hTT_eq : C₁.T ∩ C₂.T = {z, w} := by
      ext v; rw [Finset.mem_inter, hT1, hT2]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hv ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.mp C₂.disj_AT hp1A2 (hT2 ▸ h2)).elim
        · exact (Finset.disjoint_right.mp C₂.disj_TB hp3B2 (hT2 ▸ h2)).elim
        · exact Or.inr rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl <;> tauto
    have hTT_2 : (C₁.T ∩ C₂.T).card = 2 := by rw [hTT_eq, Finset.card_pair hzw]
    have hpos : ∀ {S₁ S₂ : Finset V} {x : V}, x ∈ S₁ → x ∈ S₂ → 1 ≤ (S₁ ∩ S₂).card :=
      fun h1 h2 ↦ Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
    have hp2T2 : p₂ ∈ C₂.T := (by simp [hT2]); have hp4T2 : p₄ ∈ C₂.T := (by simp [hT2])
    have hp1T1 : p₁ ∈ C₁.T := (by simp [hT1]); have hp3T1 : p₃ ∈ C₁.T := (by simp [hT1])
    have hAT_1 := hpos hp2A1 hp2T2; have hBT_1 := hpos hp4B1 hp4T2
    have hTA_1 := hpos hp1T1 hp1A2; have hTB_1 := hpos hp3T1 hp3B2
    have hzero : ∀ {S₁ S₂ : Finset V}, Disjoint S₁ C₁.T → Disjoint S₂ C₂.T →
        ∀ v ∈ S₁ ∩ S₂, ¬ G.Adj z v := fun hd1 hd2 v hv hzv ↦ by
      have hv1 := Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hv).1
      have hv2 := Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hv).2
      have hm : v ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z v).mpr hzv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;>
        first | exact hv1 hp1T1 | exact hv2 hp2T2 | exact hv1 hp3T1 | exact hv2 hp4T2
    have h5_BB (hp : 0 < (C₁.B ∩ C₂.B).card) := five_le_card_linkAC_of_no_adj h4 C₁.symm C₂.symm
      hzT1 hzT2 (Finset.card_pos.mp hp) (hzero C₁.disj_TB.symm C₂.disj_TB.symm)
    have h5_BA (hp : 0 < (C₁.B ∩ C₂.A).card) := five_le_card_linkAC_of_no_adj h4 C₁.symm C₂ hzT1
      hzT2 (Finset.card_pos.mp hp) (hzero C₁.disj_TB.symm C₂.disj_AT)
    have h5_AB (hp : 0 < (C₁.A ∩ C₂.B).card) := five_le_card_linkAC_of_no_adj h4 C₁ C₂.symm hzT1
      hzT2 (Finset.card_pos.mp hp) (hzero C₁.disj_AT C₂.disj_TB.symm)
    obtain ⟨hrA, hrT, hrB, hcA, hcT, hcB, _, hL_BB, hL_AB, hL_BA⟩ := fourCut_grid_eqs C₁ C₂
    have hB1_1 : C₁.B.card = 1 := (by omega); have hB2_1 : C₂.B.card = 1 := (by omega)
    have hcardV : Fintype.card V = 6 := by have := C₁.card_sum; omega
    have hNp4 : G.neighborFinset p₄ = {z, p₁, p₃, w} :=
      hT1 ▸ C₁.symm.neighborFinset_of_card_A_eq_one h4 hB1_1 hp4B1
    have hNp3 : G.neighborFinset p₃ = {z, p₂, p₄, w} :=
      hT2 ▸ C₂.symm.neighborFinset_of_card_A_eq_one h4 hB2_1 hp3B2
    let L : List V := [z, p₁, p₂, w, p₃, p₄]
    have hnodup : L.Nodup := by
      simp [L, hz1.ne, hz2.ne, hzw, hz3.ne, hz4.ne, h12.ne, hp1w, h13_ne, h41.ne.symm,
        hp2w_ne, h23.ne, h24_ne, hp3w.symm, hp4w_ne.symm, h34.ne]
    let f : Fin 6 → V := fun i ↦ L.get (Fin.cast (by rfl : 6 = L.length) i)
    have hf_inj : Function.Injective f := fun i j hij ↦
      Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnodup) hij))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcardV]⟩
    have heqv : ∀ k, (Equiv.ofBijective f hf_bij).symm (f k) = k := fun k ↦
      (Equiv.ofBijective f hf_bij).symm_apply_eq.mpr rfl
    refine ⟨hcardV, ⟨{
      toEquiv := (Equiv.ofBijective f hf_bij).symm
      map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
    obtain ⟨i, rfl⟩ := hf_bij.2 x; obtain ⟨j, rfl⟩ := hf_bij.2 y
    change ((SimpleGraph.cycleGraph 6).graphPower 2).Adj
      ((Equiv.ofBijective f hf_bij).symm (f i)) ((Equiv.ofBijective f hf_bij).symm (f j)) ↔
      G.Adj (f i) (f j)
    rw [heqv i, heqv j]
    have hc6 : ∀ a b : Fin 6, ((SimpleGraph.cycleGraph 6).graphPower 2).Adj a b ↔
        a ≠ b ∧ a.val % 3 ≠ b.val % 3 := by decide
    rw [hc6]
    have hrow : ∀ a b : Fin 6, a ≠ 3 →
        (G.Adj (f a) (f b) ↔ a ≠ b ∧ a.val % 3 ≠ b.val % 3) := by
      intro a b ha3; rw [← G.mem_neighborFinset]
      have hf0 : f 0 = z := rfl; have hf1 : f 1 = p₁ := rfl; have hf2 : f 2 = p₂ := rfl
      have hf3 : f 3 = w := rfl; have hf4 : f 4 = p₃ := rfl; have hf5 : f 5 = p₄ := rfl
      have step (k u₁ u₂ u₃ u₄ : Fin 6) (hk : a = k)
          (hNk : G.neighborFinset (f k) = {f u₁, f u₂, f u₃, f u₄})
          (hiff : ∀ b : Fin 6, (b = u₁ ∨ b = u₂ ∨ b = u₃ ∨ b = u₄) ↔
              k ≠ b ∧ k.val % 3 ≠ b.val % 3) :
          f b ∈ G.neighborFinset (f a) ↔ a ≠ b ∧ a.val % 3 ≠ b.val % 3 := by
        subst hk; rw [hNk]; simp only [Finset.mem_insert, Finset.mem_singleton, hf_inj.eq_iff]
        exact hiff b
      fin_cases a
      · exact step 0 1 2 4 5 rfl (by rw [hf0, hN, ← hf1, ← hf2, ← hf4, ← hf5]) (by decide)
      · exact step 1 0 2 5 3 rfl (by rw [hf1, hNp1, ← hf0, ← hf2, ← hf5, ← hf3]) (by decide)
      · exact step 2 0 1 4 3 rfl (by rw [hf2, hNp2, ← hf0, ← hf1, ← hf4, ← hf3]) (by decide)
      · exact (ha3 rfl).elim
      · exact step 4 0 2 5 3 rfl (by rw [hf4, hNp3, ← hf0, ← hf2, ← hf5, ← hf3]) (by decide)
      · exact step 5 0 1 4 3 rfl (by rw [hf5, hNp4, ← hf0, ← hf1, ← hf4, ← hf3]) (by decide)
    by_cases hi3 : i = 3
    · by_cases hj3 : j = 3
      · subst hi3 hj3; exact ⟨fun h ↦ (h.1 rfl).elim, fun h ↦ (h.ne rfl).elim⟩
      · rw [G.adj_comm, hrow j i hj3]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · exact (hrow i j hi3).symm
  · exfalso
    have hp2_d4 : p₂ ∈ degFourFinset G :=
      mem_degFourFinset_of_card_neighborFinset (hNp2.symm ▸ hT1 ▸ C₁.card_T)
    have hwB2 : w ∈ C₂.B := by
      rcases C₂.mem_cases w with hwA2 | hwT2 | hwB2
      · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hA2_1
        exact (hp1w ((Finset.mem_singleton.mp (hr ▸ hp1A2)).trans
          (Finset.mem_singleton.mp (hr ▸ hwA2)).symm)).elim
      · rw [hT2] at hwT2; simp only [Finset.mem_insert, Finset.mem_singleton] at hwT2
        rcases hwT2 with rfl | rfl | rfl | rfl <;>
          first | exact (hzw rfl).elim | exact (hp2w_ne rfl).elim |
            exact (hp4w_ne rfl).elim | exact (hww' rfl).elim
      · exact hwB2
    have hnot_p1w : ¬ G.Adj p₁ w := C₂.no_adj p₁ hp1A2 w hwB2
    have hp2w_adj : G.Adj p₂ w := (G.mem_neighborFinset p₂ w).mp (hNp2 ▸ by simp)
    have hp3w_adj : G.Adj p₃ w := by
      by_contra hnot3w
      refine not_isolated_and_edge_in_neighborSet h4 hp2_d4 (hcut p₂ hp2_d4)
          h12.symm hz2.symm hp2w_adj hz1.symm fun v hp2v hwv ↦ ?_
      have hv : v ∈ ({z, p₁, p₃, w} : Finset V) := hNp2 ▸ (G.mem_neighborFinset p₂ v).mpr hp2v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact hnzw hwv.symm | exact hnot_p1w hwv.symm |
          exact hnot3w hwv.symm | exact hwv.ne rfl
    have hp4_p2 : IsP4At G p₂ p₁ z p₃ w :=
      ⟨by rw [hNp2]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
       hz1.symm, hz3, hp3w_adj, hnot13, hnzw, hnot_p1w⟩
    obtain ⟨_, q₁, q₂, q₃, q₄, hz_p4⟩ := forall_isP4At_of_isP4At h4 hcut hp2_d4 hp4_p2 z
    have hp_eq : ({p₁, p₂, p₃, p₄} : Finset V) = {q₁, q₂, q₃, q₄} := hN.symm.trans hz_p4.1
    have hq1_in : q₁ ∈ ({p₁, p₂, p₃, p₄} : Finset V) := by rw [hp_eq]; simp
    have h2nbrs : ∀ v ∈ ({p₁, p₂, p₃, p₄} : Finset V),
        ∃ a ∈ ({q₁, q₂, q₃, q₄} : Finset V), ∃ b ∈ ({q₁, q₂, q₃, q₄} : Finset V),
          a ≠ b ∧ G.Adj v a ∧ G.Adj v b := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨p₂, by rw [← hp_eq]; simp, p₄, by rw [← hp_eq]; simp, h24_ne, h12, h41.symm⟩
      · exact ⟨p₁, by rw [← hp_eq]; simp, p₃, by rw [← hp_eq]; simp, h13_ne, h12.symm, h23⟩
      · exact ⟨p₂, by rw [← hp_eq]; simp, p₄, by rw [← hp_eq]; simp, h24_ne, h23.symm, h34⟩
      · exact ⟨p₁, by rw [← hp_eq]; simp, p₃, by rw [← hp_eq]; simp, h13_ne, h41, h34.symm⟩
    obtain ⟨a, ha, b, hb, hab_ne, hq1a, hq1b⟩ := h2nbrs q₁ hq1_in
    have huniq : ∀ {u : V}, u ∈ ({q₁, q₂, q₃, q₄} : Finset V) → G.Adj q₁ u → u = q₂ := by
      intro u hu hadj; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | exact (hadj.ne rfl).elim | rfl |
          exact (hz_p4.2.2.2.2.1 hadj).elim | exact (hz_p4.2.2.2.2.2.2 hadj).elim
    exact hab_ne ((huniq ha hq1a).trans (huniq hb hq1b).symm)

/-- Any `C₄`-neighborhood at `z ∈ degFourFinset G` forces `|V| = 6` and
`G ≃g (SimpleGraph.cycleGraph 6).graphPower 2`, provided every edge incident to a degree-4
vertex lies in the separator of a `FourCut`. -/
theorem iso_cyclePowerSix_of_isC4At {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4)
    (hcut : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    {z p₁ p₂ p₃ p₄ : V} (hz : z ∈ degFourFinset G) (hc4 : IsC4At G z p₁ p₂ p₃ p₄) :
    Fintype.card V = 6 ∧ Nonempty (G ≃g (SimpleGraph.cycleGraph 6).graphPower 2) := by
  obtain ⟨hN, h12, h23, h34, h41, hnot13, hnot24, h13_ne, h24_ne⟩ := id hc4
  have hzr : ∀ v ∈ ({p₁, p₂, p₃, p₄} : Finset V), G.Adj z v := fun v hv ↦
    (G.mem_neighborFinset z v).mp (hN ▸ hv)
  have hz1 := hzr p₁ (by simp); have hz2 := hzr p₂ (by simp)
  have hN2 : G.neighborFinset z = {p₂, p₁, p₄, p₃} := by
    rw [hN]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨C₁₀, hzT1, hp1T⟩ := hcut z hz p₁ hz1
  obtain ⟨C₁, hzT1, hp1T, hp3T1, hp2A1, hp4B1, _, _⟩ :=
    fourCut_of_p3_on_other_three h4 hN h23 h34 C₁₀ hzT1 hp1T
  obtain ⟨C₂₀, hzT2, hp2T⟩ := hcut z hz p₂ hz2
  obtain ⟨C₂, hzT2, hp2T, hp4T2, hp1A2, hp3B2, _, _⟩ :=
    fourCut_of_p3_on_other_three h4 hN2 h41.symm h34.symm C₂₀ hzT2 hp2T
  obtain ⟨w, hwT1, _, hp1w, hp3w, hT1⟩ := exists_fourth_of_three_mem_card_four C₁.card_T
    hzT1 hp1T hp3T1 hz1.ne (hzr p₃ (by simp)).ne h13_ne
  obtain ⟨w', _, _, _, _, hT2⟩ := exists_fourth_of_three_mem_card_four C₂.card_T
    hzT2 hp2T hp4T2 hz2.ne (hzr p₄ (by simp)).ne h24_ne
  have hnzw : ¬ G.Adj z w := fun h ↦ by
    have hm : w ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z w).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      first | exact hp1w rfl | exact Finset.disjoint_left.mp C₁.disj_AT hp2A1 hwT1 |
        exact hp3w rfl | exact Finset.disjoint_right.mp C₁.disj_TB hp4B1 hwT1
  have hzero : ∀ {S₁ S₂ : Finset V}, Disjoint S₁ C₁.T → Disjoint S₂ C₂.T →
      ∀ v ∈ S₁ ∩ S₂, ¬ G.Adj z v := fun hd1 hd2 v hv hzv ↦ by
    have hv1 := Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp hv).1
    have hv2 := Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hv).2
    have hm : v ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hN ▸ (G.mem_neighborFinset z v).mpr hzv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> first
      | exact hv1 hp1T | exact hv2 hp2T | exact hv1 hp3T1 | exact hv2 hp4T2
  obtain ⟨h1_one, h2_one⟩ := side_card_one_of_four_zero_corners h4 C₁ C₂ hzT1 hzT2
    (hzero C₁.disj_AT C₂.disj_AT) (hzero C₁.disj_AT C₂.disj_TB.symm)
    (hzero C₁.disj_TB.symm C₂.disj_AT) (hzero C₁.disj_TB.symm C₂.disj_TB.symm)
  have hs13 := quad_swap23 z p₁ p₃ w; have hs24 := quad_swap23 z p₂ p₄ w'
  rcases h1_one with hA1 | hB1 <;> rcases h2_one with hA2 | hB2
  · exact iso_cyclePowerSix_aux h4 hcut hc4 C₁ C₂ hT1 hA1 hp2A1 hp4B1 hT2 hA2 hp1A2 hp3B2 hnzw
  · exact iso_cyclePowerSix_aux h4 hcut hc4.flip13 C₁ C₂.symm (hT1.trans hs13.symm) hA1 hp2A1
      hp4B1 hT2 hB2 hp3B2 hp1A2 hnzw
  · exact iso_cyclePowerSix_aux h4 hcut hc4.flip24 C₁.symm C₂ hT1 hB1 hp4B1 hp2A1
      (hT2.trans hs24.symm) hA2 hp1A2 hp3B2 hnzw
  · exact iso_cyclePowerSix_aux h4 hcut hc4.flip13.flip24 C₁.symm C₂.symm
      (hT1.trans hs13.symm) hB1 hp4B1 hp2A1 (hT2.trans hs24.symm) hB2 hp3B2 hp1A2 hnzw

end Core

example :
    let G6 := (SimpleGraph.cycleGraph 6).graphPower 2
    let G7 := (SimpleGraph.cycleGraph 7).graphPower 2
    degFourFinset G6 = Finset.univ ∧ IsP4At G7 0 5 6 1 2 ∧ IsC4At G6 0 1 2 4 5 ∧
    Nonempty (FourCut G6) ∧ G6.IsVertexConnected 4 ∧ G7.IsVertexConnected 4 ∧
    (degFourFinset G6).Nonempty ∧ (Fintype.card (Fin 6) = 6 ∧ Nonempty (G6 ≃g G6)) := by
  intro G6 G7
  have mkConn : ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], 5 ≤ N →
      (∀ x y : Fin N, x ≠ y → ¬ G.Adj x y →
        4 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∨
        (3 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧ ∃ a b : Fin N,
          a ∉ G.neighborFinset x ∩ G.neighborFinset y ∧
          b ∉ G.neighborFinset x ∩ G.neighborFinset y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y)) →
      G.IsVertexConnected 4 := by
    intro N G _ hN hp
    classical
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast hN,
      fun S hS ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hSc : S.toFinset.card < 4 := by
      rw [← Nat.cast_lt (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]; exact hS
    by_cases hxy : x = y ∨ G.Adj x y
    · exact hxy.elim (fun e ↦ e ▸ .refl _) fun e ↦ SimpleGraph.Adj.reachable e
    have reach {u v : Fin N} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ) (h : G.Adj u v) :
        (G.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      SimpleGraph.Adj.reachable (G := G.induce Sᶜ) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h
    by_cases hcom : ∃ c ∈ G.neighborFinset x ∩ G.neighborFinset y, c ∉ S.toFinset
    · obtain ⟨c, hc, hcS⟩ := hcom
      have hc' : c ∈ Sᶜ := fun hm ↦ hcS (Set.mem_toFinset.mpr hm)
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hc
      exact (reach hx hc' ((G.mem_neighborFinset x c).mp h1)).trans
        (reach hc' hy ((G.mem_neighborFinset y c).mp h2).symm)
    · push Not at hcom
      rcases hp x y (fun e ↦ hxy (Or.inl e)) (fun e ↦ hxy (Or.inr e)) with
        h4 | ⟨h3, a, b, haN, hbN, hxa, hab, hby⟩
      · have := Finset.card_le_card hcom; omega
      · have heq := Finset.eq_of_subset_of_card_le hcom (by omega)
        have haS : a ∈ Sᶜ := fun hm ↦ haN (heq ▸ Set.mem_toFinset.mpr hm)
        have hbS : b ∈ Sᶜ := fun hm ↦ hbN (heq ▸ Set.mem_toFinset.mpr hm)
        exact ((reach hx haS hxa).trans (reach haS hbS hab)).trans (reach hbS hy hby)
  have h4_6 := mkConn G6 (by decide) (by decide); have h4_7 := mkConn G7 (by decide) (by decide)
  let mkCut {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (hcov : ∀ u v : Fin N, G.Adj u v → ∃ a : Fin N, u ∈ G.neighborFinset a ∧
        v ∈ G.neighborFinset a ∧ a ∉ G.neighborFinset a ∧ (G.neighborFinset a).card = 4 ∧
        (Finset.univ \ ({a} ∪ G.neighborFinset a)).Nonempty ∧
        ∀ w ∈ Finset.univ \ ({a} ∪ G.neighborFinset a), ¬ G.Adj a w)
      {u v : Fin N} (huv : G.Adj u v) : ∃ C : FourCut G, u ∈ C.T ∧ v ∈ C.T :=
    let ⟨a, hu, hv, ha, hc, hB, hno⟩ := hcov u v huv
    ⟨fourCutMkSdiff (Finset.disjoint_singleton_left.mpr ha) hc (Finset.singleton_nonempty a)
      hB fun _ hx _ hy ↦ (Finset.mem_singleton.mp hx) ▸ hno _ hy, hu, hv⟩
  have hcut6 : ∀ x y : Fin 6, G6.Adj x y → _ := fun _ _ ↦ mkCut G6 (by decide)
  have hcut7 : ∀ z ∈ degFourFinset G7, ∀ p : Fin 7, G7.Adj z p →
      ∃ C : FourCut G7, z ∈ C.T ∧ p ∈ C.T := fun z _ p ↦ mkCut G7 (by decide)
  have hnot_con6 : ¬ (G6.contractEdge s((0 : Fin 6), 1)).IsVertexConnected 4 := fun hc ↦ by
    let π := SimpleGraph.contractProj s((0 : Fin 6), 1)
    have hsub : (G6.contractEdge s((0 : Fin 6), 1)).neighborSet (π 2) ⊆
        ({π 0, π 3, π 4} : Set _) := by
      rintro q ⟨_, a, b, hadj, ha, hb⟩
      have ha2 : a = 2 := (SimpleGraph.contractProj_eq_iff.mp ha).resolve_right fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨_, h⟩ ↦ by cases h) fun ⟨_, h⟩ ↦ by cases h
      rw [ha2] at hadj; rw [← hb]
      fin_cases b <;> first
        | exact ((by decide : ¬ G6.Adj 2 _) hadj).elim | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl) | exact Or.inl rfl
        | exact Or.inl (SimpleGraph.contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
    have hle := (hc.le_ncard_neighborSet (π 2)).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have h3 : ({π 0, π 3, π 4} : Set _).ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    exact absurd (hle.trans h3) (by decide)
  let C₀ : FourCut G6 := ⟨{0}, {1, 2, 4, 5}, {3}, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  let H : SimpleGraph (Fin 3 × Fin 3) := {
    Adj := fun u v ↦ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
    symm := ⟨fun _ _ ⟨hn, h⟩ ↦ ⟨hn.symm, h.imp Eq.symm Eq.symm⟩⟩
    loopless := ⟨fun _ ⟨hn, _⟩ ↦ hn rfl⟩ }
  have hH_max1 : ∀ z ∈ degFourFinset H, ∀ a b c : Fin 3 × Fin 3,
      H.Adj z a → H.Adj z b → H.Adj z c → H.Adj b a → H.Adj b c → a = c := by decide
  have hH_com : ∀ y : Fin 3 × Fin 3, H.Adj (0, 0) y →
      ∃ z ∈ degFourFinset H, H.Adj z (0, 0) ∧ H.Adj z y := by decide
  have hc4_6 : IsC4At G6 0 1 2 4 5 := by rw [isC4At_iff]; decide
  have hp4_7 : IsP4At G7 0 5 6 1 2 := by rw [isP4At_iff]; decide
  have _w1 := C₀.connected_induce_A_of_min fun C' _ ↦ C'.nonempty_A.card_pos
  have _w2 := exists_fourCut_of_not_isVertexConnected_contractEdge h4_6 (by decide)
    (by decide : G6.Adj 0 1) hnot_con6
  have _w3 := c4_or_p4_of_deg_two_in_neighbor h4_6 (by decide) (hcut6 0) (a := 1) (b := 2) (c := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have _w4 := p4_step_neighbor h4_7 hcut7 (v := 0) (by decide) hp4_7
  have _w5 := forall_isP4At_of_isP4At h4_7 hcut7 (z₀ := 0) (by decide) hp4_7 3
  have _w6 := subset_degFour_of_forall_adj_exists_common hH_max1 hH_com (w := (0, 1)) (by decide)
  exact ⟨by decide, hp4_7, hc4_6, ⟨C₀⟩, h4_6, h4_7, nonempty_degFourFinset h4_6 hcut6,
    iso_cyclePowerSix_of_isC4At h4_6 (fun _ _ _ h ↦ hcut6 _ _ h) (z := 0) (by decide) hc4_6⟩

end PaperLib.Combinatorics.GraphMinor
