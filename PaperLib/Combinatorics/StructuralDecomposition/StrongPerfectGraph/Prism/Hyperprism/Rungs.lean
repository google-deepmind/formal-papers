/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Rung
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Hyperprisms

A hyperprism consists of three nonempty strips `S 0`, `S 1`, `S 2` and two disjoint sets `A` and `B`
of vertices. The only edges between different strips join two vertices of `A` or two vertices of
`B`, and all such pairs are adjacent. A rung of a strip is a path in the strip from a vertex of `A`
to a vertex of `B` with no other vertices in `A` and `B`. Every vertex of a strip is on a rung, and
some rung has even length.

So any three rungs, one from each strip, form a prism. The nine sets `Aᵢ, Bᵢ, Cᵢ`
of a hyperprism are `S i ∩ A`, `S i ∩ B` and `S i \ (A ∪ B)`.

## Main definitions

* `IsHyperprism`: hyperprisms
* `IsMaximalHyperprism`: hyperprisms with the largest number of vertices
* `HyperprismSetup`: a maximal hyperprism in a graph without a nondegenerate appearance of `K₄` and
  without a balanced skew partition

## Main results

* `IsHyperprism.isPrism`: three rungs form a prism
* `IsHyperprism.odd_length`: in a Berge graph every rung has even length
* `IsHyperprism.isEvenPrism`: in a Berge graph three rungs form an even prism
* `IsHyperprism.of_paths`: a hyperprism from a family of paths
* `IsEvenPrism.exists_isMaximalHyperprism`: an even prism gives a maximal hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B : Set V} {p q : List V}
  {x y x' y' : V} {i j : Fin 3}

/-- Three strips `S i` and two sets `A` and `B` form a hyperprism. -/
structure IsHyperprism (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) : Prop where
  /-- The strips are not empty. -/
  nonempty (i : Fin 3) : (S i).Nonempty
  /-- The sets `A` and `B` lie in the union of the strips. -/
  exists_mem {v : V} (hv : v ∈ A ∪ B) : ∃ i, v ∈ S i
  /-- The sets `A` and `B` are disjoint. -/
  disjoint_ends : Disjoint A B
  /-- Vertices of different strips are adjacent exactly when both are in `A` or both are in `B`. -/
  adj_iff ⦃i j : Fin 3⦄ (hij : i ≠ j) : ∀ u ∈ S i, ∀ v ∈ S j,
    (G.Adj u v ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
  /-- Every vertex of a strip is on a rung. -/
  exists_rung {i : Fin 3} {v : V} (hv : v ∈ S i) : ∃ p x y, IsRung G (S i) A B p x y ∧ v ∈ p
  /-- Some rung has even length. -/
  exists_even_rung : ∃ i p x y, IsRung G (S i) A B p x y ∧ Even (pathLength p)

/-- If the edges between three sets `S i` are given by `A` and `B`, then three rungs in these sets
form a prism. -/
theorem isPrism_of_isRung (hAB : Disjoint A B)
    (hS : ∀ ⦃i j⦄, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, (G.Adj u v ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)))
    {a b : Fin 3 → V} {R : Fin 3 → List V} (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) :
    IsPrism G a b R where
  isPathFrom i := (hR i).isPathFrom
  ne i he := Set.disjoint_left.mp hAB (hR i).a_mem (he ▸ (hR i).b_mem)
  adj_iff hij u v hu hv := by
    rw [hS hij u ((hR _).subset hu) v ((hR _).subset hv), (hR _).mem_a_iff hu, (hR _).mem_a_iff hv,
      (hR _).mem_b_iff hu, (hR _).mem_b_iff hv]

namespace IsHyperprism

/-! ### Rungs -/

/-- The sets `A` and `B` can be exchanged. -/
theorem swap (h : IsHyperprism G S A B) : IsHyperprism G S B A where
  nonempty := h.nonempty
  exists_mem hv := h.exists_mem hv.symm
  disjoint_ends := h.disjoint_ends.symm
  adj_iff _ _ hij u hu v hv := (h.adj_iff hij u hu v hv).trans or_comm
  exists_rung hv :=
    let ⟨p, x, y, hp, hvp⟩ := h.exists_rung hv
    ⟨p.reverse, y, x, hp.swap, List.mem_reverse.mpr hvp⟩
  exists_even_rung :=
    let ⟨i, p, x, y, hp, he⟩ := h.exists_even_rung
    ⟨i, p.reverse, y, x, hp.swap, (pathLength_reverse p).symm ▸ he⟩

/-- Three rungs, one from each strip, form a prism. -/
theorem isPrism (h : IsHyperprism G S A B) {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) : IsPrism G a b R :=
  isPrism_of_isRung h.disjoint_ends h.adj_iff hR

/-- Every vertex of `A` is the first vertex of a rung. -/
theorem exists_rung_of_mem_a (h : IsHyperprism G S A B) (hx : x ∈ S i) (hxA : x ∈ A) :
    ∃ p y, IsRung G (S i) A B p x y := by
  obtain ⟨p, x', y, hp, hxp⟩ := h.exists_rung hx
  obtain rfl := (hp.mem_a_iff hxp).mp hxA
  exact ⟨p, y, hp⟩

/-- Every vertex of `B` is the last vertex of a rung. -/
theorem exists_rung_of_mem_b (h : IsHyperprism G S A B) (hy : y ∈ S i) (hyB : y ∈ B) :
    ∃ p x, IsRung G (S i) A B p x y :=
  let ⟨p, x, hp⟩ := h.swap.exists_rung_of_mem_a hy hyB
  ⟨p.reverse, x, hp.swap⟩

/-- There is a rung in each strip. -/
theorem exists_rungs (h : IsHyperprism G S A B) :
    ∃ (R : Fin 3 → List V) (a b : Fin 3 → V), ∀ i, IsRung G (S i) A B (R i) (a i) (b i) := by
  choose v hv using h.nonempty
  choose R a b hR using fun i => h.exists_rung (hv i)
  exact ⟨R, a, b, fun i => (hR i).1⟩

end IsHyperprism

/-- In a choice of one rung from each strip, one rung can be replaced. -/
theorem isRung_update {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) (hp : IsRung G (S i) A B p x y) (l : Fin 3) :
    IsRung G (S l) A B (Function.update R i p l) (Function.update a i x l)
      (Function.update b i y l) := by
  by_cases hl : l = i
  · subst hl
    simpa using hp
  · simpa [hl] using hR l

namespace IsHyperprism

/-- Two rungs of different strips are part of a prism. -/
private theorem exists_isPrism (h : IsHyperprism G S A B) (hij : i ≠ j)
    (hp : IsRung G (S i) A B p x y) (hq : IsRung G (S j) A B q x' y') :
    ∃ a b R, IsPrism G a b R ∧ R i = p ∧ R j = q := by
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  exact ⟨_, _, _, h.isPrism (isRung_update (isRung_update hR hp) hq), by simp [hij], by simp⟩

/-- The strips are disjoint. -/
theorem disjoint (h : IsHyperprism G S A B) (hij : i ≠ j) {v : V} (hv : v ∈ S i) : v ∉ S j := by
  intro hv'
  obtain ⟨p, x, y, hp, hvp⟩ := h.exists_rung hv
  obtain ⟨q, x', y', hq, hvq⟩ := h.exists_rung hv'
  obtain ⟨a, b, R, hR, rfl, rfl⟩ := h.exists_isPrism hij hp hq
  exact hR.disjoint hij hvp hvq

/-- The two ends of a rung are different. -/
theorem ne (h : IsHyperprism G S A B) {T : Set V} (hp : IsRung G T A B p x y) : x ≠ y := fun he =>
  Set.disjoint_left.mp h.disjoint_ends hp.a_mem (he ▸ hp.b_mem)

/-- The only edges between rungs of different strips join their first and their last vertices. -/
theorem joinedAtEnds (h : IsHyperprism G S A B) (hij : i ≠ j) (hp : IsRung G (S i) A B p x y)
    (hq : IsRung G (S j) A B q x' y') : JoinedAtEnds G p x y q x' y' := fun u hu v hv => by
  rw [h.adj_iff hij u (hp.subset hu) v (hq.subset hv), hp.mem_a_iff hu, hq.mem_a_iff hv,
    hp.mem_b_iff hu, hq.mem_b_iff hv]

/-- In a Berge graph every rung has even length, so its number of vertices is odd. -/
theorem odd_length (h : IsHyperprism G S A B) (hG : IsBerge G) (hp : IsRung G (S i) A B p x y) :
    Odd p.length := by
  have key : ∀ {i j p x y q x' y'}, i ≠ j → IsRung G (S i) A B p x y → IsRung G (S j) A B q x' y' →
      Odd p.length → Odd q.length := by
    intro i j p x y q x' y' hij hp hq hodd
    obtain ⟨a, b, R, hR, rfl, rfl⟩ := h.exists_isPrism hij hp hq
    rw [← Nat.not_even_iff_odd] at hodd ⊢
    rwa [hR.even_length_iff hG j i]
  obtain ⟨j, q, x', y', hq, he⟩ := h.exists_even_rung
  have hq' : Odd q.length := by
    rw [hq.isPathFrom.isPathList.length_eq_pathLength_add_one]
    exact he.add_one
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  exact key hki (hR k) hp (key hkj.symm hq (hR k) hq')

/-- In a Berge graph three rungs, one from each strip, form an even prism. -/
theorem isEvenPrism (h : IsHyperprism G S A B) (hG : IsBerge G) {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) :
    IsEvenPrism G a b R where
  toIsPrism := h.isPrism hR
  even i := by
    have hodd := h.odd_length hG (hR i)
    rwa [(hR i).isPathFrom.isPathList.length_eq_pathLength_add_one, Nat.odd_add_one,
      Nat.not_odd_iff_even] at hodd

/-- In a Berge graph a vertex of `A` is not adjacent to a vertex of `B`. -/
theorem not_adj (h : IsHyperprism G S A B) (hG : IsBerge G) (hx : x ∈ A) (hy : y ∈ B) :
    ¬ G.Adj x y := by
  intro hxy
  obtain ⟨i, hi⟩ := h.exists_mem (Or.inl hx)
  obtain ⟨j, hj⟩ := h.exists_mem (Or.inr hy)
  have hxB := Set.disjoint_left.mp h.disjoint_ends hx
  have hyA := Set.disjoint_right.mp h.disjoint_ends hy
  by_cases hij : i = j
  · subst hij
    have hrung : IsRung G (S i) A B [x, y] x y := by
      refine ⟨isPathFrom_pair hxy, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩ <;>
        rcases List.mem_pair.mp hz with rfl | rfl
      exacts [hi, hj, iff_of_true hx rfl, iff_of_false hyA hxy.ne', iff_of_false hxB hxy.ne,
        iff_of_true hy rfl]
    exact absurd (h.odd_length hG hrung) (by simp)
  · exact ((h.adj_iff hij x hi y hj).mp hxy).elim (fun hc => hyA hc.2) fun hc => hxB hc.1

/-! ### Construction -/

/-- In a family of paths, let `x` be the first vertex of a path in row `i`. If the only edges
between paths of different rows join their first and their last vertices, then no other path of the
family contains `x` except as its first vertex. -/
private theorem eq_of_mem_of_paths {Q : Fin 3 → List V → V → V → Prop}
    (hQ : ∀ i, ∃ p x y, Q i p x y)
    (hP : ∀ i p x y, Q i p x y → IsPathFrom G p x y ∧ x ≠ y)
    (hadj : ∀ ⦃i j p x y q x' y'⦄, i ≠ j → Q i p x y → Q j q x' y' → JoinedAtEnds G p x y q x' y')
    (hp : Q i p x y) (hq : Q j q x' y') (hx : x ∈ q) : x = x' := by
  have hends : ∀ {i p x y}, Q i p x y → x ∈ p := fun h => (hP _ _ _ _ h).1.ends_mem.1
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨r, u, v, hr⟩ := hQ k
  have hux := (hadj hki hr hp u (hends hr) x (hends hp)).mpr (Or.inl ⟨rfl, rfl⟩)
  exact ((hadj hkj hr hq u (hends hr) x hx).mp hux).elim And.right fun hc =>
    absurd hc.1 (hP _ _ _ _ hr).2

/-- Let `Q` be a family of paths in three nonempty rows, where `Q i p x y` says that the path `p`
from `x` to `y ≠ x` is in row `i`. Suppose that the only edges between paths of different rows join
their first and their last vertices, and that some path has even length. Then the vertex sets of the
rows, with the set of the first vertices and the set of the last vertices, form a hyperprism. -/
theorem of_paths {Q : Fin 3 → List V → V → V → Prop} (hQ : ∀ i, ∃ p x y, Q i p x y)
    (hP : ∀ i p x y, Q i p x y → IsPathFrom G p x y ∧ x ≠ y)
    (hadj : ∀ ⦃i j p x y q x' y'⦄, i ≠ j → Q i p x y → Q j q x' y' → JoinedAtEnds G p x y q x' y')
    (heven : ∃ i p x y, Q i p x y ∧ Even (pathLength p)) :
    IsHyperprism G (fun i => {v | ∃ p x y, Q i p x y ∧ v ∈ p}) {x | ∃ i p y, Q i p x y}
      {y | ∃ i p x, Q i p x y} := by
  have ha : ∀ {i p x y u}, Q i p x y → u ∈ p → ((∃ j q v, Q j q u v) ↔ u = x) := by
    refine fun {i p x y u} hp hu => ⟨fun ⟨j, q, v, hq⟩ => ?_, fun he => ⟨i, p, y, he ▸ hp⟩⟩
    exact eq_of_mem_of_paths hQ hP hadj hq hp hu
  have hb : ∀ {i p x y v}, Q i p x y → v ∈ p → ((∃ j q u, Q j q u v) ↔ v = y) := by
    refine fun {i p x y v} hp hv => ⟨fun ⟨j, q, u, hq⟩ => ?_, fun he => ⟨i, p, x, he ▸ hp⟩⟩
    -- reverse all paths of the family
    refine eq_of_mem_of_paths (G := G) (Q := fun i p x y => Q i p.reverse y x)
      (fun i => ?_) (fun i p x y h => ?_) (fun i j p x y q x' y' hij h h' => ?_)
      (p := q.reverse) (q := p.reverse) (by simpa using hq) (by simpa using hp)
      (List.mem_reverse.mpr hv)
    · obtain ⟨p, x, y, h⟩ := hQ i
      exact ⟨p.reverse, y, x, by simpa using h⟩
    · obtain ⟨h, hne⟩ := hP _ _ _ _ h
      exact ⟨by simpa using h.reverse, hne.symm⟩
    · simpa using (hadj hij h h').reverse
  have hrung : ∀ {i p x y}, Q i p x y → IsRung G {v | ∃ p x y, Q i p x y ∧ v ∈ p}
      {x | ∃ i p y, Q i p x y} {y | ∃ i p x, Q i p x y} p x y := fun h =>
    ⟨(hP _ _ _ _ h).1, fun hz => ⟨_, _, _, h, hz⟩, ha h, hb h⟩
  refine ⟨fun i => ?_, ?_, Set.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, x, y, h⟩ := hQ i
    exact ⟨x, p, x, y, h, (hP _ _ _ _ h).1.ends_mem.1⟩
  · rintro v (⟨i, p, y, h⟩ | ⟨i, p, x, h⟩)
    exacts [⟨i, p, v, y, h, (hP _ _ _ _ h).1.ends_mem.1⟩,
      ⟨i, p, x, v, h, (hP _ _ _ _ h).1.ends_mem.2⟩]
  · rintro v hv ⟨i, p, x, h⟩
    exact (hP _ _ _ _ h).2 ((ha h (hP _ _ _ _ h).1.ends_mem.2).mp hv).symm
  · rintro i j hij u ⟨p, x, y, hp, hu⟩ v ⟨q, x', y', hq, hv⟩
    rw [hadj hij hp hq u hu v hv]
    exact or_congr (and_congr (ha hp hu).symm (ha hq hv).symm)
      (and_congr (hb hp hu).symm (hb hq hv).symm)
  · rintro i v ⟨p, x, y, h, hv⟩
    exact ⟨p, x, y, hrung h, hv⟩
  · obtain ⟨i, p, x, y, h, he⟩ := heven
    exact ⟨i, p, x, y, hrung h, he⟩

end IsHyperprism

/-! ### Maximal hyperprisms -/

/-- A hyperprism such that no hyperprism of the graph has more vertices. This is meant for finite
graphs, since `Set.ncard` is `0` for an infinite set. -/
structure IsMaximalHyperprism (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) : Prop
    extends IsHyperprism G S A B where
  /-- No hyperprism has more vertices. -/
  ncard_le {S' : Fin 3 → Set V} {A' B' : Set V} (h : IsHyperprism G S' A' B') :
    (⋃ i, S' i).ncard ≤ (⋃ i, S i).ncard

/-- The sets `A` and `B` can be exchanged. -/
theorem IsMaximalHyperprism.swap (h : IsMaximalHyperprism G S A B) :
    IsMaximalHyperprism G S B A :=
  ⟨h.toIsHyperprism.swap, h.ncard_le⟩

/-- The setting of the proof that a Berge graph with an even prism has a decomposition or an
appearance of `K₄`. The graph `G` is Berge, has no nondegenerate appearance of `K₄` and admits no
balanced skew partition, and the strips `S 0, S 1, S 2` with the sets `A` and `B` form a maximal
hyperprism in `G`. -/
structure HyperprismSetup (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) : Prop
    extends IsMaximalHyperprism G S A B where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The graph has no nondegenerate appearance of `K₄`. -/
  noNondegenerateK4Appearance : NoNondegenerateK4Appearance G
  /-- The graph admits no balanced skew partition. -/
  not_admitsBalancedSkewPartition : ¬ AdmitsBalancedSkewPartition G

/-- The sets `A` and `B` can be exchanged. -/
theorem HyperprismSetup.swap (h : HyperprismSetup G S A B) : HyperprismSetup G S B A :=
  { h with toIsMaximalHyperprism := h.toIsMaximalHyperprism.swap }

/-- If a finite graph has an even prism, then it has a maximal hyperprism. -/
theorem IsEvenPrism.exists_isMaximalHyperprism [Finite V] {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : IsEvenPrism G a b R) : ∃ S A B, IsMaximalHyperprism G S A B := by
  have hH := IsHyperprism.of_paths (Q := fun i p x y => p = R i ∧ x = a i ∧ y = b i)
    (fun i => ⟨_, _, _, rfl, rfl, rfl⟩)
    (by rintro i _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨h.isPathFrom i, h.ne i⟩)
    (by rintro i j _ _ _ _ _ _ hij ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ u hu v hv
        exact h.adj_iff hij hu hv)
    ⟨0, _, _, _, ⟨rfl, rfl, rfl⟩, h.even 0⟩
  obtain ⟨⟨S, A, B⟩, hS, hmax⟩ := exists_max_nat
    (fun x : (Fin 3 → Set V) × Set V × Set V => IsHyperprism G x.1 x.2.1 x.2.2)
    (fun x => (⋃ i, x.1 i).ncard) (Nat.card V) (fun _ _ => Set.ncard_le_card _) ⟨⟨_, _, _⟩, hH⟩
  exact ⟨S, A, B, hS, fun h => hmax ⟨_, _, _⟩ h⟩

/-! ### Examples -/

/-- The graph used in the hyperprism witness below: the triangles `0 1 2` and `6 7 8`, joined by the
paths `0 3 6`, `1 4 7` and `2 5 8`. -/
private def hyperprismWitness : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun x y =>
    (x.val < 3 ∧ y.val < 3) ∨ (6 ≤ x.val ∧ 6 ≤ y.val) ∨ y.val = x.val + 3

private instance : DecidableRel hyperprismWitness.Adj := fun x y => by
  unfold hyperprismWitness; infer_instance

/-- In each residue class modulo `3` the path of length two is a rung. -/
private theorem isRung_hyperprismWitness (i : Fin 3) :
    IsRung hyperprismWitness {v | v.val % 3 = i.val} {v | v.val < 3} {v | 6 ≤ v.val}
      [⟨i, by omega⟩, ⟨i + 3, by omega⟩, ⟨i + 6, by omega⟩] ⟨i, by omega⟩ ⟨i + 6, by omega⟩ := by
  refine ⟨⟨⟨by simp, by simp, fun k l hk hl => ?_⟩, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hk hl
    interval_cases k <;> interval_cases l <;> decide +revert
  all_goals
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, Set.mem_ofPred_eq] at hz ⊢
    omega

/-- The three paths of length two are the strips of a hyperprism. It contains all vertices, so it is
maximal. -/
example : IsMaximalHyperprism hyperprismWitness (fun i => {v | v.val % 3 = i.val}) {v | v.val < 3}
    {v | 6 ≤ v.val} := by
  refine ⟨⟨fun i => ⟨⟨i, by omega⟩, ?_⟩, fun {v} _ => ⟨⟨v % 3, by omega⟩, rfl⟩,
    Set.disjoint_left.mpr fun v hv hv' => ?_, fun i j hij u hu v hv => ?_,
    fun {i v} hv => ⟨_, _, _, isRung_hyperprismWitness i, ?_⟩,
    0, _, _, _, isRung_hyperprismWitness 0, 1, rfl⟩, fun _ => ?_⟩
  on_goal 5 =>
    exact Set.ncard_le_ncard fun v _ => Set.mem_iUnion.mpr ⟨⟨v % 3, by omega⟩, rfl⟩
  all_goals simp only [Set.mem_ofPred_eq, hyperprismWitness, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff, List.mem_cons, List.not_mem_nil, or_false] at *
  all_goals omega

end PaperLib.PerfectGraph
