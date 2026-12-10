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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two-vertex strips give a double split graph

Let `G` have a striation whose strips and antistrips cover all vertices and each have exactly two
vertices. This file shows that `G` is a double split graph. It closes one case of the proof that a
graph with a degenerate appearance of `K₄` is a double split graph or has a decomposition.

## Main results

* `isDoubleSplitGraph_of_striation_two_vertices`: `G` is a double split graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A strip whose vertex set has exactly two elements is `({x}, ∅, {y})`, and `xy` is an edge. The
two elements are one end in `A` and one end in `B`, so `C` is empty. So every rung has empty
interior, and since it has odd length it is the single edge `xy`. -/
private theorem strip_two [Finite V] {G : SimpleGraph V} {Sv : Set V × Set V × Set V}
    (hstrip : IsStrip G Sv) (hcard : (stripVertices Sv).ncard = 2)
    (hodd : ∀ p : List V, IsSRung G Sv p → Odd (pathLength p)) :
    ∃ x y : V, G.Adj x y ∧ Sv = ({x}, (∅ : Set V), {y}) := by
  have := Fintype.ofFinite V
  obtain ⟨A, C, B⟩ := Sv
  obtain ⟨hAB, hAC, hBC, ⟨x, hx⟩, ⟨y, hy⟩, hcov⟩ := hstrip
  have hxy : x ≠ y := by
    intro h; subst h; exact (Set.disjoint_left.mp hAB hx) hy
  have hsub : ({x, y} : Set V) ⊆ A ∪ B ∪ C := by
    intro z hz
    rcases hz with h | h
    · exact Or.inl (Or.inl (by rw [h]; exact hx))
    · exact Or.inl (Or.inr (by rw [show z = y from h]; exact hy))
  have hcard' : (A ∪ B ∪ C).ncard = 2 := hcard
  have heq : A ∪ B ∪ C = ({x, y} : Set V) :=
    (Set.eq_of_subset_of_ncard_le hsub
      (le_of_eq (by rw [hcard', Set.ncard_pair hxy])) (Set.toFinite _)).symm
  -- `A = {x}`, `B = {y}`, `C = ∅`
  have hAeq : A = ({x} : Set V) := by
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.singleton_subset_iff.mpr hx)
    have hzm : z ∈ ({x, y} : Set V) := by rw [← heq]; exact Or.inl (Or.inl hz)
    rcases hzm with h | h
    · exact h
    · exfalso
      rw [show z = y from h] at hz
      exact (Set.disjoint_left.mp hAB hz) hy
  have hBeq : B = ({y} : Set V) := by
    refine Set.Subset.antisymm (fun z hz => ?_) (Set.singleton_subset_iff.mpr hy)
    have hzm : z ∈ ({x, y} : Set V) := by rw [← heq]; exact Or.inl (Or.inr hz)
    rcases hzm with h | h
    · exfalso
      rw [h] at hz
      exact (Set.disjoint_left.mp hAB hx) hz
    · exact h
  have hCeq : C = (∅ : Set V) := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun z hz => ?_)
    have hzm : z ∈ ({x, y} : Set V) := by rw [← heq]; exact Or.inr hz
    rcases hzm with h | h
    · rw [h] at hz; exact (Set.disjoint_left.mp hAC hx) hz
    · rw [show z = y from h] at hz; exact (Set.disjoint_left.mp hBC hy) hz
  -- a rung through `x`; its interior lies in `C = ∅`, so it is the single edge `xy`
  obtain ⟨p, hp, -⟩ := hcov x (Or.inl (Or.inl hx))
  have hoddp := hodd p hp
  obtain ⟨a', b', hpf, ha', hb', -, -, hint⟩ := hp
  have ha'x : a' = x := by rw [hAeq] at ha'; exact ha'
  have hb'y : b' = y := by rw [hBeq] at hb'; exact hb'
  have hnil : (interior p).length = 0 := by
    rcases hq : interior p with _ | ⟨w, ws⟩
    · simp
    · exfalso
      have hw : w ∈ interior p := by rw [hq]; simp
      have hwC := hint w hw
      rw [hCeq] at hwC
      exact hwC
  have hone : pathLength p = 1 := by
    rw [length_interior] at hnil
    have hplen := length_eq_pathLength_add_one hpf.1
    rw [Nat.odd_iff] at hoddp
    omega
  have hadj : G.Adj x y := by
    have := isPathFrom_ends_adj_of_length_one hpf hone
    rwa [ha'x, hb'y] at this
  exact ⟨x, y, hadj, by rw [hAeq, hBeq, hCeq]⟩

/-- Suppose the strips and antistrips cover all vertices, the strip `S i` has vertices `a i, b i`,
and the antistrip `T j` has vertices `c j, d j`. Then every vertex is one of these. -/
private theorem surjective_of_striationVertices_eq_univ {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {a b : Fin m → V}
    {c d : Fin n → V} (hcover : striationVertices S T = (Set.univ : Set V))
    (hSV : ∀ i : Fin m, stripVertices (S i) = ({a i, b i} : Set V))
    (hTV : ∀ j : Fin n, stripVertices (T j) = ({c j, d j} : Set V)) :
    Function.Surjective (Sum.elim (Sum.elim a b) (Sum.elim c d)) := by
  intro v
  have hv : v ∈ striationVertices S T := by rw [hcover]; exact Set.mem_univ v
  simp only [striationVertices, Set.mem_union, Set.mem_iUnion] at hv
  rcases hv with ⟨i, hvi⟩ | ⟨j, hvj⟩
  · rw [hSV i] at hvi
    rcases hvi with h | h
    · exact ⟨Sum.inl (Sum.inl i), h.symm⟩
    · exact ⟨Sum.inl (Sum.inr i), (show v = b i from h).symm⟩
  · rw [hTV j] at hvj
    rcases hvj with h | h
    · exact ⟨Sum.inr (Sum.inl j), h.symm⟩
    · exact ⟨Sum.inr (Sum.inr j), (show v = d j from h).symm⟩

/-- If `G` has a striation whose strips and antistrips cover all vertices and each have exactly two
vertices, then `G` is a double split graph. -/
theorem isDoubleSplitGraph_of_striation_two_vertices [Finite V]
    {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T)
    (hcover : striationVertices S T = (Set.univ : Set V))
    (hS : ∀ i : Fin m, (stripVertices (S i)).ncard = 2)
    (hT : ∀ j : Fin n, (stripVertices (T j)).ncard = 2) :
    IsDoubleSplitGraph G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hLm, hLn, hL10, hL11, hL12, -, -⟩ := hL
  -- every strip is `({aᵢ}, ∅, {bᵢ})` with `aᵢbᵢ` an edge
  have hSsplit : ∀ i : Fin m, ∃ x y : V, G.Adj x y ∧ S i = ({x}, (∅ : Set V), {y}) :=
    fun i => strip_two (hL1 i) (hS i) (fun p hp => hL6 i p hp)
  choose a b hab hSeq using hSsplit
  -- and, in `Gᶜ`, every antistrip is `({cⱼ}, ∅, {dⱼ})` with `cⱼdⱼ` a nonedge of `G`
  have hTsplit : ∀ j : Fin n, ∃ x y : V, Gᶜ.Adj x y ∧ T j = ({x}, (∅ : Set V), {y}) :=
    fun j => strip_two (G := Gᶜ) (hL2 j) (hT j) (fun p hp => hL7 j p hp)
  choose c d hcd hTeq using hTsplit
  have hSV : ∀ i : Fin m, stripVertices (S i) = ({a i, b i} : Set V) := by
    intro i
    rw [hSeq i]
    simp only [stripVertices, Set.union_empty, Set.singleton_union]
  have hTV : ∀ j : Fin n, stripVertices (T j) = ({c j, d j} : Set V) := by
    intro j
    rw [hTeq j]
    simp only [stripVertices, Set.union_empty, Set.singleton_union]
  have haS : ∀ i : Fin m, a i ∈ stripVertices (S i) := by intro i; rw [hSV i]; simp
  have hbS : ∀ i : Fin m, b i ∈ stripVertices (S i) := by intro i; rw [hSV i]; simp
  have hcT : ∀ j : Fin n, c j ∈ stripVertices (T j) := by intro j; rw [hTV j]; simp
  have hdT : ∀ j : Fin n, d j ∈ stripVertices (T j) := by intro j; rw [hTV j]; simp
  -- each listed vertex lies in the strip or antistrip it comes from, and these are disjoint
  let blk : (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) → Fin m ⊕ Fin n :=
    Sum.elim (Sum.elim Sum.inl Sum.inl) (Sum.elim Sum.inr Sum.inr)
  let part : Fin m ⊕ Fin n → Set V :=
    Sum.elim (fun i => stripVertices (S i)) (fun j => stripVertices (T j))
  have hmem : ∀ k, Sum.elim (Sum.elim a b) (Sum.elim c d) k ∈ part (blk k) := by
    rintro ((i | i) | (j | j))
    · exact haS i
    · exact hbS i
    · exact hcT j
    · exact hdT j
  have hdisj : ∀ k k', k ≠ k' → Disjoint (part k) (part k') := by
    rintro (i | j) (i' | j') hne
    · exact hL3 i i' fun h => hne (congrArg Sum.inl h)
    · exact hL5 i j'
    · exact (hL5 i' j).symm
    · exact hL4 j j' fun h => hne (congrArg Sum.inr h)
  -- so two equal listed vertices come from the same strip or antistrip, whose two ends differ
  have hinj : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim c d)) := by
    intro k k' h
    have hblk : blk k = blk k' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ _ hne) (hmem k) (h ▸ hmem k')
    rcases k with (i | i) | (j | j) <;> rcases k' with (i' | i') | (j' | j') <;>
      simp only [blk, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hblk h ⊢ <;> subst hblk
    all_goals first
      | rfl
      | exact (hab _).ne h
      | exact (hab _).ne h.symm
      | exact (hcd _).ne h
      | exact (hcd _).ne h.symm
  -- and they exhaust `V(G)`, because `V(L) = V(G)`
  have hsurj : Function.Surjective (Sum.elim (Sum.elim a b) (Sum.elim c d)) :=
    surjective_of_striationVertices_eq_univ hcover hSV hTV
  refine ⟨m, n, a, b, c, d, hLm, hLn, ⟨hinj, hsurj⟩, hab, ?_, ?_, ?_, ?_⟩
  · -- `cⱼ` is nonadjacent to `dⱼ`
    exact fun j => ((SimpleGraph.compl_adj G _ _).mp (hcd j)).2
  · -- distinct strips are anticomplete
    intro i i' hne
    have hz : ∀ z ∈ ({a i, b i} : Set V), ∀ w ∈ ({a i', b i'} : Set V), ¬ G.Adj z w := by
      intro z hz w hw
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hL10 i i' hlt (by rw [hSV i]; exact hz) (by rw [hSV i']; exact hw)
      · exact fun hadj =>
          hL10 i' i hlt (by rw [hSV i']; exact hw) (by rw [hSV i]; exact hz) hadj.symm
    exact ⟨hz _ (Or.inl rfl) _ (Or.inl rfl), hz _ (Or.inl rfl) _ (Or.inr rfl),
      hz _ (Or.inr rfl) _ (Or.inl rfl), hz _ (Or.inr rfl) _ (Or.inr rfl)⟩
  · -- distinct antistrips are complete
    intro j j' hne
    have hz : ∀ z ∈ ({c j, d j} : Set V), ∀ w ∈ ({c j', d j'} : Set V), G.Adj z w := by
      intro z hz w hw
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hL11 j j' hlt (by rw [hTV j]; exact hz) (by rw [hTV j']; exact hw)
      · exact (hL11 j' j hlt (by rw [hTV j']; exact hw) (by rw [hTV j]; exact hz)).symm
    exact ⟨hz _ (Or.inl rfl) _ (Or.inl rfl), hz _ (Or.inl rfl) _ (Or.inr rfl),
      hz _ (Or.inr rfl) _ (Or.inl rfl), hz _ (Or.inr rfl) _ (Or.inr rfl)⟩
  · -- parallel or co-parallel: exactly the two-edge condition
    intro i j
    rcases hL12 i j with hpar | hcop
    · rw [hSeq i, hTeq j] at hpar
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpar
      refine Or.inl ⟨h1 rfl (Or.inl rfl), h2 rfl (Or.inl rfl), ?_, ?_⟩
      · exact fun hadj => h4 rfl (Or.inl rfl) hadj.symm
      · exact fun hadj => h3 rfl (Or.inl rfl) hadj.symm
    · rw [hSeq i, hTeq j] at hcop
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcop
      refine Or.inr ⟨?_, ?_, h1 rfl (Or.inl rfl), h2 rfl (Or.inl rfl)⟩
      · exact fun hadj => h4 rfl (Or.inl rfl) hadj.symm
      · exact fun hadj => h3 rfl (Or.inl rfl) hadj.symm

end PaperLib.PerfectGraph
