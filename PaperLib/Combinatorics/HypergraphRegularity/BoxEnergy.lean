module

public import TauCeti.Combinatorics.Hypergraph.Energy
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition
import TauCeti.Order.Partition.Pi

/-!
# Transversal and Diagonal Box Energy, Extremal Evaluations, and Complement Duality

This module develops the box-density, complement, and partition-energy calculus for finite
`r`-uniform hypergraphs (`TauCeti.UniformHypergraph r V`):

1. **Box-edge injectivity, coordinate symmetry, and singleton boxes**: injectivity of every
   edge-forming tuple in `H.boxEdges A`, invariance of `#(H.boxEdges A)` and `H.boxDensity A` under
   coordinate permutations `Equiv.Perm (Fin r)`, characterization of homomorphisms out of
   `complete r (Fin r)`, and indicator evaluation on singleton boxes `i ↦ {x i}`.
2. **Complement hypergraphs and ordered edge fractions**: the complement `r`-uniform hypergraph
   `H.compl`, involution and empty/complete duality, edge-count and edge-density complementation,
   disjoint-box edge partition and box-density complementation `H.compl.boxDensity A =
   1 - H.boxDensity A`, and the global ordered edge fraction `H.orderedEdgeFraction` together with
   its `r! * #H.edges / |V|ʳ` formula, agreement with `(complete r (Fin r)).homDensity H`, and
   comparison `H.orderedEdgeFraction ≤ H.edgeDensity`.
3. **Orthogonal transversal–diagonal split of size-weighted box energy**: decomposition of
   `H.weightedEnergy P` into `H.transversalWeightedEnergy P` (injective cell assignments) and
   `H.diagWeightedEnergy P` (non-injective cell assignments), vanishing at `⊤` (for `2 ≤ r`) and
   `⊥`, and the cell-size bound `H.diagWeightedEnergy P ≤ (r.choose 2 : ℝ) * m / Fintype.card V`
   when every part of `P` has size at most `m`.
4. **Extremal partition energies, sandwich bounds, Popoviciu `1 / 4` range law, and witnesses**:
   exact evaluations `H.weightedEnergy ⊤ = (H.orderedEdgeFraction : ℝ) ^ 2` and
   `H.weightedEnergy ⊥ = H.orderedEdgeFraction`, global sandwich inequalities across all vertex
   partitions, the Popoviciu `1 / 4` bound on `H.weightedEnergy Q - H.weightedEnergy P`, concrete
   evaluations on `complete 3 (Fin 3)`, and `[Nontrivial V]` witnesses on `complete 2 V`.

## Main declarations

* `TauCeti.UniformHypergraph.compl`: the complement `r`-uniform hypergraph with edges
  `univ.powersetCard r \ H.edges`.
* `TauCeti.UniformHypergraph.orderedEdgeFraction`: the global box density
  `H.boxDensity fun _ ↦ univ` in `ℚ`.
* `TauCeti.UniformHypergraph.transversalWeightedEnergy`,
  `TauCeti.UniformHypergraph.diagWeightedEnergy`: the injective and non-injective components of
  `H.weightedEnergy P`.
* `TauCeti.UniformHypergraph.card_boxEdges_comp_perm`,
  `TauCeti.UniformHypergraph.boxDensity_comp_perm`: coordinate permutation symmetry of box counts
  and box densities.
* `TauCeti.UniformHypergraph.card_boxEdges_univ`,
  `TauCeti.UniformHypergraph.orderedEdgeFraction_eq_div`,
  `TauCeti.UniformHypergraph.orderedEdgeFraction_eq_homDensity`,
  `TauCeti.UniformHypergraph.orderedEdgeFraction_le_edgeDensity`: full-box edge count, rational
  formula, homomorphism-density bridge, and comparison with unordered edge density.
* `TauCeti.UniformHypergraph.edgeDensity_compl`,
  `TauCeti.UniformHypergraph.boxDensity_compl`: global and pairwise-disjoint box-density
  complementation.
* `TauCeti.UniformHypergraph.weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy`,
  `TauCeti.UniformHypergraph.diagWeightedEnergy_le_of_card_le`: orthogonal split and cell-size
  upper bound on diagonal box energy.
* `TauCeti.UniformHypergraph.weightedEnergy_top`,
  `TauCeti.UniformHypergraph.weightedEnergy_bot`,
  `TauCeti.UniformHypergraph.orderedEdgeFraction_sq_le_weightedEnergy`,
  `TauCeti.UniformHypergraph.weightedEnergy_le_orderedEdgeFraction`,
  `TauCeti.UniformHypergraph.weightedEnergy_bot_sub_weightedEnergy_top_le_quarter`,
  `TauCeti.UniformHypergraph.weightedEnergy_sub_le_quarter`: extremal partition energies, global
  sandwich bounds, and Popoviciu quarter-gap bounds.
-/

public section

open Finset Finpartition
open scoped Function

namespace TauCeti.UniformHypergraph

/-! ### Section 1: Box-Edge Injectivity, Coordinate Symmetry, and Singleton Boxes -/

section BoxBasics

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The empty `r`-uniform hypergraph has no edge-forming tuples in any Cartesian box. -/
@[simp, grind =]
theorem boxEdges_empty (A : Fin r → Finset V) : (empty r V).boxEdges A = ∅ := by
  ext x
  simp

/-- The empty `r`-uniform hypergraph has box density `0` on every Cartesian box. -/
@[simp, grind =]
theorem boxDensity_empty (A : Fin r → Finset V) : (empty r V).boxDensity A = 0 := by
  rw [boxDensity_def, boxEdges_empty, card_empty, Nat.cast_zero, zero_div]

/-- Every ordered `r`-tuple in `H.boxEdges A` is injective because its unordered image is an
`r`-element hyperedge of `H`. -/
theorem injective_of_mem_boxEdges {H : UniformHypergraph r V} {A : Fin r → Finset V}
    {x : Fin r → V} (hx : x ∈ H.boxEdges A) : Function.Injective x := by
  have himg : #(univ.image x) = #(univ : Finset (Fin r)) := by
    rw [H.edge_card _ (mem_boxEdges.mp hx).2, card_univ, Fintype.card_fin]
  have hinj : Set.InjOn x ↑(univ : Finset (Fin r)) := card_image_iff.mp himg
  rwa [coe_univ, Set.injOn_univ] at hinj

/-- Permuting box coordinates along `σ : Equiv.Perm (Fin r)` preserves the number of edge-forming
ordered tuples. -/
theorem card_boxEdges_comp_perm (H : UniformHypergraph r V) (A : Fin r → Finset V)
    (σ : Equiv.Perm (Fin r)) :
    #(H.boxEdges (A ∘ σ)) = #(H.boxEdges A) := by
  refine card_equiv (Equiv.arrowCongr σ (Equiv.refl V)) fun x ↦ ?_
  have himg : univ.image (Equiv.arrowCongr σ (Equiv.refl V) x) = univ.image x := by
    ext v
    simp only [mem_image, mem_univ, true_and, Equiv.arrowCongr_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩
  simp only [mem_boxEdges, himg, Equiv.arrowCongr_apply, Function.comp_apply]
  refine and_congr_left' ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
  · simpa using hx (σ.symm i)
  · simpa using hx (σ i)

/-- Permuting box coordinates along `σ : Equiv.Perm (Fin r)` preserves `H.boxDensity`. -/
theorem boxDensity_comp_perm (H : UniformHypergraph r V) (A : Fin r → Finset V)
    (σ : Equiv.Perm (Fin r)) :
    H.boxDensity (A ∘ σ) = H.boxDensity A := by
  have hprod : ∏ i, #(A (σ i)) = ∏ i, #(A i) :=
    Equiv.prod_comp σ fun i ↦ #(A i)
  rw [boxDensity_def, boxDensity_def, H.card_boxEdges_comp_perm A σ]
  simp only [Function.comp_apply, hprod]

/-- A vertex map `x : Fin r → V` is a hypergraph homomorphism out of the single-edge pattern
`complete r (Fin r)` into `H` if and only if its unordered image `univ.image x` is an edge of
`H`. -/
theorem isHom_complete_fin_iff {H : UniformHypergraph r V} {x : Fin r → V} :
    (complete r (Fin r)).IsHom H x ↔ univ.image x ∈ H.edges := by
  have hedges : (complete r (Fin r)).edges = {univ} := by
    ext e
    rw [mem_edges_complete, mem_singleton, ← card_eq_iff_eq_univ, Fintype.card_fin]
  simp [isHom_iff, hedges]

/-- On the singleton Cartesian box `i ↦ {x i}`, the box density of `H` is `1` if `univ.image x` is
an edge of `H` and `0` otherwise. -/
theorem boxDensity_singleton (H : UniformHypergraph r V) (x : Fin r → V) :
    H.boxDensity (fun i ↦ {x i}) = if univ.image x ∈ H.edges then 1 else 0 := by
  rw [boxDensity_def]
  simp only [card_singleton, prod_const_one, Nat.cast_one, div_one]
  split_ifs with hx
  · have hbox : H.boxEdges (fun i ↦ {x i}) = {x} := by
      ext y
      simp only [mem_boxEdges, mem_singleton, funext_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [funext h] using hx⟩⟩
    rw [hbox, card_singleton, Nat.cast_one]
  · have hbox : H.boxEdges (fun i ↦ {x i}) = ∅ := by
      ext y
      simp only [mem_boxEdges, mem_singleton, notMem_empty, iff_false, not_and]
      intro hy hmem
      exact hx (by simpa [funext hy] using hmem)
    rw [hbox, card_empty, Nat.cast_zero]

end BoxBasics

/-! ### Section 2: Complement Hypergraphs and Ordered Edge Fractions -/

section ComplementAndOrderedFraction

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The **complement `r`-uniform hypergraph** `H.compl` on a finite vertex type `V`, whose
hyperedges are the `r`-element subsets of `V` not belonging to `H.edges`. -/
def compl (H : UniformHypergraph r V) : UniformHypergraph r V where
  edges := univ.powersetCard r \ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_sdiff.mp he).1).2

/-- Unfolding lemma for `UniformHypergraph.compl`. -/
theorem compl_def (H : UniformHypergraph r V) :
    H.compl = ⟨univ.powersetCard r \ H.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2⟩ := by
  rfl

/-- The edge set of `H.compl` is `univ.powersetCard r \ H.edges`. -/
theorem edges_compl (H : UniformHypergraph r V) :
    H.compl.edges = univ.powersetCard r \ H.edges := by
  rfl

/-- A finset `e` is an edge of `H.compl` if and only if `#e = r` and `e ∉ H.edges`. -/
@[simp, grind =]
theorem mem_compl_edges_iff {H : UniformHypergraph r V} {e : Finset V} :
    e ∈ H.compl.edges ↔ #e = r ∧ e ∉ H.edges := by
  simp [edges_compl, mem_powersetCard]

/-- Complementing an `r`-uniform hypergraph twice recovers the original hypergraph. -/
@[simp, grind =]
theorem compl_compl (H : UniformHypergraph r V) : H.compl.compl = H := by
  ext e
  rw [mem_compl_edges_iff, mem_compl_edges_iff]
  refine ⟨fun ⟨hr, hne⟩ ↦ ?_, fun he ↦ ⟨H.edge_card e he, fun h ↦ h.2 he⟩⟩
  by_contra hn
  exact hne ⟨hr, hn⟩

/-- The complement of the empty `r`-uniform hypergraph is the complete `r`-uniform hypergraph. -/
@[simp, grind =]
theorem compl_empty : (empty r V).compl = complete r V := by
  ext e
  simp

/-- The complement of the complete `r`-uniform hypergraph is the empty `r`-uniform hypergraph. -/
@[simp, grind =]
theorem compl_complete : (complete r V).compl = empty r V := by
  rw [← compl_empty, compl_compl]

/-- The edge counts of `H` and `H.compl` sum to `(Fintype.card V).choose r`. -/
theorem card_edges_add_card_edges_compl (H : UniformHypergraph r V) :
    #H.edges + #H.compl.edges = (Fintype.card V).choose r := by
  rw [edges_compl, add_comm, card_sdiff_add_card_eq_card H.edges_subset_powersetCard,
    card_powersetCard, card_univ]

/-- The complement `H.compl` has `(Fintype.card V).choose r - #H.edges` hyperedges. -/
theorem card_edges_compl (H : UniformHypergraph r V) :
    #H.compl.edges = (Fintype.card V).choose r - #H.edges :=
  Nat.eq_sub_of_add_eq' H.card_edges_add_card_edges_compl

/-- When `r ≤ Fintype.card V`, the edge density of `H.compl` is `1 - H.edgeDensity`. -/
theorem edgeDensity_compl (H : UniformHypergraph r V) (hr : r ≤ Fintype.card V) :
    H.compl.edgeDensity = 1 - H.edgeDensity := by
  have hpos : ((Fintype.card V).choose r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hsum : (#H.edges : ℚ) + #H.compl.edges = (Fintype.card V).choose r := by
    exact_mod_cast H.card_edges_add_card_edges_compl
  rw [edgeDensity_def, edgeDensity_def, eq_sub_iff_add_eq, ← add_div, add_comm, hsum,
    div_self hpos]

/-- On any Cartesian box `A`, the edge-forming tuples of `H` and of `H.compl` are disjoint. -/
theorem disjoint_boxEdges_compl (H : UniformHypergraph r V) (A : Fin r → Finset V) :
    Disjoint (H.boxEdges A) (H.compl.boxEdges A) := by
  rw [disjoint_left]
  intro x hx hxc
  exact (mem_compl_edges_iff.mp (mem_boxEdges.mp hxc).2).2 (mem_boxEdges.mp hx).2

/-- When the coordinate sets `A i` are pairwise disjoint, every tuple in `Fintype.piFinset A` has
`r` distinct entries and therefore belongs either to `H.boxEdges A` or to `H.compl.boxEdges A`. -/
theorem boxEdges_union_boxEdges_compl (H : UniformHypergraph r V) {A : Fin r → Finset V}
    (hA : Pairwise (Disjoint on A)) :
    H.boxEdges A ∪ H.compl.boxEdges A = Fintype.piFinset A := by
  refine Subset.antisymm (union_subset (H.boxEdges_subset A) (H.compl.boxEdges_subset A))
    fun x hx ↦ ?_
  have hxA : ∀ i, x i ∈ A i := Fintype.mem_piFinset.mp hx
  have hinj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    exact disjoint_left.mp (hA hne) (hxA i) (hij ▸ hxA j)
  have hcard : #(univ.image x) = r := by
    rw [card_image_of_injective univ hinj, card_univ, Fintype.card_fin]
  by_cases hmem : univ.image x ∈ H.edges
  · exact mem_union_left _ (mem_boxEdges.mpr ⟨hxA, hmem⟩)
  · exact mem_union_right _ (mem_boxEdges.mpr ⟨hxA, mem_compl_edges_iff.mpr ⟨hcard, hmem⟩⟩)

/-- When the coordinate sets `A i` are pairwise disjoint, the counts of edge-forming tuples in `H`
and in `H.compl` sum to the box size `∏ i, #(A i)`. -/
theorem card_boxEdges_add_card_boxEdges_compl (H : UniformHypergraph r V) {A : Fin r → Finset V}
    (hA : Pairwise (Disjoint on A)) :
    #(H.boxEdges A) + #(H.compl.boxEdges A) = ∏ i, #(A i) := by
  rw [← card_union_of_disjoint (H.disjoint_boxEdges_compl A), H.boxEdges_union_boxEdges_compl hA,
    Fintype.card_piFinset]

/-- When the coordinate sets `A i` are pairwise disjoint and nonempty, the box density of `H.compl`
on `A` equals `1 - H.boxDensity A`. -/
theorem boxDensity_compl (H : UniformHypergraph r V) {A : Fin r → Finset V}
    (hA : Pairwise (Disjoint on A)) (hne : ∀ i, (A i).Nonempty) :
    H.compl.boxDensity A = 1 - H.boxDensity A := by
  have hprod : ((∏ i, #(A i) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ (hne i).card_pos.ne')
  have hsum : (#(H.boxEdges A) : ℚ) + #(H.compl.boxEdges A) = ((∏ i, #(A i) : ℕ) : ℚ) := by
    exact_mod_cast H.card_boxEdges_add_card_boxEdges_compl hA
  rw [boxDensity_def, boxDensity_def, eq_sub_iff_add_eq, ← add_div, add_comm, hsum,
    div_self hprod]

/-- The **ordered edge fraction** `d̃(H) = d_H(V, …, V)` of an `r`-uniform hypergraph `H` on a
finite vertex type `V`: the rational proportion of ordered `r`-tuples in `Vʳ` whose entries form an
edge of `H` (equal to `0` when `|V|ʳ = 0`). -/
def orderedEdgeFraction (H : UniformHypergraph r V) : ℚ :=
  H.boxDensity fun _ ↦ univ

/-- Unfolding lemma for `UniformHypergraph.orderedEdgeFraction`. -/
theorem orderedEdgeFraction_def (H : UniformHypergraph r V) :
    H.orderedEdgeFraction = H.boxDensity fun _ ↦ univ := by
  rfl

/-- The ordered edge fraction of any `r`-uniform hypergraph is nonnegative. -/
theorem orderedEdgeFraction_nonneg (H : UniformHypergraph r V) :
    0 ≤ H.orderedEdgeFraction := by
  rw [orderedEdgeFraction_def]
  exact H.boxDensity_nonneg _

/-- The ordered edge fraction of any `r`-uniform hypergraph is at most `1`. -/
theorem orderedEdgeFraction_le_one (H : UniformHypergraph r V) :
    H.orderedEdgeFraction ≤ 1 := by
  rw [orderedEdgeFraction_def]
  exact H.boxDensity_le_one _

/-- The empty `r`-uniform hypergraph has ordered edge fraction `0`. -/
@[simp, grind =]
theorem orderedEdgeFraction_empty : (empty r V).orderedEdgeFraction = 0 := by
  rw [orderedEdgeFraction_def, boxDensity_empty]

/-- On the full Cartesian box `Vʳ`, the number of edge-forming ordered `r`-tuples is
`r! * #H.edges`. -/
theorem card_boxEdges_univ (H : UniformHypergraph r V) :
    #(H.boxEdges fun _ ↦ univ) = r.factorial * #H.edges := by
  have hfilter : H.boxEdges (fun _ ↦ univ) =
      ({x : Fin r → V | (complete r (Fin r)).IsHom H x} : Finset (Fin r → V)) := by
    ext x
    simp [isHom_complete_fin_iff]
  rw [hfilter, ← homCount_def, homCount_complete_left_of_card_eq (Fintype.card_fin r)]

/-- Rational counting formula for the ordered edge fraction:
`H.orderedEdgeFraction = (r! * #H.edges) / |V|ʳ`. -/
theorem orderedEdgeFraction_eq_div (H : UniformHypergraph r V) :
    H.orderedEdgeFraction = (r.factorial * #H.edges : ℚ) / (Fintype.card V : ℚ) ^ r := by
  rw [orderedEdgeFraction_def, boxDensity_def, H.card_boxEdges_univ]
  simp

/-- The ordered edge fraction of `H` equals the homomorphism density of the single-edge pattern
`complete r (Fin r)` into `H`. -/
theorem orderedEdgeFraction_eq_homDensity (H : UniformHypergraph r V) :
    H.orderedEdgeFraction = (complete r (Fin r)).homDensity H := by
  rw [H.orderedEdgeFraction_eq_div, homDensity_complete_left_of_card_eq (Fintype.card_fin r)]

/-- When `Fintype.card V < r`, there are no `r`-element edges and `H.orderedEdgeFraction = 0`. -/
theorem orderedEdgeFraction_eq_zero_of_card_lt (H : UniformHypergraph r V)
    (hr : Fintype.card V < r) :
    H.orderedEdgeFraction = 0 := by
  have h0 : #H.edges = 0 :=
    Nat.eq_zero_of_le_zero (H.card_edges_le.trans_eq (Nat.choose_eq_zero_of_lt hr))
  simp [H.orderedEdgeFraction_eq_div, h0]

/-- The ordered edge fraction factors as the falling-factorial ratio `(|V|)_r / |V|ʳ` times the
unordered edge density `H.edgeDensity`. -/
theorem orderedEdgeFraction_eq_mul_edgeDensity (H : UniformHypergraph r V) :
    H.orderedEdgeFraction =
      ((Fintype.card V).descFactorial r : ℚ) / (Fintype.card V : ℚ) ^ r * H.edgeDensity := by
  rcases lt_or_ge (Fintype.card V) r with hlt | hle
  · rw [H.orderedEdgeFraction_eq_zero_of_card_lt hlt, H.edgeDensity_eq_zero_of_card_lt hlt,
      mul_zero]
  · have hchoose : ((Fintype.card V).choose r : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [H.orderedEdgeFraction_eq_div, edgeDensity_def, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    field_simp

/-- For every `r`-uniform hypergraph `H` on a finite vertex type, the ordered edge fraction does
not exceed the unordered edge density `H.edgeDensity`. -/
theorem orderedEdgeFraction_le_edgeDensity (H : UniformHypergraph r V) :
    H.orderedEdgeFraction ≤ H.edgeDensity := by
  rw [H.orderedEdgeFraction_eq_mul_edgeDensity]
  have hratio : ((Fintype.card V).descFactorial r : ℚ) / (Fintype.card V : ℚ) ^ r ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (Fintype.card V).descFactorial_le_pow r) (by positivity)
  exact mul_le_of_le_one_left H.edgeDensity_nonneg hratio

/-- The ordered edge fraction of `H` is strictly positive if and only if `H` has at least one
hyperedge. -/
theorem orderedEdgeFraction_pos_iff {H : UniformHypergraph r V} :
    0 < H.orderedEdgeFraction ↔ H.edges.Nonempty := by
  rw [H.orderedEdgeFraction_eq_div]
  refine ⟨fun hpos ↦ card_pos.mp ?_, fun hne ↦ ?_⟩
  · by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hpos
  · have hnum : (0 : ℚ) < r.factorial * #H.edges := by
      have hcard : 0 < #H.edges := hne.card_pos
      have hfac : 0 < r.factorial := Nat.factorial_pos r
      positivity
    rcases eq_or_ne r 0 with rfl | hr
    · simpa using hnum
    · obtain ⟨e, he⟩ := hne
      obtain ⟨v, -⟩ := card_pos.mp (by rw [H.edge_card e he]; exact Nat.pos_of_ne_zero hr)
      have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      exact div_pos hnum (by positivity)

/-- The ordered edge fraction of `H` vanishes if and only if `H` has no hyperedges. -/
theorem orderedEdgeFraction_eq_zero_iff {H : UniformHypergraph r V} :
    H.orderedEdgeFraction = 0 ↔ H.edges = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← orderedEdgeFraction_pos_iff]
  exact ⟨fun h0 hpos ↦ hpos.ne' h0,
    fun hle ↦ le_antisymm (not_lt.mp hle) H.orderedEdgeFraction_nonneg⟩

/-- Whenever `2 ≤ r`, every `r`-uniform hypergraph `H` satisfies `H.orderedEdgeFraction < 1`
because constant tuples in `Vʳ` fail to be injective. -/
theorem orderedEdgeFraction_lt_one_of_two_le (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.orderedEdgeFraction < 1 := by
  cases isEmpty_or_nonempty V
  · have hlt : Fintype.card V < r := by
      rw [Fintype.card_eq_zero]
      omega
    rw [H.orderedEdgeFraction_eq_zero_of_card_lt hlt]
    exact zero_lt_one
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hnot : (fun _ : Fin r ↦ v₀) ∉ H.boxEdges fun _ ↦ univ := fun hmem ↦ by
      have hinj := H.injective_of_mem_boxEdges hmem
      have h01 : (⟨0, by omega⟩ : Fin r) = ⟨1, by omega⟩ := hinj rfl
      simp at h01
    have hssub : H.boxEdges (fun _ ↦ univ) ⊂ Fintype.piFinset fun _ : Fin r ↦ (univ : Finset V) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨H.boxEdges_subset _, fun heq ↦
        hnot (heq ▸ Fintype.mem_piFinset.mpr fun _ ↦ mem_univ v₀)⟩
    have hlt : #(H.boxEdges fun _ ↦ univ) < ∏ _i : Fin r, #(univ : Finset V) :=
      (card_lt_card hssub).trans_eq (Fintype.card_piFinset _)
    have hV : 0 < Fintype.card V := Fintype.card_pos
    have hpos : (0 : ℚ) < ((∏ _i : Fin r, #(univ : Finset V) : ℕ) : ℚ) := by
      simp only [prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
      positivity
    rw [orderedEdgeFraction_def, boxDensity_def]
    exact (div_lt_one hpos).mpr (by exact_mod_cast hlt)

end ComplementAndOrderedFraction

/-! ### Section 3: Transversal and Diagonal Box Energy and Diagonal Cell-Size Bound -/

section TransversalAndDiagEnergy

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The empty `r`-uniform hypergraph has size-weighted box energy `0` on every vertex partition. -/
@[simp, grind =]
theorem weightedEnergy_empty (P : Finpartition (univ : Finset V)) :
    (empty r V).weightedEnergy P = 0 := by
  simp [weightedEnergy_def]

/-- The **transversal size-weighted energy** `ℰ_trans(H, P)` of a vertex partition `P` of `H`,
summing `(∏ i, |A i| / |V|ʳ) · d_H(A)²` over all injective cell assignments
`A : Fin r → P.parts`. -/
noncomputable def transversalWeightedEnergy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ A : Fin r → P.parts with Function.Injective A,
    (∏ i, (#(A i : Finset V) : ℝ)) / (Fintype.card V : ℝ) ^ r * (H.boxDensity (A ·) : ℝ) ^ 2

/-- Unfolding lemma for `UniformHypergraph.transversalWeightedEnergy`. -/
theorem transversalWeightedEnergy_def (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.transversalWeightedEnergy P = ∑ A : Fin r → P.parts with Function.Injective A,
      (∏ i, (#(A i : Finset V) : ℝ)) / (Fintype.card V : ℝ) ^ r *
        (H.boxDensity (A ·) : ℝ) ^ 2 := by
  rfl

/-- The transversal size-weighted box energy is nonnegative. -/
theorem transversalWeightedEnergy_nonneg (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    0 ≤ H.transversalWeightedEnergy P :=
  sum_nonneg fun _ _ ↦ by positivity

/-- On the empty `r`-uniform hypergraph, the transversal size-weighted energy of any partition is
`0`. -/
@[simp, grind =]
theorem transversalWeightedEnergy_empty (P : Finpartition (univ : Finset V)) :
    (empty r V).transversalWeightedEnergy P = 0 := by
  simp [transversalWeightedEnergy_def]

/-- The **diagonal size-weighted energy** `ℰ_diag(H, P)` of a vertex partition `P` of `H`, summing
`(∏ i, |A i| / |V|ʳ) · d_H(A)²` over all non-injective cell assignments `A : Fin r → P.parts`. -/
noncomputable def diagWeightedEnergy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ A : Fin r → P.parts with ¬Function.Injective A,
    (∏ i, (#(A i : Finset V) : ℝ)) / (Fintype.card V : ℝ) ^ r * (H.boxDensity (A ·) : ℝ) ^ 2

/-- Unfolding lemma for `UniformHypergraph.diagWeightedEnergy`. -/
theorem diagWeightedEnergy_def (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V)) :
    H.diagWeightedEnergy P = ∑ A : Fin r → P.parts with ¬Function.Injective A,
      (∏ i, (#(A i : Finset V) : ℝ)) / (Fintype.card V : ℝ) ^ r *
        (H.boxDensity (A ·) : ℝ) ^ 2 := by
  rfl

/-- The diagonal size-weighted box energy is nonnegative. -/
theorem diagWeightedEnergy_nonneg (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    0 ≤ H.diagWeightedEnergy P :=
  sum_nonneg fun _ _ ↦ by positivity

/-- On the empty `r`-uniform hypergraph, the diagonal size-weighted energy of any partition is
`0`. -/
@[simp, grind =]
theorem diagWeightedEnergy_empty (P : Finpartition (univ : Finset V)) :
    (empty r V).diagWeightedEnergy P = 0 := by
  simp [diagWeightedEnergy_def]

/-- **Orthogonal transversal–diagonal split of size-weighted box energy.** The size-weighted
partition energy `H.weightedEnergy P` equals the sum of its transversal and diagonal components. -/
theorem weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy
    (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V)) :
    H.weightedEnergy P = H.transversalWeightedEnergy P + H.diagWeightedEnergy P := by
  rw [weightedEnergy_def, transversalWeightedEnergy_def, diagWeightedEnergy_def,
    sum_filter_add_sum_filter_not]

/-- The transversal size-weighted box energy does not exceed `H.weightedEnergy P`. -/
theorem transversalWeightedEnergy_le_weightedEnergy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.transversalWeightedEnergy P ≤ H.weightedEnergy P := by
  rw [H.weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy P]
  linarith [H.diagWeightedEnergy_nonneg P]

/-- The diagonal size-weighted box energy does not exceed `H.weightedEnergy P`. -/
theorem diagWeightedEnergy_le_weightedEnergy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.diagWeightedEnergy P ≤ H.weightedEnergy P := by
  rw [H.weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy P]
  linarith [H.transversalWeightedEnergy_nonneg P]

/-- For `2 ≤ r`, the transversal size-weighted energy at the indiscrete partition `⊤` vanishes
because `⊤` has at most one part and therefore admits no injective `r`-tuple of parts. -/
@[simp]
theorem transversalWeightedEnergy_top (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.transversalWeightedEnergy ⊤ = 0 := by
  rw [transversalWeightedEnergy_def]
  refine sum_eq_zero fun A hA ↦ ?_
  have hinj : Function.Injective A := (mem_filter.mp hA).2
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hcell : A i₀ = A i₁ :=
    Subtype.ext (parts_top_subsingleton (univ : Finset V) (A i₀).property (A i₁).property)
  have h01 : i₀ = i₁ := hinj hcell
  simp [i₀, i₁] at h01

/-- For `2 ≤ r`, all size-weighted energy at the indiscrete partition `⊤` is diagonal. -/
theorem diagWeightedEnergy_top (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.diagWeightedEnergy ⊤ = H.weightedEnergy ⊤ := by
  rw [H.weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy ⊤,
    H.transversalWeightedEnergy_top hr, zero_add]

/-- At the singleton partition `⊥`, the diagonal size-weighted energy vanishes unconditionally for
every uniformity `r` because any repeated singleton cell forces a repeated coordinate in every box
tuple. -/
@[simp, grind =]
theorem diagWeightedEnergy_bot (H : UniformHypergraph r V) : H.diagWeightedEnergy ⊥ = 0 := by
  rw [diagWeightedEnergy_def]
  refine sum_eq_zero fun A hA ↦ ?_
  obtain ⟨i, j, hAij, hij⟩ := Function.not_injective_iff.mp (mem_filter.mp hA).2
  obtain ⟨v, -, hv⟩ := mem_bot_iff.mp (A i).property
  have hbox : H.boxEdges (A ·) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hxA : ∀ k, x k ∈ (A k : Finset V) := (mem_boxEdges.mp hx).1
    have hxi : x i = v := mem_singleton.mp (hv ▸ hxA i)
    have hxj : x j = v := mem_singleton.mp (hv ▸ hAij ▸ hxA j)
    exact hij (H.injective_of_mem_boxEdges hx (hxi.trans hxj.symm))
  simp [boxDensity_def, hbox]

/-- At the singleton partition `⊥`, all size-weighted energy is transversal. -/
theorem transversalWeightedEnergy_bot (H : UniformHypergraph r V) :
    H.transversalWeightedEnergy ⊥ = H.weightedEnergy ⊥ := by
  rw [H.weightedEnergy_eq_transversalWeightedEnergy_add_diagWeightedEnergy ⊥,
    H.diagWeightedEnergy_bot, add_zero]

/-- If every cell `C ∈ P.parts` has cardinality at most `m`, then the diagonal size-weighted box
energy is at most `(r.choose 2 : ℝ) * m / Fintype.card V`. -/
theorem diagWeightedEnergy_le_of_card_le (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) {m : ℕ} (hm : ∀ C ∈ P.parts, #C ≤ m) :
    H.diagWeightedEnergy P ≤ (r.choose 2 : ℝ) * m / Fintype.card V := by
  have hstep1 : H.diagWeightedEnergy P ≤
      (∑ A : Fin r → P.parts with ¬Function.Injective A, ∏ i, (#(A i : Finset V) : ℝ)) /
        (Fintype.card V : ℝ) ^ r := by
    rw [diagWeightedEnergy_def, sum_div]
    refine sum_le_sum fun A _ ↦ ?_
    have h0 : (0 : ℝ) ≤ H.boxDensity (A ·) := mod_cast H.boxDensity_nonneg _
    have h1 : (H.boxDensity (A ·) : ℝ) ≤ 1 := mod_cast H.boxDensity_le_one _
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)
  have hnat := P.sum_prod_card_of_not_injective_le_of_card_le (ι := Fin r) hm
  rw [Fintype.card_fin, card_univ] at hnat
  have hcast : (∑ A : Fin r → P.parts with ¬Function.Injective A, ∏ i, (#(A i : Finset V) : ℝ)) ≤
      (r.choose 2 : ℝ) * m * (Fintype.card V : ℝ) ^ (r - 1) := by
    exact_mod_cast hnat
  refine hstep1.trans ((div_le_div_of_nonneg_right hcast (by positivity)).trans ?_)
  rcases lt_or_ge r 2 with hr | hr
  · simp [Nat.choose_eq_zero_of_lt hr]
  · rcases eq_or_ne (Fintype.card V : ℝ) 0 with hn | hn
    · have hr0 : r ≠ 0 := by omega
      simp [hn, zero_pow hr0]
    · have hpow : (Fintype.card V : ℝ) ^ r =
          Fintype.card V * (Fintype.card V : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
      rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hn)]

end TransversalAndDiagEnergy

/-! ### Section 4: Extremal Partition Energies, Sandwich Bounds, and Popoviciu Gap Law -/

section ExtremalEnergies

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- At the indiscrete partition `⊤`, the size-weighted box energy equals the squared ordered edge
fraction `(H.orderedEdgeFraction : ℝ) ^ 2`. -/
@[simp, grind =]
theorem weightedEnergy_top (H : UniformHypergraph r V) :
    H.weightedEnergy ⊤ = (H.orderedEdgeFraction : ℝ) ^ 2 := by
  have hpart : ∀ x : Fin r → V,
      (⊤ : Finpartition (univ : Finset V)).part ∘ x = fun _ ↦ univ :=
    fun x ↦ funext fun i ↦ part_top (mem_univ (x i))
  rw [weightedEnergy_eq_sum_part]
  simp_rw [hpart, ← orderedEdgeFraction_def]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rcases eq_or_ne (Fintype.card V) 0 with hV | hV
    · rw [H.orderedEdgeFraction_eq_zero_of_card_lt (hV ▸ Nat.pos_of_ne_zero hr)]
      simp [hV, zero_pow hr]
    · exact mul_div_cancel_left₀ _ (pow_ne_zero r (Nat.cast_ne_zero.mpr hV))

/-- At the singleton partition `⊥`, the size-weighted box energy equals the ordered edge fraction
`(H.orderedEdgeFraction : ℝ)`. -/
@[simp, grind =]
theorem weightedEnergy_bot (H : UniformHypergraph r V) :
    H.weightedEnergy ⊥ = (H.orderedEdgeFraction : ℝ) := by
  have hpart : ∀ x : Fin r → V,
      (⊥ : Finpartition (univ : Finset V)).part ∘ x = fun i ↦ {x i} :=
    fun x ↦ funext fun i ↦ part_bot (mem_univ (x i))
  have hsum : (∑ x : Fin r → V, (H.boxDensity (fun i ↦ {x i}) : ℝ) ^ 2) =
      #(H.boxEdges fun _ ↦ univ) := by
    have hterm : ∀ x : Fin r → V,
        (H.boxDensity (fun i ↦ {x i}) : ℝ) ^ 2 = if univ.image x ∈ H.edges then 1 else 0 := by
      intro x
      rw [H.boxDensity_singleton x]
      split_ifs <;> simp
    have hfilter : ({x : Fin r → V | univ.image x ∈ H.edges} : Finset (Fin r → V)) =
        H.boxEdges fun _ ↦ univ := by
      ext x
      simp
    simp_rw [hterm]
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one]
  rw [weightedEnergy_eq_sum_part]
  simp_rw [hpart]
  rw [hsum, orderedEdgeFraction_def, boxDensity_def]
  simp

/-- **Lower sandwich bound on box energy.** Every vertex partition `P` satisfies
`(H.orderedEdgeFraction : ℝ) ^ 2 ≤ H.weightedEnergy P`. -/
theorem orderedEdgeFraction_sq_le_weightedEnergy (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    (H.orderedEdgeFraction : ℝ) ^ 2 ≤ H.weightedEnergy P := by
  rw [← H.weightedEnergy_top]
  exact H.weightedEnergy_mono_of_refines le_top

/-- **Upper sandwich bound on box energy.** Every vertex partition `P` satisfies
`H.weightedEnergy P ≤ (H.orderedEdgeFraction : ℝ)`. -/
theorem weightedEnergy_le_orderedEdgeFraction (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) :
    H.weightedEnergy P ≤ (H.orderedEdgeFraction : ℝ) := by
  rw [← H.weightedEnergy_bot]
  exact H.weightedEnergy_mono_of_refines bot_le

/-- The total box-energy range between `⊥` and `⊤` equals
`(H.orderedEdgeFraction : ℝ) * (1 - H.orderedEdgeFraction)`. -/
theorem weightedEnergy_bot_sub_weightedEnergy_top (H : UniformHypergraph r V) :
    H.weightedEnergy ⊥ - H.weightedEnergy ⊤ =
      (H.orderedEdgeFraction : ℝ) * (1 - H.orderedEdgeFraction) := by
  rw [H.weightedEnergy_bot, H.weightedEnergy_top]
  ring

/-- **Popoviciu quarter-gap bound between `⊥` and `⊤`.** For every `r`-uniform hypergraph `H`,
`H.weightedEnergy ⊥ - H.weightedEnergy ⊤ ≤ 1 / 4`. -/
theorem weightedEnergy_bot_sub_weightedEnergy_top_le_quarter (H : UniformHypergraph r V) :
    H.weightedEnergy ⊥ - H.weightedEnergy ⊤ ≤ 1 / 4 := by
  rw [H.weightedEnergy_bot_sub_weightedEnergy_top]
  linarith [sq_nonneg ((H.orderedEdgeFraction : ℝ) - 1 / 2)]

/-- **Global Popoviciu quarter-gap bound.** For any two vertex partitions `P` and `Q` of `V`,
`H.weightedEnergy Q - H.weightedEnergy P ≤ 1 / 4`. -/
theorem weightedEnergy_sub_le_quarter (H : UniformHypergraph r V)
    (P Q : Finpartition (univ : Finset V)) :
    H.weightedEnergy Q - H.weightedEnergy P ≤ 1 / 4 := by
  have hQ : H.weightedEnergy Q ≤ H.weightedEnergy ⊥ := H.weightedEnergy_mono_of_refines bot_le
  have hP : H.weightedEnergy ⊤ ≤ H.weightedEnergy P := H.weightedEnergy_mono_of_refines le_top
  linarith [H.weightedEnergy_bot_sub_weightedEnergy_top_le_quarter]

/-- Every `r`-uniform hypergraph `H` with `2 ≤ r` and at least one hyperedge has strictly larger
energy at `⊥` than at `⊤`. -/
theorem weightedEnergy_top_lt_weightedEnergy_bot_of_nonempty {H : UniformHypergraph r V}
    (hr : 2 ≤ r) (hne : H.edges.Nonempty) :
    H.weightedEnergy ⊤ < H.weightedEnergy ⊥ := by
  have hpos : (0 : ℝ) < H.orderedEdgeFraction := mod_cast H.orderedEdgeFraction_pos_iff.mpr hne
  have hlt1 : (H.orderedEdgeFraction : ℝ) < 1 := mod_cast H.orderedEdgeFraction_lt_one_of_two_le hr
  have hgap : 0 < H.weightedEnergy ⊥ - H.weightedEnergy ⊤ := by
    rw [H.weightedEnergy_bot_sub_weightedEnergy_top]
    exact mul_pos hpos (sub_pos.mpr hlt1)
  linarith

end ExtremalEnergies

/-! ### Section 5: Concrete `Fin 3` Evaluations and `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- The complete `3`-uniform hypergraph on `Fin 3` has ordered edge fraction `2 / 9` (`6` ordered
triples out of `27`). -/
theorem orderedEdgeFraction_complete_fin3 :
    (complete 3 (Fin 3)).orderedEdgeFraction = 2 / 9 := by
  rw [(complete 3 (Fin 3)).orderedEdgeFraction_eq_div, card_edges_complete]
  norm_num [Nat.factorial]

/-- At the indiscrete partition `⊤`, `complete 3 (Fin 3)` has size-weighted box energy `4 / 81`. -/
theorem weightedEnergy_top_complete_fin3 :
    (complete 3 (Fin 3)).weightedEnergy ⊤ = 4 / 81 := by
  rw [weightedEnergy_top, orderedEdgeFraction_complete_fin3]
  norm_num

/-- At the singleton partition `⊥`, `complete 3 (Fin 3)` has size-weighted box energy `2 / 9`. -/
theorem weightedEnergy_bot_complete_fin3 :
    (complete 3 (Fin 3)).weightedEnergy ⊥ = 2 / 9 := by
  rw [weightedEnergy_bot, orderedEdgeFraction_complete_fin3]
  norm_num

/-- On `Fin 3`, the complete `3`-uniform hypergraph has strictly smaller box energy at `⊤` than at
`⊥`. -/
theorem weightedEnergy_top_lt_weightedEnergy_bot_complete_fin3 :
    (complete 3 (Fin 3)).weightedEnergy ⊤ < (complete 3 (Fin 3)).weightedEnergy ⊥ := by
  rw [weightedEnergy_top_complete_fin3, weightedEnergy_bot_complete_fin3]
  norm_num

section Nontrivial

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- On any finite nontrivial vertex type `V`, the complement of the empty `2`-uniform hypergraph is
distinct from `empty 2 V`. -/
theorem compl_empty_ne_empty_two : (empty 2 V).compl ≠ empty 2 V := by
  rw [compl_empty]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  intro h
  have hmem : ({u, v} : Finset V) ∈ (complete 2 V).edges := by
    rw [mem_edges_complete, card_pair huv]
  rw [h, edges_empty] at hmem
  exact notMem_empty _ hmem

/-- On any finite nontrivial vertex type `V`, `complete 2 V` has ordered edge fraction strictly
between `0` and `1`. -/
theorem orderedEdgeFraction_complete_two_mem_Ioo :
    (complete 2 V).orderedEdgeFraction ∈ Set.Ioo 0 1 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨orderedEdgeFraction_pos_iff.mpr ⟨{u, v}, mem_edges_complete.mpr (card_pair huv)⟩,
    (complete 2 V).orderedEdgeFraction_lt_one_of_two_le (by decide)⟩

/-- On any finite nontrivial vertex type `V`, `complete 2 V` has strictly smaller box energy at `⊤`
than at `⊥`. -/
theorem weightedEnergy_top_lt_weightedEnergy_bot_complete_two :
    (complete 2 V).weightedEnergy ⊤ < (complete 2 V).weightedEnergy ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact weightedEnergy_top_lt_weightedEnergy_bot_of_nonempty (by decide)
    ⟨{u, v}, mem_edges_complete.mpr (card_pair huv)⟩

/-- On any finite nontrivial vertex type `V`, `complete 2 V` has strictly positive transversal
size-weighted energy at `⊥`. -/
theorem transversalWeightedEnergy_bot_complete_two_pos :
    0 < (complete 2 V).transversalWeightedEnergy ⊥ := by
  rw [transversalWeightedEnergy_bot, weightedEnergy_bot]
  exact_mod_cast (orderedEdgeFraction_complete_two_mem_Ioo (V := V)).1

/-- On any finite nontrivial vertex type `V`, `complete 2 V` has strictly positive diagonal
size-weighted energy at `⊤`. -/
theorem diagWeightedEnergy_top_complete_two_pos :
    0 < (complete 2 V).diagWeightedEnergy ⊤ := by
  rw [diagWeightedEnergy_top _ (by decide), weightedEnergy_top]
  have hpos : (0 : ℝ) < (complete 2 V).orderedEdgeFraction :=
    mod_cast (orderedEdgeFraction_complete_two_mem_Ioo (V := V)).1
  positivity

end Nontrivial

end Witnesses

end TauCeti.UniformHypergraph
