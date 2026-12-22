module

public import PaperLib.Combinatorics.GraphFactor.Multigraph

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Petersen's 2-Factor Decomposition Theorem for Regular Multigraphs

This module develops the projection, restriction degree, and witness API for multigraph
$2$-factors (`Graph.IsTwoFactor`) and $2$-factorizations (`Graph.IsTwoFactorization`, defined in
`PaperLib.Combinatorics.GraphFactor.Multigraph`) and derives Petersen's 1891 $2$-factor
decomposition theorem (`Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`) directly
from `Graph.isKFactorable_two_of_degree_eq_two_mul` and
`Graph.isKFactorable_two_iff_exists_isTwoFactorization`: every finite loopless $(2d)$-regular
multigraph decomposes into $d$ edge-disjoint $2$-factors.

## Main declarations

- Projection lemmas for `Graph.IsTwoFactor`: `Graph.IsTwoFactor.isSpanningSubgraph`,
  `Graph.IsTwoFactor.le`, `Graph.IsTwoFactor.vertexSet_eq`, `Graph.IsTwoFactor.edgeSet_subset`,
  `Graph.IsTwoFactor.isRegularOfDegree`, `Graph.IsTwoFactor.loopless`.
- Projection and restriction degree API for `Graph.IsTwoFactorization`:
  `Graph.IsTwoFactorization.isTwoFactor`, `Graph.IsTwoFactorization.pairwise_disjoint_edgeSet`,
  `Graph.IsTwoFactorization.iUnion_edgeSet`, `Graph.IsTwoFactorization.edgeSet_subset`,
  `Graph.IsTwoFactorization.exists_mem_edgeSet`,
  `Graph.IsTwoFactorization.edgeSet_restrict_biUnion`,
  `Graph.IsTwoFactorization.isRegularOfDegree_restrict_biUnion`,
  `Graph.isRegularOfDegree_two_mul_of_isTwoFactorization`.
- `Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`: Petersen's 1891 theorem for
  finite loopless $(2d)$-regular multigraphs.
- Base-case and sharpness witnesses: `Graph.exists_isTwoFactorization_zero`,
  `Graph.exists_isTwoFactorization_banana_two_edges`,
  `Graph.exists_isTwoFactorization_banana_four_edges`,
  `Graph.exists_isTwoFactorization_ofSimpleGraph_top_fin_three`, and
  `Graph.not_exists_isTwoFactorization_ofSimpleGraph_top_fin_four`.

## References

* Qingcheng Zeng, Yumei Xue, Cheng Zeng, Dehui Wang, *Secure Domination in Odd-order Sierpinski
  Graphs*, arXiv:2610.28222 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

universe u v

namespace Graph

section TwoFactor

variable {α : Type u} {β : Type v}

/-- A `2`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsTwoFactor.isSpanningSubgraph {G H : Graph α β} (h : G.IsTwoFactor H) : H ≤s G :=
  (isTwoFactor_iff.mp h).1

/-- A `2`-factor of `G` is a subgraph of `G`. -/
theorem IsTwoFactor.le {G H : Graph α β} (h : G.IsTwoFactor H) : H ≤ G :=
  h.isSpanningSubgraph.le

/-- A `2`-factor of `G` has the same actual vertex set as `G`. -/
theorem IsTwoFactor.vertexSet_eq {G H : Graph α β} (h : G.IsTwoFactor H) : V(H) = V(G) :=
  h.isSpanningSubgraph.vertexSet_eq

/-- Every actual edge of a `2`-factor of `G` is an actual edge of `G`. -/
theorem IsTwoFactor.edgeSet_subset {G H : Graph α β} (h : G.IsTwoFactor H) : E(H) ⊆ E(G) :=
  h.le.edgeSet_mono

/-- Every `2`-factor is `2`-regular. -/
theorem IsTwoFactor.isRegularOfDegree {G H : Graph α β} (h : G.IsTwoFactor H) :
    H.IsRegularOfDegree 2 :=
  (isTwoFactor_iff.mp h).2

/-- Every `2`-factor of a loopless multigraph is loopless. -/
theorem IsTwoFactor.loopless {G H : Graph α β} [G.Loopless] (h : G.IsTwoFactor H) :
    H.Loopless :=
  Loopless.anti h.le

end TwoFactor

section TwoFactorization

variable {α : Type u} {β : Type v}

/-- Each component `F i` in a `2`-factorization is a `2`-factor of `G`. -/
theorem IsTwoFactorization.isTwoFactor {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) (i : ι) : G.IsTwoFactor (F i) :=
  (isTwoFactorization_iff.mp hF).1 i

/-- Distinct factors in a `2`-factorization have disjoint actual edge sets. -/
theorem IsTwoFactorization.pairwise_disjoint_edgeSet {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) :
    Pairwise (Disjoint on (fun i ↦ E(F i))) :=
  (isTwoFactorization_iff.mp hF).2.1

/-- The union of the edge sets of a `2`-factorization equals `E(G)`. -/
theorem IsTwoFactorization.iUnion_edgeSet {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) : ⋃ i, E(F i) = E(G) :=
  (isTwoFactorization_iff.mp hF).2.2

/-- Every factor's actual edge set is contained in `E(G)`. -/
theorem IsTwoFactorization.edgeSet_subset {G : Graph α β} {ι : Type*} {F : ι → Graph α β}
    (hF : G.IsTwoFactorization F) (i : ι) : E(F i) ⊆ E(G) :=
  (hF.isTwoFactor i).edgeSet_subset

/-- Every actual edge of `G` belongs to some factor in a `2`-factorization. -/
theorem IsTwoFactorization.exists_mem_edgeSet {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) {e : β} (he : e ∈ E(G)) :
    ∃ i : ι, e ∈ E(F i) :=
  Set.mem_iUnion.mp (by rw [hF.iUnion_edgeSet]; exact he)

/-- The edge set of `G` restricted to a finite subfamily `s` of a `2`-factorization is precisely
the union of those factors' edge sets. -/
theorem IsTwoFactorization.edgeSet_restrict_biUnion {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) (s : Finset ι) :
    E(G.restrict (⋃ i ∈ s, E(F i))) = ⋃ i ∈ s, E(F i) := by
  rw [edgeSet_restrict, Set.inter_eq_right]
  exact Set.iUnion₂_subset fun i _ ↦ hF.edgeSet_subset i

/-- Restricting `G` to `s.card` factors of a `2`-factorization produces a `(2 * s.card)`-regular
multigraph. -/
theorem IsTwoFactorization.isRegularOfDegree_restrict_biUnion {G : Graph α β} {ι : Type*}
    {F : ι → Graph α β} (hF : G.IsTwoFactorization F) (s : Finset ι) :
    (G.restrict (⋃ i ∈ s, E(F i))).IsRegularOfDegree (2 * s.card) := by
  rw [isRegularOfDegree_def]
  intro x hx
  change x ∈ V(G) at hx
  have hset : (G.restrict (⋃ i ∈ s, E(F i))).incidenceSet x =
      ⋃ i ∈ s, (F i).incidenceSet x := by
    ext e
    simp only [mem_incidenceSet, restrict_inc, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hex, i, his, hei⟩ ↦
        ⟨i, his, ((hF.isTwoFactor i).le.inc_congr hei).2 hex⟩,
      fun ⟨i, his, hex⟩ ↦ ⟨hex.mono (hF.isTwoFactor i).le, i, his, hex.edge_mem⟩⟩
  rw [hset]
  clear hset
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha := isRegularOfDegree_def.mp (hF.isTwoFactor a).isRegularOfDegree
      x ((hF.isTwoFactor a).vertexSet_eq ▸ hx)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem has, Set.encard_union_eq,
      ih, ha]
    · rw [← Nat.cast_add]
      congr 1
      omega
    · rw [Set.disjoint_iUnion₂_right]
      intro i his
      refine (hF.pairwise_disjoint_edgeSet (ne_of_mem_of_not_mem his has).symm).mono ?_ ?_
      · exact (F a).incidenceSet_subset_edgeSet x
      · exact (F i).incidenceSet_subset_edgeSet x

/-- A multigraph admitting a `2`-factorization indexed by a finite type `ι` is
`(2 * Fintype.card ι)`-regular. -/
theorem isRegularOfDegree_two_mul_of_isTwoFactorization {G : Graph α β} {ι : Type*}
    [Fintype ι] {F : ι → Graph α β} (hF : G.IsTwoFactorization F) :
    G.IsRegularOfDegree (2 * Fintype.card ι) := by
  have hreg := hF.isRegularOfDegree_restrict_biUnion Finset.univ
  have hres : G.restrict (⋃ i ∈ (Finset.univ : Finset ι), E(F i)) = G := by
    simp only [Finset.mem_univ, Set.iUnion_true, hF.iUnion_edgeSet, restrict_self]
  rw [hres, Finset.card_univ] at hreg
  exact hreg

end TwoFactorization

section Petersen

variable {α : Type u} {β : Type v}

/-- **Petersen's 2-factor decomposition theorem (1891).** Every finite loopless
`(2 * d)`-regular multigraph admits a `2`-factorization into `d` edge-disjoint `2`-factors. -/
theorem exists_isTwoFactorization_of_isRegularOfDegree_two_mul {G : Graph α β} {d : ℕ}
    [Finite V(G)] (hloop : G.Loopless) (hd : G.IsRegularOfDegree (2 * d)) :
    ∃ F : Fin d → Graph α β, G.IsTwoFactorization F := by
  have hV : V(G).Finite := Set.finite_coe_iff.mp inferInstance
  have hinc : ∀ x ∈ V(G), (G.incidenceSet x).Finite :=
    fun x hx ↦ Set.finite_of_encard_eq_coe (isRegularOfDegree_def.mp hd x hx)
  have hE : E(G) = ⋃ x ∈ V(G), G.incidenceSet x := by
    ext e
    simp only [Set.mem_iUnion, mem_incidenceSet, exists_prop]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, hex⟩ ↦ hex.edge_mem⟩
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem, hxy.inc_left⟩
  have : Finite E(G) := (hE ▸ hV.biUnion hinc).to_subtype
  rw [← isKFactorable_two_iff_exists_isTwoFactorization]
  refine isKFactorable_two_of_degree_eq_two_mul fun v ↦ ?_
  rw [G.degree_eq_incidenceCount, hd.incidenceCount_eq v.property]

end Petersen

section Witnesses

variable {α : Type u} {β : Type v}

/-- Base case `d = 0`: every `0`-regular multigraph admits the empty `2`-factorization. -/
theorem exists_isTwoFactorization_zero (G : Graph α β) (h0 : G.IsRegularOfDegree 0) :
    ∃ F : Fin 0 → Graph α β, G.IsTwoFactorization F := by
  refine ⟨Fin.elim0, isTwoFactorization_iff.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩⟩
  rw [Set.iUnion_of_empty, eq_comm, Set.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have hinc : G.incidenceSet x = ∅ :=
    Set.encard_eq_zero.mp (isRegularOfDegree_def.mp h0 x hxy.left_mem)
  exact (Set.eq_empty_iff_forall_notMem.mp hinc e) hxy.inc_left

/-- Concrete parallel-edge multigraph witness: the `2`-edge dipole on `Fin 2` admits a
`2`-factorization into `1` factor. -/
theorem exists_isTwoFactorization_banana_two_edges :
    ∃ F : Fin 1 → Graph (Fin 2) ℕ,
      (Graph.banana (0 : Fin 2) 1 {0, 1}).IsTwoFactorization F := by
  have hloop : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set ℕ)).Loopless :=
    ⟨fun e x hx ↦ by simp at hx⟩
  have hreg : (Graph.banana (0 : Fin 2) 1 ({0, 1} : Set ℕ)).IsRegularOfDegree (2 * 1) := by
    rw [isRegularOfDegree_def]
    intro x hx
    simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [incidenceSet_banana_left, Set.encard_pair (by decide)]
      rfl
    · rw [banana_comm, incidenceSet_banana_left, Set.encard_pair (by decide)]
      rfl
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul hloop hreg

/-- Concrete `4`-regular parallel-edge multigraph witness: the `4`-edge dipole on `Fin 2`
decomposes into `2` edge-disjoint `2`-factors. -/
theorem exists_isTwoFactorization_banana_four_edges :
    ∃ F : Fin 2 → Graph (Fin 2) ℕ,
      (Graph.banana (0 : Fin 2) 1 {0, 1, 2, 3}).IsTwoFactorization F := by
  have hloop : (Graph.banana (0 : Fin 2) 1 ({0, 1, 2, 3} : Set ℕ)).Loopless :=
    ⟨fun e x hx ↦ by simp at hx⟩
  have hcard : ({0, 1, 2, 3} : Set ℕ).encard = 4 := by
    have hs : ({0, 1, 2, 3} : Set ℕ) = (({0, 1, 2, 3} : Finset ℕ) : Set ℕ) := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [hs, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hreg : (Graph.banana (0 : Fin 2) 1 ({0, 1, 2, 3} : Set ℕ)).IsRegularOfDegree (2 * 2) := by
    rw [isRegularOfDegree_def]
    intro x hx
    simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [incidenceSet_banana_left, hcard]
      rfl
    · rw [banana_comm, incidenceSet_banana_left, hcard]
      rfl
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul hloop hreg

/-- Concrete simple-graph witness: the triangle `K₃` admits a `2`-factorization into `1`
factor. -/
theorem exists_isTwoFactorization_ofSimpleGraph_top_fin_three :
    ∃ F : Fin 1 → Graph (Fin 3) (Sym2 (Fin 3)),
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsTwoFactorization F := by
  have hreg : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsRegularOfDegree (2 * 1) := by
    rw [isRegularOfDegree_ofSimpleGraph_iff]
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
  exact exists_isTwoFactorization_of_isRegularOfDegree_two_mul inferInstance hreg

/-- Sharpness witness: the odd-regular complete graph `K₄` admits no `2`-factorization. -/
theorem not_exists_isTwoFactorization_ofSimpleGraph_top_fin_four :
    ¬ ∃ (d : ℕ) (F : Fin d → Graph (Fin 4) (Sym2 (Fin 4))),
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsTwoFactorization F := by
  rintro ⟨d, F, hF⟩
  have h2d := isRegularOfDegree_two_mul_of_isTwoFactorization hF
  rw [Fintype.card_fin] at h2d
  have h3 : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsRegularOfDegree 3 := by
    rw [isRegularOfDegree_ofSimpleGraph_iff]
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
  have h0 : (0 : Fin 4) ∈ V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) := Set.mem_univ _
  have hc : ((2 * d : ℕ) : ℕ∞) = (3 : ℕ∞) :=
    (isRegularOfDegree_def.mp h2d 0 h0).symm.trans (isRegularOfDegree_def.mp h3 0 h0)
  have hd : 2 * d = 3 := Nat.cast_injective hc
  omega

end Witnesses

end Graph
