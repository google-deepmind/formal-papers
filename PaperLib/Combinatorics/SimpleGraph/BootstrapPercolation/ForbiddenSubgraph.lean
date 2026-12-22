module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.NeighborClosure
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Neighbor Bootstrap Percolation: Forbidden Subgraphs and Graph Evaluations

This file develops the $r$-forbidden subgraph criterion for $r$-neighbor bootstrap percolation on
simple graphs, low-degree forced vertices, exact $r$-percolation numbers on edgeless, complete,
path, and cycle graphs, and concrete non-degenerate positive and negative witnesses on
`pathGraph 4` and `completeGraph (Fin 4)`.

## Main definitions

- `PaperLib.SimpleGraph.IsForbiddenSubgraph`: predicate asserting that a subgraph `H` of `G` has
  nonempty vertex set and every vertex of `H` has strictly fewer than `r` neighbors outside
  `H.verts`.

## Main results

- `PaperLib.SimpleGraph.IsForbiddenSubgraph.percolationClosure_disjoint`: if `H` is $r$-forbidden
  in `G` and `A` is disjoint from `H.verts`, then `percolationClosure G r A` remains disjoint from
  `H.verts`.
- `PaperLib.SimpleGraph.IsForbiddenSubgraph.inter_nonempty_of_isPercolatingSet`,
  `PaperLib.SimpleGraph.IsForbiddenSubgraph.one_le_ncard_inter_of_isPercolatingSet`,
  `PaperLib.SimpleGraph.IsForbiddenSubgraph.one_le_card_inter_of_isPercolatingSet`: every
  $r$-percolating set intersects every $r$-forbidden subgraph.
- `PaperLib.SimpleGraph.mem_of_encard_neighborSet_lt_of_isPercolatingSet`,
  `PaperLib.SimpleGraph.mem_of_degree_lt_of_isPercolatingSet`: any vertex of degree strictly less
  than `r` belongs to every $r$-percolating set.
- `PaperLib.SimpleGraph.percolationNumber_bot`, `PaperLib.SimpleGraph.percolationNumber_top`,
  `PaperLib.SimpleGraph.percolationNumber_pathGraph_of_three_le`,
  `PaperLib.SimpleGraph.percolationNumber_cycleGraph_of_three_le`: exact $r$-percolation numbers
  for edgeless, complete, path, and cycle graphs.

## References

- R. Morris, *Minimal percolating sets in bootstrap percolation*,
  Electron. J. Combin. **16** (2009), #R2. DOI: `10.37236/91`.
- E. Riedl, *Largest minimal percolating sets in hypercubes under 2-bootstrap percolation*,
  Electron. J. Combin. **17** (2010), #R80. DOI: `10.37236/352`.
- J. Chalupa, P. L. Leath, and G. R. Reich, *Bootstrap percolation on a Bethe lattice*,
  J. Phys. C: Solid State Phys. **12** (1979), L31–L35. DOI: `10.1088/0022-3719/12/1/008`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
  DOI: `10.1007/978-1-84628-970-5`.
* Jaka Hedžet, Michael A. Henning, *$3$-Neighbor bootstrap percolation on grids*,
  arXiv:2307.14033 (2023) (source licensed under CC BY 4.0).

## Tags

graph theory, bootstrap percolation, forbidden subgraph, percolation number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Low-Degree Forcing and $r$-Forbidden Subgraphs -/

section ForbiddenSubgraph

variable {V : Type*}

/-- A subgraph `H` of `G` is an **$r$-forbidden subgraph** of `G` if `H.verts` is nonempty and
every vertex `v ∈ H.verts` has strictly fewer than `r` neighbors outside `H.verts`. -/
def IsForbiddenSubgraph (G : SimpleGraph V) (r : ℕ) (H : G.Subgraph) : Prop :=
  H.verts.Nonempty ∧ ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).encard < r

lemma isForbiddenSubgraph_def (G : SimpleGraph V) (r : ℕ) (H : G.Subgraph) :
    IsForbiddenSubgraph G r H =
      (H.verts.Nonempty ∧ ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).encard < r) := by rfl

@[grind =]
lemma isForbiddenSubgraph_iff (G : SimpleGraph V) (r : ℕ) (H : G.Subgraph) :
    IsForbiddenSubgraph G r H ↔
      H.verts.Nonempty ∧ ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).encard < r := Iff.rfl

/-- In a locally finite graph, a subgraph `H` is $r$-forbidden iff `H.verts` is nonempty and
every `v ∈ H.verts` has `(G.neighborSet v \ H.verts).ncard < r`. -/
lemma isForbiddenSubgraph_iff_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    {H : G.Subgraph} :
    IsForbiddenSubgraph G r H ↔
      H.verts.Nonempty ∧ ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).ncard < r := by
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  have hfin : (G.neighborSet v \ H.verts).Finite := (Set.toFinite (G.neighborSet v)).subset
    Set.sdiff_subset
  rw [← hfin.cast_ncard_eq, Nat.cast_lt]

/-- Locally finite criterion for `PaperLib.SimpleGraph.IsForbiddenSubgraph` using `Set.ncard`. -/
lemma isForbiddenSubgraph_of_locallyFinite {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    {H : G.Subgraph} (hne : H.verts.Nonempty)
    (hdeg : ∀ v ∈ H.verts, (G.neighborSet v \ H.verts).ncard < r) :
    IsForbiddenSubgraph G r H :=
  isForbiddenSubgraph_iff_of_locallyFinite.mpr ⟨hne, hdeg⟩

/-- Locally finite criterion for `PaperLib.SimpleGraph.IsForbiddenSubgraph` comparing vertex degree
against the threshold plus internal neighbors. -/
lemma isForbiddenSubgraph_of_degree_lt_add {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    {H : G.Subgraph} (hne : H.verts.Nonempty)
    (hdeg : ∀ v ∈ H.verts, G.degree v < r + (G.neighborSet v ∩ H.verts).ncard) :
    IsForbiddenSubgraph G r H := by
  refine isForbiddenSubgraph_of_locallyFinite hne fun v hv ↦ ?_
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet v) H.verts
    (Set.toFinite _)
  rw [ncard_neighborSet] at hsum
  have hlt := hdeg v hv
  omega

/-- **Forbidden Subgraph Theorem (closure form)**: if `H` is an $r$-forbidden subgraph of `G` and
`A` is disjoint from `H.verts`, then `percolationClosure G r A` remains disjoint from
`H.verts`. -/
theorem IsForbiddenSubgraph.percolationClosure_disjoint {G : SimpleGraph V} {r : ℕ}
    {H : G.Subgraph} (hH : IsForbiddenSubgraph G r H) {A : Set V} (hdisj : Disjoint A H.verts) :
    Disjoint (percolationClosure G r A) H.verts := by
  have hiter : ∀ t : ℕ, Disjoint ((percolationStep G r)^[t] A) H.verts := by
    intro t; induction t with
    | zero => exact hdisj
    | succ t ih =>
      refine Set.disjoint_left.mpr fun v hv hvH ↦ ?_
      rw [Function.iterate_succ_apply', mem_percolationStep] at hv
      rcases hv with hvt | hr
      · exact Set.disjoint_left.mp ih hvt hvH
      · have hsub : G.neighborSet v ∩ (percolationStep G r)^[t] A ⊆ G.neighborSet v \ H.verts :=
          fun w ⟨hwN, hwt⟩ ↦ ⟨hwN, Set.disjoint_left.mp ih hwt⟩
        exact not_lt_of_ge (hr.trans (Set.encard_le_encard hsub)) (hH.2 v hvH)
  exact Set.disjoint_left.mpr fun v hv hvH ↦
    let ⟨t, ht⟩ := (mem_percolationClosure G r A v).mp hv
    Set.disjoint_left.mp (hiter t) ht hvH

/-- Every $r$-percolating set of `G` must intersect the vertex set of every $r$-forbidden
subgraph of `G`. -/
theorem IsForbiddenSubgraph.inter_nonempty_of_isPercolatingSet {G : SimpleGraph V} {r : ℕ}
    {H : G.Subgraph} (hH : IsForbiddenSubgraph G r H) {A : Set V}
    (hA : IsPercolatingSet G r A) : (A ∩ H.verts).Nonempty := by
  rw [← Set.not_disjoint_iff_nonempty_inter]
  intro hdisj
  have hcl := hH.percolationClosure_disjoint hdisj
  rw [(isPercolatingSet_iff G r A).mp hA] at hcl
  exact hH.1.elim fun v hv ↦ Set.disjoint_left.mp hcl (Set.mem_univ v) hv

/-- On a finite graph, every $r$-percolating set contains at least one vertex of every
$r$-forbidden subgraph. -/
theorem IsForbiddenSubgraph.one_le_ncard_inter_of_isPercolatingSet [Finite V]
    {G : SimpleGraph V} {r : ℕ} {H : G.Subgraph} (hH : IsForbiddenSubgraph G r H)
    {A : Set V} (hA : IsPercolatingSet G r A) : 1 ≤ (A ∩ H.verts).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (hH.inter_nonempty_of_isPercolatingSet hA)

/-- Finset version of `IsForbiddenSubgraph.one_le_ncard_inter_of_isPercolatingSet`. -/
theorem IsForbiddenSubgraph.one_le_card_inter_of_isPercolatingSet [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {H : G.Subgraph} (hH : IsForbiddenSubgraph G r H)
    {F : Finset V} (hF : (F : Set V) = H.verts) {S : Finset V}
    (hS : IsPercolatingSet G r (S : Set V)) : 1 ≤ (S ∩ F).card := by
  obtain ⟨v, hvS, hvH⟩ := hH.inter_nonempty_of_isPercolatingSet hS
  rw [← hF, Finset.mem_coe] at hvH
  exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS, hvH⟩⟩

lemma isForbiddenSubgraph_singletonSubgraph_iff (G : SimpleGraph V) (r : ℕ) (v : V) :
    IsForbiddenSubgraph G r (G.singletonSubgraph v) ↔ (G.neighborSet v).encard < r := by
  simp only [isForbiddenSubgraph_iff, singletonSubgraph_verts, Set.singleton_nonempty, true_and,
    Set.mem_singleton_iff, forall_eq]
  rw [Set.sdiff_singleton_eq_self (G.notMem_neighborSet_self)]

/-- **Low-Degree Forced Vertices**: any vertex `v` with `(G.neighborSet v).encard < r` must belong
to every $r$-percolating set of `G`. -/
theorem mem_of_encard_neighborSet_lt_of_isPercolatingSet {G : SimpleGraph V} {r : ℕ} {A : Set V}
    {v : V} (hdeg : (G.neighborSet v).encard < r) (hA : IsPercolatingSet G r A) : v ∈ A := by
  have hH : IsForbiddenSubgraph G r (G.singletonSubgraph v) :=
    (isForbiddenSubgraph_singletonSubgraph_iff G r v).mpr hdeg
  obtain ⟨w, hwA, hwH⟩ := hH.inter_nonempty_of_isPercolatingSet hA
  rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hwH
  exact hwH ▸ hwA

/-- Locally finite form of `PaperLib.SimpleGraph.mem_of_encard_neighborSet_lt_of_isPercolatingSet`:
any vertex with `G.degree v < r` belongs to every $r$-percolating set of `G`. -/
theorem mem_of_degree_lt_of_isPercolatingSet {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    {A : Set V} {v : V} (hdeg : G.degree v < r) (hA : IsPercolatingSet G r A) : v ∈ A :=
  mem_of_encard_neighborSet_lt_of_isPercolatingSet
    (by rw [G.encard_neighborSet v, Nat.cast_lt]; exact hdeg) hA

end ForbiddenSubgraph

/-! ### 2. Standard Graph Evaluations -/

section Evaluations

variable {V : Type*}

/-- For every finite vertex type `V` and `r > 0`, the edgeless graph `(⊥ : SimpleGraph V)` has
$r$-percolation number `Fintype.card V`. -/
theorem percolationNumber_bot [Fintype V] {r : ℕ} (hr : 0 < r) :
    percolationNumber (⊥ : SimpleGraph V) r = Fintype.card V := by
  refine le_antisymm (percolationNumber_le_card (⊥ : SimpleGraph V) r) ?_
  refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
  have huniv : A = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    mem_of_encard_neighborSet_lt_of_isPercolatingSet
      (by simpa using (by exact_mod_cast hr : (0 : ℕ∞) < r)) hA
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- For every finite vertex type `V` and threshold `r : ℕ`, the complete graph `(⊤ : SimpleGraph V)`
has $r$-percolation number `min r (Fintype.card V)`. -/
theorem percolationNumber_top [Fintype V] (r : ℕ) :
    percolationNumber (⊤ : SimpleGraph V) r = min r (Fintype.card V) := by
  refine le_antisymm ?_ (min_le_percolationNumber (⊤ : SimpleGraph V) r)
  rcases le_or_gt (Fintype.card V) r with hle | hlt
  · rw [min_eq_right hle]
    exact percolationNumber_le_card (⊤ : SimpleGraph V) r
  · rw [min_eq_left hlt.le]
    obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hlt.le
    refine (percolationNumber_le_of_isPercolatingSet
      (G := (⊤ : SimpleGraph V)) (S := S) ?_).trans_eq hcard
    rw [isPercolatingSet_iff]
    refine Set.eq_univ_of_univ_subset
      ((?_ : Set.univ ⊆ percolationStep (⊤ : SimpleGraph V) r (S : Set V)).trans
        (percolationStep_subset_percolationClosure (⊤ : SimpleGraph V) r (S : Set V)))
    intro v _
    rw [mem_percolationStep]
    by_cases hv : v ∈ (S : Set V)
    · exact Or.inl hv
    · refine Or.inr ?_
      have hinter : (⊤ : SimpleGraph V).neighborSet v ∩ (S : Set V) = (S : Set V) := by
        refine Set.inter_eq_right.mpr fun w hw ↦ ?_
        rw [mem_neighborSet, top_adj]
        exact fun hweq ↦ hv (hweq ▸ hw)
      rw [hinter, Set.encard_coe_eq_coe_finsetCard, hcard]

private lemma encard_neighborSet_pathGraph_le_two (n : ℕ) (v : Fin n) :
    ((pathGraph n).neighborSet v).encard ≤ 2 := by
  have hsub : (pathGraph n).neighborSet v ⊆
      {w : Fin n | v.val + 1 = w.val} ∪ {w : Fin n | w.val + 1 = v.val} := by
    intro w hw; exact pathGraph_adj.mp hw
  have h1 : ({w : Fin n | v.val + 1 = w.val} : Set (Fin n)).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr fun a b ha hb ↦ Fin.ext (by
      change v.val + 1 = a.val at ha
      change v.val + 1 = b.val at hb
      omega)
  have h2 : ({w : Fin n | w.val + 1 = v.val} : Set (Fin n)).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr fun a b ha hb ↦ Fin.ext (by
      change a.val + 1 = v.val at ha
      change b.val + 1 = v.val at hb
      omega)
  exact (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans (by
    simpa only [one_add_one_eq_two] using add_le_add h1 h2))

/-- For all `n : ℕ` and `3 ≤ r`, the path graph `pathGraph n` has $r$-percolation number `n`. -/
theorem percolationNumber_pathGraph_of_three_le {n r : ℕ} (hr : 3 ≤ r) :
    percolationNumber (pathGraph n) r = n := by
  refine le_antisymm
    (percolationNumber_le_card (pathGraph n) r |>.trans_eq (Fintype.card_fin n)) ?_
  refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
  have huniv : A = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    mem_of_encard_neighborSet_lt_of_isPercolatingSet
      ((encard_neighborSet_pathGraph_le_two n v).trans_lt
        (by exact_mod_cast (by omega : 2 < r))) hA
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For all `3 ≤ n` and `3 ≤ r`, the cycle graph `cycleGraph n` has $r$-percolation number `n`. -/
theorem percolationNumber_cycleGraph_of_three_le {n r : ℕ} (hr : 3 ≤ r) (hn : 3 ≤ n) :
    percolationNumber (cycleGraph n) r = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_antisymm
    (percolationNumber_le_card (cycleGraph (m + 3)) r |>.trans_eq (Fintype.card_fin (m + 3))) ?_
  refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
  have huniv : A = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    mem_of_degree_lt_of_isPercolatingSet
      (by rw [cycleGraph_degree_three_le]; omega) hA
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Evaluations

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section Witnesses

variable {V : Type*}

/-- Positive witness for `PaperLib.SimpleGraph.IsForbiddenSubgraph` on a nontrivial vertex type
(`0 < r`). -/
theorem exists_nontrivial_isForbiddenSubgraph [Nontrivial V] (G : SimpleGraph V) {r : ℕ}
    (hr : 0 < r) : ∃ H : G.Subgraph, H.verts.Nontrivial ∧ IsForbiddenSubgraph G r H :=
  let ⟨x, y, hxy⟩ := exists_pair_ne V
  ⟨⊤, ⟨x, trivial, y, trivial, hxy⟩,
    ⟨⟨x, trivial⟩, fun _ _ ↦ by simpa using (by exact_mod_cast hr : (0 : ℕ∞) < r)⟩⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsForbiddenSubgraph` on an arbitrary vertex type. -/
theorem exists_nontrivial_not_isForbiddenSubgraph (G : SimpleGraph V) (r : ℕ) :
    ∃ H : G.Subgraph, ¬ IsForbiddenSubgraph G r H :=
  ⟨⊥, by simp [isForbiddenSubgraph_iff]⟩

/-- Non-degenerate proper `2`-percolating set witness on `pathGraph 4`: `{0, 2, 3}` percolates. -/
theorem isPercolatingSet_pathGraph_four :
    IsPercolatingSet (pathGraph 4) 2 ({0, 2, 3} : Set (Fin 4)) := by
  have hstep : percolationStep (pathGraph 4) 2 ({0, 2, 3} : Set (Fin 4)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    rw [mem_percolationStep]
    fin_cases v
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      have hsub : ({0, 2} : Set (Fin 4)) ⊆ (pathGraph 4).neighborSet 1 ∩ {0, 2, 3} := by
        intro w hw; rcases hw with rfl | rfl <;> simp [pathGraph_adj]
      exact (Set.encard_pair (by decide : (0 : Fin 4) ≠ 2)).symm.le.trans
        (Set.encard_le_encard hsub)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  rw [isPercolatingSet_iff]
  exact Set.eq_univ_of_univ_subset
    (hstep ▸ percolationStep_subset_percolationClosure (pathGraph 4) 2 {0, 2, 3})

/-- Non-degenerate proper `2`-forbidden subgraph witness on `pathGraph 4`: the induced subgraph
on `{1, 2}` is `2`-forbidden. -/
theorem isForbiddenSubgraph_pathGraph_four :
    IsForbiddenSubgraph (pathGraph 4) 2
      ((⊤ : (pathGraph 4).Subgraph).induce ({1, 2} : Set (Fin 4))) := by
  refine ⟨⟨1, by simp⟩, fun v hv ↦ ?_⟩
  have hv_cases : v = 1 ∨ v = 2 := by simpa using hv
  rcases hv_cases with rfl | rfl
  · have h1 : (pathGraph 4).neighborSet 1 \ ({1, 2} : Set (Fin 4)) ⊆ ({0} : Set (Fin 4)) := by
      intro w hw; fin_cases w <;> simp_all [pathGraph_adj]
    exact (Set.encard_le_encard h1).trans_lt (by simp)
  · have h2 : (pathGraph 4).neighborSet 2 \ ({1, 2} : Set (Fin 4)) ⊆ ({3} : Set (Fin 4)) := by
      intro w hw; fin_cases w <;> simp_all [pathGraph_adj]
    exact (Set.encard_le_encard h2).trans_lt (by simp)

/-- Non-degenerate negative witness for `PaperLib.SimpleGraph.IsPercolatingSet` on `pathGraph 4`:
`{0, 2}` does not `2`-percolate because `{3}` is `2`-forbidden. -/
theorem not_isPercolatingSet_pathGraph_four :
    ¬ IsPercolatingSet (pathGraph 4) 2 ({0, 2} : Set (Fin 4)) := by
  intro h
  have hforb : IsForbiddenSubgraph (pathGraph 4) 2 ((pathGraph 4).singletonSubgraph 3) :=
    (isForbiddenSubgraph_singletonSubgraph_iff (pathGraph 4) 2 3).mpr (by
      have hsub : (pathGraph 4).neighborSet 3 ⊆ ({2} : Set (Fin 4)) := by
        intro w hw; fin_cases w <;> simp_all [pathGraph_adj]
      exact (Set.encard_le_encard hsub).trans_lt (by simp))
  obtain ⟨w, hw1, hw2⟩ := hforb.inter_nonempty_of_isPercolatingSet h
  simp_all

/-- Non-degenerate negative witness for `PaperLib.SimpleGraph.IsForbiddenSubgraph` on
`pathGraph 4`: the singleton subgraph `{1}` is nonempty and not `2`-forbidden. -/
theorem not_isForbiddenSubgraph_pathGraph_four :
    ¬ IsForbiddenSubgraph (pathGraph 4) 2 ((pathGraph 4).singletonSubgraph 1) := by
  rw [isForbiddenSubgraph_singletonSubgraph_iff (pathGraph 4) 2 1, not_lt]
  have hsub : ({0, 2} : Set (Fin 4)) ⊆ (pathGraph 4).neighborSet 1 := by
    intro w hw; rcases hw with rfl | rfl <;> simp [pathGraph_adj]
  exact (Set.encard_pair (by decide : (0 : Fin 4) ≠ 2)).symm.le.trans (Set.encard_le_encard hsub)

/-- Non-degenerate proper `2`-percolating set witness on `completeGraph (Fin 4)`. -/
theorem isPercolatingSet_completeGraph_fin_four :
    IsPercolatingSet (completeGraph (Fin 4)) 2 ({0, 1} : Set (Fin 4)) := by
  have hstep : percolationStep (completeGraph (Fin 4)) 2 ({0, 1} : Set (Fin 4)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    rw [mem_percolationStep]
    fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ((Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)).symm.le.trans
        (Set.encard_le_encard fun w hw ↦ by rcases hw with rfl | rfl <;> simp))
    · exact Or.inr ((Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)).symm.le.trans
        (Set.encard_le_encard fun w hw ↦ by rcases hw with rfl | rfl <;> simp))
  rw [isPercolatingSet_iff]
  exact Set.eq_univ_of_univ_subset
    (hstep ▸ percolationStep_subset_percolationClosure (completeGraph (Fin 4)) 2 {0, 1})

/-- Non-degenerate negative witness for `PaperLib.SimpleGraph.IsPercolatingSet` on
`completeGraph (Fin 4)`. -/
theorem not_isPercolatingSet_completeGraph_fin_four :
    ¬ IsPercolatingSet (completeGraph (Fin 4)) 2 ({0} : Set (Fin 4)) := by
  intro h
  have hcl := percolationClosure_eq_self_of_encard_lt (completeGraph (Fin 4)) (r := 2)
    (A := ({0} : Set (Fin 4))) (by simp)
  rw [isPercolatingSet_iff, hcl] at h
  have hmem : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := h ▸ Set.mem_univ 1
  simp at hmem

end Witnesses

end PaperLib.SimpleGraph
