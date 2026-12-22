module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.ForbiddenSubgraph
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Grid

/-!
# Three-Forbidden Subgraphs in Rectangular Grid Graphs

Structural $3$-forbidden subgraph theorems on finite rectangular grid graphs
`Combinatorics.Grid.rectGridGraph n m`: the general boundary-interior neighbor criterion,
boundary-to-boundary paths and vertex-disjoint list chains, cycles, adjacent boundary pairs,
row and column fibers, and $2 \times 2$ squares ($C_4$), together with forced intersection
lemmas for $3$-percolating sets.

## Main results

- `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_of_forall_adj`,
  `PaperLib.Combinatorics.Grid.inter_nonempty_of_isPercolatingSet_three_of_forall_adj`:
  general boundary-interior criterion for $3$-forbidden subgraphs in rectangular grids.
- `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_of_isPath_boundary`,
  `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_of_isCycle`,
  `PaperLib.Combinatorics.Grid.exists_mem_of_isPercolatingSet_three_of_chain`:
  boundary-to-boundary paths, cycles, and vertex-disjoint chains.
- `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_of_boundary_pair`,
  `PaperLib.Combinatorics.Grid.mem_or_mem_of_adj_boundary_of_isPercolatingSet`,
  `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_gridCol`,
  `PaperLib.Combinatorics.Grid.one_le_card_inter_gridColFinset`,
  `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_gridRow`,
  `PaperLib.Combinatorics.Grid.one_le_card_inter_gridRowFinset`,
  `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_square`,
  `PaperLib.Combinatorics.Grid.exists_mem_square_of_isPercolatingSet`:
  adjacent boundary pairs, row and column fibers, and $2 \times 2$ squares ($C_4$).

## References

- R. Morris, *Minimal Percolating Sets in Bootstrap Percolation*,
  Electron. J. Combin. (2009), DOI: `10.37236/91`.
- E. Riedl, *Largest Minimal Percolating Sets in Hypercubes under 2-Bootstrap Percolation*,
  Electron. J. Combin. (2010), DOI: `10.37236/352`.
- F. Benevides, M. Przykucki, *Maximum Percolation Time in Two-Dimensional Bootstrap Percolation*,
  SIAM J. Discrete Math. (2015), DOI: `10.1137/130941584`.
- B. Bollobás, *Modern Graph Theory*, Springer (1998), DOI: `10.1007/978-1-4612-0619-4`.
- J. A. Bondy, U. S. R. Murty, *Graph Theory*, Springer (2007),
  DOI: `10.1007/978-1-84628-970-5`.
* Jaka Hedžet, Michael A. Henning, *$3$-Neighbor bootstrap percolation on grids*,
  arXiv:2307.14033 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.Grid

open _root_.Combinatorics.Grid _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Forbidden Subgraphs in Rectangular Grids -/

section GridForbiddenSubgraphs

/-- Universal $3$-forbidden criterion on `rectGridGraph n m`: any nonempty vertex set `T` in which
every boundary vertex has at least one neighbor in `T` and every non-boundary vertex has at least
two distinct neighbors in `T` induces a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_forall_adj {n m : ℕ} {T : Set (Fin n × Fin m)}
    (hne : T.Nonempty)
    (hb : ∀ v ∈ T, isGridBoundary v → ∃ u ∈ T, (rectGridGraph n m).Adj u v)
    (hi : ∀ v ∈ T, ¬ isGridBoundary v →
      ∃ u₁ u₂, u₁ ∈ T ∧ u₂ ∈ T ∧ u₁ ≠ u₂ ∧
        (rectGridGraph n m).Adj u₁ v ∧ (rectGridGraph n m).Adj u₂ v) :
    IsForbiddenSubgraph (rectGridGraph n m) 3 ((⊤ : (rectGridGraph n m).Subgraph).induce T) := by
  refine isForbiddenSubgraph_of_degree_lt_add (by simpa using hne) fun v hv ↦ ?_
  simp only [Subgraph.induce_verts] at hv ⊢
  by_cases hbv : isGridBoundary v
  · obtain ⟨u, huT, hadj⟩ := hb v hv hbv
    have h1 : 1 ≤ ((rectGridGraph n m).neighborSet v ∩ T).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hadj.symm, huT⟩
    have hdeg : (rectGridGraph n m).degree v ≤ 3 := by rw [← isGridBoundary_def]; exact hbv
    omega
  · obtain ⟨u₁, u₂, hu₁, hu₂, hne12, ha₁, ha₂⟩ := hi v hv hbv
    have hsub : ({u₁, u₂} : Set (Fin n × Fin m)) ⊆ (rectGridGraph n m).neighborSet v ∩ T := by
      intro w hw
      rcases hw with rfl | rfl
      · exact ⟨ha₁.symm, hu₁⟩
      · exact ⟨ha₂.symm, hu₂⟩
    have h2 : 2 ≤ ((rectGridGraph n m).neighborSet v ∩ T).ncard := by
      simpa [Set.ncard_pair hne12] using Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg := degree_rectGridGraph_le_four n m v
    omega

/-- Every $3$-percolating set of `rectGridGraph n m` meets any vertex set `T` satisfying the
hypotheses of `PaperLib.Combinatorics.Grid.isForbiddenSubgraph_three_of_forall_adj`. -/
theorem inter_nonempty_of_isPercolatingSet_three_of_forall_adj {n m : ℕ}
    {T A : Set (Fin n × Fin m)} (hne : T.Nonempty)
    (hb : ∀ v ∈ T, isGridBoundary v → ∃ u ∈ T, (rectGridGraph n m).Adj u v)
    (hi : ∀ v ∈ T, ¬ isGridBoundary v →
      ∃ u₁ u₂, u₁ ∈ T ∧ u₂ ∈ T ∧ u₁ ≠ u₂ ∧
        (rectGridGraph n m).Adj u₁ v ∧ (rectGridGraph n m).Adj u₂ v)
    (hA : IsPercolatingSet (rectGridGraph n m) 3 A) :
    (A ∩ T).Nonempty := by
  have hforb := isForbiddenSubgraph_three_of_forall_adj hne hb hi
  simpa using hforb.inter_nonempty_of_isPercolatingSet hA

/-- Any simple path joining two distinct boundary vertices in `rectGridGraph n m` defines a
$3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_isPath_boundary {n m : ℕ} {u v : Fin n × Fin m}
    {p : (rectGridGraph n m).Walk u v} (hp : p.IsPath) (huv : u ≠ v)
    (hu : isGridBoundary u) (hv : isGridBoundary v) :
    IsForbiddenSubgraph (rectGridGraph n m) 3 p.toSubgraph := by
  have hnp : ¬ p.Nil := fun hnil ↦ huv (Walk.Nil.eq hnil)
  refine isForbiddenSubgraph_of_degree_lt_add ⟨u, p.start_mem_verts_toSubgraph⟩ fun w hw ↦ ?_
  rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hw
  obtain ⟨k, hwk, hklen⟩ := hw
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Walk.getVert_zero] at hwk; subst hwk
    have hadj := p.toSubgraph_adj_snd hnp
    have hsnd : p.snd ∈ p.toSubgraph.verts :=
      p.toSubgraph.neighborSet_subset_verts u hadj
    have h1 : 1 ≤ ((rectGridGraph n m).neighborSet u ∩ p.toSubgraph.verts).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.snd, hadj.adj_sub, hsnd⟩
    have hdeg : (rectGridGraph n m).degree u ≤ 3 := by rw [← isGridBoundary_def]; exact hu
    omega
  · rcases eq_or_lt_of_le hklen with hklast | hklt
    · rw [hklast, Walk.getVert_length] at hwk; subst hwk
      have hsub : p.toSubgraph.neighborSet v ⊆
          (rectGridGraph n m).neighborSet v ∩ p.toSubgraph.verts :=
        fun z hz ↦
          ⟨p.toSubgraph.neighborSet_subset v hz, p.toSubgraph.neighborSet_subset_verts v hz⟩
      have hne_pen : (p.toSubgraph.neighborSet v).Nonempty := by
        rw [hp.neighborSet_toSubgraph_endpoint hnp]; exact ⟨p.penultimate, rfl⟩
      have h1 : 1 ≤ ((rectGridGraph n m).neighborSet v ∩ p.toSubgraph.verts).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (hne_pen.mono hsub)
      have hdeg : (rectGridGraph n m).degree v ≤ 3 := by rw [← isGridBoundary_def]; exact hv
      omega
    · rw [← hwk]
      have hsub : p.toSubgraph.neighborSet (p.getVert k) ⊆
          (rectGridGraph n m).neighborSet (p.getVert k) ∩ p.toSubgraph.verts :=
        fun z hz ↦
          ⟨p.toSubgraph.neighborSet_subset _ hz, p.toSubgraph.neighborSet_subset_verts _ hz⟩
      have h2 :
          2 ≤ ((rectGridGraph n m).neighborSet (p.getVert k) ∩ p.toSubgraph.verts).ncard := by
        rw [← hp.ncard_neighborSet_toSubgraph_internal_eq_two hkpos.ne' hklt]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hdeg := degree_rectGridGraph_le_four n m (p.getVert k)
      omega

/-- Every cycle in `rectGridGraph n m` defines a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_isCycle {n m : ℕ} {u : Fin n × Fin m}
    {c : (rectGridGraph n m).Walk u u} (hc : c.IsCycle) :
    IsForbiddenSubgraph (rectGridGraph n m) 3 c.toSubgraph := by
  refine isForbiddenSubgraph_of_degree_lt_add ⟨u, c.start_mem_verts_toSubgraph⟩ fun w hw ↦ ?_
  have hsub : c.toSubgraph.neighborSet w ⊆
      (rectGridGraph n m).neighborSet w ∩ c.toSubgraph.verts :=
    fun z hz ↦ ⟨c.toSubgraph.neighborSet_subset w hz, c.toSubgraph.neighborSet_subset_verts w hz⟩
  have h2 : 2 ≤ ((rectGridGraph n m).neighborSet w ∩ c.toSubgraph.verts).ncard := by
    rw [← hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp hw)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg := degree_rectGridGraph_le_four n m w
  omega

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (x : V) (xs : List V), List.IsChain G.Adj (x :: xs) →
      {p : G.Walk x ((x :: xs).getLast (List.cons_ne_nil x xs)) // p.support = x :: xs}
  | _, [], _ => ⟨.nil, rfl⟩
  | x, y :: rest, hc =>
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
    have hc' : (y :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    let ⟨q, hq⟩ := walkOfChain y rest hc'
    ⟨(Walk.cons hxy q).copy rfl (by simp), by simp only [Walk.support_copy, Walk.support_cons, hq]⟩

/-- Any vertex-disjoint list chain of length at least `2` with boundary endpoints in
`rectGridGraph n m` must intersect every $3$-percolating set. -/
theorem exists_mem_of_isPercolatingSet_three_of_chain {n m : ℕ} (L : List (Fin n × Fin m))
    (hlen : 2 ≤ L.length) (hnodup : L.Nodup) (hc : L.IsChain (rectGridGraph n m).Adj)
    (hhead : isGridBoundary (L.head (List.ne_nil_of_length_pos (by omega))))
    (hlast : isGridBoundary (L.getLast (List.ne_nil_of_length_pos (by omega))))
    {S : Finset (Fin n × Fin m)} (hS : IsPercolatingSet (rectGridGraph n m) 3 (S : Set _)) :
    ∃ x ∈ L, x ∈ S := by
  rcases L with _ | ⟨a, l⟩
  · simp at hlen
  · obtain ⟨p, hpsupp⟩ := walkOfChain a l hc
    have hp : p.IsPath := Walk.IsPath.mk' (by rw [hpsupp]; exact hnodup)
    have hne_ends : a ≠ (a :: l).getLast (List.cons_ne_nil a l) := by
      rcases l with _ | ⟨b, r⟩
      · simp at hlen
      · simp only [List.getLast_cons (List.cons_ne_nil b r)]
        intro heq
        have hmem : a ∈ b :: r := heq ▸ List.getLast_mem (List.cons_ne_nil b r)
        exact (List.nodup_cons.mp hnodup).1 hmem
    have hforb := isForbiddenSubgraph_three_of_isPath_boundary hp hne_ends
      (by simpa using hhead) (by simpa using hlast)
    obtain ⟨x, hxS, hxV⟩ := hforb.inter_nonempty_of_isPercolatingSet hS
    rw [Walk.mem_verts_toSubgraph, hpsupp] at hxV
    exact ⟨x, hxV, hxS⟩

/-- Two adjacent boundary vertices in `rectGridGraph n m` induce a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_of_boundary_pair {n m : ℕ} {u v : Fin n × Fin m}
    (hadj : (rectGridGraph n m).Adj u v) (hu : isGridBoundary u) (hv : isGridBoundary v) :
    IsForbiddenSubgraph (rectGridGraph n m) 3
      ((⊤ : (rectGridGraph n m).Subgraph).induce ({u, v} : Set (Fin n × Fin m))) := by
  refine isForbiddenSubgraph_three_of_forall_adj ⟨u, by simp⟩ (fun w hw _ ↦ ?_)
    fun w hw hnb ↦ False.elim ?_
  · rcases hw with rfl | rfl
    · exact ⟨v, by simp, hadj.symm⟩
    · exact ⟨u, by simp, hadj⟩
  · rcases hw with rfl | rfl <;> exact hnb (by assumption)

/-- Every $3$-percolating set of `rectGridGraph n m` contains at least one of any two adjacent
boundary vertices. -/
theorem mem_or_mem_of_adj_boundary_of_isPercolatingSet {n m : ℕ} {u v : Fin n × Fin m}
    {A : Set (Fin n × Fin m)} (hadj : (rectGridGraph n m).Adj u v)
    (hu : isGridBoundary u) (hv : isGridBoundary v)
    (hA : IsPercolatingSet (rectGridGraph n m) 3 A) : u ∈ A ∨ v ∈ A := by
  obtain ⟨w, hwA, hw⟩ :=
    (isForbiddenSubgraph_three_of_boundary_pair hadj hu hv).inter_nonempty_of_isPercolatingSet hA
  rcases hw with rfl | rfl
  · exact Or.inl hwA
  · exact Or.inr hwA

/-- Every column fiber `gridCol j` in `rectGridGraph n m` (`0 < n`) is a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_gridCol {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    IsForbiddenSubgraph (rectGridGraph n m) 3
      ((⊤ : (rectGridGraph n m).Subgraph).induce (gridCol j)) := by
  refine isForbiddenSubgraph_of_locallyFinite ⟨(⟨0, hn⟩, j), mem_gridCol.mpr rfl⟩ fun v hv ↦ ?_
  simp only [Subgraph.induce_verts, mem_gridCol] at hv
  subst hv
  have hsub : (rectGridGraph n m).neighborSet (v.1, v.2) \ gridCol v.2 ⊆
      {w : Fin n × Fin m | w.1 = v.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)} := by
    intro w ⟨hadj, hwcol⟩
    rcases rectGridGraph_adj_iff.mp hadj with ⟨h1, h2⟩ | ⟨h2, _⟩
    · exact ⟨h1.symm, h2⟩
    · exact False.elim (hwcol (mem_gridCol.mpr h2.symm))
  have hlt : ({w : Fin n × Fin m | w.1 = v.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)} :
      Set (Fin n × Fin m)).ncard ≤ 2 := by
    have hpair : ({w : Fin n × Fin m | w.1 = v.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)} :
        Set (Fin n × Fin m)).encard ≤ 2 := by
      have hsub2 : ({w : Fin n × Fin m | w.1 = v.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)} :
          Set (Fin n × Fin m)) ⊆
          {w | w.1 = v.1 ∧ (v.2 : ℕ) + 1 = w.2} ∪ {w | w.1 = v.1 ∧ (w.2 : ℕ) + 1 = v.2} := by
        intro w ⟨h1, h2⟩; exact h2.elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h⟩)
      have ha : ({w : Fin n × Fin m | w.1 = v.1 ∧ (v.2 : ℕ) + 1 = w.2} :
          Set (Fin n × Fin m)).encard ≤ 1 :=
        Set.encard_le_one_iff.mpr fun a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
          Prod.ext (ha1.trans hb1.symm) (Fin.ext (by omega))
      have hb : ({w : Fin n × Fin m | w.1 = v.1 ∧ (w.2 : ℕ) + 1 = v.2} :
          Set (Fin n × Fin m)).encard ≤ 1 :=
        Set.encard_le_one_iff.mpr fun a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
          Prod.ext (ha1.trans hb1.symm) (Fin.ext (by omega))
      exact (Set.encard_le_encard hsub2).trans
        ((Set.encard_union_le _ _).trans
          (by simpa only [one_add_one_eq_two] using add_le_add ha hb))
    rw [← (Set.toFinite _).cast_ncard_eq] at hpair
    exact_mod_cast hpair
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (hlt.trans_lt (by decide))

/-- Every $3$-percolating finset `S` of `rectGridGraph n m` (`0 < n`) meets every column
`gridColFinset j`. -/
theorem one_le_card_inter_gridColFinset {n m : ℕ} (hn : 0 < n) (j : Fin m)
    {S : Finset (Fin n × Fin m)} (hS : IsPercolatingSet (rectGridGraph n m) 3 (S : Set _)) :
    1 ≤ (S ∩ gridColFinset j).card :=
  (isForbiddenSubgraph_three_gridCol hn j).one_le_card_inter_of_isPercolatingSet (by simp) hS

/-- Every row fiber `gridRow i` in `rectGridGraph n m` (`0 < m`) is a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_gridRow {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    IsForbiddenSubgraph (rectGridGraph n m) 3
      ((⊤ : (rectGridGraph n m).Subgraph).induce (gridRow i)) := by
  have hcol := isForbiddenSubgraph_three_gridCol (n := m) (m := n) hm i
  rw [isForbiddenSubgraph_iff] at hcol ⊢
  refine ⟨⟨(i, ⟨0, hm⟩), mem_gridRow.mpr rfl⟩, fun v hv ↦ ?_⟩
  simp only [Subgraph.induce_verts, mem_gridRow] at hv
  have hswap := hcol.2 v.swap (by simp [hv])
  have himg : (rectGridSwapIso m n) ''
      ((rectGridGraph m n).neighborSet v.swap \
        ((⊤ : (rectGridGraph m n).Subgraph).induce (gridCol i)).verts) =
      (rectGridGraph n m).neighborSet v \
        ((⊤ : (rectGridGraph n m).Subgraph).induce (gridRow i)).verts := by
    ext w
    simp only [Set.mem_image, Set.mem_sdiff, mem_neighborSet, Subgraph.induce_verts,
      mem_gridCol, mem_gridRow]
    constructor
    · rintro ⟨z, ⟨hzadj, hzcol⟩, rfl⟩
      refine ⟨?_, fun hw ↦ hzcol (by simpa using hw)⟩
      simpa using (rectGridSwapIso m n).map_adj_iff.mpr hzadj
    · rintro ⟨hwadj, hwrow⟩
      refine ⟨w.swap, ⟨?_, fun h ↦ hwrow (by simpa using h)⟩, by simp⟩
      exact (rectGridSwapIso n m).map_adj_iff.mpr hwadj
  rw [← himg, (rectGridSwapIso m n).injective.encard_image]
  exact hswap

/-- Every $3$-percolating finset `S` of `rectGridGraph n m` (`0 < m`) meets every row
`gridRowFinset i`. -/
theorem one_le_card_inter_gridRowFinset {n m : ℕ} (hm : 0 < m) (i : Fin n)
    {S : Finset (Fin n × Fin m)} (hS : IsPercolatingSet (rectGridGraph n m) 3 (S : Set _)) :
    1 ≤ (S ∩ gridRowFinset i).card :=
  (isForbiddenSubgraph_three_gridRow hm i).one_le_card_inter_of_isPercolatingSet (by simp) hS

/-- Every $2 \times 2$ square (`C_4`) in `rectGridGraph n m` induces a $3$-forbidden subgraph. -/
theorem isForbiddenSubgraph_three_square {n m : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < m) :
    IsForbiddenSubgraph (rectGridGraph n m) 3
      ((⊤ : (rectGridGraph n m).Subgraph).induce
        ({(⟨i, by omega⟩, ⟨j, by omega⟩), (⟨i + 1, hi⟩, ⟨j, by omega⟩),
          (⟨i, by omega⟩, ⟨j + 1, hj⟩), (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)} :
          Set (Fin n × Fin m))) := by
  let a : Fin n × Fin m := (⟨i, by omega⟩, ⟨j, by omega⟩)
  let b : Fin n × Fin m := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
  let c : Fin n × Fin m := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
  let d : Fin n × Fin m := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
  have hab : (rectGridGraph n m).Adj a b := by rw [rectGridGraph_adj_iff]; right; simp [a, b]
  have hac : (rectGridGraph n m).Adj a c := by rw [rectGridGraph_adj_iff]; left; simp [a, c]
  have hbd : (rectGridGraph n m).Adj b d := by rw [rectGridGraph_adj_iff]; left; simp [b, d]
  have hcd : (rectGridGraph n m).Adj c d := by rw [rectGridGraph_adj_iff]; right; simp [c, d]
  have hne_bc : b ≠ c := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp [b, c] at this
  have hne_ad : a ≠ d := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp [a, d] at this
  refine isForbiddenSubgraph_three_of_forall_adj ⟨a, by simp [a]⟩ ?_ ?_
  · intro v hv _
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨b, by simp [b], hab.symm⟩
    · exact ⟨a, by simp [a], hab⟩
    · exact ⟨a, by simp [a], hac⟩
    · exact ⟨b, by simp [b], hbd⟩
  · intro v hv _
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨b, c, by simp [b], by simp [c], hne_bc, hab.symm, hac.symm⟩
    · exact ⟨a, d, by simp [a], by simp [d], hne_ad, hab, hbd.symm⟩
    · exact ⟨a, d, by simp [a], by simp [d], hne_ad, hac, hcd.symm⟩
    · exact ⟨b, c, by simp [b], by simp [c], hne_bc, hbd, hcd⟩

/-- Every $3$-percolating set meets every $2 \times 2$ square (`C_4`) in `rectGridGraph n m`. -/
theorem exists_mem_square_of_isPercolatingSet {n m : ℕ} (i j : ℕ) (hi : i + 1 < n)
    (hj : j + 1 < m) {S : Finset (Fin n × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph n m) 3 (S : Set _)) :
    (⟨i, by omega⟩, ⟨j, by omega⟩) ∈ S ∨ (⟨i + 1, hi⟩, ⟨j, by omega⟩) ∈ S ∨
      (⟨i, by omega⟩, ⟨j + 1, hj⟩) ∈ S ∨ (⟨i + 1, hi⟩, ⟨j + 1, hj⟩) ∈ S := by
  obtain ⟨w, hwS, hw⟩ :=
    (isForbiddenSubgraph_three_square i j hi hj).inter_nonempty_of_isPercolatingSet hS
  simp only [Subgraph.induce_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inl hwS
  · exact Or.inr (Or.inl hwS)
  · exact Or.inr (Or.inr (Or.inl hwS))
  · exact Or.inr (Or.inr (Or.inr hwS))

end GridForbiddenSubgraphs

end PaperLib.Combinatorics.Grid
