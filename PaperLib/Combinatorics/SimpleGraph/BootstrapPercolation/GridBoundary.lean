module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Grid
import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.GridForbidden

/-!
# Non-Consecutive Boundary Theorem and Sharpness for Grid Bootstrap Percolation

Establishes the boundary non-consecutiveness theorem on finite rectangular grids
$\Gamma_{n, m} = P_n \mathbin{\square} P_m$ (`Combinatorics.Grid.rectGridGraph`): for $n, m \ge 3$,
there exists a minimum $3$-percolating set containing no three consecutive boundary vertices
centered at a non-corner boundary vertex (and in particular no three consecutive collinear
boundary vertices along any side), together with the sharp $P_2 \mathbin{\square} P_3$
counterexample showing $n, m \ge 3$ cannot be relaxed.

## Main definitions

- `PaperLib.Combinatorics.Grid.NoThreeConsecNonCornerBoundary`:
  predicate forbidding three consecutive boundary vertices centered at a degree-$3$ boundary
  vertex.
- `PaperLib.Combinatorics.Grid.NoThreeConsecCollinearBoundary`:
  predicate forbidding three consecutive collinear boundary vertices along any side of the grid.

## Main results

- `PaperLib.Combinatorics.Grid.NoThreeConsecNonCornerBoundary.noThreeConsecCollinearBoundary`:
  for $n, m \ge 3$, avoiding three consecutive non-corner boundary vertices implies avoiding
  three consecutive collinear boundary vertices.
- `PaperLib.Combinatorics.Grid.noThreeConsecNonCornerBoundary_image_revRow`,
  `PaperLib.Combinatorics.Grid.noThreeConsecNonCornerBoundary_image_revCol`:
  invariance under grid reflection automorphisms.
- `PaperLib.Combinatorics.Grid.exists_isMinPercolatingSet_no_three_consec_nonCorner_boundary`:
  for $n, m \ge 3$, existence of a minimum $3$-percolating set avoiding three consecutive
  non-corner boundary vertices.
- `PaperLib.Combinatorics.Grid.percolationNumber_rectGridGraph_two_three`,
  `PaperLib.Combinatorics.Grid.not_exists_min_two_three_no_consec_boundary`:
  exact evaluation $m(P_2 \mathbin{\square} P_3, 3) = 5$ and sharpness obstruction showing no
  minimum $3$-percolating set of $P_2 \mathbin{\square} P_3$ avoids three consecutive collinear
  boundary vertices.

## References

- A. E. Holroyd, *Sharp metastability threshold for two-dimensional bootstrap percolation*,
  Probab. Theory Related Fields (2003), DOI: `10.1007/s00440-002-0239-x`.
- R. Morris, *Minimal Percolating Sets in Bootstrap Percolation*,
  Electron. J. Combin. (2009), DOI: `10.37236/91`.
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

/-! ### 1. Non-Consecutive Boundary Property and Sharp `2 × 3` Obstruction -/

section ThreeConsecutiveBoundary

/-- Predicate asserting that `S : Set (Fin n × Fin m)` contains no three consecutive boundary
vertices `u, v, z` (`u ~ v ~ z`, `u ≠ z`) whose middle vertex `v` is a non-corner boundary
vertex (`(rectGridGraph n m).degree v = 3`). -/
def NoThreeConsecNonCornerBoundary {n m : ℕ} (S : Set (Fin n × Fin m)) : Prop :=
  ∀ u v z : Fin n × Fin m, u ≠ z → isGridBoundary u → isGridBoundary v → isGridBoundary z →
    (rectGridGraph n m).Adj u v → (rectGridGraph n m).Adj v z →
    (rectGridGraph n m).degree v = 3 → ¬ (u ∈ S ∧ v ∈ S ∧ z ∈ S)

lemma noThreeConsecNonCornerBoundary_def {n m : ℕ} (S : Set (Fin n × Fin m)) :
    NoThreeConsecNonCornerBoundary S =
      (∀ u v z : Fin n × Fin m, u ≠ z → isGridBoundary u → isGridBoundary v → isGridBoundary z →
        (rectGridGraph n m).Adj u v → (rectGridGraph n m).Adj v z →
        (rectGridGraph n m).degree v = 3 → ¬ (u ∈ S ∧ v ∈ S ∧ z ∈ S)) := by rfl

lemma noThreeConsecNonCornerBoundary_iff {n m : ℕ} (S : Set (Fin n × Fin m)) :
    NoThreeConsecNonCornerBoundary S ↔
      ∀ u v z : Fin n × Fin m, u ≠ z → isGridBoundary u → isGridBoundary v → isGridBoundary z →
        (rectGridGraph n m).Adj u v → (rectGridGraph n m).Adj v z →
        (rectGridGraph n m).degree v = 3 → ¬ (u ∈ S ∧ v ∈ S ∧ z ∈ S) := Iff.rfl

/-- Predicate asserting that `S : Set (Fin n × Fin m)` contains no three consecutive collinear
boundary vertices along any of the four sides of the rectangular grid. -/
def NoThreeConsecCollinearBoundary {n m : ℕ} (S : Set (Fin n × Fin m)) : Prop :=
  (∀ (i : Fin n) (j : ℕ) (hj : j + 2 < m), i.val = 0 ∨ i.val + 1 = n →
    ¬ ((i, ⟨j, by omega⟩) ∈ S ∧ (i, ⟨j + 1, by omega⟩) ∈ S ∧ (i, ⟨j + 2, hj⟩) ∈ S)) ∧
  (∀ (j : Fin m) (i : ℕ) (hi : i + 2 < n), j.val = 0 ∨ j.val + 1 = m →
    ¬ ((⟨i, by omega⟩, j) ∈ S ∧ (⟨i + 1, by omega⟩, j) ∈ S ∧ (⟨i + 2, hi⟩, j) ∈ S))

lemma noThreeConsecCollinearBoundary_def {n m : ℕ} (S : Set (Fin n × Fin m)) :
    NoThreeConsecCollinearBoundary S =
      ((∀ (i : Fin n) (j : ℕ) (hj : j + 2 < m), i.val = 0 ∨ i.val + 1 = n →
          ¬ ((i, ⟨j, by omega⟩) ∈ S ∧ (i, ⟨j + 1, by omega⟩) ∈ S ∧ (i, ⟨j + 2, hj⟩) ∈ S)) ∧
        (∀ (j : Fin m) (i : ℕ) (hi : i + 2 < n), j.val = 0 ∨ j.val + 1 = m →
          ¬ ((⟨i, by omega⟩, j) ∈ S ∧ (⟨i + 1, by omega⟩, j) ∈ S ∧ (⟨i + 2, hi⟩, j) ∈ S))) := by
  rfl

/-- For `3 ≤ n` and `3 ≤ m`, `NoThreeConsecNonCornerBoundary` implies
`NoThreeConsecCollinearBoundary`. -/
theorem NoThreeConsecNonCornerBoundary.noThreeConsecCollinearBoundary {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) {S : Set (Fin n × Fin m)}
    (hS : NoThreeConsecNonCornerBoundary S) : NoThreeConsecCollinearBoundary S := by
  refine ⟨fun i j hj hi hmem ↦ ?_, fun j i hi hj hmem ↦ ?_⟩
  · refine hS (i, ⟨j, by omega⟩) (i, ⟨j + 1, by omega⟩) (i, ⟨j + 2, hj⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hmem
    · intro h; have := congrArg (fun x ↦ x.2.val) h; dsimp at this; omega
    · simp only [isGridBoundary_iff]; tauto
    · simp only [isGridBoundary_iff]; tauto
    · simp only [isGridBoundary_iff]; tauto
    · rw [rectGridGraph_adj_iff]; left; simp
    · rw [rectGridGraph_adj_iff]; left; simp
    · rw [degree_rectGridGraph]; dsimp only; rcases hi with h0 | hlast <;> split_ifs <;> omega
  · refine hS (⟨i, by omega⟩, j) (⟨i + 1, by omega⟩, j) (⟨i + 2, hi⟩, j) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hmem
    · intro h; have := congrArg (fun x ↦ x.1.val) h; dsimp at this; omega
    · simp only [isGridBoundary_iff]; tauto
    · simp only [isGridBoundary_iff]; tauto
    · simp only [isGridBoundary_iff]; tauto
    · rw [rectGridGraph_adj_iff]; right; simp
    · rw [rectGridGraph_adj_iff]; right; simp
    · rw [degree_rectGridGraph]; dsimp only; rcases hj with h0 | hlast <;> split_ifs <;> omega

lemma noThreeConsecNonCornerBoundary_image_revRow {n m : ℕ} {S : Set (Fin n × Fin m)}
    (hS : NoThreeConsecNonCornerBoundary S) :
    NoThreeConsecNonCornerBoundary ((rectGridRevRowIso n m) '' S) := by
  intro u v z huz hu hv hz huv hvz hdeg ⟨huS, hvS, hzS⟩
  have h1 : (rectGridRevRowIso n m).symm u ≠ (rectGridRevRowIso n m).symm z :=
    fun h ↦ huz ((rectGridRevRowIso n m).symm.injective h)
  have hb1 : isGridBoundary ((rectGridRevRowIso n m).symm u) := by
    rw [← isGridBoundary_revRow_iff]; simpa using hu
  have hb2 : isGridBoundary ((rectGridRevRowIso n m).symm v) := by
    rw [← isGridBoundary_revRow_iff]; simpa using hv
  have hb3 : isGridBoundary ((rectGridRevRowIso n m).symm z) := by
    rw [← isGridBoundary_revRow_iff]; simpa using hz
  have ha1 := (rectGridRevRowIso n m).symm.map_adj_iff.mpr huv
  have ha2 := (rectGridRevRowIso n m).symm.map_adj_iff.mpr hvz
  have hd : (rectGridGraph n m).degree ((rectGridRevRowIso n m).symm v) = 3 := by
    rw [(rectGridRevRowIso n m).symm.degree_eq]; exact hdeg
  refine hS _ _ _ h1 hb1 hb2 hb3 ha1 ha2 hd ⟨?_, ?_, ?_⟩
  · simpa using (rectGridRevRowIso n m).injective.mem_set_image.mp (by simpa using huS)
  · simpa using (rectGridRevRowIso n m).injective.mem_set_image.mp (by simpa using hvS)
  · simpa using (rectGridRevRowIso n m).injective.mem_set_image.mp (by simpa using hzS)

lemma noThreeConsecNonCornerBoundary_image_revCol {n m : ℕ} {S : Set (Fin n × Fin m)}
    (hS : NoThreeConsecNonCornerBoundary S) :
    NoThreeConsecNonCornerBoundary ((rectGridRevColIso n m) '' S) := by
  intro u v z huz hu hv hz huv hvz hdeg ⟨huS, hvS, hzS⟩
  have h1 : (rectGridRevColIso n m).symm u ≠ (rectGridRevColIso n m).symm z :=
    fun h ↦ huz ((rectGridRevColIso n m).symm.injective h)
  have hb1 : isGridBoundary ((rectGridRevColIso n m).symm u) := by
    rw [← isGridBoundary_revCol_iff]; simpa using hu
  have hb2 : isGridBoundary ((rectGridRevColIso n m).symm v) := by
    rw [← isGridBoundary_revCol_iff]; simpa using hv
  have hb3 : isGridBoundary ((rectGridRevColIso n m).symm z) := by
    rw [← isGridBoundary_revCol_iff]; simpa using hz
  have ha1 := (rectGridRevColIso n m).symm.map_adj_iff.mpr huv
  have ha2 := (rectGridRevColIso n m).symm.map_adj_iff.mpr hvz
  have hd : (rectGridGraph n m).degree ((rectGridRevColIso n m).symm v) = 3 := by
    rw [(rectGridRevColIso n m).symm.degree_eq]; exact hdeg
  refine hS _ _ _ h1 hb1 hb2 hb3 ha1 ha2 hd ⟨?_, ?_, ?_⟩
  · simpa using (rectGridRevColIso n m).injective.mem_set_image.mp (by simpa using huS)
  · simpa using (rectGridRevColIso n m).injective.mem_set_image.mp (by simpa using hvS)
  · simpa using (rectGridRevColIso n m).injective.mem_set_image.mp (by simpa using hzS)

private lemma exists_inward_nonBoundary_of_degree_three {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {u v z : Fin n × Fin m} (hu : isGridBoundary u) (hz : isGridBoundary z)
    (huv : (rectGridGraph n m).Adj u v) (hvz : (rectGridGraph n m).Adj v z)
    (hdeg : (rectGridGraph n m).degree v = 3) :
    ∃ x : Fin n × Fin m, (rectGridGraph n m).Adj v x ∧ x ≠ u ∧ x ≠ z ∧ ¬ isGridBoundary x := by
  have huv' : v.1.val = 0 ∨ v.1.val + 1 = n ∨ v.2.val = 0 ∨ v.2.val + 1 = m := by
    have hnb : isGridBoundary v := by rw [isGridBoundary_def, hdeg]
    exact isGridBoundary_iff.mp hnb
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  rw [degree_rectGridGraph] at hdeg
  have hcase : ∀ {a b : Fin n × Fin m}, (rectGridGraph n m).Adj v a → isGridBoundary a →
      ¬ isGridBoundary b → (rectGridGraph n m).Adj v b → a ≠ b :=
    fun _ ha hnb _ heq ↦ hnb (heq ▸ ha)
  rcases huv' with hv1 | hv1 | hv2 | hv2
  · have hv2_pos : 0 < v.2.val := by split_ifs at hdeg <;> omega
    have hv2_lt : v.2.val + 1 < m := by split_ifs at hdeg <;> omega
    let x : Fin n × Fin m := (⟨1, by omega⟩, v.2)
    have hnx : ¬ isGridBoundary x := by rw [isGridBoundary_iff]; simp [x]; omega
    have hadjx : (rectGridGraph n m).Adj v x := by rw [rectGridGraph_adj_iff]; right; simp [x, hv1]
    exact ⟨x, hadjx, (hcase huv.symm hu hnx hadjx).symm, (hcase hvz hz hnx hadjx).symm, hnx⟩
  · have hv2_pos : 0 < v.2.val := by split_ifs at hdeg <;> omega
    have hv2_lt : v.2.val + 1 < m := by split_ifs at hdeg <;> omega
    let x : Fin n × Fin m := (⟨n - 2, by omega⟩, v.2)
    have hnx : ¬ isGridBoundary x := by rw [isGridBoundary_iff]; simp [x]; omega
    have hadjx : (rectGridGraph n m).Adj v x := by
      rw [rectGridGraph_adj_iff]; right; simp [x]; omega
    exact ⟨x, hadjx, (hcase huv.symm hu hnx hadjx).symm, (hcase hvz hz hnx hadjx).symm, hnx⟩
  · have hv1_pos : 0 < v.1.val := by split_ifs at hdeg <;> omega
    have hv1_lt : v.1.val + 1 < n := by split_ifs at hdeg <;> omega
    let x : Fin n × Fin m := (v.1, ⟨1, by omega⟩)
    have hnx : ¬ isGridBoundary x := by rw [isGridBoundary_iff]; simp [x]; omega
    have hadjx : (rectGridGraph n m).Adj v x := by rw [rectGridGraph_adj_iff]; left; simp [x, hv2]
    exact ⟨x, hadjx, (hcase huv.symm hu hnx hadjx).symm, (hcase hvz hz hnx hadjx).symm, hnx⟩
  · have hv1_pos : 0 < v.1.val := by split_ifs at hdeg <;> omega
    have hv1_lt : v.1.val + 1 < n := by split_ifs at hdeg <;> omega
    let x : Fin n × Fin m := (v.1, ⟨m - 2, by omega⟩)
    have hnx : ¬ isGridBoundary x := by rw [isGridBoundary_iff]; simp [x]; omega
    have hadjx : (rectGridGraph n m).Adj v x := by rw [rectGridGraph_adj_iff]; left; simp [x]; omega
    exact ⟨x, hadjx, (hcase huv.symm hu hnx hadjx).symm, (hcase hvz hz hnx hadjx).symm, hnx⟩

/-- Whenever `3 ≤ n` and `3 ≤ m`, `rectGridGraph n m` admits a minimum $3$-percolating finset `S`
satisfying `NoThreeConsecNonCornerBoundary (S : Set _)`. -/
theorem exists_isMinPercolatingSet_no_three_consec_nonCorner_boundary {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ S : Finset (Fin n × Fin m),
      IsMinPercolatingSet (rectGridGraph n m) 3 (S : Set (Fin n × Fin m)) ∧
        NoThreeConsecNonCornerBoundary (S : Set (Fin n × Fin m)) := by
  classical
  let bCount : Finset (Fin n × Fin m) → ℕ :=
    fun S ↦ (S.filter fun v ↦ isGridBoundary v).card
  let minSets : Finset (Finset (Fin n × Fin m)) :=
    Finset.univ.filter fun S ↦ IsMinPercolatingSet (rectGridGraph n m) 3 (S : Set _)
  have hne : minSets.Nonempty := by
    obtain ⟨S₀, hS₀p, hS₀c⟩ :=
      exists_isPercolatingSet_card_eq_percolationNumber (rectGridGraph n m) 3
    refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [isMinPercolatingSet_iff]
    exact ⟨hS₀p, by simpa using hS₀c⟩
  obtain ⟨S, hSmin, hSbest⟩ := Finset.exists_min_image minSets bCount hne
  have hS : IsMinPercolatingSet (rectGridGraph n m) 3 (S : Set _) :=
    (Finset.mem_filter.mp hSmin).2
  refine ⟨S, hS, ?_⟩
  intro u v z huz hu hv hz huv hvz hdeg ⟨huS, hvS, hzS⟩
  obtain ⟨x, hadjx, hxu, hxz, hnx⟩ :=
    exists_inward_nonBoundary_of_degree_three hn hm hu hz huv hvz hdeg
  have hne_vu : v ≠ u := huv.symm.ne
  have hne_vz : v ≠ z := hvz.ne
  have hx_not_in : x ∉ S := by
    intro hxS
    let S₀ := S.erase v
    have hS₀_sub :
        (S : Set (Fin n × Fin m)) ⊆ percolationClosure (rectGridGraph n m) 3 (S₀ : Set _) := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv
        exact mem_percolationClosure_of_three_neighbors huz hxu.symm hxz.symm huv.symm hvz hadjx
          (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S₀, hne_vu.symm, huS]))
          (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S₀, hne_vz.symm, hzS]))
          (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S₀, hadjx.symm.ne, hxS]))
      · exact subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S₀, hwv, hw])
    have hS₀_perc : IsPercolatingSet (rectGridGraph n m) 3 (S₀ : Set _) :=
      hS.isPercolatingSet.of_subset_percolationClosure hS₀_sub
    have hle := percolationNumber_le_of_isPercolatingSet hS₀_perc
    have hcard_lt : S₀.card < S.card := Finset.card_erase_lt_of_mem hvS
    have hScard : S.card = percolationNumber (rectGridGraph n m) 3 := by
      simpa using hS.ncard_eq
    omega
  let S' := insert x (S.erase v)
  have hS'_sub :
      (S : Set (Fin n × Fin m)) ⊆ percolationClosure (rectGridGraph n m) 3 (S' : Set _) := by
    intro w hw
    by_cases hwv : w = v
    · subst hwv
      exact mem_percolationClosure_of_three_neighbors huz hxu.symm hxz.symm huv.symm hvz hadjx
        (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S', hne_vu.symm, huS]))
        (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S', hne_vz.symm, hzS]))
        (subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S']))
    · exact subset_percolationClosure (rectGridGraph n m) 3 _ (by simp [S', hwv, hw])
  have hS'_perc : IsPercolatingSet (rectGridGraph n m) 3 (S' : Set _) :=
    hS.isPercolatingSet.of_subset_percolationClosure hS'_sub
  have hS'_card : S'.card = S.card := by
    rw [Finset.card_insert_of_notMem (by simp [hx_not_in]), Finset.card_erase_add_one hvS]
  have hS'_min : S' ∈ minSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isMinPercolatingSet_iff]
    exact ⟨hS'_perc, by simpa [hS'_card] using hS.ncard_eq⟩
  have hflt : S'.filter (fun w ↦ isGridBoundary w) =
      (S.filter fun w ↦ isGridBoundary w).erase v := by
    ext w
    simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hwv, hwS⟩, hbw⟩
      · exact (hnx hbw).elim
      · exact ⟨hwv, hwS, hbw⟩
    · rintro ⟨hwv, hwS, hbw⟩
      exact ⟨Or.inr ⟨hwv, hwS⟩, hbw⟩
  have hlt_b : bCount S' < bCount S := by
    dsimp only [bCount]
    rw [hflt]
    exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hvS, hv⟩)
  exact not_le_of_gt hlt_b (hSbest S' hS'_min)

/-- Exact $3$-percolation number of `rectGridGraph 2 3`: $m(P_2 \mathbin{\square} P_3, 3) = 5$. -/
theorem percolationNumber_rectGridGraph_two_three :
    percolationNumber (rectGridGraph 2 3) 3 = 5 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)}
    have hperc : IsPercolatingSet (rectGridGraph 2 3) 3 (S : Set _) := by
      rw [isPercolatingSet_iff]
      refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
      rcases w with ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S])
      · exact subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S])
      · exact subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S])
      · exact subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S])
      · refine mem_percolationClosure_of_three_neighbors
          (w₁ := (0, 1)) (w₂ := (1, 0)) (w₃ := (1, 2))
          (by decide) (by decide) (by decide)
          (by rw [rectGridGraph_adj_iff]; right; decide)
          (by rw [rectGridGraph_adj_iff]; left; decide)
          (by rw [rectGridGraph_adj_iff]; left; decide)
          (subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S]))
          (subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S]))
          (subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S]))
      · exact subset_percolationClosure (rectGridGraph 2 3) 3 _ (by simp [S])
    have hcard : S.card = 5 := by decide
    exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq hcard
  · refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
    have hc00 : ((0 : Fin 2), (0 : Fin 3)) ∈ A :=
      isGridCorner_mem_of_isPercolatingSet
        (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hA
    have hc02 : ((0 : Fin 2), (2 : Fin 3)) ∈ A :=
      isGridCorner_mem_of_isPercolatingSet
        (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hA
    have hc10 : ((1 : Fin 2), (0 : Fin 3)) ∈ A :=
      isGridCorner_mem_of_isPercolatingSet
        (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hA
    have hc12 : ((1 : Fin 2), (2 : Fin 3)) ∈ A :=
      isGridCorner_mem_of_isPercolatingSet
        (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hA
    have hmid : ((0 : Fin 2), (1 : Fin 3)) ∈ A ∨ ((1 : Fin 2), (1 : Fin 3)) ∈ A :=
      mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (by rw [rectGridGraph_adj_iff]; right; decide)
        (by simp) (by simp) hA
    rcases hmid with h01 | h11
    · have hsub : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)} : Finset (Fin 2 × Fin 3)) ⊆
          (Set.toFinite A).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Set.Finite.mem_toFinset]
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h5 : ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)} : Finset (Fin 2 × Fin 3)).card = 5 := by
        decide
      rw [Set.ncard_eq_toFinset_card A (Set.toFinite A)]
      exact h5 ▸ Finset.card_le_card hsub
    · have hsub : ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)} : Finset (Fin 2 × Fin 3)) ⊆
          (Set.toFinite A).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Set.Finite.mem_toFinset]
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h5 : ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)} : Finset (Fin 2 × Fin 3)).card = 5 := by
        decide
      rw [Set.ncard_eq_toFinset_card A (Set.toFinite A)]
      exact h5 ▸ Finset.card_le_card hsub

/-- **Sharpness of `3 ≤ n, 3 ≤ m` on `rectGridGraph 2 3`**: every minimum $3$-percolating set of
`rectGridGraph 2 3` contains three consecutive collinear boundary vertices centered at a degree-$3$
vertex, refuting any extension of `exists_isMinPercolatingSet_no_three_consec_nonCorner_boundary`
to width `2`. -/
theorem not_exists_min_two_three_no_consec_boundary :
    ¬ ∃ S : Finset (Fin 2 × Fin 3),
      IsMinPercolatingSet (rectGridGraph 2 3) 3 (S : Set (Fin 2 × Fin 3)) ∧
        NoThreeConsecCollinearBoundary (S : Set (Fin 2 × Fin 3)) := by
  rintro ⟨S, hSmin, hcol⟩
  have hS := hSmin.isPercolatingSet
  have hc00 : ((0 : Fin 2), (0 : Fin 3)) ∈ (S : Set (Fin 2 × Fin 3)) :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hS
  have hc02 : ((0 : Fin 2), (2 : Fin 3)) ∈ (S : Set (Fin 2 × Fin 3)) :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hS
  have hc10 : ((1 : Fin 2), (0 : Fin 3)) ∈ (S : Set (Fin 2 × Fin 3)) :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hS
  have hc12 : ((1 : Fin 2), (2 : Fin 3)) ∈ (S : Set (Fin 2 × Fin 3)) :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_def, degree_rectGridGraph]; decide) hS
  rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := ((0 : Fin 2), (1 : Fin 3))) (v := ((1 : Fin 2), (1 : Fin 3)))
      (by rw [rectGridGraph_adj_iff]; right; decide) (by simp) (by simp) hS with h01 | h11
  · exact hcol.1 0 0 (by decide) (Or.inl rfl) ⟨hc00, h01, hc02⟩
  · exact hcol.1 1 0 (by decide) (Or.inr rfl) ⟨hc10, h11, hc12⟩

end ThreeConsecutiveBoundary

end PaperLib.Combinatorics.Grid
