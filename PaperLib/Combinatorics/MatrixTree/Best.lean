/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.Combinatorics.MatrixTree.Eulerian

/-!
# Root-Independent Spanning Trees on Balanced Digraphs and the BEST Theorem

Develops root-independent arborescence counts (`arborescenceCount`, `spanningTreeCount`) on
degree-balanced directed multigraphs (`DirectedMultigraph.IsBalanced`), arc multiplicities
(`arcMult`, `arcMultFactorialProd`), canonical
multiplicity-specified directed multigraphs (`ofArcMult`), labeled-arc Eulerian tours
(`EulerianEdgeTour`), and vertex-sequence multi-arc Eulerian walks (`MultiEulerianWalk`,
`multiArcWalkCount`) on finite directed multigraphs permitting both parallel arcs and self-loops,
culminating in the fiber-counting identity (`card_eulerianEdgeTour_eq_mul_arcMultFactorialProd`)
and the de Bruijn–van Aardenne-Ehrenfest–Smith–Tutte (BEST) Theorem
(`IsBalanced.card_eulerianEdgeTour_eq`,
`IsBalanced.card_multiEulerianWalk_mul_arcMultFactorialProd_eq`,
`IsBalanced.card_multiEulerianWalk_cast_eq`).

## Main declarations

- `DirectedMultigraph.arborescenceCount`,
  `DirectedMultigraph.arborescenceCount_cast_int_eq_arborescenceWeightSum`,
  `DirectedMultigraph.arborescenceCount_cast_eq_arborescenceWeightSum`,
  `DirectedMultigraph.det_submatrix_outLaplacianMatrix_one_eq_arborescenceCount`,
  `DirectedMultigraph.IsBalanced.sum_col_outLaplacianMatrix_one`,
  `DirectedMultigraph.IsBalanced.arborescenceCount_eq`,
  `DirectedMultigraph.spanningTreeCount`,
  `DirectedMultigraph.IsBalanced.spanningTreeCount_eq_arborescenceCount`,
  `DirectedMultigraph.IsBalanced.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix`
- `DirectedMultigraph.arcMult`, `DirectedMultigraph.arcMultFactorialProd`,
  `DirectedMultigraph.arcMultFactorialProd_pos`, `DirectedMultigraph.ofArcMult`,
  `DirectedMultigraph.arcMult_ofArcMult`, `DirectedMultigraph.outdeg_ofArcMult`,
  `DirectedMultigraph.indeg_ofArcMult`, `DirectedMultigraph.card_edge_ofArcMult`,
  `DirectedMultigraph.arcMultFactorialProd_ofArcMult`,
  `DirectedMultigraph.outLaplacianMatrix_ofArcMult`
- `DirectedMultigraph.EulerianEdgeTour`, `DirectedMultigraph.MultiEulerianWalk`,
  `DirectedMultigraph.multiArcWalkCount`,
  `DirectedMultigraph.multiArcWalkCount_eq_zero_of_sum_eq_zero`,
  `DirectedMultigraph.multiArcWalkCount_eq_card_of_pos`,
  `DirectedMultigraph.card_eulerianEdgeTour_eq_mul_arcMultFactorialProd`,
  `DirectedMultigraph.IsBalanced.card_eulerianEdgeTour_eq`,
  `DirectedMultigraph.IsBalanced.card_multiEulerianWalk_mul_arcMultFactorialProd_eq`,
  `DirectedMultigraph.IsBalanced.card_multiEulerianWalk_cast_eq`, and
  `IsBalanced.arcMultFactorialProd_div_prod_outdeg_factorial_mul_card_multiEulerianWalk`
- Concrete non-vacuity and sharpness witnesses (`witness_bidirected_two_cycle_best`,
  `witness_double_two_cycle_best`, `witness_two_cycle_self_loop_best`,
  `witness_double_three_cycle_best`, `witness_unbalanced_root_dependence`,
  `witness_isolated_vertex_best_sharpness`)

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Degree Balance, Arc Multiplicities, and Root-Independent Spanning Tree Counts -/

section BalanceAndSpanningTrees

variable {V E R : Type*}

/-- Multiplicity of directed arcs from `u` to `v` in `G` (including self-loops when `u = v`). -/
def arcMult [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (u v : V) : ℕ :=
  ((G.outEdges u).filter (fun e ↦ G.tgt e = v)).card

/-- Definitional expansion of `DirectedMultigraph.arcMult`. -/
theorem arcMult_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (u v : V) :
    G.arcMult u v = ((G.outEdges u).filter (fun e ↦ G.tgt e = v)).card := rfl

/-- `G.arcMult u v` equals the number of edges in `E` with source `u` and target `v`. -/
theorem arcMult_eq_card_filter [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (u v : V) :
    G.arcMult u v = (Finset.univ.filter fun e : E ↦ G.src e = u ∧ G.tgt e = v).card := by
  rw [arcMult_def, outEdges_def, Finset.filter_filter]

/-- Summing `G.arcMult u v` over all targets `v` gives the out-degree `G.outdeg u`. -/
theorem sum_arcMult_right [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (u : V) :
    ∑ v : V, G.arcMult u v = G.outdeg u := by
  simpa [arcMult_def, outdeg_def] using
    (Finset.card_eq_sum_card_fiberwise (f := G.tgt) (s := G.outEdges u) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Summing `G.arcMult u v` over all sources `u` gives the in-degree `G.indeg v`. -/
theorem sum_arcMult_left [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (v : V) :
    ∑ u : V, G.arcMult u v = G.indeg v := by
  have hfib : ∀ u : V, (G.outEdges u).filter (fun e ↦ G.tgt e = v) =
      (G.inEdges v).filter (fun e ↦ G.src e = u) := fun u ↦ by ext e; simp [and_comm]
  simp_rw [arcMult_def, hfib]
  simpa [indeg_def] using
    (Finset.card_eq_sum_card_fiberwise (f := G.src) (s := G.inEdges v) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Summing `G.arcMult u v` over all ordered vertex pairs `(u, v)` gives `Fintype.card E`. -/
theorem sum_sum_arcMult [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    ∑ u : V, ∑ v : V, G.arcMult u v = Fintype.card E := by
  simp_rw [G.sum_arcMult_right, G.sum_outdeg_eq_card]

/-- Entrywise formula for the unweighted outgoing Laplacian `G.outLaplacianMatrix 1` in terms of
`outdeg` and `arcMult`. -/
theorem outLaplacianMatrix_one_apply [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (u v : V) :
    G.outLaplacianMatrix (1 : E → R) u v =
      (if u = v then (G.outdeg u : R) else 0) - (G.arcMult u v : R) := by
  simp [outLaplacianMatrix_apply, outdeg_def, arcMult_def]

/-- Number of `r`-rooted in-arborescences of a finite-edge directed multigraph `G`. -/
noncomputable def arborescenceCount [Fintype E] (G : DirectedMultigraph V E) (r : V) : ℕ :=
  (@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `DirectedMultigraph.arborescenceCount`. -/
theorem arborescenceCount_def [Fintype E] (G : DirectedMultigraph V E) (r : V) :
    G.arborescenceCount r =
      (@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ).card := rfl

/-- Over `ℤ`, casting `G.arborescenceCount r` recovers `G.arborescenceWeightSum (fun _ ↦ 1) r`. -/
theorem arborescenceCount_cast_int_eq_arborescenceWeightSum [Fintype E]
    (G : DirectedMultigraph V E) (r : V) :
    (G.arborescenceCount r : ℤ) = G.arborescenceWeightSum (fun _ ↦ (1 : ℤ)) r :=
  (G.arborescenceWeightSum_one r).symm

/-- Over any commutative ring `R`, casting `G.arborescenceCount r` recovers the unit-weight
arborescence sum `G.arborescenceWeightSum 1 r`. -/
theorem arborescenceCount_cast_eq_arborescenceWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (r : V) :
    (G.arborescenceCount r : R) = G.arborescenceWeightSum (1 : E → R) r := by
  have h := congrArg (Int.castRingHom R) (G.arborescenceCount_cast_int_eq_arborescenceWeightSum r)
  rw [G.arborescenceWeightSum_map _ r (Int.castRingHom R)] at h
  have hcomp : (Int.castRingHom R : ℤ →+* R) ∘ (fun _ : E ↦ (1 : ℤ)) = (1 : E → R) :=
    funext fun _ ↦ map_one (Int.castRingHom R)
  rw [hcomp] at h
  simpa using h

/-- Principal-minor formula for `G.arborescenceCount r` over any commutative ring `R`. -/
theorem det_submatrix_outLaplacianMatrix_one_eq_arborescenceCount
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (r : V) :
    ((G.outLaplacianMatrix (1 : E → R)).submatrix
      (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).det =
      (G.arborescenceCount r : R) := by
  rw [G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum,
    G.arborescenceCount_cast_eq_arborescenceWeightSum]

/-- Every column of the unweighted outgoing Laplacian of a balanced directed multigraph sums to
`0`. -/
theorem IsBalanced.sum_col_outLaplacianMatrix_one [Fintype V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (v : V) :
    ∑ u : V, G.outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u v = 0 := by
  have h1 : (fun _ : E ↦ (1 : ℤ)) = (1 : E → ℤ) := rfl
  rw [h1]
  simp_rw [G.outLaplacianMatrix_one_apply]
  rw [Finset.sum_sub_distrib]
  have hdiag : (∑ u : V, if u = v then (G.outdeg u : ℤ) else 0) = (G.outdeg v : ℤ) := by simp
  have hoff : (∑ u : V, (G.arcMult u v : ℤ)) = (G.indeg v : ℤ) := by
    exact_mod_cast G.sum_arcMult_left v
  rw [hdiag, hoff, hbal v, sub_self]

/-- **Root-independence of arborescence counts on balanced directed multigraphs**: in a balanced
directed multigraph `G` with finitely many edges, every vertex `r` admits the same number of
`r`-rooted in-arborescences. -/
theorem IsBalanced.arborescenceCount_eq [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (r₁ r₂ : V) :
    G.arborescenceCount r₁ = G.arborescenceCount r₂ := by
  by_cases hV : Finite V
  · let _ : Fintype V := Fintype.ofFinite V
    suffices hZ : (G.arborescenceCount r₁ : ℤ) = (G.arborescenceCount r₂ : ℤ) from
      Nat.cast_injective hZ
    rw [G.arborescenceCount_cast_int_eq_arborescenceWeightSum,
      G.arborescenceCount_cast_int_eq_arborescenceWeightSum,
      ← G.adjugate_outLaplacianMatrix (fun _ ↦ (1 : ℤ)) r₂ r₁,
      ← G.adjugate_outLaplacianMatrix (fun _ ↦ (1 : ℤ)) r₂ r₂]
    let M : Matrix V V ℤ := G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))
    have htr : ∀ i j : V, M.adjugate j i = Mᵀ.adjugate i j := fun i j ↦ by
      change (M.adjugate)ᵀ i j = Mᵀ.adjugate i j
      rw [Matrix.adjugate_transpose]
    change M.adjugate r₂ r₁ = M.adjugate r₂ r₂
    rw [htr r₁ r₂, htr r₂ r₂]
    let N : Matrix V V ℤ := Mᵀ.updateRow r₂ (Pi.single r₁ (1 : ℤ) - Pi.single r₂ (1 : ℤ))
    have hdiff : N.det = 0 := by
      have hdet := Matrix.det_updateCol_sum N r₂ (fun _ ↦ (1 : ℤ))
      have hrow0 : ∀ i : V, ∑ j : V, N i j = 0 := fun i ↦ by
        by_cases hi : i = r₂
        · subst hi; simp [N, Matrix.updateRow_self, Finset.sum_sub_distrib, Pi.single_apply]
        · simp only [N, Matrix.updateRow_ne hi, Matrix.transpose_apply]
          exact hbal.sum_col_outLaplacianMatrix_one i
      have hzero : N.updateCol r₂ (fun i ↦ ∑ j : V, (1 : ℤ) • N i j) = N.updateCol r₂ 0 := by
        ext i j
        by_cases hj : j = r₂
        · subst hj; simp only [Matrix.updateCol_self, Pi.zero_apply, one_smul]; exact hrow0 i
        · simp [hj]
      rw [hzero, Matrix.det_eq_zero_of_column_eq_zero r₂ (fun _ ↦ by simp)] at hdet
      simpa using hdet.symm
    have hadd := Matrix.det_updateRow_add Mᵀ r₂
      (Pi.single r₁ (1 : ℤ) - Pi.single r₂ (1 : ℤ)) (Pi.single r₂ (1 : ℤ))
    rw [sub_add_cancel, hdiff, zero_add] at hadd
    rw [Matrix.adjugate_apply, hadd, ← Matrix.adjugate_apply]
  · have hzero : ∀ r : V, G.arborescenceCount r = 0 := fun r ↦ by
      classical
      rw [arborescenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T _ hT
      refine hV (Finite.of_injective
        (fun v : V ↦ if hv : v = r then (none : Option T) else
          some ⟨Classical.choose (hT.2.1 v hv).exists,
            (Classical.choose_spec (hT.2.1 v hv).exists).1⟩) fun u v huv ↦ ?_)
      by_cases hu : u = r <;> by_cases hv : v = r
      · exact hu.trans hv.symm
      · simp [hu, hv] at huv
      · simp [hu, hv] at huv
      · simp only [hu, hv, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at huv
        rw [← (Classical.choose_spec (hT.2.1 u hu).exists).2,
          ← (Classical.choose_spec (hT.2.1 v hv).exists).2, huv]
    rw [hzero r₁, hzero r₂]

/-- Root-independent spanning tree (in-arborescence) count of a finite directed multigraph `G`
(`1` when `V` is empty, and `G.arborescenceCount r` for an arbitrary vertex `r` when `V` is
nonempty; independent of `r` whenever `G` is balanced). -/
noncomputable def spanningTreeCount [Fintype E] (G : DirectedMultigraph V E) : ℕ :=
  @dite _ (Nonempty V) (Classical.propDecidable _)
    (fun h ↦ G.arborescenceCount (Classical.choice h)) (fun _ ↦ 1)

/-- Definitional expansion of `DirectedMultigraph.spanningTreeCount`. -/
theorem spanningTreeCount_def [Fintype E] (G : DirectedMultigraph V E) :
    G.spanningTreeCount =
      @dite _ (Nonempty V) (Classical.propDecidable _)
        (fun h ↦ G.arborescenceCount (Classical.choice h)) (fun _ ↦ 1) := rfl

@[simp]
theorem spanningTreeCount_of_isEmpty [Fintype E] [IsEmpty V]
    (G : DirectedMultigraph V E) :
    G.spanningTreeCount = 1 := by
  simp [spanningTreeCount]

/-- For a balanced finite directed multigraph `G`, `G.spanningTreeCount` coincides with
`G.arborescenceCount r` for every root vertex `r : V`. -/
theorem IsBalanced.spanningTreeCount_eq_arborescenceCount
    [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (r : V) :
    G.spanningTreeCount = G.arborescenceCount r := by
  have hne : Nonempty V := ⟨r⟩
  simp only [spanningTreeCount, hne, ↓reduceDIte]
  exact hbal.arborescenceCount_eq (Classical.choice hne) r

/-- Over any commutative ring `R`, casting `G.spanningTreeCount` on a balanced finite directed
multigraph equals the `(r, r)`-deleted minor determinant of `G.outLaplacianMatrix 1` for every
`r : V`. -/
theorem IsBalanced.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (r : V) :
    (G.spanningTreeCount : R) =
      ((G.outLaplacianMatrix (1 : E → R)).submatrix
        (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).det := by
  rw [hbal.spanningTreeCount_eq_arborescenceCount r,
    G.det_submatrix_outLaplacianMatrix_one_eq_arborescenceCount r]

end BalanceAndSpanningTrees

/-! ### Arc Multiplicity Factorial Products and Canonical Multiplicity Digraph `ofArcMult` -/

section ArcMultAndCanonicalDigraph

variable {V E R : Type*}

/-- Product of `(G.arcMult u v)!` over all ordered vertex pairs `(u, v) ∈ V × V`. -/
def arcMultFactorialProd [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : ℕ :=
  ∏ u : V, ∏ v : V, (G.arcMult u v).factorial

/-- Definitional expansion of `DirectedMultigraph.arcMultFactorialProd`. -/
theorem arcMultFactorialProd_def [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    G.arcMultFactorialProd = ∏ u : V, ∏ v : V, (G.arcMult u v).factorial := rfl

/-- `G.arcMultFactorialProd` is nonzero for every finite directed multigraph `G`. -/
theorem arcMultFactorialProd_ne_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    G.arcMultFactorialProd ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _

/-- `G.arcMultFactorialProd` is strictly positive for every finite directed multigraph `G`. -/
theorem arcMultFactorialProd_pos [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    0 < G.arcMultFactorialProd :=
  Nat.pos_of_ne_zero G.arcMultFactorialProd_ne_zero

/-- Canonical directed multigraph on vertex type `V` having `m u v` labeled arcs `u → v` for each
ordered pair `(u, v) : V × V` (including `m u u` self-loops at each `u`). -/
def ofArcMult (m : V → V → ℕ) :
    DirectedMultigraph V (Σ p : V × V, Fin (m p.1 p.2)) where
  src x := x.1.1
  tgt x := x.1.2

/-- Definitional expansion of `DirectedMultigraph.ofArcMult`. -/
theorem ofArcMult_def (m : V → V → ℕ) :
    ofArcMult m = ⟨fun x ↦ x.1.1, fun x ↦ x.1.2⟩ := rfl

@[simp, grind =]
theorem ofArcMult_src (m : V → V → ℕ) (x : Σ p : V × V, Fin (m p.1 p.2)) :
    (ofArcMult m).src x = x.1.1 := rfl

@[simp, grind =]
theorem ofArcMult_tgt (m : V → V → ℕ) (x : Σ p : V × V, Fin (m p.1 p.2)) :
    (ofArcMult m).tgt x = x.1.2 := rfl

@[simp]
theorem arcMult_ofArcMult [Fintype V] [DecidableEq V] (m : V → V → ℕ) (u v : V) :
    (ofArcMult m).arcMult u v = m u v := by
  rw [arcMult_eq_card_filter]
  have hbij : (Finset.univ : Finset (Fin (m u v))).card =
      (Finset.univ.filter fun e : Σ p : V × V, Fin (m p.1 p.2) ↦
        (ofArcMult m).src e = u ∧ (ofArcMult m).tgt e = v).card := by
    refine Finset.card_bij
      (fun (i : Fin (m u v)) _ ↦ (⟨(u, v), i⟩ : Σ p : V × V, Fin (m p.1 p.2)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
      (fun i₁ _ i₂ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      (fun x hx ↦ ?_)
    rcases x with ⟨⟨u', v'⟩, i⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨rfl, rfl⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩
  simpa using hbij.symm

@[simp]
theorem outdeg_ofArcMult [Fintype V] [DecidableEq V] (m : V → V → ℕ) (u : V) :
    (ofArcMult m).outdeg u = ∑ v : V, m u v := by
  rw [← (ofArcMult m).sum_arcMult_right u]; simp

@[simp]
theorem indeg_ofArcMult [Fintype V] [DecidableEq V] (m : V → V → ℕ) (v : V) :
    (ofArcMult m).indeg v = ∑ u : V, m u v := by
  rw [← (ofArcMult m).sum_arcMult_left v]; simp

/-- Total number of edges in `ofArcMult m`. -/
theorem card_edge_ofArcMult [Fintype V] (m : V → V → ℕ) :
    Fintype.card (Σ p : V × V, Fin (m p.1 p.2)) = ∑ u : V, ∑ v : V, m u v := by
  simp [Fintype.sum_prod_type]

@[simp]
theorem arcMultFactorialProd_ofArcMult [Fintype V] [DecidableEq V] (m : V → V → ℕ) :
    (ofArcMult m).arcMultFactorialProd = ∏ u : V, ∏ v : V, (m u v).factorial := by
  simp [arcMultFactorialProd_def]

theorem outLaplacianMatrix_ofArcMult [Fintype V] [DecidableEq V] [CommRing R]
    (m : V → V → ℕ) (u v : V) :
    (ofArcMult m).outLaplacianMatrix (1 : (Σ p : V × V, Fin (m p.1 p.2)) → R) u v =
      (if u = v then ∑ w : V, (m u w : R) else 0) - (m u v : R) := by
  rw [(ofArcMult m).outLaplacianMatrix_one_apply]; simp

theorem isBalanced_ofArcMult_iff [Fintype V] [DecidableEq V] (m : V → V → ℕ) :
    (ofArcMult m).IsBalanced ↔ ∀ v : V, ∑ u : V, m u v = ∑ w : V, m v w := by
  simp [isBalanced_iff]

end ArcMultAndCanonicalDigraph

/-! ### Labeled-Arc Eulerian Tours, Multi-Arc Eulerian Walks, and the Fiber Lemma -/

section EulerianToursAndWalks

variable {V E : Type*}

/-- Labeled-arc Eulerian tours of `G`: bijections `σ : Fin m ≃ E` (with `m = Fintype.card E ≥ 1`)
such that the target of each arc `σ t` equals the source of the cyclically next arc
`σ ((t + 1) mod m)`. -/
def EulerianEdgeTour [Fintype E] (G : DirectedMultigraph V E) : Type _ :=
  { σ : Fin (Fintype.card E) ≃ E //
    1 ≤ Fintype.card E ∧
    ∀ t : Fin (Fintype.card E),
      G.tgt (σ t) = G.src (σ ⟨(t.val + 1) % Fintype.card E, Nat.mod_lt _ t.pos⟩) }

/-- Definitional expansion of `DirectedMultigraph.EulerianEdgeTour`. -/
theorem eulerianEdgeTour_def [Fintype E] (G : DirectedMultigraph V E) :
    G.EulerianEdgeTour =
      { σ : Fin (Fintype.card E) ≃ E //
        1 ≤ Fintype.card E ∧
        ∀ t : Fin (Fintype.card E),
          G.tgt (σ t) = G.src (σ ⟨(t.val + 1) % Fintype.card E, Nat.mod_lt _ t.pos⟩) } :=
  rfl

/-- Canonical `Fintype` instance on `G.EulerianEdgeTour`. -/
noncomputable instance instFintypeEulerianEdgeTour [Fintype E]
    (G : DirectedMultigraph V E) : Fintype G.EulerianEdgeTour :=
  Fintype.ofInjective (fun τ : G.EulerianEdgeTour ↦ (τ.val : Fin (Fintype.card E) → E))
    (fun _ _ h ↦ Subtype.ext (Equiv.ext (congrFun h)))

/-- Multi-arc closed Eulerian vertex walks of `G`: closed vertex sequences
`w : Fin (m + 1) → V` (with `m = Fintype.card E ≥ 1` and `w 0 = w (Fin.last m)`) traversing
each ordered pair `(u, v)` consecutively exactly `G.arcMult u v` times. -/
def MultiEulerianWalk [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) : Type _ :=
  { w : Fin (Fintype.card E + 1) → V //
    1 ≤ Fintype.card E ∧
    w 0 = w (Fin.last (Fintype.card E)) ∧
    ∀ u v : V,
      (Finset.univ.filter fun t : Fin (Fintype.card E) ↦
        w t.castSucc = u ∧ w t.succ = v).card = G.arcMult u v }

/-- Definitional expansion of `DirectedMultigraph.MultiEulerianWalk`. -/
theorem multiEulerianWalk_def [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    G.MultiEulerianWalk =
      { w : Fin (Fintype.card E + 1) → V //
        1 ≤ Fintype.card E ∧
        w 0 = w (Fin.last (Fintype.card E)) ∧
        ∀ u v : V,
          (Finset.univ.filter fun t : Fin (Fintype.card E) ↦
            w t.castSucc = u ∧ w t.succ = v).card = G.arcMult u v } :=
  rfl

/-- Canonical computable `Fintype` instance on `G.MultiEulerianWalk`. -/
instance instFintypeMultiEulerianWalk [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : Fintype G.MultiEulerianWalk :=
  Subtype.fintype _

/-- Number of closed multi-arc Eulerian vertex walks on `V` realizing the arc multiplicity matrix
`m : V → V → ℕ`. -/
def multiArcWalkCount [Fintype V] [DecidableEq V] (m : V → V → ℕ) : ℕ :=
  Fintype.card (ofArcMult m).MultiEulerianWalk

/-- Definitional expansion of `DirectedMultigraph.multiArcWalkCount`. -/
theorem multiArcWalkCount_def [Fintype V] [DecidableEq V] (m : V → V → ℕ) :
    multiArcWalkCount m = Fintype.card (ofArcMult m).MultiEulerianWalk := rfl

/-- When the total arc count `∑ u, ∑ v, m u v` is `0`, `multiArcWalkCount m = 0`. -/
theorem multiArcWalkCount_eq_zero_of_sum_eq_zero [Fintype V] [DecidableEq V]
    {m : V → V → ℕ} (h0 : ∑ u : V, ∑ v : V, m u v = 0) :
    multiArcWalkCount m = 0 := by
  have hcard : Fintype.card (Σ p : V × V, Fin (m p.1 p.2)) = 0 := by
    rw [card_edge_ofArcMult, h0]
  have _ : IsEmpty (ofArcMult m).MultiEulerianWalk := ⟨fun w ↦ by have := w.property.1; omega⟩
  exact Fintype.card_eq_zero

/-- When `L := ∑ u, ∑ v, m u v ≥ 1`, `multiArcWalkCount m` equals the cardinality of closed
vertex sequences `w : Fin (L + 1) → V` traversing each `(u, v)` consecutively `m u v` times. -/
theorem multiArcWalkCount_eq_card_of_pos [Fintype V] [DecidableEq V]
    {m : V → V → ℕ} (hL : 1 ≤ ∑ u : V, ∑ v : V, m u v) :
    multiArcWalkCount m =
      Fintype.card
        { w : Fin ((∑ u : V, ∑ v : V, m u v) + 1) → V //
          w 0 = w (Fin.last (∑ u : V, ∑ v : V, m u v)) ∧
          ∀ u v : V,
            (Finset.univ.filter fun t : Fin (∑ u : V, ∑ v : V, m u v) ↦
              w t.castSucc = u ∧ w t.succ = v).card = m u v } := by
  rw [multiArcWalkCount_def]
  have hcard : Fintype.card (Σ p : V × V, Fin (m p.1 p.2)) = ∑ u : V, ∑ v : V, m u v :=
    card_edge_ofArcMult m
  have hbij_fin : ∀ {a b : ℕ} (hab : a = b) (f : Fin (b + 1) → V) (u v : V),
      (Finset.univ.filter fun t : Fin a ↦
        (f ∘ finCongr (congrArg (· + 1) hab)) t.castSucc = u ∧
        (f ∘ finCongr (congrArg (· + 1) hab)) t.succ = v).card =
      (Finset.univ.filter fun t : Fin b ↦ f t.castSucc = u ∧ f t.succ = v).card := by
    intro a b hab f u v; subst hab; rfl
  refine Fintype.card_congr
    { toFun := fun ⟨w, _, hw0, hwm⟩ ↦
        ⟨w ∘ finCongr (congrArg (· + 1) hcard.symm), by simpa [Fin.ext_iff] using hw0,
          fun u v ↦ (hbij_fin hcard.symm w u v).trans ((hwm u v).trans (arcMult_ofArcMult m u v))⟩
      invFun := fun ⟨w, hw0, hwm⟩ ↦
        ⟨w ∘ finCongr (congrArg (· + 1) hcard), hcard ▸ hL, by simpa [Fin.ext_iff] using hw0,
          fun u v ↦ (hbij_fin hcard w u v).trans ((hwm u v).trans (arcMult_ofArcMult m u v).symm)⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp) }

private def tourToWalkFn [Fintype E] (G : DirectedMultigraph V E)
    (σ : Fin (Fintype.card E) ≃ E) (hm : 1 ≤ Fintype.card E) (i : Fin (Fintype.card E + 1)) : V :=
  if hi : i.val < Fintype.card E then G.src (σ ⟨i.val, hi⟩) else G.src (σ ⟨0, hm⟩)

private theorem tourToWalkFn_castSucc [Fintype E] (G : DirectedMultigraph V E)
    (σ : Fin (Fintype.card E) ≃ E) (hm : 1 ≤ Fintype.card E) (t : Fin (Fintype.card E)) :
    tourToWalkFn G σ hm t.castSucc = G.src (σ t) := by
  simp [tourToWalkFn, t.isLt]

private theorem tourToWalkFn_succ [Fintype E] (G : DirectedMultigraph V E)
    {σ : Fin (Fintype.card E) ≃ E} (hm : 1 ≤ Fintype.card E)
    (hstep : ∀ t : Fin (Fintype.card E),
      G.tgt (σ t) = G.src (σ ⟨(t.val + 1) % Fintype.card E, Nat.mod_lt _ t.pos⟩))
    (t : Fin (Fintype.card E)) :
    tourToWalkFn G σ hm t.succ = G.tgt (σ t) := by
  rw [hstep t]
  by_cases hlt : t.val + 1 < Fintype.card E
  · simp only [tourToWalkFn, Fin.val_succ, hlt, ↓reduceDIte]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  · have heq : t.val + 1 = Fintype.card E := by have := t.isLt; omega
    simp only [tourToWalkFn, Fin.val_succ, hlt, ↓reduceDIte]
    congr 2; exact Fin.ext (by simp [heq])

private def tourToWalk [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (τ : G.EulerianEdgeTour) : G.MultiEulerianWalk :=
  ⟨tourToWalkFn G τ.val τ.property.1, τ.property.1, by simp [tourToWalkFn, show 0 < Fintype.card E
      from τ.property.1],
    fun u v ↦ by
      simp_rw [tourToWalkFn_castSucc, tourToWalkFn_succ G τ.property.1 τ.property.2]
      rw [G.arcMult_eq_card_filter]
      exact Finset.card_bij (fun t _ ↦ τ.val t)
        (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h ↦ τ.val.injective h)
        (fun e he ↦ ⟨τ.val.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp he).2⟩, τ.val.apply_symm_apply e⟩)⟩

private def tourFiberEquiv [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (wfn : Fin (Fintype.card E + 1) → V) (hw1 : 1 ≤ Fintype.card E)
    (hw0 : wfn 0 = wfn (Fin.last (Fintype.card E)))
    (hwm : ∀ u v : V, (Finset.univ.filter fun t : Fin (Fintype.card E) ↦
      wfn t.castSucc = u ∧ wfn t.succ = v).card = G.arcMult u v) :
    { τ : G.EulerianEdgeTour // G.tourToWalk τ = ⟨wfn, hw1, hw0, hwm⟩ } ≃
      { σ : Fin (Fintype.card E) ≃ E //
        ∀ t : Fin (Fintype.card E), (G.src (σ t), G.tgt (σ t)) = (wfn t.castSucc, wfn t.succ) } :=
  { toFun := fun ⟨⟨σ, hm, hstep⟩, hτ⟩ ↦ ⟨σ, fun t ↦ by
      have hw : tourToWalkFn G σ hm = wfn := congrArg Subtype.val hτ
      exact Prod.ext ((tourToWalkFn_castSucc G σ hm t).symm.trans (congrFun hw t.castSucc))
        ((tourToWalkFn_succ G hm hstep t).symm.trans (congrFun hw t.succ))⟩
    invFun := fun ⟨σ, hσ⟩ ↦
      ⟨⟨σ, hw1, fun t ↦ by
        let t' : Fin (Fintype.card E) := ⟨(t.val + 1) % Fintype.card E, Nat.mod_lt _ t.pos⟩
        rw [(Prod.mk.inj (hσ t)).2, (Prod.mk.inj (hσ t')).1]
        by_cases hlt : t.val + 1 < Fintype.card E
        · congr 1; exact Fin.ext (by dsimp only [t']; exact (Nat.mod_eq_of_lt hlt).symm)
        · have heq : t.val + 1 = Fintype.card E := by have := t.isLt; omega
          rw [show t'.castSucc = 0 from Fin.ext (by simp [t', heq]),
            show t.succ = Fin.last (Fintype.card E) from Fin.ext (by simp [heq]), hw0]⟩,
      Subtype.ext (funext fun i ↦ by
        by_cases hi : i.val < Fintype.card E
        · simpa [tourToWalk, tourToWalkFn, hi] using (Prod.mk.inj (hσ ⟨i.val, hi⟩)).1
        · have hilast : i = Fin.last (Fintype.card E) := Fin.ext (by simp; have := i.isLt; omega)
          subst hilast
          have hsrc0 := (Prod.mk.inj (hσ ⟨0, hw1⟩)).1
          have hcast0 : (⟨0, hw1⟩ : Fin (Fintype.card E)).castSucc = 0 := rfl
          rw [hcast0, hw0] at hsrc0; simpa [tourToWalk, tourToWalkFn] using hsrc0)⟩
    left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }

private def fiberPreservingEquiv {α β γ : Type*} (f : α → β) (g : γ → β) :
    { σ : α ≃ γ // ∀ a, g (σ a) = f a } ≃
      ∀ b : β, { a : α // f a = b } ≃ { c : γ // g c = b } where
  toFun σ b :=
    { toFun := fun a ↦ ⟨σ.val a.val, (σ.property a.val).trans a.property⟩
      invFun := fun c ↦ ⟨σ.val.symm c.val, by rw [← σ.property, σ.val.apply_symm_apply, c.property]⟩
      left_inv := fun a ↦ Subtype.ext (σ.val.symm_apply_apply a.val)
      right_inv := fun c ↦ Subtype.ext (σ.val.apply_symm_apply c.val) }
  invFun φ :=
    ⟨{ toFun := fun a ↦ (φ (f a) ⟨a, rfl⟩).val, invFun := fun c ↦ ((φ (g c)).symm ⟨c, rfl⟩).val
       left_inv := fun a ↦ by
         dsimp only; have htr : ∀ {c : γ} {b₂ : β} (hb : g c = b₂),
             ((φ (g c)).symm ⟨c, rfl⟩).val = ((φ b₂).symm ⟨c, hb⟩).val := by rintro _ _ rfl; rfl
         rw [htr (φ (f a) ⟨a, rfl⟩).property]; simp
       right_inv := fun c ↦ by
         dsimp only; have htr : ∀ {a : α} {b₂ : β} (hb : f a = b₂),
             (φ (f a) ⟨a, rfl⟩).val = (φ b₂ ⟨a, hb⟩).val := by rintro _ _ rfl; rfl
         rw [htr ((φ (g c)).symm ⟨c, rfl⟩).property]; simp }, fun a ↦ (φ (f a) ⟨a, rfl⟩).property⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv φ := funext fun b ↦ Equiv.ext fun ⟨a, ha⟩ ↦ by subst ha; rfl

private theorem card_fiberPreservingEquiv {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : γ → β)
    (hcard : ∀ b : β, (Finset.univ.filter fun a ↦ f a = b).card =
      (Finset.univ.filter fun c ↦ g c = b).card) :
    Fintype.card { σ : α ≃ γ // ∀ a, g (σ a) = f a } =
      ∏ b : β, ((Finset.univ.filter fun c ↦ g c = b).card).factorial := by
  rw [Fintype.card_congr (fiberPreservingEquiv f g), Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hXY : Fintype.card { a : α // f a = b } = Fintype.card { c : γ // g c = b } := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard b]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hXY) (Equiv.refl _)),
    Fintype.card_perm, Fintype.card_subtype]

/-- **Eulerian Tour Fiber Lemma**: forgetting arc identities maps `G.EulerianEdgeTour` onto
`G.MultiEulerianWalk` with uniform fibers of cardinality `G.arcMultFactorialProd`, so
`Fintype.card G.EulerianEdgeTour = Fintype.card G.MultiEulerianWalk * G.arcMultFactorialProd`. -/
theorem card_eulerianEdgeTour_eq_mul_arcMultFactorialProd
    [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) :
    Fintype.card G.EulerianEdgeTour =
      Fintype.card G.MultiEulerianWalk * G.arcMultFactorialProd := by
  classical
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv G.tourToWalk).symm, Fintype.card_sigma]
  have hfib : ∀ w : G.MultiEulerianWalk,
      Fintype.card { τ : G.EulerianEdgeTour // G.tourToWalk τ = w } =
        G.arcMultFactorialProd := fun ⟨wfn, hw1, hw0, hwm⟩ ↦ by
    rw [Fintype.card_congr (G.tourFiberEquiv wfn hw1 hw0 hwm)]
    have h2 : ∀ u v : V, (Finset.univ.filter fun e : E ↦ (G.src e, G.tgt e) = (u, v)).card =
        G.arcMult u v := fun u v ↦ by
      rw [G.arcMult_eq_card_filter]; exact congrArg Finset.card (by ext e; simp [Prod.ext_iff])
    have hf := card_fiberPreservingEquiv
      (fun t : Fin (Fintype.card E) ↦ (wfn t.castSucc, wfn t.succ)) (fun e : E ↦ (G.src e, G.tgt e))
      (fun ⟨u, v⟩ ↦ by
        rw [h2 u v, ← hwm u v]; exact congrArg Finset.card (by ext t; simp [Prod.ext_iff]))
    refine (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans (hf.trans ?_)
    rw [Fintype.prod_prod_type, G.arcMultFactorialProd_def]
    exact Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun v _ ↦ by rw [h2 u v]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end EulerianToursAndWalks

/-! ### Rotor-Router Bijection and the BEST Theorem -/

section BestTheorem

variable {V E : Type*}

private def pinnedEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) :
    { f : α ≃ β // f a₀ = b₀ } ≃ ({ a : α // a ≠ a₀ } ≃ { b : β // b ≠ b₀ }) where
  toFun f :=
    { toFun := fun a ↦ ⟨f.val a.val, fun h ↦ a.property (f.val.injective (h.trans f.property.symm))⟩
      invFun := fun b ↦ ⟨f.val.symm b.val, fun h ↦ b.property
          (by rw [← f.val.apply_symm_apply b.val, h, f.property])⟩
      left_inv := fun a ↦ Subtype.ext (f.val.symm_apply_apply a.val)
      right_inv := fun b ↦ Subtype.ext (f.val.apply_symm_apply b.val) }
  invFun g :=
    ⟨{ toFun := fun a ↦ if ha : a = a₀ then b₀ else (g ⟨a, ha⟩).val
       invFun := fun b ↦ if hb : b = b₀ then a₀ else (g.symm ⟨b, hb⟩).val
       left_inv := fun a ↦ by
         by_cases ha : a = a₀ <;> [subst ha; skip]
         · simp
         · simp only [ha, ↓reduceDIte, (g ⟨a, ha⟩).property]
           exact congrArg Subtype.val (g.symm_apply_apply ⟨a, ha⟩)
       right_inv := fun b ↦ by
         by_cases hb : b = b₀ <;> [subst hb; skip]
         · simp
         · simp only [hb, ↓reduceDIte, (g.symm ⟨b, hb⟩).property]
           exact congrArg Subtype.val (g.apply_symm_apply ⟨b, hb⟩) }, by simp⟩
  left_inv f := Subtype.ext (Equiv.ext fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp [f.property]
    · simp [ha])
  right_inv g := Equiv.ext fun a ↦ Subtype.ext (by simp [a.property])

private theorem card_pinnedEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) (a₀ : α) (b₀ : β) :
    Fintype.card { f : α ≃ β // f a₀ = b₀ } = (Fintype.card α - 1).factorial := by
  rw [Fintype.card_congr (pinnedEquiv a₀ b₀)]
  have h1a : Fintype.card { a : α // a = a₀ } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
  have h1b : Fintype.card { b : β // b = b₀ } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨b₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
  have hca : Fintype.card { a : α // a ≠ a₀ } = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, h1a]
  have hcb : Fintype.card { b : β // b ≠ b₀ } = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, h1b, hcard]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq (hca.trans hcb.symm))
    (Equiv.refl _)), Fintype.card_perm, hcb]

private abbrev LocalExitSystem [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (e₀ : E) (hpos : ∀ v : V, 0 < G.outdeg v) :=
  { L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v //
    (L (G.src e₀) ⟨0, hpos (G.src e₀)⟩).val = e₀ ∧
    G.IsAcyclicChoice (G.src e₀) (fun v ↦
      (L v.val ⟨G.outdeg v.val - 1, Nat.sub_lt (hpos v.val) zero_lt_one⟩).val) }

private theorem card_localExitSystem [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (e₀ : E) (hpos : ∀ v : V, 0 < G.outdeg v) :
    by classical exact Fintype.card (LocalExitSystem G e₀ hpos) =
      G.arborescenceCount (G.src e₀) * ∏ v : V, (G.outdeg v - 1).factorial := by
  classical
  let r := G.src e₀
  let proj : LocalExitSystem G e₀ hpos → { φ : {v : V // v ≠ r} → E // G.IsAcyclicChoice r φ } :=
    fun L ↦ ⟨fun v ↦ (L.val v.val ⟨G.outdeg v.val -
        1, Nat.sub_lt (hpos v.val) zero_lt_one⟩).val, L.property.2⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm, Fintype.card_sigma]
  have hfib : ∀ φ : { φ : {v : V // v ≠ r} → E // G.IsAcyclicChoice r φ },
      Fintype.card { L : LocalExitSystem G e₀ hpos // proj L = φ } =
        ∏ v : V, (G.outdeg v - 1).factorial := fun φ ↦ by
    let idx : ∀ v : V, Fin (G.outdeg v) := fun v ↦
      if v = r then ⟨0, hpos v⟩ else ⟨G.outdeg v - 1, Nat.sub_lt (hpos v) zero_lt_one⟩
    let pin : ∀ v : V, G.outEdges v := fun v ↦ if hv : v = r then
      ⟨e₀, (G.mem_outEdges v e₀).mpr hv.symm⟩ else ⟨φ.val ⟨v, hv⟩, (G.mem_outEdges v _).mpr
          (φ.property.1 _)⟩
    let eqv : { L : LocalExitSystem G e₀ hpos // proj L = φ } ≃
        ∀ v : V, { f : Fin (G.outdeg v) ≃ G.outEdges v // f (idx v) = pin v } :=
      { toFun := fun ⟨L, hL⟩ v ↦ ⟨L.val v, by
          by_cases hv : v = r
          · subst hv; exact Subtype.ext (by simpa [idx, pin] using L.property.1)
          · have hφ := congrFun (congrArg Subtype.val hL) ⟨v, hv⟩
            exact Subtype.ext (by simpa [idx, pin, hv, proj] using hφ)⟩
        invFun := fun F ↦
          have hr : ((F r).val ⟨0, hpos r⟩).val = e₀ :=
            by simpa [idx, pin, r] using congrArg Subtype.val (F r).property
          have hφ_eq : (fun v : {v : V // v ≠ r} ↦
              ((F v.val).val ⟨G.outdeg v.val - 1, Nat.sub_lt (hpos v.val) zero_lt_one⟩).val) =
                  φ.val :=
            funext fun ⟨v, hv⟩ ↦ by simpa [idx, pin, hv] using congrArg Subtype.val (F v).property
          ⟨⟨fun v ↦ (F v).val, hr, hφ_eq.symm ▸ φ.property⟩, Subtype.ext hφ_eq⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr eqv, Fintype.card_pi]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simpa using card_pinnedEquiv (by rw [Fintype.card_fin, Fintype.card_coe, outdeg_def])
      (idx v) (pin v)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]; congr 1
  rw [← Fintype.card_congr (G.inArborescenceEquivAcyclicChoice r), arborescenceCount_def]
  exact Fintype.card_subtype (G.IsInArborescence r)

private def rotorState [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (r : V)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) : ℕ → V × (V → ℕ)
  | 0 => (r, fun _ ↦ 0)
  | n + 1 =>
    if h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1 then
      (G.tgt (L (rotorState G r L n).1 ⟨(rotorState G r L n).2 (rotorState G r L n).1, h⟩).val,
        Function.update (rotorState G r L n).2 (rotorState G r L n).1
          ((rotorState G r L n).2 (rotorState G r L n).1 + 1))
    else rotorState G r L n

private def rotorEdge [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (r : V) (e₀ : E)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) : E :=
  if h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1 then
    (L (rotorState G r L n).1 ⟨(rotorState G r L n).2 (rotorState G r L n).1, h⟩).val else e₀

private theorem rotorEdge_of_lt [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (e₀ : E) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) {n : ℕ}
    (h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1) :
    rotorEdge G r e₀ L n =
      (L (rotorState G r L n).1 ⟨(rotorState G r L n).2 (rotorState G r L n).1, h⟩).val := by
  dsimp only [rotorEdge]; simp only [h, ↓reduceDIte]

private theorem rotorState_succ_fst_of_lt [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) (e₀ : E)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) {n : ℕ}
    (h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1) :
    (rotorState G r L (n + 1)).1 = G.tgt (rotorEdge G r e₀ L n) := by
  dsimp only [rotorState]; rw [rotorEdge_of_lt G r e₀ L h]; simp only [h, ↓reduceDIte]

private theorem rotorState_succ_snd_of_lt [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) {n : ℕ}
    (h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1)
    (v : V) :
    (rotorState G r L (n + 1)).2 v =
      (rotorState G r L n).2 v + if (rotorState G r L n).1 = v then 1 else 0 := by
  dsimp only [rotorState]; simp only [h, ↓reduceDIte]
  by_cases hv : v = (rotorState G r L n).1
  · subst hv; simp
  · simp [hv, Ne.symm hv]

private theorem localOrder_val_inj [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v)
    {v₁ v₂ : V} {i₁ : Fin (G.outdeg v₁)} {i₂ : Fin (G.outdeg v₂)}
    (heq : (L v₁ i₁).val = (L v₂ i₂).val) : v₁ = v₂ ∧ i₁.val = i₂.val := by
  have hv : v₁ = v₂ := by
    rw [← (G.mem_outEdges v₁ _).mp (L v₁ i₁).property, heq, (G.mem_outEdges v₂ _).mp
        (L v₂ i₂).property]
  subst hv
  exact ⟨rfl, congrArg Fin.val ((L v₁).injective (Subtype.ext heq))⟩

private theorem rotorState_cnt_mono [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) {a b : ℕ} (hab : a ≤ b) (v : V) :
    (rotorState G r L a).2 v ≤ (rotorState G r L b).2 v := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases h : (rotorState G r L m).2 (rotorState G r L m).1 < G.outdeg (rotorState G r L m).1
    · rw [rotorState_succ_snd_of_lt G r L h v]; omega
    · dsimp only [rotorState]; simp only [h, ↓reduceDIte]; exact le_rfl

private theorem rotorState_cnt_le_outdeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) (v : V) :
    (rotorState G r L n).2 v ≤ G.outdeg v := by
  induction n with
  | zero => simp [rotorState]
  | succ n ih =>
    by_cases h : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1
    · rw [rotorState_succ_snd_of_lt G r L h v]
      by_cases hv : (rotorState G r L n).1 = v
      · subst hv; simp; omega
      · simp [hv, ih]
    · dsimp only [rotorState]; simp [h, ih]

private theorem rotorState_cnt_eq_card [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) (v : V) :
    (rotorState G r L n).2 v =
      ((Finset.range n).filter fun k ↦
        (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
        (rotorState G r L k).1 = v).card := by
  induction n with
  | zero => simp [rotorState]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hact : (rotorState G r L n).2 (rotorState G r L n).1 < G.outdeg (rotorState G r L n).1
    · rw [rotorState_succ_snd_of_lt G r L hact v, ih]
      by_cases hv : (rotorState G r L n).1 = v
      · have hact' : (rotorState G r L n).2 v < G.outdeg v := hv ▸ hact
        simp only [hv, hact', and_self, ↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp)]
      · simp [hv]
    · dsimp only [rotorState]; simp [hact, ih]

private theorem rotorState_balance [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (e₀ : E) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) (v : V) :
    (rotorState G r L n).2 v + (if (rotorState G r L n).1 = v then 1 else 0) =
      ((Finset.range n).filter fun k ↦
        (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
        G.tgt (rotorEdge G r e₀ L k) = v).card + (if r = v then 1 else 0) := by
  induction n with
  | zero => by_cases hr : r = v <;> simp [rotorState, hr]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hact : (rotorState G r L n).2 (rotorState G r L n).1 <
        G.outdeg (rotorState G r L n).1
    · rw [rotorState_succ_fst_of_lt G r e₀ L hact, rotorState_succ_snd_of_lt G r L hact v]
      by_cases htgt : G.tgt (rotorEdge G r e₀ L n) = v
      · simp only [hact, htgt, and_self, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]; omega
      · simp only [hact, htgt, and_false, ↓reduceIte]; omega
    · have hnext : rotorState G r L (n + 1) = rotorState G r L n := by
        dsimp only [rotorState]; simp [hact]
      simp [hnext, hact, ih]

private theorem rotorEdge_injOn [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (r : V) (e₀ : E) (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) :
    Set.InjOn (rotorEdge G r e₀ L)
      ((Finset.range n).filter fun k ↦
        (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
  by_contra hne
  suffices hbad : ∀ {a b : ℕ}, a < b →
      (rotorState G r L a).2 (rotorState G r L a).1 < G.outdeg (rotorState G r L a).1 →
      (rotorState G r L b).2 (rotorState G r L b).1 < G.outdeg (rotorState G r L b).1 →
      rotorEdge G r e₀ L a = rotorEdge G r e₀ L b → False from
    (lt_or_gt_of_ne hne).elim (fun h ↦ hbad h hk₁.2 hk₂.2 heq)
      (fun h ↦ hbad h hk₂.2 hk₁.2 heq.symm)
  intro a b hab ha hb hab_eq
  rw [rotorEdge_of_lt G r e₀ L ha, rotorEdge_of_lt G r e₀ L hb] at hab_eq
  obtain ⟨huv, hidx⟩ := localOrder_val_inj G L hab_eq
  dsimp only at hidx
  have hstep := rotorState_succ_snd_of_lt G r L ha (rotorState G r L a).1
  simp only [↓reduceIte] at hstep
  have hle := rotorState_cnt_mono G r L (Nat.add_one_le_iff.mpr hab) (rotorState G r L a).1
  rw [← huv] at hidx
  omega

private theorem rotorState_inCount_le_indeg [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) (e₀ : E)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (n : ℕ) (v : V) :
    ((Finset.range n).filter fun k ↦
      (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
      G.tgt (rotorEdge G r e₀ L k) = v).card ≤ G.indeg v := by
  classical
  let S := (Finset.range n).filter fun k ↦
    (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
    G.tgt (rotorEdge G r e₀ L k) = v
  have hinj : Set.InjOn (rotorEdge G r e₀ L) S := (rotorEdge_injOn G r e₀ L n).mono fun k hk ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
  rw [indeg_def, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    exact (G.mem_inEdges v _).mpr (Finset.mem_filter.mp hk).2.2

private theorem rotorState_inCount_lt_indeg_of_unused [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (r : V) (e₀ : E)
    (L : ∀ v : V, Fin (G.outdeg v) ≃ G.outEdges v) (hpos : ∀ v : V, 0 < G.outdeg v)
    (n : ℕ) {x v : V} (hcnt : (rotorState G r L n).2 x < G.outdeg x)
    (htgt : G.tgt (L x ⟨G.outdeg x - 1, Nat.sub_lt (hpos x) zero_lt_one⟩).val = v) :
    ((Finset.range n).filter fun k ↦
      (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
      G.tgt (rotorEdge G r e₀ L k) = v).card + 1 ≤ G.indeg v := by
  classical
  let S := (Finset.range n).filter fun k ↦
    (rotorState G r L k).2 (rotorState G r L k).1 < G.outdeg (rotorState G r L k).1 ∧
    G.tgt (rotorEdge G r e₀ L k) = v
  let elast : E := (L x ⟨G.outdeg x - 1, Nat.sub_lt (hpos x) zero_lt_one⟩).val
  have hinj : Set.InjOn (rotorEdge G r e₀ L) S := (rotorEdge_injOn G r e₀ L n).mono fun k hk ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
  have hnotMem : elast ∉ S.image (rotorEdge G r e₀ L) := by
    rintro he; rcases Finset.mem_image.mp he with ⟨k, hk, hk_eq⟩
    obtain ⟨hkr, hk_act, _⟩ := Finset.mem_filter.mp hk
    rw [rotorEdge_of_lt G r e₀ L hk_act] at hk_eq
    obtain ⟨hkx, hidx⟩ := localOrder_val_inj G L hk_eq; dsimp only at hidx; rw [hkx] at hidx
    have hstep := rotorState_succ_snd_of_lt G r L hk_act x; simp only [hkx, ↓reduceIte] at hstep
    have hle := rotorState_cnt_mono G r L (Nat.add_one_le_iff.mpr (Finset.mem_range.mp hkr)) x
    omega
  have hcard : (insert elast (S.image (rotorEdge G r e₀ L))).card ≤ (G.inEdges v).card :=
    Finset.card_le_card fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact (G.mem_inEdges v _).mpr htgt
      · rcases Finset.mem_image.mp he' with ⟨k, hk, rfl⟩
        exact (G.mem_inEdges v _).mpr (Finset.mem_filter.mp hk).2.2
  rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj] at hcard
  rw [indeg_def]; omega

private theorem rotorState_active_and_closed [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v)
    (e₀ : E) (L : LocalExitSystem G e₀ hpos) :
    (∀ n < Fintype.card E,
      (rotorState G (G.src e₀) L.val n).2 (rotorState G (G.src e₀) L.val n).1 <
        G.outdeg (rotorState G (G.src e₀) L.val n).1) ∧
    (rotorState G (G.src e₀) L.val (Fintype.card E)).1 = G.src e₀ := by
  let _ : Fintype V := Fintype.ofFinite V
  let r := G.src e₀
  let φ : {v : V // v ≠ r} → E := fun v ↦
    (L.val v.val ⟨G.outdeg v.val - 1, Nat.sub_lt (hpos v.val) zero_lt_one⟩).val
  have hur_of_eq : ∀ n, (rotorState G r L.val n).2 (rotorState G r L.val n).1 =
      G.outdeg (rotorState G r L.val n).1 → (rotorState G r L.val n).1 = r := fun n hcnt_eq ↦ by
    by_contra hne
    have hbal_eq := rotorState_balance G r e₀ L.val n (rotorState G r L.val n).1
    have hin_le := rotorState_inCount_le_indeg G r e₀ L.val n (rotorState G r L.val n).1
    have hdeg := hbal (rotorState G r L.val n).1
    have hne' : r ≠ (rotorState G r L.val n).1 := Ne.symm hne
    simp only [↓reduceIte, hne'] at hbal_eq; omega
  have hsum_cnt : ∀ n, (∀ k < n,
      (rotorState G r L.val k).2 (rotorState G r L.val k).1 < G.outdeg (rotorState G r L.val k).1) →
      ∑ v : V, (rotorState G r L.val n).2 v = n := fun n hall ↦ by
    simp_rw [rotorState_cnt_eq_card G r L.val n]
    have hfilt : ∀ v : V, ((Finset.range n).filter fun k ↦
        (rotorState G r L.val k).2 (rotorState G r L.val k).1 <
          G.outdeg (rotorState G r L.val k).1 ∧ (rotorState G r L.val k).1 = v) =
        (Finset.range n).filter (fun k ↦ (rotorState G r L.val k).1 = v) := fun v ↦ by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hall k h.1, h.2⟩⟩
    simp_rw [hfilt]
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun k ↦ (rotorState G r L.val k).1) (s := Finset.range n) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hact_all : ∀ n < Fintype.card E,
      (rotorState G r L.val n).2 (rotorState G r L.val n).1 < G.outdeg
          (rotorState G r L.val n).1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; by_contra hnot
      have hcnt_eq := le_antisymm (rotorState_cnt_le_outdeg G r L.val n _) (Nat.not_lt.mp hnot)
      have hur := hur_of_eq n hcnt_eq
      have hcnt_r : (rotorState G r L.val n).2 r = G.outdeg r := by
          rw [hur] at hcnt_eq; exact hcnt_eq
      have hfull_reach : ∀ z : V,
          Relation.ReflTransGen (fun x y ↦ ∃ hx : x ≠ r, G.tgt (φ ⟨x, hx⟩) = y) z r →
          (rotorState G r L.val n).2 z = G.outdeg z := fun z hz ↦ by
        induction hz using Relation.ReflTransGen.head_induction_on with
        | refl => exact hcnt_r
        | @head x y hxy _ ihy =>
          rcases hxy with ⟨hx, htgt⟩; by_contra hne_x
          have hlt_x := lt_of_le_of_ne (rotorState_cnt_le_outdeg G r L.val n x) hne_x
          have hin_lt := rotorState_inCount_lt_indeg_of_unused G r e₀ L.val hpos n hlt_x htgt
          have hbal_y := rotorState_balance G r e₀ L.val n y; rw [hur] at hbal_y
          have hdeg_y := hbal y; omega
      have hfull_all : ∀ z : V, (rotorState G r L.val n).2 z = G.outdeg z := fun z ↦
        if hzr : z = r then hzr ▸ hcnt_r else hfull_reach z (L.property.2.2 ⟨z, hzr⟩)
      have hsum_n := hsum_cnt n fun k hk ↦ ih k hk (hk.trans hn)
      simp_rw [hfull_all, G.sum_outdeg_eq_card] at hsum_n; omega
  refine ⟨hact_all, hur_of_eq (Fintype.card E) ?_⟩
  have hsum_m : ∑ v : V, (rotorState G r L.val (Fintype.card E)).2 v = ∑ v : V, G.outdeg v := by
    rw [hsum_cnt _ hact_all, G.sum_outdeg_eq_card]
  exact (Finset.sum_eq_sum_iff_of_le fun u _ ↦ rotorState_cnt_le_outdeg G r L.val _ u).mp
    hsum_m _ (Finset.mem_univ _)

private theorem card_filter_lt_orderEmbOfFin {m d : ℕ} (S : Finset (Fin m)) (hS : S.card = d)
    (j : Fin d) : (S.filter fun s ↦ s < S.orderEmbOfFin hS j).card = j.val := by
  let emb := S.orderEmbOfFin hS
  have h1 : (Finset.univ.filter fun i : Fin d ↦ i < j).card =
      (S.filter fun s ↦ s < emb j).card := by
    refine Finset.card_bij (fun (i : Fin d) _ ↦ emb i)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem S hS i, emb.lt_iff_lt.mpr (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ emb.injective h) fun s hs ↦ ?_
    obtain ⟨hsS, hslt⟩ := Finset.mem_filter.mp hs
    rcases Finset.mem_map.mp (by simpa [emb] using hsS : s ∈ Finset.univ.map emb.toEmbedding) with
      ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.lt_iff_lt.mp hslt⟩, rfl⟩
  have h2 : (Finset.univ.filter fun i : Fin d ↦ i < j).card = (Finset.range j.val).card :=
    Finset.card_bij (fun i _ ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [← h1, h2, Finset.card_range]

private theorem orderEmbOfFin_zero_eq_zero {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d)
    (S : Finset (Fin m)) (hS : S.card = d) (h0 : (⟨0, hm⟩ : Fin m) ∈ S) :
    S.orderEmbOfFin hS ⟨0, hd⟩ = ⟨0, hm⟩ := by
  let emb := S.orderEmbOfFin hS
  rcases Finset.mem_map.mp (by simpa [emb] using h0 : (⟨0, hm⟩ : Fin m) ∈
      Finset.univ.map emb.toEmbedding) with ⟨i, _, hi⟩
  change emb i = ⟨0, hm⟩ at hi
  have hle : emb i ≤ emb ⟨0, hd⟩ := by rw [hi]; exact Fin.le_def.mpr (Nat.zero_le _)
  have hi0 : i = ⟨0, hd⟩ := Fin.ext (Nat.eq_zero_of_le_zero (emb.le_iff_le.mp hle))
  change emb ⟨0, hd⟩ = ⟨0, hm⟩; rw [← hi0, hi]

private theorem le_orderEmbOfFin_last {m d : ℕ} (hd : 0 < d) (S : Finset (Fin m))
    (hS : S.card = d) {s : Fin m} (hs : s ∈ S) :
    s ≤ S.orderEmbOfFin hS ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  let emb := S.orderEmbOfFin hS
  rcases Finset.mem_map.mp (by simpa [emb] using hs : s ∈ Finset.univ.map emb.toEmbedding) with
    ⟨i, _, rfl⟩
  exact emb.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

private def tourTimesAt [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (σ : Fin (Fintype.card E) ≃ E) (v : V) : Finset (Fin (Fintype.card E)) :=
  Finset.univ.filter fun t ↦ G.src (σ t) = v

private theorem card_tourTimesAt [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (σ : Fin (Fintype.card E) ≃ E) (v : V) : (tourTimesAt G σ v).card = G.outdeg v := by
  rw [tourTimesAt, outdeg_def, outEdges_def]
  exact Finset.card_bij (fun t _ ↦ σ t)
    (fun _ ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun e he ↦ ⟨σ.symm e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩, σ.apply_symm_apply e⟩

private noncomputable def tourLocalOrder [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (σ : Fin (Fintype.card E) ≃ E) (v : V) :
    Fin (G.outdeg v) ≃ G.outEdges v := by
  classical
  exact Equiv.ofBijective (fun j ↦
      let t := (tourTimesAt G σ v).orderEmbOfFin (card_tourTimesAt G σ v) j
      ⟨σ t, (G.mem_outEdges v _).mpr
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (tourTimesAt G σ v) _ j)).2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hj ↦ ((tourTimesAt G σ v).orderEmbOfFin (card_tourTimesAt G σ v)).injective
        (σ.injective (congrArg Subtype.val hj)),
       by rw [Fintype.card_fin, Fintype.card_coe, outdeg_def]⟩)

private theorem tourLocalOrder_apply_val [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (σ : Fin (Fintype.card E) ≃ E) (v : V) (j : Fin (G.outdeg v)) :
    (tourLocalOrder G σ v j).val =
      σ ((tourTimesAt G σ v).orderEmbOfFin (card_tourTimesAt G σ v) j) := rfl

private noncomputable def tourToLocalExit [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hpos : ∀ v : V, 0 < G.outdeg v) (e₀ : E)
    (hm : 1 ≤ Fintype.card E) (τ : { τ : G.EulerianEdgeTour // τ.val ⟨0, hm⟩ = e₀ }) :
    LocalExitSystem G e₀ hpos := by
  let m := Fintype.card E; let r := G.src e₀
  refine ⟨tourLocalOrder G τ.val.val, ?_, ?_⟩
  · have h0mem : (⟨0, hm⟩ : Fin m) ∈ tourTimesAt G τ.val.val r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [τ.property]⟩
    rw [tourLocalOrder_apply_val,
      orderEmbOfFin_zero_eq_zero hm (hpos r) _ (card_tourTimesAt G τ.val.val r) h0mem, τ.property]
  · refine ⟨fun v ↦ (G.mem_outEdges v.val _).mp
      (tourLocalOrder G τ.val.val v.val _).property, fun v ↦ ?_⟩
    let tmax : ∀ x : V, Fin m := fun x ↦
      (tourTimesAt G τ.val.val x).orderEmbOfFin (card_tourTimesAt G τ.val.val x)
        ⟨G.outdeg x - 1, Nat.sub_lt (hpos x) zero_lt_one⟩
    suffices hsuff : ∀ k : ℕ, ∀ u : {v : V // v ≠ r}, m - (tmax u.val).val ≤ k →
        Relation.ReflTransGen (fun x y ↦ ∃ hx : x ≠ r, G.tgt (τ.val.val (tmax x)) = y) u.val r from
      hsuff (m - (tmax v.val).val) v le_rfl
    intro k; induction k with
    | zero => intro u hk; have := (tmax u.val).isLt; omega
    | succ k ih =>
      intro u hk; let w := G.tgt (τ.val.val (tmax u.val))
      by_cases hwr : w = r
      · exact Relation.ReflTransGen.single ⟨u.property, hwr⟩
      · have hstep_u := τ.val.property.2 (tmax u.val)
        have hlt_m1 : (tmax u.val).val + 1 < m := by
          by_contra hge; have heq : (tmax u.val).val + 1 = m := by omega
          have hfin : (⟨((tmax u.val).val + 1) % m, Nat.mod_lt _ (tmax u.val).pos⟩ : Fin m) =
              ⟨0, hm⟩ :=
            Fin.ext (by simp [heq])
          exact hwr (by dsimp only [w]; rw [hstep_u, hfin, τ.property])
        let tnext : Fin m := ⟨(tmax u.val).val + 1, hlt_m1⟩
        have hmem_w : tnext ∈ tourTimesAt G τ.val.val w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hfin : (⟨((tmax u.val).val + 1) % m, Nat.mod_lt _ (tmax u.val).pos⟩ : Fin m) =
              tnext :=
            Fin.ext (Nat.mod_eq_of_lt hlt_m1)
          rw [← hfin, ← hstep_u]⟩
        have hstrict : (tmax u.val).val < (tmax w).val := lt_of_lt_of_le (Nat.lt_succ_self _)
          (Fin.le_def.mp (le_orderEmbOfFin_last (hpos w) _ (card_tourTimesAt G τ.val.val w) hmem_w))
        exact Relation.ReflTransGen.head ⟨u.property, rfl⟩
          (ih ⟨w, hwr⟩ (by dsimp only; have := (tmax w).isLt; omega))

private noncomputable def localExitToTour [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v)
    (e₀ : E) (hm : 1 ≤ Fintype.card E) (L : LocalExitSystem G e₀ hpos) :
    { τ : G.EulerianEdgeTour // τ.val ⟨0, hm⟩ = e₀ } := by
  classical
  let m := Fintype.card E; let r := G.src e₀
  have hmain := rotorState_active_and_closed hbal hpos e₀ L
  let f : Fin m → E := fun t ↦ rotorEdge G r e₀ L.val t.val
  have hinj : Function.Injective f := fun t₁ t₂ h ↦ Fin.ext <| rotorEdge_injOn G r e₀ L.val m
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t₁.isLt, hmain.1 t₁.val t₁.isLt⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t₂.isLt, hmain.1 t₂.val t₂.isLt⟩) h
  refine ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, Fintype.card_fin m⟩), hm, fun t ↦ ?_⟩, ?_⟩
  · have hu_succ := rotorState_succ_fst_of_lt G r e₀ L.val (hmain.1 t.val t.isLt)
    change G.tgt (f t) = G.src (f ⟨(t.val + 1) % m, Nat.mod_lt _ t.pos⟩)
    by_cases hlt : t.val + 1 < m
    · have hfin : (⟨(t.val + 1) % m, Nat.mod_lt _ t.pos⟩ : Fin m) = ⟨t.val + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hfin]; dsimp only [f]; rw [← hu_succ, rotorEdge_of_lt G r e₀ L.val (hmain.1 _ hlt)]
      exact ((G.mem_outEdges _ _).mp (L.val _ _).property).symm
    · have heq : t.val + 1 = m := by omega
      have hfin : (⟨(t.val + 1) % m, Nat.mod_lt _ t.pos⟩ : Fin m) = ⟨0, hm⟩ :=
          Fin.ext (by simp [heq])
      rw [hfin]; dsimp only [f]
      rw [← hu_succ, heq, hmain.2, rotorEdge_of_lt G r e₀ L.val (hmain.1 0 hm)]
      dsimp only [rotorState]; exact ((G.mem_outEdges _ _).mp (L.val _ _).property).symm
  · change rotorEdge G r e₀ L.val 0 = e₀
    rw [rotorEdge_of_lt G r e₀ L.val (hmain.1 0 hm)]; exact L.property.1

private theorem localExitToTour_left_inv [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v)
    (e₀ : E) (hm : 1 ≤ Fintype.card E)
    (τ : { τ : G.EulerianEdgeTour // τ.val ⟨0, hm⟩ = e₀ }) :
    localExitToTour hbal hpos e₀ hm (tourToLocalExit G hpos e₀ hm τ) = τ := by
  let m := Fintype.card E; let r := G.src e₀; let Lv := tourLocalOrder G τ.val.val
  have hedge_of_sync : ∀ {k : ℕ} (hk : k < m),
      (rotorState G r Lv k).1 = G.src (τ.val.val ⟨k, hk⟩) →
      (∀ v : V, (rotorState G r Lv k).2 v =
        ((tourTimesAt G τ.val.val v).filter fun s ↦ s.val < k).card) →
      ((rotorState G r Lv k).2 (rotorState G r Lv k).1 < G.outdeg (rotorState G r Lv k).1) ∧
      rotorEdge G r e₀ Lv k = τ.val.val ⟨k, hk⟩ := fun {k} hk hu_k hcnt_k ↦ by
    let vk := G.src (τ.val.val ⟨k, hk⟩)
    let emb := (tourTimesAt G τ.val.val vk).orderEmbOfFin (card_tourTimesAt G τ.val.val vk)
    have hk_mem : (⟨k, hk⟩ : Fin m) ∈ tourTimesAt G τ.val.val vk :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rcases Finset.mem_map.mp (by simpa [emb] using hk_mem : (⟨k, hk⟩ : Fin m) ∈
        Finset.univ.map emb.toEmbedding) with ⟨j, _, hj_eq⟩
    change emb j = ⟨k, hk⟩ at hj_eq
    have hcnt_vk : (rotorState G r Lv k).2 vk = j.val := by
      rw [hcnt_k vk, show ((tourTimesAt G τ.val.val vk).filter fun s ↦ s.val < k) =
          (tourTimesAt G τ.val.val vk).filter fun s ↦ s < emb j by
        ext s; simp only [Finset.mem_filter, Fin.lt_def]; rw [hj_eq], card_filter_lt_orderEmbOfFin]
    have hk_act : (rotorState G r Lv k).2 (rotorState G r Lv k).1 <
        G.outdeg (rotorState G r Lv k).1 := by rw [hu_k, hcnt_vk]; exact j.isLt
    refine ⟨hk_act, ?_⟩
    rw [rotorEdge_of_lt G r e₀ Lv hk_act]
    have heq_val : ∀ (u : V) (hu : u = vk) (c : ℕ) (hc : c < G.outdeg u) (hcj : c = j.val),
        (Lv u ⟨c, hc⟩).val = (Lv vk j).val := by rintro u rfl c _ hcj; congr 2; exact Fin.ext hcj
    rw [heq_val _ hu_k _ hk_act (by rw [hu_k]; exact hcnt_vk), tourLocalOrder_apply_val, hj_eq]
  have hsync : ∀ n ≤ m,
      (∀ hn : n < m, (rotorState G r Lv n).1 = G.src (τ.val.val ⟨n, hn⟩)) ∧
      (∀ v : V, (rotorState G r Lv n).2 v =
        ((tourTimesAt G τ.val.val v).filter fun s ↦ s.val < n).card) := fun n hn_le ↦ by
    induction n with
    | zero => exact ⟨fun _ ↦ by simp [rotorState, r, ← τ.property], fun _ ↦ by simp [rotorState]⟩
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hn_le
      obtain ⟨hu_k, hcnt_k⟩ := ih hk_lt.le
      obtain ⟨hk_act, hedge_k⟩ := hedge_of_sync hk_lt (hu_k hk_lt) hcnt_k
      refine ⟨fun hk1 ↦ ?_, fun v ↦ ?_⟩
      · rw [rotorState_succ_fst_of_lt G r e₀ Lv hk_act, hedge_k, τ.val.property.2 ⟨k, hk_lt⟩]
        congr 2; exact Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hk1)
      · have hsplit : ((tourTimesAt G τ.val.val v).filter fun s ↦ s.val < k + 1) =
            if G.src (τ.val.val ⟨k, hk_lt⟩) = v then
              insert ⟨k, hk_lt⟩ ((tourTimesAt G τ.val.val v).filter fun s ↦ s.val < k)
            else (tourTimesAt G τ.val.val v).filter fun s ↦ s.val < k := by
          split_ifs with hv <;> ext s <;>
            simp only [Finset.mem_filter, tourTimesAt, Finset.mem_univ, true_and, Finset.mem_insert]
          · refine ⟨fun ⟨hsv, hslt⟩ ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hslt)).elim
              (fun hsk ↦ Or.inl (Fin.ext hsk)) (fun hsk ↦ Or.inr ⟨hsv, hsk⟩), ?_⟩
            rintro (rfl | ⟨hsv, hslt⟩) <;> [exact ⟨hv, Nat.lt_succ_self k⟩;
              exact ⟨hsv, Nat.lt_succ_of_lt hslt⟩]
          · refine ⟨fun ⟨hsv, hslt⟩ ↦ ⟨hsv, ?_⟩, fun ⟨hsv, hslt⟩ ↦ ⟨hsv, Nat.lt_succ_of_lt hslt⟩⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hslt) with hsk | hsk
            · have hsk' : (⟨k, hk_lt⟩ : Fin m) = s := Fin.ext hsk.symm
              rw [← hsk'] at hsv; exact absurd hsv hv
            · exact hsk
        rw [rotorState_succ_snd_of_lt G r Lv hk_act v, hsplit, hcnt_k v]
        by_cases hv : (rotorState G r Lv k).1 = v
        · have hv' : G.src (τ.val.val ⟨k, hk_lt⟩) = v := (hu_k hk_lt) ▸ hv
          simp only [hv, hv', ↓reduceIte]
          rw [Finset.card_insert_of_notMem (by simp)]
        · have hv' : G.src (τ.val.val ⟨k, hk_lt⟩) ≠ v := fun h ↦ hv ((hu_k hk_lt).trans h)
          simp [hv, hv']
  exact Subtype.ext (Subtype.ext (Equiv.ext fun t ↦
    (hedge_of_sync t.isLt ((hsync t.val t.isLt.le).1 t.isLt) (hsync t.val t.isLt.le).2).2))

private theorem localExitToTour_right_inv [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v)
    (e₀ : E) (hm : 1 ≤ Fintype.card E) (L : LocalExitSystem G e₀ hpos) :
    tourToLocalExit G hpos e₀ hm (localExitToTour hbal hpos e₀ hm L) = L := by
  let r := G.src e₀
  let τ := localExitToTour hbal hpos e₀ hm L
  have hmain := rotorState_active_and_closed hbal hpos e₀ L
  have hσ_eq : ∀ t : Fin (Fintype.card E), τ.val.val t = rotorEdge G r e₀ L.val t.val := fun _ ↦ rfl
  have hsrc_σ : ∀ t : Fin (Fintype.card E), G.src (τ.val.val t) = (rotorState G r L.val t.val).1 :=
    fun t ↦ by
      rw [hσ_eq t, rotorEdge_of_lt G r e₀ L.val (hmain.1 t.val t.isLt)]
      exact (G.mem_outEdges _ _).mp (L.val _ _).property
  apply Subtype.ext; funext v; apply Equiv.ext; intro j; apply Subtype.ext
  rw [tourToLocalExit, tourLocalOrder_apply_val]
  let t := (tourTimesAt G τ.val.val v).orderEmbOfFin (card_tourTimesAt G τ.val.val v) j
  have ht_mem := Finset.orderEmbOfFin_mem (tourTimesAt G τ.val.val v)
      (card_tourTimesAt G τ.val.val v) j
  have hut : (rotorState G r L.val t.val).1 = v := by
    rw [← hsrc_σ t]; exact (Finset.mem_filter.mp ht_mem).2
  have hcnt_t : (rotorState G r L.val t.val).2 v = j.val := by
    rw [rotorState_cnt_eq_card G r L.val t.val v]
    have hbij : ((Finset.range t.val).filter fun k ↦
        (rotorState G r L.val k).2 (rotorState G r L.val k).1 < G.outdeg
            (rotorState G r L.val k).1 ∧
        (rotorState G r L.val k).1 = v).card =
        ((tourTimesAt G τ.val.val v).filter fun s ↦ s < t).card := by
      refine Finset.card_bij
        (fun k hk ↦ ⟨k, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans t.isLt⟩)
        (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext_iff.mp h) (fun s hs ↦ ?_)
      · obtain ⟨hkr, _, hkv⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.lt_def.mpr (Finset.mem_range.mp hkr)⟩
        rw [hsrc_σ]; exact hkv
      · obtain ⟨hsv, hslt⟩ := Finset.mem_filter.mp hs
        refine ⟨s.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fin.lt_def.mp hslt),
          hmain.1 s.val s.isLt, ?_⟩, rfl⟩
        rw [← hsrc_σ s]; exact (Finset.mem_filter.mp hsv).2
    rw [hbij, card_filter_lt_orderEmbOfFin]
  change τ.val.val t = (L.val v j).val
  rw [hσ_eq t, rotorEdge_of_lt G r e₀ L.val (hmain.1 t.val t.isLt)]
  have heq_val : ∀ (u : V) (hu : u = v) (c : ℕ) (hc : c < G.outdeg u) (hcj : c = j.val),
      (L.val u ⟨c, hc⟩).val = (L.val v j).val := by rintro u rfl c _ hcj; congr 2; exact Fin.ext hcj
  exact heq_val _ hut _ (hmain.1 t.val t.isLt) (by rw [hut]; exact hcnt_t)

private noncomputable def tourFromEquivLocalExitSystem [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v)
    (e₀ : E) (hm : 1 ≤ Fintype.card E) :
    { τ : G.EulerianEdgeTour // τ.val ⟨0, hm⟩ = e₀ } ≃ LocalExitSystem G e₀ hpos where
  toFun := tourToLocalExit G hpos e₀ hm
  invFun := localExitToTour hbal hpos e₀ hm
  left_inv := localExitToTour_left_inv hbal hpos e₀ hm
  right_inv := localExitToTour_right_inv hbal hpos e₀ hm

/-- **The BEST Theorem (labeled-arc Eulerian tour form)**: for any balanced finite directed
multigraph `G` on a nonempty vertex type `V` with positive out-degrees (`∀ v, 0 < G.outdeg v`),
the number of labeled-arc Eulerian tours equals
`Fintype.card E * G.spanningTreeCount * ∏ v : V, (G.outdeg v - 1).factorial`. -/
theorem IsBalanced.card_eulerianEdgeTour_eq
    [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v) :
    Fintype.card G.EulerianEdgeTour =
      Fintype.card E * G.spanningTreeCount * ∏ v : V, (G.outdeg v - 1).factorial := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hm : 1 ≤ Fintype.card E := by
    have h0 := hpos v₀
    have hle : G.outdeg v₀ ≤ Fintype.card E := by rw [outdeg_def]; exact Finset.card_le_univ _
    omega
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun τ : G.EulerianEdgeTour ↦ τ.val ⟨0, hm⟩)).symm,
    Fintype.card_sigma]
  have hfib : ∀ e₀ : E,
      Fintype.card { τ : G.EulerianEdgeTour // τ.val ⟨0, hm⟩ = e₀ } =
        G.spanningTreeCount * ∏ v : V, (G.outdeg v - 1).factorial := fun e₀ ↦ by
    rw [Fintype.card_congr (tourFromEquivLocalExitSystem hbal hpos e₀ hm),
      card_localExitSystem G e₀ hpos, ← hbal.spanningTreeCount_eq_arborescenceCount (G.src e₀)]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-- **The BEST Theorem (multi-arc Eulerian walk product form)**: for any balanced finite directed
multigraph `G` on a nonempty vertex type `V` with positive out-degrees (`∀ v, 0 < G.outdeg v`),
`Fintype.card G.MultiEulerianWalk * G.arcMultFactorialProd` equals
`Fintype.card E * G.spanningTreeCount * ∏ v : V, (G.outdeg v - 1).factorial`. -/
theorem IsBalanced.card_multiEulerianWalk_mul_arcMultFactorialProd_eq
    [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v) :
    Fintype.card G.MultiEulerianWalk * G.arcMultFactorialProd =
      Fintype.card E * G.spanningTreeCount * ∏ v : V, (G.outdeg v - 1).factorial := by
  rw [← G.card_eulerianEdgeTour_eq_mul_arcMultFactorialProd, hbal.card_eulerianEdgeTour_eq hpos]

/-- **The BEST Theorem (multi-arc Eulerian walk field-division form, Farrell–Levine)**: over any
field `K` of characteristic zero (`ℚ`, `ℝ`, `ℂ`, ...), for any balanced finite directed multigraph
`G` on a nonempty vertex type `V` with `∀ v, 0 < G.outdeg v`, the number of multi-arc Eulerian
walks equals
`(|E| / ∏_{u, v} m(u, v)!) * t(G) * ∏_v (outdeg(v) - 1)!`. -/
theorem IsBalanced.card_multiEulerianWalk_cast_eq
    {K : Type*} [Field K] [CharZero K]
    [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v) :
    (Fintype.card G.MultiEulerianWalk : K) =
      (Fintype.card E : K) / (G.arcMultFactorialProd : K) *
        (G.spanningTreeCount : K) * ∏ v : V, ((G.outdeg v - 1).factorial : K) := by
  have hb_ne : (G.arcMultFactorialProd : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr G.arcMultFactorialProd_ne_zero
  have hmul : (Fintype.card G.MultiEulerianWalk : K) * (G.arcMultFactorialProd : K) =
      (Fintype.card E : K) * (G.spanningTreeCount : K) *
        ∏ v : V, ((G.outdeg v - 1).factorial : K) := by
    exact_mod_cast hbal.card_multiEulerianWalk_mul_arcMultFactorialProd_eq hpos
  calc (Fintype.card G.MultiEulerianWalk : K)
      = ((Fintype.card G.MultiEulerianWalk : K) * (G.arcMultFactorialProd : K)) /
          (G.arcMultFactorialProd : K) := by rw [mul_div_cancel_right₀ _ hb_ne]
    _ = ((Fintype.card E : K) * (G.spanningTreeCount : K) *
          ∏ v : V, ((G.outdeg v - 1).factorial : K)) / (G.arcMultFactorialProd : K) := by
          rw [hmul]
    _ = (Fintype.card E : K) / (G.arcMultFactorialProd : K) *
          (G.spanningTreeCount : K) * ∏ v : V, ((G.outdeg v - 1).factorial : K) := by ring

/-- Spectral-moment cancellation corollary of the BEST Theorem over any characteristic-zero field
`K`: multiplying `Fintype.card G.MultiEulerianWalk` by
`G.arcMultFactorialProd / ∏ v, (G.outdeg v)!` cancels both arc-multiplicity and factorial factors
to yield `|E| * t(G) / ∏ v, outdeg(v)`. -/
theorem IsBalanced.arcMultFactorialProd_div_prod_outdeg_factorial_mul_card_multiEulerianWalk
    {K : Type*} [Field K] [CharZero K]
    [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V E} (hbal : G.IsBalanced) (hpos : ∀ v : V, 0 < G.outdeg v) :
    (G.arcMultFactorialProd : K) / (∏ v : V, ((G.outdeg v).factorial : K)) *
        (Fintype.card G.MultiEulerianWalk : K) =
      (Fintype.card E : K) * (G.spanningTreeCount : K) / ∏ v : V, (G.outdeg v : K) := by
  rw [hbal.card_multiEulerianWalk_cast_eq hpos]
  have hb_ne : (G.arcMultFactorialProd : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr G.arcMultFactorialProd_ne_zero
  have hprod_fact : (∏ v : V, ((G.outdeg v).factorial : K)) =
      (∏ v : V, (G.outdeg v : K)) * ∏ v : V, ((G.outdeg v - 1).factorial : K) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact_mod_cast (Nat.mul_factorial_pred (hpos v).ne').symm
  have hp_ne : (∏ v : V, ((G.outdeg v - 1).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_ne : (∏ v : V, (G.outdeg v : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ Nat.cast_ne_zero.mpr (hpos v).ne'
  rw [hprod_fact]
  field_simp [hb_ne, hp_ne, hd_ne]

end BestTheorem

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem det_submatrix_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (r : Fin 2) : (M.submatrix (Subtype.val : {v : Fin 2 // v ≠ r} → Fin 2) Subtype.val).det =
      M (1 - r) (1 - r) := by
  let e : Fin 1 ≃ {v : Fin 2 // v ≠ r} :=
    { toFun := fun _ ↦ ⟨1 - r, by fin_cases r <;> decide⟩, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by
        fin_cases r <;> fin_cases v <;> first | rfl | exact (hv rfl).elim) }
  have hsub : M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) =
      (M.submatrix (Subtype.val : {v : Fin 2 // v ≠ r} → Fin 2) Subtype.val).submatrix e e := rfl
  rw [← Matrix.det_submatrix_equiv_self e, ← hsub, Matrix.det_fin_one]; rfl

private theorem det_submatrix_fin_three_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    (M.submatrix (Subtype.val : {v : Fin 3 // v ≠ 0} → Fin 3) Subtype.val).det =
      M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
  let e : Fin 2 ≃ {v : Fin 3 // v ≠ 0} :=
    { toFun := fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun v ↦ if v.val = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by fin_cases v <;> [exact (hv rfl).elim; rfl; rfl]) }
  have hsub : M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) =
      (M.submatrix (Subtype.val : {v : Fin 3 // v ≠ 0} → Fin 3) Subtype.val).submatrix e e := rfl
  rw [← Matrix.det_submatrix_equiv_self e, ← hsub, Matrix.det_fin_two]; rfl

private theorem ofArcMult_fin_two_best_eval (m : Fin 2 → Fin 2 → ℕ) (t b e w : ℕ)
    (hbal : ∀ v : Fin 2, ∑ u : Fin 2, m u v = ∑ x : Fin 2, m v x)
    (hpos : ∀ v : Fin 2, 0 < ∑ x : Fin 2, m v x)
    (ht : (m 1 0 + m 1 1 : ℤ) - (m 1 1 : ℤ) = (t : ℤ))
    (hb : (∏ u : Fin 2, ∏ v : Fin 2, (m u v).factorial) = b)
    (he : (∑ u : Fin 2, ∑ v : Fin 2, m u v) = e)
    (hp : ((m 0 0 + m 0 1 - 1).factorial * (m 1 0 + m 1 1 - 1).factorial) = 1)
    (hw : w * b = e * t) :
    let G := ofArcMult m
    G.IsBalanced ∧ G.spanningTreeCount = t ∧ G.arcMultFactorialProd = b ∧
      Fintype.card G.EulerianEdgeTour = e * t ∧
      Fintype.card G.MultiEulerianWalk = w ∧ multiArcWalkCount m = w := by
  intro G
  have hbalG : G.IsBalanced := (isBalanced_ofArcMult_iff m).mpr hbal
  have hposG : ∀ v : Fin 2, 0 < G.outdeg v := fun v ↦ by simpa [G] using hpos v
  have htree : G.spanningTreeCount = t := by
    have hZ := hbalG.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (R := ℤ) 0
    rw [det_submatrix_fin_two, outLaplacianMatrix_ofArcMult] at hZ
    simp only [show (1 : Fin 2) - 0 = 1 by rfl, Fin.sum_univ_two, ↓reduceIte] at hZ
    exact_mod_cast hZ.trans ht
  have hfact : G.arcMultFactorialProd = b := (arcMultFactorialProd_ofArcMult m).trans hb
  have hcardE : Fintype.card (Σ p : Fin 2 × Fin 2, Fin (m p.1 p.2)) = e :=
    (card_edge_ofArcMult m).trans he
  have hprod : (∏ v : Fin 2, (G.outdeg v - 1).factorial) = 1 := by
    simpa [G, Fin.prod_univ_two, Fin.sum_univ_two] using hp
  have htour : Fintype.card G.EulerianEdgeTour = e * t := by
    rw [hbalG.card_eulerianEdgeTour_eq hposG, hcardE, htree, hprod, mul_one]
  have hwalk : Fintype.card G.MultiEulerianWalk = w := by
    have h := hbalG.card_multiEulerianWalk_mul_arcMultFactorialProd_eq hposG
    rw [hfact, hcardE, htree, hprod, mul_one, ← hw] at h
    exact Nat.eq_of_mul_eq_mul_right (hfact ▸ G.arcMultFactorialProd_pos) h
  exact ⟨hbalG, htree, hfact, htour, hwalk, hwalk⟩

/-- Witness 1: Bidirected `Fin 2` cycle (`0 → 1`, `1 → 0`) has `1` spanning tree, `2` labeled-arc
Eulerian tours, and `2` multi-arc Eulerian walks. -/
theorem witness_bidirected_two_cycle_best :
    let m : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u ≠ v then 1 else 0
    let G := ofArcMult m
    G.IsBalanced ∧ G.spanningTreeCount = 1 ∧ G.arcMultFactorialProd = 1 ∧
      Fintype.card G.EulerianEdgeTour = 2 ∧ Fintype.card G.MultiEulerianWalk = 2 ∧
      multiArcWalkCount m = 2 :=
  ofArcMult_fin_two_best_eval _ 1 1 2 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Witness 2: Double `Fin 2` cycle (multiplicity `2` on `0 → 1` and `1 → 0`) has `2` spanning
trees, `arcMultFactorialProd = 4`, `8` labeled-arc Eulerian tours, and `2` multi-arc Eulerian
walks. -/
theorem witness_double_two_cycle_best :
    let m : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u ≠ v then 2 else 0
    let G := ofArcMult m
    G.IsBalanced ∧ G.spanningTreeCount = 2 ∧ G.arcMultFactorialProd = 4 ∧
      Fintype.card G.EulerianEdgeTour = 8 ∧ Fintype.card G.MultiEulerianWalk = 2 ∧
      multiArcWalkCount m = 2 :=
  ofArcMult_fin_two_best_eval _ 2 4 4 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Witness 3: Bidirected `Fin 2` cycle plus a self-loop at `0` (`0 → 1`, `1 → 0`, `0 → 0`) has
`1` spanning tree, `3` labeled-arc Eulerian tours, and `3` multi-arc Eulerian walks. -/
theorem witness_two_cycle_self_loop_best :
    let m : Fin 2 → Fin 2 → ℕ := fun u v ↦ if u = 0 ∧ v = 0 then 1 else if u ≠ v then 1 else 0
    let G := ofArcMult m
    G.IsLoop ⟨(0, 0), ⟨0, by decide⟩⟩ ∧ G.IsBalanced ∧ G.spanningTreeCount = 1 ∧
      G.arcMultFactorialProd = 1 ∧ Fintype.card G.EulerianEdgeTour = 3 ∧
      Fintype.card G.MultiEulerianWalk = 3 ∧ multiArcWalkCount m = 3 :=
  ⟨rfl, ofArcMult_fin_two_best_eval _ 1 1 3 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

/-- Witness 4: Clockwise double `Fin 3` cycle (multiplicity `2` on `0 → 1`, `1 → 2`, `2 → 0`) has
`4` spanning trees, `arcMultFactorialProd = 8`, `24` labeled-arc Eulerian tours, and `3` multi-arc
Eulerian walks. -/
theorem witness_double_three_cycle_best :
    let m : Fin 3 → Fin 3 → ℕ := fun u v ↦ if v = u + 1 then 2 else 0
    let G := ofArcMult m
    G.IsBalanced ∧ G.spanningTreeCount = 4 ∧ G.arcMultFactorialProd = 8 ∧
      Fintype.card G.EulerianEdgeTour = 24 ∧ Fintype.card G.MultiEulerianWalk = 3 ∧
      multiArcWalkCount m = 3 := by
  intro m G
  have hbal : G.IsBalanced := by rw [isBalanced_ofArcMult_iff]; decide
  have hpos : ∀ v : Fin 3, 0 < G.outdeg v := fun v ↦ by fin_cases v <;> simp [G, m]
  have htree : G.spanningTreeCount = 4 := by
    have hZ := hbal.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (R := ℤ) 0
    rw [det_submatrix_fin_three_zero] at hZ
    simp only [G, outLaplacianMatrix_ofArcMult, Fin.sum_univ_three] at hZ
    exact_mod_cast (by simpa [m] using hZ : (G.spanningTreeCount : ℤ) = 4)
  have hfact : G.arcMultFactorialProd = 8 := by rw [arcMultFactorialProd_ofArcMult]; decide
  have hcardE : Fintype.card (Σ p : Fin 3 × Fin 3, Fin (m p.1 p.2)) = 6 := by
    rw [card_edge_ofArcMult]; decide
  have hprod_out : (∏ v : Fin 3, (G.outdeg v - 1).factorial) = 1 := by
    simp only [G, outdeg_ofArcMult]; decide
  have htour : Fintype.card G.EulerianEdgeTour = 24 := by
    rw [hbal.card_eulerianEdgeTour_eq hpos, hcardE, htree, hprod_out]
  have hwalk : Fintype.card G.MultiEulerianWalk = 3 := by
    have h := hbal.card_multiEulerianWalk_mul_arcMultFactorialProd_eq hpos
    rw [hfact, hcardE, htree, hprod_out] at h; omega
  exact ⟨hbal, htree, hfact, htour, hwalk, hwalk⟩

/-- Sharpness witness 1: on the unbalanced single-arc digraph `0 → 1` on `Fin 2`,
`arborescenceCount 1 = 1` whereas `arborescenceCount 0 = 0`, showing `IsBalanced` cannot be
omitted in `IsBalanced.arborescenceCount_eq`. -/
theorem witness_unbalanced_root_dependence :
    let G : DirectedMultigraph (Fin 2) (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
    ¬ G.IsBalanced ∧ G.arborescenceCount 1 = 1 ∧ G.arborescenceCount 0 = 0 := by
  intro G
  have hnbal : ¬ G.IsBalanced := by
    rw [isBalanced_iff]; intro h; have h0 := h 0
    simp [indeg_def, outdeg_def, inEdges_def, outEdges_def, G] at h0
  have hc0 : G.arborescenceCount 0 = 0 := by
    have hZ := G.det_submatrix_outLaplacianMatrix_one_eq_arborescenceCount (R := ℤ) 0
    rw [det_submatrix_fin_two, outLaplacianMatrix_one_apply] at hZ
    exact_mod_cast (by simpa [outdeg_def, arcMult_def, outEdges_def, G] using hZ.symm :
      (G.arborescenceCount 0 : ℤ) = 0)
  have hc1 : G.arborescenceCount 1 = 1 := by
    have hZ := G.det_submatrix_outLaplacianMatrix_one_eq_arborescenceCount (R := ℤ) 1
    rw [det_submatrix_fin_two, outLaplacianMatrix_one_apply] at hZ
    exact_mod_cast (by simpa [outdeg_def, arcMult_def, outEdges_def, G] using hZ.symm :
      (G.arborescenceCount 1 : ℤ) = 1)
  exact ⟨hnbal, hc1, hc0⟩

/-- Sharpness witness 2: on `Fin 2` with a single self-loop `0 → 0` and isolated vertex `1`,
`G` is balanced (`G.IsBalanced`), `Fintype.card G.EulerianEdgeTour = 1`, and
`G.spanningTreeCount = 0`, showing `∀ v, 0 < G.outdeg v` cannot be omitted in the BEST Theorem. -/
theorem witness_isolated_vertex_best_sharpness :
    let G : DirectedMultigraph (Fin 2) (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
    G.IsBalanced ∧ G.outdeg 1 = 0 ∧ Fintype.card G.EulerianEdgeTour = 1 ∧
      G.spanningTreeCount = 0 := by
  intro G
  have hbal : G.IsBalanced := fun v ↦ by fin_cases v <;> rfl
  have htree : G.spanningTreeCount = 0 := by
    have hZ := hbal.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (R := ℤ) 0
    rw [det_submatrix_fin_two, outLaplacianMatrix_one_apply] at hZ
    exact_mod_cast (by simpa [outdeg_def, arcMult_def, outEdges_def, G] using hZ :
      (G.spanningTreeCount : ℤ) = 0)
  have htour : Fintype.card G.EulerianEdgeTour = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨Equiv.refl (Fin 1), by decide, fun _ ↦ rfl⟩, fun _ ↦ ?_⟩
    exact Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _)
  exact ⟨hbal, rfl, htour, htree⟩

end Witnesses

end DirectedMultigraph
