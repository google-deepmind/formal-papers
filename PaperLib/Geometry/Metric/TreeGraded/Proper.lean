/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.TreeGraded.TreeGlued

/-!
# Properness of Locally Finite Rooted Tree-Glued Metric Spaces

This module characterizes properness (`ProperSpace`) for rooted tree-glued metric spaces
`Metric.TreeGluedSpace D` via radial distance decompositions from the root attaching point
`piecePt D.tree.root (D.attachChild D.tree.root)`, a general root-distance finiteness criterion,
a combinatorial finite-children and uniform edge-length lower-bound criterion, and positive and
negative witnesses (`Metric.properSpace_twoRealGluing` and
`Metric.not_properSpace_natBouquetGluing`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Metric.natBouquetTreeIndex`: countable star rooted tree index on `Option ℕ` with root `none`
  and leaves `some n` at depth `1`.
- `Metric.natBouquetGluing`: tree-gluing of `PUnit` pieces over `Metric.natBouquetTreeIndex`
  with unit-length edges `1`.

## Main results

- `Metric.TreeGluedSpace.dist_rootOrigin_piecePt_of_ne_root`,
  `Metric.TreeGluedSpace.dist_rootOrigin_piecePt`,
  `Metric.TreeGluedSpace.dist_rootOrigin_edgePt`: radial distance decompositions from the root
  attaching point to arbitrary piece points and open-edge points.
- `Metric.TreeGluedSpace.properSpace_of_finite_parDist`: properness from properness of every
  piece and finiteness of
  `{i : I | dist o (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R}` for all `R : ℝ`.
- `Metric.TreeGluedSpace.properSpace_of_finite_children_of_edgeLen_ge`: properness from
  properness of every piece, finiteness of children sets `{i : I | D.tree.parent i = j}`, and a
  uniform positive lower bound `0 < δ ≤ D.edgeLen i` on non-root edges.
- `Metric.properSpace_twoRealGluing`: positive properness witness for two copies of `ℝ` joined by
  a unit edge.
- `Metric.not_properSpace_natBouquetGluing`: negative witness showing that infinitely many unit
  edges attached at the root yield a non-proper space.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer-Verlag,
  Berlin, 1999, Chapters I.3 and I.7, ISBN 978-3-540-64324-1.
* D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, 2001, Chapters 2–3.
* Mykhailo Zarichnyi, *There is no universal proper metric spaces for asymptotic dimension 1*,
  arXiv:2211.10761 (2022) (source licensed under CC BY 4.0).

## Tags

metric space, proper space, tree-glued space, metric tree, Hopf-Rinow, locally finite
-/

public section

open Set

namespace Metric

universe u

namespace TreeGluedSpace

section Proper

variable {I : Type u} (D : TreeGluing I)

private lemma not_isAnc_root {i : I} (hi : i ≠ D.tree.root) :
    ¬ D.tree.IsAnc i D.tree.root := fun h ↦
  hi (D.tree.eq_root_of_depth_zero i
    (by have hle := h.depth_le; rw [D.tree.depth_root] at hle; omega))

/-- Radial distance formula from the root attaching point to a piece point `piecePt i p` with
`i ≠ D.tree.root`, decomposing through the parent attaching point, the gluing edge above `i`,
and the intra-piece distance in `D.X i`. -/
theorem dist_rootOrigin_piecePt_of_ne_root {i : I} (hi : i ≠ D.tree.root) (p : D.X i) :
    dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root)) (piecePt i p) =
      dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
          (piecePt (D.tree.parent i) (D.attachParent i)) +
        D.edgeLen i + dist (D.attachChild i) p := by
  have hsp := vertDist_split_edge D hi (p := ⟨i, p⟩)
    (q := ⟨D.tree.root, D.attachChild D.tree.root⟩) (D.tree.isAnc_refl i)
    (not_isAnc_root D hi)
  rw [dist_piecePt_piecePt, dist_piecePt_piecePt, vertDist_comm, hsp, chEnd_def, parEnd_def,
    vertDist_same_piece, dist_comm p (D.attachChild i), vertDist_comm D ⟨D.tree.parent i, _⟩]
  ring

/-- Radial distance formula from the root attaching point to any piece point `piecePt i p`,
decomposing through `piecePt i (D.attachChild i)` and the intra-piece distance in `D.X i`. -/
theorem dist_rootOrigin_piecePt (i : I) (p : D.X i) :
    dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root)) (piecePt i p) =
      dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
          (piecePt i (D.attachChild i)) +
        dist (D.attachChild i) p := by
  by_cases hi : i = D.tree.root
  · subst hi
    simp only [dist_self, vertDist_same_piece, dist_piecePt_piecePt, zero_add]
  · have hp := dist_rootOrigin_piecePt_of_ne_root D hi p
    have hc := dist_rootOrigin_piecePt_of_ne_root D hi (D.attachChild i)
    rw [dist_self, add_zero] at hc
    linarith

/-- Radial distance formula from the root attaching point to an open-edge point `edgePt i hi t ht`,
summing the distance to the parent attaching point and the edge parameter `t`. -/
theorem dist_rootOrigin_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) :
    dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root)) (edgePt i hi t ht) =
      dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
          (piecePt (D.tree.parent i) (D.attachParent i)) +
        t := by
  have hne : ∀ k hk a ha b hb,
      piecePt (D := D) D.tree.root (D.attachChild D.tree.root) = edgePt k hk a ha →
        edgePt i hi t ht = edgePt k hk b hb → False := by
    rintro _ _ _ _ _ _ ⟨⟩
  rw [dist_eq_selectPortal D hne, selectPortal_piecePt, selectPortal_edgePt, lowerIdx_piecePt,
    portalPairDist_def, portal_piecePt]
  have hna := not_isAnc_root D hi
  simp only [hna, decide_false, portal_edgePt_false, parEnd_def, zero_add, dist_piecePt_piecePt]

/-- If every piece `D.X i` is proper and only finitely many indices `i` have parent attaching point
within any given radius `R` of the root attaching point, then `Metric.TreeGluedSpace D` is
proper. -/
theorem properSpace_of_finite_parDist [∀ i, ProperSpace (D.X i)]
    (hfin : ∀ R : ℝ,
      {i : I | dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
        (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R}.Finite) :
    ProperSpace (TreeGluedSpace D) := by
  classical
  let o : TreeGluedSpace D := piecePt D.tree.root (D.attachChild D.tree.root)
  have hcomp (R : ℝ) : IsCompact (Metric.closedBall o R) := by
    let S : Set I := insert D.tree.root
      {i : I | dist o (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R}
    have hS : S.Finite := (hfin R).insert D.tree.root
    let E : I → Set (TreeGluedSpace D) := fun i ↦
      if hi : i = D.tree.root then ∅ else edgeArc D i hi '' Icc 0 (D.edgeLen i)
    let K : I → Set (TreeGluedSpace D) := fun i ↦
      pieceIncl D i '' Metric.closedBall (D.attachChild i) R ∪ E i
    -- Step 1: Each piece ball image and closed edge arc is compact.
    have hK (i : I) (_ : i ∈ S) : IsCompact (K i) := by
      have hP : IsCompact (pieceIncl D i '' Metric.closedBall (D.attachChild i) R) :=
        (isCompact_closedBall (D.attachChild i) R).image (isometry_pieceIncl D i).continuous
      have hE : IsCompact (E i) := by
        by_cases hi : i = D.tree.root
        · simp only [E, hi, ↓reduceDIte, isCompact_empty]
        · simp only [E, hi, ↓reduceDIte]
          refine isCompact_Icc.image_of_continuousOn
            (Metric.continuousOn_iff.mpr fun s hs ε hε ↦ ⟨ε, hε, fun t ht hts ↦ ?_⟩)
          rwa [dist_edgeArc D hi ht hs, ← Real.dist_eq]
      exact hP.union hE
    -- Step 2: Every point of `closedBall o R` lies in `⋃ i ∈ S, K i`.
    have hsub : Metric.closedBall o R ⊆ ⋃ i ∈ S, K i := by
      intro x hx
      rw [Metric.mem_closedBall, dist_comm] at hx
      cases x with
      | piecePt i p =>
        have hp : p ∈ Metric.closedBall (D.attachChild i) R := by
          rw [Metric.mem_closedBall, dist_comm]
          have hro := dist_rootOrigin_piecePt D i p
          linarith [dist_nonneg (x := o) (y := piecePt (D := D) i (D.attachChild i))]
        have hiS : i ∈ S := by
          by_cases hi : i = D.tree.root
          · exact hi ▸ mem_insert _ _
          · refine mem_insert_of_mem _ ?_
            have hne := dist_rootOrigin_piecePt_of_ne_root D hi p
            have hlen := D.edgeLen_pos i hi
            have hd := dist_nonneg (x := D.attachChild i) (y := p)
            change dist o (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R
            linarith
        exact mem_biUnion hiS (Or.inl ⟨p, hp, pieceIncl_def D i p⟩)
      | edgePt i hi t ht =>
        have hiS : i ∈ S := by
          refine mem_insert_of_mem _ ?_
          have hre := dist_rootOrigin_edgePt D hi ht
          change dist o (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R
          linarith [ht.1]
        refine mem_biUnion hiS (Or.inr ?_)
        simp only [E, hi, ↓reduceDIte]
        exact ⟨t, ⟨ht.1.le, ht.2.le⟩, edgeArc_of_mem_Ioo D hi ht⟩
    exact (hS.isCompact_biUnion hK).of_isClosed_subset Metric.isClosed_closedBall hsub
  -- Step 3: Reduce arbitrary closed balls to root-centered closed balls.
  exact ⟨fun x r ↦ (hcomp (r + dist x o)).of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall' le_rfl)⟩

private lemma finite_depth_le {I : Type u} (T : RootedTreeIndex I)
    (hdeg : ∀ j : I, {i : I | T.parent i = j}.Finite) (d : ℕ) :
    {i : I | T.depth i ≤ d}.Finite := by
  induction d with
  | zero =>
    refine (finite_singleton T.root).subset fun i hi ↦ ?_
    exact T.eq_root_of_depth_zero i (Nat.le_zero.mp hi)
  | succ d ih =>
    refine (ih.biUnion fun j _ ↦ hdeg j).subset fun i hi ↦ mem_biUnion ?_ rfl
    by_cases hroot : i = T.root
    · change T.depth (T.parent i) ≤ d
      rw [hroot, T.parent_root, T.depth_root]
      exact Nat.zero_le d
    · have hdp := T.depth_parent i hroot
      change T.depth i ≤ d + 1 at hi
      change T.depth (T.parent i) ≤ d
      omega

private lemma depth_mul_le_dist_rootOrigin {δ : ℝ}
    (hedge : ∀ i : I, i ≠ D.tree.root → δ ≤ D.edgeLen i) (i : I) :
    (D.tree.depth i : ℝ) * δ ≤
      dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
        (piecePt i (D.attachChild i)) := by
  induction hd : D.tree.depth i generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact dist_nonneg
  | succ d ih =>
    have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
    have hdp := D.tree.depth_parent i hi
    have hpar := ih (D.tree.parent i) (by omega)
    have hpar_attach := dist_rootOrigin_piecePt D (D.tree.parent i) (D.attachParent i)
    have hcur := dist_rootOrigin_piecePt_of_ne_root D hi (D.attachChild i)
    rw [dist_self, add_zero] at hcur
    have hlen := hedge i hi
    have hd_nonneg := dist_nonneg (x := D.attachChild (D.tree.parent i)) (y := D.attachParent i)
    push_cast
    linarith

/-- If every piece `D.X i` is proper, the underlying rooted tree `D.tree` is locally finite
(`{i : I | D.tree.parent i = j}` is finite for all `j`), and the non-root edge lengths admit a
uniform positive lower bound, then `Metric.TreeGluedSpace D` is proper. -/
theorem properSpace_of_finite_children_of_edgeLen_ge [∀ i, ProperSpace (D.X i)]
    (hdeg : ∀ j : I, {i : I | D.tree.parent i = j}.Finite)
    (hedge : ∃ δ : ℝ, 0 < δ ∧ ∀ i : I, i ≠ D.tree.root → δ ≤ D.edgeLen i) :
    ProperSpace (TreeGluedSpace D) := by
  obtain ⟨δ, hδ, hδ_le⟩ := hedge
  refine properSpace_of_finite_parDist D fun R ↦ ?_
  refine (finite_depth_le D.tree hdeg (⌊max 0 R / δ⌋₊ + 1)).subset fun i hi ↦ ?_
  by_cases hroot : i = D.tree.root
  · change D.tree.depth i ≤ ⌊max 0 R / δ⌋₊ + 1
    rw [hroot, D.tree.depth_root]
    exact Nat.zero_le _
  · have hdp := D.tree.depth_parent i hroot
    have hdepth_par := depth_mul_le_dist_rootOrigin D hδ_le (D.tree.parent i)
    have hpar_dist := dist_rootOrigin_piecePt D (D.tree.parent i) (D.attachParent i)
    have hd_nonneg := dist_nonneg (x := D.attachChild (D.tree.parent i)) (y := D.attachParent i)
    have hle_R : dist (piecePt (D := D) D.tree.root (D.attachChild D.tree.root))
        (piecePt (D.tree.parent i) (D.attachParent i)) ≤ R := hi
    have hmul : (D.tree.depth (D.tree.parent i) : ℝ) * δ ≤ max 0 R := by
      linarith [le_max_right (0 : ℝ) R]
    have hdiv : (D.tree.depth (D.tree.parent i) : ℝ) ≤ max 0 R / δ :=
      (le_div_iff₀ hδ).mpr hmul
    have hnat : D.tree.depth (D.tree.parent i) ≤ ⌊max 0 R / δ⌋₊ := Nat.le_floor hdiv
    change D.tree.depth i ≤ ⌊max 0 R / δ⌋₊ + 1
    omega

end Proper

end TreeGluedSpace

/-! ### Positive and Negative Properness Witnesses -/

/-- `TreeGluedSpace twoRealGluing` is a proper metric space. -/
theorem properSpace_twoRealGluing : ProperSpace (TreeGluedSpace twoRealGluing) :=
  have : ∀ b : Bool, ProperSpace (twoRealGluing.X b) := fun _ ↦ (inferInstance : ProperSpace ℝ)
  TreeGluedSpace.properSpace_of_finite_parDist twoRealGluing fun _ ↦ Set.toFinite _

/-- Rooted star tree index on `Option ℕ` with root `none` and countably many leaves `some n` at
depth `1`. -/
@[expose] def natBouquetTreeIndex : RootedTreeIndex (Option ℕ) where
  root := none
  parent _ := none
  depth x := match x with | none => 0 | some _ => 1
  parent_root := rfl
  depth_root := rfl
  depth_parent x hx := by
    cases x with
    | none => exact absurd rfl hx
    | some _ => rfl
  eq_root_of_depth_zero x hx := by
    cases x with
    | none => rfl
    | some _ => cases hx

/-- Tree-gluing of `PUnit` pieces over `natBouquetTreeIndex` with unit-length edges `1`,
forming a countable-valence bouquet of unit intervals attached at the root. -/
@[expose] def natBouquetGluing : TreeGluing (Option ℕ) where
  tree := natBouquetTreeIndex
  X _ := PUnit
  instMetric _ := inferInstance
  attachChild _ := PUnit.unit
  attachParent _ := PUnit.unit
  edgeLen _ := 1
  edgeLen_pos _ _ := zero_lt_one

private lemma natBouquet_some_ne_root (k : ℕ) :
    (some k : Option ℕ) ≠ natBouquetGluing.tree.root :=
  Option.some_ne_none k

private lemma not_isAnc_natBouquet_some {a b : ℕ} (hab : a ≠ b) :
    ¬ natBouquetGluing.tree.IsAnc (some a) (some b) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => exact hab (Option.some.inj hk.symm)
  | succ k =>
    rw [RootedTreeIndex.anc_succ_right] at hk
    have hroot : natBouquetGluing.tree.anc k none = none := natBouquetGluing.tree.anc_root k
    change natBouquetGluing.tree.anc k none = some a at hk
    rw [hroot] at hk
    cases hk

private lemma dist_natBouquetGluing_midpoint {m n : ℕ} (hmn : m ≠ n)
    (hm : (0 : ℝ) < 1 / 2 ∧ 1 / 2 < natBouquetGluing.edgeLen (some m))
    (hn : (0 : ℝ) < 1 / 2 ∧ 1 / 2 < natBouquetGluing.edgeLen (some n)) :
    dist (TreeGluedSpace.edgePt (D := natBouquetGluing) (some m) (natBouquet_some_ne_root m)
        (1 / 2) hm)
      (TreeGluedSpace.edgePt (D := natBouquetGluing) (some n) (natBouquet_some_ne_root n)
        (1 / 2) hn) = 1 := by
  have hne : ∀ k hk a ha b hb,
      TreeGluedSpace.edgePt (D := natBouquetGluing) (some m) (natBouquet_some_ne_root m)
          (1 / 2) hm =
          TreeGluedSpace.edgePt k hk a ha →
        TreeGluedSpace.edgePt (D := natBouquetGluing) (some n) (natBouquet_some_ne_root n)
            (1 / 2) hn =
          TreeGluedSpace.edgePt k hk b hb → False := by
    rintro k hk a ha b hb ⟨⟩ h2
    cases h2
    exact hmn rfl
  rw [TreeGluedSpace.dist_eq_selectPortal natBouquetGluing hne,
    TreeGluedSpace.selectPortal_edgePt, TreeGluedSpace.selectPortal_edgePt,
    TreeGluedSpace.lowerIdx_edgePt, TreeGluedSpace.lowerIdx_edgePt]
  have h1 := not_isAnc_natBouquet_some hmn
  have h2 := not_isAnc_natBouquet_some hmn.symm
  simp only [h1, h2, decide_false, TreeGluedSpace.portalPairDist_def,
    TreeGluedSpace.portal_edgePt_false, TreeGluedSpace.parEnd_def]
  have hvd : TreeGluedSpace.vertDist natBouquetGluing
      ⟨natBouquetGluing.tree.parent (some m), natBouquetGluing.attachParent (some m)⟩
      ⟨natBouquetGluing.tree.parent (some n), natBouquetGluing.attachParent (some n)⟩ = 0 := by
    change TreeGluedSpace.vertDist natBouquetGluing ⟨none, PUnit.unit⟩ ⟨none, PUnit.unit⟩ = 0
    exact TreeGluedSpace.vertDist_self natBouquetGluing _
  rw [hvd]
  norm_num

/-- `TreeGluedSpace natBouquetGluing` is not proper: the unit closed ball around the root contains
the infinite `1`-separated set of edge midpoints, which admits no finite `(1 / 4)`-net. -/
theorem not_properSpace_natBouquetGluing :
    ¬ ProperSpace (TreeGluedSpace natBouquetGluing) := by
  intro hprop
  let o : TreeGluedSpace natBouquetGluing :=
    TreeGluedSpace.piecePt natBouquetGluing.tree.root
      (natBouquetGluing.attachChild natBouquetGluing.tree.root)
  have ht (k : ℕ) : (0 : ℝ) < 1 / 2 ∧ 1 / 2 < natBouquetGluing.edgeLen (some k) :=
    ⟨by norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩
  let x : ℕ → TreeGluedSpace natBouquetGluing := fun k ↦
    TreeGluedSpace.edgePt (some k) (natBouquet_some_ne_root k) (1 / 2) (ht k)
  -- Step 1: Every edge midpoint lies in the closed unit ball around the root attaching point.
  have hmem (n : ℕ) : x n ∈ Metric.closedBall o 1 := by
    rw [Metric.mem_closedBall, dist_comm]
    have hd := TreeGluedSpace.dist_rootOrigin_edgePt natBouquetGluing
      (natBouquet_some_ne_root n) (ht n)
    have hpar : dist o (TreeGluedSpace.piecePt (D := natBouquetGluing)
        (natBouquetGluing.tree.parent (some n)) (natBouquetGluing.attachParent (some n))) = 0 :=
      dist_self o
    change dist o (x n) ≤ 1
    dsimp only [o, x] at hd hpar ⊢
    rw [hd, hpar, zero_add]
    norm_num
  -- Step 2: Properness yields a finite `(1 / 4)`-net, hence two midpoints at distance `< 1 / 2`.
  have htb : TotallyBounded (Metric.closedBall o 1) :=
    (hprop.isCompact_closedBall o 1).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (1 / 4) (by norm_num)
  have hcov (n : ℕ) : ∃ y ∈ t, dist (x n) y < 1 / 4 := by
    simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using ht_cov (hmem n)
  choose φ hφ_mem hφ_dist using hcov
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨φ k, hφ_mem k⟩ : t))
  have hφ_eq : φ m = φ n := congrArg Subtype.val heq
  have hdist_lt : dist (x m) (x n) < 1 / 2 := by
    have htri := dist_triangle (x m) (φ m) (x n)
    have hm := hφ_dist m
    have hn := hφ_dist n
    rw [← hφ_eq, dist_comm (x n) (φ m)] at hn
    linarith
  -- Step 3: Distinct edge midpoints are at distance `1`, contradicting `dist (x m) (x n) < 1 / 2`.
  have hdist_eq : dist (x m) (x n) = 1 := dist_natBouquetGluing_midpoint hmn (ht m) (ht n)
  linarith

end Metric
