module

public import PaperLib.Topology.CWComplex.Connectedness
public import PaperLib.Topology.CWComplex.SubcomplexCollapse
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Order.ProjIcc
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.WedgeSum
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.Topology.CWComplex.Classical.Covering
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Quotient
import TauCeti.Topology.MetricSpace.Pseudo.Pi

/-!
# Classification, Free Fundamental Group, and Asphericity of One-Dimensional CW Complexes

This module proves the homotopy classification of connected Hausdorff CW complexes of cellular
dimension at most `1`: every such complex in any universe `Type u` is homotopy equivalent to a
wedge of circles `TauCeti.WedgeSum (fun _ : S ↦ (1 : Circle))`, and consequently is aspherical
(`TauCeti.IsAspherical`) with free fundamental group (`IsFreeGroup`).

The proof proceeds in four geometric steps under standard Lean axioms:

1. **Contractibility of `1`-dimensional CW trees**
   (`Topology.CWComplex.contractibleSpace_of_isTree_oneSkeletonGraph`): if a Hausdorff CW complex
   has cellular dimension at most `1` and its `1`-skeleton graph is simple and a tree, root-geodesic
   contraction along unique simple paths to a chosen root `0`-cell contracts the complex to a point.
2. **Spanning-tree `1`-subcomplexes** (`Topology.CWComplex.exists_spanningTreeSubcomplex`): every
   connected Hausdorff CW complex `C` of arbitrary dimension contains a contractible `1`-dimensional
   subcomplex `E ≤ C` containing every `0`-cell of `C` whose `1`-cells biject with the edges of a
   spanning tree of `(OneSkeletonGraph C).toSimpleGraph`.
3. **One-vertex `1`-complexes as wedges of circles**
   (`Topology.CWComplex.homeomorphWedgeCirclesOfUniqueZeroCell`): any Hausdorff CW complex on a
   whole space `Q` with a unique `0`-cell and no cells of dimension `≥ 2` is canonically
   homeomorphic to the wedge of circles indexed by `cell (univ : Set Q) 1`.
4. **Homotopy equivalence, free fundamental group, and universal-cover asphericity**: collapsing a
   spanning-tree subcomplex via `Subcomplex.collapseHomotopyEquiv` identifies any connected
   `1`-dimensional CW complex up to homotopy with the wedge of circles on its off-tree `1`-cells.
   Lifting the CW structure of any wedge of circles in `Type u` to its universal cover produces a
   simply connected `1`-dimensional CW complex, whose wedge-of-circles model must have empty index
   type and is therefore contractible, establishing asphericity across all universes.

## Main declarations

- `Topology.CWComplex.cellDim_le_one_iff_forall_isEmpty_cell`: characterization of
  `cellDim C ≤ (1 : ℕ∞)` by emptiness of `cell C n` for all `n ≥ 2`.
- `Topology.CWComplex.contractibleSpace_of_isTree_oneSkeletonGraph`: contractibility of Hausdorff
  `1`-dimensional CW complexes with simple tree `1`-skeleton.
- `Topology.CWComplex.exists_spanningTreeSubcomplex`: existence of a contractible spanning-tree
  `1`-subcomplex in any connected Hausdorff CW complex.
- `Topology.CWComplex.homeomorphWedgeCirclesOfUniqueZeroCell`: canonical homeomorphism from a
  single-vertex `1`-dimensional Hausdorff CW complex to a wedge of circles.
- `Topology.CWComplex.exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one`,
  `Topology.CWComplex.exists_homotopyEquiv_wedgeCircles_of_cellDim_univ_le_one`: homotopy
  equivalence of any connected Hausdorff CW complex of dimension `≤ 1` with a wedge of circles.
- `Topology.CWComplex.isFreeGroup_fundamentalGroup_of_cellDim_le_one`,
  `Topology.CWComplex.isFreeGroup_fundamentalGroup_subspace_of_cellDim_le_one`: freeness of the
  fundamental group of a path-connected `1`-dimensional Hausdorff CW complex.
- `Topology.CWComplex.isAspherical_wedgeCircles`,
  `Topology.CWComplex.isEilenbergMacLaneSpaceOne_wedgeCircles`,
  `Topology.CWComplex.isAspherical_of_cellDim_le_one`,
  `Topology.CWComplex.isAspherical_subspace_of_cellDim_le_one`,
  `Topology.CWComplex.exists_isEilenbergMacLaneSpaceOne_freeGroup_of_cellDim_le_one`:
  universe-polymorphic asphericity and `K(F, 1)` classification of `1`-dimensional CW complexes.
- `Topology.CWComplex.wedgeCircles_fin_two_onedim_witness`,
  `Topology.CWComplex.sphere_two_cellDim_two_not_isAspherical`: positive non-abelian `1`-dimensional
  witness and `2`-dimensional sharpness counterexample (`S²`).

## References

* Jerzy Dydak, *Splitting of homotopy idempotents revisited*, arXiv:2408.02785 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Real Set Topology Topology.RelCWComplex TauCeti
open PaperLib (SubspaceCollapse)
open scoped ContinuousMap unitInterval

universe u

namespace Topology.CWComplex

/-! ### 1. Dimension Characterization and Tree `1`-Complex Contraction -/

section DimensionBound

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- A relative CW complex has cellular dimension at most `1` if and only if it has no cells of
dimension `2` or higher. -/
theorem cellDim_le_one_iff_forall_isEmpty_cell :
    cellDim C ≤ (1 : ℕ∞) ↔ ∀ n ≥ 2, IsEmpty (cell C n) := by
  rw [cellDim_le_iff]
  constructor
  · intro h n hn
    refine not_nonempty_iff.mp fun hne ↦ ?_
    have hle : n ≤ 1 := by exact_mod_cast WithBot.coe_le_coe.mp (h n hne)
    omega
  · intro h n hne
    by_cases hn : 2 ≤ n
    · exact ((h n hn).false hne.some).elim
    · have hle : n ≤ 1 := by omega
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast hle)

end DimensionBound

/-- The two points `±1` of `sphere (0 : Fin 1 → ℝ) 1`. -/
private lemma mem_sphere_fin_one_iff (t : Fin 1 → ℝ) :
    t ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ t = (fun _ ↦ (1 : ℝ)) ∨ t = (fun _ ↦ (-1 : ℝ)) := by
  rw [Pi.mem_sphere_unique, Pi.zero_apply, mem_sphere_zero_iff_norm, Real.norm_eq_abs,
    abs_eq zero_le_one]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ funext fun i ↦ Subsingleton.elim i default ▸ h1)
      (fun hm1 ↦ funext fun i ↦ Subsingleton.elim i default ▸ hm1),
    fun h ↦ h.imp (fun h1 ↦ congrFun h1 default) (fun hm1 ↦ congrFun hm1 default)⟩

/-- Real clamping onto `[0, 1]`. -/
private def clamp01 (s : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_subtypeVal.comp continuous_projIcc

private lemma clamp01_mem_Icc (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one s).property

private lemma clamp01_of_nonpos {s : ℝ} (hs : s ≤ 0) : clamp01 s = 0 :=
  congrArg Subtype.val (projIcc_of_le_left zero_le_one hs)

private lemma clamp01_of_one_le {s : ℝ} (hs : 1 ≤ s) : clamp01 s = 1 :=
  congrArg Subtype.val (projIcc_of_right_le zero_le_one hs)

private lemma clamp01_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hs)

section TreeContraction

variable {X : Type u} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- Point of `C` corresponding to a `0`-cell `u : cell C 0`. -/
private def zeroCellPt (u : cell C 0) : C :=
  ⟨map (C := C) 0 u ![],
    closedCell_subset_complex 0 u
      (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩

/-- The `1`-skeleton simple graph transported directly onto the vertex type `cell C 0`. -/
private def zeroCellGraph : SimpleGraph (cell C 0) where
  Adj u v := u ≠ v ∧ (OneSkeletonGraph C).Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Graph isomorphism between `zeroCellGraph` and `(OneSkeletonGraph C).toSimpleGraph`. -/
private def zeroCellGraphIso :
    zeroCellGraph (C := C) ≃g (OneSkeletonGraph C).toSimpleGraph where
  toFun u := ⟨u, trivial⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, Graph.toSimpleGraph_adj, zeroCellGraph, ne_eq]
    exact and_congr_left' (not_congr ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩)

private lemma cellFrontier_one_eq_pair (j : cell C 1) :
    cellFrontier (C := C) 1 j =
      {map (C := C) 1 j (fun _ ↦ (1 : ℝ)), map (C := C) 1 j (fun _ ↦ (-1 : ℝ))} := by
  ext z
  simp only [cellFrontier, mem_image, mem_sphere_fin_one_iff, mem_insert_iff, mem_singleton_iff]
  exact ⟨by rintro ⟨t, rfl | rfl, rfl⟩; exacts [.inl rfl, .inr rfl],
    by rintro (rfl | rfl); exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]⟩

/-- Orientation sign `+1` or `-1` choosing `-1` as the initial endpoint `u` of `j`. -/
private def orientSign (j : cell C 1) (u : cell C 0) : ℝ :=
  @ite _ (map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) = map (C := C) 0 u ![])
    (Classical.propDecidable _) 1 (-1)

private lemma orientSign_sq (j : cell C 1) (u : cell C 0) :
    orientSign j u * orientSign j u = 1 := by
  simp only [orientSign]; split_ifs <;> norm_num

private lemma abs_orientSign (j : cell C 1) (u : cell C 0) : |orientSign j u| = 1 := by
  simp only [orientSign]; split_ifs <;> norm_num

/-- Clamped affine parameterization `ℝ → closedBall (0 : Fin 1 → ℝ) 1` traversing `j` from `u`. -/
private def edgeParam (j : cell C 1) (u : cell C 0) (s : ℝ) : closedBall (0 : Fin 1 → ℝ) 1 :=
  ⟨fun _ ↦ orientSign j u * (2 * clamp01 s - 1), by
    rw [Pi.mem_closedBall_unique, Pi.zero_apply, mem_closedBall_zero_iff, Real.norm_eq_abs,
      abs_mul, abs_orientSign, one_mul, abs_le]
    have h := clamp01_mem_Icc s
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private lemma continuous_edgeParam (j : cell C 1) (u : cell C 0) : Continuous (edgeParam j u) :=
  (continuous_pi fun _ ↦ continuous_const.mul
    ((continuous_const.mul continuous_clamp01).sub continuous_const)).subtype_mk _

/-- Oriented continuous edge curve `ℝ → C` along `j` starting at `u`. -/
private def edgeCurve (j : cell C 1) (u : cell C 0) : C(ℝ, C) :=
  ⟨fun s ↦ ⟨map (C := C) 1 j (edgeParam j u s).val,
      closedCell_subset_complex 1 j ⟨_, (edgeParam j u s).property, rfl⟩⟩,
    ((RelCWComplex.continuousOn 1 j).domRestrict.comp (continuous_edgeParam j u)).subtype_mk _⟩

private lemma map_one_endpoints_of_isLink {j : cell C 1} {u v : cell C 0}
    (hlink : (OneSkeletonGraph C).IsLink j u v) :
    (map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) = map (C := C) 0 u ![] ∧
      map (C := C) 1 j (fun _ ↦ (1 : ℝ)) = map (C := C) 0 v ![]) ∨
    (map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) = map (C := C) 0 v ![] ∧
      map (C := C) 1 j (fun _ ↦ (1 : ℝ)) = map (C := C) 0 u ![]) := by
  have hpair : ({map (C := C) 1 j (fun _ ↦ (1 : ℝ)),
      map (C := C) 1 j (fun _ ↦ (-1 : ℝ))} : Set X) =
      {map (C := C) 0 u ![], map (C := C) 0 v ![]} := by
    rw [← cellFrontier_one_eq_pair, ← OneSkeletonGraph.isLink_iff_pair]
    exact hlink
  rw [pair_eq_pair_iff] at hpair
  rcases hpair with ⟨h1, hm1⟩ | ⟨h1, hm1⟩
  · exact .inr ⟨hm1, h1⟩
  · exact .inl ⟨hm1, h1⟩

private lemma edgeCurve_of_nonpos {j : cell C 1} {u v : cell C 0} (huv : u ≠ v)
    (hlink : (OneSkeletonGraph C).IsLink j u v) {s : ℝ} (hs : s ≤ 0) :
    edgeCurve j u s = zeroCellPt u := by
  apply Subtype.ext
  change map (C := C) 1 j (fun _ ↦ orientSign j u * (2 * clamp01 s - 1)) = map (C := C) 0 u ![]
  rw [clamp01_of_nonpos hs]
  rcases map_one_endpoints_of_isLink hlink with ⟨hm1, _⟩ | ⟨hm1, h1⟩
  · simp only [orientSign, hm1, ↓reduceIte]
    norm_num
    exact hm1
  · have hne : map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) ≠ map (C := C) 0 u ![] := by
      rw [hm1]; exact fun h ↦ huv (RelCWComplex.injective_map_zero C h.symm)
    simp only [orientSign, hne, ↓reduceIte]
    norm_num
    exact h1

private lemma edgeCurve_of_one_le {j : cell C 1} {u v : cell C 0} (huv : u ≠ v)
    (hlink : (OneSkeletonGraph C).IsLink j u v) {s : ℝ} (hs : 1 ≤ s) :
    edgeCurve j u s = zeroCellPt v := by
  apply Subtype.ext
  change map (C := C) 1 j (fun _ ↦ orientSign j u * (2 * clamp01 s - 1)) = map (C := C) 0 v ![]
  rw [clamp01_of_one_le hs]
  rcases map_one_endpoints_of_isLink hlink with ⟨hm1, h1⟩ | ⟨hm1, _⟩
  · simp only [orientSign, hm1, ↓reduceIte]
    norm_num
    exact h1
  · have hne : map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) ≠ map (C := C) 0 u ![] := by
      rw [hm1]; exact fun h ↦ huv (RelCWComplex.injective_map_zero C h.symm)
    simp only [orientSign, hne, ↓reduceIte]
    norm_num
    exact hm1

/-- Normalized coordinate `s ∈ [0, 1]` of `y ∈ closedBall 0 1` along `j` oriented from `u`. -/
private def edgeCoord (j : cell C 1) (u : cell C 0) (y : closedBall (0 : Fin 1 → ℝ) 1) : ℝ :=
  (orientSign j u * y.val 0 + 1) / 2

private lemma edgeCoord_mem_Icc (j : cell C 1) (u : cell C 0)
    (y : closedBall (0 : Fin 1 → ℝ) 1) : edgeCoord j u y ∈ Icc (0 : ℝ) 1 := by
  have hy : |y.val 0| ≤ 1 := by
    have := Pi.mem_closedBall_unique.1 y.property
    simpa [dist_zero_right, Real.norm_eq_abs] using this
  have hprod : |orientSign j u * y.val 0| ≤ 1 := by
    rw [abs_mul, abs_orientSign, one_mul]; exact hy
  rw [abs_le] at hprod
  exact ⟨by dsimp [edgeCoord]; linarith, by dsimp [edgeCoord]; linarith⟩

private lemma edgeCurve_edgeCoord (j : cell C 1) (u : cell C 0)
    (y : closedBall (0 : Fin 1 → ℝ) 1) :
    edgeCurve j u (edgeCoord j u y) =
      ⟨map (C := C) 1 j y.val, closedCell_subset_complex 1 j ⟨y.val, y.property, rfl⟩⟩ := by
  apply Subtype.ext
  change map (C := C) 1 j (fun _ ↦ orientSign j u * (2 * clamp01 (edgeCoord j u y) - 1)) =
    map (C := C) 1 j y.val
  rw [clamp01_of_mem (edgeCoord_mem_Icc j u y)]
  congr 1; ext i; rw [Subsingleton.elim i 0]
  have hsq := orientSign_sq j u
  dsimp [edgeCoord]; linear_combination y.val 0 * hsq

private lemma mem_sphere_of_map_one_eq_map_zero {j : cell C 1} {w : cell C 0}
    {y : closedBall (0 : Fin 1 → ℝ) 1} (hy : map (C := C) 1 j y.val = map (C := C) 0 w ![]) :
    y.val ∈ sphere (0 : Fin 1 → ℝ) 1 := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 y.property) with hlt | heq
  · exfalso
    have hdisj : Disjoint (openCell (C := C) 1 j) (openCell (C := C) 0 w) :=
      disjoint_openCell_of_ne (by simp)
    exact hdisj.notMem_of_mem_left ⟨y.val, mem_ball_zero_iff.2 hlt, rfl⟩
      (by rw [openCell_zero_eq_singleton]; exact hy)
  · exact mem_sphere_zero_iff_norm.2 heq

private lemma edgeCoord_eq_zero_of_map_eq_left {j : cell C 1} {u v : cell C 0} (huv : u ≠ v)
    (hlink : (OneSkeletonGraph C).IsLink j u v) {y : closedBall (0 : Fin 1 → ℝ) 1}
    (hy : map (C := C) 1 j y.val = map (C := C) 0 u ![]) :
    edgeCoord j u y = 0 := by
  have hne0 : map (C := C) 0 u ![] ≠ map (C := C) 0 v ![] := fun h ↦
    huv (RelCWComplex.injective_map_zero C h)
  rcases (mem_sphere_fin_one_iff y.val).1 (mem_sphere_of_map_one_eq_map_zero hy) with hy1 | hym1
  · rw [hy1] at hy
    rcases map_one_endpoints_of_isLink hlink with ⟨_, h1⟩ | ⟨hm1, _⟩
    · exact False.elim (hne0 (hy.symm.trans h1))
    · have hne : map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) ≠ map (C := C) 0 u ![] :=
        hm1.symm ▸ hne0.symm
      dsimp only [edgeCoord]
      rw [congrFun hy1 0]
      simp [orientSign, hne]
  · rw [hym1] at hy
    rcases map_one_endpoints_of_isLink hlink with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · dsimp only [edgeCoord]
      rw [congrFun hym1 0]
      simp [orientSign, hm1]
    · exact False.elim (hne0 (hy.symm.trans hm1))

private lemma edgeCoord_eq_one_of_map_eq_right {j : cell C 1} {u v : cell C 0} (huv : u ≠ v)
    (hlink : (OneSkeletonGraph C).IsLink j u v) {y : closedBall (0 : Fin 1 → ℝ) 1}
    (hy : map (C := C) 1 j y.val = map (C := C) 0 v ![]) :
    edgeCoord j u y = 1 := by
  have hne0 : map (C := C) 0 u ![] ≠ map (C := C) 0 v ![] := fun h ↦
    huv (RelCWComplex.injective_map_zero C h)
  rcases (mem_sphere_fin_one_iff y.val).1 (mem_sphere_of_map_one_eq_map_zero hy) with hy1 | hym1
  · rw [hy1] at hy
    rcases map_one_endpoints_of_isLink hlink with ⟨hm1, _⟩ | ⟨_, h1⟩
    · dsimp only [edgeCoord]
      rw [congrFun hy1 0]
      simp [orientSign, hm1]
    · exact False.elim (hne0 (h1.symm.trans hy))
  · rw [hym1] at hy
    rcases map_one_endpoints_of_isLink hlink with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · exact False.elim (hne0 (hm1.symm.trans hy))
    · have hne : map (C := C) 1 j (fun _ ↦ (-1 : ℝ)) ≠ map (C := C) 0 u ![] :=
        hm1.symm ▸ hne0.symm
      dsimp only [edgeCoord]
      rw [congrFun hym1 0]
      simp [orientSign, hne]

/-- Selected `1`-cell witnessing an adjacency in `zeroCellGraph (C := C)`. -/
private def adjCell {u v : cell C 0} (hadj : (zeroCellGraph (C := C)).Adj u v) : cell C 1 :=
  hadj.2.choose

private lemma adjCell_isLink {u v : cell C 0} (hadj : (zeroCellGraph (C := C)).Adj u v) :
    (OneSkeletonGraph C).IsLink (adjCell hadj) u v :=
  hadj.2.choose_spec

/-- Piecewise-edge trajectory `ℝ → C` traversing a walk in `zeroCellGraph (C := C)` at unit
speed. -/
private def walkCurveFun : ∀ {u v : cell C 0}, (zeroCellGraph (C := C)).Walk u v → ℝ → C
  | u, _, .nil => fun _ ↦ zeroCellPt u
  | u, _, .cons hadj q => fun s ↦
      if s ≤ 1 then edgeCurve (adjCell hadj) u s else walkCurveFun q (s - 1)

private lemma walkCurveFun_of_nonpos :
    ∀ {u v : cell C 0} (p : (zeroCellGraph (C := C)).Walk u v) {s : ℝ},
      s ≤ 0 → walkCurveFun p s = zeroCellPt u
  | _, _, .nil, _, _ => rfl
  | u, _, .cons hadj _, s, hs => by
      have hs1 : s ≤ 1 := by linarith
      simp only [walkCurveFun, hs1, ↓reduceIte]
      exact edgeCurve_of_nonpos hadj.1 (adjCell_isLink hadj) hs

private lemma walkCurveFun_of_length_le :
    ∀ {u v : cell C 0} (p : (zeroCellGraph (C := C)).Walk u v) {s : ℝ},
      (p.length : ℝ) ≤ s → walkCurveFun p s = zeroCellPt v
  | _, _, .nil, _, _ => rfl
  | u, _, .cons hadj q, s, hs => by
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hs
      by_cases hs1 : s ≤ 1
      · have hq0 : q.length = 0 := by
          have : (q.length : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        cases q with
        | nil =>
          simp only [walkCurveFun, hs1, ↓reduceIte]
          simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_add] at hs
          exact edgeCurve_of_one_le hadj.1 (adjCell_isLink hadj) hs
        | cons _ _ => simp at hq0
      · simp only [walkCurveFun, hs1, ↓reduceIte]
        exact walkCurveFun_of_length_le q (by linarith)

private lemma continuous_walkCurveFun :
    ∀ {u v : cell C 0} (p : (zeroCellGraph (C := C)).Walk u v), Continuous (walkCurveFun p)
  | _, _, .nil => continuous_const
  | u, _, .cons hadj q => by
      dsimp only [walkCurveFun]
      refine Continuous.if_le (edgeCurve (adjCell hadj) u).continuous
        ((continuous_walkCurveFun q).comp (continuous_id.sub continuous_const))
        continuous_id continuous_const fun s hs ↦ ?_
      subst hs
      rw [sub_self, walkCurveFun_of_nonpos q le_rfl]
      exact edgeCurve_of_one_le hadj.1 (adjCell_isLink hadj) le_rfl

private lemma walkCurveFun_concat_of_le :
    ∀ {u v w : cell C 0} (p : (zeroCellGraph (C := C)).Walk u v)
      (hadj : (zeroCellGraph (C := C)).Adj v w)
      {s : ℝ}, s ≤ (p.length : ℝ) → walkCurveFun (p.concat hadj) s = walkCurveFun p s
  | u, _, _, .nil, hadj, s, hs => by
      simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero] at hs
      have hs1 : s ≤ 1 := by linarith
      simp only [SimpleGraph.Walk.concat_nil, walkCurveFun, hs1, ↓reduceIte]
      exact edgeCurve_of_nonpos hadj.1 (adjCell_isLink hadj) hs
  | _, _, _, .cons _ q, hadj, s, hs => by
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hs
      simp only [SimpleGraph.Walk.concat_cons, walkCurveFun]
      split_ifs with hs1
      · rfl
      · exact walkCurveFun_concat_of_le q hadj (by linarith)

private lemma walkCurveFun_concat_of_ge :
    ∀ {u v w : cell C 0} (p : (zeroCellGraph (C := C)).Walk u v)
      (hadj : (zeroCellGraph (C := C)).Adj v w)
      {s : ℝ}, (p.length : ℝ) ≤ s →
      walkCurveFun (p.concat hadj) s = edgeCurve (adjCell hadj) v (s - p.length)
  | _, _, _, .nil, hadj, s, hs => by
      simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, sub_zero] at hs ⊢
      simp only [SimpleGraph.Walk.concat_nil, walkCurveFun]
      split_ifs with hs1
      · rfl
      · exact (edgeCurve_of_one_le hadj.1 (adjCell_isLink hadj) (by linarith)).symm
  | _, _, _, .cons h₁ q, hadj, s, hs => by
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hs ⊢
      simp only [SimpleGraph.Walk.concat_cons, walkCurveFun]
      split_ifs with hs1
      · have hs_eq : s = 1 := le_antisymm hs1 (by linarith [Nat.cast_nonneg (α := ℝ) q.length])
        have hq0 : q.length = 0 := by
          have : (q.length : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        cases q with
        | nil =>
          subst hs_eq
          simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_add, sub_self]
          rw [edgeCurve_of_one_le h₁.1 (adjCell_isLink h₁) le_rfl,
            edgeCurve_of_nonpos hadj.1 (adjCell_isLink hadj) le_rfl]
        | cons _ _ => simp at hq0
      · rw [walkCurveFun_concat_of_ge q hadj (by linarith)]
        ring_nf

variable [T2Space X]

/-- **Every `1`-dimensional Hausdorff CW tree is contractible.** If `C` has cellular dimension at
most `1` and `OneSkeletonGraph C` is a simple graph whose underlying `SimpleGraph` is a tree, then
`C` is contractible. -/
theorem contractibleSpace_of_isTree_oneSkeletonGraph (hSimple : (OneSkeletonGraph C).Simple)
    (htree : (OneSkeletonGraph C).toSimpleGraph.IsTree) (hdim : cellDim C ≤ (1 : ℕ∞)) :
    ContractibleSpace C := by
  have _ : (OneSkeletonGraph C).Simple := hSimple
  have hT : (zeroCellGraph (C := C)).IsTree := zeroCellGraphIso.isTree_iff.mpr htree
  have hempty : ∀ n ≥ 2, IsEmpty (cell C n) := cellDim_le_one_iff_forall_isEmpty_cell.mp hdim
  obtain ⟨r₀⟩ : Nonempty (cell C 0) := hT.connected.nonempty
  let treePath (v : cell C 0) : (zeroCellGraph (C := C)).Walk r₀ v :=
    (hT.existsUnique_path r₀ v).choose
  have htreePath_isPath (v : cell C 0) : (treePath v).IsPath :=
    (hT.existsUnique_path r₀ v).choose_spec.1
  let depth (v : cell C 0) : ℕ := (treePath v).length
  have hparent_child (j : cell C 1) :
      ∃ (u w : cell C 0) (hadj : (zeroCellGraph (C := C)).Adj u w),
        adjCell hadj = j ∧ treePath w = (treePath u).concat hadj := by
    obtain ⟨x, y, hxy_eq⟩ := exists_cellFrontier_one_eq (C := C) j
    have hlink : (OneSkeletonGraph C).IsLink j x y := hxy_eq
    have hadj_xy : (zeroCellGraph (C := C)).Adj x y := ⟨hlink.ne, ⟨j, hlink⟩⟩
    by_cases hx_mem : x ∈ (treePath y).support
    · exact ⟨x, y, hadj_xy, (adjCell_isLink hadj_xy).eq hlink,
        hT.isAcyclic.path_concat (htreePath_isPath x) (htreePath_isPath y) hadj_xy hx_mem⟩
    · have hy_mem := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (htreePath_isPath x) (htreePath_isPath y) hadj_xy hx_mem
      exact ⟨y, x, hadj_xy.symm, (adjCell_isLink hadj_xy.symm).eq hlink.symm,
        hT.isAcyclic.path_concat (htreePath_isPath y) (htreePath_isPath x) hadj_xy.symm hy_mem⟩
  let parent (j : cell C 1) : cell C 0 := (hparent_child j).choose
  let child (j : cell C 1) : cell C 0 := (hparent_child j).choose_spec.choose
  let pcAdj (j : cell C 1) : (zeroCellGraph (C := C)).Adj (parent j) (child j) :=
    (hparent_child j).choose_spec.choose_spec.choose
  have hpc_cell (j : cell C 1) : adjCell (pcAdj j) = j :=
    (hparent_child j).choose_spec.choose_spec.choose_spec.1
  have hpc_path (j : cell C 1) : treePath (child j) = (treePath (parent j)).concat (pcAdj j) :=
    (hparent_child j).choose_spec.choose_spec.choose_spec.2
  have hpc_depth (j : cell C 1) : depth (child j) = depth (parent j) + 1 := by
    dsimp [depth]; rw [hpc_path j, SimpleGraph.Walk.length_concat]
  let H₀ (t : I) (v : cell C 0) : C :=
    walkCurveFun (treePath v) ((1 - (t : ℝ)) * (depth v : ℝ))
  let H₁ (t : I) (j : cell C 1) (y : closedBall (0 : Fin 1 → ℝ) 1) : C :=
    walkCurveFun (treePath (child j))
      ((1 - (t : ℝ)) * ((depth (parent j) : ℝ) + edgeCoord j (parent j) y))
  have hmem_open (x : C) :
      Nonempty (Σ n : ℕ, {j : cell C n // (x : X) ∈ openCell (C := C) n j}) := by
    have hx : (x : X) ∈ ⋃ (n : ℕ) (j : cell C n), openCell (C := C) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact x.property
    obtain ⟨n, j, hxj⟩ : ∃ (n : ℕ) (j : cell C n), (x : X) ∈ openCell (C := C) n j := by
      simpa only [mem_iUnion] using hx
    exact ⟨⟨n, ⟨j, hxj⟩⟩⟩
  let openCellOf (x : C) : Σ n : ℕ, {j : cell C n // (x : X) ∈ openCell (C := C) n j} :=
    (hmem_open x).some
  have hopenCellOf_eq (x : C) (n : ℕ) (j : cell C n) (hx : (x : X) ∈ openCell (C := C) n j) :
      openCellOf x = ⟨n, ⟨j, hx⟩⟩ := by
    rcases hc : openCellOf x with ⟨n', ⟨j', hx'⟩⟩
    have heq : (⟨n', j'⟩ : Σ m, cell C m) = ⟨n, j⟩ :=
      RelCWComplex.eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x.val, hx', hx⟩)
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj heq
    obtain rfl : j' = j := eq_of_heq hj
    rfl
  let H : I × C → C := fun ⟨t, x⟩ ↦
    match openCellOf x with
    | ⟨0, ⟨v, _⟩⟩ => H₀ t v
    | ⟨1, ⟨j, hx⟩⟩ =>
        H₁ t j ⟨(map (C := C) 1 j).symm x.val, by
          obtain ⟨z, hz, hzx⟩ := hx
          have hzt : (x : X) ∈ (map (C := C) 1 j).target :=
            hzx ▸ (map (C := C) 1 j).map_source (by rwa [source_eq])
          have hys : (map (C := C) 1 j).symm x.val ∈ ball 0 1 := by
            rw [← source_eq (C := C) 1 j]
            exact (map (C := C) 1 j).map_target hzt
          exact ball_subset_closedBall hys⟩
    | ⟨n + 2, ⟨j, _⟩⟩ => (hempty (n + 2) (by omega)).elim j
  have hH_open0 (t : I) (v : cell C 0) (x : C) (hx : (x : X) ∈ openCell (C := C) 0 v) :
      H (t, x) = H₀ t v := by
    dsimp only [H]
    rw [hopenCellOf_eq x 0 v hx]
  have hH_open1 (t : I) (j : cell C 1) (y : Fin 1 → ℝ) (hy : y ∈ ball (0 : Fin 1 → ℝ) 1) :
      H (t, ⟨map (C := C) 1 j y,
          closedCell_subset_complex 1 j ⟨y, ball_subset_closedBall hy, rfl⟩⟩) =
        H₁ t j ⟨y, ball_subset_closedBall hy⟩ := by
    set x : C := ⟨map (C := C) 1 j y,
      closedCell_subset_complex 1 j ⟨y, ball_subset_closedBall hy, rfl⟩⟩
    have hx : (x : X) ∈ openCell (C := C) 1 j := ⟨y, hy, rfl⟩
    dsimp only [H]
    rw [hopenCellOf_eq x 1 j hx]
    dsimp only
    congr 1
    exact Subtype.ext ((map (C := C) 1 j).left_inv (by rwa [source_eq]))
  have hH_cell0 (t : I) (v : cell C 0) (y : closedBall (0 : Fin 0 → ℝ) 1) :
      H (t, ⟨map (C :=
          C) 0 v y.val, closedCell_subset_complex 0 v ⟨y.val, y.property, rfl⟩⟩) = H₀ t v := by
    refine hH_open0 t v _ ?_
    rw [Subsingleton.elim y.val (![] : Fin 0 → ℝ), openCell_zero_eq_singleton]
    rfl
  have hH_cell1 (t : I) (j : cell C 1) (y : closedBall (0 : Fin 1 → ℝ) 1) :
      H (t, ⟨map (C :=
          C) 1 j y.val, closedCell_subset_complex 1 j ⟨y.val, y.property, rfl⟩⟩) = H₁ t j y := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 y.property) with hlt | heq
    · exact hH_open1 t j y.val (mem_ball_zero_iff.2 hlt)
    · have hys : y.val ∈ sphere (0 : Fin 1 → ℝ) 1 := mem_sphere_zero_iff_norm.2 heq
      have hlink : (OneSkeletonGraph C).IsLink j (parent j) (child j) := by
        have h := adjCell_isLink (pcAdj j)
        rwa [hpc_cell j] at h
      have hmem_front : map (C := C) 1 j y.val ∈ cellFrontier (C := C) 1 j := ⟨y.val, hys, rfl⟩
      rw [(OneSkeletonGraph.isLink_iff_pair j (parent j) (child j)).mp hlink] at hmem_front
      rcases hmem_front with hpar | hch
      · rw [hH_open0 t (parent j) _ (by rw [openCell_zero_eq_singleton]; exact hpar)]
        dsimp only [H₀, H₁]
        rw [edgeCoord_eq_zero_of_map_eq_left (pcAdj j).1 hlink hpar, add_zero, hpc_path j]
        refine (walkCurveFun_concat_of_le (treePath (parent j)) (pcAdj j) ?_).symm
        have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
        nlinarith [Nat.cast_nonneg (α := ℝ) (depth (parent j))]
      · rw [hH_open0 t (child j) _ (by rw [openCell_zero_eq_singleton]; exact hch)]
        dsimp only [H₀, H₁]
        rw [edgeCoord_eq_one_of_map_eq_right (pcAdj j).1 hlink hch, hpc_depth j,
          Nat.cast_add, Nat.cast_one]
  have hH_cont : Continuous H := by
    rw [TauCeti.continuous_prod_complex_iff (C := C) (D := ∅)]
    refine ⟨fun n j ↦ ?_, continuous_def.mpr fun _ _ ↦
      isOpen_iff_forall_mem_open.mpr fun p _ ↦ p.2.property.elim⟩
    match n with
    | 0 =>
      refine Continuous.congr ?_ fun p ↦ (hH_cell0 p.1 j p.2).symm
      exact (continuous_walkCurveFun (treePath j)).comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul continuous_const)
    | 1 =>
      refine Continuous.congr ?_ fun p ↦ (hH_cell1 p.1 j p.2).symm
      have hcoord : Continuous (edgeCoord j (parent j)) :=
        ((continuous_const.mul ((continuous_apply 0).comp continuous_subtypeVal)).add
          continuous_const).div_const 2
      exact (continuous_walkCurveFun (treePath (child j))).comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_const.add (hcoord.comp continuous_snd)))
    | n + 2 => exact (hempty (n + 2) (by omega)).elim j
  have hex_closed (x : C) :
      ∃ (n : ℕ) (j : cell C n) (y : Fin n → ℝ),
        y ∈ closedBall 0 1 ∧ map (C := C) n j y = x.val := by
    have hx : (x : X) ∈ ⋃ (n : ℕ) (j : cell C n), closedCell (C := C) n j := by
      rw [CWComplex.union]; exact x.property
    simpa only [mem_iUnion, closedCell, mem_image] using hx
  refine (contractible_iff_id_nullhomotopic C).mpr ⟨zeroCellPt r₀, ⟨{
    toContinuousMap := ⟨H, hH_cont⟩
    map_zero_left := fun x ↦ ?_
    map_one_left := fun x ↦ ?_
  }⟩⟩
  · obtain ⟨n, j, y, hy, hxy⟩ := hex_closed x
    have hx_eq : x = ⟨map (C := C) n j y, closedCell_subset_complex n j ⟨y, hy, rfl⟩⟩ :=
      Subtype.ext hxy.symm
    rw [hx_eq]
    match n with
    | 0 =>
      change H (0, _) = _
      rw [hH_cell0 0 j ⟨y, hy⟩]
      dsimp only [H₀]
      simp only [Icc.coe_zero, sub_zero, one_mul]
      rw [walkCurveFun_of_length_le (treePath j) le_rfl]
      exact Subtype.ext (congrArg (map (C := C) 0 j) (Subsingleton.elim _ y))
    | 1 =>
      change H (0, _) = _
      rw [hH_cell1 0 j ⟨y, hy⟩]
      dsimp only [H₁]
      simp only [Icc.coe_zero, sub_zero, one_mul]
      have hge : ((treePath (parent j)).length : ℝ) ≤
          (depth (parent j) : ℝ) + edgeCoord j (parent j) ⟨y, hy⟩ := by
        have hc := (edgeCoord_mem_Icc j (parent j) ⟨y, hy⟩).1
        dsimp [depth]; linarith
      rw [hpc_path j, walkCurveFun_concat_of_ge (treePath (parent j)) (pcAdj j) hge]
      have hsub : (depth (parent j) : ℝ) + edgeCoord j (parent j) ⟨y, hy⟩ -
          ((treePath (parent j)).length : ℝ) = edgeCoord j (parent j) ⟨y, hy⟩ := by
        dsimp [depth]; ring
      rw [hsub, hpc_cell j, edgeCurve_edgeCoord]
      rfl
    | n + 2 => exact (hempty (n + 2) (by omega)).elim j
  · obtain ⟨n, j, y, hy, hxy⟩ := hex_closed x
    have hx_eq : x = ⟨map (C := C) n j y, closedCell_subset_complex n j ⟨y, hy, rfl⟩⟩ :=
      Subtype.ext hxy.symm
    rw [hx_eq]
    match n with
    | 0 =>
      change H (1, _) = _
      rw [hH_cell0 1 j ⟨y, hy⟩]
      dsimp only [H₀]
      simp only [Icc.coe_one, sub_self, zero_mul]
      exact walkCurveFun_of_nonpos (treePath j) le_rfl
    | 1 =>
      change H (1, _) = _
      rw [hH_cell1 1 j ⟨y, hy⟩]
      dsimp only [H₁]
      simp only [Icc.coe_one, sub_self, zero_mul]
      exact walkCurveFun_of_nonpos (treePath (child j)) le_rfl
    | n + 2 => exact (hempty (n + 2) (by omega)).elim j

/-! ### 2. Spanning-Tree `1`-Subcomplex of a Connected CW Complex -/

/-- **Existence of a contractible spanning-tree `1`-subcomplex.** Every connected Hausdorff CW
complex `C` (of arbitrary dimension and cardinality) contains a contractible `1`-dimensional
subcomplex `E ≤ C` containing all `0`-cells of `C` whose `1`-skeleton graph is simple and a tree. -/
theorem exists_spanningTreeSubcomplex (hconn : IsConnected C) :
    ∃ E : Subcomplex C,
      E.I 0 = univ ∧
      (∀ n ≥ 2, E.I n = ∅) ∧
      cellDim (E : Set X) ≤ (1 : ℕ∞) ∧
      (OneSkeletonGraph (E : Set X)).Simple ∧
      (OneSkeletonGraph (E : Set X)).toSimpleGraph.IsTree ∧
      ContractibleSpace (E : Set X) := by
  let V₀ := (OneSkeletonGraph C).vertexSet
  have hG : (OneSkeletonGraph C).toSimpleGraph.Connected :=
    isConnected_iff_oneSkeletonGraph_connected.mp hconn
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hex_cell (e : T.edgeSet) :
      ∃ (j : cell C 1) (u v : V₀),
        e.val = s(u, v) ∧ u ≠ v ∧
        cellFrontier (C := C) 1 j = closedCell (C := C) 0 u.val ∪ closedCell (C := C) 0 v.val := by
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadjT : T.Adj u v := T.mem_edgeSet.mp he₀
      obtain ⟨hne, j, hj⟩ := Graph.toSimpleGraph_adj .. ▸ hTG hadjT
      exact ⟨j, u, v, rfl, hne, hj⟩
  let treeCell (e : T.edgeSet) : cell C 1 := (hex_cell e).choose
  have htreeCell_spec (e : T.edgeSet) :
      ∃ u v : V₀,
        e.val = s(u, v) ∧ u ≠ v ∧
        cellFrontier (C := C) 1 (treeCell e) =
          closedCell (C := C) 0 u.val ∪ closedCell (C := C) 0 v.val :=
    (hex_cell e).choose_spec
  have hI_closed : IsCellularClosed C
      (fun n ↦ match n with | 0 => univ | 1 => range treeCell | _ + 2 => ∅) := by
    rw [CWComplex.isCellularClosed_iff]
    intro n i hi
    match n with
    | 0 =>
      rintro z ⟨w, hw, rfl⟩
      rw [Subsingleton.elim w 0, mem_sphere_zero_iff_norm, norm_zero] at hw
      exact absurd hw zero_ne_one
    | 1 =>
      obtain ⟨u, v, huv⟩ := exists_cellFrontier_one_eq (C := C) i
      rw [huv]
      refine union_subset ?_ ?_
      · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
        exact subset_iUnion₂_of_subset 0 zero_lt_one
          (subset_iUnion₂_of_subset u trivial subset_rfl)
      · rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton]
        exact subset_iUnion₂_of_subset 0 zero_lt_one
          (subset_iUnion₂_of_subset v trivial subset_rfl)
    | _ + 2 => exact hi.elim
  let E : Subcomplex C := Subcomplex.ofIsCellularClosed hI_closed
  have hEI0 : E.I 0 = univ := Subcomplex.ofIsCellularClosed_I hI_closed 0
  have hEI1 : E.I 1 = range treeCell := Subcomplex.ofIsCellularClosed_I hI_closed 1
  have hEIn (n : ℕ) (hn : 2 ≤ n) : E.I n = ∅ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Subcomplex.ofIsCellularClosed_I hI_closed (m + 2)
  have hdimE : cellDim (E : Set X) ≤ (1 : ℕ∞) := by
    rw [cellDim_le_one_iff_forall_isEmpty_cell]
    intro n hn
    rw [CWComplex.Subcomplex.cell_def, hEIn n hn]
    infer_instance
  have hlink_sym2 (e : T.edgeSet) (x y : cell C 0)
      (hxy : cellFrontier (C := C) 1 (treeCell e) =
        closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y) :
      s((⟨x, trivial⟩ : V₀), ⟨y, trivial⟩) = e.val := by
    obtain ⟨u, v, he_eq, _, huv⟩ := htreeCell_spec e
    have hpair : ({map (C := C) 0 x ![], map (C := C) 0 y ![]} : Set X) =
        {map (C := C) 0 u.val ![], map (C := C) 0 v.val ![]} := by
      simp only [closedCell_zero_eq_singleton, singleton_union] at hxy huv
      exact hxy.symm.trans huv
    rw [pair_eq_pair_iff] at hpair
    rw [he_eq, Sym2.eq_iff]
    rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨Subtype.ext (RelCWComplex.injective_map_zero C hx),
        Subtype.ext (RelCWComplex.injective_map_zero C hy)⟩
    · exact .inr ⟨Subtype.ext (RelCWComplex.injective_map_zero C hx),
        Subtype.ext (RelCWComplex.injective_map_zero C hy)⟩
  have hsimpleE : (OneSkeletonGraph (E : Set X)).Simple := by
    refine { not_isLoopAt := fun j x hx ↦ ?_, eq_of_isLink := fun j₁ j₂ x y h₁ h₂ ↦ ?_ }
    · obtain ⟨e, hej⟩ : j.val ∈ range treeCell := hEI1 ▸ j.property
      have hfront : cellFrontier (C := C) 1 (treeCell e) =
          closedCell (C := C) 0 x.val ∪ closedCell (C := C) 0 x.val := by
        have hx' : cellFrontier (C := (E : Set X)) 1 j =
            closedCell (C := (E : Set X)) 0 x ∪ closedCell (C := (E : Set X)) 0 x := hx
        simpa only [Subcomplex.cellFrontier_eq, Subcomplex.closedCell_eq, ← hej] using hx'
      have hsym := hlink_sym2 e x.val x.val hfront
      obtain ⟨u, v, he_eq, huv_ne, _⟩ := htreeCell_spec e
      rw [he_eq, Sym2.eq_iff] at hsym
      rcases hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact huv_ne (hu.symm.trans hv)
      · exact huv_ne (hv.symm.trans hu)
    · obtain ⟨e₁, he₁⟩ : j₁.val ∈ range treeCell := hEI1 ▸ j₁.property
      obtain ⟨e₂, he₂⟩ : j₂.val ∈ range treeCell := hEI1 ▸ j₂.property
      have hf₁ : cellFrontier (C := C) 1 (treeCell e₁) =
          closedCell (C := C) 0 x.val ∪ closedCell (C := C) 0 y.val := by
        have h₁' : cellFrontier (C := (E : Set X)) 1 j₁ =
            closedCell (C := (E : Set X)) 0 x ∪ closedCell (C := (E : Set X)) 0 y := h₁
        simpa only [Subcomplex.cellFrontier_eq, Subcomplex.closedCell_eq, ← he₁] using h₁'
      have hf₂ : cellFrontier (C := C) 1 (treeCell e₂) =
          closedCell (C := C) 0 x.val ∪ closedCell (C := C) 0 y.val := by
        have h₂' : cellFrontier (C := (E : Set X)) 1 j₂ =
            closedCell (C := (E : Set X)) 0 x ∪ closedCell (C := (E : Set X)) 0 y := h₂
        simpa only [Subcomplex.cellFrontier_eq, Subcomplex.closedCell_eq, ← he₂] using h₂'
      have he_eq : e₁ = e₂ := Subtype.ext ((hlink_sym2 e₁ x.val y.val hf₁).symm.trans
        (hlink_sym2 e₂ x.val y.val hf₂))
      exact Subtype.ext (he₁.symm.trans ((congrArg treeCell he_eq).trans he₂))
  let isoET : (OneSkeletonGraph (E : Set X)).toSimpleGraph ≃g T :=
    { toFun := fun v ↦ ⟨v.val.val, trivial⟩
      invFun := fun u ↦ ⟨⟨u.val, hEI0.symm ▸ mem_univ u.val⟩, trivial⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {v w} ↦ by
        simp only [Equiv.coe_fn_mk, Graph.toSimpleGraph_adj, ne_eq, OneSkeletonGraph.adj_iff]
        constructor
        · intro hadjT
          refine ⟨fun hvw ↦ hadjT.ne (by subst hvw; rfl), ?_⟩
          let e : T.edgeSet :=
              ⟨s(⟨v.val.val, trivial⟩, ⟨w.val.val, trivial⟩), T.mem_edgeSet.mpr hadjT⟩
          refine ⟨⟨treeCell e, hEI1.symm ▸ mem_range_self e⟩, ?_⟩
          simp only [Subcomplex.cellFrontier_eq, Subcomplex.closedCell_eq]
          obtain ⟨u₀, v₀, he_eq, _, huv⟩ := htreeCell_spec e
          have hsym : s((⟨v.val.val, trivial⟩ : V₀), ⟨w.val.val, trivial⟩) = s(u₀, v₀) := he_eq
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [congrArg Subtype.val hu, congrArg Subtype.val hv, huv]
          · rw [congrArg Subtype.val hu, congrArg Subtype.val hv, union_comm, huv]
        · rintro ⟨_, j, hj⟩
          obtain ⟨e, hej⟩ : j.val ∈ range treeCell := hEI1 ▸ j.property
          have hf : cellFrontier (C := C) 1 (treeCell e) =
              closedCell (C := C) 0 v.val.val ∪ closedCell (C := C) 0 w.val.val := by
            simpa only [Subcomplex.cellFrontier_eq, Subcomplex.closedCell_eq, ← hej] using hj
          exact T.mem_edgeSet.mp (hlink_sym2 e v.val.val w.val.val hf ▸ e.property) }
  have htreeE : (OneSkeletonGraph (E : Set X)).toSimpleGraph.IsTree := isoET.isTree_iff.mpr hT
  have hcontrE : ContractibleSpace (E : Set X) :=
    @contractibleSpace_of_isTree_oneSkeletonGraph X _ (E : Set X) _ _ hsimpleE htreeE hdimE
  exact ⟨E, hEI0, hEIn, hdimE, hsimpleE, htreeE, hcontrE⟩

end TreeContraction

/-! ### 3. Homeomorphism of Single-Vertex `1`-Dimensional CW Complexes with Wedges of Circles -/

section UniqueZeroCellWedge

/-- Wrapping quotient map `closedBall (0 : Fin 1 → ℝ) 1 → Circle`, `y ↦ exp (i (π y_0 + π))`,
matching `TauCeti.WedgeSum.circleCellMap` on each summand. -/
private def circleWrapBall (y : closedBall (0 : Fin 1 → ℝ) 1) : Circle :=
  Circle.exp (π * y.val 0 + π)

private lemma continuous_circleWrapBall : Continuous circleWrapBall :=
  Circle.exp.continuous.comp ((continuous_const.mul
    ((continuous_apply 0).comp continuous_subtypeVal)).add continuous_const)

private lemma surjective_circleWrapBall : Function.Surjective circleWrapBall := fun z ↦ by
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ : z ∈ Circle.exp '' Icc 0 (0 + 2 * π) := by
    rw [Circle.periodic_exp.image_Icc two_pi_pos, Circle.exp_surjective.range_eq]
    exact mem_univ z
  refine ⟨⟨fun _ ↦ r / π - 1, ?_⟩, ?_⟩
  · rw [Pi.mem_closedBall_unique, Pi.zero_apply, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [div_nonneg hr0 pi_pos.le],
      by linarith [(div_le_iff₀ pi_pos).mpr (by linarith : r ≤ 2 * π)]⟩
  · have hr : π * (r / π - 1) + π = r := by
      have := pi_pos.ne'
      field_simp
      ring
    dsimp only [circleWrapBall]
    rw [hr]

private lemma circleWrapBall_of_mem_sphere {y : closedBall (0 : Fin 1 → ℝ) 1}
    (hy : y.val ∈ sphere (0 : Fin 1 → ℝ) 1) : circleWrapBall y = 1 := by
  rcases (mem_sphere_fin_one_iff y.val).mp hy with h1 | hm1
  · simp [circleWrapBall, congrFun h1 0, ← two_mul, Circle.exp_two_pi]
  · simp [circleWrapBall, congrFun hm1 0, Circle.exp_zero]

private lemma circleWrapBall_ne_one_of_mem_ball {y : closedBall (0 : Fin 1 → ℝ) 1}
    (hy : y.val ∈ ball (0 : Fin 1 → ℝ) 1) : circleWrapBall y ≠ 1 := by
  have hy' : -1 < y.val 0 ∧ y.val 0 < 1 := by
    have := Pi.mem_ball_unique.1 hy
    simpa [dist_zero_right, Real.norm_eq_abs, abs_lt] using this
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  have h0 : (0 : ℝ) < n := by nlinarith [pi_pos]
  have h1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
  exact (Int.cast_pos.mp h0).not_ge (Int.lt_add_one_iff.mp (by exact_mod_cast h1))

private lemma circleWrapBall_eq_iff {y₁ y₂ : closedBall (0 : Fin 1 → ℝ) 1} :
    circleWrapBall y₁ = circleWrapBall y₂ ↔
      y₁ = y₂ ∨ (y₁.val ∈ sphere 0 1 ∧ y₂.val ∈ sphere 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp y₁.property) with h₁ | h₁ <;>
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp y₂.property) with h₂ | h₂
    · left
      have hmem {z : Fin 1 → ℝ} (hz : z ∈ ball 0 1) : π * z 0 + π ∈ Ico 0 (2 * π) := by
        have hz' : -1 < z 0 ∧ z 0 < 1 := by
          have := Pi.mem_ball_unique.1 hz
          simpa [dist_zero_right, Real.norm_eq_abs, abs_lt] using this
        exact ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      have hinj := Circle.exp_injOn_Ico (by rw [sub_zero])
        (hmem (mem_ball_zero_iff.mpr h₁)) (hmem (mem_ball_zero_iff.mpr h₂)) h
      apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]
      exact mul_left_cancel₀ pi_pos.ne' (add_right_cancel hinj)
    · rw [circleWrapBall_of_mem_sphere (mem_sphere_zero_iff_norm.mpr h₂)] at h
      exact False.elim (circleWrapBall_ne_one_of_mem_ball (mem_ball_zero_iff.mpr h₁) h)
    · rw [circleWrapBall_of_mem_sphere (mem_sphere_zero_iff_norm.mpr h₁)] at h
      exact False.elim (circleWrapBall_ne_one_of_mem_ball (mem_ball_zero_iff.mpr h₂) h.symm)
    · exact .inr ⟨mem_sphere_zero_iff_norm.mpr h₁, mem_sphere_zero_iff_norm.mpr h₂⟩
  · rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · rw [circleWrapBall_of_mem_sphere h₁, circleWrapBall_of_mem_sphere h₂]

private lemma isQuotientMap_circleWrapBall : IsQuotientMap circleWrapBall := by
  have : CompactSpace (closedBall (0 : Fin 1 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact continuous_circleWrapBall.isClosedMap.isQuotientMap continuous_circleWrapBall
    surjective_circleWrapBall

section QSpace

variable {Q : Type u} [TopologicalSpace Q] [CWComplex (univ : Set Q)]
  [Unique (cell (univ : Set Q) 0)]

private lemma map_one_of_mem_sphere_unique_zeroCell (s : cell (univ : Set Q) 1)
    {y : Fin 1 → ℝ} (hy : y ∈ sphere 0 1) :
    map (C := (univ : Set Q)) 1 s y = map (C := (univ : Set Q)) 0 default ![] := by
  obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set Q)) 1 s
  have hmem := hJ ⟨y, hy, rfl⟩
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨m, hm, j, _, hzj⟩ := hmem
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  rw [Subsingleton.elim j default, closedCell_zero_eq_singleton, mem_singleton_iff] at hzj
  exact hzj

private def cellLoopFun (s : cell (univ : Set Q) 1) (z : Circle) : Q :=
  map (C := (univ : Set Q)) 1 s (Function.surjInv surjective_circleWrapBall z).val

private lemma cellLoopFun_circleWrapBall (s : cell (univ : Set Q) 1)
    (y : closedBall (0 : Fin 1 → ℝ) 1) :
    cellLoopFun s (circleWrapBall y) = map (C := (univ : Set Q)) 1 s y.val := by
  have heq : circleWrapBall (Function.surjInv surjective_circleWrapBall (circleWrapBall y)) =
      circleWrapBall y := Function.surjInv_eq surjective_circleWrapBall (circleWrapBall y)
  rcases circleWrapBall_eq_iff.mp heq with h | ⟨h₁, h₂⟩
  · exact congrArg (fun w : closedBall (0 : Fin 1 → ℝ) 1 ↦ map (C := (univ : Set Q)) 1 s w.val) h
  · dsimp only [cellLoopFun]
    rw [map_one_of_mem_sphere_unique_zeroCell s h₁, map_one_of_mem_sphere_unique_zeroCell s h₂]

/-- Continuous loop `Circle → Q` induced by the characteristic map of a `1`-cell `s`. -/
private def cellLoopMap (s : cell (univ : Set Q) 1) : C(Circle, Q) :=
  ⟨cellLoopFun s, isQuotientMap_circleWrapBall.continuous_iff.mpr <|
    Continuous.congr (RelCWComplex.continuousOn (C := (univ : Set Q)) 1 s).domRestrict
      fun y ↦ (cellLoopFun_circleWrapBall s y).symm⟩

private lemma cellLoopMap_circleWrapBall (s : cell (univ : Set Q) 1)
    (y : closedBall (0 : Fin 1 → ℝ) 1) :
    cellLoopMap s (circleWrapBall y) = map (C := (univ : Set Q)) 1 s y.val :=
  cellLoopFun_circleWrapBall s y

private lemma cellLoopMap_one (s : cell (univ : Set Q) 1) :
    cellLoopMap s (1 : Circle) = map (C := (univ : Set Q)) 0 default ![] := by
  let y₀ : closedBall (0 : Fin 1 → ℝ) 1 :=
    ⟨fun _ ↦ (-1 : ℝ), Pi.mem_closedBall_unique.2 (by simp)⟩
  have hy₀ : y₀.val ∈ sphere 0 1 := (mem_sphere_fin_one_iff y₀.val).mpr (.inr rfl)
  rw [← circleWrapBall_of_mem_sphere hy₀, cellLoopMap_circleWrapBall,
    map_one_of_mem_sphere_unique_zeroCell s hy₀]

/-- Continuous map `⋁ S¹ → Q` assembling the characteristic maps of all `1`-cells of `Q`. -/
private def wedgeToUniqueZeroCell :
    C(WedgeSum (fun _ : cell (univ : Set Q) 1 ↦ (1 : Circle)), Q) :=
  WedgeSum.lift cellLoopMap (map (C := (univ : Set Q)) 0 default ![]) cellLoopMap_one

private lemma wedgeToUniqueZeroCell_base :
    wedgeToUniqueZeroCell (Q := Q) (WedgeSum.base _) =
      map (C := (univ : Set Q)) 0 default ![] :=
  WedgeSum.lift_base _ _ _

private lemma wedgeToUniqueZeroCell_circleCellMap (s : cell (univ : Set Q) 1)
    {y : Fin 1 → ℝ} (hy : y ∈ closedBall 0 1) :
    wedgeToUniqueZeroCell (WedgeSum.circleCellMap (cell (univ : Set Q) 1) s y) =
      map (C := (univ : Set Q)) 1 s y := by
  rw [WedgeSum.circleCellMap_apply]
  change WedgeSum.lift cellLoopMap _ cellLoopMap_one
      (WedgeSum.incl _ s (circleWrapBall ⟨y, hy⟩)) = _
  rw [WedgeSum.lift_incl, cellLoopMap_circleWrapBall]

variable [T2Space Q]

/-- **Single-vertex `1`-dimensional CW complexes are wedges of circles.** Any Hausdorff CW complex
`Q` with a unique `0`-cell and no cells of dimension `≥ 2` is homeomorphic to the wedge of circles
indexed by its `1`-cells `cell (univ : Set Q) 1`. -/
def homeomorphWedgeCirclesOfUniqueZeroCell (hdim : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n)) :
    Q ≃ₜ WedgeSum (fun _ : cell (univ : Set Q) 1 ↦ (1 : Circle)) := by
  let S := cell (univ : Set Q) 1
  let W := WedgeSum (fun _ : S ↦ (1 : Circle))
  have hsurj : Function.Surjective (wedgeToUniqueZeroCell (Q := Q)) := fun q ↦ by
    have hq : q ∈ (univ : Set Q) := mem_univ q
    rw [← CWComplex.union (C := (univ : Set Q)), mem_iUnion] at hq
    obtain ⟨n, hq⟩ := hq
    rw [mem_iUnion] at hq
    obtain ⟨j, y, hy, rfl⟩ := hq
    match n with
    | 0 =>
      rw [Subsingleton.elim j default, Subsingleton.elim y (![] : Fin 0 → ℝ)]
      exact ⟨WedgeSum.base _, wedgeToUniqueZeroCell_base⟩
    | 1 =>
      exact ⟨WedgeSum.circleCellMap S j y, wedgeToUniqueZeroCell_circleCellMap j hy⟩
    | n + 2 => exact (hdim (n + 2) (by omega)).elim j
  have hinj : Function.Injective (wedgeToUniqueZeroCell (Q := Q)) := by
    have hdecomp (w : W) :
        w = WedgeSum.base _ ∨
          ∃ (s : S) (y : Fin 1 → ℝ), y ∈ ball 0 1 ∧ w = WedgeSum.circleCellMap S s y := by
      have hw : w ∈ (univ : Set W) := mem_univ w
      rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set W)), mem_iUnion] at hw
      obtain ⟨n, hw⟩ := hw
      rw [mem_iUnion] at hw
      obtain ⟨j, hw⟩ := hw
      match n with
      | 0 =>
        rw [openCell_zero_eq_singleton, WedgeSum.map_zero_circleCWComplex, mem_singleton_iff] at hw
        exact .inl hw
      | 1 =>
        obtain ⟨y, hy, rfl⟩ := hw
        rw [WedgeSum.map_one_circleCWComplex]
        exact .inr ⟨WedgeSum.circleCellOneEquiv j, y, hy, rfl⟩
      | n + 2 => exact (WedgeSum.isEmpty_cell_circleCWComplex (by omega)).elim j
    intro w₁ w₂ heq
    rcases hdecomp w₁ with rfl | ⟨s₁, y₁, hy₁, rfl⟩ <;>
      rcases hdecomp w₂ with rfl | ⟨s₂, y₂, hy₂, rfl⟩
    · rfl
    · exfalso
      rw [wedgeToUniqueZeroCell_base,
        wedgeToUniqueZeroCell_circleCellMap s₂ (ball_subset_closedBall hy₂)] at heq
      have hdisj : Disjoint (openCell (C := (univ : Set Q)) 0 default)
          (openCell (C := (univ : Set Q)) 1 s₂) := disjoint_openCell_of_ne (by simp)
      exact hdisj.notMem_of_mem_left (by simp [openCell_zero_eq_singleton]) ⟨y₂, hy₂, heq.symm⟩
    · exfalso
      rw [wedgeToUniqueZeroCell_base,
        wedgeToUniqueZeroCell_circleCellMap s₁ (ball_subset_closedBall hy₁)] at heq
      have hdisj : Disjoint (openCell (C := (univ : Set Q)) 1 s₁)
          (openCell (C := (univ : Set Q)) 0 default) := disjoint_openCell_of_ne (by simp)
      exact hdisj.notMem_of_mem_left ⟨y₁, hy₁, rfl⟩ (by simp [openCell_zero_eq_singleton, heq])
    · rw [wedgeToUniqueZeroCell_circleCellMap s₁ (ball_subset_closedBall hy₁),
        wedgeToUniqueZeroCell_circleCellMap s₂ (ball_subset_closedBall hy₂)] at heq
      have hs : (⟨1, s₁⟩ : Σ n, cell (univ : Set Q) n) = ⟨1, s₂⟩ :=
        RelCWComplex.eq_of_not_disjoint_openCell
          (not_disjoint_iff.mpr ⟨map (C := (univ : Set Q)) 1 s₁ y₁, ⟨y₁, hy₁, rfl⟩,
            ⟨y₂, hy₂, heq.symm⟩⟩)
      obtain rfl : s₁ = s₂ := eq_of_heq (Sigma.mk.inj hs).2
      have hy_eq : y₁ = y₂ :=
        (map (C := (univ : Set Q)) 1 s₁).injOn (by rwa [source_eq]) (by rwa [source_eq]) heq
      rw [hy_eq]
  let e : W ≃ Q := Equiv.ofBijective (wedgeToUniqueZeroCell (Q := Q)) ⟨hinj, hsurj⟩
  have hcont_symm : Continuous e.symm := by
    rw [← (Homeomorph.Set.univ Q).comp_continuous_iff']
    rw [TauCeti.continuous_complex_iff (C := (univ : Set Q)) (D := ∅)]
    refine ⟨fun n j ↦ ?_, continuous_def.mpr fun _ _ ↦
      isOpen_iff_forall_mem_open.mpr fun d _ ↦ d.property.elim⟩
    match n with
    | 0 =>
      refine Continuous.congr (continuous_const (y := WedgeSum.base (fun _ : S ↦ (1 : Circle))))
        fun y ↦ ?_
      apply e.injective
      have hval : (⇑e.symm ∘ ⇑(Homeomorph.Set.univ Q))
          ⟨map (C := (univ : Set Q)) 0 j y.val,
            closedCell_subset_complex 0 j ⟨y.val, y.property, rfl⟩⟩ =
          e.symm (map (C := (univ : Set Q)) 0 j y.val) := rfl
      rw [hval, Equiv.apply_symm_apply, Subsingleton.elim j default,
        Subsingleton.elim y.val (![] : Fin 0 → ℝ)]
      exact wedgeToUniqueZeroCell_base
    | 1 =>
      refine Continuous.congr ((WedgeSum.continuous_circleCellMap j).comp continuous_subtypeVal)
        fun y ↦ ?_
      apply e.injective
      have hval : (⇑e.symm ∘ ⇑(Homeomorph.Set.univ Q))
          ⟨map (C := (univ : Set Q)) 1 j y.val,
            closedCell_subset_complex 1 j ⟨y.val, y.property, rfl⟩⟩ =
          e.symm (map (C := (univ : Set Q)) 1 j y.val) := rfl
      rw [hval, Equiv.apply_symm_apply]
      exact wedgeToUniqueZeroCell_circleCellMap j y.property
    | n + 2 => exact (hdim (n + 2) (by omega)).elim j
  exact
    { toEquiv := e.symm
      continuous_toFun := hcont_symm
      continuous_invFun := (wedgeToUniqueZeroCell (Q := Q)).continuous }

/-- The inverse of `homeomorphWedgeCirclesOfUniqueZeroCell` sends the wedge basepoint to the unique
`0`-cell. -/
@[simp]
theorem homeomorphWedgeCirclesOfUniqueZeroCell_symm_base
    (hdim : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n)) :
    (homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim).symm (WedgeSum.base _) =
      map (C := (univ : Set Q)) 0 default ![] :=
  wedgeToUniqueZeroCell_base

/-- The inverse of `homeomorphWedgeCirclesOfUniqueZeroCell` intertwines `WedgeSum.circleCellMap`
with the characteristic map of each `1`-cell on the closed unit `1`-ball. -/
theorem homeomorphWedgeCirclesOfUniqueZeroCell_symm_circleCellMap
    (hdim : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n)) (s : cell (univ : Set Q) 1)
    {y : Fin 1 → ℝ} (hy : y ∈ closedBall 0 1) :
    (homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim).symm
        (WedgeSum.circleCellMap (cell (univ : Set Q) 1) s y) =
      map (C := (univ : Set Q)) 1 s y :=
  wedgeToUniqueZeroCell_circleCellMap s hy

/-- `homeomorphWedgeCirclesOfUniqueZeroCell` sends the `0`-cell map to the wedge basepoint. -/
@[simp]
theorem homeomorphWedgeCirclesOfUniqueZeroCell_map_zero
    (hdim : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n))
    (i : cell (univ : Set Q) 0) (x : Fin 0 → ℝ) :
    homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim (map (C := (univ : Set Q)) 0 i x) =
      WedgeSum.base _ := by
  apply (homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim).symm.injective
  rw [Homeomorph.symm_apply_apply, homeomorphWedgeCirclesOfUniqueZeroCell_symm_base,
    Subsingleton.elim i default, Subsingleton.elim x ![]]

/-- `homeomorphWedgeCirclesOfUniqueZeroCell` sends each `1`-cell characteristic map on the closed
unit `1`-ball to `WedgeSum.circleCellMap`. -/
@[simp]
theorem homeomorphWedgeCirclesOfUniqueZeroCell_map_one
    (hdim : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n))
    (s : cell (univ : Set Q) 1) {y : Fin 1 → ℝ} (hy : y ∈ closedBall 0 1) :
    homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim (map (C := (univ : Set Q)) 1 s y) =
      WedgeSum.circleCellMap (cell (univ : Set Q) 1) s y := by
  apply (homeomorphWedgeCirclesOfUniqueZeroCell (Q := Q) hdim).symm.injective
  rw [Homeomorph.symm_apply_apply,
    homeomorphWedgeCirclesOfUniqueZeroCell_symm_circleCellMap hdim s hy]

end QSpace

end UniqueZeroCellWedge

/-! ### 4. Wedge-of-Circles Homotopy Equivalence, Free Fundamental Group, and Asphericity -/

section Classification

/-- **Homotopy classification of `1`-dimensional CW complexes (subspace form).** Every connected
Hausdorff CW complex `C` in `X : Type u` of cellular dimension at most `1` is homotopy equivalent
to a wedge of circles indexed by a type `S : Type u`. -/
theorem exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one
    {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (hconn : IsConnected C) (hdim : cellDim C ≤ (1 : ℕ∞)) :
    ∃ S : Type u, Nonempty (C ≃ₕ WedgeSum (fun _ : S ↦ (1 : Circle))) := by
  obtain ⟨E, hEI0, _, _, _, _, hcontrE⟩ := exists_spanningTreeSubcomplex hconn
  have hG : (OneSkeletonGraph C).toSimpleGraph.Connected :=
    isConnected_iff_oneSkeletonGraph_connected.mp hconn
  obtain ⟨v₀, _⟩ := hG.nonempty
  have hE_ne : (E : Set X).Nonempty :=
    ⟨map (C := C) 0 v₀ ![], Subcomplex.openCell_subset_of_mem E (hEI0.symm ▸ mem_univ v₀)
      (by simp [openCell_zero_eq_singleton])⟩
  let Q := SubspaceCollapse (Subtype.val ⁻¹' (E : Set X) : Set C)
  let _ : T2Space Q := Subcomplex.t2Space_collapse E hE_ne
  let _ : CWComplex (univ : Set Q) := Subcomplex.cwComplexCollapse E hE_ne
  have : IsEmpty ↥(E.I 0)ᶜ := ⟨fun ⟨w, hw⟩ ↦ hw (hEI0.symm ▸ mem_univ w)⟩
  let e0 : cell (univ : Set Q) 0 ≃ PUnit.{u + 1} :=
    (Subcomplex.collapseCellZeroEquiv E hE_ne).trans (Equiv.sumEmpty PUnit.{u + 1} ↥(E.I 0)ᶜ)
  let _ : Unique (cell (univ : Set Q) 0) := e0.unique
  have hemptyC : ∀ n ≥ 2, IsEmpty (cell C n) := cellDim_le_one_iff_forall_isEmpty_cell.mp hdim
  have hemptyQ : ∀ n ≥ 2, IsEmpty (cell (univ : Set Q) n) := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : IsEmpty (cell C (m + 2)) := hemptyC (m + 2) (by omega)
    exact (Subcomplex.collapseCellSuccEquiv E hE_ne (m + 1)).isEmpty
  let hcoll : C ≃ₕ Q := @Subcomplex.collapseHomotopyEquiv X _ _ C _ E hcontrE
  let hwedge : Q ≃ₜ WedgeSum (fun _ : cell (univ : Set Q) 1 ↦ (1 : Circle)) :=
    homeomorphWedgeCirclesOfUniqueZeroCell hemptyQ
  exact ⟨cell (univ : Set Q) 1, ⟨hcoll.trans hwedge.toHomotopyEquiv⟩⟩

/-- **Homotopy classification of `1`-dimensional CW complexes (whole-space form).** Every
connected Hausdorff space `K : Type u` carrying a CW structure on `univ : Set K` of cellular
dimension at most `1` is homotopy equivalent to a wedge of circles indexed by `S : Type u`. -/
theorem exists_homotopyEquiv_wedgeCircles_of_cellDim_univ_le_one
    {K : Type u} [TopologicalSpace K] [T2Space K] [ConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : cellDim (univ : Set K) ≤ (1 : ℕ∞)) :
    ∃ S : Type u, Nonempty (K ≃ₕ WedgeSum (fun _ : S ↦ (1 : Circle))) := by
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one isConnected_univ hdim
  exact ⟨S, ⟨(Homeomorph.Set.univ K).symm.toHomotopyEquiv.trans e⟩⟩

/-- **The fundamental group of a `1`-dimensional CW complex is free (whole-space form).** -/
theorem isFreeGroup_fundamentalGroup_of_cellDim_le_one
    {K : Type u} [TopologicalSpace K] [T2Space K] [PathConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : cellDim (univ : Set K) ≤ (1 : ℕ∞)) (x₀ : K) :
    IsFreeGroup (FundamentalGroup K x₀) := by
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_univ_le_one hdim
  obtain ⟨e₁⟩ := e.nonempty_fundamentalGroupMulEquiv x₀ (WedgeSum.base _)
  exact (FreeGroupBasis.ofRepr (e₁.trans (WedgeSum.circleFundamentalGroupMulEquiv S))).isFreeGroup

/-- **The fundamental group of a `1`-dimensional CW complex is free (subspace form).** -/
theorem isFreeGroup_fundamentalGroup_subspace_of_cellDim_le_one
    {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (hconn : IsConnected C) (hdim : cellDim C ≤ (1 : ℕ∞)) (x₀ : C) :
    IsFreeGroup (FundamentalGroup C x₀) := by
  have : PathConnectedSpace C :=
    isPathConnected_iff_pathConnectedSpace.mp (isConnected_iff_isPathConnected.mp hconn)
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one hconn hdim
  obtain ⟨e₁⟩ := e.nonempty_fundamentalGroupMulEquiv x₀ (WedgeSum.base _)
  exact (FreeGroupBasis.ofRepr (e₁.trans (WedgeSum.circleFundamentalGroupMulEquiv S))).isFreeGroup

/-- **Universe-polymorphic asphericity of a wedge of circles.** For any index type `S : Type u`,
the wedge of circles `WedgeSum (fun _ : S ↦ (1 : Circle))` is aspherical. -/
theorem isAspherical_wedgeCircles (S : Type u) :
    TauCeti.IsAspherical (WedgeSum fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle)) := by
  let W := WedgeSum fun _ : S ↦ (1 : Circle)
  let b : W := WedgeSum.base fun _ : S ↦ (1 : Circle)
  have hp : IsCoveringMap (UniversalCover.proj (x₀ := b)) := UniversalCover.isCoveringMap b
  have : T2Space (UniversalCover b) := hp.t2Space
  let CU : Set (UniversalCover b) := UniversalCover.proj (x₀ := b) ⁻¹' (univ : Set W)
  let _ : CWComplex CU := TauCeti.cwComplexPreimage (univ : Set W) hp
  have hCU_conn : IsConnected CU := by
    change IsConnected (UniversalCover.proj (x₀ := b) ⁻¹' (univ : Set W))
    rw [preimage_univ]
    exact isConnected_univ
  have hCU_dim : cellDim CU ≤ (1 : ℕ∞) := by
    rw [cellDim_le_one_iff_forall_isEmpty_cell]
    intro n hn
    have : IsEmpty (cell (univ : Set W) n) := WedgeSum.isEmpty_cell_circleCWComplex hn
    exact (TauCeti.cellPreimageEquiv (univ : Set W) hp n).isEmpty
  obtain ⟨T, ⟨eCU⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one hCU_conn hCU_dim
  let hU : UniversalCover b ≃ₜ CU :=
    (Homeomorph.Set.univ (UniversalCover b)).symm.trans (Homeomorph.setCongr preimage_univ.symm)
  let eU : UniversalCover b ≃ₕ WedgeSum (fun _ : T ↦ (1 : Circle)) :=
    hU.toHomotopyEquiv.trans eCU
  obtain ⟨eπ⟩ := eU.nonempty_fundamentalGroupMulEquiv
    (UniversalCover.basepointLift b) (WedgeSum.base _)
  let eFree : FundamentalGroup (UniversalCover b) (UniversalCover.basepointLift b) ≃* FreeGroup T :=
    eπ.trans (WedgeSum.circleFundamentalGroupMulEquiv T)
  have : Subsingleton (FreeGroup T) := eFree.symm.injective.subsingleton
  have : IsEmpty T := ⟨fun t ↦ by
    let φ : FreeGroup T →* ℤˣ := FreeGroup.lift fun _ ↦ -1
    have ht : ((φ (FreeGroup.of t) : ℤˣ) : ℤ) = ((φ 1 : ℤˣ) : ℤ) :=
      congrArg Units.val (congrArg φ (Subsingleton.elim _ _))
    simp [φ] at ht⟩
  have : Unique (WedgeSum fun _ : T ↦ (1 : Circle)) :=
    { default := WedgeSum.base _
      uniq := fun w ↦ Subsingleton.elim w _ }
  have : ContractibleSpace (UniversalCover b) := eU.contractibleSpace
  exact hp.isAspherical_of_subsingleton_homotopyGroup UniversalCover.proj_surjective
    (UniversalCover.proj_basepointLift b) fun _ ↦ inferInstance

/-- **Every wedge of circles in `Type u` is an Eilenberg--MacLane space `K(FreeGroup S, 1)`.** -/
theorem isEilenbergMacLaneSpaceOne_wedgeCircles (S : Type u) :
    TauCeti.IsEilenbergMacLaneSpaceOne (FreeGroup S) (WedgeSum fun _ : S ↦ (1 : Circle))
      (WedgeSum.base fun _ : S ↦ (1 : Circle)) :=
  .mk (isAspherical_wedgeCircles S) ⟨WedgeSum.circleFundamentalGroupMulEquiv S⟩

/-- **Asphericity of `1`-dimensional CW complexes (whole-space form).** Every path-connected
Hausdorff space `K : Type u` carrying a CW structure on `univ : Set K` of cellular dimension at
most `1` is aspherical at every basepoint `x₀ : K`. -/
theorem isAspherical_of_cellDim_le_one
    {K : Type u} [TopologicalSpace K] [T2Space K] [PathConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : cellDim (univ : Set K) ≤ (1 : ℕ∞)) (x₀ : K) :
    TauCeti.IsAspherical K x₀ := by
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_univ_le_one hdim
  exact (isAspherical_wedgeCircles S).of_homotopyEquiv e.symm x₀

/-- **Asphericity of `1`-dimensional CW complexes (subspace form).** Every connected Hausdorff CW
complex `C` of cellular dimension at most `1` is aspherical at every basepoint `x₀ : C`. -/
theorem isAspherical_subspace_of_cellDim_le_one
    {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (hconn : IsConnected C) (hdim : cellDim C ≤ (1 : ℕ∞)) (x₀ : C) :
    TauCeti.IsAspherical C x₀ := by
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_le_one hconn hdim
  exact (isAspherical_wedgeCircles S).of_homotopyEquiv e.symm x₀

/-- **`K(F, 1)` classification of `1`-dimensional CW complexes.** Every path-connected Hausdorff
space `K : Type u` carrying a CW structure of cellular dimension at most `1` is an
Eilenberg--MacLane space `K(FreeGroup S, 1)` for some generating type `S : Type u`. -/
theorem exists_isEilenbergMacLaneSpaceOne_freeGroup_of_cellDim_le_one
    {K : Type u} [TopologicalSpace K] [T2Space K] [PathConnectedSpace K] [CWComplex (univ : Set K)]
    (hdim : cellDim (univ : Set K) ≤ (1 : ℕ∞)) (x₀ : K) :
    ∃ S : Type u, TauCeti.IsEilenbergMacLaneSpaceOne (FreeGroup S) K x₀ := by
  obtain ⟨S, ⟨e⟩⟩ := exists_homotopyEquiv_wedgeCircles_of_cellDim_univ_le_one hdim
  exact ⟨S, (isEilenbergMacLaneSpaceOne_wedgeCircles S).of_homotopyEquiv e.symm x₀⟩

end Classification

/-! ### 5. Positive and Dimension-Sharpness Witnesses -/

section Witnesses

/-- **Positive witness (figure-eight `S¹ ∨ S¹`).** The wedge of two circles has cellular dimension
`1`, is aspherical, and has a free non-abelian fundamental group. -/
theorem wedgeCircles_fin_two_onedim_witness :
    let W₂ := WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))
    let x₀ : W₂ := WedgeSum.base _
    Nontrivial W₂ ∧
      cellDim (univ : Set W₂) = (1 : ℕ∞) ∧
      IsFreeGroup (FundamentalGroup W₂ x₀) ∧
      ¬ Std.Commutative ((· * ·) : FundamentalGroup W₂ x₀ → FundamentalGroup W₂ x₀ →
        FundamentalGroup W₂ x₀) ∧
      TauCeti.IsAspherical W₂ x₀ := by
  let W₂ := WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))
  let x₀ : W₂ := WedgeSum.base _
  have hdim : cellDim (univ : Set W₂) = (1 : ℕ∞) := cellDim_wedgeCircles_of_nonempty
  have hnt : Nontrivial W₂ := isConnected_and_cellDim_wedgeCircles_fin_two.1
  have hfree : IsFreeGroup (FundamentalGroup W₂ x₀) :=
    isFreeGroup_fundamentalGroup_of_cellDim_le_one hdim.le x₀
  have hasph : TauCeti.IsAspherical W₂ x₀ :=
    isAspherical_of_cellDim_le_one hdim.le x₀
  have hnoncomm : ¬ Std.Commutative ((· * ·) : FundamentalGroup W₂ x₀ → FundamentalGroup W₂ x₀ →
      FundamentalGroup W₂ x₀) := by
    intro ⟨hcomm⟩
    let e := WedgeSum.circleFundamentalGroupMulEquiv (Fin 2)
    have hab : e.symm (FreeGroup.of 0) * e.symm (FreeGroup.of 1) =
        e.symm (FreeGroup.of 1) * e.symm (FreeGroup.of 0) := hcomm _ _
    have hfg : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 =
        FreeGroup.of 1 * FreeGroup.of 0 := by
      simpa [map_mul] using congrArg e hab
    let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]
    have hperm : ψ (FreeGroup.of 0 * FreeGroup.of 1) (2 : Fin 3) =
        ψ (FreeGroup.of 1 * FreeGroup.of 0) (2 : Fin 3) :=
      DFunLike.congr_fun (congrArg ψ hfg) 2
    simp only [ψ, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply] at hperm
    revert hperm
    decide
  exact ⟨hnt, hdim, hfree, hnoncomm, hasph⟩

/-- **Dimension-sharpness witness (`S²`).** The `2`-sphere `S² ⊆ ℝ³` is connected of cellular
dimension `2` with free (trivial) fundamental group, yet is neither aspherical nor homotopy
equivalent to any wedge of circles, showing `cellDim ≤ 1` cannot be relaxed to `cellDim ≤ 2`. -/
theorem sphere_two_cellDim_two_not_isAspherical :
    let _ := TauCeti.sphereCWComplex (Fintype.card_fin 3)
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
    IsConnected S2 ∧
      cellDim S2 = (2 : ℕ∞) ∧
      IsFreeGroup (FundamentalGroup S2 x₀) ∧
      ¬ TauCeti.IsAspherical S2 x₀ ∧
      ¬ ∃ S : Type, Nonempty (S2 ≃ₕ WedgeSum (fun _ : S ↦ (1 : Circle))) := by
  let _ := TauCeti.sphereCWComplex (Fintype.card_fin 3)
  let S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
  let x₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp [S2]⟩
  have hconn : IsConnected S2 := isConnected_and_cellDim_sphere_two.2.1
  have hdim : cellDim S2 = (2 : ℕ∞) := isConnected_and_cellDim_sphere_two.2.2
  have hsc : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere_euclideanSpace le_rfl
  have hsub : Subsingleton (FundamentalGroup S2 x₀) := inferInstance
  let e0 : FundamentalGroup S2 x₀ ≃* FreeGroup Empty :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun g ↦ Subsingleton.elim _ g
      right_inv := fun w ↦ FreeGroup.induction_on w rfl (fun x ↦ x.elim) (fun x _ ↦ x.elim)
        (fun _ _ ha hb ↦ by rw [← ha, ← hb, one_mul])
      map_mul' := fun _ _ ↦ (one_mul 1).symm }
  have hfree : IsFreeGroup (FundamentalGroup S2 x₀) := (FreeGroupBasis.ofRepr e0).isFreeGroup
  have hnt_pi2 : Nontrivial (π_ 2 S2 x₀) :=
    TauCeti.nontrivial_homotopyGroup_sphere (n := 0)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) x₀
  have hnot_asph : ¬ TauCeti.IsAspherical S2 x₀ := fun hasph ↦
    not_subsingleton (π_ 2 S2 x₀) (hasph.subsingleton_homotopyGroup 0)
  have hnot_wedge : ¬ ∃ S : Type, Nonempty (S2 ≃ₕ WedgeSum (fun _ : S ↦ (1 : Circle))) := by
    rintro ⟨S, ⟨e⟩⟩
    exact hnot_asph ((isAspherical_wedgeCircles S).of_homotopyEquiv e.symm x₀)
  exact ⟨hconn, hdim, hfree, hnot_asph, hnot_wedge⟩

end Witnesses

end Topology.CWComplex
