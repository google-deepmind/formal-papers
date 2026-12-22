module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexStressHomotopy
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Connelly's Positive-Semidefinite Stress Matrix Theorem for Convex Polygons

Formalization of Connelly's theorem on equilibrium stresses of planar strictly convex polygons
(Connelly 1982, Theorem 5) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Kernel identification, explicit PSD stress, and homotopy (Steps 1–3, via
  `ConvexStressKernel` and `ConvexStressHomotopy`)**: for any strictly positively convex $n$-gon
  ($4 \le n$) in $\mathbb{R}^2$ and equilibrium stress $\omega$ strictly positive on boundary
  edges and non-positive on non-boundary pairs, $\Omega(\omega) \succeq 0$ and
  $\mathrm{rank}(\Omega(\omega)) = n - 3$.
* **Convex-hull boundary and cyclic ordering**: `EuclideanGeometry.IsConvexHullBoundaryEdge`
  for finite planar configurations (equivalent both to cyclic adjacency via `finRotate` and to the
  segment lying in `frontier (convexHull ℝ (Set.range p))`), together with centroid angular sorting
  (`EuclideanGeometry.exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition`).
* **Unordered Connelly theorem and universal global rigidity**: for any graph $G$ on $|\iota| \ge 4$
  vertices in strictly convex position in $\mathbb{R}^2$ admitting an equilibrium stress $\omega$
  strictly positive on convex-hull boundary edges and non-positive on non-boundary edges of $G$,
  $\Omega(\omega) \succeq 0$, $\mathrm{rank}(\Omega(\omega)) = |\iota| - 3$, $(G, p)$ has rigid
  edge directions, and $(G, p)$ is universally rigid (hence globally rigid in $\mathbb{R}^2$ and in
  every Euclidean space).
* **Concrete witnesses**: asymmetric strictly convex pentagon on a proper non-complete graph
  ($K_5$ minus a diagonal), shuffled non-cyclic vertex labeling, and boundary-sign sharpness.

## Main declarations

* `EuclideanGeometry.IsConvexHullBoundaryEdge`,
  `EuclideanGeometry.isConvexHullBoundaryEdge_def`,
  `EuclideanGeometry.isConvexHullBoundaryEdge_iff`,
  `EuclideanGeometry.isConvexHullBoundaryEdge_symm`,
  `EuclideanGeometry.isConvexHullBoundaryEdge_iff_finRotate`,
  `EuclideanGeometry.isConvexHullBoundaryEdge_iff_segment_subset_frontier`.
* `EuclideanGeometry.exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition`,
  `EuclideanGeometry.posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition`,
  `EuclideanGeometry.hasRigidEdgeDirections_of_strictlyConvexPosition`,
  `EuclideanGeometry.isUniversallyRigid_of_strictlyConvexPosition`,
  `EuclideanGeometry.isGloballyRigidIn_of_strictlyConvexPosition`,
  `EuclideanGeometry.isGloballyRigid_of_strictlyConvexPosition`.
* Witnesses: `EuclideanGeometry.convexPentagonConfig`,
  `EuclideanGeometry.convexPentagonMissingChordGraph`, `EuclideanGeometry.convexPentagonStress`,
  `EuclideanGeometry.posSemidef_and_rank_stressMatrix_convexPentagonStress`,
  `EuclideanGeometry.isUniversallyRigid_convexPentagon`,
  `EuclideanGeometry.isGloballyRigid_convexPentagon`,
  `EuclideanGeometry.not_posSemidef_stressMatrix_neg_convexPentagonStress`,
  `EuclideanGeometry.posSemidef_and_rank_stressMatrix_shuffledConvexPentagon`.

*
, formalizing Connelly (1982), *Rigidity and energy*,
  Invent. Math. 66 (1982), 11–33, Theorem 5:
  * `IsConvexHullBoundaryEdge`,
    `isConvexHullBoundaryEdge_def`, `isConvexHullBoundaryEdge_iff`.
  * `isConvexHullBoundaryEdge_symm`,
    `isConvexHullBoundaryEdge_comp_equiv_iff`, `isConvexHullBoundaryEdge_iff_finRotate`,
    `injective_of_strictlyConvexPosition`, `strictlyConvexPosition_of_isStrictlyPosConvex`,
    `exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition`,
    `isConvexHullBoundaryEdge_iff_segment_subset_frontier`,
    `affineSpan_range_eq_top_of_strictlyConvexPosition`.
  *
    `posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition`,
    `hasRigidEdgeDirections_of_strictlyConvexPosition`,
    `isUniversallyRigid_of_strictlyConvexPosition`,
    `isGloballyRigidIn_of_strictlyConvexPosition`, `isGloballyRigid_of_strictlyConvexPosition`.
  * `convexPentagonConfig`,
    `convexPentagonMissingChordGraph`, `convexPentagonMissingChordGraph_adj`,
    `convexPentagonStress`, `isStrictlyPosConvex_convexPentagon`,
    `strictlyConvexPosition_convexPentagon`, `isEquilibriumStress_convexPentagonStress`,
    `posSemidef_and_rank_stressMatrix_convexPentagonStress`, `isUniversallyRigid_convexPentagon`,
    `isGloballyRigid_convexPentagon`, `not_posSemidef_stressMatrix_neg_convexPentagonStress`,
    `posSemidef_and_rank_stressMatrix_shuffledConvexPentagon`.

## References

* Bryan Chen, Robert Connelly, Anthony Nixon, Louis Theran, *Universal rigidity on the line,
  point order*, arXiv:2104.01892 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Real

namespace EuclideanGeometry

/-! ### Section 5: Convex-Hull Boundary, Cyclic Ordering, and Unordered Connelly Theorem -/

section BoundaryAndUnordered

/-- Two vertices $u, v$ of a planar configuration $p \colon \iota \to \mathbb{R}^2$ form a
**convex-hull boundary edge** if $u \ne v$, $p(u) \ne p(v)$, and all remaining vertices $p(w)$
($w \ne u, v$) lie strictly on the same open side of the line through $p(u)$ and $p(v)$. -/
def IsConvexHullBoundaryEdge {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2)) (u v : ι) : Prop :=
  u ≠ v ∧ p u ≠ p v ∧
    ((∀ w : ι, w ≠ u → w ≠ v →
        0 < stdPlaneOrientation.areaForm (p v - p u) (p w - p u)) ∨
     (∀ w : ι, w ≠ u → w ≠ v →
        stdPlaneOrientation.areaForm (p v - p u) (p w - p u) < 0))

/-- Definitional unfolding of `EuclideanGeometry.IsConvexHullBoundaryEdge`. -/
theorem isConvexHullBoundaryEdge_def {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2))
    (u v : ι) :
    IsConvexHullBoundaryEdge p u v =
      (u ≠ v ∧ p u ≠ p v ∧
        ((∀ w : ι, w ≠ u → w ≠ v →
            0 < stdPlaneOrientation.areaForm (p v - p u) (p w - p u)) ∨
         (∀ w : ι, w ≠ u → w ≠ v →
            stdPlaneOrientation.areaForm (p v - p u) (p w - p u) < 0))) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsConvexHullBoundaryEdge`. -/
@[grind =] theorem isConvexHullBoundaryEdge_iff {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} {u v : ι} :
    IsConvexHullBoundaryEdge p u v ↔
      u ≠ v ∧ p u ≠ p v ∧
        ((∀ w : ι, w ≠ u → w ≠ v →
            0 < stdPlaneOrientation.areaForm (p v - p u) (p w - p u)) ∨
         (∀ w : ι, w ≠ u → w ≠ v →
            stdPlaneOrientation.areaForm (p v - p u) (p w - p u) < 0)) := Iff.rfl

private lemma areaForm_swap_endpoints (a b c : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a - b) (c - b) =
      -stdPlaneOrientation.areaForm (b - a) (c - a) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

/-- `EuclideanGeometry.IsConvexHullBoundaryEdge` is symmetric in its two vertex arguments. -/
theorem isConvexHullBoundaryEdge_symm {ι : Type*} {p : ι → EuclideanSpace ℝ (Fin 2)}
    {u v : ι} :
    IsConvexHullBoundaryEdge p u v ↔ IsConvexHullBoundaryEdge p v u := by
  have swap_aux : ∀ {x y : ι}, IsConvexHullBoundaryEdge p x y →
      IsConvexHullBoundaryEdge p y x := by
    rintro x y ⟨hxy, hpxy, hpos | hneg⟩
    · refine ⟨hxy.symm, hpxy.symm, Or.inr fun w hwy hwx ↦ ?_⟩
      rw [areaForm_swap_endpoints]
      exact neg_lt_zero.mpr (hpos w hwx hwy)
    · refine ⟨hxy.symm, hpxy.symm, Or.inl fun w hwy hwx ↦ ?_⟩
      rw [areaForm_swap_endpoints]
      exact neg_pos.mpr (hneg w hwx hwy)
  exact ⟨swap_aux, swap_aux⟩

/-- Reindexing along an equivalence preserves and reflects
`EuclideanGeometry.IsConvexHullBoundaryEdge`. -/
theorem isConvexHullBoundaryEdge_comp_equiv_iff {ι ι' : Type*} (e : ι' ≃ ι)
    (p : ι → EuclideanSpace ℝ (Fin 2)) (a b : ι') :
    IsConvexHullBoundaryEdge (p ∘ e) a b ↔ IsConvexHullBoundaryEdge p (e a) (e b) := by
  simp only [isConvexHullBoundaryEdge_iff, Function.comp_apply, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · refine ⟨fun h w hwa hwb ↦ ?_, fun h w hwa hwb ↦ h (e w) (e.injective.ne hwa)
        (e.injective.ne hwb)⟩
    have hw := h (e.symm w) (fun hs ↦ hwa (by simpa using congrArg e hs))
      (fun hs ↦ hwb (by simpa using congrArg e hs))
    simpa using hw
  · refine ⟨fun h w hwa hwb ↦ ?_, fun h w hwa hwb ↦ h (e w) (e.injective.ne hwa)
        (e.injective.ne hwb)⟩
    have hw := h (e.symm w) (fun hs ↦ hwa (by simpa using congrArg e hs))
      (fun hs ↦ hwb (by simpa using congrArg e hs))
    simpa using hw

/-- For a strictly positively convex $n$-gon ($3 \le n$), `IsConvexHullBoundaryEdge` holds
for $(u, v)$ if and only if $u$ and $v$ are cyclically adjacent (`v = finRotate n u` or
`u = finRotate n v`). -/
theorem isConvexHullBoundaryEdge_iff_finRotate {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (u v : Fin n) :
    IsConvexHullBoundaryEdge (fun i ↦ poly i) u v ↔
      v = finRotate n u ∨ u = finRotate n v := by
  have hn3 : 3 ≤ n := hconv.three_le
  have hrot_ne : ∀ i : Fin n, finRotate n i ≠ i := fun i ↦ by
    have : NeZero n := ⟨by omega⟩
    simpa only [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i
  have hpoly_ne : ∀ i : Fin n, poly i ≠ poly (finRotate n i) := fun i hi ↦ by
    have hne : ((Finset.univ.erase i).erase (finRotate n i)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrot_ne i,
        Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    obtain ⟨w, hw⟩ := hne
    obtain ⟨hwrot, hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwi, _⟩ := Finset.mem_erase.mp hw'
    have hpos : 0 < stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i)
        (poly w - poly i) :=
      Polygon.mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane i w hwi hwrot)
    rw [hi, sub_self, map_zero, LinearMap.zero_apply] at hpos
    linarith
  constructor
  · rintro ⟨huv, _, hside⟩
    by_contra hnot
    push Not at hnot
    have h1 : stdPlaneOrientation.areaForm (poly v - poly u)
        (poly (finRotate n u) - poly u) < 0 := by
      have hpos : 0 < stdPlaneOrientation.areaForm (poly (finRotate n u) - poly u)
          (poly v - poly u) :=
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (hconv.vertex_mem_openEdgeHalfPlane u v huv.symm hnot.1)
      rw [stdPlaneOrientation.areaForm_swap] at hpos
      linarith
    have h2 : 0 < stdPlaneOrientation.areaForm (poly v - poly u)
        (poly (finRotate n v) - poly u) := by
      have hpos : 0 < stdPlaneOrientation.areaForm (poly (finRotate n v) - poly v)
          (poly u - poly v) :=
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (hconv.vertex_mem_openEdgeHalfPlane v u huv hnot.2)
      have heq : stdPlaneOrientation.areaForm (poly (finRotate n v) - poly v) (poly u - poly v) =
          stdPlaneOrientation.areaForm (poly v - poly u) (poly (finRotate n v) - poly u) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
        ring
      linarith
    rcases hside with hpos | hneg
    · linarith [hpos (finRotate n u) (hrot_ne u) hnot.1.symm]
    · linarith [hneg (finRotate n v) hnot.2.symm (hrot_ne v)]
  · rintro (rfl | rfl)
    · refine ⟨(hrot_ne u).symm, hpoly_ne u, Or.inl fun w hwu hwrot ↦ ?_⟩
      exact Polygon.mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane u w hwu hwrot)
    · refine isConvexHullBoundaryEdge_symm.mpr ⟨(hrot_ne v).symm, hpoly_ne v,
        Or.inl fun w hwv hwrot ↦ ?_⟩
      exact Polygon.mem_openEdgeHalfPlane_iff.mp
        (hconv.vertex_mem_openEdgeHalfPlane v w hwv hwrot)

/-- Any configuration in strictly convex position (`∀ v, p v ∉ convexHull ℝ (p '' {w | w ≠ v})`)
is injective. -/
theorem injective_of_strictlyConvexPosition {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v})) :
    Function.Injective p := by
  intro u v huv
  by_contra hne
  exact hp u (subset_convexHull ℝ _ ⟨v, Ne.symm hne, huv.symm⟩)

/-- Every strictly positively convex polygon in $\mathbb{R}^2$ is in strictly convex position. -/
theorem strictlyConvexPosition_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (v : Fin n) :
    poly v ∉ convexHull ℝ ((fun i ↦ poly i) '' {w : Fin n | w ≠ v}) := by
  have hn3 : 3 ≤ n := hconv.three_le
  have hrot2_ne : ∀ i : Fin n, finRotate n (finRotate n i) ≠ i := fun i ↦ by
    have : NeZero n := ⟨by omega⟩
    simpa only [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn3 i
  let j : Fin n := (finRotate n).symm v
  have hj_rot : finRotate n j = v := (finRotate n).apply_symm_apply v
  let Ψ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    AffineMap.mk' (fun x ↦
        stdPlaneOrientation.areaForm (poly.edgeVec j) (x - poly j) +
          stdPlaneOrientation.areaForm (poly.edgeVec v) (x - poly v))
      (stdPlaneOrientation.areaForm (poly.edgeVec j) +
        stdPlaneOrientation.areaForm (poly.edgeVec v))
      (poly v) fun x ↦ by
        simp only [LinearMap.add_apply, vadd_eq_add, vsub_eq_sub, map_sub]
        ring
  have hΨ_v : Ψ (poly v) = 0 := by
    change stdPlaneOrientation.areaForm (poly (finRotate n j) -ᵥ poly j) (poly v - poly j) +
      stdPlaneOrientation.areaForm (poly.edgeVec v) (poly v - poly v) = 0
    rw [hj_rot, vsub_eq_sub, stdPlaneOrientation.areaForm_apply_self, sub_self, map_zero, add_zero]
  have hΨ_pos : ∀ w : Fin n, w ≠ v → 0 < Ψ (poly w) := fun w hwv ↦ by
    change 0 < stdPlaneOrientation.areaForm (poly.edgeVec j) (poly w - poly j) +
      stdPlaneOrientation.areaForm (poly.edgeVec v) (poly w - poly v)
    by_cases hwj : w = j
    · rw [hwj]
      have h0 : stdPlaneOrientation.areaForm (poly.edgeVec j) (poly j - poly j) = 0 := by simp
      have hpos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec v) (poly j - poly v) :=
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (hconv.vertex_mem_openEdgeHalfPlane v j (hwj ▸ hwv) fun h ↦
            hrot2_ne j (by rw [hj_rot, ← h]))
      linarith
    · have h1 : 0 < stdPlaneOrientation.areaForm (poly.edgeVec j) (poly w - poly j) :=
        Polygon.mem_openEdgeHalfPlane_iff.mp
          (hconv.vertex_mem_openEdgeHalfPlane j w hwj (hj_rot ▸ hwv))
      have h2 : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec v) (poly w - poly v) :=
        Polygon.mem_closedEdgeHalfPlane_iff.mp
          (hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane v w)
      linarith
  intro hmem
  have hsub : convexHull ℝ ((fun i ↦ poly i) '' {w : Fin n | w ≠ v}) ⊆ {x | 0 < Ψ x} := by
    refine convexHull_min ?_ ((convex_Ioi (0 : ℝ)).affine_preimage Ψ)
    rintro _ ⟨w, hw, rfl⟩
    exact hΨ_pos w hw
  have hmem_pos := hsub hmem
  rw [Set.mem_ofPred_eq, hΨ_v] at hmem_pos
  exact lt_irrefl 0 hmem_pos

section CyclicSortHelpers

private def toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private lemma areaForm_eq_norm_mul_sin_arg (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v =
      ‖toC u‖ * ‖toC v‖ * Real.sin ((toC v).arg - (toC u).arg) := by
  rw [stdPlaneOrientation_areaForm_apply]
  have hu0 : u 0 = ‖toC u‖ * Real.cos (toC u).arg := (Complex.norm_mul_cos_arg (toC u)).symm
  have hu1 : u 1 = ‖toC u‖ * Real.sin (toC u).arg := (Complex.norm_mul_sin_arg (toC u)).symm
  have hv0 : v 0 = ‖toC v‖ * Real.cos (toC v).arg := (Complex.norm_mul_cos_arg (toC v)).symm
  have hv1 : v 1 = ‖toC v‖ * Real.sin (toC v).arg := (Complex.norm_mul_sin_arg (toC v)).symm
  rw [hu0, hu1, hv0, hv1, Real.sin_sub]
  ring

private lemma toC_ne_zero_iff (u : EuclideanSpace ℝ (Fin 2)) : toC u ≠ 0 ↔ u ≠ 0 := by
  constructor
  · intro h0 hu
    apply h0
    apply Complex.ext <;> simp [toC, hu]
  · intro h0 hC
    apply h0
    ext i
    fin_cases i
    · simpa [toC] using congrArg Complex.re hC
    · simpa [toC] using congrArg Complex.im hC

private lemma cramer_areaForm_three (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u₂ u₃ • u₁ +
      stdPlaneOrientation.areaForm u₃ u₁ • u₂ +
      stdPlaneOrientation.areaForm u₁ u₂ • u₃ = 0 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, stdPlaneOrientation_areaForm_apply] <;>
    ring

private lemma areaForm_sub_sub_eq_sum (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (u₂ - u₁) (u₃ - u₁) =
      stdPlaneOrientation.areaForm u₁ u₂ +
        stdPlaneOrientation.areaForm u₂ u₃ +
        stdPlaneOrientation.areaForm u₃ u₁ := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma areaForm_ne_zero_of_strictlyConvexPosition {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {u v w : ι} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    stdPlaneOrientation.areaForm (p v - p u) (p w - p u) ≠ 0 := by
  have hinj := injective_of_strictlyConvexPosition hp
  intro harea
  have hne : p v - p u ≠ 0 := sub_ne_zero.mpr (hinj.ne huv.symm)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_areaForm_eq_zero hne harea
  have hconv := convex_convexHull ℝ (p '' {z : ι | z ≠ u})
  have hmem_v : p v ∈ convexHull ℝ (p '' {z : ι | z ≠ u}) :=
    subset_convexHull ℝ _ ⟨v, huv.symm, rfl⟩
  have hmem_w : p w ∈ convexHull ℝ (p '' {z : ι | z ≠ u}) :=
    subset_convexHull ℝ _ ⟨w, huw.symm, rfl⟩
  by_cases ht0 : t ≤ 0
  · have hpos : 0 < 1 - t := by linarith
    have hcombo : (1 / (1 - t)) • p w + ((-t) / (1 - t)) • p v = p u := by
      have ht' : p w - p u = t • p v - t • p u := by simpa [smul_sub] using ht
      have heq : p w + (-t) • p v = (1 - t) • p u := by
        rw [sub_smul, one_smul, neg_smul]
        have := congrArg (fun z ↦ z + p u - t • p v) ht'
        abel_nf at this ⊢
        simpa [neg_smul] using this
      calc (1 / (1 - t)) • p w + ((-t) / (1 - t)) • p v
          = (1 - t)⁻¹ • (p w + (-t) • p v) := by
            ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        _ = (1 - t)⁻¹ • ((1 - t) • p u) := by rw [heq]
        _ = p u := by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    have hcomb_mem : p u ∈ convexHull ℝ (p '' {z : ι | z ≠ u}) := by
      rw [← hcombo]
      exact (convex_iff_add_mem.mp hconv) hmem_w hmem_v
        (div_nonneg zero_le_one hpos.le) (div_nonneg (by linarith) hpos.le)
        (by field_simp; ring)
    exact hp u hcomb_mem
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · have hconv_w := convex_convexHull ℝ (p '' {z : ι | z ≠ w})
      have hcombo : (1 - t) • p u + t • p v = p w := by
        rw [sub_smul, one_smul]
        have := congrArg (fun z ↦ z + p u) ht
        rw [smul_sub] at this
        abel_nf at this ⊢
        exact this.symm
      have hcomb_mem : p w ∈ convexHull ℝ (p '' {z : ι | z ≠ w}) := by
        rw [← hcombo]
        exact (convex_iff_add_mem.mp hconv_w) (subset_convexHull ℝ _ ⟨u, huw, rfl⟩)
          (subset_convexHull ℝ _ ⟨v, hvw, rfl⟩) (by linarith) ht0.le (by ring)
      exact hp w hcomb_mem
    · push Not at ht1
      have hconv_v := convex_convexHull ℝ (p '' {z : ι | z ≠ v})
      have hcombo : ((t - 1) / t) • p u + (1 / t) • p w = p v := by
        have ht' : p w + (t - 1) • p u = t • p v := by
          ext r
          have hr := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z r) ht
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hr ⊢
          linarith
        calc ((t - 1) / t) • p u + (1 / t) • p w
            = t⁻¹ • (p w + (t - 1) • p u) := by
              ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          _ = t⁻¹ • (t • p v) := by rw [ht']
          _ = p v := by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      have hcomb_mem : p v ∈ convexHull ℝ (p '' {z : ι | z ≠ v}) := by
        rw [← hcombo]
        exact (convex_iff_add_mem.mp hconv_v) (subset_convexHull ℝ _ ⟨u, huv, rfl⟩)
          (subset_convexHull ℝ _ ⟨w, hvw.symm, rfl⟩)
          (div_nonneg (by linarith) ht0.le) (div_nonneg zero_le_one ht0.le)
          (by field_simp; ring)
      exact hp v hcomb_mem

private lemma not_eq_pos_combo_centroid {ι : Type*} [Fintype ι]
    (hn : 3 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {v : ι} {r s : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hrs : r + s = 1)
    (hpos_lt : r < (Fintype.card ι : ℝ))
    (hy : y ∈ convexHull ℝ (p '' {w : ι | w ≠ v}))
    (heq : p v = r • ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, p i) + s • y) : False := by
  classical
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h1 : 0 < 1 - r / n := by
    rw [sub_pos, div_lt_one hn_pos]
    exact hpos_lt
  let c : EuclideanSpace ℝ (Fin 2) := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, p i
  have hc_split : c = (1 / n) • p v + ∑ i ∈ Finset.univ.erase v, (1 / n) • p i := by
    dsimp [c]
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ v), smul_add, Finset.smul_sum,
      one_div]
  let c₀ : EuclideanSpace ℝ (Fin 2) :=
    (Finset.univ.erase v).centerMass (fun _ ↦ ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹) p
  have hc₀_sum : ∑ i ∈ Finset.univ.erase v, ((Fintype.card ι - 1 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      nsmul_eq_mul]
    have hne : ((Fintype.card ι - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card ι - 1 ≠ 0)
    exact mul_inv_cancel₀ hne
  have hc₀_mem : c₀ ∈ convexHull ℝ (p '' {w : ι | w ≠ v}) := by
    refine (convex_convexHull ℝ _).centerMass_mem (fun _ _ ↦ by positivity)
      (by linarith [hc₀_sum]) fun i hi ↦ subset_convexHull ℝ _
        ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩
  have hsum_erase : ∑ i ∈ Finset.univ.erase v, (1 / n) • p i =
      (((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ := by
    dsimp [c₀]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hc₀_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    have hne : ((Fintype.card ι - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card ι - 1 ≠ 0)
    congr 1
    field_simp
  have hcomb : p v = ((r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) / (1 - r / n)) • c₀ +
      (s / (1 - r / n)) • y := by
    have heq' : (1 - r / n) • p v =
        (r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ + s • y := by
      have h1' : p v = (r / n) • p v + ((r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ + s • y) := by
        calc p v = r • c + s • y := heq
          _ = r • ((1 / n) • p v + (((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀) + s • y := by
              rw [hc_split, hsum_erase]
          _ = (r / n) • p v + ((r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ + s • y) := by
              rw [smul_add, smul_smul, smul_smul, mul_one_div, ← mul_div_assoc, add_assoc]
      calc (1 - r / n) • p v = p v - (r / n) • p v := by rw [sub_smul, one_smul]
        _ = (r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ + s • y := by
            conv_lhs => arg 1; rw [h1']
            rw [add_sub_cancel_left]
    calc p v = (1 - r / n)⁻¹ • ((1 - r / n) • p v) := by
          rw [smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      _ = (1 - r / n)⁻¹ • ((r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) • c₀ + s • y) := by
          rw [heq']
      _ = ((r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) / (1 - r / n)) • c₀ +
            (s / (1 - r / n)) • y := by
          ext r0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsum_coeff :
      (r * ((Fintype.card ι - 1 : ℕ) : ℝ) / n) / (1 - r / n) + s / (1 - r / n) = 1 := by
    have hm_eq : ((Fintype.card ι - 1 : ℕ) : ℝ) = n - 1 := by
      have h1_le : 1 ≤ Fintype.card ι := by omega
      simp [n, Nat.cast_sub h1_le]
    rw [hm_eq]
    have hs' : s = 1 - r := by linarith
    rw [hs', ← add_div, div_eq_one_iff_eq h1.ne']
    field_simp [hn_pos.ne']
    ring
  have hmem_pv : p v ∈ convexHull ℝ (p '' {w : ι | w ≠ v}) := by
    rw [hcomb]
    exact (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hc₀_mem hy (by positivity)
      (by positivity) hsum_coeff
  exact hp v hmem_pv

private lemma sin_nonpos_of_pi_le_of_lt_two_pi {x : ℝ} (hx1 : π ≤ x) (hx2 : x < 2 * π) :
    Real.sin x ≤ 0 := by
  have heq : x = (x - π) + π := by ring
  rw [heq, Real.sin_add_pi, neg_nonpos]
  exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

private lemma sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ} (hx1 : π < x) (hx2 : x < 2 * π) :
    Real.sin x < 0 := by
  have heq : x = (x - π) + π := by ring
  rw [heq, Real.sin_add_pi, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma convex_combo_of_neg_coeff_eq {a b t : ℝ} {x y z c : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < a) (hb : 0 < b) (ht : t < 0) (hsum : t + a + b < 0)
    (heq : t • (x - c) + a • (y - c) + b • (z - c) = 0) :
    x = (-(t + a + b) / (-t)) • c +
      ((a + b) / (-t)) • ((a / (a + b)) • y + (b / (a + b)) • z) := by
  have hab : a + b ≠ 0 := by linarith
  have ht0 : -t ≠ 0 := by linarith
  have htn : t ≠ 0 := ht.ne
  ext r
  have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v r) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul] at hr ⊢
  field_simp
  linarith

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} (h : ¬P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

end CyclicSortHelpers

/-- **Cyclic ordering existence**: any finite configuration $p \colon \iota \to \mathbb{R}^2$
on $|\iota| \ge 3$ vertices in strictly convex position admits a vertex enumeration
$e \colon \mathrm{Fin}\,|\iota| \simeq \iota$ forming a strictly positively convex polygon. -/
theorem exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v})) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      Polygon.IsStrictlyPosConvex stdPlaneOrientation ⟨p ∘ e⟩ := by
  classical
  let n : ℕ := Fintype.card ι
  have : NeZero n := ⟨by omega⟩
  let c : EuclideanSpace ℝ (Fin 2) := (n : ℝ)⁻¹ • ∑ i : ι, p i
  have hc_sum : ∑ i : ι, (p i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    change ∑ i : ι, p i - n • ((n : ℝ)⁻¹ • ∑ i : ι, p i) = 0
    rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [mul_inv_cancel₀ hn_ne, one_smul, sub_self]
  have hp_ne_c : ∀ v : ι, p v - c ≠ 0 := fun v h0 ↦ by
    obtain ⟨w, hw⟩ : ∃ w : ι, w ≠ v := by
      have hcard_er : (Finset.univ.erase v).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase v).card)
      exact ⟨w, (Finset.mem_erase.mp hw).1⟩
    exact not_eq_pos_combo_centroid hcard hp (r := 1) (s := 0) (y := p w) zero_le_one le_rfl
      (add_zero 1) (by exact_mod_cast (by omega : 1 < Fintype.card ι))
      (subset_convexHull ℝ _ ⟨w, hw, rfl⟩) (by
        have hpc : p v = c := sub_eq_zero.mp h0
        change p v = (1 : ℝ) • ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, p i) + (0 : ℝ) • p w
        rw [one_smul, zero_smul, add_zero]
        exact hpc)
  let θ (v : ι) : ℝ := (toC (p v - c)).arg
  have hθ_range : ∀ v : ι, -π < θ v ∧ θ v ≤ π := fun v ↦
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hθ_inj : Function.Injective θ := fun u v huv ↦ by
    by_contra hne
    have hCu : 0 < ‖toC (p u - c)‖ := norm_pos_iff.mpr ((toC_ne_zero_iff _).mpr (hp_ne_c u))
    have hCv : 0 < ‖toC (p v - c)‖ := norm_pos_iff.mpr ((toC_ne_zero_iff _).mpr (hp_ne_c v))
    let t : ℝ := ‖toC (p v - c)‖ / ‖toC (p u - c)‖
    have ht_pos : 0 < t := div_pos hCv hCu
    have hvec : p v - c = t • (p u - c) := by
      ext i
      fin_cases i
      · have h0u : (p u - c) 0 = ‖toC (p u - c)‖ * Real.cos (θ u) :=
          (Complex.norm_mul_cos_arg (toC (p u - c))).symm
        have h0v : (p v - c) 0 = ‖toC (p v - c)‖ * Real.cos (θ v) :=
          (Complex.norm_mul_cos_arg (toC (p v - c))).symm
        simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        rw [h0u, h0v, huv]
        dsimp [t]; field_simp [hCu.ne']
      · have h1u : (p u - c) 1 = ‖toC (p u - c)‖ * Real.sin (θ u) :=
          (Complex.norm_mul_sin_arg (toC (p u - c))).symm
        have h1v : (p v - c) 1 = ‖toC (p v - c)‖ * Real.sin (θ v) :=
          (Complex.norm_mul_sin_arg (toC (p v - c))).symm
        simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        rw [h1u, h1v, huv]
        dsimp [t]; field_simp [hCu.ne']
    by_cases ht1 : t ≤ 1
    · have hcomb : p v = (1 - t) • c + t • p u := by
        have := congrArg (fun z ↦ z + c) hvec
        rw [smul_sub, sub_add_cancel] at this
        rw [this, sub_smul, one_smul]
        abel
      exact not_eq_pos_combo_centroid hcard hp (r := 1 - t) (s := t) (y := p u)
        (by linarith) ht_pos.le (by ring) (by
          have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
          linarith)
        (subset_convexHull ℝ _ ⟨u, hne, rfl⟩) hcomb
    · push Not at ht1
      have hcomb : p u = (1 - t⁻¹) • c + t⁻¹ • p v := by
        have hv' : t⁻¹ • (p v - c) = p u - c := by
          rw [hvec, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        have := congrArg (fun z ↦ z + c) hv'
        rw [smul_sub, sub_add_cancel] at this
        rw [← this, sub_smul, one_smul]
        abel
      have htinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
      exact not_eq_pos_combo_centroid hcard hp (r := 1 - t⁻¹) (s := t⁻¹) (y := p v)
        (by linarith) (inv_pos.mpr ht_pos).le (by ring) (by
          have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
          have : 0 < t⁻¹ := inv_pos.mpr ht_pos
          linarith)
        (subset_convexHull ℝ _ ⟨v, Ne.symm hne, rfl⟩) hcomb
  let S : Finset ℝ := Finset.univ.image θ
  have hS_card : S.card = n := Finset.card_image_of_injective Finset.univ hθ_inj
  let emb : Fin n ↪o ℝ := S.orderEmbOfFin hS_card
  have hemb_mem : ∀ k : Fin n, ∃ v : ι, θ v = emb k := fun k ↦ by
    have hk : emb k ∈ S := S.orderEmbOfFin_mem hS_card k
    rcases Finset.mem_image.mp hk with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  let toFun (k : Fin n) : ι := Classical.choose (hemb_mem k)
  have htoFun_spec : ∀ k : Fin n, θ (toFun k) = emb k := fun k ↦
    Classical.choose_spec (hemb_mem k)
  have htoFun_inj : Function.Injective toFun := fun a b hab ↦
    emb.injective (by rw [← htoFun_spec a, ← htoFun_spec b, hab])
  have htoFun_bij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, Fintype.card_fin n⟩
  let e : Fin n ≃ ι := Equiv.ofBijective toFun htoFun_bij
  have he_strict : ∀ a b : Fin n, a < b → θ (e a) < θ (e b) := fun a b hab ↦ by
    change θ (toFun a) < θ (toFun b)
    rw [htoFun_spec a, htoFun_spec b]
    exact emb.lt_iff_lt.mpr hab
  have he_lt_iff : ∀ a b : Fin n, a < b ↔ θ (e a) < θ (e b) := fun a b ↦
    ⟨he_strict a b, fun h ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hlt
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h (he_strict b a hgt)).elim⟩
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨p ∘ e⟩
  let uvec (k : Fin n) : EuclideanSpace ℝ (Fin 2) := poly k - c
  have hu_norm_pos : ∀ k : Fin n, 0 < ‖toC (uvec k)‖ := fun k ↦
    norm_pos_iff.mpr ((toC_ne_zero_iff _).mpr (hp_ne_c (e k)))
  have hu_sum : ∑ k : Fin n, uvec k = 0 := by
    calc ∑ k : Fin n, (p (e k) - c)
        = ∑ i : ι, (p i - c) := e.sum_comp (fun i ↦ p i - c)
      _ = 0 := hc_sum
  let arcLen (a b : Fin n) : ℝ :=
    if a < b then θ (e b) - θ (e a) else θ (e b) + 2 * π - θ (e a)
  have harc_bounds : ∀ {a b : Fin n}, a ≠ b → 0 < arcLen a b ∧ arcLen a b < 2 * π := by
    intro a b hab
    dsimp [arcLen]
    have ha := hθ_range (e a)
    have hb := hθ_range (e b)
    split_ifs with hlt
    · have hθlt := (he_lt_iff a b).mp hlt
      constructor <;> linarith
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      have hθgt := (he_lt_iff b a).mp hgt
      constructor <;> linarith
  have harc_sin : ∀ a b : Fin n,
      Real.sin (θ (e b) - θ (e a)) = Real.sin (arcLen a b) := fun a b ↦ by
    dsimp [arcLen]
    split_ifs
    · rfl
    · have : θ (e b) + 2 * π - θ (e a) = (θ (e b) - θ (e a)) + 2 * π := by ring
      rw [this, Real.sin_add_two_pi]
  have harea_arc : ∀ a b : Fin n,
      stdPlaneOrientation.areaForm (uvec a) (uvec b) =
        ‖toC (uvec a)‖ * ‖toC (uvec b)‖ * Real.sin (arcLen a b) := fun a b ↦ by
    have huarg : ∀ k : Fin n, (toC (uvec k)).arg = θ (e k) := fun _ ↦ rfl
    rw [areaForm_eq_norm_mul_sin_arg, huarg a, huarg b, harc_sin]
  have harea_edge_pos : ∀ i : Fin n,
      0 < stdPlaneOrientation.areaForm (uvec i) (uvec (finRotate n i)) := by
    intro i
    let j : Fin n := finRotate n i
    have hij_ne : i ≠ j := by
      dsimp only [j]; rw [finRotate_apply]
      exact (TauCeti.add_one_ne_self (by omega) i).symm
    have hij_arc := harc_bounds hij_ne
    have hlt_pi : arcLen i j < π := by
      by_contra hge
      push Not at hge
      have harc_ge_pi : ∀ m : Fin n, m ≠ i → π ≤ arcLen i m ∧
          (m ≠ j → π < arcLen i m) := by
        intro m hmi
        by_cases hlast : i.val = n - 1
        · have h1_mod : ((1 : Fin n) : ℕ) = 1 := by
            simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
          have hj0 : j = ⟨0, by omega⟩ := by
            ext
            dsimp only [j]
            rw [finRotate_apply, Fin.val_add, hlast, h1_mod,
              Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hmi_lt : m < i := by
            change m.val < i.val
            have hm_lt : m.val < n := m.isLt
            have hne_val : m.val ≠ i.val := fun h ↦ hmi (Fin.ext h)
            omega
          have hjm : j ≤ m := by rw [hj0]; exact Fin.zero_le m
          have harc_j : arcLen i j = θ (e j) + 2 * π - θ (e i) :=
            ite_false_eq (not_lt.mpr (by rw [hj0]; exact Fin.zero_le i)) _ _
          have harc_m : arcLen i m = θ (e m) + 2 * π - θ (e i) :=
            ite_false_eq (not_lt.mpr hmi_lt.le) _ _
          have hθ_jm : θ (e j) ≤ θ (e m) := by
            rcases eq_or_lt_of_le hjm with rfl | hlt_jm
            · exact le_rfl
            · exact (he_strict j m hlt_jm).le
          refine ⟨by rw [harc_m]; rw [harc_j] at hge; linarith, fun hmj ↦ ?_⟩
          have hlt_jm : j < m := lt_of_le_of_ne hjm hmj.symm
          have hθ_jm' := he_strict j m hlt_jm
          rw [harc_m]; rw [harc_j] at hge; linarith
        · have hi_lt : i.val + 1 < n := by omega
          have hj_val : j.val = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hi_lt
          have hij_lt : i < j := by change i.val < j.val; omega
          have harc_j : arcLen i j = θ (e j) - θ (e i) :=
            ite_true_eq hij_lt _ _
          have hθ_i_nonpos : θ (e i) ≤ 0 := by
            rw [harc_j] at hge
            linarith [(hθ_range (e j)).2]
          rcases lt_or_gt_of_ne hmi with hmi_lt | him_lt
          · have harc_m : arcLen i m = θ (e m) + 2 * π - θ (e i) :=
              ite_false_eq (not_lt.mpr hmi_lt.le) _ _
            have hθm := (hθ_range (e m)).1
            refine ⟨by rw [harc_m]; linarith, fun _ ↦ by rw [harc_m]; linarith⟩
          · have hjm : j ≤ m := by change j.val ≤ m.val; change i.val < m.val at him_lt; omega
            have harc_m : arcLen i m = θ (e m) - θ (e i) :=
              ite_true_eq him_lt _ _
            have hθ_jm : θ (e j) ≤ θ (e m) := by
              rcases eq_or_lt_of_le hjm with rfl | hlt_jm
              · exact le_rfl
              · exact (he_strict j m hlt_jm).le
            refine ⟨by rw [harc_m]; rw [harc_j] at hge; linarith, fun hmj ↦ ?_⟩
            have hlt_jm : j < m := lt_of_le_of_ne hjm hmj.symm
            have hθ_jm' := he_strict j m hlt_jm
            rw [harc_m]; rw [harc_j] at hge; linarith
      have hterm_le : ∀ m : Fin n, stdPlaneOrientation.areaForm (uvec i) (uvec m) ≤ 0 := fun m ↦ by
        by_cases hmi : m = i
        · subst hmi; simp
        · rw [harea_arc i m]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_pos (hu_norm_pos i) (hu_norm_pos m)).le
            (sin_nonpos_of_pi_le_of_lt_two_pi (harc_ge_pi m hmi).1 (harc_bounds (Ne.symm hmi)).2)
      let m₀ : Fin n := finRotate n j
      have hm0_i : m₀ ≠ i := by
        dsimp only [m₀, j]; rw [finRotate_apply, finRotate_apply]
        exact TauCeti.add_one_add_one_ne_self hcard i
      have hm0_j : m₀ ≠ j := by
        dsimp only [m₀]; rw [finRotate_apply]
        exact TauCeti.add_one_ne_self (by omega) j
      have hm0_lt : stdPlaneOrientation.areaForm (uvec i) (uvec m₀) < 0 := by
        rw [harea_arc i m₀]
        exact mul_neg_of_pos_of_neg (mul_pos (hu_norm_pos i) (hu_norm_pos m₀))
          (sin_neg_of_pi_lt_of_lt_two_pi ((harc_ge_pi m₀ hm0_i).2 hm0_j)
            (harc_bounds hm0_i.symm).2)
      have hsum_neg : ∑ m : Fin n, stdPlaneOrientation.areaForm (uvec i) (uvec m) < 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
        have hrest : ∑ m ∈ Finset.univ.erase m₀,
            stdPlaneOrientation.areaForm (uvec i) (uvec m) ≤ 0 :=
          Finset.sum_nonpos fun m _ ↦ hterm_le m
        linarith
      have hsum_zero : ∑ m : Fin n, stdPlaneOrientation.areaForm (uvec i) (uvec m) = 0 := by
        rw [← map_sum, hu_sum, map_zero]
      linarith
    rw [harea_arc i j]
    exact mul_pos (mul_pos (hu_norm_pos i) (hu_norm_pos j))
      (Real.sin_pos_of_pos_of_lt_pi hij_arc.1 hlt_pi)
  refine ⟨e, hcard, fun i k hki hkj ↦ Polygon.mem_openEdgeHalfPlane_iff.mpr ?_⟩
  let j : Fin n := finRotate n i
  have hij_ne : i ≠ j := by
    dsimp only [j]; rw [finRotate_apply]
    exact (TauCeti.add_one_ne_self (by omega) i).symm
  have hne0 : stdPlaneOrientation.areaForm (poly j - poly i) (poly k - poly i) ≠ 0 :=
    areaForm_ne_zero_of_strictlyConvexPosition hp (e.injective.ne hij_ne)
      (e.injective.ne hki.symm) (e.injective.ne hkj.symm)
  by_contra! hle
  have hlt : stdPlaneOrientation.areaForm (poly j - poly i) (poly k - poly i) < 0 :=
    hle.lt_of_ne hne0
  let u₁ := uvec i
  let u₂ := uvec j
  let u₃ := uvec k
  let α : ℝ := stdPlaneOrientation.areaForm u₂ u₃
  let β : ℝ := stdPlaneOrientation.areaForm u₃ u₁
  let γ : ℝ := stdPlaneOrientation.areaForm u₁ u₂
  have hγ_pos : 0 < γ := harea_edge_pos i
  have hsum_neg : α + β + γ < 0 := by
    have heq : poly j - poly i = u₂ - u₁ := by dsimp [u₂, u₁, uvec]; abel
    have heq' : poly k - poly i = u₃ - u₁ := by dsimp [u₃, u₁, uvec]; abel
    rw [heq, heq', areaForm_sub_sub_eq_sum] at hlt
    linarith
  have hcram : α • u₁ + β • u₂ + γ • u₃ = 0 := cramer_areaForm_three u₁ u₂ u₃
  have harc_sum : arcLen i j + arcLen j k + arcLen k i = 2 * π := by
    by_cases hlast : i.val = n - 1
    · have h1_mod : ((1 : Fin n) : ℕ) = 1 := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hj0 : j = ⟨0, by omega⟩ := by
        ext
        dsimp only [j]
        rw [finRotate_apply, Fin.val_add, hlast, h1_mod,
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hjk : j < k := by
        rw [hj0]
        exact lt_of_le_of_ne (Fin.zero_le k) (fun h ↦ hkj (by change k = j; rw [hj0, ← h]))
      have hki_lt : k < i := by
        change k.val < i.val
        have hk_lt : k.val < n := k.isLt
        have hne_val : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        omega
      have hij_gt : ¬ i < j := not_lt.mpr (by rw [hj0]; exact Fin.zero_le i)
      dsimp [arcLen]
      rw [ite_false_eq hij_gt, ite_true_eq hjk, ite_true_eq hki_lt]
      ring
    · have hi_lt : i.val + 1 < n := by omega
      have hj_val : j.val = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hi_lt
      have hij_lt : i < j := by change i.val < j.val; omega
      rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
      · have hkj_lt : k < j := lt_trans hki_lt hij_lt
        have hjk_gt : ¬ j < k := not_lt.mpr hkj_lt.le
        dsimp [arcLen]
        rw [ite_true_eq hij_lt, ite_false_eq hjk_gt, ite_true_eq hki_lt]
        ring
      · have hjk_lt : j < k := by
          change j.val < k.val
          change i.val < k.val at hik_lt
          have hne_val : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
          omega
        have hki_gt : ¬ k < i := not_lt.mpr hik_lt.le
        dsimp [arcLen]
        rw [ite_true_eq hij_lt, ite_true_eq hjk_lt, ite_false_eq hki_gt]
        ring
  by_cases hα : α ≤ 0
  · have hsin_jk : Real.sin (arcLen j k) ≤ 0 := by
      have hprod : ‖toC u₂‖ * ‖toC u₃‖ * Real.sin (arcLen j k) ≤ 0 := by
        change ‖toC (uvec j)‖ * ‖toC (uvec k)‖ * Real.sin (arcLen j k) ≤ 0
        rw [← harea_arc j k]
        exact hα
      exact nonpos_of_mul_nonpos_right hprod (mul_pos (hu_norm_pos j) (hu_norm_pos k))
    have harc_jk_pi : π ≤ arcLen j k := by
      by_contra hlt_pi
      push Not at hlt_pi
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (harc_bounds hkj.symm).1 hlt_pi
      linarith
    have harc_ki_lt : arcLen k i < π := by linarith [(harc_bounds hij_ne).1]
    have hβ_pos : 0 < β := by
      have harea_k : β = ‖toC (uvec k)‖ * ‖toC (uvec i)‖ * Real.sin (arcLen k i) := harea_arc k i
      rw [harea_k]
      exact mul_pos (mul_pos (hu_norm_pos k) (hu_norm_pos i))
        (Real.sin_pos_of_pos_of_lt_pi (harc_bounds hki).1 harc_ki_lt)
    have hα_neg : α < 0 := by linarith
    have hpoly_i := convex_combo_of_neg_coeff_eq hβ_pos hγ_pos hα_neg hsum_neg hcram
    let R : ℝ := -(α + β + γ) / (-α)
    let S : ℝ := (β + γ) / (-α)
    let y : EuclideanSpace ℝ (Fin 2) := (β / (β + γ)) • poly j + (γ / (β + γ)) • poly k
    have hR0 : 0 ≤ R := div_nonneg (by linarith) (by linarith)
    have hS0 : 0 ≤ S := div_nonneg (by linarith) (by linarith)
    have hRS : R + S = 1 := by dsimp [R, S]; field_simp [hα_neg.ne]; ring
    have hbg_pos : 0 < β + γ := by linarith
    have hy_mem : y ∈ convexHull ℝ (p '' {w : ι | w ≠ e i}) :=
      (convex_iff_add_mem.mp (convex_convexHull ℝ (p '' {w : ι | w ≠ e i})))
        (subset_convexHull ℝ (p '' {w : ι | w ≠ e i}) ⟨e j, e.injective.ne hij_ne.symm, rfl⟩)
        (subset_convexHull ℝ (p '' {w : ι | w ≠ e i}) ⟨e k, e.injective.ne hki, rfl⟩)
        (div_nonneg hβ_pos.le hbg_pos.le) (div_nonneg hγ_pos.le hbg_pos.le)
        (by field_simp [hbg_pos.ne'])
    have hR_lt1 : R < 1 := by dsimp [R]; rw [div_lt_one (by linarith)]; linarith
    exact not_eq_pos_combo_centroid hcard hp hR0 hS0 hRS
      (lt_trans hR_lt1 (by exact_mod_cast (by omega : 1 < Fintype.card ι))) hy_mem hpoly_i
  · push Not at hα
    have hβ_neg : β < 0 := by linarith
    have hcram' : β • u₂ + α • u₁ + γ • u₃ = 0 := by
      rw [← add_comm (α • u₁) (β • u₂)]; exact hcram
    have hpoly_j := convex_combo_of_neg_coeff_eq hα hγ_pos hβ_neg (by linarith) hcram'
    let R : ℝ := -(β + α + γ) / (-β)
    let S : ℝ := (α + γ) / (-β)
    let y : EuclideanSpace ℝ (Fin 2) := (α / (α + γ)) • poly i + (γ / (α + γ)) • poly k
    have hR0 : 0 ≤ R := div_nonneg (by linarith) (by linarith)
    have hS0 : 0 ≤ S := div_nonneg (by linarith) (by linarith)
    have hRS : R + S = 1 := by dsimp [R, S]; field_simp [hβ_neg.ne]; ring
    have hag_pos : 0 < α + γ := by linarith
    have hy_mem : y ∈ convexHull ℝ (p '' {w : ι | w ≠ e j}) :=
      (convex_iff_add_mem.mp (convex_convexHull ℝ (p '' {w : ι | w ≠ e j})))
        (subset_convexHull ℝ (p '' {w : ι | w ≠ e j}) ⟨e i, e.injective.ne hij_ne, rfl⟩)
        (subset_convexHull ℝ (p '' {w : ι | w ≠ e j}) ⟨e k, e.injective.ne hkj, rfl⟩)
        (div_nonneg hα.le hag_pos.le) (div_nonneg hγ_pos.le hag_pos.le)
        (by field_simp [hag_pos.ne'])
    have hR_lt1 : R < 1 := by dsimp [R]; rw [div_lt_one (by linarith)]; linarith
    exact not_eq_pos_combo_centroid hcard hp hR0 hS0 hRS
      (lt_trans hR_lt1 (by exact_mod_cast (by omega : 1 < Fintype.card ι))) hy_mem hpoly_j

/-- **Topological frontier characterization**: for any finite planar configuration in strictly
convex position on at least $3$ vertices, $(u, v)$ is a convex-hull boundary edge if and only if
$u \ne v$ and the closed segment $[p(u), p(v)]$ lies in the frontier of
$\mathrm{conv}(\mathrm{range}(p))$. -/
theorem isConvexHullBoundaryEdge_iff_segment_subset_frontier {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v})) (u v : ι) :
    IsConvexHullBoundaryEdge p u v ↔
      u ≠ v ∧ segment ℝ (p u) (p v) ⊆ frontier (convexHull ℝ (Set.range p)) := by
  obtain ⟨e, hconv⟩ := exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition hcard hp
  let n : ℕ := Fintype.card ι
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨p ∘ e⟩
  have hrange : Set.range p = poly.vertexSet := by
    rw [Polygon.vertexSet_def]
    ext x
    simp only [Set.mem_range, Function.comp_apply, poly]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simp [hw]⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  have hhull : convexHull ℝ (Set.range p) = poly.hull ℝ := by
    rw [Polygon.hull_def, hrange]
  have hfront : frontier (convexHull ℝ (Set.range p)) = poly.boundary ℝ := by
    rw [hhull]; exact hconv.frontier_hull_eq_boundary
  have hint : interior (convexHull ℝ (Set.range p)) =
      ⋂ i : Fin n, poly.openEdgeHalfPlane stdPlaneOrientation i := by
    rw [hhull]; exact hconv.interior_hull_eq_iInter_openEdgeHalfPlane
  let a : Fin n := e.symm u
  let b : Fin n := e.symm v
  have ha : p u = poly a := by simp [poly, a]
  have hb : p v = poly b := by simp [poly, b]
  have hbdy_equiv : IsConvexHullBoundaryEdge p u v ↔
      b = finRotate n a ∨ a = finRotate n b := by
    have hcomp := isConvexHullBoundaryEdge_comp_equiv_iff e p a b
    simp only [a, b, e.apply_symm_apply] at hcomp
    rw [← hcomp]
    exact isConvexHullBoundaryEdge_iff_finRotate hconv a b
  rw [hbdy_equiv, hfront]
  constructor
  · rintro (hab_eq | hba_eq)
    · have : NeZero n := ⟨by omega⟩
      have hne : a ≠ b := by
        intro hab'
        exact TauCeti.add_one_ne_self (by omega) a (by
          simpa [finRotate_apply] using hab'.trans hab_eq)
      refine ⟨fun huv ↦ hne (by simp [a, b, huv]), ?_⟩
      rw [ha, hb, hab_eq, ← affineSegment_eq_segment]
      rw [← Polygon.edgeSet]
      exact Set.subset_iUnion (poly.edgeSet ℝ) a
    · have : NeZero n := ⟨by omega⟩
      have hne : b ≠ a := by
        intro hba'
        exact TauCeti.add_one_ne_self (by omega) b (by
          simpa [finRotate_apply] using hba'.trans hba_eq)
      refine ⟨fun huv ↦ hne (by simp [a, b, huv]), ?_⟩
      rw [ha, hb, hba_eq, segment_symm, ← affineSegment_eq_segment]
      rw [← Polygon.edgeSet]
      exact Set.subset_iUnion (poly.edgeSet ℝ) b
  · rintro ⟨huv, hseg⟩
    by_contra hnot
    push Not at hnot
    have hab : a ≠ b := fun h ↦
      huv (by rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]; simp [a, b, h])
    let m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ (poly a) (poly b)
    have hm_seg : m ∈ segment ℝ (p u) (p v) := by
      rw [ha, hb]; exact midpoint_mem_segment (poly a) (poly b)
    have hm_front : m ∈ frontier (convexHull ℝ (Set.range p)) := hfront ▸ hseg hm_seg
    have hm_not_int : m ∉ interior (convexHull ℝ (Set.range p)) := hm_front.2
    have hm_int : m ∈ interior (convexHull ℝ (Set.range p)) := by
      rw [hint, Set.mem_iInter]
      intro i
      rw [Polygon.mem_openEdgeHalfPlane_iff]
      simp only [vsub_eq_sub] at *
      have ha_closed : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec i) (poly a - poly i) :=
        Polygon.mem_closedEdgeHalfPlane_iff.mp
          (hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i a)
      have hb_closed : 0 ≤ stdPlaneOrientation.areaForm (poly.edgeVec i) (poly b - poly i) :=
        Polygon.mem_closedEdgeHalfPlane_iff.mp
          (hconv.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i b)
      have hlin_mid : stdPlaneOrientation.areaForm (poly.edgeVec i) (m - poly i) =
          (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (poly.edgeVec i) (poly a - poly i) +
            (1 / 2 : ℝ) * stdPlaneOrientation.areaForm (poly.edgeVec i) (poly b - poly i) := by
        have hm_vec : m - poly i = (1 / 2 : ℝ) • (poly a - poly i) +
            (1 / 2 : ℝ) • (poly b - poly i) := by
          simp only [m, midpoint_eq_smul_add, invOf_eq_inv, one_div]
          ext r; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
        rw [hm_vec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hlin_mid]
      by_cases ha_open : a ≠ i ∧ a ≠ finRotate n i
      · have ha_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec i) (poly a - poly i) :=
          Polygon.mem_openEdgeHalfPlane_iff.mp
            (hconv.vertex_mem_openEdgeHalfPlane i a ha_open.1 ha_open.2)
        linarith
      · have hb_open : b ≠ i ∧ b ≠ finRotate n i := by
          push Not at ha_open
          by_cases hai : a = i
          · refine ⟨hai ▸ hab.symm, ?_⟩
            intro hbr
            exact hnot.1 (by rw [hai, hbr])
          · have har : a = finRotate n i := ha_open hai
            refine ⟨fun hbi ↦ hnot.2 (by rw [har, hbi]), fun hbr ↦ hab (har.trans hbr.symm)⟩
        have hb_pos : 0 < stdPlaneOrientation.areaForm (poly.edgeVec i) (poly b - poly i) :=
          Polygon.mem_openEdgeHalfPlane_iff.mp
            (hconv.vertex_mem_openEdgeHalfPlane i b hb_open.1 hb_open.2)
        linarith
    exact hm_not_int hm_int

/-- Any finite configuration in $\mathbb{R}^2$ on at least $3$ vertices in strictly convex
position affinely spans $\mathbb{R}^2$. -/
theorem affineSpan_range_eq_top_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v})) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  obtain ⟨e, hconv⟩ := exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition hcard hp
  have hrange : Set.range p = Set.range (fun i ↦ (⟨p ∘ e⟩ : Polygon _ _).vertices i) := by
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simp [hw]⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  rw [hrange]
  exact affineSpan_range_eq_top_of_isStrictlyPosConvex hconv

/-- **Connelly's theorem for convex polygons (unordered strictly convex position form)**:
for any finite graph $G$ on $|\iota| \ge 4$ vertices and configuration
$p \colon \iota \to \mathbb{R}^2$ in strictly convex position, if $\omega$ is an equilibrium
stress of $(G, p)$ strictly positive on every convex-hull boundary edge and non-positive on every
non-boundary edge of $G$, then $\Omega(\omega) \succeq 0$ and
$\mathrm{rank}(\Omega(\omega)) = |\iota| - 3$. -/
theorem posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 4 ≤ Fintype.card ι) (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank = Fintype.card ι - 3 := by
  obtain ⟨e, hconv⟩ := exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition (by omega) hp
  let n : ℕ := Fintype.card ι
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e G
  let ω' : Fin n → Fin n → ℝ := fun a b ↦ ω (e a) (e b)
  have hω' : IsEquilibriumStress G' (fun i ↦ p (e i)) ω' := by
    refine ⟨⟨fun i j ↦ hω.1.symm (e i) (e j), fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
    · exact hω.1.eq_zero_of_not_adj (by simpa [G'] using hnot)
    · calc ∑ j : Fin n, ω' i j • (p (e i) - p (e j))
          = ∑ w : ι, ω (e i) w • (p (e i) - p w) :=
            e.sum_comp (fun w ↦ ω (e i) w • (p (e i) - p w))
        _ = 0 := hω.2 (e i)
  have hbdy' : ∀ i : Fin n, 0 < ω' i (finRotate n i) := fun i ↦ by
    apply hbdy
    rw [← isConvexHullBoundaryEdge_comp_equiv_iff e p i (finRotate n i)]
    exact (isConvexHullBoundaryEdge_iff_finRotate hconv i (finRotate n i)).mpr (Or.inl rfl)
  have hint' : ∀ i j : Fin n, G'.Adj i j → j ≠ finRotate n i → finRotate n j ≠ i →
      ω' i j ≤ 0 := fun i j hadj hji hij ↦ by
    apply hint (by simpa [G'] using hadj)
    rw [← isConvexHullBoundaryEdge_comp_equiv_iff e p i j,
      isConvexHullBoundaryEdge_iff_finRotate hconv i j]
    exact not_or.mpr ⟨hji, hij.symm⟩
  have hres := posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos hcard hconv hω'
    hbdy' hint'
  have hsub_eq : stressMatrix ω' = (stressMatrix ω).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [stressMatrix_def, Matrix.of_apply, Matrix.submatrix_apply, ↓reduceIte, ω']
      refine Finset.sum_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun h ↦ (Finset.mem_erase.mp hw).1 (by rw [← e.apply_symm_apply w, h]),
          by simp⟩) (fun _ _ ↦ rfl)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact e.injective.ne hk
    · have hij' : e i ≠ e j := e.injective.ne hij
      simp [stressMatrix_def, Matrix.of_apply, Matrix.submatrix_apply, hij, hij', ω']
  rw [hsub_eq, Matrix.posSemidef_submatrix_equiv, Matrix.rank_submatrix] at hres
  exact hres

/-- Any planar framework $(G, p)$ on $|\iota| \ge 4$ vertices in strictly convex position
admitting an equilibrium stress $\omega$ strictly positive on every convex-hull boundary edge
automatically has rigid edge directions (`HasRigidEdgeDirections G p`). -/
theorem hasRigidEdgeDirections_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    (hcard : 4 ≤ Fintype.card ι) (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v) :
    HasRigidEdgeDirections G p := by
  classical
  obtain ⟨e, hconv⟩ := exists_equiv_isStrictlyPosConvex_of_strictlyConvexPosition (by omega) hp
  let n : ℕ := Fintype.card ι
  have : NeZero n := ⟨by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := finRotate n i₀
  let i₂ : Fin n := (finRotate n).symm i₀
  have hi₁_val : i₁ = ⟨1, by omega⟩ := by
    ext; exact Fin.coe_finRotate_of_add_one_lt (by simp [i₀]; omega)
  have hi₁_val' : i₁.val = 1 := congrArg Fin.val hi₁_val
  have hi₂_rot : finRotate n i₂ = i₀ := (finRotate n).apply_symm_apply i₀
  have hrot_last : finRotate n ⟨n - 1, by omega⟩ = i₀ := by
    have h1_mod : ((1 : Fin n) : ℕ) = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    ext
    dsimp [i₀]
    rw [finRotate_apply, Fin.val_add, h1_mod, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hi₂_val : i₂ = ⟨n - 1, by omega⟩ := (finRotate n).injective (hi₂_rot.trans hrot_last.symm)
  have hi₂_val' : i₂.val = n - 1 := congrArg Fin.val hi₂_val
  let u : ι := e i₀
  let v₁ : ι := e i₁
  let v₂ : ι := e i₂
  have hu_v₁_bdy : IsConvexHullBoundaryEdge p u v₁ := by
    rw [← isConvexHullBoundaryEdge_comp_equiv_iff e p i₀ i₁,
      isConvexHullBoundaryEdge_iff_finRotate hconv]
    exact Or.inl rfl
  have hu_v₂_bdy : IsConvexHullBoundaryEdge p u v₂ := by
    rw [← isConvexHullBoundaryEdge_comp_equiv_iff e p i₀ i₂,
      isConvexHullBoundaryEdge_iff_finRotate hconv]
    exact Or.inr hi₂_rot.symm
  have hω_v₁_pos : 0 < ω u v₁ := hbdy hu_v₁_bdy
  have hω_v₂_pos : 0 < ω u v₂ := hbdy hu_v₂_bdy
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := stdPlaneOrientation.areaForm (p v₂ - p v₁)
  have hℓ_u : 0 < ℓ (p u - p v₁) := by
    have h012 : i₀ < i₁ ∧ i₁ < i₂ := by
      change i₀.val < i₁.val ∧ i₁.val < i₂.val
      rw [hi₁_val', hi₂_val']
      simp [i₀]; omega
    have hpos := areaForm_sub_pos_of_lt hconv h012.1 h012.2
    change 0 < stdPlaneOrientation.areaForm (p (e i₁) - p (e i₀)) (p (e i₂) - p (e i₀)) at hpos
    have heq : stdPlaneOrientation.areaForm (p (e i₁) - p (e i₀)) (p (e i₂) - p (e i₀)) =
        ℓ (p u - p v₁) := by
      dsimp [ℓ, u, v₁, v₂]
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
      ring
    linarith
  have hℓ_v₁ : ℓ (p u - p v₁) > 0 := hℓ_u
  have hℓ_v₂ : ℓ (p u - p v₂) = ℓ (p u - p v₁) := by
    have hsub : p u - p v₂ = (p u - p v₁) - (p v₂ - p v₁) := by abel
    rw [hsub, map_sub, show ℓ (p v₂ - p v₁) = 0 from stdPlaneOrientation.areaForm_apply_self _,
      sub_zero]
  have hsum_ℓ : ∑ w : ι, ω u w * ℓ (p u - p w) = 0 := by
    have h0 := congrArg ℓ (hω.2 u)
    rw [map_sum, map_zero] at h0
    simpa [smul_eq_mul] using h0
  obtain ⟨v₃, hv₃_ne, hv₃_adj⟩ :
      ∃ v₃ : ι, (v₃ ≠ u ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂) ∧ G.Adj u v₃ := by
    by_contra! hall
    have hzero_rest : ∀ w : ι, w ≠ u → w ≠ v₁ → w ≠ v₂ → ω u w * ℓ (p u - p w) = 0 := by
      intro w hwu hwv₁ hwv₂
      rw [hω.1.eq_zero_of_not_adj (hall w ⟨hwu, hwv₁, hwv₂⟩), zero_mul]
    have hv12 : v₁ ≠ v₂ := by
      intro heq
      have hval := congrArg Fin.val (e.injective heq)
      rw [hi₁_val', hi₂_val'] at hval
      omega
    have huv₁ : v₁ ≠ u := by
      intro heq
      have hval := congrArg Fin.val (e.injective heq)
      rw [hi₁_val'] at hval; simp [i₀] at hval
    have huv₂ : v₂ ≠ u := by
      intro heq
      have hval := congrArg Fin.val (e.injective heq)
      rw [hi₂_val'] at hval; simp [i₀] at hval; omega
    have hsum_split : ∑ w : ι, ω u w * ℓ (p u - p w) =
        ω u v₁ * ℓ (p u - p v₁) + ω u v₂ * ℓ (p u - p v₂) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      rw [sub_self, map_zero, mul_zero, zero_add]
      rw [← Finset.add_sum_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨huv₁, Finset.mem_univ v₁⟩)]
      rw [← Finset.add_sum_erase ((Finset.univ.erase u).erase v₁) _
        (Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_erase.mpr ⟨huv₂, Finset.mem_univ v₂⟩⟩)]
      have hrem : ∑ w ∈ ((Finset.univ.erase u).erase v₁).erase v₂,
          ω u w * ℓ (p u - p w) = 0 := Finset.sum_eq_zero fun w hw ↦ by
        simp only [Finset.mem_erase] at hw
        exact hzero_rest w hw.2.2.1 hw.2.1 hw.1
      rw [hrem, add_zero]
    rw [hsum_split, hℓ_v₂] at hsum_ℓ
    linarith [mul_pos hω_v₁_pos hℓ_v₁, mul_pos hω_v₂_pos hℓ_v₁]
  have huv₁_adj : G.Adj u v₁ := by
    by_contra hnot; linarith [hω.1.eq_zero_of_not_adj hnot]
  have huv₂_adj : G.Adj u v₂ := by
    by_contra hnot; linarith [hω.1.eq_zero_of_not_adj hnot]
  refine hasRigidEdgeDirections_of_eq_zero fun S hS hadj ↦ ?_
  let e₁ : EuclideanSpace ℝ (Fin 2) := p v₁ - p u
  let e₂ : EuclideanSpace ℝ (Fin 2) := p v₂ - p u
  let e₃ : EuclideanSpace ℝ (Fin 2) := p v₃ - p u
  have he₁_quad : ⟪e₁, S e₁⟫_ℝ = 0 := by
    have hs : e₁ = -(p u - p v₁) := by dsimp [e₁]; abel
    rw [hs, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact hadj huv₁_adj
  have he₂_quad : ⟪e₂, S e₂⟫_ℝ = 0 := by
    have hs : e₂ = -(p u - p v₂) := by dsimp [e₂]; abel
    rw [hs, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact hadj huv₂_adj
  have he₃_quad : ⟪e₃, S e₃⟫_ℝ = 0 := by
    have hs : e₃ = -(p u - p v₃) := by dsimp [e₃]; abel
    rw [hs, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact hadj hv₃_adj
  have huv₁_ne : u ≠ v₁ := by
    intro h; have hval := congrArg Fin.val (e.injective h)
    rw [hi₁_val'] at hval; simp [i₀] at hval
  have huv₂_ne : u ≠ v₂ := by
    intro h; have hval := congrArg Fin.val (e.injective h)
    rw [hi₂_val'] at hval; simp [i₀] at hval; omega
  have hv₁₂_ne : v₁ ≠ v₂ := by
    intro h; have hval := congrArg Fin.val (e.injective h)
    rw [hi₁_val', hi₂_val'] at hval; omega
  have h12_ne : stdPlaneOrientation.areaForm e₁ e₂ ≠ 0 :=
    areaForm_ne_zero_of_strictlyConvexPosition hp huv₁_ne huv₂_ne hv₁₂_ne
  have h23_ne : stdPlaneOrientation.areaForm e₂ e₃ ≠ 0 :=
    areaForm_ne_zero_of_strictlyConvexPosition hp huv₂_ne hv₃_ne.1.symm hv₃_ne.2.2.symm
  have h31_ne : stdPlaneOrientation.areaForm e₃ e₁ ≠ 0 :=
    areaForm_ne_zero_of_strictlyConvexPosition hp hv₃_ne.1.symm huv₁_ne hv₃_ne.2.1
  let d12 : ℝ := stdPlaneOrientation.areaForm e₁ e₂
  let a : ℝ := -stdPlaneOrientation.areaForm e₂ e₃ / d12
  let b : ℝ := -stdPlaneOrientation.areaForm e₃ e₁ / d12
  have ha_ne : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr h23_ne) h12_ne
  have hb_ne : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr h31_ne) h12_ne
  have he₃_eq : e₃ = a • e₁ + b • e₂ := by
    have hc := cramer_areaForm_three e₁ e₂ e₃
    ext r
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v r) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hr ⊢
    dsimp [a, b, d12]
    field_simp [h12_ne]
    linarith
  have h12_sym : ⟪e₂, S e₁⟫_ℝ = ⟪e₁, S e₂⟫_ℝ := by
    rw [← hS e₂ e₁, real_inner_comm]
  have h12_inner : ⟪e₁, S e₂⟫_ℝ = 0 := by
    have h0 := he₃_quad
    rw [he₃_eq] at h0
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he₁_quad, he₂_quad, h12_sym, mul_zero, add_zero, zero_add] at h0
    have hmul : 2 * a * b * ⟪e₁, S e₂⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ha_ne) hb_ne)
  have hxy_zero : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪x, S y⟫_ℝ = 0 := by
    have hbasis_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
        z = (-stdPlaneOrientation.areaForm e₂ z / d12) • e₁ +
          (-stdPlaneOrientation.areaForm z e₁ / d12) • e₂ := fun z ↦ by
      have hc := cramer_areaForm_three e₁ e₂ z
      ext r
      have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v r) hc
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hr ⊢
      dsimp [d12]
      field_simp [h12_ne]
      linarith
    intro x y
    rw [hbasis_eq x, hbasis_eq y]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he₁_quad, he₂_quad, h12_sym, h12_inner, mul_zero, add_zero]
  ext1 y
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.mp (hxy_zero (S y) y)

/-- **Universal rigidity of stressed strictly convex polygons**: any planar framework $(G, p)$
on $|\iota| \ge 4$ vertices in strictly convex position admitting an equilibrium stress $\omega$
strictly positive on convex-hull boundary edges and non-positive on non-boundary edges of $G$ is
universally rigid. -/
theorem isUniversallyRigid_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    (hcard : 4 ≤ Fintype.card ι) (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    IsUniversallyRigid G p := by
  classical
  obtain ⟨hpsd, hrank⟩ :=
    posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition hcard G hp hω hbdy hint
  exact isUniversallyRigid_of_posSemidef_stressMatrix
    (affineSpan_range_eq_top_of_strictlyConvexPosition (by omega) hp) hω hpsd hrank
    (hasRigidEdgeDirections_of_strictlyConvexPosition hcard G hp hω hbdy)

/-- **Global rigidity in any Euclidean space $W$**: under the hypotheses of Connelly's convex
polygon theorem, $(G, p)$ is globally rigid in every real inner product space $W$. -/
theorem isGloballyRigidIn_of_strictlyConvexPosition (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]
    (hcard : 4 ≤ Fintype.card ι) (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    IsGloballyRigidIn W G p := by
  classical
  obtain ⟨hpsd, hrank⟩ :=
    posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition hcard G hp hω hbdy hint
  exact isGloballyRigidIn_of_posSemidef_stressMatrix W
    (affineSpan_range_eq_top_of_strictlyConvexPosition (by omega) hp) hω hpsd hrank
    (hasRigidEdgeDirections_of_strictlyConvexPosition hcard G hp hω hbdy)

/-- **Planar global rigidity**: under the hypotheses of Connelly's convex polygon theorem,
$(G, p)$ is globally rigid in $\mathbb{R}^2$. -/
theorem isGloballyRigid_of_strictlyConvexPosition {ι : Type*} [Fintype ι]
    (hcard : 4 ≤ Fintype.card ι) (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ v : ι, p v ∉ convexHull ℝ (p '' {w : ι | w ≠ v}))
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hbdy : ∀ ⦃u v : ι⦄, IsConvexHullBoundaryEdge p u v → 0 < ω u v)
    (hint : ∀ ⦃u v : ι⦄, G.Adj u v → ¬ IsConvexHullBoundaryEdge p u v → ω u v ≤ 0) :
    IsGloballyRigid G p :=
  isGloballyRigidIn_of_strictlyConvexPosition (EuclideanSpace ℝ (Fin 2)) hcard G hp hω hbdy hint

end BoundaryAndUnordered

/-! ### Section 6: Concrete Pentagon Witnesses and Boundary-Sign Sharpness -/

section ConcreteWitnesses

/-- Asymmetric strictly convex pentagon in $\mathbb{R}^2$ with integer vertices
$(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)$. -/
def convexPentagonConfig : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[2, 0], !₂[3, 2], !₂[1, 3], !₂[-1, 2]]

private lemma convexPentagonConfig_zero : convexPentagonConfig 0 = !₂[0, 0] := rfl

private lemma convexPentagonConfig_one : convexPentagonConfig 1 = !₂[2, 0] := rfl

private lemma convexPentagonConfig_two : convexPentagonConfig 2 = !₂[3, 2] := rfl

private lemma convexPentagonConfig_three : convexPentagonConfig 3 = !₂[1, 3] := rfl

private lemma convexPentagonConfig_four : convexPentagonConfig 4 = !₂[-1, 2] := rfl

/-- Proper non-complete $5$-vertex graph ($K_5$ minus the diagonal $\{2, 4\}$). -/
def convexPentagonMissingChordGraph : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(2, 4)}

/-- Adjacency characterization of `EuclideanGeometry.convexPentagonMissingChordGraph`. -/
@[simp, grind =] theorem convexPentagonMissingChordGraph_adj {u v : Fin 5} :
    convexPentagonMissingChordGraph.Adj u v ↔
      u ≠ v ∧ ¬ ((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)) := by
  simp [convexPentagonMissingChordGraph, SimpleGraph.deleteEdges_adj]

/-- Explicit integer equilibrium stress on `(convexPentagonMissingChordGraph, convexPentagonConfig)`
obtained as the sum of $K_4$ stresses on $(0, 1, 2, 3)$ and $(0, 1, 3, 4)$, with boundary entries
$(70, 42, 24, 24, 42) > 0$, chord entries $(-30, -8, -8, -30) < 0$, and $0$ on the omitted
diagonal $\{2, 4\}$. -/
def convexPentagonStress : Fin 5 → Fin 5 → ℝ :=
  ![![0, 70, -30, -8, 42],
    ![70, 0, 42, -8, -30],
    ![-30, 42, 0, 24, 0],
    ![-8, -8, 24, 0, 24],
    ![42, -30, 0, 24, 0]]

/-- `convexPentagonConfig` forms a strictly positively convex $5$-gon in $\mathbb{R}^2$. -/
theorem isStrictlyPosConvex_convexPentagon :
    Polygon.IsStrictlyPosConvex stdPlaneOrientation ⟨convexPentagonConfig⟩ := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    simp_all [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, finRotate_apply,
      convexPentagonConfig_zero, convexPentagonConfig_one, convexPentagonConfig_two,
      convexPentagonConfig_three, convexPentagonConfig_four, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    norm_num

/-- Every vertex of `convexPentagonConfig` is extreme in the convex hull of the remaining four. -/
theorem strictlyConvexPosition_convexPentagon (v : Fin 5) :
    convexPentagonConfig v ∉
      convexHull ℝ (convexPentagonConfig '' {w : Fin 5 | w ≠ v}) :=
  strictlyConvexPosition_of_isStrictlyPosConvex isStrictlyPosConvex_convexPentagon v

/-- `convexPentagonStress` is an equilibrium stress of
`(convexPentagonMissingChordGraph, convexPentagonConfig)`. -/
theorem isEquilibriumStress_convexPentagonStress :
    IsEquilibriumStress convexPentagonMissingChordGraph convexPentagonConfig
      convexPentagonStress := by
  refine ⟨⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [convexPentagonStress]
  · simp only [convexPentagonMissingChordGraph_adj, not_and, not_or] at hnot
    fin_cases i <;> fin_cases j <;>
      simp_all [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, convexPentagonStress]
  · ext r
    fin_cases i <;> fin_cases r <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, convexPentagonStress, Fin.sum_univ_five,
        convexPentagonConfig_zero, convexPentagonConfig_one, convexPentagonConfig_two,
        convexPentagonConfig_three, convexPentagonConfig_four, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num

/-- On `(convexPentagonMissingChordGraph, convexPentagonConfig)`, `convexPentagonStress` has
positive-semidefinite stress matrix of maximal rank $5 - 3 = 2$. -/
theorem posSemidef_and_rank_stressMatrix_convexPentagonStress :
    (stressMatrix convexPentagonStress).PosSemidef ∧
      (stressMatrix convexPentagonStress).rank = 2 :=
  posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos (by decide : 4 ≤ 5)
    isStrictlyPosConvex_convexPentagon isEquilibriumStress_convexPentagonStress
    (fun i ↦ by fin_cases i <;> simp [convexPentagonStress, finRotate_apply])
    (fun i j hadj hj hi ↦ by
      simp only [convexPentagonMissingChordGraph_adj] at hadj
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hadj.1 rfl).elim
        | (exfalso; apply hadj.2; decide)
        | exact (hj (by decide)).elim
        | exact (hi (by decide)).elim
        | (norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, convexPentagonStress]))

/-- `(convexPentagonMissingChordGraph, convexPentagonConfig)` is universally rigid via
Connelly's convex-polygon theorem. -/
theorem isUniversallyRigid_convexPentagon :
    IsUniversallyRigid convexPentagonMissingChordGraph convexPentagonConfig :=
  isUniversallyRigid_of_strictlyConvexPosition (by decide : 4 ≤ Fintype.card (Fin 5))
    convexPentagonMissingChordGraph strictlyConvexPosition_convexPentagon
    isEquilibriumStress_convexPentagonStress
    (fun u v hbdy ↦ by
      have hadj := (isConvexHullBoundaryEdge_iff_finRotate
        isStrictlyPosConvex_convexPentagon u v).mp hbdy
      fin_cases u <;> fin_cases v <;>
        first
        | (exfalso; rcases hadj with h | h <;> revert h <;> decide)
        | simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, convexPentagonStress])
    (fun u v _ hnbdy ↦ by
      have hnot := (isConvexHullBoundaryEdge_iff_finRotate
        isStrictlyPosConvex_convexPentagon u v).not.mp hnbdy
      fin_cases u <;> fin_cases v <;>
        first
        | (exfalso; apply hnot; decide)
        | (norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, convexPentagonStress]))

/-- `(convexPentagonMissingChordGraph, convexPentagonConfig)` is globally rigid in
$\mathbb{R}^2$. -/
theorem isGloballyRigid_convexPentagon :
    IsGloballyRigid convexPentagonMissingChordGraph convexPentagonConfig :=
  isUniversallyRigid_convexPentagon.isGloballyRigid

/-- Reversing the sign of `convexPentagonStress` (`ω < 0` on boundary edges, `ω ≥ 0` on chords)
destroys positive semidefiniteness ($\Omega(-\omega)_{0, 0} = -74 < 0$). -/
theorem not_posSemidef_stressMatrix_neg_convexPentagonStress :
    ¬ (stressMatrix (-convexPentagonStress)).PosSemidef := by
  intro hpsd
  have h00 : 0 ≤ stressMatrix (-convexPentagonStress) 0 0 := hpsd.diag_nonneg
  rw [stressMatrix_neg, Matrix.neg_apply, stressMatrix_apply_diag,
    Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_five] at h00
  simp only [convexPentagonStress, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at h00
  norm_num at h00

/-- Non-cyclically ordered pentagon witness (`convexPentagonConfig ∘ Equiv.swap 1 3`): the
unordered theorem `posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition` directly certifies
$\Omega \succeq 0$ and $\mathrm{rank}(\Omega) = 2$ without prior cyclic indexing. -/
theorem posSemidef_and_rank_stressMatrix_shuffledConvexPentagon :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 3
    let Gσ : SimpleGraph (Fin 5) := SimpleGraph.comap σ convexPentagonMissingChordGraph
    let ωσ : Fin 5 → Fin 5 → ℝ := fun i j ↦ convexPentagonStress (σ i) (σ j)
    IsEquilibriumStress Gσ (convexPentagonConfig ∘ σ) ωσ ∧
      (stressMatrix ωσ).PosSemidef ∧ (stressMatrix ωσ).rank = 2 := by
  intro σ Gσ ωσ
  have hpσ : ∀ v : Fin 5, (convexPentagonConfig ∘ σ) v ∉
      convexHull ℝ ((convexPentagonConfig ∘ σ) '' {w : Fin 5 | w ≠ v}) := fun v ↦ by
    have heq : (convexPentagonConfig ∘ σ) '' {w : Fin 5 | w ≠ v} =
        convexPentagonConfig '' {w : Fin 5 | w ≠ σ v} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨σ w, σ.injective.ne hw, h⟩,
        fun ⟨w, hw, h⟩ ↦ ⟨σ.symm w, fun h' ↦ hw (by simp [← h']), by simp [h]⟩⟩
    rw [Function.comp_apply, heq]
    exact strictlyConvexPosition_convexPentagon (σ v)
  have hωσ : IsEquilibriumStress Gσ (convexPentagonConfig ∘ σ) ωσ := by
    refine ⟨⟨fun i j ↦ isEquilibriumStress_convexPentagonStress.1.symm (σ i) (σ j),
      fun i j hnot ↦ isEquilibriumStress_convexPentagonStress.1.eq_zero_of_not_adj
        (by simpa [Gσ] using hnot)⟩, fun i ↦ ?_⟩
    calc ∑ j : Fin 5, ωσ i j • ((convexPentagonConfig ∘ σ) i - (convexPentagonConfig ∘ σ) j)
        = ∑ k : Fin 5, convexPentagonStress (σ i) k •
            (convexPentagonConfig (σ i) - convexPentagonConfig k) :=
          Equiv.sum_comp σ (fun k ↦ convexPentagonStress (σ i) k •
            (convexPentagonConfig (σ i) - convexPentagonConfig k))
      _ = 0 := isEquilibriumStress_convexPentagonStress.2 (σ i)
  refine ⟨hωσ, posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition
    (by decide : 4 ≤ Fintype.card (Fin 5)) Gσ hpσ hωσ (fun u v hbdy ↦ ?_)
    (fun u v _ hnbdy ↦ ?_)⟩
  · rw [isConvexHullBoundaryEdge_comp_equiv_iff,
      isConvexHullBoundaryEdge_iff_finRotate isStrictlyPosConvex_convexPentagon] at hbdy
    dsimp [ωσ, σ]
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; rcases hbdy with h | h <;> revert h <;> decide)
      | simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Equiv.swap_apply_def,
          convexPentagonStress]
  · rw [isConvexHullBoundaryEdge_comp_equiv_iff,
      isConvexHullBoundaryEdge_iff_finRotate isStrictlyPosConvex_convexPentagon] at hnbdy
    dsimp [ωσ, σ]
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; apply hnbdy; decide)
      | (norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Equiv.swap_apply_def,
          convexPentagonStress])

end ConcreteWitnesses

end EuclideanGeometry
