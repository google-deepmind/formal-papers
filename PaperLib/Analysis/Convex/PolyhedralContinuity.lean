/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.FourierMotzkin
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Polyhedral Projection, Polytope Representation, and Continuity of Convex Functions

This module develops three foundational structural and analytic results for convex polyhedra
(`TauCeti.IsConvexPolyhedron`) under standard Lean axioms:

1. **Finiteness of extreme points and compact Minkowski–Weyl representation**: every convex
   polyhedron in a real normed space has finitely many extreme points, since the active-constraint
   map injects the extreme points into the finite power set of the defining inequalities. Combining
   this finiteness with Krein–Milman (`closure_convexHull_extremePoints`) and compactness of convex
   hulls of finite sets (`Set.Finite.isCompact_convexHull`) shows that every compact convex
   polyhedron equals the convex hull of its finite set of extreme points.
2. **Coordinate projection along arbitrary finite-dimensional fibers**: building on
   `Convex.isConvexPolyhedron_fst_image_pi` (`PaperLib.Geometry.Convex.FourierMotzkin`),
   projecting a convex polyhedron in `E × F` onto `E` (for any finite-dimensional real normed
   space `F`) preserves `TauCeti.IsConvexPolyhedron`.
3. **Gale–Klee–Rockafellar theorem**: on the convex hull of any finite set `V` in a real normed
   space, every real-valued convex function admits a one-sided Lipschitz upper bound at each point
   `x₀ ∈ convexHull ℝ V`. Intersecting an arbitrary convex polyhedron in a finite-dimensional real
   normed space with a local coordinate box around `x₀` reduces locally to a polytope, proving that
   every real-valued convex function on a finite-dimensional convex polyhedron is upper
   semicontinuous, and hence continuous whenever it is lower semicontinuous.

Finally, non-vacuity and sharpness witnesses verify polyhedral continuity on the unit square in
`EuclideanSpace ℝ (Fin 2)` and construct a compact convex closed disk in
`EuclideanSpace ℝ (Fin 2)` carrying a convex lower semicontinuous function that fails to be
continuous at a boundary point, showing that the polyhedrality hypothesis cannot be dropped.

## Main declarations

* `Convex.finite_extremePoints_of_isConvexPolyhedron`: a convex polyhedron in a real normed space
  has finitely many extreme points.
* `Convex.eq_convexHull_extremePoints_of_isConvexPolyhedron_isCompact`: every compact convex
  polyhedron equals the convex hull of its extreme points.
* `Convex.exists_finset_convexHull_of_isConvexPolyhedron_isCompact`: every compact convex
  polyhedron is the convex hull of a finite subset of itself.
* `Convex.isConvexPolyhedron_fst_image`: projecting `E × F` onto `E` along a finite-dimensional
  real normed space `F` preserves convex polyhedra.
* `Convex.exists_lipschitz_upper_bound_at_of_convexOn_finset_convexHull`: one-sided radial
  Lipschitz upper bound at any point of a finitely generated polytope for a convex function.
* `Convex.upperSemicontinuousOn_of_convexOn_isConvexPolyhedron`: Gale–Klee–Rockafellar upper
  semicontinuity of convex functions on convex polyhedra in finite-dimensional real normed spaces.
* `Convex.continuousOn_of_convexOn_lowerSemicontinuousOn_isConvexPolyhedron`: continuity of convex
  lower semicontinuous functions on convex polyhedra in finite-dimensional real normed spaces.
* `Convex.isConvexPolyhedron_unitSquare_fin_two`: non-vacuity witness on the unit square in
  `EuclideanSpace ℝ (Fin 2)`.
* `Convex.exists_convexOn_lowerSemicontinuousOn_not_continuousOn_closedBall_fin_two`: Gale–Klee–
  Rockafellar counterexample on a closed Euclidean disk in `EuclideanSpace ℝ (Fin 2)`.

## Formalization notes

None.

## References

* Robert D. McAllister, Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive
  Control: Closed-loop Guarantees and Scalable Algorithms*, arXiv:2309.12758 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped Topology

namespace Convex

/-! ### 1. Finite Extreme Points and Compact Polytope Representation -/

section PolytopeRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex polyhedron in a real normed space has finitely many extreme points, as the
active-constraint set injects the extreme points into the power set of the defining affine
inequalities. -/
theorem finite_extremePoints_of_isConvexPolyhedron {s : Set E}
    (hs : TauCeti.IsConvexPolyhedron s) : (s.extremePoints ℝ).Finite := by
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hs
  let f : Fin n → Module.Dual ℝ E := fun i ↦ -((g i).contLinear : E →ₗ[ℝ] ℝ)
  let c : Fin n → ℝ := fun i ↦ g i 0
  have hpoly : {x : E | ∀ i, g i x ≤ 0} = TauCeti.polyhedron f c := by
    ext x
    simp only [mem_ofPred_eq, TauCeti.mem_polyhedron, f, c]
    refine forall_congr' fun i ↦ ?_
    have hvsub : (g i).contLinear (x - 0) = g i x - g i 0 := (g i).contLinear_apply_vsub x 0
    simp only [sub_zero] at hvsub
    change g i x ≤ 0 ↔ g i 0 ≤ -((g i).contLinear x)
    rw [hvsub]
    constructor <;> intro h <;> linarith
  rw [hpoly]
  refine Set.Finite.of_injOn (f := TauCeti.activeSet f c) (t := univ) (mapsTo_univ _ _) ?_
    (Set.toFinite univ)
  intro x hx y hy hact
  have hx_ext := (TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2
  refine sub_eq_zero.mp (hx_ext (x - y) fun j hj ↦ ?_)
  have hjx : f j x = c j := TauCeti.mem_activeSet.mp hj
  have hjy : f j y = c j := TauCeti.mem_activeSet.mp (hact ▸ hj)
  rw [map_sub, hjx, hjy, sub_self]

/-- Every compact convex polyhedron in a real normed space equals the convex hull of its extreme
points. -/
theorem eq_convexHull_extremePoints_of_isConvexPolyhedron_isCompact {s : Set E}
    (hs : TauCeti.IsConvexPolyhedron s) (hc : IsCompact s) :
    s = convexHull ℝ (s.extremePoints ℝ) := by
  have hfin : (s.extremePoints ℝ).Finite := finite_extremePoints_of_isConvexPolyhedron hs
  have hclosed : IsClosed (convexHull ℝ (s.extremePoints ℝ)) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  have hkm : closure (convexHull ℝ (s.extremePoints ℝ)) = s :=
    closure_convexHull_extremePoints hc hs.convex
  rwa [hclosed.closure_eq, eq_comm] at hkm

/-- Every compact convex polyhedron in a real normed space is the convex hull of a finite subset
of itself. -/
theorem exists_finset_convexHull_of_isConvexPolyhedron_isCompact {s : Set E}
    (hs : TauCeti.IsConvexPolyhedron s) (hc : IsCompact s) :
    ∃ V : Finset E, (V : Set E) ⊆ s ∧ s = convexHull ℝ (V : Set E) := by
  have hfin : (s.extremePoints ℝ).Finite := finite_extremePoints_of_isConvexPolyhedron hs
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    exact extremePoints_subset
  · rw [hfin.coe_toFinset]
    exact eq_convexHull_extremePoints_of_isConvexPolyhedron_isCompact hs hc

end PolytopeRepresentation

/-! ### 2. Coordinate Projections along Finite-Dimensional Fibers -/

section FourierMotzkin

/-- Projecting a convex polyhedron in `E × F` onto `E` along a finite-dimensional real normed
space `F` yields a convex polyhedron in `E`. -/
theorem isConvexPolyhedron_fst_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set (E × F)} (hs : TauCeti.IsConvexPolyhedron s) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' s) := by
  let d := Module.finrank ℝ F
  let e : F ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let Ψ : E × (Fin d → ℝ) →ᴬ[ℝ] E × F :=
    (ContinuousAffineMap.id ℝ E).prodMap (e.symm : (Fin d → ℝ) →L[ℝ] F).toContinuousAffineMap
  have himg : Prod.fst '' (Ψ ⁻¹' s) = Prod.fst '' s := by
    ext x
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage, Ψ,
      ContinuousAffineMap.prodMap_apply, ContinuousAffineMap.coe_id, id_eq,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e.symm u, hu⟩, fun ⟨y, hy⟩ ↦ ⟨e y, by simpa using hy⟩⟩
  rw [← himg]
  exact isConvexPolyhedron_fst_image_pi (hs.preimage Ψ)

end FourierMotzkin

/-! ### 3. Gale–Klee–Rockafellar Continuity of Convex Functions on Convex Polyhedra -/

section GaleKleeRockafellar

private lemma mem_convexHull_finset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) (x : E) :
    x ∈ convexHull ℝ (S : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ S, 0 ≤ w v) ∧ ∑ v ∈ S, w v = 1 ∧ ∑ v ∈ S, w v • v = x := by
  rw [Finset.convexHull_eq]
  simp only [mem_ofPred_eq]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun hsum ↦ ?_
  rw [Finset.centerMass_eq_of_sum_1 S id hsum]
  simp

private lemma exists_star_facet_of_mem_convexHull_insert {E : Type*} [AddCommGroup E]
    [Module ℝ E] (x₀ : E) :
    ∀ (n : ℕ) (S : Finset E), S.card = n → ∀ {y : E},
      y ∈ convexHull ℝ (insert x₀ (S : Set E)) →
      ∃ T ⊆ S, y ∈ convexHull ℝ (insert x₀ (T : Set E)) ∧ x₀ ∉ convexHull ℝ (T : Set E)
  | 0, S, hcard, y, hy => by
      rw [Finset.card_eq_zero.mp hcard] at hy ⊢
      refine ⟨∅, Finset.Subset.refl _, hy, ?_⟩
      simp
  | n + 1, S, hcard, y, hy => by
      classical
      by_cases hx₀_hull : x₀ ∈ convexHull ℝ (S : Set E)
      · by_cases hx₀_mem : x₀ ∈ S
        · let S' := S.erase x₀
          have hcard' : S'.card = n := by
            have h1 := Finset.card_erase_add_one hx₀_mem
            dsimp [S']
            omega
          have hins : insert x₀ (S' : Set E) = insert x₀ (S : Set E) := by
            rw [Finset.coe_erase, insert_sdiff_self_of_mem hx₀_mem,
              insert_eq_of_mem hx₀_mem]
          rw [← hins] at hy
          obtain ⟨T, hTS', hyT, hx₀T⟩ :=
            exists_star_facet_of_mem_convexHull_insert x₀ n S' hcard' hy
          exact ⟨T, hTS'.trans (Finset.erase_subset x₀ S), hyT, hx₀T⟩
        · obtain ⟨μ, hμ_nonneg, hμ_sum, hμ_comb⟩ :=
            (mem_convexHull_finset_iff S x₀).mp hx₀_hull
          have hy_ins : y ∈ convexHull ℝ ((insert x₀ S : Finset E) : Set E) := by
            rwa [Finset.coe_insert]
          obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ :=
            (mem_convexHull_finset_iff (insert x₀ S) y).mp hy_ins
          rw [Finset.sum_insert hx₀_mem] at hw_sum hw_comb
          have hw₀ : 0 ≤ w x₀ := hw_nonneg x₀ (Finset.mem_insert_self x₀ S)
          have hwS : ∀ v ∈ S, 0 ≤ w v := fun v hv ↦
            hw_nonneg v (Finset.mem_insert_of_mem hv)
          let α : E → ℝ := fun v ↦ w v + w x₀ * μ v
          have hα_nonneg : ∀ v ∈ S, 0 ≤ α v := fun v hv ↦
            add_nonneg (hwS v hv) (mul_nonneg hw₀ (hμ_nonneg v hv))
          have hα_sum : ∑ v ∈ S, α v = 1 := by
            calc
              ∑ v ∈ S, (w v + w x₀ * μ v)
                = (∑ v ∈ S, w v) + w x₀ * (∑ v ∈ S, μ v) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = (∑ v ∈ S, w v) + w x₀ * 1 := by rw [hμ_sum]
              _ = 1 := by linarith
          have hα_comb : ∑ v ∈ S, α v • v = y := by
            calc
              ∑ v ∈ S, (w v + w x₀ * μ v) • v
                = (∑ v ∈ S, w v • v) + w x₀ • (∑ v ∈ S, μ v • v) := by
                  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
              _ = (∑ v ∈ S, w v • v) + w x₀ • x₀ := by rw [hμ_comb]
              _ = y := by rw [add_comm, hw_comb]
          let Spos := S.filter (fun v ↦ 0 < μ v)
          have hSpos : Spos.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hzero : ∑ v ∈ S, μ v = 0 := by
              refine Finset.sum_eq_zero fun v hv ↦ ?_
              have hnot : ¬ (0 < μ v) := fun hpos ↦ by
                have : v ∈ Spos := Finset.mem_filter.mpr ⟨hv, hpos⟩
                rw [hemp] at this
                exact Finset.notMem_empty v this
              linarith [hμ_nonneg v hv]
            linarith
          obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
            Spos.exists_min_image (fun v ↦ α v / μ v) hSpos
          have hvStar_S : vStar ∈ S := (Finset.mem_filter.mp hvStar_mem).1
          have hμ_pos : 0 < μ vStar := (Finset.mem_filter.mp hvStar_mem).2
          let t : ℝ := α vStar / μ vStar
          have ht_nonneg : 0 ≤ t := div_nonneg (hα_nonneg vStar hvStar_S) hμ_pos.le
          have hcoeff_nonneg : ∀ v ∈ S, 0 ≤ α v - t * μ v := by
            intro v hv
            by_cases hpos : 0 < μ v
            · have hv_pos : v ∈ Spos := Finset.mem_filter.mpr ⟨hv, hpos⟩
              have hle : t ≤ α v / μ v := hvStar_min v hv_pos
              have hmul : t * μ v ≤ α v := (le_div_iff₀ hpos).mp hle
              linarith
            · have hzero : μ v = 0 := le_antisymm (not_lt.mp hpos) (hμ_nonneg v hv)
              rw [hzero, mul_zero, sub_zero]
              exact hα_nonneg v hv
          have hcoeff_vStar : α vStar - t * μ vStar = 0 := by
            dsimp [t]
            rw [div_mul_cancel₀ _ hμ_pos.ne', sub_self]
          let S' := S.erase vStar
          have hx₀_notMem_S' : x₀ ∉ S' := fun h ↦ hx₀_mem (Finset.mem_of_mem_erase h)
          let w' : E → ℝ := Function.update (fun v ↦ α v - t * μ v) x₀ t
          have hy_S' : y ∈ convexHull ℝ (insert x₀ (S' : Set E)) := by
            rw [← Finset.coe_insert, mem_convexHull_finset_iff]
            refine ⟨w', ?_, ?_, ?_⟩
            · intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · simpa [w'] using ht_nonneg
              · have hv_ne : v ≠ x₀ := fun h ↦ hx₀_notMem_S' (h ▸ hv')
                simp only [w', Function.update_of_ne hv_ne]
                exact hcoeff_nonneg v (Finset.mem_of_mem_erase hv')
            · rw [Finset.sum_insert hx₀_notMem_S']
              simp only [w', Function.update_self]
              have hsum_eq : ∑ v ∈ S', w' v = ∑ v ∈ S', (α v - t * μ v) := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hv_ne : v ≠ x₀ := fun h ↦ hx₀_notMem_S' (h ▸ hv)
                simp [w', Function.update_of_ne hv_ne]
              rw [hsum_eq, Finset.sum_erase_eq_sub hvStar_S, hcoeff_vStar, sub_zero,
                Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sum, hμ_sum]
              ring
            · rw [Finset.sum_insert hx₀_notMem_S']
              simp only [w', Function.update_self]
              have hcomb_eq : ∑ v ∈ S', w' v • v = ∑ v ∈ S', (α v - t * μ v) • v := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hv_ne : v ≠ x₀ := fun h ↦ hx₀_notMem_S' (h ▸ hv)
                simp [w', Function.update_of_ne hv_ne]
              rw [hcomb_eq]
              have herase : ∑ v ∈ S', (α v - t * μ v) • v = ∑ v ∈ S, (α v - t * μ v) • v := by
                have hadd := Finset.add_sum_erase S (fun v ↦ (α v - t * μ v) • v) hvStar_S
                rw [hcoeff_vStar, zero_smul, zero_add] at hadd
                dsimp only [S']
                exact hadd
              rw [herase]
              calc
                t • x₀ + ∑ v ∈ S, (α v - t * μ v) • v
                  = t • x₀ + ((∑ v ∈ S, α v • v) - t • (∑ v ∈ S, μ v • v)) := by
                    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
                _ = t • x₀ + (y - t • x₀) := by rw [hα_comb, hμ_comb]
                _ = y := add_sub_cancel _ _
          have hcard' : S'.card = n := by
            have h1 := Finset.card_erase_add_one hvStar_S
            dsimp [S']
            omega
          obtain ⟨T, hTS', hyT, hx₀T⟩ :=
            exists_star_facet_of_mem_convexHull_insert x₀ n S' hcard' hy_S'
          exact ⟨T, hTS'.trans (Finset.erase_subset vStar S), hyT, hx₀T⟩
      · exact ⟨S, Finset.Subset.refl S, hy, hx₀_hull⟩

/-- On the convex hull of any finite set `V` in a real normed space, a convex function `f` admits
a one-sided Lipschitz upper bound at every point `x₀ ∈ convexHull ℝ (V : Set E)`. -/
theorem exists_lipschitz_upper_bound_at_of_convexOn_finset_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Finset E) {f : E → ℝ}
    (hf : ConvexOn ℝ (convexHull ℝ (V : Set E)) f) {x₀ : E}
    (hx₀ : x₀ ∈ convexHull ℝ (V : Set E)) :
    ∃ L ≥ (0 : ℝ), ∀ y ∈ convexHull ℝ (V : Set E), f y ≤ f x₀ + L * ‖y - x₀‖ := by
  classical
  let ℱ : Finset (Finset E) :=
    V.powerset.filter (fun T ↦ T.Nonempty ∧ x₀ ∉ convexHull ℝ (T : Set E))
  let slopeBound (T : Finset E) : ℝ :=
    if hT : T.Nonempty then
      max 0 (T.sup' hT f - f x₀) / Metric.infDist x₀ (convexHull ℝ (T : Set E))
    else 0
  have hslope_nonneg : ∀ T ∈ ℱ, 0 ≤ slopeBound T := by
    intro T hTℱ
    obtain ⟨_, hTne, hx₀_notMem⟩ := Finset.mem_filter.mp hTℱ
    have hclosed : IsClosed (convexHull ℝ (T : Set E)) :=
      (T.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hne_hull : (convexHull ℝ (T : Set E)).Nonempty :=
      (Finset.coe_nonempty.mpr hTne).convexHull
    have hd_pos : 0 < Metric.infDist x₀ (convexHull ℝ (T : Set E)) :=
      (hclosed.notMem_iff_infDist_pos hne_hull).mp hx₀_notMem
    simp only [slopeBound, hTne, ↓reduceDIte]
    exact div_nonneg (le_max_left 0 _) hd_pos.le
  let L : ℝ := ∑ T ∈ ℱ, slopeBound T
  refine ⟨L, Finset.sum_nonneg hslope_nonneg, fun y hy ↦ ?_⟩
  have hy_ins : y ∈ convexHull ℝ (insert x₀ (V : Set E)) :=
    convexHull_mono (subset_insert x₀ (V : Set E)) hy
  obtain ⟨T, hTV, hyT, hx₀T⟩ :=
    exists_star_facet_of_mem_convexHull_insert x₀ V.card V rfl hy_ins
  by_cases hyx₀ : y = x₀
  · subst hyx₀
    simp
  · have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp only [Finset.coe_empty, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hyT
      exact hyx₀ hyT
    have hTℱ : T ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTV, hTne, hx₀T⟩
    have hslope_le : slopeBound T ≤ L := Finset.single_le_sum hslope_nonneg hTℱ
    have hclosed : IsClosed (convexHull ℝ (T : Set E)) :=
      (T.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hne_hull : (convexHull ℝ (T : Set E)).Nonempty :=
      (Finset.coe_nonempty.mpr hTne).convexHull
    have hd_pos : 0 < Metric.infDist x₀ (convexHull ℝ (T : Set E)) :=
      (hclosed.notMem_iff_infDist_pos hne_hull).mp hx₀T
    obtain hyeq | ⟨z, hzT, hyseg⟩ := TauCeti.mem_convexHull_insert.mp hyT
    · exact False.elim (hyx₀ hyeq)
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hyseg
      have hzV : z ∈ convexHull ℝ (V : Set E) :=
        convexHull_mono (Finset.coe_subset.mpr hTV) hzT
      let M_T : ℝ := T.sup' hTne f
      have hfz_le : f z ≤ M_T := by
        have hsub : convexHull ℝ (T : Set E) ⊆ {u ∈ convexHull ℝ (V : Set E) | f u ≤ M_T} := by
          refine convexHull_min ?_ (hf.convex_le M_T)
          intro v hv
          exact ⟨subset_convexHull ℝ (V : Set E) (Finset.coe_subset.mpr hTV hv),
            Finset.le_sup' f (Finset.mem_coe.mp hv)⟩
        exact (hsub hzT).2
      have hnorm_eq : ‖(a • x₀ + b • z) - x₀‖ = b * dist x₀ z := by
        have hv : (a • x₀ + b • z) - x₀ = b • (z - x₀) := by
          calc
            (a • x₀ + b • z) - x₀ = (a • x₀ + b • z) - (a + b) • x₀ := by rw [hab, one_smul]
            _ = b • (z - x₀) := by
                rw [add_smul, smul_sub]
                abel
        rw [hv, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]
      have hbd_le : b * Metric.infDist x₀ (convexHull ℝ (T : Set E)) ≤
          ‖(a • x₀ + b • z) - x₀‖ := by
        rw [hnorm_eq]
        exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hzT) hb
      have hslope_eq : slopeBound T =
          max 0 (M_T - f x₀) / Metric.infDist x₀ (convexHull ℝ (T : Set E)) := by
        simp [slopeBound, hTne, M_T]
      have hslope_T_nonneg : 0 ≤ slopeBound T := hslope_nonneg T hTℱ
      calc
        f (a • x₀ + b • z) ≤ a * f x₀ + b * f z := hf.2 hx₀ hzV ha hb hab
        _ ≤ (1 - b) * f x₀ + b * M_T := by
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]
            gcongr
        _ = f x₀ + b * (M_T - f x₀) := by ring
        _ ≤ f x₀ + b * max 0 (M_T - f x₀) := by
            gcongr
            exact le_max_right 0 (M_T - f x₀)
        _ = f x₀ + slopeBound T * (b * Metric.infDist x₀ (convexHull ℝ (T : Set E))) := by
            rw [hslope_eq]
            field_simp [hd_pos.ne']
        _ ≤ f x₀ + slopeBound T * ‖(a • x₀ + b • z) - x₀‖ := by
            gcongr
        _ ≤ f x₀ + L * ‖(a • x₀ + b • z) - x₀‖ := by
            gcongr

/-- **Gale–Klee–Rockafellar theorem (upper semicontinuity)**: every real-valued convex function on
a convex polyhedron in a finite-dimensional real normed space is upper semicontinuous on that
polyhedron. -/
theorem upperSemicontinuousOn_of_convexOn_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hs : TauCeti.IsConvexPolyhedron s) {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    UpperSemicontinuousOn f s := by
  intro x₀ hx₀ c hfc
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let gPos : Fin d → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin d → ℝ) 1
  let gNeg : Fin d → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    -(ContinuousLinearMap.proj i).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin d → ℝ) 1
  let Q : Set (Fin d → ℝ) := Metric.closedBall 0 1
  have hgPos_apply (i : Fin d) (u : Fin d → ℝ) : gPos i u = u i - 1 := rfl
  have hgNeg_apply (i : Fin d) (u : Fin d → ℝ) : gNeg i u = -u i - 1 := rfl
  have hQ_eq : Q = {u | ∀ i, gPos i u ≤ 0} ∩ {u | ∀ i, gNeg i u ≤ 0} := by
    ext u
    simp only [Q, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs, abs_le, mem_inter_iff, mem_ofPred_eq, hgPos_apply, hgNeg_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).2], fun i ↦ by linarith [(h i).1]⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨by linarith [h2 i], by linarith [h1 i]⟩⟩
  have hQ_poly : TauCeti.IsConvexPolyhedron Q := by
    rw [hQ_eq]
    exact (TauCeti.isConvexPolyhedron_setOf_forall gPos).inter
      (TauCeti.isConvexPolyhedron_setOf_forall gNeg)
  let A : E →ᴬ[ℝ] (Fin d → ℝ) :=
    (e : E →L[ℝ] (Fin d → ℝ)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (e x₀)
  have hA_apply (y : E) : A y = e y - e x₀ := rfl
  let B : Set E := A ⁻¹' Q
  have hB_poly : TauCeti.IsConvexPolyhedron B := hQ_poly.preimage A
  have hB_eq_img : B = (fun u ↦ x₀ + e.symm u) '' Q := by
    ext y
    simp only [B, mem_preimage, hA_apply, mem_image]
    constructor
    · intro hy
      refine ⟨e (y - x₀), ?_, ?_⟩
      · rwa [map_sub]
      · simp
    · rintro ⟨u, hu, rfl⟩
      simpa [map_add] using hu
  have hB_cpt : IsCompact B := by
    rw [hB_eq_img]
    exact (isCompact_closedBall (0 : Fin d → ℝ) 1).image
      (continuous_const.add e.symm.continuous)
  have hAx₀ : A x₀ = 0 := by
    rw [hA_apply, sub_self]
  have hB_nhds : B ∈ 𝓝 x₀ := by
    refine A.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hAx₀]
    exact Metric.closedBall_mem_nhds 0 one_pos
  have hx₀B : x₀ ∈ B := mem_of_mem_nhds hB_nhds
  let P : Set E := s ∩ B
  have hP_poly : TauCeti.IsConvexPolyhedron P := hs.inter hB_poly
  have hP_cpt : IsCompact P := hB_cpt.inter_left hs.isClosed
  obtain ⟨V, _, hPV⟩ := exists_finset_convexHull_of_isConvexPolyhedron_isCompact hP_poly hP_cpt
  have hx₀V : x₀ ∈ convexHull ℝ (V : Set E) := hPV ▸ ⟨hx₀, hx₀B⟩
  have hfV : ConvexOn ℝ (convexHull ℝ (V : Set E)) f := by
    rw [← hPV]
    exact hf.subset inter_subset_left hP_poly.convex
  obtain ⟨L, hL₀, hLip⟩ :=
    exists_lipschitz_upper_bound_at_of_convexOn_finset_convexHull V hfV hx₀V
  let ε : ℝ := (c - f x₀) / (L + 1)
  have hL1 : 0 < L + 1 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hfc) hL1
  have hmem : (B ∩ Metric.ball x₀ ε) ∩ s ∈ 𝓝[s] x₀ :=
    Filter.inter_mem
      (nhdsWithin_le_nhds (Filter.inter_mem hB_nhds (Metric.ball_mem_nhds x₀ hε)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with y ⟨⟨hyB, hydist⟩, hys⟩
  have hyV : y ∈ convexHull ℝ (V : Set E) := hPV ▸ ⟨hys, hyB⟩
  have hfy_le : f y ≤ f x₀ + L * ‖y - x₀‖ := hLip y hyV
  have hnorm_lt : ‖y - x₀‖ < ε := by simpa [dist_eq_norm] using hydist
  have hmul_lt : L * ‖y - x₀‖ < c - f x₀ := by
    calc
      L * ‖y - x₀‖ ≤ (L + 1) * ‖y - x₀‖ := by
        nlinarith [norm_nonneg (y - x₀)]
      _ < (L + 1) * ε := mul_lt_mul_of_pos_left hnorm_lt hL1
      _ = c - f x₀ := mul_div_cancel₀ _ hL1.ne'
  linarith

/-- **Gale–Klee–Rockafellar theorem**: every real-valued convex lower semicontinuous function on a
convex polyhedron in a finite-dimensional real normed space is continuous on that polyhedron. -/
theorem continuousOn_of_convexOn_lowerSemicontinuousOn_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hs : TauCeti.IsConvexPolyhedron s) {f : E → ℝ} (hf : ConvexOn ℝ s f)
    (hlsc : LowerSemicontinuousOn f s) : ContinuousOn f s :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨hlsc, upperSemicontinuousOn_of_convexOn_isConvexPolyhedron hs hf⟩

end GaleKleeRockafellar

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The unit square `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)` is a compact convex
polyhedron with finitely many extreme points, on which every convex lower semicontinuous function
is continuous. -/
theorem isConvexPolyhedron_unitSquare_fin_two :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1}
    TauCeti.IsConvexPolyhedron S ∧ IsCompact S ∧ (S.extremePoints ℝ).Finite ∧
      ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ConvexOn ℝ S f → LowerSemicontinuousOn f S → ContinuousOn f S := by
  intro S
  let gLower : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun i ↦
    -(EuclideanSpace.proj i).toContinuousAffineMap
  let gUpper : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj i).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) 1
  have hgLower_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : gLower i x = -x i := rfl
  have hgUpper_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : gUpper i x = x i - 1 := rfl
  have hS_eq : S = {x | ∀ i, gLower i x ≤ 0} ∩ {x | ∀ i, gUpper i x ≤ 0} := by
    ext x
    simp only [S, mem_ofPred_eq, mem_inter_iff, hgLower_apply, hgUpper_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨by linarith [h1 i], by linarith [h2 i]⟩⟩
  have hpoly : TauCeti.IsConvexPolyhedron S := by
    rw [hS_eq]
    exact (TauCeti.isConvexPolyhedron_setOf_forall gLower).inter
      (TauCeti.isConvexPolyhedron_setOf_forall gUpper)
  have hcpt : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded hpoly.isClosed ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 := hx 0
    have hx1 := hx 1
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  exact ⟨hpoly, hcpt, finite_extremePoints_of_isConvexPolyhedron hpoly,
    fun f hf hlsc ↦ continuousOn_of_convexOn_lowerSemicontinuousOn_isConvexPolyhedron hpoly hf hlsc⟩

/-- **Sharpness of polyhedrality in Gale–Klee–Rockafellar**: on the shifted closed unit disk
`Metric.closedBall c 1` in `EuclideanSpace ℝ (Fin 2)` centered at `c = (1, 0)`, the function
`f(x) = 0` for `x₀ ≤ 0` and `f(x) = x₁² / (2 x₀)` for `x₀ > 0` is convex and lower
semicontinuous on the compact convex set `Metric.closedBall c 1`, yet fails to be continuous at
the boundary point `0` (and hence `Metric.closedBall c 1` is not a convex polyhedron). -/
theorem exists_convexOn_lowerSemicontinuousOn_not_continuousOn_closedBall_fin_two :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompact (Metric.closedBall c 1) ∧ Convex ℝ (Metric.closedBall c 1) ∧
        ConvexOn ℝ (Metric.closedBall c 1) f ∧
        LowerSemicontinuousOn f (Metric.closedBall c 1) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall c 1 ∧
        ¬ ContinuousWithinAt f (Metric.closedBall c 1) 0 ∧
        ¬ ContinuousOn f (Metric.closedBall c 1) := by
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if x 0 ≤ 0 then 0 else (x 1) ^ 2 / (2 * x 0)
  have hD_iff (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ D ↔ (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ 1 := by
    simp only [D, Metric.mem_closedBall, dist_eq_norm]
    have hnorm_sq : ‖x - c‖ ^ 2 = (x 0 - 1) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [c, Real.norm_eq_abs, sq_abs]
    constructor
    · intro h
      have hsq : ‖x - c‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)])
      linarith
    · intro h
      have hsq : ‖x - c‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (x - c)]
  have hD_coords (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ D) :
      0 ≤ x 0 ∧ (x 0 ≤ 0 → x 0 = 0 ∧ x 1 = 0) := by
    have h := (hD_iff x).mp hx
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 ≤ 2 * x 0 := by linarith
    refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], fun hx0 ↦ ?_⟩
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let ℓ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := s * x 1 - s ^ 2 / 2 * x 0
  have hℓ_le (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ D) : ℓ s x ≤ f x := by
    by_cases hx0 : x 0 ≤ 0
    · obtain ⟨hx0_eq, hx1_eq⟩ := (hD_coords x hx).2 hx0
      simp [f, ℓ, hx0_eq, hx1_eq]
    · have hx0_pos : 0 < x 0 := not_le.mp hx0
      simp only [f, hx0, ↓reduceIte, ℓ]
      have hdiff : (x 1) ^ 2 / (2 * x 0) - (s * x 1 - s ^ 2 / 2 * x 0) =
          x 0 / 2 * (s - x 1 / x 0) ^ 2 := by
        field_simp [hx0_pos.ne']
        ring
      have hnonneg : 0 ≤ x 0 / 2 * (s - x 1 / x 0) ^ 2 :=
        mul_nonneg (div_nonneg hx0_pos.le zero_le_two) (sq_nonneg _)
      linarith
  have hℓ_attain (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ D) : ∃ s : ℝ, ℓ s x = f x := by
    by_cases hx0 : x 0 ≤ 0
    · obtain ⟨hx0_eq, hx1_eq⟩ := (hD_coords x hx).2 hx0
      exact ⟨0, by simp [f, ℓ, hx0_eq, hx1_eq]⟩
    · have hx0_pos : 0 < x 0 := not_le.mp hx0
      refine ⟨x 1 / x 0, ?_⟩
      simp only [f, hx0, ↓reduceIte, ℓ]
      field_simp [hx0_pos.ne']
      ring
  have hf_conv : ConvexOn ℝ D f := by
    refine ⟨convex_closedBall c 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hz : a • x + b • y ∈ D := (convex_closedBall c 1) hx hy ha hb hab
    obtain ⟨s, hs⟩ := hℓ_attain (a • x + b • y) hz
    have hlin : ℓ s (a • x + b • y) = a * ℓ s x + b * ℓ s y := by
      simp only [ℓ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    calc
      f (a • x + b • y) = ℓ s (a • x + b • y) := hs.symm
      _ = a * ℓ s x + b * ℓ s y := hlin
      _ ≤ a * f x + b * f y := by
          gcongr
          · exact hℓ_le s x hx
          · exact hℓ_le s y hy
  have hf_lsc : LowerSemicontinuousOn f D := by
    intro x hx r hr
    obtain ⟨s, hs⟩ := hℓ_attain x hx
    have hcont_ℓ : Continuous (ℓ s) :=
      (continuous_const.mul (EuclideanSpace.proj 1).continuous).sub
        (continuous_const.mul (EuclideanSpace.proj 0).continuous)
    have hopen : ∀ᶠ y in 𝓝 x, r < ℓ s y :=
      continuousAt_const.eventually_lt hcont_ℓ.continuousAt (hs.symm ▸ hr)
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with y hy hyD
    exact hy.trans_le (hℓ_le s y hyD)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by
    rw [hD_iff]
    simp
  have hnot_cont_at : ¬ ContinuousWithinAt f D 0 := by
    intro hcont
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ ^ 2)
    let m : ℝ := (k : ℝ) + 1
    have hm1 : 1 ≤ m := by
      dsimp [m]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_pos : 0 < m ^ 2 + 1 := by nlinarith
    let xk : EuclideanSpace ℝ (Fin 2) :=
      !₂[2 / (m ^ 2 + 1), 2 * m / (m ^ 2 + 1)]
    have hxk0 : xk 0 = 2 / (m ^ 2 + 1) := by simp [xk]
    have hxk1 : xk 1 = 2 * m / (m ^ 2 + 1) := by simp [xk]
    have hxk_D : xk ∈ D := by
      rw [hD_iff, hxk0, hxk1]
      have hid : (2 / (m ^ 2 + 1) - 1) ^ 2 + (2 * m / (m ^ 2 + 1)) ^ 2 = 1 := by
        field_simp [hden_pos.ne']
        ring
      linarith
    have hxk_dist : dist xk 0 < δ := by
      rw [dist_zero_right]
      have hnorm_sq : ‖xk‖ ^ 2 = 4 / (m ^ 2 + 1) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Fin.sum_univ_two, hxk0, hxk1]
        simp only [Real.norm_eq_abs, sq_abs]
        field_simp [hden_pos.ne']
        ring
      have hm_lt : 4 / δ ^ 2 < m ^ 2 + 1 := by
        calc
          4 / δ ^ 2 < (k : ℝ) := hk
          _ ≤ m ^ 2 + 1 := by
              dsimp [m]
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq_lt : ‖xk‖ ^ 2 < δ ^ 2 := by
        rw [hnorm_sq, div_lt_iff₀ hden_pos]
        have := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm_lt
        linarith
      nlinarith [norm_nonneg xk]
    have hfxk : f xk = m ^ 2 / (m ^ 2 + 1) := by
      have hu_pos : ¬ xk 0 ≤ 0 := not_le.mpr (hxk0 ▸ div_pos two_pos hden_pos)
      simp only [f, hu_pos, ↓reduceIte]
      rw [hxk0, hxk1]
      field_simp [hden_pos.ne']
    have hf0 : f 0 = 0 := by simp [f]
    have hlt := hball hxk_D hxk_dist
    rw [hf0, Real.dist_0_eq_abs, hfxk, abs_of_nonneg (div_nonneg (sq_nonneg m) hden_pos.le)] at hlt
    have hge : 1 / 2 ≤ m ^ 2 / (m ^ 2 + 1) := by
      rw [div_le_div_iff₀ two_pos hden_pos]
      nlinarith
    linarith
  have hnot_cont_on : ¬ ContinuousOn f D := fun hc ↦ hnot_cont_at (hc 0 h0_mem)
  exact ⟨c, f, isCompact_closedBall c 1, convex_closedBall c 1, hf_conv, hf_lsc, h0_mem,
    hnot_cont_at, hnot_cont_on⟩

end Witnesses

end Convex
