module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Order.Rolle
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Feasible-Direction Cones, KKT Multipliers, and Piecewise-$C^1$ Clarke Calculus

This module develops finite-dimensional polyhedral first-order optimality and one-dimensional
piecewise-$C^1$ Clarke calculus on top of `Mathlib`, `TauCeti`, and Layer 3 `PaperLib`
infrastructure:

1. **Polyhedral feasible-direction cones and finite conic generation**: `feasibleDirCone`, active
   inequality characterization `feasibleDirCone_eq_active_cone`, local ball equivalence
   `exists_ball_inter_iff_mem_feasibleDirCone` from `TauCeti.IsConvexPolyhedron.exists_cone`,
   Minkowski–Weyl finite generation `exists_finset_hull_eq_setOf_forall_le_zero` and its
   unit-normalized variant `exists_finset_unit_hull_eq_setOf_forall_le_zero`, and unit conic
   generation of polyhedral feasible-direction cone intersections
   `exists_finset_unit_hull_eq_feasibleDirCone_inter`.
2. **Polyhedral Farkas / Abadie KKT multipliers (projected-gradient form)**: first-order
   stationarity on convex sets `inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone`, the polyhedral
   Abadie–Farkas KKT multiplier theorem `exists_kkt_multipliers_of_isLocalMinOn_polyhedron` yielding
   nonnegative complementary multipliers, a variational inequality over `X`, and the Hilbert metric
   projection fixed-point identity on `GameTheory.hilbertProjection`, together with the
   sign-flipped lower-bound corollary `exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub`.
3. **One-dimensional piecewise-$C^1$ Clarke bounds and second-order Taylor remainder**: global
   Lipschitz continuity from bounded derivatives outside a finite set
   `lipschitzWith_of_continuous_of_deriv_le_outside_finite`, uniform Clarke subgradient bound
   `abs_apply_one_le_of_mem_clarkeSubdiff_of_lipschitzWith`, and the nonsmooth second-order Taylor
   remainder theorem `exists_clarkeSubdiff_second_order_remainder` for $C^{1,1}_{\mathrm{loc}}$
   scalar functions.
4. **Concrete witnesses**: a polyhedral simplex KKT and feasible-direction witness on
   `EuclideanSpace ℝ (Fin 2)` and a piecewise-$C^1$ Clarke bound and second-order remainder witness
   for `t ↦ t * |t| / 2` on `ℝ`.

## Main declarations

- `VariationalAnalysis.feasibleDirCone`, `VariationalAnalysis.feasibleDirCone_def`,
  `VariationalAnalysis.mem_feasibleDirCone_iff`, `VariationalAnalysis.zero_mem_feasibleDirCone_iff`,
  `VariationalAnalysis.smul_mem_feasibleDirCone`,
  `VariationalAnalysis.smul_mem_feasibleDirCone_of_nonneg`,
  `VariationalAnalysis.sub_mem_feasibleDirCone`,
  `VariationalAnalysis.feasibleDirCone_eq_active_cone`,
  `VariationalAnalysis.exists_ball_inter_iff_mem_feasibleDirCone`,
  `VariationalAnalysis.exists_finset_hull_eq_setOf_forall_le_zero`,
  `VariationalAnalysis.exists_finset_unit_hull_eq_setOf_forall_le_zero`,
  `VariationalAnalysis.exists_finset_unit_hull_eq_feasibleDirCone_inter`.
- `VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone`,
  `VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron`,
  `VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub`.
- `VariationalAnalysis.lipschitzWith_of_continuous_of_deriv_le_outside_finite`,
  `VariationalAnalysis.abs_apply_one_le_of_mem_clarkeSubdiff_of_lipschitzWith`,
  `VariationalAnalysis.exists_clarkeSubdiff_second_order_remainder`.
- `VariationalAnalysis.exists_kkt_witness_simplex_fin2`,
  `VariationalAnalysis.exists_piecewiseC1_clarke_remainder_witness`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace BigOperators

namespace VariationalAnalysis

/-! ### Polyhedral Feasible-Direction Cones and Finite Conic Generation -/

section FeasibleDirCone

variable {E : Type*}

/-- The cone of feasible directions of a set `X : Set E` at a point `x : E`, consisting of all
directions `d : E` for which `x + α • d ∈ X` for some `α > 0`. -/
def feasibleDirCone [AddCommMonoid E] [Module ℝ E] (X : Set E) (x : E) : Set E :=
  {d | ∃ α : ℝ, 0 < α ∧ x + α • d ∈ X}

/-- Definitional unfolding of `VariationalAnalysis.feasibleDirCone`. -/
theorem feasibleDirCone_def [AddCommMonoid E] [Module ℝ E] (X : Set E) (x : E) :
    feasibleDirCone X x = {d | ∃ α : ℝ, 0 < α ∧ x + α • d ∈ X} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.feasibleDirCone`. -/
@[simp, grind =]
theorem mem_feasibleDirCone_iff [AddCommMonoid E] [Module ℝ E] {X : Set E} {x d : E} :
    d ∈ feasibleDirCone X x ↔ ∃ α : ℝ, 0 < α ∧ x + α • d ∈ X :=
  Iff.rfl

/-- Zero is a feasible direction of `X` at `x` if and only if `x ∈ X`. -/
@[grind =]
theorem zero_mem_feasibleDirCone_iff [AddCommMonoid E] [Module ℝ E] {X : Set E} {x : E} :
    (0 : E) ∈ feasibleDirCone X x ↔ x ∈ X := by
  simp only [mem_feasibleDirCone_iff, smul_zero, add_zero]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨1, one_pos, hx⟩⟩

/-- Positive scalar invariance of `VariationalAnalysis.feasibleDirCone`. -/
theorem smul_mem_feasibleDirCone [AddCommMonoid E] [Module ℝ E] {X : Set E} {x d : E} {c : ℝ}
    (hc : 0 < c) (hd : d ∈ feasibleDirCone X x) : c • d ∈ feasibleDirCone X x := by
  rcases hd with ⟨α, hα, hmem⟩
  refine ⟨α / c, div_pos hα hc, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ α hc.ne']

/-- Nonnegative scalar invariance of `VariationalAnalysis.feasibleDirCone` at a point `x ∈ X`. -/
theorem smul_mem_feasibleDirCone_of_nonneg [AddCommMonoid E] [Module ℝ E] {X : Set E} {x d : E}
    (hx : x ∈ X) {c : ℝ} (hc : 0 ≤ c) (hd : d ∈ feasibleDirCone X x) :
    c • d ∈ feasibleDirCone X x := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [zero_smul]
    exact zero_mem_feasibleDirCone_iff.2 hx
  · exact smul_mem_feasibleDirCone hpos hd

/-- Every chord `y - x` from `x` to a point `y ∈ X` lies in `feasibleDirCone X x`. -/
theorem sub_mem_feasibleDirCone [AddCommGroup E] [Module ℝ E] {X : Set E} {x y : E}
    (hy : y ∈ X) : y - x ∈ feasibleDirCone X x :=
  ⟨1, one_pos, by simpa using hy⟩

/-- For a convex polyhedron `X = {y | ∀ i, g i y ≤ 0}` defined by finitely many continuous affine
functionals and a point `x ∈ X`, the feasible-direction cone `feasibleDirCone X x` coincides with
the polyhedral cone cut out by the linear parts of the active inequalities `g i x = 0`. -/
theorem feasibleDirCone_eq_active_cone [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) {X : Set E}
    (hX : X = {y | ∀ i, g i y ≤ 0}) {x : E} (hx : x ∈ X) :
    feasibleDirCone X x = {d | ∀ i : {i // g i x = 0}, (g i).contLinear d ≤ 0} := by
  subst hX
  ext d
  simp only [mem_feasibleDirCone_iff, Set.mem_ofPred_eq]
  have hlin : ∀ (i : ι) (α : ℝ), g i (x + α • d) = g i x + α * (g i).contLinear d := fun i α ↦ by
    have hv := (g i).contLinear_apply_vsub (x + α • d) x
    rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at hv
    linarith
  refine ⟨fun ⟨α, hα, hmem⟩ i ↦ ?_, fun hd ↦ ?_⟩
  · have hle := hmem i.val
    rw [hlin i.val α, i.property, zero_add] at hle
    exact nonpos_of_mul_nonpos_right hle hα
  · have hevt : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), ∀ i : ι, g i (x + α • d) ≤ 0 := by
      refine Filter.eventually_all.2 fun i ↦ ?_
      by_cases hi : g i x = 0
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with α hα
        rw [hlin i α, hi, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hα.le (hd ⟨i, hi⟩)
      · have hlt : g i x < 0 := lt_of_le_of_ne (hx i) hi
        have hcont : Continuous (fun α : ℝ ↦ g i x + α * (g i).contLinear d) :=
          continuous_const.add (continuous_id.mul continuous_const)
        have hlt0 : ∀ᶠ α : ℝ in 𝓝 (0 : ℝ), g i x + α * (g i).contLinear d < 0 :=
          (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using hlt))
        filter_upwards [nhdsWithin_le_nhds hlt0] with α hα
        rw [hlin i α]
        exact hα.le
    obtain ⟨α, hα_mem, hα_pos⟩ :=
      (hevt.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨α, hα_pos, hα_mem⟩

/-- Near any point `x` of a convex polyhedron `X`, membership in `X` coincides with membership of
`y - x` in `feasibleDirCone X x` on a sufficiently small open ball around `x`. -/
theorem exists_ball_inter_iff_mem_feasibleDirCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : TauCeti.IsConvexPolyhedron X) {x : E} (hx : x ∈ X) :
    ∃ r > 0, ∀ y, ‖y - x‖ < r → (y ∈ X ↔ y - x ∈ feasibleDirCone X x) := by
  obtain ⟨K, -, hK_cone, hsub, hevt⟩ := hX.exists_cone hx
  have hK_eq : feasibleDirCone X x = K := by
    ext d
    refine ⟨fun ⟨α, hα, hmem⟩ ↦ ?_, fun hd ↦ ?_⟩
    · have hαd : α • d ∈ K := by
        simpa [add_sub_cancel_left] using hsub (x + α • d) hmem
      simpa [inv_smul_smul₀ hα.ne'] using hK_cone α⁻¹ (inv_pos.2 hα).le (α • d) hαd
    · have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa using hcont.tendsto (0 : ℝ)
      have hline : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
        h0.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht_imp, ht_pos⟩ :=
        ((hline.eventually hevt).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨t, ht_pos, ht_imp (by rw [add_sub_cancel_left]; exact hK_cone t ht_pos.le d hd)⟩
  rw [← hK_eq] at hevt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hevt
  exact ⟨r, hr, fun y hy ↦ ⟨sub_mem_feasibleDirCone, hball (by rwa [dist_eq_norm])⟩⟩

/-- **Minkowski–Weyl finite conic generation**: in a finite-dimensional real vector space `E`, any
cone cut out by finitely many homogeneous linear inequalities `{d | ∀ i, f i d ≤ 0}` is the conic
hull of a finite subset `G : Finset E`. -/
theorem exists_finset_hull_eq_setOf_forall_le_zero [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] {ι : Type*} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ) :
    ∃ G : Finset E, (PointedCone.hull ℝ (G : Set E) : Set E) = {d : E | ∀ i, f i d ≤ 0} := by
  let p : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E := LinearMap.id
  let C : PointedCone ℝ E := PointedCone.dual p (Set.range fun i ↦ -f i)
  have hDualFG : C.DualFG p := PointedCone.DualFG.dual_of_finite p (Set.finite_range _)
  obtain ⟨G, hG⟩ := hDualFG.fg
  refine ⟨G, ?_⟩
  change (Submodule.span (Nonneg ℝ) (G : Set E) : Set E) = _
  rw [hG]
  ext d
  simp only [C, p, SetLike.mem_coe, PointedCone.mem_dual, LinearMap.id_apply, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.neg_apply, Left.nonneg_neg_iff,
    Set.mem_ofPred_eq]

/-- **Unit-normalized Minkowski–Weyl generation**: in a finite-dimensional real normed space `E`,
any cone `{d | ∀ i, f i d ≤ 0}` cut out by finitely many linear functionals is the conic hull of a
finite set `G : Finset E` of unit vectors (`∀ g ∈ G, ‖g‖ = 1`). -/
theorem exists_finset_unit_hull_eq_setOf_forall_le_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ) :
    ∃ G : Finset E, (∀ g ∈ G, ‖g‖ = 1) ∧
      (PointedCone.hull ℝ (G : Set E) : Set E) = {d : E | ∀ i, f i d ≤ 0} := by
  classical
  obtain ⟨G₀, hG₀⟩ := exists_finset_hull_eq_setOf_forall_le_zero f
  let G : Finset E := (G₀.filter fun g ↦ g ≠ 0).image fun g ↦ ‖g‖⁻¹ • g
  have hunit : ∀ g ∈ G, ‖g‖ = 1 := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
    have hu0 : u ≠ 0 := (Finset.mem_filter.1 hu).2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  have hhull : PointedCone.hull ℝ (G : Set E) = PointedCone.hull ℝ (G₀ : Set E) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · intro g hg
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      exact PointedCone.smul_mem _ (inv_nonneg.2 (norm_nonneg u))
        (PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_filter.1 hu).1))
    · intro u hu
      by_cases hu0 : u = 0
      · subst hu0; exact zero_mem _
      · have hmemG : ‖u‖⁻¹ • u ∈ (G : Set E) :=
          Finset.mem_coe.2 (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hu, hu0⟩,
            rfl⟩)
        have hscaled := PointedCone.smul_mem (PointedCone.hull ℝ (G : Set E)) (norm_nonneg u)
          (PointedCone.subset_hull hmemG)
        rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0), one_smul] at hscaled
  exact ⟨G, hunit, by rw [hhull, hG₀]⟩

/-- For any convex polyhedron `X`, point `x ∈ X`, and finite family of linear functionals `f`, the
intersection `feasibleDirCone X x ∩ {d | ∀ i, f i d ≤ 0}` is generated as a pointed cone by a
finite set `G : Finset E` of unit vectors. -/
theorem exists_finset_unit_hull_eq_feasibleDirCone_inter [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX : TauCeti.IsConvexPolyhedron X) {x : E} (hx : x ∈ X)
    {ι : Type*} [Finite ι] (f : ι → E →ₗ[ℝ] ℝ) :
    ∃ G : Finset E, (∀ g ∈ G, ‖g‖ = 1) ∧
      (PointedCone.hull ℝ (G : Set E) : Set E) =
        feasibleDirCone X x ∩ {d : E | ∀ i, f i d ≤ 0} := by
  obtain ⟨n, a, rfl⟩ := TauCeti.isConvexPolyhedron_iff.1 hX
  have hcone := feasibleDirCone_eq_active_cone a rfl hx
  let h : {j : Fin n // a j x = 0} ⊕ ι → E →ₗ[ℝ] ℝ :=
    Sum.elim (fun j ↦ (a j.val).contLinear.toLinearMap) f
  obtain ⟨G, hunit, hG⟩ := exists_finset_unit_hull_eq_setOf_forall_le_zero h
  refine ⟨G, hunit, ?_⟩
  rw [hG, hcone]
  ext d
  simp [h, Sum.forall]

end FeasibleDirCone

/-! ### Polyhedral Farkas / Abadie KKT Multipliers in Projected-Gradient Form -/

section PolyhedralKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order feasible-direction optimality condition on a convex set: if `x₀ ∈ X` is a local
minimizer of `F` on a convex set `X` and `F` has gradient `g` at `x₀`, then `0 ≤ ⟪g, d⟫_ℝ` for
every feasible direction `d ∈ feasibleDirCone X x₀`. -/
theorem inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone [CompleteSpace E]
    {F : E → ℝ} {X : Set E} {x₀ g : E}
    (hx₀ : x₀ ∈ X) (hX : Convex ℝ X) (hmin : IsLocalMinOn F X x₀) (hgrad : HasGradientAt F g x₀) :
    ∀ d ∈ feasibleDirCone X x₀, 0 ≤ ⟪g, d⟫_ℝ := by
  intro d hd
  rcases hd with ⟨α, hα, hmem⟩
  have hseg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x₀ + t • d ∈ X := by
    filter_upwards [Ioo_mem_nhdsGT hα] with t ⟨ht0, htα⟩
    have hcomb : (1 - t / α) • x₀ + (t / α) • (x₀ + α • d) = x₀ + t • d := by
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ t hα.ne']; abel
    rw [← hcomb]
    exact hX hx₀ hmem (sub_nonneg.2 ((div_le_one hα).2 htα.le)) (div_pos ht0 hα).le
      (sub_add_cancel 1 (t / α))
  have htend : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] (0 : ℝ)) (𝓝[X] x₀) := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, hseg⟩
  have hderiv_line : HasDerivAt (fun t : ℝ ↦ x₀ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x₀
  have hderiv : HasDerivAt (F ∘ fun t : ℝ ↦ x₀ + t • d) ⟪g, d⟫_ℝ 0 := by
    have hfderiv : HasFDerivAt F ((InnerProductSpace.toDual ℝ E) g) (x₀ + (0 : ℝ) • d) := by
      simpa using hasGradientAt_iff_hasFDerivAt.1 hgrad
    have hcomp := hfderiv.comp_hasDerivAt (0 : ℝ) hderiv_line
    simpa [InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope : Tendsto (fun t : ℝ ↦ (F (x₀ + t • d) - F x₀) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d⟫_ℝ) := by
    have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun t ht ↦ ne_of_gt ht
    have h := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
    simp [slope_def_field]
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (F (x₀ + t • d) - F x₀) / t := by
    filter_upwards [htend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
    exact div_nonneg (sub_nonneg.2 ht) ht0.le
  exact ge_of_tendsto hslope hnonneg

/-- **Polyhedral Abadie–Farkas KKT multiplier theorem (projected-gradient form)**: let `X` be a
convex polyhedron in a finite-dimensional real inner product space `E`, let
`S = X ∩ {x | ∀ i : ι, ⟪c i, x⟫_ℝ ≤ d i}` be cut out by finitely many linear inequalities, and
suppose `x₀ ∈ S` is a local minimizer of `F` on `S` where `F` has gradient `g` at `x₀`. Then there
exists a multiplier vector `μ : ι → ℝ` satisfying dual feasibility (`0 ≤ μ i`), complementary
slackness (`μ i * (⟪c i, x₀⟫_ℝ - d i) = 0`), the variational inequality
`0 ≤ ⟪g + ∑ i, μ i • c i, y - x₀⟫_ℝ` for all `y ∈ X`, and the Hilbert projection fixed-point
equation `x₀ = GameTheory.hilbertProjection X _ _ _ (x₀ - (g + ∑ i, μ i • c i))`. -/
theorem exists_kkt_multipliers_of_isLocalMinOn_polyhedron [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {X : Set E} (hX : TauCeti.IsConvexPolyhedron X)
    (c : ι → E) (d : ι → ℝ) {F : E → ℝ} {x₀ g : E}
    (hx₀ : x₀ ∈ X ∩ {x | ∀ i : ι, ⟪c i, x⟫_ℝ ≤ d i})
    (hmin : IsLocalMinOn F (X ∩ {x | ∀ i : ι, ⟪c i, x⟫_ℝ ≤ d i}) x₀)
    (hgrad : HasGradientAt F g x₀) :
    ∃ μ : ι → ℝ,
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * (⟪c i, x₀⟫_ℝ - d i) = 0) ∧
      (∀ y ∈ X, 0 ≤ ⟪g + ∑ i, μ i • c i, y - x₀⟫_ℝ) ∧
      x₀ = GameTheory.hilbertProjection X ⟨x₀, hx₀.1⟩ hX.isClosed.isComplete hX.convex
        (x₀ - (g + ∑ i, μ i • c i)) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨n, a, hXeq⟩ := TauCeti.isConvexPolyhedron_iff.1 hX
  let b : ι → (E →ᴬ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (c i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (d i)
  have hb_apply : ∀ i y, b i y = ⟪c i, y⟫_ℝ - d i := fun _ _ ↦ rfl
  have hb_lin : ∀ i v, (b i).contLinear v = ⟪c i, v⟫_ℝ := fun i v ↦ by
    simp [b, innerSL_apply_apply]
  let S : Set E := X ∩ {x | ∀ i : ι, ⟪c i, x⟫_ℝ ≤ d i}
  have hSeq : S = {y : E | ∀ k : Fin n ⊕ ι, Sum.elim a b k y ≤ 0} := by
    ext y
    simp only [S, hXeq, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, hb_apply, sub_nonpos]
  have hS_conv : Convex ℝ S := by
    rw [hSeq]
    exact (TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim a b)).convex
  have hstat : ∀ v ∈ feasibleDirCone S x₀, 0 ≤ ⟪g, v⟫_ℝ :=
    inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone hx₀ hS_conv hmin hgrad
  have hconeS : feasibleDirCone S x₀ =
      {v : E | ∀ k : {k : Fin n ⊕ ι // Sum.elim a b k x₀ = 0},
        (Sum.elim a b k.val).contLinear v ≤ 0} :=
    feasibleDirCone_eq_active_cone (Sum.elim a b) hSeq hx₀
  let I_X := {j : Fin n // a j x₀ = 0}
  let I_S := {i : ι // ⟪c i, x₀⟫_ℝ = d i}
  let u : I_X → E := fun j ↦ (InnerProductSpace.toDual ℝ E).symm (a j.val).contLinear
  have hu_inner : ∀ (j : I_X) (v : E), ⟪u j, v⟫_ℝ = (a j.val).contLinear v := fun j v ↦ by
    simp [u, InnerProductSpace.toDual_symm_apply]
  let w : I_X ⊕ I_S → E := Sum.elim (fun j ↦ -u j) (fun i ↦ -c i.val)
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range w)
  have hCFG : C.FG := Submodule.fg_span (Set.finite_range w)
  have hg_mem : g ∈ C := by
    rw [← hCFG.cone_dual_dual_flip_id]
    intro φ hφ
    have hφC : ∀ k : I_X ⊕ I_S, 0 ≤ φ (w k) := fun k ↦
      hφ (PointedCone.subset_hull ⟨k, rfl⟩)
    let z : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
    have hφ_eq : ∀ v : E, φ v = ⟪z, v⟫_ℝ := fun v ↦ by
      have h1 : (InnerProductSpace.toDual ℝ E) z v = φ.toContinuousLinearMap v := by simp [z]
      simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
    have hz_cone : z ∈ feasibleDirCone S x₀ := by
      rw [hconeS]
      rintro ⟨j | i, hact⟩
      · dsimp only [Sum.elim_inl] at hact ⊢
        have h1 := hφC (Sum.inl ⟨j, hact⟩)
        rw [hφ_eq, show w (Sum.inl ⟨j, hact⟩) = -u ⟨j, hact⟩ from rfl,
          inner_neg_right, real_inner_comm (u ⟨j, hact⟩) z, hu_inner] at h1
        simpa using h1
      · dsimp only [Sum.elim_inr] at hact ⊢
        have hi : ⟪c i, x₀⟫_ℝ = d i := sub_eq_zero.1 (by simpa [hb_apply] using hact)
        have h1 := hφC (Sum.inr ⟨i, hi⟩)
        rw [hφ_eq, show w (Sum.inr ⟨i, hi⟩) = -c i from rfl,
          inner_neg_right, real_inner_comm (c i) z] at h1
        simpa [hb_lin] using h1
    rw [LinearMap.id_apply, hφ_eq, real_inner_comm]
    exact hstat z hz_cone
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hg_mem
  have hsum_g :
      (∑ j : I_X, (coeff (Sum.inl j) : ℝ) • (-u j)) +
        (∑ i : I_S, (coeff (Sum.inr i) : ℝ) • (-c i.val)) = g := by
    rw [Fintype.sum_sum_type] at hcoeff
    simpa [w, Nonneg.coe_smul] using hcoeff
  let μ : ι → ℝ := fun i ↦ if h : ⟪c i, x₀⟫_ℝ = d i then (coeff (Sum.inr ⟨i, h⟩) : ℝ) else 0
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    dsimp only [μ]; split_ifs with h
    · exact (coeff (Sum.inr ⟨i, h⟩)).val_nonneg
    · exact le_rfl
  have hμ_comp : ∀ i, μ i * (⟪c i, x₀⟫_ℝ - d i) = 0 := fun i ↦ by
    dsimp only [μ]; split_ifs with h <;> simp [h]
  have hsum_μ : ∑ i : ι, μ i • c i = ∑ i : I_S, (coeff (Sum.inr i) : ℝ) • c i.val := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ ⟪c i, x₀⟫_ℝ = d i)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ ⟪c i, x₀⟫_ℝ = d i), μ i • c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [μ, (Finset.mem_filter.1 hi).2]
    rw [hzero, add_zero]
    symm
    calc ∑ i : I_S, (coeff (Sum.inr i) : ℝ) • c i.val
        = ∑ i : I_S, μ i.val • c i.val := Finset.sum_congr rfl fun i _ ↦ by simp [μ, i.property]
      _ = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ⟪c i, x₀⟫_ℝ = d i), μ i • c i :=
          (Finset.sum_subtype (Finset.univ.filter (fun i : ι ↦ ⟪c i, x₀⟫_ℝ = d i))
            (p := fun i : ι ↦ ⟪c i, x₀⟫_ℝ = d i) (fun i ↦ by simp) (fun i ↦ μ i • c i)).symm
  have hdecomp : g + ∑ i : ι, μ i • c i = - ∑ j : I_X, (coeff (Sum.inl j) : ℝ) • u j := by
    rw [hsum_μ, ← hsum_g]
    simp only [smul_neg, Finset.sum_neg_distrib]
    abel
  have hvi : ∀ y ∈ X, 0 ≤ ⟪g + ∑ i, μ i • c i, y - x₀⟫_ℝ := by
    intro y hy
    rw [hdecomp, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [real_inner_smul_left, hu_inner]
    have hval : (a j.val).contLinear (y - x₀) = a j.val y := by
      have hv := (a j.val).contLinear_apply_vsub y x₀
      rw [vsub_eq_sub, vsub_eq_sub, j.property, sub_zero] at hv
      exact hv
    rw [hval]
    have hyj : a j.val y ≤ 0 := by rw [hXeq] at hy; exact hy j.val
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (coeff (Sum.inl j)).val_nonneg hyj)
  have hproj :
      x₀ = GameTheory.hilbertProjection X ⟨x₀, hx₀.1⟩ hX.isClosed.isComplete hX.convex
        (x₀ - (g + ∑ i, μ i • c i)) := by
    rw [GameTheory.eq_hilbertProjection_iff ⟨x₀, hx₀.1⟩ hX.isClosed.isComplete hX.convex]
    refine ⟨hx₀.1, fun y hy ↦ ?_⟩
    rw [sub_sub_cancel_left, inner_neg_left, neg_nonpos]
    exact hvi y hy
  exact ⟨μ, hμ_nonneg, hμ_comp, hvi, hproj⟩

/-- Sign-flipped lower-bound corollary of `exists_kkt_multipliers_of_isLocalMinOn_polyhedron` for
constraints of the form `b i - ⟪a i, x⟫_ℝ ≤ 0` (i.e., `b i ≤ ⟪a i, x⟫_ℝ`). -/
theorem exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {X : Set E} (hX : TauCeti.IsConvexPolyhedron X)
    (a : ι → E) (b : ι → ℝ) {F : E → ℝ} {x₀ g : E}
    (hx₀ : x₀ ∈ X ∩ {x | ∀ i : ι, b i - ⟪a i, x⟫_ℝ ≤ 0})
    (hmin : IsLocalMinOn F (X ∩ {x | ∀ i : ι, b i - ⟪a i, x⟫_ℝ ≤ 0}) x₀)
    (hgrad : HasGradientAt F g x₀) :
    ∃ lam : ι → ℝ,
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, lam i * (b i - ⟪a i, x₀⟫_ℝ) = 0) ∧
      (∀ y ∈ X, 0 ≤ ⟪g - ∑ i, lam i • a i, y - x₀⟫_ℝ) ∧
      x₀ = GameTheory.hilbertProjection X ⟨x₀, hx₀.1⟩ hX.isClosed.isComplete hX.convex
        (x₀ - (g - ∑ i, lam i • a i)) := by
  have hS :
      (X ∩ {x | ∀ i : ι, b i - ⟪a i, x⟫_ℝ ≤ 0}) =
        (X ∩ {x | ∀ i : ι, ⟪-a i, x⟫_ℝ ≤ -b i}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_neg_left, sub_nonpos, neg_le_neg_iff]
  rw [hS] at hx₀ hmin
  obtain ⟨lam, hnonneg, hcomp, hvi, hproj⟩ :=
    exists_kkt_multipliers_of_isLocalMinOn_polyhedron hX (fun i ↦ -a i) (fun i ↦ -b i)
      hx₀ hmin hgrad
  have hsum : g + ∑ i : ι, lam i • (-a i) = g - ∑ i : ι, lam i • a i := by
    simp only [smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hsum] at hvi hproj
  refine ⟨lam, hnonneg, fun i ↦ ?_, hvi, hproj⟩
  simpa [inner_neg_left, sub_neg_eq_add, add_comm, sub_eq_add_neg] using hcomp i

end PolyhedralKKT

/-! ### One-Dimensional Piecewise-$C^1$ Clarke Bounds and Second-Order Taylor Remainder -/

section PiecewiseC1Clarke

/-- A continuous scalar function `φ : ℝ → ℝ` whose derivative exists outside a finite set `S` and
is uniformly bounded by `M ≥ 0` is globally `M`-Lipschitz. -/
theorem lipschitzWith_of_continuous_of_deriv_le_outside_finite {φ : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hφ : Continuous φ) (hS : S.Finite) (hM : 0 ≤ M)
    (hderiv : ∀ t ∉ S, ∃ d : ℝ, HasDerivAt φ d t ∧ |d| ≤ M) :
    LipschitzWith (Real.toNNReal M) φ := by
  classical
  have hordered : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (hS.inter_of_left (Set.Ioo a b)).toFinset.card = n → |φ b - φ a| ≤ M * (b - a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · by_cases hempty : (S ∩ Set.Ioo a b).Nonempty
        · obtain ⟨s, hsS, has, hsb⟩ := hempty
          have hsubL :
              (hS.inter_of_left (Set.Ioo a s)).toFinset ⊂
                (hS.inter_of_left (Set.Ioo a b)).toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨s, (Set.Finite.mem_toFinset _).2 ⟨hsS, has, hsb⟩,
                fun hsL ↦ lt_irrefl s ((Set.Finite.mem_toFinset _).1 hsL).2.2⟩
            · intro u hu
              rcases (Set.Finite.mem_toFinset _).1 hu with ⟨huS, hau, hus⟩
              exact (Set.Finite.mem_toFinset _).2 ⟨huS, hau, hus.trans hsb⟩
          have hsubR :
              (hS.inter_of_left (Set.Ioo s b)).toFinset ⊂
                (hS.inter_of_left (Set.Ioo a b)).toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨s, (Set.Finite.mem_toFinset _).2 ⟨hsS, has, hsb⟩,
                fun hsR ↦ lt_irrefl s ((Set.Finite.mem_toFinset _).1 hsR).2.1⟩
            · intro u hu
              rcases (Set.Finite.mem_toFinset _).1 hu with ⟨huS, hsu, hub⟩
              exact (Set.Finite.mem_toFinset _).2 ⟨huS, has.trans hsu, hub⟩
          have hL := ih _ (hcard ▸ Finset.card_lt_card hsubL) a s has.le rfl
          have hR := ih _ (hcard ▸ Finset.card_lt_card hsubR) s b hsb.le rfl
          calc |φ b - φ a|
              = |(φ b - φ s) + (φ s - φ a)| := by ring_nf
            _ ≤ |φ b - φ s| + |φ s - φ a| := abs_add_le _ _
            _ ≤ M * (b - s) + M * (s - a) := add_le_add hR hL
            _ = M * (b - a) := by ring
        · have hdisj : ∀ t ∈ Set.Ioo a b, t ∉ S := fun t ht htS ↦ hempty ⟨t, htS, ht⟩
          have hdiff : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (deriv φ t) t := fun t ht ↦ by
            obtain ⟨d, hd, _⟩ := hderiv t (hdisj t ht)
            simpa [hd.deriv] using hd
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt hφ.continuousOn hdiff
          obtain ⟨d, hd, hdM⟩ := hderiv c (hdisj c hc)
          have hdeq : d = (φ b - φ a) / (b - a) := hd.deriv.symm.trans hslope
          rw [hdeq, abs_div, abs_of_pos (sub_pos.2 hlt), div_le_iff₀ (sub_pos.2 hlt)] at hdM
          exact hdM
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal M hM, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm (φ x) (φ y), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact hordered _ x y hxy rfl
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    exact hordered _ y x hyx rfl

/-- If `φ : ℝ → ℝ` is globally `K`-Lipschitz, then every Clarke subgradient `ξ ∈ clarkeSubdiff φ t`
satisfies `|ξ 1| ≤ (K : ℝ)`. -/
theorem abs_apply_one_le_of_mem_clarkeSubdiff_of_lipschitzWith {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) (t : ℝ) {ξ : ℝ →L[ℝ] ℝ} (hξ : ξ ∈ clarkeSubdiff φ t) :
    |ξ 1| ≤ (K : ℝ) := by
  have hloc : IsLocallyLipschitzWithAt (K : ℝ) φ t :=
    isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, Filter.univ_mem, hφ.lipschitzOnWith⟩
  have hnorm : ‖ξ‖ ≤ (K : ℝ) := hloc.norm_le_of_mem_clarkeSubdiff hξ
  simpa [Real.norm_eq_abs] using (ξ.le_opNorm (1 : ℝ)).trans (by simpa using hnorm)

private lemma hasStrictDerivAt_of_hasDerivAt_of_continuousAt {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ContinuousAt g c) : HasStrictDerivAt f (g c) c := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hg.eventually (Metric.ball_mem_nhds (g c) hε))
  have hcont_f : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hmem : Metric.ball c δ ×ˢ Metric.ball c δ ∈ 𝓝 (c, c) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (Metric.ball_mem_nhds c hδ) (Metric.ball_mem_nhds c hδ)
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hlt : min y x < max y x := min_lt_max.2 hne.symm
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt hcont_f.continuousOn
      (fun u _ ↦ hf u)
    have hzx : |z - c| < δ := by
      have hx' : |x - c| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hy' : |y - c| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      rw [abs_lt] at hx' hy' ⊢
      rcases le_total y x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · rw [min_eq_right hle, max_eq_left hle] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hgz : |g z - g c| < ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball (by simpa [Real.dist_eq] using hzx)
    have hfdiff : f x - f y = g z * (x - y) := by
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · rw [min_eq_right hxy.le, max_eq_left hxy.le] at hslope
        have hmul := (eq_div_iff (sub_ne_zero.2 hxy.ne')).1 hslope
        linarith
      · rw [min_eq_left hyx.le, max_eq_right hyx.le] at hslope
        exact ((eq_div_iff (sub_ne_zero.2 hyx.ne')).1 hslope).symm
    change |f x - f y - (x - y) * g c| ≤ ε * |x - y|
    rw [hfdiff, show g z * (x - y) - (x - y) * g c = (g z - g c) * (x - y) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hgz.le (abs_nonneg _)

private lemma hasStrictDerivAt_sub_mul_of_isLocallyLipschitzAt {g : ℝ → ℝ} {c : ℝ}
    (hg : IsLocallyLipschitzAt g c) :
    HasStrictDerivAt (fun s : ℝ ↦ (s - c) * g s) (g c) c := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hg
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 hU
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt, HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let r : ℝ := min r₀ (ε / (2 * (K + 1)))
  have hr : 0 < r := lt_min hr₀ (div_pos hε (by positivity))
  have hmem : Metric.ball c r ×ˢ Metric.ball c r ∈ 𝓝 (c, c) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (Metric.ball_mem_nhds c hr) (Metric.ball_mem_nhds c hr)
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hxU : x ∈ U := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hyU : y ∈ U := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hcU : c ∈ U := hball₀ (Metric.mem_ball_self hr₀)
  have hx_lt : |x - c| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hy_lt : |y - c| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  have hxy_lip : |g x - g y| ≤ K * |x - y| := by simpa [Real.norm_eq_abs] using hlip x hxU y hyU
  have hyc_lip : |g y - g c| ≤ K * |y - c| := by simpa [Real.norm_eq_abs] using hlip y hyU c hcU
  have hid : (x - c) * g x - (y - c) * g y - (x - y) * g c =
      (x - c) * (g x - g y) + (g y - g c) * (x - y) := by ring
  change |(x - c) * g x - (y - c) * g y - (x - y) * g c| ≤ ε * |x - y|
  rw [hid]
  have hkr : 2 * K * r ≤ ε := by
    have hrle : r ≤ ε / (2 * (K + 1)) := min_le_right _ _
    have h1 : 2 * K * r ≤ 2 * (K + 1) * (ε / (2 * (K + 1))) := by nlinarith [hr.le]
    have h2 : 2 * (K + 1) * (ε / (2 * (K + 1))) = ε := by field_simp
    linarith
  calc |(x - c) * (g x - g y) + (g y - g c) * (x - y)|
      ≤ |(x - c) * (g x - g y)| + |(g y - g c) * (x - y)| := abs_add_le _ _
    _ = |x - c| * |g x - g y| + |g y - g c| * |x - y| := by rw [abs_mul, abs_mul]
    _ ≤ r * (K * |x - y|) + (K * r) * |x - y| := add_le_add
        (mul_le_mul hx_lt.le hxy_lip (abs_nonneg _) hr.le)
        (mul_le_mul (hyc_lip.trans (mul_le_mul_of_nonneg_left hy_lt.le hK0)) le_rfl
          (abs_nonneg _) (mul_nonneg hK0 hr.le))
    _ = (2 * K * r) * |x - y| := by ring
    _ ≤ ε * |x - y| := mul_le_mul_of_nonneg_right hkr (abs_nonneg _)

private lemma isLocallyLipschitzAt_smul {g : ℝ → ℝ} {c : ℝ} (a : ℝ)
    (hg : IsLocallyLipschitzAt g c) : IsLocallyLipschitzAt (a • g) c := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hg
  refine ⟨|a| * K, mul_nonneg (abs_nonneg a) hK0, U, hU, fun x hx y hy ↦ ?_⟩
  change |a * g x - a * g y| ≤ (|a| * K) * ‖x - y‖
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip x hx y hy) (abs_nonneg a)

/-- **Nonsmooth second-order Clarke Taylor remainder theorem**: if `f : ℝ → ℝ` is differentiable
everywhere with derivative `g` (`∀ t, HasDerivAt f (g t) t`), `g` is locally Lipschitz at every
point of `segment ℝ t₀ t`, and `t ≠ t₀`, then there exist `c ∈ openSegment ℝ t₀ t` and
`ξ ∈ clarkeSubdiff g c` such that
`f t = f t₀ + g t₀ * (t - t₀) + (ξ 1 / 2) * (t - t₀) ^ 2`. -/
theorem exists_clarkeSubdiff_second_order_remainder {f g : ℝ → ℝ} {t₀ t : ℝ}
    (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ z ∈ segment ℝ t₀ t, IsLocallyLipschitzAt g z)
    (ht : t ≠ t₀) :
    ∃ c ∈ openSegment ℝ t₀ t, ∃ ξ ∈ clarkeSubdiff g c,
      f t = f t₀ + g t₀ * (t - t₀) + (ξ 1 / 2) * (t - t₀) ^ 2 := by
  have hsq_ne : (t - t₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 ht)
  let A : ℝ := (f t - f t₀ - g t₀ * (t - t₀)) / (t - t₀) ^ 2
  let φ : ℝ → ℝ := fun s ↦ f t - f s - g s * (t - s) - A * (t - s) ^ 2
  have hφ_t₀ : φ t₀ = 0 := by dsimp only [φ, A]; rw [div_mul_cancel₀ _ hsq_ne]; ring
  have hφ_t : φ t = 0 := by simp [φ]
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hf s).continuousAt
  have hφ_cont : ContinuousOn φ (Set.Icc (min t₀ t) (max t₀ t)) := fun s hs ↦ by
    have hg_cont : ContinuousAt g s := (hg s (by rwa [segment_eq_Icc'])).continuousAt
    exact (((continuousAt_const.sub hf_cont.continuousAt).sub
      (hg_cont.mul (continuousAt_const.sub continuousAt_id))).sub
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))).continuousWithinAt
  have hlt : min t₀ t < max t₀ t := min_lt_max.2 ht.symm
  have hφ_end : φ (min t₀ t) = φ (max t₀ t) := by
    rcases lt_or_gt_of_ne ht with hlt' | hgt'
    · rw [min_eq_right hlt'.le, max_eq_left hlt'.le, hφ_t, hφ_t₀]
    · rw [min_eq_left hgt'.le, max_eq_right hgt'.le, hφ_t₀, hφ_t]
  obtain ⟨c, hc_ioo, hc_extr⟩ := exists_isLocalExtr_Ioo hlt hφ_cont hφ_end
  have hc_open : c ∈ openSegment ℝ t₀ t := by rwa [openSegment_eq_Ioo' ht.symm]
  have hc_lip : IsLocallyLipschitzAt g c := hg c (openSegment_subset_segment ℝ t₀ t hc_open)
  have hct_ne : t - c ≠ 0 := by
    intro heq
    have hct : c = t := (sub_eq_zero.1 heq).symm
    rcases hc_ioo with ⟨h1, h2⟩
    rw [hct] at h1 h2
    rcases lt_or_gt_of_ne ht with hlt' | hgt'
    · rw [min_eq_right hlt'.le] at h1; exact lt_irrefl t h1
    · rw [max_eq_right hgt'.le] at h2; exact lt_irrefl t h2
  let ψ : ℝ → ℝ := fun s ↦ f t - f s - A * (t - s) ^ 2 + (s - c) * g s
  have hψ_strict : HasStrictDerivAt ψ (2 * A * (t - c)) c := by
    have h1 : HasStrictDerivAt (fun s : ℝ ↦ f t - f s) (-g c) c :=
      (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hf hc_lip.continuousAt).const_sub (f t)
    have h2 : HasStrictDerivAt (fun s : ℝ ↦ A * (t - s) ^ 2) (-(2 * A * (t - c))) c := by
      have hsub : HasStrictDerivAt (fun s : ℝ ↦ t - s) (-1) c :=
        (hasStrictDerivAt_id c).const_sub t
      have hpow := (hsub.pow 2).const_mul A
      convert hpow using 1
      ring
    have h3 : HasStrictDerivAt (fun s : ℝ ↦ (s - c) * g s) (g c) c :=
      hasStrictDerivAt_sub_mul_of_isLocallyLipschitzAt hc_lip
    convert (h1.sub h2).add h3 using 1
    ring
  have hφ_eq : φ = ψ + (-(t - c)) • g := by
    ext s
    change f t - f s - g s * (t - s) - A * (t - s) ^ 2 =
      (f t - f s - A * (t - s) ^ 2 + (s - c) * g s) + (-(t - c)) * g s
    ring
  have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ clarkeSubdiff φ c :=
    zero_mem_clarkeSubdiff_of_isLocalExtr hc_extr
  obtain ⟨K_s, hK_s⟩ := isLocallyLipschitzAt_smul (-(t - c)) hc_lip
  have hclarke_le :
      (-(2 * A * (t - c))) • ContinuousLinearMap.id ℝ ℝ ∈
        clarkeSubdiff ((-(t - c)) • g) c := by
    rw [mem_clarkeSubdiff_iff]
    intro v
    have h0v : (0 : EReal) ≤ clarkeDirDeriv φ c v := by
      simpa using (mem_clarkeSubdiff_iff.1 h0_mem) v
    have hadd :
        clarkeDirDeriv φ c v ≤
          clarkeDirDeriv ψ c v + clarkeDirDeriv ((-(t - c)) • g) c v := by
      rw [hφ_eq]
      exact clarkeDirDeriv_add_le (.inr ⟨K_s, hK_s⟩) v
    have hψ_dir : clarkeDirDeriv ψ c v = ((2 * A * (t - c) * v : ℝ) : EReal) := by
      simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using
        hψ_strict.hasStrictFDerivAt.clarkeDirDeriv_eq v
    have hcomb := h0v.trans hadd
    rw [hψ_dir, ← hK_s.coe_toReal_clarkeDirDeriv v, ← EReal.coe_add] at hcomb
    have hreal : 0 ≤ 2 * A * (t - c) * v + (clarkeDirDeriv ((-(t - c)) • g) c v).toReal :=
      EReal.coe_le_coe_iff.1 hcomb
    rw [← hK_s.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
    change (-(2 * A * (t - c))) * v ≤ (clarkeDirDeriv ((-(t - c)) • g) c v).toReal
    linarith
  rw [clarkeSubdiff_smul hc_lip (-(t - c))] at hclarke_le
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hclarke_le
  have hξ1 : ξ 1 = 2 * A := by
    have hval := DFunLike.congr_fun hξ_eq (1 : ℝ)
    change (-(t - c)) * ξ 1 = -(2 * A * (t - c)) * 1 at hval
    exact mul_left_cancel₀ (neg_ne_zero.2 hct_ne) (by linarith)
  refine ⟨c, hc_open, ξ, hξ_mem, ?_⟩
  rw [hξ1, show 2 * A / 2 = A by ring]
  dsimp only [A]
  rw [div_mul_cancel₀ _ hsq_ne]
  ring

end PiecewiseC1Clarke

/-! ### Concrete Polyhedral KKT and Piecewise-$C^1$ Clarke Witnesses -/

section Witnesses

/-- Concrete polyhedral KKT and feasible-direction witness on `EuclideanSpace ℝ (Fin 2)`: on the
nonnegative orthant `X = {x | 0 ≤ x 0 ∧ 0 ≤ x 1}` intersected with the halfspace
`⟪(1, 1), x⟫_ℝ ≤ 1`, the linear objective `F x = ⟪(-1, -2), x⟫_ℝ` is minimized at `x₀ = (0, 1)`,
with active feasible direction `(1, -1) ∈ feasibleDirCone X x₀`, infeasible direction
`(-1, 0) ∉ feasibleDirCone X x₀`, and positive KKT multiplier `0 < μ 0` solving the
projected-gradient equation on `X`. -/
theorem exists_kkt_witness_simplex_fin2 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    TauCeti.IsConvexPolyhedron X ∧
      WithLp.toLp 2 ![1, -1] ∈ feasibleDirCone X x₀ ∧
      WithLp.toLp 2 ![-1, 0] ∉ feasibleDirCone X x₀ ∧
      ∃ (hX : TauCeti.IsConvexPolyhedron X)
        (hx₀ : x₀ ∈ X ∩ {x | ∀ i : Fin 1, ⟪c i, x⟫_ℝ ≤ d i})
        (μ : Fin 1 → ℝ),
        0 < μ 0 ∧
        (∀ i, 0 ≤ μ i) ∧
        (∀ i, μ i * (⟪c i, x₀⟫_ℝ - d i) = 0) ∧
        (∀ y ∈ X, 0 ≤ ⟪g + ∑ i, μ i • c i, y - x₀⟫_ℝ) ∧
        x₀ = GameTheory.hilbertProjection X ⟨x₀, hx₀.1⟩ hX.isClosed.isComplete hX.convex
          (x₀ - (g + ∑ i, μ i • c i)) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let d : Fin 1 → ℝ := fun _ ↦ 1
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hX : TauCeti.IsConvexPolyhedron X := by
    let a : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun i ↦
      (innerSL ℝ (-(EuclideanSpace.single i (1 : ℝ)))).toContinuousAffineMap
    have hXeq : X = {x | ∀ i : Fin 2, a i x ≤ 0} := by
      ext x
      simp only [X, a, Set.mem_ofPred_eq, Fin.forall_fin_two,
        ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply, inner_neg_left,
        EuclideanSpace.inner_single_left, one_mul, conj_trivial, neg_nonpos]
    rw [hXeq]
    exact TauCeti.isConvexPolyhedron_setOf_forall a
  have hdir_in : WithLp.toLp 2 ![1, -1] ∈ feasibleDirCone X x₀ := by
    refine ⟨1, one_pos, ?_⟩
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    change 0 ≤ (x₀ + (1 : ℝ) • v) 0 ∧ 0 ≤ (x₀ + (1 : ℝ) • v) 1
    simp [x₀, v]
  have hdir_out : WithLp.toLp 2 ![-1, 0] ∉ feasibleDirCone X x₀ := by
    rintro ⟨α, hα, hmem⟩
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have h0 : 0 ≤ (x₀ + α • v) 0 := hmem.1
    change 0 ≤ (0 : ℝ) + α * (-1) at h0
    linarith
  have hinner_c : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪c 0, x⟫_ℝ = x 0 + x 1 := fun x ↦ by
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hinner_g : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪g, x⟫_ℝ = -x 0 - 2 * x 1 := fun x ↦ by
    simp [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  have hx₀ : x₀ ∈ X ∩ {x | ∀ i : Fin 1, ⟪c i, x⟫_ℝ ≤ d i} := by
    refine ⟨⟨by simp [x₀], by simp [x₀]⟩, fun i ↦ ?_⟩
    fin_cases i; rw [hinner_c]; simp [x₀, d]
  have hmin : IsLocalMinOn (fun x ↦ ⟪g, x⟫_ℝ) (X ∩ {x | ∀ i : Fin 1, ⟪c i, x⟫_ℝ ≤ d i}) x₀ :=
    eventually_nhdsWithin_of_forall fun y ⟨hyX, hyc⟩ ↦ by
      have hyc0 : y 0 + y 1 ≤ 1 := by simpa [hinner_c, d] using hyc 0
      have hy0 : 0 ≤ y 0 := hyX.1
      change ⟪g, x₀⟫_ℝ ≤ ⟪g, y⟫_ℝ
      rw [hinner_g, hinner_g]; change -0 - 2 * 1 ≤ -y 0 - 2 * y 1; linarith
  have hgrad : HasGradientAt (fun x ↦ ⟪g, x⟫_ℝ) g x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) g).hasFDerivAt
  obtain ⟨μ, hnonneg, hcomp, hvi, hproj⟩ :=
    exists_kkt_multipliers_of_isLocalMinOn_polyhedron hX c d hx₀ hmin hgrad
  have hμ_pos : 0 < μ 0 := by
    have htest := hvi (WithLp.toLp 2 ![0, 2]) ⟨by simp, by norm_num⟩
    have hval : ⟪g + ∑ i : Fin 1, μ i • c i, WithLp.toLp 2 ![0, 2] - x₀⟫_ℝ = -2 + μ 0 := by
      rw [Fin.sum_univ_one, inner_add_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
        hinner_g, hinner_g, hinner_c, hinner_c]
      simp [x₀]; ring
    linarith
  exact ⟨hX, hdir_in, hdir_out, hX, hx₀, μ, hμ_pos, hnonneg, hcomp, hvi, hproj⟩

/-- Concrete piecewise-$C^1$ Clarke bound and second-order remainder witness on `ℝ`: for
`f t = t * |t| / 2` and `g t = |t|`, `g` is globally `1`-Lipschitz via
`lipschitzWith_of_continuous_of_deriv_le_outside_finite` (exception set `{0}`), every
`ξ ∈ clarkeSubdiff g t` satisfies `|ξ 1| ≤ 1`, and on `[-1, 1]` the second-order Clarke Taylor
remainder holds at some `c ∈ openSegment ℝ (-1) 1` with `ξ ∈ clarkeSubdiff g c` satisfying
`ξ 1 = -1 / 2` (which necessarily occurs at the nonsmooth kink `c = 0`, separating Clarke
subgradients from classical derivatives `±1` at all `c ≠ 0`). -/
theorem exists_piecewiseC1_clarke_remainder_witness :
    LipschitzWith 1 (fun t : ℝ ↦ |t|) ∧
      (∀ (t : ℝ) (ξ : ℝ →L[ℝ] ℝ), ξ ∈ clarkeSubdiff (fun s : ℝ ↦ |s|) t → |ξ 1| ≤ 1) ∧
      ∃ c ∈ openSegment ℝ (-1 : ℝ) 1, ∃ ξ ∈ clarkeSubdiff (fun s : ℝ ↦ |s|) c,
        (1 : ℝ) * |(1 : ℝ)| / 2 =
          (-1 : ℝ) * |(-1 : ℝ)| / 2 + |(-1 : ℝ)| * (1 - (-1 : ℝ)) +
            (ξ 1 / 2) * (1 - (-1 : ℝ)) ^ 2 ∧
        ξ 1 = -1 / 2 ∧ |ξ 1| ≤ 1 := by
  have hlip_raw : LipschitzWith (Real.toNNReal 1) (fun t : ℝ ↦ |t|) := by
    refine lipschitzWith_of_continuous_of_deriv_le_outside_finite continuous_abs
      (Set.finite_singleton 0) zero_le_one fun t ht ↦ ?_
    rcases lt_or_gt_of_ne (by simpa using ht : t ≠ 0) with hlt | hgt
    · refine ⟨-1, (hasDerivAt_id t).neg.congr_of_eventuallyEq ?_, by norm_num⟩
      filter_upwards [gt_mem_nhds hlt] with s hs; exact abs_of_neg hs
    · refine ⟨1, (hasDerivAt_id t).congr_of_eventuallyEq ?_, by norm_num⟩
      filter_upwards [lt_mem_nhds hgt] with s hs; exact abs_of_pos hs
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ |t|) := by simpa using hlip_raw
  have hbd : ∀ (t : ℝ) (ξ : ℝ →L[ℝ] ℝ), ξ ∈ clarkeSubdiff (fun s : ℝ ↦ |s|) t → |ξ 1| ≤ 1 :=
    fun t ξ hξ ↦ by simpa using abs_apply_one_le_of_mem_clarkeSubdiff_of_lipschitzWith hlip t hξ
  have hf_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u * |u| / 2) |s| s := fun s ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · have hloc : (fun u : ℝ ↦ u * |u| / 2) =ᶠ[𝓝 s] (fun u : ℝ ↦ -(u ^ 2 / 2)) := by
        filter_upwards [gt_mem_nhds hlt] with u hu; rw [abs_of_neg hu]; ring
      have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-s) s := by
        convert ((hasDerivAt_pow 2 s).div_const 2).neg using 1; ring
      rw [abs_of_neg hlt]; exact hd.congr_of_eventuallyEq hloc
    · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Continuous (fun t : ℝ ↦ |t| / 2) := continuous_abs.div_const 2
      have h0 : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hcont.tendsto (0 : ℝ)
      refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ)] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [zero_add, zero_mul, zero_div, sub_zero, smul_eq_mul]
      field_simp
    · have hloc : (fun u : ℝ ↦ u * |u| / 2) =ᶠ[𝓝 s] (fun u : ℝ ↦ u ^ 2 / 2) := by
        filter_upwards [lt_mem_nhds hgt] with u hu; rw [abs_of_pos hu]; ring
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      rw [abs_of_pos hgt]; exact hd.congr_of_eventuallyEq hloc
  have hg_lip : ∀ z ∈ segment ℝ (-1 : ℝ) 1, IsLocallyLipschitzAt (fun s : ℝ ↦ |s|) z := fun z _ ↦
    ⟨1, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, Filter.univ_mem, hlip.lipschitzOnWith⟩⟩
  obtain ⟨c, hc, ξ, hξ, hrem⟩ :=
    exists_clarkeSubdiff_second_order_remainder hf_deriv hg_lip (by norm_num : (1 : ℝ) ≠ -1)
  have hξ_val : ξ 1 = -1 / 2 := by norm_num at hrem; linarith
  exact ⟨hlip, hbd, c, hc, ξ, hξ, hrem, hξ_val, hbd c ξ hξ⟩

end Witnesses

end VariationalAnalysis
