module

public import PaperLib.Geometry.Convex.PolyhedralFan.SimplicialCoordinates
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Wall-Crossing Criterion for Polytopality of Simplicial Fans

Wall-crossing polytopality criterion for a complete simplicial polyhedral fan `Δ` in a
finite-dimensional real inner product space, under standard Lean axioms.

## References

* Filip D. Jevtić, Rade T. Živaljević, *Bier spheres of extremal volume and generalized
  permutohedra*, arXiv:2108.00618 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex.PolyhedralFan

/-! ### 1. H-polyhedron from ray generators -/

section FacetPolyhedron
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed `H`-polyhedron `{x : E | ∀ i, ⟪v i, x⟫ ≤ h i}`. -/
def facetPolyhedron (v : ι → E) (h : ι → ℝ) : Set E := {x : E | ∀ i, ⟪v i, x⟫ ≤ h i}

/-- Definitional unfolding of `facetPolyhedron`. -/
theorem facetPolyhedron_def (v : ι → E) (h : ι → ℝ) :
    facetPolyhedron v h = {x : E | ∀ i, ⟪v i, x⟫ ≤ h i} := by rfl

/-- Membership characterization for `facetPolyhedron`. -/
@[simp, grind =]
theorem mem_facetPolyhedron_iff {v : ι → E} {h : ι → ℝ} {x : E} :
    x ∈ facetPolyhedron v h ↔ ∀ i, ⟪v i, x⟫ ≤ h i := by rfl

/-- `facetPolyhedron v h` is convex. -/
theorem convex_facetPolyhedron (v : ι → E) (h : ι → ℝ) : Convex ℝ (facetPolyhedron v h) := by
  intro x hx y hy a b ha hb hab i; rw [mem_facetPolyhedron_iff] at hx hy
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪v i, x⟫ + b * ⟪v i, y⟫ ≤ a * h i + b * h i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = h i := by rw [← add_mul, hab, one_mul]

/-- `facetPolyhedron v h` is closed. -/
theorem isClosed_facetPolyhedron (v : ι → E) (h : ι → ℝ) : IsClosed (facetPolyhedron v h) := by
  rw [show facetPolyhedron v h = ⋂ i : ι, {x : E | ⟪v i, x⟫ ≤ h i} by ext x; simp]
  exact isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- For finitely many nonzero `v i`, `interior (facetPolyhedron v h)` is the strict locus. -/
theorem mem_interior_facetPolyhedron_iff [Finite ι] {v : ι → E} (hv : ∀ i, v i ≠ 0)
    (h : ι → ℝ) {x : E} : x ∈ interior (facetPolyhedron v h) ↔ ∀ i, ⟪v i, x⟫ < h i := by
  refine ⟨fun hx i ↦ lt_of_le_of_ne (mem_facetPolyhedron_iff.mp (interior_subset hx) i)
      fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let t : ℝ := r / (2 * (‖v i‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
    have hpt : x + t • v i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (v i)]
    have hm := mem_facetPolyhedron_iff.mp (interior_subset (hball hpt)) i
    rw [inner_add_right, real_inner_smul_right, heq] at hm
    linarith [mul_pos ht (real_inner_self_pos.mpr (hv i))]
  · let U : Set E := ⋂ i : ι, {y : E | ⟪v i, y⟫ < h i}
    have hU : IsOpen U := isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
    exact interior_maximal (fun y hy ↦ mem_facetPolyhedron_iff.mpr fun i ↦
      (mem_iInter.mp hy i : ⟪v i, y⟫ < h i).le) hU (mem_iInter.mpr hlt)

/-- The origin lies in `interior (facetPolyhedron v h)` iff every height `h i` is positive. -/
theorem zero_mem_interior_facetPolyhedron_iff [Finite ι] {v : ι → E} (hv : ∀ i, v i ≠ 0)
    (h : ι → ℝ) : (0 : E) ∈ interior (facetPolyhedron v h) ↔ ∀ i, 0 < h i := by
  simpa using mem_interior_facetPolyhedron_iff hv h (x := (0 : E))

end FacetPolyhedron

/-! ### 2. Chambers, chamber vertices, and adjacent chambers -/

section Chambers
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A cone `σ ∈ Δ.cones` is a **chamber** if `finrank (span ℝ σ) = finrank E`. -/
def IsChamber (Δ : PolyhedralFan E) (σ : PointedCone ℝ E) : Prop :=
  σ ∈ Δ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) = Module.finrank ℝ E

/-- Definitional unfolding of `IsChamber`. -/
theorem isChamber_def (Δ : PolyhedralFan E) (σ : PointedCone ℝ E) : Δ.IsChamber σ =
    (σ ∈ Δ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) = Module.finrank ℝ E) := by
  rfl

/-- Characterization of `IsChamber`. -/
@[simp, grind =]
theorem isChamber_iff {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} : Δ.IsChamber σ ↔
    σ ∈ Δ.cones ∧ Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) = Module.finrank ℝ E := by
  rfl

/-- Every chamber of `Δ` belongs to `Δ.cones`. -/
theorem IsChamber.mem_cones {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) :
    σ ∈ Δ.cones := hσ.1

/-- The linear span of a chamber has dimension `Module.finrank ℝ E`. -/
theorem IsChamber.finrank_span {Δ : PolyhedralFan E} {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) = Module.finrank ℝ E := hσ.2

private lemma span_cone_eq_span_activeRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} (hσ : σ ∈ Δ.cones) :
    Submodule.span ℝ (σ : Set E) =
      Submodule.span ℝ (Set.range fun i : activeRays v σ ↦ v i.val) := by
  have hr : v '' {i | v i ∈ σ} = Set.range fun i : activeRays v σ ↦ v i.val := by
    ext y; simp [mem_activeRays_iff]
  conv_lhs => rw [hv.cone_eq_hull hσ]
  rw [Submodule.span_span_of_tower (Nonneg ℝ) ℝ _, hr]

private lemma finrank_span_eq_card_activeRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set E)) = (activeRays v σ).card := by
  rw [span_cone_eq_span_activeRays hv hσ]
  simpa using Module.finrank_eq_card_basis
    (Module.Basis.span (hv.linearIndependent_activeRays hSimp hσ))

/-- In a simplicial fan with ray generators `v`, `σ` is a chamber iff `σ ∈ Δ.cones` and
`(activeRays v σ).card = Module.finrank ℝ E`. -/
theorem isChamber_iff_card_activeRays {ι : Type*} [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} :
    Δ.IsChamber σ ↔ σ ∈ Δ.cones ∧ (activeRays v σ).card = Module.finrank ℝ E :=
  isChamber_iff.trans
    (and_congr_right fun hσ ↦ by rw [finrank_span_eq_card_activeRays hSimp hv hσ])

/-- The `ℝ`-basis of `E` formed by `{v i | i ∈ activeRays v σ}` for a chamber `σ`. -/
noncomputable def chamberBasis {ι : Type*} [Module.Finite ℝ E] [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : Δ.IsChamber σ) : Module.Basis (activeRays v σ) ℝ E :=
  Module.Basis.mk (hv.linearIndependent_activeRays hSimp hσ.1) <| by
    rw [← span_cone_eq_span_activeRays hv hσ.1]; exact (Submodule.eq_top_of_finrank_eq hσ.2).ge

/-- Evaluating `chamberBasis` at an active ray index returns `v i.1`. -/
@[simp]
theorem chamberBasis_apply {ι : Type*} [Module.Finite ℝ E] [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : Δ.IsChamber σ) (i : activeRays v σ) : chamberBasis hSimp hv hσ i = v i.val := by
  simp [chamberBasis]

end Chambers

section Vertex
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- Existence and uniqueness of the dual chamber vertex `x` with `⟪v i, x⟫ = h i` on `σ`. -/
theorem existsUnique_chamberVertex {Δ : PolyhedralFan E} {v : ι → E} (hSimp : Δ.IsSimplicial)
    (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) (h : ι → ℝ) :
    ∃! x : E, ∀ i ∈ activeRays v σ, ⟪v i, x⟫ = h i := by
  let b := chamberBasis hSimp hv hσ
  let x : E :=
    (InnerProductSpace.toDual ℝ E).symm (b.constr ℝ fun i ↦ h i.val).toContinuousLinearMap
  have hx (i : activeRays v σ) : ⟪v i.val, x⟫ = h i.val := by
    rw [real_inner_comm]; change (InnerProductSpace.toDual ℝ E x) (v i.val) = h i.val
    rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply, ← chamberBasis_apply hSimp hv hσ i]
    exact b.constr_basis ℝ (fun j ↦ h j.val) i
  refine ⟨x, fun i hi ↦ hx ⟨i, hi⟩, fun y hy ↦ (InnerProductSpace.toDual ℝ E).injective
    (ContinuousLinearMap.ext fun z ↦ LinearMap.congr_fun (b.ext fun i ↦ ?_) z)⟩
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm (b i) y, real_inner_comm
      (b i) x, chamberBasis_apply, hy i.val i.property, hx i]

/-- The **chamber vertex** solving `⟪v i, x⟫ = h i` on active rays of `σ` (`0` outside domain).
-/
noncomputable def chamberVertex (Δ : PolyhedralFan E) (v : ι → E) (h : ι → ℝ)
    (σ : PointedCone ℝ E) : E := by
  classical
  exact if hc : Δ.IsSimplicial ∧ Δ.HasRayGenerators v ∧ Δ.IsChamber σ then
    (existsUnique_chamberVertex hc.1 hc.2.1 hc.2.2 h).exists.choose else 0

/-- `⟪v i, chamberVertex Δ v h σ⟫ = h i` on all active rays of `σ`. -/
theorem inner_chamberVertex_eq {Δ : PolyhedralFan E} {v : ι → E} (hSimp : Δ.IsSimplicial)
    (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) (h : ι → ℝ)
    {i : ι} (hi : i ∈ activeRays v σ) : ⟪v i, chamberVertex Δ v h σ⟫ = h i := by
  classical
  have hch : chamberVertex Δ v h σ =
      (existsUnique_chamberVertex hSimp hv hσ h).exists.choose := by
    change (if hc : Δ.IsSimplicial ∧ Δ.HasRayGenerators v ∧ Δ.IsChamber σ then
      (existsUnique_chamberVertex hc.1 hc.2.1 hc.2.2 h).exists.choose else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true ⟨hSimp, hv, hσ⟩)]
  exact hch ▸ (existsUnique_chamberVertex hSimp hv hσ h).exists.choose_spec i hi

/-- Any `x` satisfying `⟪v i, x⟫ = h i` on active rays of `σ` equals `chamberVertex Δ v h σ`. -/
theorem eq_chamberVertex_of_forall_inner_eq {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ : PointedCone ℝ E}
    (hσ : Δ.IsChamber σ) {h : ι → ℝ} {x : E}
    (hx : ∀ i ∈ activeRays v σ, ⟪v i, x⟫ = h i) : x = chamberVertex Δ v h σ := by
  obtain ⟨_, _, hu⟩ := existsUnique_chamberVertex hSimp hv hσ h
  exact (hu x hx).trans (hu _ fun i hi ↦ inner_chamberVertex_eq hSimp hv hσ h hi).symm

private lemma inner_chamberVertex_eq_sum_coneCoords {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) (h : ι → ℝ) {u : E} (hu : u ∈ σ) :
    ⟪u, chamberVertex Δ v h σ⟫ = ∑ i, Δ.coneCoords v u i * h i := by
  conv_lhs => rw [← sum_coneCoords_smul hComp hSimp hv u]
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left]
  by_cases hi : v i ∈ σ
  · rw [inner_chamberVertex_eq hSimp hv hσ h (mem_activeRays_iff.mpr hi)]
  · rw [coneCoords_eq_zero_of_notMem hComp hSimp hv fun hm ↦
      hi ((Δ.carrier_le_iff (hComp ▸ mem_univ u) hσ.1).mpr hu hm), zero_mul, zero_mul]

end Vertex

section AdjacentChambers
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two chambers `σ, τ` are **adjacent** across `(r, s)` if `r ≠ s`, `v r ∈ σ`, `v s ∈ τ`,
and their remaining active ray indices coincide. -/
def AreAdjacentChambers (Δ : PolyhedralFan E) (v : ι → E) (σ τ : PointedCone ℝ E) (r s : ι) :
    Prop := Δ.IsChamber σ ∧ Δ.IsChamber τ ∧ r ≠ s ∧ v r ∈ σ ∧ v s ∈ τ ∧
  ∀ t : ι, (v t ∈ σ ∧ t ≠ r) ↔ (v t ∈ τ ∧ t ≠ s)

/-- Definitional unfolding of `AreAdjacentChambers`. -/
theorem areAdjacentChambers_def (Δ : PolyhedralFan E) (v : ι → E) (σ τ : PointedCone ℝ E)
    (r s : ι) : Δ.AreAdjacentChambers v σ τ r s = (Δ.IsChamber σ ∧ Δ.IsChamber τ ∧ r ≠ s ∧
      v r ∈ σ ∧ v s ∈ τ ∧ ∀ t : ι, (v t ∈ σ ∧ t ≠ r) ↔ (v t ∈ τ ∧ t ≠ s)) := by rfl

/-- Characterization of `AreAdjacentChambers`. -/
@[simp, grind =]
theorem areAdjacentChambers_iff {Δ : PolyhedralFan E} {v : ι → E} {σ τ : PointedCone ℝ E}
    {r s : ι} : Δ.AreAdjacentChambers v σ τ r s ↔ Δ.IsChamber σ ∧ Δ.IsChamber τ ∧ r ≠ s ∧
      v r ∈ σ ∧ v s ∈ τ ∧ ∀ t : ι, (v t ∈ σ ∧ t ≠ r) ↔ (v t ∈ τ ∧ t ≠ s) := by rfl

/-- Symmetry of chamber adjacency. -/
theorem AreAdjacentChambers.symm {Δ : PolyhedralFan E} {v : ι → E} {σ τ : PointedCone ℝ E}
    {r s : ι} (h : Δ.AreAdjacentChambers v σ τ r s) : Δ.AreAdjacentChambers v τ σ s r :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1, fun t ↦ (h.2.2.2.2.2 t).symm⟩

/-- `v r ∉ τ` for adjacent chambers across `(r, s)`. -/
theorem AreAdjacentChambers.notMem_right {Δ : PolyhedralFan E} {v : ι → E} {σ τ : PointedCone ℝ E}
    {r s : ι} (h : Δ.AreAdjacentChambers v σ τ r s) : v r ∉ τ :=
  fun hm ↦ ((h.2.2.2.2.2 r).mpr ⟨hm, h.2.2.1⟩).2 rfl

/-- `v s ∉ σ` for adjacent chambers across `(r, s)`. -/
theorem AreAdjacentChambers.notMem_left {Δ : PolyhedralFan E} {v : ι → E} {σ τ : PointedCone ℝ E}
    {r s : ι} (h : Δ.AreAdjacentChambers v σ τ r s) : v s ∉ σ := h.symm.notMem_right

/-- Adjacent chambers are distinct. -/
theorem AreAdjacentChambers.ne {Δ : PolyhedralFan E} {v : ι → E} {σ τ : PointedCone ℝ E}
    {r s : ι} (h : Δ.AreAdjacentChambers v σ τ r s) : σ ≠ τ :=
  fun heq ↦ h.notMem_right (heq ▸ h.2.2.2.1)

/-- Adjacent chambers have identical active ray sets after deleting `r` and `s`. -/
theorem AreAdjacentChambers.activeRays_sdiff_eq [Fintype ι] [DecidableEq ι] {Δ : PolyhedralFan E}
    {v : ι → E} {σ τ : PointedCone ℝ E} {r s : ι} (h : Δ.AreAdjacentChambers v σ τ r s) :
    activeRays v σ \ {r} = activeRays v τ \ {s} := by
  ext t; simp only [Finset.mem_sdiff, mem_activeRays_iff, Finset.mem_singleton]
  exact h.2.2.2.2.2 t

end AdjacentChambers

/-! ### 3. Wall-crossing linear dependence and inequality -/

section WallCrossing

/-- Existence of a positive wall-crossing linear dependence between `v r`, `v s`, and the shared
wall rays `{v t | v t ∈ σ ∧ v t ∈ τ}` of adjacent chambers `σ, τ`. -/
theorem exists_wall_dependence {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E} (hSimp : Δ.IsSimplicial)
    (hv : Δ.HasRayGenerators v) {σ τ : PointedCone ℝ E} {r s : ι}
    (hadj : Δ.AreAdjacentChambers v σ τ r s) :
    ∃ (α β : ℝ) (γ : ι → ℝ), 0 < α ∧ 0 < β ∧
      (∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0) ∧ α • v r + β • v s + ∑ t, γ t • v t = 0 := by
  classical
  let b := chamberBasis hSimp hv hadj.1; let E_r := (activeRays v σ).erase r
  let d : ι → ℝ := fun t ↦ if ht : t ∈ activeRays v σ then b.repr (v s) ⟨t, ht⟩ else 0
  have hsplit_vs : v s = d r • v r + ∑ t ∈ E_r, d t • v t := by
    have hrepr := (b.sum_repr (v s)).symm
    have hba (t : activeRays v σ) : b t = v t.val := chamberBasis_apply hSimp hv hadj.1 t
    simp only [hba] at hrepr
    have hvs : ∑ t ∈ activeRays v σ, d t • v t = v s := ((Finset.sum_coe_sort _ _).symm.trans
      (Finset.sum_congr rfl fun t _ ↦ by dsimp [d]; simp [t.property])).trans hrepr.symm
    rw [← hvs, ← Finset.add_sum_erase (activeRays v σ) _ (mem_activeRays_iff.mpr hadj.2.2.2.1)]
  have hdr_lt : d r < 0 := not_le.mp fun hdr0 ↦ by
    let z : E := v s + ∑ t ∈ E_r, max (-d t) 0 • v t
    let cτ : ι → ℝ := fun t ↦ (if t = s then 1 else 0) + (if t ∈ E_r then max (-d t) 0 else 0)
    have hmem_τ {t} (ht : t ∈ E_r) : v t ∈ τ := ((hadj.2.2.2.2.2 t).mp
      ⟨mem_activeRays_iff.mp (Finset.mem_erase.mp ht).2, (Finset.mem_erase.mp ht).1⟩).1
    have hcτ_out : ∀ t, v t ∉ τ → cτ t = 0 := fun t ht ↦ by
      simp [cτ, show t ≠ s from fun h ↦ ht (h ▸ hadj.2.2.2.2.1),
        show t ∉ E_r from fun h ↦ ht (hmem_τ h)]
    have hz_τ : ∑ t, cτ t • v t = z := by
      simp only [cτ, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, one_smul, Finset.sum_ite_mem, Finset.univ_inter]; rfl
    have hzτ : z ∈ τ := τ.add_mem hadj.2.2.2.2.1 (τ.sum_mem fun t ht ↦
      PointedCone.smul_mem τ (le_max_right _ _) (hmem_τ ht))
    have hzσ : z ∈ σ := by
      dsimp [z]; rw [hsplit_vs, add_assoc, ← Finset.sum_add_distrib]
      refine σ.add_mem (PointedCone.smul_mem σ hdr0 hadj.2.2.2.1) (σ.sum_mem fun t ht ↦ ?_)
      rw [← add_smul]; exact PointedCone.smul_mem σ (by linarith [le_max_left (-d t) 0])
        (mem_activeRays_iff.mp (Finset.mem_erase.mp ht).2)
    obtain ⟨e, _, he_out, he_sum⟩ :=
      hv.exists_nonneg_sum_eq (Δ.inf_mem hadj.1.1 hadj.2.1.1) ⟨hzσ, hzτ⟩
    have heq := hv.eq_of_sum_smul_eq hSimp hadj.2.1.1 hcτ_out
      (fun t ht ↦ he_out t fun h ↦ ht h.2) (hz_τ.trans he_sum.symm)
    have hs_er : s ∉ E_r := fun h ↦
      hadj.notMem_left (mem_activeRays_iff.mp (Finset.mem_erase.mp h).2)
    simpa [cτ, hs_er, he_out s fun h ↦ hadj.notMem_left h.1] using congrFun heq s
  refine ⟨-d r, 1, fun t ↦ if t ∈ E_r then -d t else 0, neg_pos.mpr hdr_lt, zero_lt_one,
    fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hadj.2.2.2.2.2 t).mp
      ⟨mem_activeRays_iff.mp (Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩).1
      (ht.resolve_left (not_not.mpr (mem_activeRays_iff.mp (Finset.mem_erase.mp h).2))), ?_⟩
  simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, one_smul, neg_smul,
    Finset.sum_neg_distrib, hsplit_vs]; abel

/-- Uniqueness up to positive scaling of the wall linear dependence. -/
theorem wall_dependence_unique_scale {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {Δ : PolyhedralFan E} {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {σ τ : PointedCone ℝ E} {r s : ι} (hadj : Δ.AreAdjacentChambers v σ τ r s)
    {α β α' β' : ℝ} {γ γ' : ι → ℝ} (hα : α ≠ 0)
    (hγ : ∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0) (hγ' : ∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ' t = 0)
    (hsum : α • v r + β • v s + ∑ t, γ t • v t = 0)
    (hsum' : α' • v r + β' • v s + ∑ t, γ' t • v t = 0) :
    α' = (α' / α) * α ∧ β' = (α' / α) * β ∧ ∀ t, γ' t = (α' / α) * γ t := by
  classical
  let c : ι → ℝ := fun t ↦ if t = s then α * β' - α' * β else α * γ' t - α' * γ t
  have hγs := hγ s (Or.inl hadj.notMem_left); have hγ's := hγ' s (Or.inl hadj.notMem_left)
  have hcomb : ∑ t : ι, c t • v t = ∑ t : ι, (0 : ℝ) • v t := by
    have hsplit : ∑ t : ι, c t • v t =
        (α * β' - α' * β) • v s + ∑ t : ι, (α * γ' t - α' * γ t) • v t := by
      rw [← Finset.add_sum_erase Finset.univ (fun t ↦ c t • v t) (Finset.mem_univ s),
        ← Finset.add_sum_erase Finset.univ (fun t ↦ (α * γ' t - α' * γ t) • v t)
          (Finset.mem_univ s)]
      simp only [c, ↓reduceIte, hγs, hγ's, mul_zero, sub_self, zero_smul, zero_add]
      congr 1; exact Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
    have hlin : (α * β' - α' * β) • v s + ∑ t : ι, (α * γ' t - α' * γ t) • v t =
        α • (α' • v r + β' • v s + ∑ t, γ' t • v t) -
          α' • (α • v r + β • v s + ∑ t, γ t • v t) := by
      simp only [sub_smul, smul_add, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
        mul_comm α α']; abel
    rw [hsum', hsum, smul_zero, smul_zero, sub_self] at hlin; rw [hsplit, hlin]; simp
  have hceq := hv.eq_of_sum_smul_eq hSimp hadj.2.1.1 (fun t ht ↦ by
    simp [c, show t ≠ s from fun h ↦ ht (h ▸ hadj.2.2.2.2.1),
      hγ t (Or.inr ht), hγ' t (Or.inr ht)]) (fun _ _ ↦ rfl) hcomb
  refine ⟨by rw [div_mul_cancel₀ _ hα], ?_, fun t ↦ ?_⟩
  · have h0 : α * β' - α' * β = 0 := by simpa [c] using congrFun hceq s
    field_simp [hα]; linarith
  · by_cases hts : t = s
    · subst hts; simp [hγs, hγ's]
    · have h0 : α * γ' t - α' * γ t = 0 := by simpa [c, hts] using congrFun hceq t
      field_simp [hα]; linarith

/-- `h : ι → ℝ` **satisfies wall crossing** on `(Δ, v)` if for all adjacent chambers `σ, τ`
across `(r, s)` and positive wall relations `α • v r + β • v s + ∑ t, γ t • v t = 0`,
`0 < α * h r + β * h s + ∑ t, γ t * h t`. -/
def SatisfiesWallCrossing {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (Δ : PolyhedralFan E) (v : ι → E) (h : ι → ℝ) : Prop :=
  ∀ ⦃σ τ : PointedCone ℝ E⦄ ⦃r s : ι⦄, Δ.AreAdjacentChambers v σ τ r s →
    ∀ (α β : ℝ) (γ : ι → ℝ), 0 < α → 0 < β → (∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0) →
      α • v r + β • v s + ∑ t, γ t • v t = 0 → 0 < α * h r + β * h s + ∑ t, γ t * h t

/-- Definitional unfolding of `SatisfiesWallCrossing`. -/
theorem satisfiesWallCrossing_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (Δ : PolyhedralFan E) (v : ι → E) (h : ι → ℝ) : Δ.SatisfiesWallCrossing v h =
      (∀ ⦃σ τ : PointedCone ℝ E⦄ ⦃r s : ι⦄, Δ.AreAdjacentChambers v σ τ r s →
        ∀ (α β : ℝ) (γ : ι → ℝ), 0 < α → 0 < β → (∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0) →
          α • v r + β • v s + ∑ t, γ t • v t = 0 → 0 < α * h r + β * h s + ∑ t, γ t * h t) := by
  rfl

/-- Characterization of `SatisfiesWallCrossing`. -/
@[simp, grind =]
theorem satisfiesWallCrossing_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {Δ : PolyhedralFan E} {v : ι → E} {h : ι → ℝ} : Δ.SatisfiesWallCrossing v h ↔
      ∀ ⦃σ τ : PointedCone ℝ E⦄ ⦃r s : ι⦄, Δ.AreAdjacentChambers v σ τ r s →
        ∀ (α β : ℝ) (γ : ι → ℝ), 0 < α → 0 < β → (∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0) →
          α • v r + β • v s + ∑ t, γ t • v t = 0 → 0 < α * h r + β * h s + ∑ t, γ t * h t := by
  rfl

/-- **Chamber-vertex wall-crossing identity**: along `α • v r + β • v s + ∑ t, γ t • v t = 0`,
`α * h r + β * h s + ∑ t, γ t * h t = β * (h s - ⟪v s, chamberVertex Δ v h σ⟫)`. -/
theorem wall_crossing_combo_eq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ τ : PointedCone ℝ E} {r s : ι}
    (hadj : Δ.AreAdjacentChambers v σ τ r s) (h : ι → ℝ) {α β : ℝ} {γ : ι → ℝ}
    (hγ : ∀ t, (v t ∉ σ ∨ v t ∉ τ) → γ t = 0)
    (hsum : α • v r + β • v s + ∑ t, γ t • v t = 0) :
    α * h r + β * h s + ∑ t, γ t * h t = β * (h s - ⟪v s, chamberVertex Δ v h σ⟫) := by
  have hinner0 : ⟪α • v r + β • v s + ∑ t, γ t • v t, chamberVertex Δ v h σ⟫ = 0 := by
    rw [hsum, inner_zero_left]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
    at hinner0
  have hγ_eq : ∑ t : ι, ⟪γ t • v t, chamberVertex Δ v h σ⟫ = ∑ t : ι, γ t * h t :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [real_inner_smul_left]
      by_cases htσ : v t ∈ σ
      · rw [inner_chamberVertex_eq hSimp hv hadj.1 h (mem_activeRays_iff.mpr htσ)]
      · rw [hγ t (Or.inl htσ), zero_mul, zero_mul]
  rw [inner_chamberVertex_eq hSimp hv hadj.1 h (mem_activeRays_iff.mpr hadj.2.2.2.1), hγ_eq]
    at hinner0
  linarith

/-- **Chamber-vertex criterion**: `h` satisfies wall crossing iff for all adjacent chambers `σ, τ`
across `(r, s)`, `⟪v s, chamberVertex Δ v h σ⟫ < h s`. -/
theorem satisfiesWallCrossing_iff_lt_chamberVertex {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (h : ι → ℝ) :
    Δ.SatisfiesWallCrossing v h ↔ ∀ ⦃σ τ : PointedCone ℝ E⦄ ⦃r s : ι⦄,
      Δ.AreAdjacentChambers v σ τ r s → ⟪v s, chamberVertex Δ v h σ⟫ < h s := by
  refine ⟨fun hWC σ τ r s hadj ↦ ?_, fun hlt σ τ r s hadj α β γ _ hβ hγ hsum ↦ ?_⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, hsum⟩ := exists_wall_dependence hSimp hv hadj
    have hpos := hWC hadj α β γ hα hβ hγ hsum
    rw [wall_crossing_combo_eq hSimp hv hadj h hγ hsum] at hpos
    linarith [pos_of_mul_pos_right hpos hβ.le]
  · rw [wall_crossing_combo_eq hSimp hv hadj h hγ hsum]
    exact mul_pos hβ (sub_pos.mpr (hlt hadj))

end WallCrossing

/-! ### 4. Main polytopality equivalence -/

section MainTheorem
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma chamber_eq_of_le [Finite ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {σ τ : PointedCone ℝ E}
    (hσ : Δ.IsChamber σ) (hτ : Δ.IsChamber τ) (hle : σ ≤ τ) : σ = τ := by
  classical
  let _ := Fintype.ofFinite ι
  have hact := Finset.eq_of_subset_of_card_le
    (fun i hi ↦ mem_activeRays_iff.mpr (hle (mem_activeRays_iff.mp hi)))
    (by rw [((isChamber_iff_card_activeRays hSimp hv).mp hσ).2,
            ((isChamber_iff_card_activeRays hSimp hv).mp hτ).2])
  rw [hv.cone_eq_hull hσ.1, hv.cone_eq_hull hτ.1]; congr 1; ext y
  simp only [mem_image, mem_ofPred_eq]
  exact exists_congr fun i ↦ and_congr_left fun _ ↦ by
    simpa [mem_activeRays_iff] using Finset.ext_iff.mp hact i

omit [FiniteDimensional ℝ E] in
private lemma mem_hull_singleton_eq_idx {Δ : PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) {i j : ι}
    (hj : v j ∈ PointedCone.hull ℝ ({v i} : Set E)) : j = i := by
  obtain ⟨r, hr0, hr_eq⟩ := PointedCone.mem_hull_singleton.mp hj
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ hv.ne_zero j (by rw [← hr_eq, ← h, zero_smul])
  refine hv.injective_hull (le_antisymm (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
    (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_)))
  · rw [← hr_eq]
    exact PointedCone.smul_mem _ hr_pos.le (PointedCone.subset_hull (mem_singleton _))
  · have hvj : r • v i ∈ PointedCone.hull ℝ ({v j} : Set E) :=
      Eq.subst (motive := fun z ↦ z ∈ PointedCone.hull ℝ ({v j} : Set E)) hr_eq.symm
        (PointedCone.subset_hull (mem_singleton (v j)))
    simpa [inv_smul_smul₀ hr_pos.ne'] using
      PointedCone.smul_mem (PointedCone.hull ℝ ({v j} : Set E)) (inv_pos.mpr hr_pos).le hvj

private lemma ray_mem_intrinsicInterior [Finite ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (i : ι) :
    v i ∈ intrinsicInterior ℝ
      ((PointedCone.hull ℝ ({v i} : Set E) : PointedCone ℝ E) : Set E) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [hv.mem_intrinsicInterior_iff hSimp (hv.ray_mem_cones i)]
  refine ⟨Pi.single i 1, fun k ↦ (eq_or_ne k i).elim (fun h ↦ by subst h; simp)
    (fun h ↦ by simp [h]), fun k ↦ ⟨fun hpos ↦ ?_, fun hk ↦ ?_⟩, ?_⟩
  · obtain rfl : k = i := by_contra fun hne ↦ by simp [hne] at hpos
    exact PointedCone.subset_hull (mem_singleton _)
  · rw [mem_hull_singleton_eq_idx hv hk]; simp
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hn ↦ absurd (Finset.mem_univ i) hn)]; simp

private lemma sum_coneCoords_rayGenerator_mul [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (h : ι → ℝ)
    (i : ι) : ∑ j, Δ.coneCoords v (v i) j * h j = h i := by
  classical
  rw [coneCoords_rayGenerator hComp hSimp hv i, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [hji]) (fun hn ↦ absurd (Finset.mem_univ i) hn)]; simp

private lemma chamberVertex_mem_and_normalCone_eq [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {h : ι → ℝ}
    (hP : IsPolytope (facetPolyhedron v h)) (hInt : (interior (facetPolyhedron v h)).Nonempty)
    (hNF : hP.normalFan hInt = Δ) {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) :
    ∃ (x : E) (hx : x ∈ facetPolyhedron v h), x = chamberVertex Δ v h σ ∧
      normalPointedCone (facetPolyhedron v h) {x} (singleton_subset_iff.mpr hx) = σ := by
  let P := facetPolyhedron v h
  obtain ⟨F, hF, hFne, hF_eq⟩ := (hNF ▸ hσ.1 : σ ∈ (hP.normalFan hInt).cones)
  have hfin0 : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by
    have hvs : vectorSpan ℝ (σ : Set E) = Submodule.span ℝ (σ : Set E) := le_antisymm
      (by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
          exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb))
      (Submodule.span_le.mpr fun z hz ↦ by simpa using vsub_mem_vectorSpan ℝ hz σ.zero_mem)
    have hsum := hP.finrank_vectorSpan_normalCone hF hFne
    rw [← coe_normalPointedCone P F hF.subset, ← hF_eq, hvs, hσ.2] at hsum; omega
  obtain ⟨x, rfl⟩ : ∃ x : E, F = {x} := by
    obtain ⟨x, hx⟩ := hFne
    exact ⟨x, Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (sub_eq_zero.mp
      ((Submodule.mem_bot ℝ).mp ((Submodule.finrank_eq_zero.mp hfin0) ▸
        vsub_mem_vectorSpan ℝ hy hx)))) (singleton_subset_iff.mpr hx)⟩
  have hray_eq (i : ι) : ∀ y ∈ supportFaceSet P (v i), ⟪v i, y⟫ = h i := by
    let ρ : PointedCone ℝ E := PointedCone.hull ℝ ({v i} : Set E)
    obtain ⟨Fi, hFi, hFine, hFi_eq⟩ := (hNF ▸ hv.ray_mem_cones i : ρ ∈ (hP.normalFan hInt).cones)
    obtain ⟨p, hp_int⟩ := hFine.intrinsicInterior (hFi.convex hP.convex)
    have hp_not_int : p ∉ interior P := fun hp_intP ↦ by
      have hFiP : Fi = P := IsExposed.eq_of_mem_intrinsicInterior (isFace_iff.mp hFi)
        (intrinsicInterior_subset hp_int) (interior_subset_intrinsicInterior hp_intP)
      have hvi : v i ∈ normalCone P P := hFiP ▸ ((coe_normalPointedCone P Fi hFi.subset ▸
        hFi_eq ▸ PointedCone.subset_hull (mem_singleton _)) : v i ∈ normalCone P Fi)
      have hneg : -v i ∈ normalCone P P := by
        rw [normalCone_self_eq_orthogonal_vectorSpan] at hvi ⊢; exact Submodule.neg_mem _ hvi
      exact hv.ne_zero i (mem_singleton_iff.mp ((normalCone_inter_neg_eq_singleton_zero hInt
        Subset.rfl ⟨p, hFi.subset (intrinsicInterior_subset hp_int)⟩) ▸
        ⟨hvi, by simpa using hneg⟩))
    obtain ⟨j, hj_nlt⟩ : ∃ j : ι, ¬ ⟪v j, p⟫ < h j := by
      by_contra hall; push Not at hall
      exact hp_not_int ((mem_interior_facetPolyhedron_iff hv.ne_zero h).mpr hall)
    have hjp_eq : ⟪v j, p⟫ = h j := le_antisymm
      (mem_facetPolyhedron_iff.mp (hFi.subset (intrinsicInterior_subset hp_int)) j)
      (not_lt.mp hj_nlt)
    have hj_Fi : ∀ z ∈ Fi, ⟪v j, z⟫ = h j := fun z hz ↦ by
      let g : E →ᵃ[ℝ] ℝ := (AffineMap.const ℝ E (h j)) - (innerSL ℝ (v j)).toAffineMap
      have hg_eval (y : E) : g y = h j - ⟪v j, y⟫ := by simp [g]
      have hg0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (fun y hy ↦ by
        rw [hg_eval]; exact sub_nonneg.mpr (mem_facetPolyhedron_iff.mp (hFi.subset hy) j))
        hp_int (by rw [hg_eval, hjp_eq, sub_self]) hz
      rw [hg_eval] at hg0; linarith
    have hvj_mem : v j ∈ ρ := by
      have hnc : v j ∈ normalCone P Fi := fun z hz ↦ ⟨hFi.subset hz, fun y hyP ↦ by
        rw [real_inner_comm (v j) y, real_inner_comm (v j) z, hj_Fi z hz]
        exact mem_facetPolyhedron_iff.mp hyP j⟩
      rwa [← coe_normalPointedCone P Fi hFi.subset, ← hFi_eq] at hnc
    obtain rfl : j = i := mem_hull_singleton_eq_idx hv hvj_mem
    rwa [← (hP.mem_intrinsicInterior_normalCone_iff hFi hFine).mp (by
      rw [← coe_normalPointedCone P Fi hFi.subset, ← hFi_eq]
      exact ray_mem_intrinsicInterior hSimp hv j)]
  exact ⟨x, hF.subset (mem_singleton x), eq_chamberVertex_of_forall_inner_eq hSimp hv hσ fun i hi ↦
    hray_eq i x ((by rw [← hF_eq]; exact mem_activeRays_iff.mp hi :
      v i ∈ normalPointedCone P {x} hF.subset) (mem_singleton x)), hF_eq.symm⟩

private lemma exists_mem_open_notMem_subspaces {U : Set E} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (S : Finset (Submodule ℝ E)) (hS : ∀ H ∈ S, H < ⊤) :
    ∃ x ∈ U, ∀ H ∈ S, x ∉ H := by
  classical
  induction S using Finset.induction with
  | empty => obtain ⟨x, hx⟩ := hU_ne; exact ⟨x, hx, by simp⟩
  | @insert H S _ ih =>
    obtain ⟨x, hxU, hxS⟩ := ih fun K hK ↦ hS K (Finset.mem_insert_of_mem hK)
    by_cases hxH : x ∈ H
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (hU_open.sdiff
        (isClosed_biUnion_finset fun K _ ↦ Submodule.isClosed_of_finiteDimensional K))
        x ⟨hxU, by simpa using hxS⟩
      obtain ⟨w, hwH⟩ : ∃ w : E, w ∉ H := by
        by_contra hall; push Not at hall
        exact (hS H (Finset.mem_insert_self H S)).ne (eq_top_iff.mpr fun z _ ↦ hall z)
      let t : ℝ := r / (2 * (‖w‖ + 1)); have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have hpt : x + t • w ∈ U \ ⋃ K ∈ S, (K : Set E) := hr_ball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg w])
      refine ⟨x + t • w, hpt.1, fun K hK hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hK with rfl | hKS
      · exact hwH ((K.smul_mem_iff ht_pos.ne').mp ((K.add_mem_iff_right hxH).mp hm))
      · exact hpt.2 (mem_iUnion₂.mpr ⟨K, hKS, hm⟩)
    · exact ⟨x, hxU, fun K hK ↦ (Finset.mem_insert.mp hK).elim (fun e ↦ e ▸ hxH) (hxS K)⟩

private lemma intrinsicInterior_eq_interior_of_isChamber {Δ : PolyhedralFan E}
    {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) :
    intrinsicInterior ℝ (σ : Set E) = interior (σ : Set E) := by
  have hdir : vectorSpan ℝ (σ : Set E) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x ∈ Submodule.span ℝ (σ : Set E) :=
      (Submodule.eq_top_of_finrank_eq hσ.2) ▸ Submodule.mem_top
    refine Submodule.span_induction
      (fun y hy ↦ by simpa using vsub_mem_vectorSpan ℝ hy σ.zero_mem) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
  have haff : affineSpan ℝ (σ : Set E) = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ σ.zero_mem⟩).mp
      (direction_affineSpan ℝ (σ : Set E) ▸ hdir)
  ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually, haff, mem_interior_iff_mem_nhds]
  simp [SetLike.mem_coe, Filter.Eventually]

private lemma chamber_limit_of_seq {Δ : PolyhedralFan E} {u : E} {p : ℕ → E}
    (hp : Tendsto p atTop (𝓝 u)) (hex : ∀ n, ∃ σ, Δ.IsChamber σ ∧ p n ∈ σ) :
    ∃ σ, Δ.IsChamber σ ∧ u ∈ σ ∧ Set.Infinite {n : ℕ | p n ∈ σ} := by
  classical
  let chambers := Δ.finite_cones.toFinset.filter Δ.IsChamber
  choose C hC_ch hC_mem using hex
  have hC_sub (n : ℕ) : C n ∈ chambers :=
    Finset.mem_filter.mpr ⟨Δ.finite_cones.mem_toFinset.mpr (hC_ch n).1, hC_ch n⟩
  obtain ⟨⟨σ, hσ⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨C n, hC_sub n⟩ : chambers))
  have hinf_mem : Set.Infinite {n : ℕ | p n ∈ σ} :=
    Set.Infinite.mono (s := (fun n : ℕ ↦ (⟨C n, hC_sub n⟩ : chambers)) ⁻¹' {⟨σ, hσ⟩})
      (fun n hn ↦ (show C n = σ from congrArg Subtype.val (Set.mem_singleton_iff.mp hn)) ▸
        hC_mem n) (Set.infinite_coe_iff.mp hinf)
  have hfreq : ∃ᶠ n in atTop, p n ∈ σ := Filter.frequently_atTop.mpr fun N ↦
    let ⟨n, hn, hgt⟩ := hinf_mem.exists_gt N; ⟨n, hgt.le, hn⟩
  exact ⟨σ, (Finset.mem_filter.mp hσ).2,
    (PointedCone.FG.isClosed (Δ.isFG (Finset.mem_filter.mp hσ).2.1)).mem_of_frequently_of_tendsto
      hfreq hp, hinf_mem⟩

private lemma exists_chamber_mem_of_isComplete [Finite ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (u : E) :
    ∃ σ : PointedCone ℝ E, Δ.IsChamber σ ∧ u ∈ σ := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hN : Nontrivial E
  · let nonChambers := Δ.finite_cones.toFinset.filter fun κ ↦ ¬ Δ.IsChamber κ
    obtain ⟨w, -, hwS⟩ := exists_mem_open_notMem_subspaces isOpen_univ Set.univ_nonempty
      (nonChambers.image fun κ : PointedCone ℝ E ↦ Submodule.span ℝ (κ : Set E)) fun H hH ↦ by
        obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hH
        have hκc := Δ.finite_cones.mem_toFinset.mp (Finset.mem_filter.mp hκ).1
        have hlt : Module.finrank ℝ (Submodule.span ℝ (κ : Set E)) < Module.finrank ℝ E :=
          lt_of_le_of_ne ((finrank_span_eq_card_activeRays hSimp hv hκc).symm ▸
            hv.card_activeRays_le_finrank hSimp hκc)
            fun heq ↦ (Finset.mem_filter.mp hκ).2 ⟨hκc, heq⟩
        exact lt_top_iff_ne_top.mpr fun ht ↦ by rw [ht, finrank_top] at hlt; exact lt_irrefl _ hlt
    have hbad : (⋃ κ ∈ nonChambers, {ε : ℝ | u + ε • w ∈ κ}).Finite :=
      Set.Finite.biUnion nonChambers.finite_toSet fun κ hκ ↦
        Set.Subsingleton.finite fun ε₁ h₁ ε₂ h₂ ↦ by_contra fun hne ↦ hwS _
          (Finset.mem_image_of_mem _ hκ) <| by
          have hs : (ε₁ - ε₂) • w ∈ Submodule.span ℝ (κ : Set E) := by
            rw [sub_smul, show ε₁ • w - ε₂ • w = (u + ε₁ • w) - (u + ε₂ • w) by abel]
            exact Submodule.sub_mem _ (Submodule.subset_span h₁) (Submodule.subset_span h₂)
          simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using
            (Submodule.span ℝ (κ : Set E)).smul_mem (ε₁ - ε₂)⁻¹ hs
    have hex_eps (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 1 : ℝ) ∧
        ε ∉ ⋃ κ ∈ nonChambers, {ε : ℝ | u + ε • w ∈ κ} := by
      obtain ⟨ε, h1, h2⟩ := ((Set.Ioo_infinite (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).sdiff
        hbad).nonempty; exact ⟨ε, h1.1, h1.2, h2⟩
    choose ε hε_pos hε_lt hε_not using hex_eps
    have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun n ↦ (hε_pos n).le)
      (Filter.Eventually.of_forall fun n ↦ (hε_lt n).le)
    obtain ⟨σ, hσ, huσ, _⟩ := chamber_limit_of_seq
      (by simpa using tendsto_const_nhds.add (hε_tend.smul (tendsto_const_nhds (x := w))))
      fun n ↦ ⟨Δ.carrier (u + ε n • w), by
        have hm := Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ (u + ε n • w))
        by_contra hn; exact hε_not n (mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr
          ⟨Δ.finite_cones.mem_toFinset.mpr hm, hn⟩, Δ.mem_carrier (hComp ▸ mem_univ _)⟩),
        Δ.mem_carrier (hComp ▸ mem_univ _)⟩
    exact ⟨σ, hσ, huσ⟩
  · rw [not_nontrivial_iff_subsingleton] at hN
    have h0 : Module.finrank ℝ E = 0 := by
      rw [← finrank_top, (Submodule.eq_bot_iff (⊤ : Submodule ℝ E)).mpr
        fun x _ ↦ (Submodule.mem_bot ℝ).mpr (hN.elim x 0), finrank_bot]
    exact ⟨⊥, ⟨hComp.bot_mem, by simp [h0]⟩, by convert Submodule.zero_mem (⊥ : PointedCone ℝ E)⟩

private lemma exists_chamber_le_notMem_of_notMem [Finite ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {u w : E} (hw : w ∉ Δ.carrier u) :
    ∃ σ : PointedCone ℝ E, Δ.IsChamber σ ∧ Δ.carrier u ≤ σ ∧ w ∉ σ := by
  let p : ℕ → E := fun n ↦ u - ((n : ℝ) + 1)⁻¹ • w
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨σ, hσ, huσ, hinf⟩ := chamber_limit_of_seq
    (by simpa [p] using tendsto_const_nhds.sub (hinv.smul (tendsto_const_nhds (x := w))))
    fun n ↦ exists_chamber_mem_of_isComplete hComp hSimp hv (p n)
  have hle : Δ.carrier u ≤ σ := (Δ.carrier_le_iff (hComp ▸ mem_univ u) hσ.1).mpr huσ
  refine ⟨σ, hσ, hle, fun hwσ ↦ hw ?_⟩
  obtain ⟨n, hn⟩ := hinf.nonempty
  have hmem := (Δ.isFaceOf_of_le hσ.1 (Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u))
    hle).mem_of_add_mem_right hn
    (PointedCone.smul_mem σ (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹) hwσ)
    (by simpa [p] using Δ.mem_carrier (hComp ▸ mem_univ u))
  simpa [smul_inv_smul₀ (by positivity : (n : ℝ) + 1 ≠ 0)] using
    PointedCone.smul_mem (Δ.carrier u) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hmem

omit [FiniteDimensional ℝ E] in
private lemma areAdjacentChambers_of_wall [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {κ σ' τ' : PointedCone ℝ E}
    (hσ' : Δ.IsChamber σ') (hτ' : Δ.IsChamber τ') (hne : σ' ≠ τ') (hκσ : κ ≤ σ')
    (hκτ : κ ≤ τ') (hcard : (activeRays v κ).card + 1 = Module.finrank ℝ E) :
    ∃ r' s', Δ.AreAdjacentChambers v σ' τ' r' s' := by
  classical
  have hact (A : Finset ι) (hsub : activeRays v κ ⊆ A) (hcardA : A.card = Module.finrank ℝ E) :
      ∃ x ∈ A, ∀ t : ι, (t ∈ A ∧ t ≠ x) ↔ t ∈ activeRays v κ := by
    have hc : (A \ activeRays v κ).card = 1 := by
      have hcs := Finset.card_sdiff_add_card_inter A (activeRays v κ)
      rw [Finset.inter_eq_right.mpr hsub, hcardA] at hcs; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hx_mem : x ∈ A \ activeRays v κ := hx ▸ Finset.mem_singleton_self x
    have hAx : insert x (activeRays v κ) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx_mem).1, hsub⟩)
      (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx_mem).2, hcard, hcardA])
    refine ⟨x, (Finset.mem_sdiff.mp hx_mem).1, fun t ↦ ?_⟩
    rw [← hAx, Finset.mem_insert]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn, fun h ↦ ⟨Or.inr h, fun e ↦
      (Finset.mem_sdiff.mp hx_mem).2 (e ▸ h)⟩⟩
  obtain ⟨r', hr', hκσ'⟩ := hact (activeRays v σ')
    (fun i hi ↦ mem_activeRays_iff.mpr (hκσ (mem_activeRays_iff.mp hi)))
    ((isChamber_iff_card_activeRays hSimp hv).mp hσ').2
  obtain ⟨s', hs', hκτ'⟩ := hact (activeRays v τ')
    (fun i hi ↦ mem_activeRays_iff.mpr (hκτ (mem_activeRays_iff.mp hi)))
    ((isChamber_iff_card_activeRays hSimp hv).mp hτ').2
  have hr's' : r' ≠ s' := fun heq ↦ hne <| by
    have hact_eq : activeRays v σ' = activeRays v τ' := Finset.ext fun t ↦
      if ht : t = s' then by subst ht; simp [heq ▸ hr', hs']
      else by simpa [heq, ht] using (hκσ' t).trans (hκτ' t).symm
    rw [hv.cone_eq_hull hσ'.1, hv.cone_eq_hull hτ'.1]; congr 1; ext y
    simp only [mem_image, mem_ofPred_eq]; exact exists_congr fun i ↦ and_congr_left fun _ ↦ by
      simpa [mem_activeRays_iff] using Finset.ext_iff.mp hact_eq i
  exact ⟨r', s', hσ', hτ', hr's', mem_activeRays_iff.mp hr', mem_activeRays_iff.mp hs', fun t ↦ by
    rw [show (v t ∈ σ' ∧ t ≠ r') ↔ t ∈ activeRays v κ by simpa [mem_activeRays_iff] using hκσ' t,
        show (v t ∈ τ' ∧ t ≠ s') ↔ t ∈ activeRays v κ by simpa [mem_activeRays_iff] using hκτ' t]⟩

private lemma segment_carrier_interval {Δ : PolyhedralFan E}
    (hComp : Δ.IsComplete) (u₀ u₁ : E) {B : Finset ℝ}
    (hB_mem : ∀ t : ℝ, t ∈ B ↔
      t ∈ Ico (0 : ℝ) 1 ∧ ¬ Δ.IsChamber (Δ.carrier ((1 - t) • u₀ + t • u₁)))
    {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hdisj : ∀ t ∈ Ioo a b, t ∉ B) :
    ∃ σ_ab : PointedCone ℝ E, Δ.IsChamber σ_ab ∧
      (∀ t ∈ Ioo a b, Δ.carrier ((1 - t) • u₀ + t • u₁) = σ_ab) ∧
      (∀ t ∈ Icc a b, (1 - t) • u₀ + t • u₁ ∈ σ_ab) := by
  classical
  let γ : ℝ → E := fun t ↦ (1 - t) • u₀ + t • u₁
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  let t_m := (a + b) / 2
  have hm : t_m ∈ Ioo a b := ⟨by dsimp [t_m]; linarith, by dsimp [t_m]; linarith⟩
  have hch_of (t : ℝ) (ht : t ∈ Ioo a b) : Δ.IsChamber (Δ.carrier (γ t)) := by_contra fun hn ↦
    hdisj t ht ((hB_mem t).mpr ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hn⟩)
  have hm_ch := hch_of t_m hm; let σ_ab := Δ.carrier (γ t_m)
  let s_ch := (Δ.finite_cones.toFinset.filter Δ.IsChamber).erase σ_ab
  let U : Set ℝ := {t ∈ Ioo a b | γ t ∈ interior (σ_ab : Set E)}
  let V : Set ℝ := ⋃ κ ∈ s_ch, {t ∈ Ioo a b | γ t ∈ interior (κ : Set E)}
  have htm_int : γ t_m ∈ interior (σ_ab : Set E) := by
    change γ t_m ∈ interior (Δ.carrier (γ t_m) : Set E)
    rw [← intrinsicInterior_eq_interior_of_isChamber hm_ch]
    exact Δ.mem_intrinsicInterior_carrier (hComp ▸ mem_univ _)
  have hU_sub : Ioo a b ⊆ U := (isPreconnected_Ioo (a := a) (b := b)).subset_left_of_subset_union
    (u := U) (v := V) (isOpen_Ioo.inter (isOpen_interior.preimage hγ_cont))
    (isOpen_biUnion fun _ _ ↦ isOpen_Ioo.inter (isOpen_interior.preimage hγ_cont))
    (Set.disjoint_left.mpr fun t htU htV ↦ by
      obtain ⟨κ, hκ, -, htκ⟩ := mem_iUnion₂.mp (htV : t ∈ V)
      have hκc := (Finset.mem_filter.mp (Finset.mem_erase.mp hκ).2).2
      exact (Finset.mem_erase.mp hκ).1 ((Δ.eq_carrier_of_mem_intrinsicInterior hκc.1
        ((intrinsicInterior_eq_interior_of_isChamber hκc).symm ▸ htκ)).trans
        (Δ.eq_carrier_of_mem_intrinsicInterior hm_ch.1
          ((intrinsicInterior_eq_interior_of_isChamber hm_ch).symm ▸ htU.2)).symm))
    (fun t ht ↦ by
      have htc := hch_of t ht
      have ht_int : γ t ∈ interior (Δ.carrier (γ t) : Set E) := by
        rw [← intrinsicInterior_eq_interior_of_isChamber htc]
        exact Δ.mem_intrinsicInterior_carrier (hComp ▸ mem_univ _)
      by_cases heq : Δ.carrier (γ t) = σ_ab
      · exact Or.inl ⟨ht, heq ▸ ht_int⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨_, Finset.mem_erase.mpr ⟨heq,
          Finset.mem_filter.mpr ⟨Δ.finite_cones.mem_toFinset.mpr htc.1, htc⟩⟩, ht, ht_int⟩))
    ⟨t_m, hm, hm, htm_int⟩
  refine ⟨σ_ab, hm_ch, fun t ht ↦ (Δ.eq_carrier_of_mem_intrinsicInterior hm_ch.1
    ((intrinsicInterior_eq_interior_of_isChamber hm_ch).symm ▸ (hU_sub ht).2)).symm,
    fun t ht ↦ ((PointedCone.FG.isClosed (Δ.isFG hm_ch.1)).preimage hγ_cont).closure_subset_iff.mpr
      (fun s hs ↦ Set.mem_preimage.mpr (interior_subset (hU_sub hs).2))
      (closure_Ioo hab.ne ▸ ht)⟩

private lemma inner_chamberVertex_lt_sum_coneCoords_of_notMem [Fintype ι] {Δ : PolyhedralFan E}
    {v : ι → E} (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {h : ι → ℝ} (hWC : Δ.SatisfiesWallCrossing v h) {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ)
    {u₁ : E} (hu₁ : u₁ ∉ σ) :
    ⟪u₁, chamberVertex Δ v h σ⟫ < ∑ i, Δ.coneCoords v u₁ i * h i := by
  classical
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁ (h0 ▸ σ.zero_mem)
  have hN : Nontrivial E := ⟨⟨u₁, 0, hu₁_ne⟩⟩
  let d := Module.finrank ℝ E
  let nonChambers := Δ.finite_cones.toFinset.filter fun κ ↦ ¬ Δ.IsChamber κ
  let codimTwo := Δ.finite_cones.toFinset.filter fun ω ↦ (activeRays v ω).card + 2 ≤ d
  obtain ⟨u₀, hu₀_int, hu₀_not⟩ := exists_mem_open_notMem_subspaces isOpen_interior (by
    rw [← intrinsicInterior_eq_interior_of_isChamber hσ]
    exact (Set.nonempty_of_mem σ.zero_mem).intrinsicInterior σ.convex)
    ((nonChambers.image fun κ : PointedCone ℝ E ↦ Submodule.span ℝ (κ : Set E)) ∪
      (codimTwo.image fun ω : PointedCone ℝ E ↦ Submodule.span ℝ (insert u₁ (ω : Set E))))
    fun H hH ↦ by
      rcases Finset.mem_union.mp hH with h1 | h2
      · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp h1
        have hκc := Δ.finite_cones.mem_toFinset.mp (Finset.mem_filter.mp hκ).1
        have hlt : Module.finrank ℝ (Submodule.span ℝ (κ : Set E)) < d := lt_of_le_of_ne
          ((finrank_span_eq_card_activeRays hSimp hv hκc).symm ▸
            hv.card_activeRays_le_finrank hSimp hκc) fun e ↦ (Finset.mem_filter.mp hκ).2 ⟨hκc, e⟩
        exact lt_top_iff_ne_top.mpr fun ht ↦ by rw [ht, finrank_top] at hlt; omega
      · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp h2
        have hωc := Δ.finite_cones.mem_toFinset.mp (Finset.mem_filter.mp hω).1
        have hω_le : (activeRays v ω).card + 2 ≤ d := (Finset.mem_filter.mp hω).2
        have hfin : Module.finrank ℝ (Submodule.span ℝ (insert u₁ (ω : Set E))) ≤
            1 + (activeRays v ω).card := calc
          Module.finrank ℝ ↥(Submodule.span ℝ (insert u₁ (ω : Set E))) =
              Module.finrank ℝ ↥((ℝ ∙ u₁ : Submodule ℝ E) ⊔ Submodule.span ℝ (ω : Set E)) := by
            rw [Submodule.span_insert]
          _ ≤ Module.finrank ℝ ↥(ℝ ∙ u₁ : Submodule ℝ E) +
                Module.finrank ℝ ↥(Submodule.span ℝ (ω : Set E)) :=
            (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)
          _ = 1 + (activeRays v ω).card := by
            rw [finrank_span_singleton hu₁_ne, finrank_span_eq_card_activeRays hSimp hv hωc]
        exact lt_top_iff_ne_top.mpr fun ht ↦ by
          have : Module.finrank ℝ (Submodule.span ℝ (insert u₁ (ω : Set E))) = d := by
            rw [ht, finrank_top]
          omega
  let γ : ℝ → E := fun t ↦ (1 - t) • u₀ + t • u₁
  have hγ_not_codimTwo (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (ω : PointedCone ℝ E)
      (hω : ω ∈ codimTwo) : γ t ∉ ω := fun hm ↦ hu₀_not _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω)) <| by
      have hs : (1 - t) • u₀ ∈ Submodule.span ℝ (insert u₁ (ω : Set E)) := by
        rw [show (1 - t) • u₀ = γ t - t • u₁ by simp [γ]]
        exact Submodule.sub_mem _ (Submodule.subset_span (Or.inr hm))
          (Submodule.smul_mem _ t (Submodule.subset_span (Or.inl rfl)))
      exact (Submodule.span ℝ (insert u₁ (ω : Set E))).smul_mem_iff
        (sub_ne_zero.mpr ht.2.ne') |>.mp hs
  have hγ_nc (κ : PointedCone ℝ E) (hκ : κ ∈ nonChambers) : {t : ℝ | γ t ∈ κ}.Subsingleton :=
    fun t₁ h₁ t₂ h₂ ↦ by_contra fun hne ↦ hu₀_not _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hκ)) <| by
      have hd : (t₂ - t₁) • (u₁ - u₀) ∈ Submodule.span ℝ (κ : Set E) := by
        rw [show (t₂ - t₁) • (u₁ - u₀) = γ t₂ - γ t₁ by simp only [γ]; module]
        exact Submodule.sub_mem _ (Submodule.subset_span h₂) (Submodule.subset_span h₁)
      rw [show u₀ = γ t₁ - t₁ • (u₁ - u₀) by simp only [γ]; module]
      exact Submodule.sub_mem _ (Submodule.subset_span h₁) (Submodule.smul_mem _ t₁
        (((Submodule.span ℝ (κ : Set E)).smul_mem_iff (sub_ne_zero.mpr (Ne.symm hne))).mp hd))
  have hB_fin : {t ∈ Ico (0 : ℝ) 1 | ¬ Δ.IsChamber (Δ.carrier (γ t))}.Finite :=
    (Set.Finite.biUnion nonChambers.finite_toSet fun κ hκ ↦ (hγ_nc κ hκ).finite).subset
      fun t ⟨_, ht⟩ ↦ mem_iUnion₂.mpr ⟨Δ.carrier (γ t), Finset.mem_filter.mpr
        ⟨Δ.finite_cones.mem_toFinset.mpr
          (Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ _)), ht⟩,
        Δ.mem_carrier (hComp ▸ mem_univ _)⟩
  let B : Finset ℝ := hB_fin.toFinset
  have hB_mem (t : ℝ) : t ∈ B ↔ t ∈ Ico (0 : ℝ) 1 ∧ ¬ Δ.IsChamber (Δ.carrier (γ t)) :=
    Set.Finite.mem_toFinset hB_fin
  have h0_car : Δ.carrier (γ 0) = σ := by
    rw [show γ 0 = u₀ by simp [γ]]
    exact (Δ.eq_carrier_of_mem_intrinsicInterior hσ.1
      ((intrinsicInterior_eq_interior_of_isChamber hσ).symm ▸ hu₀_int)).symm
  have hB_sub : (B : Set ℝ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    obtain ⟨⟨ht0, ht1⟩, hn⟩ := (hB_mem t).mp (Finset.mem_coe.mp ht)
    exact ⟨lt_of_le_of_ne ht0 fun h0 ↦ hn (by rw [← h0, h0_car]; exact hσ), ht1⟩
  have hB_ne : B.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨σ₀, hσ₀, _, hIcc⟩ :=
      segment_carrier_interval hComp u₀ u₁ hB_mem zero_lt_one le_rfl le_rfl (by simp [hemp])
    have hle := (Δ.carrier_le_iff (hComp ▸ mem_univ u₀) hσ₀.1).mpr
      (by simpa [γ] using hIcc 0 ⟨le_rfl, zero_le_one⟩)
    rw [show Δ.carrier u₀ = σ from by simpa [γ] using h0_car] at hle
    exact hu₁ ((chamber_eq_of_le hSimp hv hσ hσ₀ hle) ▸
      by simpa [γ] using hIcc 1 ⟨zero_le_one, le_rfl⟩)
  let ψ : E → ℝ := fun u ↦ ∑ i, Δ.coneCoords v u i * h i
  let f : ℝ → ℝ := fun t ↦ ψ (γ t) - ⟪γ t, chamberVertex Δ v h σ⟫
  have hslope_jump {a t_star b : ℝ} (hat : a < t_star) (htb : t_star < b) (ht_B : t_star ∈ B)
      {σ' τ' : PointedCone ℝ E} (hσ' : Δ.IsChamber σ') (hτ' : Δ.IsChamber τ')
      (hL : ∀ t ∈ Icc a t_star, γ t ∈ σ') (hR : ∀ t ∈ Icc t_star b, γ t ∈ τ')
      (hcarR : ∀ t ∈ Ioo t_star b, Δ.carrier (γ t) = τ') :
      ⟪u₁ - u₀, chamberVertex Δ v h σ'⟫ < ⟪u₁ - u₀, chamberVertex Δ v h τ'⟫ := by
    let t₁ := (t_star + b) / 2
    have ht₁_car : Δ.carrier (γ t₁) = τ' :=
      hcarR t₁ ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    have hσ'_ne : σ' ≠ τ' := fun heq ↦ by
      subst heq
      have ht₁_int : γ t₁ ∈ interior (σ' : Set E) := by
        rw [← intrinsicInterior_eq_interior_of_isChamber hσ', ← ht₁_car]
        exact Δ.mem_intrinsicInterior_carrier (hComp ▸ mem_univ _)
      have hpt : γ a + ((t_star - a) / (t₁ - a)) • (γ t₁ - γ a) = γ t_star := by
        rw [show γ t₁ - γ a = (t₁ - a) • (u₁ - u₀) by simp only [γ]; module, smul_smul,
          div_mul_cancel₀ _ (by dsimp [t₁]; linarith),
          ← show γ t_star - γ a = (t_star - a) • (u₁ - u₀) by simp only [γ]; module,
          add_sub_cancel]
      have hγ_int := hpt ▸ σ'.convex.add_smul_sub_mem_interior (hL a ⟨le_rfl, hat.le⟩) ht₁_int
        ⟨div_pos (by linarith) (by dsimp [t₁]; linarith),
          (div_le_one (by dsimp [t₁]; linarith)).mpr (by dsimp [t₁]; linarith)⟩
      exact ((hB_mem t_star).mp ht_B).2 ((Δ.eq_carrier_of_mem_intrinsicInterior hσ'.1
        ((intrinsicInterior_eq_interior_of_isChamber hσ').symm ▸ hγ_int)).symm ▸ hσ')
    let κ := Δ.carrier (γ t_star)
    have hκc := Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ (γ t_star))
    have hκ_card : (activeRays v κ).card + 1 = d := by
      have hle : (activeRays v κ).card ≤ d := hv.card_activeRays_le_finrank hSimp hκc
      have hne : (activeRays v κ).card ≠ d := fun heq ↦
        ((hB_mem t_star).mp ht_B).2 ((isChamber_iff_card_activeRays hSimp hv).mpr ⟨hκc, heq⟩)
      have h2 : ¬ (activeRays v κ).card + 2 ≤ d := fun h2 ↦ hγ_not_codimTwo t_star
        ((hB_mem t_star).mp ht_B).1 κ (Finset.mem_filter.mpr
          ⟨Δ.finite_cones.mem_toFinset.mpr hκc, h2⟩) (Δ.mem_carrier (hComp ▸ mem_univ _))
      omega
    obtain ⟨r', s', hadj⟩ := areAdjacentChambers_of_wall hSimp hv hσ' hτ' hσ'_ne
      ((Δ.carrier_le_iff (hComp ▸ mem_univ _) hσ'.1).mpr (hL t_star ⟨hat.le, le_rfl⟩))
      ((Δ.carrier_le_iff (hComp ▸ mem_univ _) hτ'.1).mpr (hR t_star ⟨le_rfl, htb.le⟩)) hκ_card
    have hstar : ⟪γ t_star, chamberVertex Δ v h τ' - chamberVertex Δ v h σ'⟫ = 0 := by
      rw [inner_sub_right, inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hτ' h
          (hR t_star ⟨le_rfl, htb.le⟩),
        inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hσ' h (hL t_star ⟨hat.le, le_rfl⟩),
        sub_self]
    have ht₁_val : ⟪γ t₁, chamberVertex Δ v h τ' - chamberVertex Δ v h σ'⟫ =
        Δ.coneCoords v (γ t₁) s' * (h s' - ⟪v s', chamberVertex Δ v h σ'⟫) := by
      conv_lhs => rw [← sum_coneCoords_smul hComp hSimp hv (γ t₁)]
      rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s'),
        real_inner_smul_left, inner_sub_right, inner_chamberVertex_eq hSimp hv hτ' h
          (mem_activeRays_iff.mpr hadj.2.2.2.2.1), Finset.sum_eq_zero fun t ht ↦ ?_, add_zero]
      rw [real_inner_smul_left]
      by_cases htτ : v t ∈ τ'
      · rw [inner_sub_right, inner_chamberVertex_eq hSimp hv hτ' h (mem_activeRays_iff.mpr htτ),
          inner_chamberVertex_eq hSimp hv hσ' h (mem_activeRays_iff.mpr
            ((hadj.2.2.2.2.2 t).mpr ⟨htτ, (Finset.mem_erase.mp ht).1⟩).1), sub_self, mul_zero]
      · rw [coneCoords_eq_zero_of_notMem hComp hSimp hv (ht₁_car ▸ htτ), zero_mul]
    have hprod_pos :
        0 < (t₁ - t_star) * ⟪u₁ - u₀, chamberVertex Δ v h τ' - chamberVertex Δ v h σ'⟫ := by
      rw [← real_inner_smul_left, show (t₁ - t_star) • (u₁ - u₀) = γ t₁ - γ t_star by
          simp only [γ]; module, inner_sub_left, hstar, sub_zero, ht₁_val]
      exact mul_pos ((coneCoords_pos_iff hComp hSimp hv (γ t₁) s').mpr (ht₁_car ▸ hadj.2.2.2.2.1))
        (sub_pos.mpr ((satisfiesWallCrossing_iff_lt_chamberVertex hSimp hv h).mp hWC hadj))
    have hdp := pos_of_mul_pos_right hprod_pos (by dsimp [t₁]; linarith)
    rwa [inner_sub_right, sub_pos] at hdp
  have hind : ∀ (n : ℕ) (b : ℝ), 0 < b → b ≤ 1 → (B.filter (· < b)).card = n →
      let a := if h : (B.filter (· < b)).Nonempty then (B.filter (· < b)).max' h else 0
      ∃ σ_b : PointedCone ℝ E, Δ.IsChamber σ_b ∧
        (∀ t ∈ Ioo a b, Δ.carrier (γ t) = σ_b) ∧ (∀ t ∈ Icc a b, γ t ∈ σ_b) ∧
        0 ≤ f b ∧ 0 ≤ ⟪u₁ - u₀, chamberVertex Δ v h σ_b - chamberVertex Δ v h σ⟫ ∧
        (a ∈ B → 0 < f b) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hb0 hb1 hcard a
      have hab : a < b := by
        dsimp [a]; split_ifs with hn
        exacts [(Finset.mem_filter.mp (Finset.max'_mem _ hn)).2, hb0]
      have hdisj : ∀ t ∈ Ioo a b, t ∉ B := fun t ht htB ↦ by
        have ht_f : t ∈ B.filter (· < b) := Finset.mem_filter.mpr ⟨htB, ht.2⟩
        dsimp [a] at ht; split_ifs at ht with hn
        exacts [(lt_of_le_of_lt (Finset.le_max' _ t ht_f) ht.1).false, hn ⟨t, ht_f⟩]
      have ha0 : 0 ≤ a := by
        dsimp [a]; split_ifs with hn
        exacts [(hB_sub (Finset.mem_filter.mp (Finset.max'_mem _ hn)).1).1.le, le_rfl]
      obtain ⟨σ_b, hσ_b, hcar_b, hIcc_b⟩ :=
        segment_carrier_interval hComp u₀ u₁ hB_mem hab ha0 hb1 hdisj
      have ha_or : a = 0 ∨ a ∈ B := by
        dsimp [a]; split_ifs with hn
        exacts [Or.inr (Finset.mem_filter.mp (Finset.max'_mem _ hn)).1, Or.inl rfl]
      rcases ha_or with ha_zero | haB
      · have hσ_eq : σ_b = σ := by
          have hle := (Δ.carrier_le_iff (hComp ▸ mem_univ u₀) hσ_b.1).mpr
            (by simpa [γ] using hIcc_b 0 ⟨ha_zero.le, hb0.le⟩)
          rw [show Δ.carrier u₀ = σ from by simpa [γ] using h0_car] at hle
          exact (chamber_eq_of_le hSimp hv hσ hσ_b hle).symm
        rw [hσ_eq] at hσ_b hcar_b hIcc_b
        have hfb : f b = 0 := by
          simp only [f, ψ]; rw [inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hσ h
            (hIcc_b b ⟨hab.le, le_rfl⟩), sub_self]
        exact ⟨σ, hσ, hcar_b, hIcc_b, hfb.ge, by simp,
          fun h0B ↦ absurd (ha_zero ▸ h0B) fun hm ↦ (hB_sub hm).1.false⟩
      · have ha_Ioo := hB_sub haB
        have hcard_lt : (B.filter (· < a)).card < n := by
          rw [← hcard]; refine Finset.card_lt_card ⟨fun t ht ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hab⟩, fun hsub ↦
              (lt_irrefl a) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨haB, hab⟩))).2⟩
        obtain ⟨σ_a, hσ_a, _, hIcc_a, hfa_nn, hslope_pre, _⟩ :=
          ih (B.filter (· < a)).card hcard_lt a ha_Ioo.1 ha_Ioo.2.le rfl
        have ha'_lt :
            (if hn : (B.filter (· < a)).Nonempty then (B.filter (· < a)).max' hn else 0) < a := by
          split_ifs with hn
          exacts [(Finset.mem_filter.mp (Finset.max'_mem _ hn)).2, ha_Ioo.1]
        have hjump := hslope_jump ha'_lt hab haB hσ_a hσ_b hIcc_a hIcc_b hcar_b
        have hslope_pos : 0 < ⟪u₁ - u₀, chamberVertex Δ v h σ_b - chamberVertex Δ v h σ⟫ := by
          rw [inner_sub_right] at hslope_pre ⊢; linarith
        have hfb_eq : f b = f a +
            (b - a) * ⟪u₁ - u₀, chamberVertex Δ v h σ_b - chamberVertex Δ v h σ⟫ := by
          have hfa_eq : f a = ⟪γ a, chamberVertex Δ v h σ_b⟫ - ⟪γ a, chamberVertex Δ v h σ⟫ := by
            simp only [f, ψ]; rw [inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hσ_b h
              (hIcc_b a ⟨le_rfl, hab.le⟩)]
          have hfb_val : f b = ⟪γ b, chamberVertex Δ v h σ_b⟫ - ⟪γ b, chamberVertex Δ v h σ⟫ := by
            simp only [f, ψ]; rw [inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hσ_b h
              (hIcc_b b ⟨hab.le, le_rfl⟩)]
          have hsub : ⟪γ b - γ a, chamberVertex Δ v h σ_b - chamberVertex Δ v h σ⟫ =
              (b - a) * ⟪u₁ - u₀, chamberVertex Δ v h σ_b - chamberVertex Δ v h σ⟫ := by
            rw [show γ b - γ a = (b - a) • (u₁ - u₀) by simp only [γ]; module,
              real_inner_smul_left]
          rw [inner_sub_left, inner_sub_right, inner_sub_right] at hsub; linarith
        have hfb_pos : 0 < f b := by linarith [mul_pos (sub_pos.mpr hab) hslope_pos]
        exact ⟨σ_b, hσ_b, hcar_b, hIcc_b, hfb_pos.le, hslope_pos.le, fun _ ↦ hfb_pos⟩
  obtain ⟨_, _, _, _, _, _, hpos⟩ := hind (B.filter (· < 1)).card 1 zero_lt_one le_rfl rfl
  obtain ⟨t₀, ht₀⟩ := hB_ne
  have hB1 : (B.filter (· < 1)).Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, (hB_sub ht₀).2⟩⟩
  simpa [f, ψ, γ] using hpos (by
    rw [dite_eq_left_of_eq_true (eq_true hB1)]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hB1)).1)

private lemma chamberVertex_mem_facetPolyhedron [Fintype ι] {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {h : ι → ℝ}
    (hWC : Δ.SatisfiesWallCrossing v h) {σ : PointedCone ℝ E} (hσ : Δ.IsChamber σ) :
    chamberVertex Δ v h σ ∈ facetPolyhedron v h := fun i ↦ by
  classical
  by_cases hi : v i ∈ σ
  · exact (inner_chamberVertex_eq hSimp hv hσ h (mem_activeRays_iff.mpr hi)).le
  · exact ((inner_chamberVertex_lt_sum_coneCoords_of_notMem hComp hSimp hv hWC hσ hi).trans_eq
      (sum_coneCoords_rayGenerator_mul hComp hSimp hv h i)).le

/-- **Wall-crossing polytopality criterion**: for a complete simplicial polyhedral fan `Δ` with
ray generators `v` in a finite-dimensional real inner product space, `facetPolyhedron v h` is a
full-dimensional convex polytope whose normal fan equals `Δ` iff `Δ.SatisfiesWallCrossing v h`. -/
theorem normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing [Fintype ι]
    {Δ : PolyhedralFan E} {v : ι → E} (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial)
    (hv : Δ.HasRayGenerators v) (h : ι → ℝ) :
    (∃ (hP : IsPolytope (facetPolyhedron v h))
      (hInt : (interior (facetPolyhedron v h)).Nonempty), hP.normalFan hInt = Δ) ↔
    Δ.SatisfiesWallCrossing v h := by
  classical
  constructor
  · rintro ⟨hP, hInt, hNF⟩
    rw [satisfiesWallCrossing_iff_lt_chamberVertex hSimp hv h]
    intro σ τ r s hadj
    obtain ⟨x_σ, hxσ_P, hxσ_eq, hxσ_c⟩ :=
      chamberVertex_mem_and_normalCone_eq hSimp hv hP hInt hNF hadj.1
    obtain ⟨x_τ, hxτ_P, hxτ_eq, hxτ_c⟩ :=
      chamberVertex_mem_and_normalCone_eq hSimp hv hP hInt hNF hadj.2.1
    refine lt_of_le_of_ne (hxσ_eq ▸ mem_facetPolyhedron_iff.mp hxσ_P s) fun heq ↦ hadj.ne ?_
    have hx_eq : x_σ = x_τ := (eq_chamberVertex_of_forall_inner_eq hSimp hv hadj.2.1 fun t ht ↦ by
      by_cases hts : t = s
      · subst hts; rwa [hxσ_eq]
      · rw [hxσ_eq, inner_chamberVertex_eq hSimp hv hadj.1 h (mem_activeRays_iff.mpr
          ((hadj.2.2.2.2.2 t).mpr ⟨mem_activeRays_iff.mp ht, hts⟩).1)]).trans hxτ_eq.symm
    have h1 : normalCone (facetPolyhedron v h) {x_σ} = (σ : Set E) := by
      rw [← coe_normalPointedCone _ _ (singleton_subset_iff.mpr hxσ_P), hxσ_c]
    have h2 : normalCone (facetPolyhedron v h) {x_τ} = (τ : Set E) := by
      rw [← coe_normalPointedCone _ _ (singleton_subset_iff.mpr hxτ_P), hxτ_c]
    exact SetLike.coe_injective (by rw [← h1, hx_eq, h2])
  · intro hWC; let P := facetPolyhedron v h
    by_cases hN : Nontrivial E
    · let chambers := Δ.finite_cones.toFinset.filter Δ.IsChamber
      have hch_ne : chambers.Nonempty := by
        obtain ⟨σ, hσ, -⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv (0 : E)
        exact ⟨σ, Finset.mem_filter.mpr ⟨Δ.finite_cones.mem_toFinset.mpr hσ.1, hσ⟩⟩
      let Q : Set E := convexHull ℝ (chambers.image (chamberVertex Δ v h) : Set E)
      have hQ_poly : IsPolytope Q := ⟨chambers.image (chamberVertex Δ v h), rfl⟩
      have hQ_sub : Q ⊆ P := convexHull_min (fun _ hx ↦ by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC
          (Finset.mem_filter.mp hσ).2) (convex_facetPolyhedron v h)
      have hP_sub : P ⊆ Q := fun x hxP ↦ by_contra fun hxQ ↦ by
        obtain ⟨f, _, hfQ, hbx⟩ :=
          geometric_hahn_banach_closed_point hQ_poly.convex hQ_poly.isCompact.isClosed hxQ
        let u : E := (InnerProductSpace.toDual ℝ E).symm f
        obtain ⟨σ, hσ, huσ⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv u
        have hxσ_Q : chamberVertex Δ v h σ ∈ Q := subset_convexHull ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_image.mpr
            ⟨σ, Finset.mem_filter.mpr ⟨Δ.finite_cones.mem_toFinset.mpr hσ.1, hσ⟩, rfl⟩))
        obtain ⟨c, hc_nn, hc_out, hc_sum⟩ := hv.exists_nonneg_sum_eq hσ.1 huσ
        have hf_eq (z : E) : f z = ⟪u, z⟫ := by
          change f z = (InnerProductSpace.toDual ℝ E u) z
          rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
        have hfx : f x ≤ f (chamberVertex Δ v h σ) := by
          rw [hf_eq x, hf_eq _, ← hc_sum, sum_inner, sum_inner]
          refine Finset.sum_le_sum fun i _ ↦ ?_; rw [real_inner_smul_left, real_inner_smul_left]
          by_cases hi : v i ∈ σ
          · rw [inner_chamberVertex_eq hSimp hv hσ h (mem_activeRays_iff.mpr hi)]
            exact mul_le_mul_of_nonneg_left (mem_facetPolyhedron_iff.mp hxP i) (hc_nn i)
          · rw [hc_out i hi, zero_mul, zero_mul]
        linarith [hfQ (chamberVertex Δ v h σ) hxσ_Q]
      have hP : IsPolytope P := (Subset.antisymm hP_sub hQ_sub) ▸ hQ_poly
      have hInt : (interior P).Nonempty :=
        ⟨(chambers.card : ℝ)⁻¹ • ∑ σ ∈ chambers, chamberVertex Δ v h σ, by
          rw [mem_interior_facetPolyhedron_iff hv.ne_zero h]; intro i
          obtain ⟨σ₀, hσ₀, hneg⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv (-v i)
          have hsum_lt := Finset.sum_lt_sum
            (f := fun σ ↦ ⟪v i, chamberVertex Δ v h σ⟫) (g := fun _ ↦ h i) (s := chambers)
            (fun σ hσ ↦ chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC
              (Finset.mem_filter.mp hσ).2 i)
            ⟨σ₀, Finset.mem_filter.mpr ⟨Δ.finite_cones.mem_toFinset.mpr hσ₀.1, hσ₀⟩,
              (inner_chamberVertex_lt_sum_coneCoords_of_notMem hComp hSimp hv hWC hσ₀
                fun hm ↦ Δ.salient hσ₀.1 (v i) hm (hv.ne_zero i) hneg).trans_eq
                (sum_coneCoords_rayGenerator_mul hComp hSimp hv h i)⟩
          have hcard : (0 : ℝ) < chambers.card := Nat.cast_pos.mpr hch_ne.card_pos
          rw [real_inner_smul_right, inner_sum, inv_mul_lt_iff₀ hcard]
          exact hsum_lt.trans_eq (by simp)⟩
      have hcarrier_eq (u : E) : (hP.normalFan hInt).carrier u = Δ.carrier u := by
        rw [IsPolytope.carrier_normalFan]; apply SetLike.coe_injective; rw [coe_normalPointedCone]
        let ω := Δ.carrier u
        have hω := Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u)
        obtain ⟨c, hc_nn, hc_pos, hc_sum⟩ := (hv.mem_intrinsicInterior_iff hSimp hω).mp
          (Δ.mem_intrinsicInterior_carrier (hComp ▸ mem_univ u))
        have hinner_u {σ} (hσ : Δ.IsChamber σ) (hωσ : ω ≤ σ) :
            ⟪chamberVertex Δ v h σ, u⟫ = ∑ i, c i * h i := by
          rw [← hc_sum, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right]
          by_cases hi : v i ∈ ω
          · rw [real_inner_comm, inner_chamberVertex_eq hSimp hv hσ h
              (mem_activeRays_iff.mpr (hωσ hi))]
          · rw [le_antisymm (le_of_not_gt fun hp ↦ hi ((hc_pos i).mp hp)) (hc_nn i),
              zero_mul, zero_mul]
        refine Subset.antisymm (fun w hw ↦ by_contra fun hw_not ↦ ?_) (fun w hwω z hz_supp ↦ ?_)
        · obtain ⟨σ₀, hσ₀, hωσ₀, hw_not_σ₀⟩ :=
            exists_chamber_le_notMem_of_notMem hComp hSimp hv hw_not
          obtain ⟨σ_w, hσ_w, hw_mem⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv w
          have hσ_supp : chamberVertex Δ v h σ₀ ∈ supportFaceSet P u :=
            ⟨chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC hσ₀, fun y hyP ↦ by
              rw [hinner_u hσ₀ hωσ₀, ← hc_sum, inner_sum]
              exact Finset.sum_le_sum fun i _ ↦ by
                rw [real_inner_smul_right, real_inner_comm (v i) y]
                exact mul_le_mul_of_nonneg_left (mem_facetPolyhedron_iff.mp hyP i) (hc_nn i)⟩
          have hle_w := (hw hσ_supp).2 _ (chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC hσ_w)
          have heq_w := inner_chamberVertex_eq_sum_coneCoords hComp hSimp hv hσ_w h hw_mem
          have hlt_w := inner_chamberVertex_lt_sum_coneCoords_of_notMem hComp hSimp hv hWC hσ₀
            hw_not_σ₀
          rw [real_inner_comm w (chamberVertex Δ v h σ_w),
              real_inner_comm w (chamberVertex Δ v h σ₀)] at hle_w; linarith
        · obtain ⟨σ_u, hσ_u, hωσ_u⟩ : ∃ σ, Δ.IsChamber σ ∧ ω ≤ σ := by
            obtain ⟨x, hx⟩ := (Set.nonempty_of_mem ω.zero_mem).intrinsicInterior ω.convex
            obtain ⟨σ_u, hσ_u, hxσ⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv x
            have hle := (Δ.carrier_le_iff (hComp ▸ mem_univ x) hσ_u.1).mpr hxσ
            rw [← Δ.eq_carrier_of_mem_intrinsicInterior hω hx] at hle; exact ⟨σ_u, hσ_u, hle⟩
          have hx_u_eq := hinner_u hσ_u hωσ_u
          obtain ⟨d, hd_nn, hd_out, hd_sum⟩ := hv.exists_nonneg_sum_eq hω hwω
          have hz_eq (i : ι) (hi : v i ∈ ω) : ⟪v i, z⟫ = h i :=
            le_antisymm (mem_facetPolyhedron_iff.mp hz_supp.1 i) (by_contra fun hlt ↦ by
              push Not at hlt
              have hsum_z : ⟪z, u⟫ < ∑ j, c j * h j := by
                rw [← hc_sum, inner_sum]
                refine Finset.sum_lt_sum (fun j _ ↦ by
                  rw [real_inner_smul_right, real_inner_comm (v j) z]
                  exact mul_le_mul_of_nonneg_left (mem_facetPolyhedron_iff.mp hz_supp.1 j)
                    (hc_nn j)) ⟨i, Finset.mem_univ i, by
                  rw [real_inner_smul_right, real_inner_comm (v i) z]
                  exact mul_lt_mul_of_pos_left hlt ((hc_pos i).mpr hi)⟩
              linarith [hz_supp.2 _ (chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC hσ_u)])
          refine ⟨hz_supp.1, fun y hyP ↦ ?_⟩; rw [← hd_sum, inner_sum, inner_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_; rw [real_inner_smul_right, real_inner_smul_right]
          by_cases hi : v i ∈ ω
          · rw [real_inner_comm (v i) z, hz_eq i hi, real_inner_comm (v i) y]
            exact mul_le_mul_of_nonneg_left (mem_facetPolyhedron_iff.mp hyP i) (hd_nn i)
          · rw [hd_out i hi, zero_mul, zero_mul]
      refine ⟨hP, hInt, PolyhedralFan.ext (Set.ext fun κ ↦ ⟨fun hκ ↦ ?_, fun hκ ↦ ?_⟩)⟩
      · obtain ⟨u, hu⟩ := (Set.nonempty_of_mem κ.zero_mem).intrinsicInterior κ.convex
        rw [(hP.normalFan hInt).eq_carrier_of_mem_intrinsicInterior hκ hu, hcarrier_eq u]
        exact Δ.carrier_mem_cones_of_mem_support (hComp ▸ mem_univ u)
      · obtain ⟨u, hu⟩ := (Set.nonempty_of_mem κ.zero_mem).intrinsicInterior κ.convex
        rw [Δ.eq_carrier_of_mem_intrinsicInterior hκ hu, ← hcarrier_eq u]
        exact (hP.normalFan hInt).carrier_mem_cones_of_mem_support
          ((hP.isComplete_normalFan hInt) ▸ mem_univ u)
    · rw [not_nontrivial_iff_subsingleton] at hN
      have hP_univ : P = Set.univ := Set.eq_univ_of_forall fun _ i ↦
        absurd (hN.elim (v i) 0) (hv.ne_zero i)
      have hP : IsPolytope P := (by ext x; simp [hP_univ, hN.elim x 0] :
        P = ({(0 : E)} : Set E)) ▸ isPolytope_singleton 0
      have hInt : (interior P).Nonempty := ⟨0, by rw [hP_univ, interior_univ]; trivial⟩
      refine ⟨hP, hInt, PolyhedralFan.ext (Set.ext fun κ ↦ ?_)⟩
      have hκ_bot : κ = ⊥ := SetLike.ext fun x ↦ by rw [hN.elim x 0]; simp
      subst hκ_bot; exact iff_of_true (hP.isComplete_normalFan hInt).bot_mem hComp.bot_mem

end MainTheorem

/-! ### 5. Support-function uniqueness, positive shifts, and Euclidean witnesses -/

section Corollaries
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- When `h` satisfies wall crossing on `(Δ, v)`, every facet inequality `⟪v i, x⟫ ≤ h i` is
attained on `facetPolyhedron v h` and the ray support value equals `h i`. -/
theorem supportFun_eq_of_satisfiesWallCrossing {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {h : ι → ℝ} (hWC : Δ.SatisfiesWallCrossing v h) (i : ι) :
    (∃ x ∈ facetPolyhedron v h, ⟪v i, x⟫ = h i) ∧
      sSup ((fun x : E ↦ ⟪v i, x⟫) '' facetPolyhedron v h) = h i := by
  obtain ⟨σ, hσ, hvi_σ⟩ := exists_chamber_mem_of_isComplete hComp hSimp hv (v i)
  have hxP := chamberVertex_mem_facetPolyhedron hComp hSimp hv hWC hσ
  have hxeq := inner_chamberVertex_eq hSimp hv hσ h (mem_activeRays_iff.mpr hvi_σ)
  refine ⟨⟨chamberVertex Δ v h σ, hxP, hxeq⟩, le_antisymm
    (csSup_le ⟨h i, chamberVertex Δ v h σ, hxP, hxeq⟩ fun _ ⟨y, hyP, hy⟩ ↦
      hy ▸ mem_facetPolyhedron_iff.mp hyP i)
    (le_csSup ⟨h i, fun _ ⟨y, hyP, hy⟩ ↦ hy ▸ mem_facetPolyhedron_iff.mp hyP i⟩
      ⟨chamberVertex Δ v h σ, hxP, hxeq⟩)⟩

/-- **Facet height uniqueness**: among wall-crossing height vectors on `(Δ, v)`, two
`H`-polyhedra coincide iff their height vectors coincide. -/
theorem facetPolyhedron_eq_iff_of_satisfiesWallCrossing {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {h₁ h₂ : ι → ℝ} (hw₁ : Δ.SatisfiesWallCrossing v h₁)
    (hw₂ : Δ.SatisfiesWallCrossing v h₂) :
    facetPolyhedron v h₁ = facetPolyhedron v h₂ ↔ h₁ = h₂ := by
  refine ⟨fun hEq ↦ funext fun i ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  rw [← (supportFun_eq_of_satisfiesWallCrossing hComp hSimp hv hw₁ i).2,
    ← (supportFun_eq_of_satisfiesWallCrossing hComp hSimp hv hw₂ i).2, hEq]

/-- **Positive interior shift**: any wall-crossing height vector `h` admits a translation `x₀ : E`
making all shifted heights `h i - ⟪v i, x₀⟫` positive while preserving wall crossing. -/
theorem exists_pos_shift_satisfiesWallCrossing {Δ : PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v)
    {h : ι → ℝ} (hWC : Δ.SatisfiesWallCrossing v h) :
    ∃ x₀ : E, Δ.SatisfiesWallCrossing v (fun i ↦ h i - ⟪v i, x₀⟫) ∧
      ∀ i, 0 < h i - ⟪v i, x₀⟫ := by
  obtain ⟨_, ⟨x₀, hx₀⟩, _⟩ :=
    (normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing hComp hSimp hv h).mpr hWC
  refine ⟨x₀, fun σ τ r s hadj α β γ hα hβ hγ hsum ↦ ?_,
    fun i ↦ sub_pos.mpr ((mem_interior_facetPolyhedron_iff hv.ne_zero h).mp hx₀ i)⟩
  have h0 : ⟪α • v r + β • v s + ∑ t, γ t • v t, x₀⟫ = 0 := by rw [hsum, inner_zero_left]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner] at h0
  have heq : α * (h r - ⟪v r, x₀⟫) + β * (h s - ⟪v s, x₀⟫) +
      ∑ t, γ t * (h t - ⟪v t, x₀⟫) = α * h r + β * h s + ∑ t, γ t * h t := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hγ_in : ∑ t, γ t * ⟪v t, x₀⟫ = ∑ t, ⟪γ t • v t, x₀⟫ :=
      Finset.sum_congr rfl fun t _ ↦ (real_inner_smul_left _ _ _).symm
    linarith
  rw [heq]; exact hWC hadj α β γ hα hβ hγ hsum

end Corollaries

section Witnesses

private noncomputable def quadrantCone (s₀ s₁ : PointedCone ℝ ℝ) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  PointedCone.map
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] _)
    (Submodule.pi Set.univ ![s₀, s₁])

private lemma quadrantRaysFinTwo_apply (t : Fin 4) (k : Fin 2) :
    (quadrantRaysFinTwo t) k =
      if t.val / 2 = k.val then if t.val % 2 = 0 then 1 else -1 else 0 := by
  have h0 : quadrantRaysFinTwo 0 = EuclideanSpace.single 0 1 := rfl
  have h1 : quadrantRaysFinTwo 1 = -EuclideanSpace.single 0 1 := rfl
  have h2 : quadrantRaysFinTwo 2 = EuclideanSpace.single 1 1 := rfl
  have h3 : quadrantRaysFinTwo 3 = -EuclideanSpace.single 1 1 := rfl
  fin_cases t <;> fin_cases k <;> simp [h0, h1, h2, h3]

/-- Exact characterization of wall crossing on `quadrantFanFinTwo`: `h : Fin 4 → ℝ` satisfies
wall crossing iff `0 < h 0 + h 1` and `0 < h 2 + h 3`. -/
theorem satisfiesWallCrossing_quadrantFanFinTwo_iff (h : Fin 4 → ℝ) :
    quadrantFanFinTwo.SatisfiesWallCrossing quadrantRaysFinTwo h ↔
      0 < h 0 + h 1 ∧ 0 < h 2 + h 3 := by
  let R₁ := PointedCone.hull ℝ ({(1 : ℝ)} : Set ℝ)
  let Rₙ := PointedCone.hull ℝ ({(-1 : ℝ)} : Set ℝ)
  have hR₁_cone : R₁ ∈ coordLineFan.cones := Or.inr (Or.inl rfl)
  have hRₙ_cone : Rₙ ∈ coordLineFan.cones := Or.inr (Or.inr (Set.mem_singleton _))
  have hmem_qc (s₀ s₁ : PointedCone ℝ ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ quadrantCone s₀ s₁ ↔ x 0 ∈ s₀ ∧ x 1 ∈ s₁ :=
    ⟨fun ⟨f, hf, hfx⟩ ↦ ⟨by simpa [← hfx] using hf 0 trivial, by simpa [← hfx] using hf 1 trivial⟩,
     fun ⟨h0, h1⟩ ↦ ⟨![x 0, x 1], fun k _ ↦ by fin_cases k <;> assumption,
       by ext k; fin_cases k <;> simp⟩⟩
  have hm_1 {x : ℝ} : x ∈ R₁ ↔ 0 ≤ x :=
    ⟨fun hm ↦ by obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hm; simpa using hr,
     fun hx ↦ PointedCone.mem_hull_singleton.mpr ⟨x, hx, by simp⟩⟩
  have hm_n {x : ℝ} : x ∈ Rₙ ↔ x ≤ 0 := by
    refine ⟨fun hm ↦ ?_, fun hx ↦ PointedCone.mem_hull_singleton.mpr
      ⟨-x, neg_nonneg.mpr hx, by simp⟩⟩
    obtain ⟨r, hr, hx⟩ := PointedCone.mem_hull_singleton.mp hm
    linarith [show -r = x by simpa using hx]
  have hmem_00 (t : Fin 4) : quadrantRaysFinTwo t ∈ quadrantCone R₁ R₁ ↔ t = 0 ∨ t = 2 := by
    rw [hmem_qc, hm_1, hm_1, quadrantRaysFinTwo_apply t 0, quadrantRaysFinTwo_apply t 1]
    fin_cases t <;> simp
  have hmem_10 (t : Fin 4) : quadrantRaysFinTwo t ∈ quadrantCone Rₙ R₁ ↔ t = 1 ∨ t = 2 := by
    rw [hmem_qc, hm_n, hm_1, quadrantRaysFinTwo_apply t 0, quadrantRaysFinTwo_apply t 1]
    fin_cases t <;> simp
  have hmem_01 (t : Fin 4) : quadrantRaysFinTwo t ∈ quadrantCone R₁ Rₙ ↔ t = 0 ∨ t = 3 := by
    rw [hmem_qc, hm_1, hm_n, quadrantRaysFinTwo_apply t 0, quadrantRaysFinTwo_apply t 1]
    fin_cases t <;> simp
  have mk_ch (s₀ s₁ : PointedCone ℝ ℝ) (hs₀ : s₀ ∈ coordLineFan.cones)
      (hs₁ : s₁ ∈ coordLineFan.cones) (a b : Fin 4) (hab : a ≠ b)
      (hm : ∀ t : Fin 4, quadrantRaysFinTwo t ∈ quadrantCone s₀ s₁ ↔ t = a ∨ t = b) :
      quadrantFanFinTwo.IsChamber (quadrantCone s₀ s₁) := by
    rw [isChamber_iff_card_activeRays isSimplicial_quadrantFanFinTwo
      hasRayGenerators_quadrantFanFinTwo, finrank_euclideanSpace_fin]
    refine ⟨⟨Submodule.pi Set.univ ![s₀, s₁], ⟨![s₀, s₁], fun k ↦ by fin_cases k <;> assumption,
      rfl⟩, rfl⟩, ?_⟩
    rw [show activeRays quadrantRaysFinTwo (quadrantCone s₀ s₁) = {a, b} by
      ext t; rw [mem_activeRays_iff, hm]; simp]
    exact Finset.card_pair hab
  have hch_00 := mk_ch R₁ R₁ hR₁_cone hR₁_cone 0 2 (by decide) hmem_00
  have hch_10 := mk_ch Rₙ R₁ hRₙ_cone hR₁_cone 1 2 (by decide) hmem_10
  have hch_01 := mk_ch R₁ Rₙ hR₁_cone hRₙ_cone 0 3 (by decide) hmem_01
  constructor
  · intro hWC
    have hx := hWC ⟨hch_00, hch_10, by decide, (hmem_00 0).mpr (Or.inl rfl),
      (hmem_10 1).mpr (Or.inl rfl), fun t ↦ by rw [hmem_00, hmem_10]; fin_cases t <;> decide⟩
      1 1 0 zero_lt_one zero_lt_one (fun _ _ ↦ rfl) (by
        ext k; fin_cases k <;> simp [quadrantRaysFinTwo_apply])
    have hy := hWC ⟨hch_00, hch_01, by decide, (hmem_00 2).mpr (Or.inr rfl),
      (hmem_01 3).mpr (Or.inr rfl), fun t ↦ by rw [hmem_00, hmem_01]; fin_cases t <;> decide⟩
      1 1 0 zero_lt_one zero_lt_one (fun _ _ ↦ rfl) (by
        ext k; fin_cases k <;> simp [quadrantRaysFinTwo_apply])
    exact ⟨by simpa using hx, by simpa using hy⟩
  · rintro ⟨hx_pos, hy_pos⟩
    rw [satisfiesWallCrossing_iff_lt_chamberVertex
      isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo h]
    classical
    intro σ τ r s hadj
    let opp : Fin 4 → Fin 4 := ![1, 0, 3, 2]
    have hopp_neg (i : Fin 4) : quadrantRaysFinTwo (opp i) = -quadrantRaysFinTwo i := by
      fin_cases i <;> ext k <;> fin_cases k <;>
        simp [opp, quadrantRaysFinTwo_apply, PiLp.neg_apply]
    have hch_opp {ω} (hω : quadrantFanFinTwo.IsChamber ω) (i : Fin 4) :
        quadrantRaysFinTwo i ∈ ω ↔ quadrantRaysFinTwo (opp i) ∉ ω := by
      have hc : (activeRays quadrantRaysFinTwo ω).card = 2 := by
        simpa [finrank_euclideanSpace_fin] using ((isChamber_iff_card_activeRays
          isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo).mp hω).2
      have hsal (j : Fin 4) :
          ¬ (quadrantRaysFinTwo j ∈ ω ∧ quadrantRaysFinTwo (opp j) ∈ ω) := fun ⟨h1, h2⟩ ↦
        quadrantFanFinTwo.salient hω.1 _ h1 (hasRayGenerators_quadrantFanFinTwo.ne_zero j)
          (hopp_neg j ▸ h2)
      refine ⟨fun h1 h2 ↦ hsal i ⟨h1, h2⟩, fun ho ↦ by_contra fun hi ↦ ?_⟩
      let j : Fin 4 := if i.val < 2 then 2 else 0
      have heq : activeRays quadrantRaysFinTwo ω = {j, opp j} :=
        Finset.eq_of_subset_of_card_le (fun t ht ↦ by
          have hmt := mem_activeRays_iff.mp ht
          have hne1 : t ≠ i := fun e ↦ hi (e ▸ hmt)
          have hne2 : t ≠ opp i := fun e ↦ ho (e ▸ hmt)
          fin_cases i <;> fin_cases t <;> simp_all [opp, j]) (by rw [hc]; exact Finset.card_le_two)
      exact hsal j ⟨mem_activeRays_iff.mp (heq ▸ Finset.mem_insert_self j _),
        mem_activeRays_iff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hr_opp_τ : quadrantRaysFinTwo (opp r) ∈ τ :=
      by_contra fun hn ↦ hadj.notMem_right ((hch_opp hadj.2.1 r).mpr hn)
    have hs_eq : s = opp r := by_contra fun hs_ne ↦
      (hch_opp hadj.1 r).mp hadj.2.2.2.1
        ((hadj.2.2.2.2.2 (opp r)).mpr ⟨hr_opp_τ, Ne.symm hs_ne⟩).1
    rw [hs_eq, hopp_neg r, inner_neg_left, inner_chamberVertex_eq isSimplicial_quadrantFanFinTwo
      hasRayGenerators_quadrantFanFinTwo hadj.1 h (mem_activeRays_iff.mpr hadj.2.2.2.1)]
    fin_cases r <;> dsimp [opp] <;> linarith

/-- Positive polytopality witness on `quadrantFanFinTwo`: `fun _ ↦ 1` satisfies wall crossing and
gives `hP.normalFan hInt = quadrantFanFinTwo`. -/
theorem exists_normalFan_quadrantFanFinTwo_ones :
    ∃ (hP : IsPolytope (facetPolyhedron quadrantRaysFinTwo (fun _ ↦ 1)))
      (hInt : (interior (facetPolyhedron quadrantRaysFinTwo (fun _ ↦ 1))).Nonempty),
      hP.normalFan hInt = quadrantFanFinTwo :=
  (normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing isComplete_quadrantFanFinTwo
    isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo _).mpr
    ((satisfiesWallCrossing_quadrantFanFinTwo_iff _).mpr ⟨by norm_num, by norm_num⟩)

/-- Sharpness witness on `quadrantFanFinTwo`: violating `0 < h 0 + h 1` breaks realizability. -/
theorem not_exists_normalFan_quadrantFanFinTwo_sharp :
    ¬ ∃ (hP : IsPolytope (facetPolyhedron quadrantRaysFinTwo ![1, -1, 1, 1]))
      (hInt : (interior (facetPolyhedron quadrantRaysFinTwo ![1, -1, 1, 1])).Nonempty),
      hP.normalFan hInt = quadrantFanFinTwo := by
  rw [normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing isComplete_quadrantFanFinTwo
    isSimplicial_quadrantFanFinTwo hasRayGenerators_quadrantFanFinTwo,
    satisfiesWallCrossing_quadrantFanFinTwo_iff]
  norm_num

end Witnesses

end Convex.PolyhedralFan
