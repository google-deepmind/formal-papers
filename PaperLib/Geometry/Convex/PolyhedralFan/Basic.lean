module

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.Order.Preorder.Finite
public import TauCeti.Geometry.Convex.Cone.Basic
public import TauCeti.Geometry.Convex.Cone.Face.Basic

import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Real Polyhedral Fans, Carrier Cones, Normal Fans, and Products

Real polyhedral fans in real vector spaces, normed spaces, and inner product spaces (without
requiring a rational lattice), relative-interior partitions and carrier cones, normal fans of
full-dimensional convex polytopes, support-function linearity on normal cones, and finite Cartesian
products of fans:

- **Real polyhedral fans (`Convex.PolyhedralFan E`)**: finite families of finitely generated salient
  pointed cones closed under faces and meeting in common faces; support, completeness,
  simpliciality, linear-equivalence transport (`mapEquiv`), refinement (`Refines`), and coarsest
  common refinement (`coarsestCommonRefinement`).
- **Relative-interior partition & carrier cones (`PolyhedralFan.carrier`)**: equality of a cone face
  meeting the relative interior (`PointedCone.IsFaceOf.eq_of_mem_intrinsicInterior`), unique
  relative-interior face decomposition of finitely generated cones, disjointness of relative
  interiors, and `Δ.carrier x` as both unique relative-interior cone and least cone containing `x`.
- **Support-function linearity & normal fans (`Convex.normalPointedCone`, `IsPolytope.normalFan`)**:
  `K.innerSupportFun u = ⟪u, p⟫` and conewise linearity on `Convex.normalCone (K : Set E) F`, plus
  the complete normal fan of a full-dimensional polytope with `carrier u = N_P(supportFaceSet P u)`.
- **Finite Cartesian products (`PolyhedralFan.pi`)**: product cones in `m → E` over `[Fintype m]`,
  preserving support, completeness, and simpliciality.

## Main declarations

- `Convex.PolyhedralFan`, `Convex.PolyhedralFan.support`, `Convex.PolyhedralFan.IsComplete`,
  `Convex.PolyhedralFan.IsSimplicial`, `Convex.PolyhedralFan.Refines`,
  `Convex.PolyhedralFan.coarsestCommonRefinement`, `Convex.PolyhedralFan.mapEquiv`,
  `Convex.PolyhedralFan.pi`.
- `PointedCone.IsFaceOf.eq_of_mem_intrinsicInterior`,
  `PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior`, `Convex.PolyhedralFan.carrier`,
  `Convex.PolyhedralFan.carrier_mem_cones`, `Convex.PolyhedralFan.mem_intrinsicInterior_carrier`,
  `Convex.PolyhedralFan.eq_carrier_of_mem_intrinsicInterior`, `Convex.PolyhedralFan.carrier_le_iff`.
- `ConvexBody.innerSupportFun_eq_inner_of_mem_normalCone`,
  `ConvexBody.innerSupportFun_add_of_mem_normalCone`, `Convex.normalPointedCone`,
  `Convex.IsPolytope.normalFan`, `Convex.IsPolytope.isComplete_normalFan`,
  `Convex.IsPolytope.carrier_normalFan`.

## References

* Damjan Škulj, *Normal cones corresponding to credal sets of lower probabilities*,
  arXiv:2201.10161 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Intrinsic interior of pointed cone faces -/

namespace PointedCone
section NormedConeFace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a face `τ` of `σ` contains a point in `intrinsicInterior ℝ (σ : Set E)`, then `τ = σ`. -/
theorem IsFaceOf.eq_of_mem_intrinsicInterior {σ τ : PointedCone ℝ E} (hτ : τ.IsFaceOf σ)
    {x : E} (hx_int : x ∈ intrinsicInterior ℝ (σ : Set E)) (hx_mem : x ∈ τ) : τ = σ := by
  refine le_antisymm hτ.le fun y hy ↦ ?_
  have hv : x - y ∈ (affineSpan ℝ (σ : Set E)).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx_int) hy
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  have hsum : ε • y + (x + ε • (x - y)) = (1 + ε) • x := by rw [smul_sub, add_smul, one_smul]; abel
  exact hτ.mem_of_smul_add_mem hy hε_mem hε_pos
    (hsum ▸ PointedCone.smul_mem τ (by positivity) hx_mem)

variable [FiniteDimensional ℝ E]

/-- Every finitely generated pointed cone in a finite-dimensional real normed space is closed. -/
theorem FG.isClosed {σ : PointedCone ℝ E} (hσ : σ.FG) : IsClosed (σ : Set E) := by
  obtain ⟨S, hS⟩ := (PointedCone.fg_iff_dualFG (C := σ)).mp hσ
  rw [show (σ : Set E) = ⋂ f ∈ S, {x : E | 0 ≤ f x} by
    ext x; rw [← hS]; simp [PointedCone.mem_dual]]
  exact isClosed_biInter fun f _ ↦ isClosed_le continuous_const f.continuous_of_finiteDimensional

/-- Every point `x ∈ σ` of a finitely generated pointed cone in a finite-dimensional real normed
space lies in the relative interior of a unique face of `σ`. -/
theorem FG.existsUnique_isFaceOf_mem_intrinsicInterior {σ : PointedCone ℝ E} (hσ : σ.FG)
    {x : E} (hx : x ∈ σ) :
    ∃! τ : PointedCone ℝ E, τ.IsFaceOf σ ∧ x ∈ intrinsicInterior ℝ (τ : Set E) := by
  have _ : Finite σ.Face := PointedCone.FG.finite_face hσ
  let T : Set σ.Face := {F : σ.Face | x ∈ F}
  obtain ⟨F₀, hF₀T, hF₀min⟩ := (Set.toFinite T).exists_minimal ⟨⟨σ, IsFaceOf.refl σ⟩, hx⟩
  have hF₀_least : ∀ F : σ.Face, x ∈ F → F₀ ≤ F := fun F hF ↦ by
    have hinf : F₀ ⊓ F ∈ T := ⟨hF₀T, hF⟩
    exact (hF₀min hinf inf_le_left).trans inf_le_right
  let τ : PointedCone ℝ E := F₀.toPointedCone
  have hτ_face : τ.IsFaceOf σ := F₀.isFaceOf
  have hτ_fg : τ.FG := by
    obtain ⟨s, hs⟩ := hσ; classical
    rw [hτ_face.eq_hull_inter_of_eq_hull hs.symm]
    exact Submodule.fg_span (s.finite_toSet.inter_of_left _)
  have hx_int : x ∈ intrinsicInterior ℝ (τ : Set E) := by
    obtain ⟨S, hS⟩ := (PointedCone.fg_iff_dualFG (C := τ)).mp hτ_fg
    let g : S → (E →ᴬ[ℝ] ℝ) := fun f ↦ (-f.val.toContinuousLinearMap).toContinuousAffineMap
    have hpres : (τ : Set E) = {y : E | y ∈ affineSpan ℝ (τ : Set E) ∧ ∀ f : S, g f y ≤ 0} := by
      ext y
      refine ⟨fun hy ↦ ⟨subset_affineSpan ℝ _ hy, ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
      · rw [← hS] at hy; simpa [g, PointedCone.mem_dual] using hy
      · rw [← hS]; simpa [g, PointedCone.mem_dual] using hy
    rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hpres]
    refine ⟨hF₀T, fun f ⟨p, hpτ, hgp⟩ ↦ ?_⟩
    have hpf : 0 < f.val p := by simpa [g] using hgp
    have hf_nn : ∀ y ∈ τ, 0 ≤ f.val y := fun y hy ↦ by rw [← hS] at hy; exact hy f.property
    suffices hfx_ne : f.val x ≠ 0 by simpa [g] using lt_of_le_of_ne (hf_nn x hF₀T) hfx_ne.symm
    intro hfx0
    let τ' : PointedCone ℝ E := τ ⊓ PointedCone.ofSubmodule (LinearMap.ker f.val)
    have hτ'_face : τ'.IsFaceOf σ := (PointedCone.isFaceOf_inf_ker hf_nn).trans hτ_face
    exact hpf.ne' (hF₀_least ⟨τ', hτ'_face⟩ ⟨hF₀T, hfx0⟩ hpτ).2
  refine ⟨τ, ⟨hτ_face, hx_int⟩, fun υ ⟨hυ_face, hx_υ⟩ ↦ ?_⟩
  have hτ_υ : τ.IsFaceOf υ := (IsFaceOf.isFaceOf_iff_le hτ_face hυ_face).mpr
    (hF₀_least ⟨υ, hυ_face⟩ (intrinsicInterior_subset hx_υ))
  exact (hτ_υ.eq_of_mem_intrinsicInterior hx_υ (intrinsicInterior_subset hx_int)).symm

end NormedConeFace

end PointedCone

/-! ### 2. Real polyhedral fans and refinement -/

namespace Convex

/-- A **real polyhedral fan** in a real vector space `E` is a finite collection of finitely
generated salient pointed cones closed under faces, with pairwise intersections faces of each. -/
structure PolyhedralFan (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The set of pointed cones belonging to the fan. -/
  cones : Set (PointedCone ℝ E)
  /-- A polyhedral fan contains only finitely many cones. -/
  finite_cones : cones.Finite
  /-- Every cone in the fan is finitely generated over `ℝ≥0`. -/
  isFG : ∀ ⦃σ⦄, σ ∈ cones → σ.FG
  /-- Every cone in the fan is salient (`σ ∩ -σ = {0}`). -/
  salient : ∀ ⦃σ⦄, σ ∈ cones → (σ : ConvexCone ℝ E).Salient
  /-- The fan is closed under passing to faces. -/
  mem_of_isFaceOf : ∀ ⦃σ τ⦄, σ ∈ cones → τ.IsFaceOf σ → τ ∈ cones
  /-- The intersection of any two cones in the fan is a face of the left cone. -/
  inf_isFaceOf_left : ∀ ⦃σ τ⦄, σ ∈ cones → τ ∈ cones → (σ ⊓ τ).IsFaceOf σ

namespace PolyhedralFan

section ModuleBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (Δ : PolyhedralFan E) {σ τ : PointedCone ℝ E}

/-- Two polyhedral fans are equal if and only if they have the same set of cones. -/
@[ext]
theorem ext {Δ₁ Δ₂ : PolyhedralFan E} (h : Δ₁.cones = Δ₂.cones) : Δ₁ = Δ₂ := by
  cases Δ₁; cases Δ₂; cases h; rfl

/-- The intersection of any two cones of `Δ` is a face of the right cone. -/
theorem inf_isFaceOf_right {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) :
    (σ ⊓ τ).IsFaceOf τ := inf_comm σ τ ▸ Δ.inf_isFaceOf_left hτ hσ

/-- The intersection of two cones of `Δ` belongs to `Δ`. -/
theorem inf_mem {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) : σ ⊓ τ ∈ Δ.cones :=
  Δ.mem_of_isFaceOf hσ (Δ.inf_isFaceOf_left hσ hτ)

/-- The cones of a polyhedral fan form a meet-semilattice under intersection. -/
instance instSemilatticeInfCones : SemilatticeInf Δ.cones :=
  Subtype.semilatticeInf fun _ _ ↦ Δ.inf_mem

/-- Coercing the meet of two fan cones yields their intersection as pointed cones. -/
@[simp, norm_cast]
theorem coe_inf (σ τ : Δ.cones) : ((σ ⊓ τ : Δ.cones) : PointedCone ℝ E) = σ.val ⊓ τ.val := rfl

/-- The subtype of cones of a polyhedral fan is finite. -/
instance instFiniteCones : Finite Δ.cones := Δ.finite_cones.to_subtype

/-- Inclusion between cones of `Δ` implies the face relation. -/
theorem isFaceOf_of_le {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) (h : τ ≤ σ) :
    τ.IsFaceOf σ := inf_eq_left.mpr h ▸ Δ.inf_isFaceOf_right hτ hσ

/-- Every nonempty polyhedral fan contains the zero cone `⊥`. -/
theorem bot_mem {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) : (⊥ : PointedCone ℝ E) ∈ Δ.cones :=
  Δ.mem_of_isFaceOf hσ (Δ.salient hσ).bot_isFaceOf

/-- The **support** `|Δ|` of a polyhedral fan is the union of its cones. -/
def support : Set E := ⋃ σ ∈ Δ.cones, (σ : Set E)

/-- Definitional unfolding of `PolyhedralFan.support`. -/
theorem support_def : Δ.support = ⋃ σ ∈ Δ.cones, (σ : Set E) := rfl

/-- A vector belongs to `Δ.support` if and only if it belongs to some cone of `Δ`. -/
@[simp, grind =]
theorem mem_support {x : E} : x ∈ Δ.support ↔ ∃ σ ∈ Δ.cones, x ∈ σ := by simp [support]

/-- Every cone of `Δ` is contained in `Δ.support`. -/
theorem subset_support {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) : (σ : Set E) ⊆ Δ.support :=
  fun _ hx ↦ Δ.mem_support.mpr ⟨σ, hσ, hx⟩

/-- The origin belongs to the support of every nonempty polyhedral fan. -/
theorem zero_mem_support {Δ : PolyhedralFan E} (hσ : σ ∈ Δ.cones) : (0 : E) ∈ Δ.support :=
  Δ.mem_support.mpr ⟨σ, hσ, σ.zero_mem⟩

/-- A polyhedral fan is **complete** if its support is the entire ambient vector space `E`. -/
def IsComplete : Prop := Δ.support = Set.univ

/-- Definitional unfolding of `PolyhedralFan.IsComplete`. -/
theorem isComplete_def : Δ.IsComplete = (Δ.support = Set.univ) := rfl

/-- Pointwise characterization of completeness of a polyhedral fan. -/
@[grind =]
theorem isComplete_iff : Δ.IsComplete ↔ ∀ x : E, ∃ σ ∈ Δ.cones, x ∈ σ := by
  simp [IsComplete, Set.eq_univ_iff_forall]

/-- Every complete polyhedral fan contains `⊥`. -/
theorem IsComplete.bot_mem {Δ : PolyhedralFan E} (h : Δ.IsComplete) :
    (⊥ : PointedCone ℝ E) ∈ Δ.cones :=
  let ⟨_, hσ, _⟩ := Δ.isComplete_iff.mp h 0; Δ.bot_mem hσ

/-- A polyhedral fan is **simplicial** if every cone in it is simplicial. -/
def IsSimplicial : Prop := ∀ ⦃σ⦄, σ ∈ Δ.cones → σ.IsSimplicial

/-- Definitional unfolding of `PolyhedralFan.IsSimplicial`. -/
theorem isSimplicial_def : Δ.IsSimplicial = ∀ ⦃σ⦄, σ ∈ Δ.cones → σ.IsSimplicial := rfl

/-- Characterization of `PolyhedralFan.IsSimplicial`. -/
@[grind =]
theorem isSimplicial_iff : Δ.IsSimplicial ↔ ∀ σ ∈ Δ.cones, σ.IsSimplicial := Iff.rfl

/-- A polyhedral fan `Δ` **refines** `Δ'` if every cone of `Δ'` is a union of cones of `Δ`. -/
def Refines (Δ Δ' : PolyhedralFan E) : Prop :=
  ∀ ⦃τ⦄, τ ∈ Δ'.cones → ∃ S ⊆ Δ.cones, (τ : Set E) = ⋃ σ ∈ S, (σ : Set E)

/-- Definitional unfolding of `PolyhedralFan.Refines`. -/
theorem refines_def (Δ Δ' : PolyhedralFan E) :
    Δ.Refines Δ' = ∀ ⦃τ⦄, τ ∈ Δ'.cones → ∃ S ⊆ Δ.cones, (τ : Set E) = ⋃ σ ∈ S, (σ : Set E) := rfl

/-- Equivalent characterization of `Refines`: every cone `τ ∈ Δ'.cones` equals the union of the
cones of `Δ` contained in `τ`. -/
@[simp, grind =]
theorem refines_iff {Δ Δ' : PolyhedralFan E} :
    Δ.Refines Δ' ↔ ∀ τ ∈ Δ'.cones, (τ : Set E) = ⋃ σ ∈ {σ ∈ Δ.cones | σ ≤ τ}, (σ : Set E) := by
  refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ⟨{σ ∈ Δ.cones | σ ≤ τ}, fun _ hσ ↦ hσ.1, h τ hτ⟩⟩
  obtain ⟨S, hS, hEq⟩ := h hτ
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun σ hσ ↦ hσ.2)
  rw [hEq] at hx; obtain ⟨σ, hσS, hxσ⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, ⟨hS hσS, fun y hy ↦ by
    change y ∈ (τ : Set E); rw [hEq]; exact mem_biUnion hσS hy⟩, hxσ⟩

/-- Refinement of polyhedral fans is reflexive. -/
@[refl]
theorem Refines.refl (Δ : PolyhedralFan E) : Δ.Refines Δ :=
  fun τ hτ ↦ ⟨{τ}, singleton_subset_iff.mpr hτ, by simp⟩

/-- Refinement of polyhedral fans is transitive. -/
theorem Refines.trans {Δ₁ Δ₂ Δ₃ : PolyhedralFan E} (h₁₂ : Δ₁.Refines Δ₂) (h₂₃ : Δ₂.Refines Δ₃) :
    Δ₁.Refines Δ₃ := by
  rw [refines_iff] at h₁₂ h₂₃ ⊢; intro ω hω
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun σ hσ ↦ hσ.2)
  rw [h₂₃ ω hω] at hx; obtain ⟨τ, ⟨hτ, hτω⟩, hxτ⟩ := mem_iUnion₂.mp hx
  rw [h₁₂ τ hτ] at hxτ; obtain ⟨σ, ⟨hσ, hστ⟩, hxσ⟩ := mem_iUnion₂.mp hxτ
  exact mem_iUnion₂.mpr ⟨σ, ⟨hσ, hστ.trans hτω⟩, hxσ⟩

/-- If `Δ` refines `Δ'`, then `Δ'.support ⊆ Δ.support`. -/
theorem Refines.support_subset {Δ Δ' : PolyhedralFan E} (h : Δ.Refines Δ') :
    Δ'.support ⊆ Δ.support := fun x hx ↦ by
  obtain ⟨τ, hτ, hxτ⟩ := Δ'.mem_support.mp hx
  have hxτ' : x ∈ (τ : Set E) := hxτ; rw [refines_iff.mp h τ hτ] at hxτ'
  obtain ⟨σ, ⟨hσ, -⟩, hxσ⟩ := mem_iUnion₂.mp hxτ'
  exact Δ.subset_support hσ hxσ

end ModuleBasic

section MapEquiv

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Transport a polyhedral fan along a linear equivalence `e : E ≃ₗ[ℝ] F`. -/
def mapEquiv (e : E ≃ₗ[ℝ] F) (Δ : PolyhedralFan E) : PolyhedralFan F where
  cones := PointedCone.map (e : E →ₗ[ℝ] F) '' Δ.cones
  finite_cones := Δ.finite_cones.image _
  isFG := by
    rintro _ ⟨σ, hσ, rfl⟩; exact (Δ.isFG hσ).map ((e : E →ₗ[ℝ] F).restrictScalars (Nonneg ℝ))
  salient := by rintro _ ⟨σ, hσ, rfl⟩; exact (Δ.salient hσ).map e.injective
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    refine ⟨τ.map (e.symm : F →ₗ[ℝ] E), Δ.mem_of_isFaceOf hσ ?_, ?_⟩
    · have hmap := hτ.map (e.symm : F →ₗ[ℝ] E) e.symm.injective
      rwa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] at hmap
    · rw [PointedCone.map_map, e.comp_symm, PointedCone.map_id]
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have hinf : PointedCone.map (e : E →ₗ[ℝ] F) (σ ⊓ τ) =
        PointedCone.map (e : E →ₗ[ℝ] F) σ ⊓ PointedCone.map (e : E →ₗ[ℝ] F) τ := by
      ext y; simp only [Submodule.mem_inf, PointedCone.mem_map]
      refine ⟨fun ⟨x, ⟨hxσ, hxτ⟩, hy⟩ ↦ ⟨⟨x, hxσ, hy⟩, ⟨x, hxτ, hy⟩⟩, ?_⟩
      rintro ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
      obtain rfl := e.injective (hy₁.trans hy₂.symm); exact ⟨x₁, ⟨hx₁, hx₂⟩, hy₁⟩
    rw [← hinf]; exact (Δ.inf_isFaceOf_left hσ hτ).map_equiv e

/-- Cones of `Δ.mapEquiv e` are images of cones of `Δ`. -/
@[simp, grind =]
theorem mem_mapEquiv_cones (Δ : PolyhedralFan E) (e : E ≃ₗ[ℝ] F) {τ : PointedCone ℝ F} :
    τ ∈ (Δ.mapEquiv e).cones ↔ ∃ σ ∈ Δ.cones, PointedCone.map (e : E →ₗ[ℝ] F) σ = τ := Iff.rfl

/-- The support of `Δ.mapEquiv e` is `e '' Δ.support`. -/
@[simp, grind =]
theorem support_mapEquiv (Δ : PolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).support = e '' Δ.support := by
  ext y; simp only [mem_support, mem_mapEquiv_cones, mem_image]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, x, hx, hy⟩ ↦ ⟨x, ⟨σ, hσ, hx⟩, hy⟩,
    fun ⟨x, ⟨σ, hσ, hx⟩, hy⟩ ↦ ⟨PointedCone.map (e : E →ₗ[ℝ] F) σ, ⟨σ, hσ, rfl⟩, x, hx, hy⟩⟩

/-- `Δ.mapEquiv e` is complete if and only if `Δ` is complete. -/
theorem isComplete_mapEquiv_iff (Δ : PolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).IsComplete ↔ Δ.IsComplete := by
  rw [IsComplete, IsComplete, support_mapEquiv]
  refine ⟨fun h ↦ eq_univ_of_forall fun x ↦ ?_,
    fun h ↦ by rw [h, image_univ]; exact e.surjective.range_eq⟩
  obtain ⟨x', hx', hex⟩ := h.ge (mem_univ (e x)); exact e.injective hex ▸ hx'

/-- If `Δ` is simplicial, then `Δ.mapEquiv e` is simplicial. -/
theorem IsSimplicial.mapEquiv {Δ : PolyhedralFan E} (h : Δ.IsSimplicial) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).IsSimplicial := by
  rintro _ ⟨σ, hσ, rfl⟩; obtain ⟨s, hsfin, hli, rfl⟩ := h hσ
  refine ⟨e '' s, hsfin.image e,
    hli.image (f := (e : E →ₗ[ℝ] F))
      (by rw [LinearMap.ker_eq_bot.mpr e.injective]; exact disjoint_bot_right),
    by simp [PointedCone.map, Submodule.map_span]⟩

/-- `Δ.mapEquiv e` is simplicial if and only if `Δ` is simplicial. -/
theorem isSimplicial_mapEquiv_iff (Δ : PolyhedralFan E) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).IsSimplicial ↔ Δ.IsSimplicial := by
  refine ⟨fun h σ hσ ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have hmem : PointedCone.map (e.symm : F →ₗ[ℝ] E) (PointedCone.map (e : E →ₗ[ℝ] F) σ) ∈
      ((Δ.mapEquiv e).mapEquiv e.symm).cones :=
    ⟨PointedCone.map (e : E →ₗ[ℝ] F) σ, ⟨σ, hσ, rfl⟩, rfl⟩
  simpa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] using (h.mapEquiv e.symm) hmem

end MapEquiv

section CoarsestCommonRefinement

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

/-- The **coarsest common refinement** `Δ₁ ∧ Δ₂` of two polyhedral fans in a finite-dimensional real
vector space, consisting of all pairwise intersections `σ₁ ⊓ σ₂`. -/
def coarsestCommonRefinement (Δ₁ Δ₂ : PolyhedralFan E) : PolyhedralFan E where
  cones := {τ | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂}
  finite_cones := by
    rw [show {τ : PointedCone ℝ E | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂} =
      (fun p : PointedCone ℝ E × PointedCone ℝ E ↦ p.1 ⊓ p.2) '' (Δ₁.cones ×ˢ Δ₂.cones) by
      ext τ; simp only [mem_ofPred_eq, mem_image, Prod.exists, mem_prod]
      exact ⟨fun ⟨σ₁, hσ₁, σ₂, hσ₂, hEq⟩ ↦ ⟨σ₁, σ₂, ⟨hσ₁, hσ₂⟩, hEq.symm⟩,
        fun ⟨σ₁, σ₂, ⟨hσ₁, hσ₂⟩, hEq⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, hEq.symm⟩⟩]
    exact (Δ₁.finite_cones.prod Δ₂.finite_cones).image _
  isFG := by
    rintro _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    exact PointedCone.fg_iff_dualFG.mpr ((PointedCone.fg_iff_dualFG.mp (Δ₁.isFG hσ₁)).inf
      (PointedCone.fg_iff_dualFG.mp (Δ₂.isFG hσ₂)))
  salient := by rintro _ ⟨σ₁, hσ₁, -, -, rfl⟩; exact (Δ₁.salient hσ₁).anti fun _ hx ↦ hx.1
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ hτ
    let p : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E := LinearMap.id
    have hfg : (σ₁ ⊓ σ₂).FG := PointedCone.fg_iff_dualFG.mpr
      ((PointedCone.fg_iff_dualFG.mp (Δ₁.isFG hσ₁)).inf
        (PointedCone.fg_iff_dualFG.mp (Δ₂.isFG hσ₂)))
    obtain ⟨f, hf, rfl⟩ := hτ.exists_nonneg_linear_inf_ker hfg
    have hdual_eq : PointedCone.dual p.flip ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) =
        PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂ := by
      have hsup_fg : (PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂).FG :=
        ((PointedCone.DualFG.dual_of_fg p.flip (Δ₁.isFG hσ₁)).fg).sup
          ((PointedCone.DualFG.dual_of_fg p.flip (Δ₂.isFG hσ₂)).fg)
      have hbipolar : PointedCone.dual p
          (PointedCone.dual p.flip σ₁ ⊔ PointedCone.dual p.flip σ₂ : PointedCone ℝ _) =
          σ₁ ⊓ σ₂ := by
        rw [PointedCone.dual_sup, PointedCone.dual_union,
          (Δ₁.isFG hσ₁).cone_dual_dual_flip_id, (Δ₂.isFG hσ₂).cone_dual_dual_flip_id]
      refine le_antisymm (fun g hg ↦ ?_)
        (sup_le (PointedCone.dual_anti fun _ hx ↦ hx.1) (PointedCone.dual_anti fun _ hx ↦ hx.2))
      by_contra hg_not
      obtain ⟨Ψ, hΨ, hΨg⟩ := hsup_fg.exists_cone_dual_nonneg_and_lt_zero hg_not
      let x : E := (Module.evalEquiv ℝ E).symm Ψ
      have hx_mem : x ∈ σ₁ ⊓ σ₂ := by rw [← hbipolar]; intro h hh; simpa [x, p] using hΨ h hh
      have hgx : 0 ≤ g x := by simpa [p] using hg hx_mem
      have hΨg_eq : Ψ g = g x := by simp [x]
      linarith
    have hf_mem : f ∈ PointedCone.dual p.flip ((σ₁ ⊓ σ₂ : PointedCone ℝ E) : Set E) :=
      fun _ hx ↦ hf _ hx
    rw [hdual_eq] at hf_mem; obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf_mem
    have hf₁' : ∀ x ∈ σ₁, 0 ≤ f₁ x := fun _ hx ↦ hf₁ hx
    have hf₂' : ∀ x ∈ σ₂, 0 ≤ f₂ x := fun _ hx ↦ hf₂ hx
    refine ⟨_, Δ₁.mem_of_isFaceOf hσ₁ (PointedCone.isFaceOf_inf_ker hf₁'),
      _, Δ₂.mem_of_isFaceOf hσ₂ (PointedCone.isFaceOf_inf_ker hf₂'), ?_⟩
    ext x
    simp only [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker,
      LinearMap.add_apply]
    exact ⟨fun ⟨⟨hx₁, hx₂⟩, hsum⟩ ↦
      let ⟨h0₁, h0₂⟩ := (add_eq_zero_iff_of_nonneg (hf₁' x hx₁) (hf₂' x hx₂)).mp hsum
      ⟨⟨hx₁, h0₁⟩, ⟨hx₂, h0₂⟩⟩,
      fun ⟨⟨hx₁, h0₁⟩, ⟨hx₂, h0₂⟩⟩ ↦ ⟨⟨hx₁, hx₂⟩, by rw [h0₁, h0₂, add_zero]⟩⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩ ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
    rw [show (σ₁ ⊓ σ₂) ⊓ (τ₁ ⊓ τ₂) = (σ₁ ⊓ τ₁) ⊓ (σ₂ ⊓ τ₂) by ac_rfl]
    exact (Δ₁.inf_isFaceOf_left hσ₁ hτ₁).inf (Δ₂.inf_isFaceOf_left hσ₂ hτ₂)

/-- Definitional unfolding of `coarsestCommonRefinement.cones`. -/
theorem coarsestCommonRefinement_cones_def (Δ₁ Δ₂ : PolyhedralFan E) :
    (Δ₁.coarsestCommonRefinement Δ₂).cones =
      {τ | ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂} := rfl

/-- Membership in `(Δ₁.coarsestCommonRefinement Δ₂).cones`. -/
@[simp, grind =]
theorem mem_coarsestCommonRefinement_cones {Δ₁ Δ₂ : PolyhedralFan E} {τ : PointedCone ℝ E} :
    τ ∈ (Δ₁.coarsestCommonRefinement Δ₂).cones ↔
      ∃ σ₁ ∈ Δ₁.cones, ∃ σ₂ ∈ Δ₂.cones, τ = σ₁ ⊓ σ₂ := Iff.rfl

/-- Coarsest common refinement is commutative. -/
theorem coarsestCommonRefinement_comm (Δ₁ Δ₂ : PolyhedralFan E) :
    Δ₁.coarsestCommonRefinement Δ₂ = Δ₂.coarsestCommonRefinement Δ₁ := by
  ext τ; simp only [mem_coarsestCommonRefinement_cones]
  exact ⟨fun ⟨σ₁, hσ₁, σ₂, hσ₂, h⟩ ↦ ⟨σ₂, hσ₂, σ₁, hσ₁, h.trans (inf_comm _ _)⟩,
    fun ⟨σ₂, hσ₂, σ₁, hσ₁, h⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, h.trans (inf_comm _ _)⟩⟩

/-- The support of `Δ₁.coarsestCommonRefinement Δ₂` is `Δ₁.support ∩ Δ₂.support`. -/
@[simp, grind =]
theorem support_coarsestCommonRefinement (Δ₁ Δ₂ : PolyhedralFan E) :
    (Δ₁.coarsestCommonRefinement Δ₂).support = Δ₁.support ∩ Δ₂.support := by
  ext x; simp only [mem_support, mem_coarsestCommonRefinement_cones, mem_inter_iff]
  exact ⟨fun ⟨_, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩ ↦ ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩,
    fun ⟨⟨σ₁, hσ₁, hx₁⟩, ⟨σ₂, hσ₂, hx₂⟩⟩ ↦ ⟨σ₁ ⊓ σ₂, ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩⟩

/-- When `Δ₁.support ⊆ Δ₂.support`, `Δ₁.coarsestCommonRefinement Δ₂` refines `Δ₁`. -/
theorem coarsestCommonRefinement_refines_left {Δ₁ Δ₂ : PolyhedralFan E}
    (hsupp : Δ₁.support ⊆ Δ₂.support) : (Δ₁.coarsestCommonRefinement Δ₂).Refines Δ₁ := by
  intro σ₁ hσ₁
  refine ⟨(fun σ₂ ↦ σ₁ ⊓ σ₂) '' Δ₂.cones, fun _ ⟨σ₂, hσ₂, h⟩ ↦ ⟨σ₁, hσ₁, σ₂, hσ₂, h.symm⟩, ?_⟩
  ext x; simp only [SetLike.mem_coe, mem_iUnion, mem_image, exists_prop]
  refine ⟨fun hx₁ ↦ ?_, fun ⟨_, ⟨_, _, rfl⟩, hx₁, _⟩ ↦ hx₁⟩
  obtain ⟨σ₂, hσ₂, hx₂⟩ := Δ₂.mem_support.mp (hsupp (Δ₁.subset_support hσ₁ hx₁))
  exact ⟨σ₁ ⊓ σ₂, ⟨σ₂, hσ₂, rfl⟩, hx₁, hx₂⟩

/-- When `Δ₂.support ⊆ Δ₁.support`, `Δ₁.coarsestCommonRefinement Δ₂` refines `Δ₂`. -/
theorem coarsestCommonRefinement_refines_right {Δ₁ Δ₂ : PolyhedralFan E}
    (hsupp : Δ₂.support ⊆ Δ₁.support) : (Δ₁.coarsestCommonRefinement Δ₂).Refines Δ₂ :=
  coarsestCommonRefinement_comm Δ₁ Δ₂ ▸ coarsestCommonRefinement_refines_left hsupp

/-- The coarsest common refinement of two complete polyhedral fans is complete. -/
theorem isComplete_coarsestCommonRefinement {Δ₁ Δ₂ : PolyhedralFan E}
    (h₁ : Δ₁.IsComplete) (h₂ : Δ₂.IsComplete) :
    (Δ₁.coarsestCommonRefinement Δ₂).IsComplete := by
  rw [IsComplete, support_coarsestCommonRefinement, h₁, h₂, univ_inter]

end CoarsestCommonRefinement

/-! ### 3. Relative-interior partition and carrier cones -/

section CarrierCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cones of `Δ` sharing a point in both relative interiors are equal. -/
theorem eq_of_mem_intrinsicInterior {Δ : PolyhedralFan E} {σ τ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) {x : E}
    (hxσ : x ∈ intrinsicInterior ℝ (σ : Set E)) (hxτ : x ∈ intrinsicInterior ℝ (τ : Set E)) :
    σ = τ := by
  have hx_inf : x ∈ σ ⊓ τ := ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxτ⟩
  exact ((Δ.inf_isFaceOf_left hσ hτ).eq_of_mem_intrinsicInterior hxσ hx_inf).symm.trans
    ((Δ.inf_isFaceOf_right hσ hτ).eq_of_mem_intrinsicInterior hxτ hx_inf)

/-- Distinct cones of a polyhedral fan have disjoint relative interiors. -/
theorem disjoint_intrinsicInterior {Δ : PolyhedralFan E} {σ τ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) (hτ : τ ∈ Δ.cones) (hne : σ ≠ τ) :
    Disjoint (intrinsicInterior ℝ (σ : Set E)) (intrinsicInterior ℝ (τ : Set E)) :=
  Set.disjoint_left.mpr fun _ hxσ hxτ ↦ hne (Δ.eq_of_mem_intrinsicInterior hσ hτ hxσ hxτ)

variable [FiniteDimensional ℝ E]

/-- Every point `x ∈ Δ.support` belongs to the relative interior of a unique cone of `Δ`. -/
theorem existsUnique_mem_intrinsicInterior (Δ : PolyhedralFan E) {x : E} (hx : x ∈ Δ.support) :
    ∃! σ : PointedCone ℝ E, σ ∈ Δ.cones ∧ x ∈ intrinsicInterior ℝ (σ : Set E) := by
  obtain ⟨ω, hω, hxω⟩ := Δ.mem_support.mp hx
  obtain ⟨σ, ⟨hσω, hxσ⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior (Δ.isFG hω) hxω
  exact ⟨σ, ⟨Δ.mem_of_isFaceOf hω hσω, hxσ⟩,
    fun τ ⟨hτ, hxτ⟩ ↦ Δ.eq_of_mem_intrinsicInterior hτ (Δ.mem_of_isFaceOf hω hσω) hxτ hxσ⟩

/-- The **carrier cone** `Δ.carrier x`: the unique cone `σ ∈ Δ.cones` with
`x ∈ intrinsicInterior ℝ (σ : Set E)` when `x ∈ Δ.support`, and `⊥` otherwise. -/
noncomputable def carrier (Δ : PolyhedralFan E) (x : E) : PointedCone ℝ E := by
  classical exact if hx : x ∈ Δ.support then (Δ.existsUnique_mem_intrinsicInterior hx).choose else ⊥

/-- Definitional characterization of `PolyhedralFan.carrier` outside `Δ.support`. -/
theorem carrier_of_notMem_support (Δ : PolyhedralFan E) {x : E} (hx : x ∉ Δ.support) :
    Δ.carrier x = ⊥ := by
  classical simp [carrier, hx]

/-- When `x ∈ Δ.support`, `Δ.carrier x` belongs to `Δ.cones`. -/
theorem carrier_mem_cones_of_mem_support {Δ : PolyhedralFan E} {x : E} (hx : x ∈ Δ.support) :
    Δ.carrier x ∈ Δ.cones := by
  classical simpa [carrier, hx] using (Δ.existsUnique_mem_intrinsicInterior hx).choose_spec.1.1

/-- Whenever `Δ.cones` is nonempty, `Δ.carrier x ∈ Δ.cones` for every `x : E`. -/
theorem carrier_mem_cones {Δ : PolyhedralFan E} (hne : Δ.cones.Nonempty) (x : E) :
    Δ.carrier x ∈ Δ.cones := by
  by_cases hx : x ∈ Δ.support
  · exact Δ.carrier_mem_cones_of_mem_support hx
  · obtain ⟨σ, hσ⟩ := hne; rw [Δ.carrier_of_notMem_support hx]; exact Δ.bot_mem hσ

/-- When `x ∈ Δ.support`, `x` lies in the relative interior of `Δ.carrier x`. -/
theorem mem_intrinsicInterior_carrier {Δ : PolyhedralFan E} {x : E} (hx : x ∈ Δ.support) :
    x ∈ intrinsicInterior ℝ (Δ.carrier x : Set E) := by
  classical simpa [carrier, hx] using (Δ.existsUnique_mem_intrinsicInterior hx).choose_spec.1.2

/-- When `x ∈ Δ.support`, `x ∈ Δ.carrier x`. -/
theorem mem_carrier {Δ : PolyhedralFan E} {x : E} (hx : x ∈ Δ.support) : x ∈ Δ.carrier x :=
  intrinsicInterior_subset (Δ.mem_intrinsicInterior_carrier hx)

/-- Uniqueness of the carrier cone: if `σ ∈ Δ.cones` and `x ∈ intrinsicInterior ℝ (σ : Set E)`,
then `σ = Δ.carrier x`. -/
theorem eq_carrier_of_mem_intrinsicInterior {Δ : PolyhedralFan E} {σ : PointedCone ℝ E}
    {x : E} (hσ : σ ∈ Δ.cones) (hx : x ∈ intrinsicInterior ℝ (σ : Set E)) : σ = Δ.carrier x :=
  have hx_supp : x ∈ Δ.support := Δ.subset_support hσ (intrinsicInterior_subset hx)
  Δ.eq_of_mem_intrinsicInterior hσ (Δ.carrier_mem_cones_of_mem_support hx_supp)
    hx (Δ.mem_intrinsicInterior_carrier hx_supp)

/-- Minimality of the carrier cone: for `x ∈ Δ.support` and `σ ∈ Δ.cones`,
`Δ.carrier x ≤ σ ↔ x ∈ σ`. -/
theorem carrier_le_iff {Δ : PolyhedralFan E} {x : E} (hx : x ∈ Δ.support) {σ : PointedCone ℝ E}
    (hσ : σ ∈ Δ.cones) : Δ.carrier x ≤ σ ↔ x ∈ σ := by
  refine ⟨fun hle ↦ hle (Δ.mem_carrier hx), fun hxσ ↦ ?_⟩
  exact inf_eq_left.mp ((Δ.inf_isFaceOf_left (Δ.carrier_mem_cones_of_mem_support hx) hσ)
    |>.eq_of_mem_intrinsicInterior (Δ.mem_intrinsicInterior_carrier hx) ⟨Δ.mem_carrier hx, hxσ⟩)

/-- The carrier cone of `0` in any polyhedral fan is `⊥`. -/
@[simp, grind =]
theorem carrier_zero (Δ : PolyhedralFan E) : Δ.carrier 0 = ⊥ := by
  by_cases h0 : (0 : E) ∈ Δ.support
  · obtain ⟨σ, hσ, -⟩ := Δ.mem_support.mp h0
    exact (Δ.eq_carrier_of_mem_intrinsicInterior (Δ.bot_mem hσ) (by simp [Submodule.bot_coe])).symm
  · exact Δ.carrier_of_notMem_support h0

/-- Positive scaling preserves the carrier cone. -/
theorem carrier_smul_of_pos (Δ : PolyhedralFan E) (x : E) {r : ℝ} (hr : 0 < r) :
    Δ.carrier (r • x) = Δ.carrier x := by
  by_cases hx : x ∈ Δ.support
  · have hrx_int : r • x ∈ intrinsicInterior ℝ (Δ.carrier x : Set E) := by
      let S : Set E := (Δ.carrier x : Set E)
      have hx_int : x ∈ intrinsicInterior ℝ S := Δ.mem_intrinsicInterior_carrier hx
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx_int ⊢
      have hspan (t : ℝ) {y : E} (hy : y ∈ affineSpan ℝ S) : t • y ∈ affineSpan ℝ S := by
        have h0 : (0 : E) ∈ affineSpan ℝ S := subset_affineSpan ℝ S (Δ.carrier x).zero_mem
        simpa using AffineSubspace.vadd_mem_of_mem_direction
          ((affineSpan ℝ S).direction.smul_mem t (AffineSubspace.vsub_mem_direction hy h0)) h0
      have htend : Tendsto (fun y : E ↦ r⁻¹ • y) (𝓝 (r • x)) (𝓝 x) := by
        convert (continuous_const_smul r⁻¹).tendsto (r • x) using 2
        exact (inv_smul_smul₀ hr.ne' x).symm
      refine ⟨hspan r hx_int.1, (htend.eventually hx_int.2).mono fun y hy hyA ↦ ?_⟩
      simpa [smul_inv_smul₀ hr.ne'] using PointedCone.smul_mem _ hr.le (hy (hspan r⁻¹ hyA))
    exact (Δ.eq_carrier_of_mem_intrinsicInterior
      (Δ.carrier_mem_cones_of_mem_support hx) hrx_int).symm
  · have hrx : r • x ∉ Δ.support := fun h ↦ hx <| by
      obtain ⟨σ, hσ, hmem⟩ := Δ.mem_support.mp h
      exact Δ.subset_support hσ
        (by simpa [inv_smul_smul₀ hr.ne'] using PointedCone.smul_mem σ (inv_pos.mpr hr).le hmem)
    rw [Δ.carrier_of_notMem_support hx, Δ.carrier_of_notMem_support hrx]

end CarrierCone
end PolyhedralFan
end Convex

/-! ### 4. Support-function linearity on normal cones and normal fan of a polytope -/

namespace ConvexBody
section InnerProductNormalCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Support-function evaluation on a normal cone**: for `u ∈ Convex.normalCone (K : Set E) F` and
`p ∈ F`, `K.innerSupportFun u = ⟪u, p⟫`. -/
theorem innerSupportFun_eq_inner_of_mem_normalCone (K : ConvexBody E) {F : Set E} {u p : E}
    (hu : u ∈ Convex.normalCone (K : Set E) F) (hp : p ∈ F) : K.innerSupportFun u = ⟪u, p⟫ := by
  have hp_supp : p ∈ Convex.supportFaceSet (K : Set E) u := hu hp
  rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun] at hp_supp
  exact real_inner_comm p u ▸ hp_supp.2.symm

/-- On `Convex.normalCone (K : Set E) F` (`F` nonempty), `K.innerSupportFun` is additive. -/
theorem innerSupportFun_add_of_mem_normalCone (K : ConvexBody E) {F : Set E} (hF : F.Nonempty)
    {u v : E} (hu : u ∈ Convex.normalCone (K : Set E) F)
    (hv : v ∈ Convex.normalCone (K : Set E) F) :
    K.innerSupportFun (u + v) = K.innerSupportFun u + K.innerSupportFun v := by
  obtain ⟨p, hp⟩ := hF
  rw [K.innerSupportFun_eq_inner_of_mem_normalCone (Convex.add_mem_normalCone hu hv) hp,
    K.innerSupportFun_eq_inner_of_mem_normalCone hu hp,
    K.innerSupportFun_eq_inner_of_mem_normalCone hv hp, inner_add_left]

/-- Positive homogeneity of `K.innerSupportFun` on `Convex.normalCone (K : Set E) F`. -/
theorem innerSupportFun_smul_of_mem_normalCone (K : ConvexBody E) {F : Set E} {u : E} {r : ℝ}
    (hr : 0 ≤ r) (hu : u ∈ Convex.normalCone (K : Set E) F) :
    K.innerSupportFun (r • u) = r * K.innerSupportFun u :=
  let _ := hu; K.innerSupportFun_smul_of_nonneg u hr

end InnerProductNormalCone
end ConvexBody

namespace Convex
section NormalFan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal cone `Convex.normalCone K F` at a subset `F ⊆ K` bundled as a `PointedCone ℝ E`. -/
def normalPointedCone (K F : Set E) (hFK : F ⊆ K) : PointedCone ℝ E where
  carrier := normalCone K F
  zero_mem' := zero_mem_normalCone hFK
  add_mem' := add_mem_normalCone
  smul_mem' c _ hu := smul_mem_normalCone c.val_nonneg hu

/-- Definitional unfolding of the underlying set of `Convex.normalPointedCone`. -/
@[simp, norm_cast]
theorem coe_normalPointedCone (K F : Set E) (hFK : F ⊆ K) :
    (normalPointedCone K F hFK : Set E) = normalCone K F := rfl

/-- Membership in `Convex.normalPointedCone K F hFK` coincides with `Convex.normalCone K F`. -/
@[simp, grind =]
theorem mem_normalPointedCone_iff {K F : Set E} {hFK : F ⊆ K} {u : E} :
    u ∈ normalPointedCone K F hFK ↔ u ∈ normalCone K F := Iff.rfl

private lemma inf_normalPointedCone_isFaceOf_left {P F₁ F₂ : Set E}
    (hF₁K : F₁ ⊆ P) (hF₁ne : F₁.Nonempty) (hF₂K : F₂ ⊆ P) :
    (normalPointedCone P F₁ hF₁K ⊓ normalPointedCone P F₂ hF₂K).IsFaceOf
      (normalPointedCone P F₁ hF₁K) := by
  refine ⟨inf_le_left, fun {u v a} hu hv ha huv ↦ ⟨hu, ?_⟩⟩
  obtain ⟨x₁, hx₁⟩ := hF₁ne; change u ∈ normalCone P F₂; rw [mem_normalCone_iff_forall hF₂K]
  intro x₂ hx₂ y hyP
  have hu₁ : ⟪x₂, u⟫ ≤ ⟪x₁, u⟫ := (hu hx₁).2 x₂ (hF₂K hx₂)
  have hv₁ : ⟪x₂, v⟫ ≤ ⟪x₁, v⟫ := (hv hx₁).2 x₂ (hF₂K hx₂)
  have huv₂ : ⟪x₁, a • u + v⟫ ≤ ⟪x₂, a • u + v⟫ := (huv.2 hx₂).2 x₁ (hF₁K hx₁)
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at huv₂
  have ha_eq : a * (⟪x₁, u⟫ - ⟪x₂, u⟫) = 0 :=
    le_antisymm (by linarith) (mul_nonneg ha.le (sub_nonneg.mpr hu₁))
  exact (hu hx₁).2 y hyP |>.trans_eq
    (sub_eq_zero.mp ((mul_eq_zero.mp ha_eq).resolve_left ha.ne'))

variable [FiniteDimensional ℝ E]

private lemma isFG_normalPointedCone {P F : Set E} (hP : IsPolytope P) (hF : IsFace P F)
    (hFne : F.Nonempty) : (normalPointedCone P F hF.subset).FG := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨x₀, hx₀F⟩ := hFne
  let P := convexHull ℝ (S : Set E)
  let T := S.filter (· ∈ F)
  let φS : Finset (Module.Dual ℝ E) := S.image fun s ↦ (innerSL ℝ (x₀ - s)).toLinearMap
  let φT : Finset (Module.Dual ℝ E) := T.image fun t ↦ (innerSL ℝ (t - x₀)).toLinearMap
  refine PointedCone.fg_iff_dualFG.mpr ⟨φS ∪ φT, ?_⟩
  ext u; rw [mem_normalPointedCone_iff, mem_normalCone_iff_forall hF.subset]
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, Finset.mem_union,
    Finset.mem_image, φS, φT, T, Finset.mem_filter]
  constructor
  · intro h x hxF y hyP
    have hy_le : ⟪y, u⟫ ≤ ⟪x₀, u⟫ := by
      have hconv : Convex ℝ {z : E | ⟪z, u⟫ ≤ ⟪x₀, u⟫} := by
        convert (convex_Iic ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
        ext z; simp [real_inner_comm]
      exact convexHull_min
        (fun s hs ↦ by simpa [real_inner_comm, inner_sub_left] using h (Or.inl ⟨s, hs, rfl⟩))
        hconv hyP
    have hx_ge : ⟪x₀, u⟫ ≤ ⟪x, u⟫ := by
      have hFT : F = convexHull ℝ (T : Set E) := Subset.antisymm
        (by
          rw [show (T : Set E) = (S : Set E) ∩ F from by ext; simp [T]]
          exact fun _ hx ↦ hF.isExtreme.convexHull_inter_subset Subset.rfl ⟨hF.subset hx, hx⟩)
        (convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
          (hF.convex (convex_convexHull ℝ (S : Set E))))
      have hconv : Convex ℝ {z : E | ⟪x₀, u⟫ ≤ ⟪z, u⟫} := by
        convert (convex_Ici ⟪x₀, u⟫).linear_preimage (innerSL ℝ u).toLinearMap using 1
        ext z; simp [real_inner_comm]
      rw [hFT] at hxF; refine convexHull_min (fun t ht ↦ ?_) hconv hxF
      simpa [real_inner_comm, inner_sub_left] using
        h (Or.inr ⟨t, Finset.mem_filter.mp (Finset.mem_coe.mp ht), rfl⟩)
    exact hy_le.trans hx_ge
  · rintro h _ (⟨s, hs, rfl⟩ | ⟨t, ⟨-, htF⟩, rfl⟩)
    · simpa [real_inner_comm, inner_sub_left] using h x₀ hx₀F s (subset_convexHull ℝ (S : Set E) hs)
    · simpa [real_inner_comm, inner_sub_left] using h t htF x₀ (hF.subset hx₀F)

/-- The **normal fan** of a convex polytope `P` with nonempty interior in a finite-dimensional real
inner product space: its cones are `normalPointedCone P F` over all nonempty faces `F` of `P`. -/
def IsPolytope.normalFan {P : Set E} (hP : IsPolytope P) (hInt : (interior P).Nonempty) :
    PolyhedralFan E where
  cones := {σ | ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset}
  finite_cones := by
    let S : Set {F : Set E // IsFace P F} := {F | F.val.Nonempty}
    have _ : Finite {F : Set E // IsFace P F} := hP.finite_faces.to_subtype
    rw [show {σ : PointedCone ℝ E |
        ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset} =
        (fun F : {F : Set E // IsFace P F} ↦ normalPointedCone P F.val F.property.subset) '' S by
      ext σ; simp only [mem_ofPred_eq, mem_image, Subtype.exists, S]
      exact ⟨fun ⟨F, hF, hne, hEq⟩ ↦ ⟨F, hF, hne, hEq.symm⟩,
        fun ⟨F, hF, hne, hEq⟩ ↦ ⟨F, hF, hne, hEq.symm⟩⟩]
    exact (Set.toFinite S).image _
  isFG := by rintro _ ⟨F, hF, hFne, rfl⟩; exact isFG_normalPointedCone hP hF hFne
  salient := by
    rintro _ ⟨F, hF, hFne, rfl⟩; rw [PointedCone.salient_iff_inter_neg_eq_singleton]
    exact normalCone_inter_neg_eq_singleton_zero hInt hF.subset hFne
  mem_of_isFaceOf := by
    rintro _ τ ⟨F, hF, hFne, rfl⟩ hτ
    obtain ⟨w, hw_int⟩ := (Set.nonempty_of_mem τ.zero_mem).intrinsicInterior τ.convex
    have hw_F : w ∈ normalCone P F := hτ.le (intrinsicInterior_subset hw_int)
    let G : Set E := supportFaceSet P w
    have hG_face : IsFace P G := isFace_supportFaceSet P w
    have hG_ne : G.Nonempty := supportFaceSet_nonempty hP.isCompact (hInt.mono interior_subset) w
    refine ⟨G, hG_face, hG_ne, le_antisymm ?_ ?_⟩
    · intro v hv; rw [mem_normalPointedCone_iff]; obtain ⟨x₀, hx₀F⟩ := hFne; intro x hxG
      let g : E →ᵃ[ℝ] ℝ := (innerSL ℝ (x₀ - x)).toLinearMap.toAffineMap
      have hnonneg : ∀ u ∈ (τ : Set E), 0 ≤ g u := fun u hu ↦ by
        change 0 ≤ ⟪x₀ - x, u⟫; rw [inner_sub_left, sub_nonneg]
        exact (hτ.le hu hx₀F).2 x (hG_face.subset hxG)
      have hw0 : g w = 0 := by
        change ⟪x₀ - x, w⟫ = 0; rw [inner_sub_left]
        linarith [hxG.2 x₀ (hF.subset hx₀F), (hw_F hx₀F).2 x (hG_face.subset hxG)]
      have hv0 : ⟪x₀ - x, v⟫ = 0 :=
        TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hnonneg hw_int hw0 hv
      rw [inner_sub_left] at hv0
      exact ⟨hG_face.subset hxG, fun y hyP ↦ (hτ.le hv hx₀F).2 y hyP |>.trans_eq (by linarith)⟩
    · have hw_intG : w ∈ intrinsicInterior ℝ (normalPointedCone P G hG_face.subset : Set E) := by
        rw [coe_normalPointedCone, hP.mem_intrinsicInterior_normalCone_iff hG_face hG_ne]
      have hsub : normalPointedCone P G hG_face.subset ≤ normalPointedCone P F hF.subset :=
        normalCone_antitone P hw_F
      exact inf_eq_left.mp ((hτ.inf_of_le hsub).eq_of_mem_intrinsicInterior hw_intG
        ⟨intrinsicInterior_subset hw_intG, intrinsicInterior_subset hw_int⟩)
  inf_isFaceOf_left := by
    rintro _ _ ⟨F₁, hF₁, hF₁ne, rfl⟩ ⟨F₂, hF₂, -, rfl⟩
    exact inf_normalPointedCone_isFaceOf_left hF₁.subset hF₁ne hF₂.subset

/-- Cones of `hP.normalFan hInt` are `normalPointedCone P F hF.subset` for nonempty faces `F`. -/
@[simp, grind =]
theorem IsPolytope.mem_normalFan_cones {P : Set E} {hP : IsPolytope P}
    {hInt : (interior P).Nonempty} {σ : PointedCone ℝ E} :
    σ ∈ (hP.normalFan hInt).cones ↔
      ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧ σ = normalPointedCone P F hF.subset := Iff.rfl

/-- For every `u : E`, `normalPointedCone P (supportFaceSet P u)` belongs to `hP.normalFan hInt`. -/
theorem IsPolytope.normalPointedCone_supportFaceSet_mem_normalFan {P : Set E} (hP : IsPolytope P)
    (hInt : (interior P).Nonempty) (u : E) :
    normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) ∈
      (hP.normalFan hInt).cones :=
  ⟨supportFaceSet P u, isFace_supportFaceSet P u,
    supportFaceSet_nonempty hP.isCompact (hInt.mono interior_subset) u, rfl⟩

/-- The normal fan of a full-dimensional convex polytope is complete. -/
theorem IsPolytope.isComplete_normalFan {P : Set E} (hP : IsPolytope P)
    (hInt : (interior P).Nonempty) : (hP.normalFan hInt).IsComplete :=
  (hP.normalFan hInt).isComplete_iff.mpr fun u ↦
    ⟨_, hP.normalPointedCone_supportFaceSet_mem_normalFan hInt u,
      by rw [mem_normalPointedCone_iff, mem_normalCone_iff]⟩

/-- The carrier cone of `u` in `hP.normalFan hInt` is the normal cone at `supportFaceSet P u`. -/
@[simp, grind =]
theorem IsPolytope.carrier_normalFan {P : Set E} (hP : IsPolytope P)
    (hInt : (interior P).Nonempty) (u : E) :
    (hP.normalFan hInt).carrier u =
      normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) := by
  have hint : u ∈ intrinsicInterior ℝ
      (normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u) : Set E) := by
    rw [coe_normalPointedCone, hP.mem_intrinsicInterior_normalCone_iff (isFace_supportFaceSet P u)
      (supportFaceSet_nonempty hP.isCompact (hInt.mono interior_subset) u)]
  exact ((hP.normalFan hInt).eq_carrier_of_mem_intrinsicInterior
    (hP.normalPointedCone_supportFaceSet_mem_normalFan hInt u) hint).symm

end NormalFan

/-! ### 5. Finite Cartesian products of polyhedral fans -/

namespace PolyhedralFan
section PiFanHelpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma isFaceOf_map_proj_of_isFaceOf_pi {m : Type*} {σ : m → PointedCone ℝ E}
    {τ : PointedCone ℝ (m → E)} (hτ : τ.IsFaceOf (Submodule.pi Set.univ σ)) (i : m) :
    (PointedCone.map (LinearMap.proj i : (m → E) →ₗ[ℝ] E) τ).IsFaceOf (σ i) := by
  classical
  refine ⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ (hτ.le hx) i trivial, ?_⟩
  rintro u v a hu hv ha ⟨z, hzτ, hzv⟩
  let x' : m → E := Pi.single i u; let y' : m → E := Function.update z i v
  have hx' : x' ∈ Submodule.pi Set.univ σ := fun j _ ↦
    (eq_or_ne j i).elim (fun h ↦ by subst h; simpa [x'] using hu)
      (fun h ↦ by simp [x', h, (σ j).zero_mem])
  have hy' : y' ∈ Submodule.pi Set.univ σ := fun j _ ↦
    (eq_or_ne j i).elim (fun h ↦ by subst h; simpa [y'] using hv)
      (fun h ↦ by simpa [y', h] using (hτ.le hzτ) j trivial)
  have hsum : a • x' + y' = z := by
    ext j
    exact (eq_or_ne j i).elim (fun h ↦ by subst h; simpa [x', y'] using hzv.symm)
      (fun h ↦ by simp [x', y', h])
  exact ⟨x', hτ.mem_of_smul_add_mem hx' hy' ha (hsum ▸ hzτ), by simp [x']⟩

private lemma eq_pi_map_proj_of_isFaceOf_pi {m : Type*} [Finite m] {σ : m → PointedCone ℝ E}
    {τ : PointedCone ℝ (m → E)} (hτ : τ.IsFaceOf (Submodule.pi Set.univ σ)) :
    τ = Submodule.pi Set.univ fun i ↦ PointedCone.map (LinearMap.proj i : (m → E) →ₗ[ℝ] E) τ := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  refine le_antisymm (fun x hx i _ ↦ ⟨x, hx, rfl⟩) fun x hx ↦ ?_
  have hsingle (k : m) : Pi.single k (x k) ∈ τ := by
    obtain ⟨z, hzτ, hzx⟩ := hx k trivial; have hzx' : z k = x k := hzx
    let w : m → E := Function.update z k 0
    have hs_mem : Pi.single k (x k) ∈ Submodule.pi Set.univ σ := fun j _ ↦
      (eq_or_ne j k).elim (fun h ↦ by subst h; simpa [← hzx'] using (hτ.le hzτ) j trivial)
        (fun h ↦ by simp [h, (σ j).zero_mem])
    have hw_mem : w ∈ Submodule.pi Set.univ σ := fun j _ ↦
      (eq_or_ne j k).elim (fun h ↦ by subst h; simp [w, (σ j).zero_mem])
        (fun h ↦ by simpa [w, h] using (hτ.le hzτ) j trivial)
    have hsum : Pi.single k (x k) + w = z := by
      ext j
      exact (eq_or_ne j k).elim (fun h ↦ by subst h; simp [w, hzx']) (fun h ↦ by simp [w, h])
    exact hτ.mem_of_add_mem_left hs_mem hw_mem (hsum ▸ hzτ)
  exact Finset.univ_sum_single x ▸ τ.sum_mem fun i _ ↦ hsingle i

end PiFanHelpers

section PiFan

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **finite Cartesian product** `Δ.pi m` of `Δ` over `[Fintype m]`, a fan in `m → E`. -/
def pi (Δ : PolyhedralFan E) (m : Type*) [Fintype m] : PolyhedralFan (m → E) where
  cones := {τ | ∃ σ : m → PointedCone ℝ E, (∀ i, σ i ∈ Δ.cones) ∧ τ = Submodule.pi Set.univ σ}
  finite_cones := by
    let _ : Finite Δ.cones := Δ.instFiniteCones
    rw [show {τ : PointedCone ℝ (m → E) |
        ∃ σ : m → PointedCone ℝ E, (∀ i, σ i ∈ Δ.cones) ∧ τ = Submodule.pi Set.univ σ} =
        Set.range (fun σ : m → Δ.cones ↦ Submodule.pi Set.univ fun i ↦ (σ i).val) by
      ext τ; simp only [mem_ofPred_eq, mem_range]
      exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ ⟨fun i ↦ ⟨σ i, hσ i⟩, hEq.symm⟩,
        fun ⟨σ, hEq⟩ ↦ ⟨fun i ↦ (σ i).val, fun i ↦ (σ i).property, hEq.symm⟩⟩]
    exact Set.finite_range _
  isFG := by
    classical
    rintro _ ⟨σ, hσ, rfl⟩; choose s hs using fun i ↦ Δ.isFG (hσ i)
    let S : Finset (m → E) := Finset.univ.biUnion fun i ↦ (s i).image (Pi.single i)
    refine ⟨S, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]; intro x hx
      obtain ⟨i, -, hx'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
      exact fun j _ ↦ (eq_or_ne j i).elim
        (fun h ↦ by subst h; simpa using (hs j ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hy)))
        (fun h ↦ by simp [h, (σ j).zero_mem])
    · intro x hx
      have hmem (i : m) : Pi.single i (x i) ∈ PointedCone.hull ℝ (S : Set (m → E)) := by
        have hxi : x i ∈ PointedCone.hull ℝ (s i : Set E) := by
          change x i ∈ Submodule.span (Nonneg ℝ) (s i : Set E); rw [hs i]; exact hx i trivial
        have hmap : PointedCone.map (LinearMap.single ℝ (fun _ : m ↦ E) i)
            (PointedCone.hull ℝ (s i : Set E)) ≤ PointedCone.hull ℝ (S : Set (m → E)) := by
          rw [PointedCone.map, Submodule.map_span_le]
          exact fun y hy ↦ PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩))
        exact hmap ⟨x i, hxi, rfl⟩
      exact Finset.univ_sum_single x ▸ Submodule.sum_mem _ fun i _ ↦ hmem i
  salient := by
    rintro _ ⟨σ, hσ, rfl⟩ x hx hne hnx; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Δ.salient (hσ i) (x i) (hx i trivial) hi (hnx i trivial)
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    exact ⟨fun i ↦ PointedCone.map (LinearMap.proj i : (m → E) →ₗ[ℝ] E) τ,
      fun i ↦ Δ.mem_of_isFaceOf (hσ i) (isFaceOf_map_proj_of_isFaceOf_pi hτ i),
      eq_pi_map_proj_of_isFaceOf_pi hτ⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
    refine ⟨inf_le_left, fun {x y a} hx hy ha hxy ↦ ⟨hx, fun i _ ↦ ?_⟩⟩
    exact ((Δ.inf_isFaceOf_left (hσ₁ i) (hσ₂ i)).mem_of_smul_add_mem
      (hx i trivial) (hy i trivial) ha ⟨(hxy.1) i trivial, (hxy.2) i trivial⟩).2

/-- Definitional unfolding of `(Δ.pi m).cones`. -/
theorem pi_cones_def (Δ : PolyhedralFan E) (m : Type*) [Fintype m] :
    (Δ.pi m).cones =
      {τ | ∃ σ : m → PointedCone ℝ E, (∀ i, σ i ∈ Δ.cones) ∧ τ = Submodule.pi Set.univ σ} := rfl

/-- Membership in `(Δ.pi m).cones`. -/
@[simp, grind =]
theorem mem_pi_cones {m : Type*} [Fintype m] {Δ : PolyhedralFan E} {τ : PointedCone ℝ (m → E)} :
    τ ∈ (Δ.pi m).cones ↔
      ∃ σ : m → PointedCone ℝ E, (∀ i, σ i ∈ Δ.cones) ∧ τ = Submodule.pi Set.univ σ := Iff.rfl

/-- The support of `Δ.pi m` is `Set.pi Set.univ (fun _ ↦ Δ.support)`. -/
@[simp, grind =]
theorem support_pi (Δ : PolyhedralFan E) (m : Type*) [Fintype m] :
    (Δ.pi m).support = Set.pi Set.univ fun _ : m ↦ Δ.support := by
  ext x; simp only [mem_support, mem_pi_cones, Set.mem_pi, mem_univ, forall_true_left]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ i ↦ ⟨σ i, hσ i, hx i trivial⟩, fun h ↦ by
    choose σ hσ hx using h; exact ⟨Submodule.pi Set.univ σ, ⟨σ, hσ, rfl⟩, fun i _ ↦ hx i⟩⟩

/-- If `Δ` is complete, then `Δ.pi m` is complete. -/
theorem IsComplete.pi {Δ : PolyhedralFan E} (h : Δ.IsComplete) (m : Type*) [Fintype m] :
    (Δ.pi m).IsComplete := by rw [IsComplete, support_pi, h, Set.pi_univ]

/-- When `m` is nonempty, `Δ.pi m` is complete if and only if `Δ` is complete. -/
theorem isComplete_pi_iff {m : Type*} [Fintype m] [Nonempty m] {Δ : PolyhedralFan E} :
    (Δ.pi m).IsComplete ↔ Δ.IsComplete := by
  refine ⟨fun h ↦ Δ.isComplete_iff.mpr fun v ↦ ?_, fun h ↦ h.pi m⟩
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ := (Δ.pi m).isComplete_iff.mp h (fun _ ↦ v)
  exact ⟨σ i₀, hσ i₀, hx i₀ trivial⟩

/-- If `Δ` is simplicial, then `Δ.pi m` is simplicial. -/
theorem IsSimplicial.pi {Δ : PolyhedralFan E} (h : Δ.IsSimplicial) (m : Type*) [Fintype m] :
    (Δ.pi m).IsSimplicial := by
  classical
  rintro _ ⟨σ, hσ, rfl⟩; choose s hs_fin hs_li hs_hull using fun i ↦ h (hσ i)
  let _ : ∀ i, Fintype (s i) := fun i ↦ (hs_fin i).fintype
  let B : Set (m → E) := ⋃ i : m, Pi.single i '' s i
  have hB_li : LinearIndepOn ℝ id B := by
    let f : (Σ i : m, s i) → (m → E) := fun p ↦ Pi.single p.1 p.2.val
    have hrange : Set.range f = B := by ext x; simp [f, B, Sigma.exists]
    have hf_li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg_coord (i : m) : ∑ b : s i, g ⟨i, b⟩ • b.val = 0 := by
        have hproj := congrArg (fun x : m → E ↦ x i) hg
        simp only [Pi.zero_apply, Finset.sum_apply, f] at hproj
        rw [← hproj, Fintype.sum_sigma, Finset.sum_eq_single i]
        · exact Finset.sum_congr rfl fun b _ ↦ by simp
        · exact fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne hji.symm]
        · simp
      exact fun ⟨i, b⟩ ↦ Fintype.linearIndependent_iff.mp
        (linearIndependent_subtype_iff.mpr (hs_li i)) (fun b ↦ g ⟨i, b⟩) (hg_coord i) b
    rw [← hrange]; exact hf_li.linearIndepOn_id
  refine ⟨B, Set.finite_iUnion fun i ↦ (hs_fin i).image (Pi.single i), hB_li, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩ j _
    exact (eq_or_ne j i).elim (fun h ↦ by
      subst h; simpa using (hs_hull j ▸ PointedCone.subset_hull hy))
      (fun h ↦ by simp [h, (σ j).zero_mem])
  · intro x hx
    have hmem (i : m) : Pi.single i (x i) ∈ PointedCone.hull ℝ B := by
      have hmap : PointedCone.map (LinearMap.single ℝ (fun _ : m ↦ E) i)
          (PointedCone.hull ℝ (s i)) ≤ PointedCone.hull ℝ B := by
        rw [PointedCone.map, Submodule.map_span_le]
        exact fun y hy ↦ PointedCone.subset_hull (mem_iUnion.mpr ⟨i, y, hy, rfl⟩)
      exact hmap ⟨x i, hs_hull i ▸ hx i trivial, rfl⟩
    exact Finset.univ_sum_single x ▸ Submodule.sum_mem _ fun i _ ↦ hmem i

/-- When `m` is nonempty, `Δ.pi m` is simplicial if and only if `Δ` is simplicial. -/
theorem isSimplicial_pi_iff {m : Type*} [Fintype m] [Nonempty m] {Δ : PolyhedralFan E} :
    (Δ.pi m).IsSimplicial ↔ Δ.IsSimplicial := by
  classical
  refine ⟨fun h σ hσ ↦ ?_, fun h ↦ h.pi m⟩
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let τ : m → PointedCone ℝ E := Function.update (fun _ ↦ ⊥) i₀ σ
  have hτ_mem : Submodule.pi Set.univ τ ∈ (Δ.pi m).cones := ⟨τ, fun i ↦
    (eq_or_ne i i₀).elim (fun h ↦ by subst h; simpa [τ] using hσ)
      (fun h ↦ by simpa [τ, h] using Δ.bot_mem hσ), rfl⟩
  obtain ⟨B, hB_fin, hB_li, hB_hull⟩ := h hτ_mem
  have hB_single : ∀ b ∈ B, b = Pi.single i₀ (b i₀) := fun b hb ↦ by
    have hbτ : b ∈ Submodule.pi Set.univ τ := hB_hull ▸ PointedCone.subset_hull hb
    ext j
    exact (eq_or_ne j i₀).elim (fun h ↦ by subst h; simp) fun h ↦ by
      have hbj : b j ∈ (⊥ : PointedCone ℝ E) := by simpa [τ, h] using hbτ j trivial
      rw [Pi.single_eq_of_ne h]; exact (Submodule.mem_bot _).mp hbj
  refine ⟨(LinearMap.proj i₀ : (m → E) →ₗ[ℝ] E) '' B, hB_fin.image _, ?_, ?_⟩
  · refine hB_li.image (Submodule.disjoint_def.mpr fun x hx hker ↦ ?_)
    have hx0 : ∀ j ≠ i₀, x j = 0 := fun j hne ↦
      Submodule.span_induction (p := fun y _ ↦ y j = 0)
        (fun b hb ↦ by rw [hB_single b hb]; simp [hne]) (by simp)
        (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) hx
    ext j; exact (eq_or_ne j i₀).elim (fun h ↦ by subst h; exact hker) (fun h ↦ hx0 j h)
  · have hmap := congrArg (PointedCone.map (LinearMap.proj i₀ : (m → E) →ₗ[ℝ] E)) hB_hull
    rw [PointedCone.map, Submodule.map_span] at hmap
    refine hmap.trans (le_antisymm (fun _ ⟨x, hx, h⟩ ↦ by simpa [τ, ← h] using hx i₀ trivial)
      fun v hv ↦ ⟨Pi.single i₀ v, fun j _ ↦ ?_, by simp⟩)
    exact (eq_or_ne j i₀).elim (fun h ↦ by subst h; simpa [τ] using hv) (fun h ↦ by simp [τ, h])

end PiFan
end PolyhedralFan
end Convex
