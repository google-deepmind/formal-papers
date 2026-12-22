module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Polyhedral Half-Space Presentations, Active Faces, Normal Cones, and Product Decomposition

Hilbert-space and finite-dimensional theory of polyhedral half-space representations, active
constraints, active faces, intrinsic interiors (`intrinsicInterior`), face normal cones, and
`PiLp 2` product decompositions, actively reusing `TauCeti.IsConvexPolyhedron`,
`TauCeti.isConvexPolyhedron_halfspaceInter`, `TauCeti.isConvexPolyhedron_iff_exists_inner_le`,
`TauCeti.mem_active_cone_of_forall_inner_le_zero`, `Optimization.normalCone`,
`Optimization.productSet`, and `Optimization.normalCone_productSet`:

1. **Half-space presentations (`PolyhedralRep`)**: bundled finite constraint set
   `constraints : Finset (H × ℝ)` cutting out `{x | ∀ c ∈ R.constraints, ⟪c.1, x⟫_ℝ ≤ c.2}`,
   equivalence with `TauCeti.IsConvexPolyhedron` in finite dimensions (including `P = ∅`).
2. **Active constraints, active faces, and Farkas normal cone**: `activeConstraints`, `activeFace`,
   polyhedrality/closedness/convexity of active faces, and the Farkas active-cone characterization
   of `normalCone R.carrier x` via `TauCeti.mem_active_cone_of_forall_inner_le_zero`.
3. **Faces, relative interior (`intrinsicInterior`), and `faceNormalCone`**: general face predicate
   `IsFace` bridged to Mathlib's `IsExtreme`, constant normal cone on `intrinsicInterior ℝ F`
   (`normalCone Ω x = faceNormalCone Ω F`), uniqueness of faces sharing a relative interior point,
   and exact active-face identification `∃! F, IsFace R.carrier F ∧ x ∈ intrinsicInterior ℝ F`.
4. **Product (`PiLp 2`) face decomposition & Euclidean boxes**: `productPolyhedralRep` lifting
   factor constraints via `PiLp.single 2`, coordinatewise active-constraint/active-face splitting,
   complete face decomposition of `productSet Ω` (without convexity of `Ω`), `intrinsicInterior`
   and `faceNormalCone` product splitting, `intervalPolyhedralRep`, `euclideanBox`, and
   `euclideanBoxPolyhedralRep`.
5. **Nontrivial positive & negative witnesses on `EuclideanSpace ℝ (Fin 2)`**: unit square corner,
   edge, and interior faces with distinct normal cones, a non-face singleton witness, sharpness of
   nonemptiness in `faceNormalCone_productSet`, and non-polyhedrality of the closed unit disk via
   `TauCeti.not_isConvexPolyhedron_closedBall_finTwo`.

## Main declarations

- `Optimization.PolyhedralRep`, `Optimization.PolyhedralRep.carrier`,
  `Optimization.PolyhedralRep.isConvexPolyhedron_carrier`,
  `Optimization.exists_polyhedralRep_of_isConvexPolyhedron`,
  `Optimization.isConvexPolyhedron_iff_exists_polyhedralRep`.
- `Optimization.PolyhedralRep.activeConstraints`, `Optimization.PolyhedralRep.activeFace`,
  `Optimization.PolyhedralRep.isConvexPolyhedron_activeFace`,
  `Optimization.PolyhedralRep.mem_normalCone_iff_exists_nonneg_sum`,
  `Optimization.PolyhedralRep.normalCone_mono_of_activeConstraints_subset`,
  `Optimization.PolyhedralRep.normalCone_eq_of_activeConstraints_eq`.
- `Optimization.IsFace`, `Optimization.isFace_iff_isExtreme`, `Optimization.faceNormalCone`,
  `Optimization.normalCone_subset_of_mem_intrinsicInterior`,
  `Optimization.normalCone_eq_faceNormalCone_of_mem_intrinsicInterior`,
  `Optimization.IsFace.eq_of_mem_intrinsicInterior`.
- `Optimization.PolyhedralRep.isFace_activeFace`,
  `Optimization.PolyhedralRep.mem_intrinsicInterior_activeFace`,
  `Optimization.PolyhedralRep.activeConstraints_eq_of_mem_intrinsicInterior`,
  `Optimization.PolyhedralRep.activeFace_eq_of_mem_intrinsicInterior`,
  `Optimization.PolyhedralRep.existsUnique_isFace_and_mem_intrinsicInterior`,
  `Optimization.PolyhedralRep.faceNormalCone_activeFace`,
  `Optimization.PolyhedralRep.exists_eq_activeFace_of_isFace`.
- `Optimization.productPolyhedralRep`, `Optimization.carrier_productPolyhedralRep`,
  `Optimization.mem_activeConstraints_productPolyhedralRep_iff`,
  `Optimization.activeConstraints_productPolyhedralRep_subset_iff`,
  `Optimization.activeConstraints_productPolyhedralRep_eq_iff`,
  `Optimization.activeFace_productPolyhedralRep_eq`, `Optimization.isFace_productSet_iff`,
  `Optimization.exists_isFace_eq_productSet`, `Optimization.intrinsicInterior_productSet`,
  `Optimization.mem_intrinsicInterior_productSet_iff`, `Optimization.faceNormalCone_productSet`.
- `Optimization.intervalPolyhedralRep`, `Optimization.euclideanBox`,
  `Optimization.euclideanBoxPolyhedralRep`, `Optimization.carrier_euclideanBoxPolyhedralRep`,
  `Optimization.isConvexPolyhedron_euclideanBox`, `Optimization.isCompact_euclideanBox`,
  `Optimization.activeConstraints_euclideanBoxPolyhedralRep_eq_empty_of_strict`.
- `Optimization.unitBox_faces_and_normalCones_witness`,
  `Optimization.not_isFace_unitBox_edge_midpoint_singleton`,
  `Optimization.not_exists_polyhedralRep_closedBall_finTwo`,
  `Optimization.faceNormalCone_productSet_empty_counterexample`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Helper lemma for intrinsic interior ray extension -/

section IntrinsicHelper

private lemma exists_pos_sub_smul_mem_of_mem_intrinsicInterior {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F : Set H} {x y : H}
    (hx : x ∈ intrinsicInterior ℝ F) (hy : y ∈ F) :
    ∃ t : ℝ, 0 < t ∧ x - t • (y - x) ∈ F := by
  rw [mem_intrinsicInterior] at hx
  rcases hx with ⟨x', hx'int, rfl⟩
  have hmem : ∀ t : ℝ, x'.val - t • (y - x'.val) ∈ affineSpan ℝ F := fun t ↦ by
    have hline := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ F) (-t)
      (subset_affineSpan ℝ F hy) x'.property x'.property
    simpa [vsub_eq_sub, vadd_eq_add, neg_smul, sub_eq_add_neg, add_comm] using hline
  let γ : ℝ → affineSpan ℝ F := fun t ↦ ⟨x'.val - t • (y - x'.val), hmem t⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 ∈ interior ((↑) ⁻¹' F : Set (affineSpan ℝ F)) := by
    have h0 : γ 0 = x' := Subtype.ext (by simp [γ])
    rwa [h0]
  have hopen : IsOpen (γ ⁻¹' interior ((↑) ⁻¹' F : Set (affineSpan ℝ F))) :=
    isOpen_interior.preimage hγ_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hγ0
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  have hball : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith
  exact interior_subset (s := ((↑) ⁻¹' F : Set (affineSpan ℝ F))) (hr_sub hball)

end IntrinsicHelper

/-! ### Half-space presentation `PolyhedralRep` -/

/-- A finite half-space presentation of a convex polyhedron in a space `H`, given by a finite set
of `(normal, rhs)` pairs `(a, b) ∈ H × ℝ` representing the affine inequalities `⟪a, x⟫_ℝ ≤ b`. -/
@[ext]
structure PolyhedralRep (H : Type*) where
  /-- Finite set of affine inequality constraints `(a, b)` representing `⟪a, x⟫_ℝ ≤ b`. -/
  constraints : Finset (H × ℝ)

section PolyhedralRepBasic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The feasible set `{x : H | ∀ c ∈ R.constraints, ⟪c.1, x⟫_ℝ ≤ c.2}` cut out by a finite
half-space presentation `R : PolyhedralRep H`. -/
def PolyhedralRep.carrier (R : PolyhedralRep H) : Set H :=
  {x | ∀ c ∈ R.constraints, ⟪c.1, x⟫_ℝ ≤ c.2}

/-- Definitional unfolding of `PolyhedralRep.carrier`. -/
theorem PolyhedralRep.carrier_def (R : PolyhedralRep H) :
    R.carrier = {x | ∀ c ∈ R.constraints, ⟪c.1, x⟫_ℝ ≤ c.2} := rfl

/-- Membership characterization for `PolyhedralRep.carrier`. -/
@[simp, grind =] theorem PolyhedralRep.mem_carrier_iff (R : PolyhedralRep H) {x : H} :
    x ∈ R.carrier ↔ ∀ c ∈ R.constraints, ⟪c.1, x⟫_ℝ ≤ c.2 := Iff.rfl

/-- The carrier of any `PolyhedralRep` is a `TauCeti.IsConvexPolyhedron`. -/
theorem PolyhedralRep.isConvexPolyhedron_carrier (R : PolyhedralRep H) :
    TauCeti.IsConvexPolyhedron R.carrier := by
  have heq : R.carrier =
      {x : H | ∀ c : {c // c ∈ R.constraints}, ⟪c.val.1, x⟫_ℝ ≤ c.val.2} := by
    ext x; simp [PolyhedralRep.mem_carrier_iff]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_halfspaceInter
    (fun c : {c // c ∈ R.constraints} ↦ c.val.1) (fun c : {c // c ∈ R.constraints} ↦ c.val.2)

/-- The carrier of any `PolyhedralRep` is closed. -/
theorem PolyhedralRep.isClosed_carrier (R : PolyhedralRep H) : IsClosed R.carrier :=
  R.isConvexPolyhedron_carrier.isClosed

/-- The carrier of any `PolyhedralRep` is convex. -/
theorem PolyhedralRep.convex_carrier (R : PolyhedralRep H) : Convex ℝ R.carrier :=
  R.isConvexPolyhedron_carrier.convex

/-- In a finite-dimensional real inner product space, every `TauCeti.IsConvexPolyhedron` (including
the empty set) admits a `PolyhedralRep` whose carrier equals `P`. -/
theorem exists_polyhedralRep_of_isConvexPolyhedron [FiniteDimensional ℝ H] {P : Set H}
    (hP : TauCeti.IsConvexPolyhedron P) : ∃ R : PolyhedralRep H, R.carrier = P := by
  classical
  obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP
  refine ⟨⟨Finset.univ.image fun i : Fin m ↦ (a i, b i)⟩, ?_⟩
  ext x; simp [PolyhedralRep.mem_carrier_iff]

/-- In a finite-dimensional real inner product space, a subset `P` is a convex polyhedron if and
only if it is the carrier of some finite half-space presentation `R : PolyhedralRep H`. -/
theorem isConvexPolyhedron_iff_exists_polyhedralRep [FiniteDimensional ℝ H] {P : Set H} :
    TauCeti.IsConvexPolyhedron P ↔ ∃ R : PolyhedralRep H, R.carrier = P :=
  ⟨exists_polyhedralRep_of_isConvexPolyhedron, fun ⟨R, hR⟩ ↦ hR ▸ R.isConvexPolyhedron_carrier⟩
end PolyhedralRepBasic

/-! ### Faces (`IsFace`) and face normal cones (`faceNormalCone`) -/

section FacesGeneral
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A nonempty convex subset `F ⊆ Ω` is a *face* of `Ω` if whenever an open convex combination
`(1 - t) • x + t • y` (`0 < t < 1`) of points `x, y ∈ Ω` lies in `F`, both endpoints `x` and `y`
lie in `F`. -/
def IsFace (Ω F : Set E) : Prop :=
  F.Nonempty ∧ F ⊆ Ω ∧ Convex ℝ F ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F

/-- Definitional unfolding of `Optimization.IsFace`. -/
theorem isFace_def (Ω F : Set E) :
    IsFace Ω F = (F.Nonempty ∧ F ⊆ Ω ∧ Convex ℝ F ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F) := rfl

/-- Characterization of `Optimization.IsFace`. -/
@[simp, grind =] theorem isFace_iff {Ω F : Set E} :
    IsFace Ω F ↔ F.Nonempty ∧ F ⊆ Ω ∧ Convex ℝ F ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F :=
  Iff.rfl

/-- A face is nonempty. -/
theorem IsFace.nonempty {Ω F : Set E} (h : IsFace Ω F) : F.Nonempty := h.1

/-- A face of `Ω` is a subset of `Ω`. -/
theorem IsFace.subset {Ω F : Set E} (h : IsFace Ω F) : F ⊆ Ω := h.2.1

/-- A face of `Ω` is convex. -/
theorem IsFace.convex {Ω F : Set E} (h : IsFace Ω F) : Convex ℝ F := h.2.2.1

/-- Both endpoints of an open segment in `Ω` meeting a face `F` belong to `F`. -/
theorem IsFace.mem_endpoints {Ω F : Set E} (h : IsFace Ω F) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hmem : (1 - t) • x + t • y ∈ F) : x ∈ F ∧ y ∈ F :=
  h.2.2.2 x hx y hy t ht hmem

/-- Every face of `Ω` is an extreme subset of `Ω` in the sense of Mathlib's `IsExtreme`. -/
theorem IsFace.isExtreme {Ω F : Set E} (h : IsFace Ω F) : IsExtreme ℝ Ω F := by
  refine ⟨h.subset, fun x hx y hy z hz hzxy ↦ ?_⟩
  rcases hzxy with ⟨a, b, ha, hb, hab, rfl⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq; exact (h.mem_endpoints hx hy ⟨hb, by linarith⟩ hz).1

/-- `IsFace Ω F` is equivalent to `F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ Ω F`. -/
theorem isFace_iff_isExtreme {Ω F : Set E} :
    IsFace Ω F ↔ F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ Ω F := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.convex, h.isExtreme⟩, fun ⟨hne, hconv, hext⟩ ↦
    ⟨hne, hext.subset, hconv, fun x hx y hy t ht hmem ↦ ?_⟩⟩
  have hseg : (1 - t) • x + t • y ∈ openSegment ℝ x y :=
    ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  exact ⟨hext.left_mem_of_mem_openSegment hx hy hmem hseg,
    hext.right_mem_of_mem_openSegment hx hy hmem hseg⟩

/-- Any nonempty convex set is a face of itself. -/
theorem IsFace.refl {Ω : Set E} (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) : IsFace Ω Ω :=
  ⟨hne, Set.Subset.rfl, hconv, fun _ hx _ hy _ _ _ ↦ ⟨hx, hy⟩⟩

/-- Transitivity of the face relation. -/
theorem IsFace.trans {Ω F G : Set E} (hOF : IsFace Ω F) (hFG : IsFace F G) : IsFace Ω G :=
  isFace_iff_isExtreme.mpr ⟨hFG.nonempty, hFG.convex, hOF.isExtreme.trans hFG.isExtreme⟩

/-- A nonempty intersection of two faces of `Ω` is a face of `Ω`. -/
theorem IsFace.inter {Ω F₁ F₂ : Set E} (h₁ : IsFace Ω F₁) (h₂ : IsFace Ω F₂)
    (hne : (F₁ ∩ F₂).Nonempty) : IsFace Ω (F₁ ∩ F₂) :=
  isFace_iff_isExtreme.mpr ⟨hne, h₁.convex.inter h₂.convex, h₁.isExtreme.inter h₂.isExtreme⟩

/-- If `F` is a face of `Ω` and `F ⊆ G ⊆ Ω`, then `F` is a face of `G`. -/
theorem IsFace.mono {Ω F G : Set E} (hOF : IsFace Ω F) (hFG : F ⊆ G) (hGO : G ⊆ Ω) :
    IsFace G F :=
  isFace_iff_isExtreme.mpr ⟨hOF.nonempty, hOF.convex, hOF.isExtreme.mono hGO hFG⟩
end FacesGeneral

section FaceNormalCone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *face normal cone* of `Ω` along a subset `F`, defined as `⋂ y ∈ F, normalCone Ω y`.
For nonempty `F ⊆ Ω` and any `x ∈ intrinsicInterior ℝ F`, this equals `normalCone Ω x`; when
`F = ∅`, the empty intersection defaults to `Set.univ`. -/
def faceNormalCone (Ω F : Set H) : Set H := ⋂ y ∈ F, normalCone Ω y

/-- Definitional unfolding of `Optimization.faceNormalCone`. -/
theorem faceNormalCone_def (Ω F : Set H) : faceNormalCone Ω F = ⋂ y ∈ F, normalCone Ω y := rfl

/-- Membership characterization for `Optimization.faceNormalCone`. -/
@[simp, grind =] theorem mem_faceNormalCone_iff {Ω F : Set H} {v : H} :
    v ∈ faceNormalCone Ω F ↔ ∀ y ∈ F, v ∈ normalCone Ω y := by simp [faceNormalCone_def]

/-- Totalized empty-set boundary value: `faceNormalCone Ω ∅ = Set.univ`. -/
@[simp] theorem faceNormalCone_empty (Ω : Set H) : faceNormalCone Ω ∅ = Set.univ := by ext v; simp

/-- `0` belongs to `faceNormalCone Ω F` whenever `F ⊆ Ω`. -/
theorem zero_mem_faceNormalCone {Ω F : Set H} (hsub : F ⊆ Ω) : (0 : H) ∈ faceNormalCone Ω F :=
  mem_faceNormalCone_iff.mpr fun _ hy ↦ zero_mem_normalCone (hsub hy)

/-- `faceNormalCone Ω F` is closed under nonnegative scaling. -/
theorem smul_mem_faceNormalCone {Ω F : Set H} {v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ faceNormalCone Ω F) : c • v ∈ faceNormalCone Ω F :=
  mem_faceNormalCone_iff.mpr fun y hy ↦ smul_mem_normalCone hc (mem_faceNormalCone_iff.mp hv y hy)

/-- `faceNormalCone Ω F` is closed under addition. -/
theorem add_mem_faceNormalCone {Ω F : Set H} {u v : H} (hu : u ∈ faceNormalCone Ω F)
    (hv : v ∈ faceNormalCone Ω F) : u + v ∈ faceNormalCone Ω F :=
  mem_faceNormalCone_iff.mpr fun y hy ↦
    add_mem_normalCone (mem_faceNormalCone_iff.mp hu y hy) (mem_faceNormalCone_iff.mp hv y hy)

/-- `faceNormalCone Ω F` is always closed. -/
theorem isClosed_faceNormalCone (Ω F : Set H) : IsClosed (faceNormalCone Ω F) :=
  isClosed_biInter fun y _ ↦ isClosed_normalCone Ω y

/-- `faceNormalCone Ω F` is always convex. -/
theorem convex_faceNormalCone (Ω F : Set H) : Convex ℝ (faceNormalCone Ω F) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_normalCone Ω _

/-- For every `y ∈ F`, `faceNormalCone Ω F ⊆ normalCone Ω y`. -/
theorem faceNormalCone_subset_normalCone {Ω F : Set H} {y : H} (hy : y ∈ F) :
    faceNormalCone Ω F ⊆ normalCone Ω y := fun _ hv ↦ mem_faceNormalCone_iff.mp hv y hy

/-- `faceNormalCone Ω` is antitone in the face argument. -/
theorem faceNormalCone_antitone {Ω F₁ F₂ : Set H} (h : F₁ ⊆ F₂) :
    faceNormalCone Ω F₂ ⊆ faceNormalCone Ω F₁ :=
  fun _ hv ↦ mem_faceNormalCone_iff.mpr fun y hy ↦ mem_faceNormalCone_iff.mp hv y (h hy)

/-- If `F ⊆ Ω` and `x ∈ intrinsicInterior ℝ F`, then every normal vector to `Ω` at `x` is also
normal to `Ω` at every `y ∈ F`. -/
theorem normalCone_subset_of_mem_intrinsicInterior {Ω F : Set H} (hsub : F ⊆ Ω) {x y : H}
    (hx : x ∈ intrinsicInterior ℝ F) (hy : y ∈ F) : normalCone Ω x ⊆ normalCone Ω y := by
  intro v hv
  obtain ⟨t, ht_pos, hzt⟩ := exists_pos_sub_smul_mem_of_mem_intrinsicInterior hx hy
  have hv1 : ⟪v, y - x⟫_ℝ ≤ 0 := (mem_normalCone_iff.mp hv).2 y (hsub hy)
  have hv2 : ⟪v, (x - t • (y - x)) - x⟫_ℝ ≤ 0 := (mem_normalCone_iff.mp hv).2 _ (hsub hzt)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right] at hv2
  have hv0 : ⟪v, y - x⟫_ℝ = 0 := by nlinarith
  refine mem_normalCone_iff.mpr ⟨hsub hy, fun z hz ↦ ?_⟩
  have hzx : ⟪v, z - x⟫_ℝ ≤ 0 := (mem_normalCone_iff.mp hv).2 z hz
  rw [show z - y = (z - x) - (y - x) by abel, inner_sub_right, hv0, sub_zero]
  exact hzx

/-- For any `F ⊆ Ω` and any relative interior point `x ∈ intrinsicInterior ℝ F`, the normal cone
at `x` equals the face normal cone `faceNormalCone Ω F`. -/
theorem normalCone_eq_faceNormalCone_of_mem_intrinsicInterior {Ω F : Set H} (hsub : F ⊆ Ω) {x : H}
    (hx : x ∈ intrinsicInterior ℝ F) : normalCone Ω x = faceNormalCone Ω F :=
  Set.Subset.antisymm
    (fun _ hv ↦ mem_faceNormalCone_iff.mpr fun _ hy ↦
      normalCone_subset_of_mem_intrinsicInterior hsub hx hy hv)
    (faceNormalCone_subset_normalCone (intrinsicInterior_subset hx))

/-- On `intrinsicInterior ℝ F` (for `F ⊆ Ω`), `normalCone Ω` is constant. -/
theorem normalCone_eq_of_mem_intrinsicInterior {Ω F : Set H} (hsub : F ⊆ Ω) {x y : H}
    (hx : x ∈ intrinsicInterior ℝ F) (hy : y ∈ intrinsicInterior ℝ F) :
    normalCone Ω x = normalCone Ω y := by
  rw [normalCone_eq_faceNormalCone_of_mem_intrinsicInterior hsub hx,
    normalCone_eq_faceNormalCone_of_mem_intrinsicInterior hsub hy]

/-- If `F₁ ⊆ Ω`, `x ∈ intrinsicInterior ℝ F₁`, and `F₂` is a face of `Ω` containing `x`, then
`F₁ ⊆ F₂`. -/
theorem IsFace.subset_of_mem_intrinsicInterior {Ω F₁ F₂ : Set H} (hF₂ : IsFace Ω F₂)
    (hsub : F₁ ⊆ Ω) {x : H} (hx₁ : x ∈ intrinsicInterior ℝ F₁) (hx₂ : x ∈ F₂) : F₁ ⊆ F₂ := by
  intro y hy
  obtain ⟨t, ht_pos, hzt⟩ := exists_pos_sub_smul_mem_of_mem_intrinsicInterior hx₁ hy
  have hden_pos : (0 : ℝ) < 1 + t := by linarith
  set s : ℝ := t / (1 + t)
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
  have hcomb : (1 - s) • (x - t • (y - x)) + s • y = x := by
    have h1ms : 1 - s = 1 / (1 + t) := by dsimp only [s]; field_simp [hden_pos.ne']; ring
    have hc1 : 1 / (1 + t) + 1 / (1 + t) * t = 1 := by field_simp [hden_pos.ne']
    have hc2 : -(1 / (1 + t) * t) + s = 0 := by dsimp only [s]; field_simp [hden_pos.ne']; ring
    rw [h1ms, smul_sub, smul_smul, smul_sub]
    calc (1 / (1 + t)) • x - ((1 / (1 + t) * t) • y - (1 / (1 + t) * t) • x) + s • y
        = (1 / (1 + t) + 1 / (1 + t) * t) • x + (-(1 / (1 + t) * t) + s) • y := by
            rw [add_smul, add_smul, neg_smul]; abel
      _ = x := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
  exact (hF₂.mem_endpoints (hsub hzt) (hsub hy) hs_mem (hcomb.symm ▸ hx₂)).2

/-- Two faces of `Ω` sharing a point in both of their intrinsic interiors are equal. -/
theorem IsFace.eq_of_mem_intrinsicInterior {Ω F₁ F₂ : Set H} (hF₁ : IsFace Ω F₁)
    (hF₂ : IsFace Ω F₂) {x : H} (hx₁ : x ∈ intrinsicInterior ℝ F₁)
    (hx₂ : x ∈ intrinsicInterior ℝ F₂) : F₁ = F₂ :=
  Set.Subset.antisymm
    (hF₂.subset_of_mem_intrinsicInterior hF₁.subset hx₁ (intrinsicInterior_subset hx₂))
    (hF₁.subset_of_mem_intrinsicInterior hF₂.subset hx₂ (intrinsicInterior_subset hx₁))
end FaceNormalCone

/-! ### Active constraints, active faces, and Farkas normal cone -/

section ActiveFaces
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite set of constraints of `R : PolyhedralRep H` active (tight) at `x : H`. -/
noncomputable def PolyhedralRep.activeConstraints (R : PolyhedralRep H) (x : H) :
    Finset (H × ℝ) :=
  @Finset.filter (H × ℝ) (fun c ↦ ⟪c.1, x⟫_ℝ = c.2) (Classical.decPred _) R.constraints

/-- Definitional unfolding of `PolyhedralRep.activeConstraints`. -/
theorem PolyhedralRep.activeConstraints_def (R : PolyhedralRep H) (x : H) :
    R.activeConstraints x =
      @Finset.filter (H × ℝ) (fun c ↦ ⟪c.1, x⟫_ℝ = c.2) (Classical.decPred _) R.constraints := rfl

/-- Membership characterization for `PolyhedralRep.activeConstraints`. -/
@[simp, grind =] theorem PolyhedralRep.mem_activeConstraints_iff (R : PolyhedralRep H) {x : H}
    {c : H × ℝ} : c ∈ R.activeConstraints x ↔ c ∈ R.constraints ∧ ⟪c.1, x⟫_ℝ = c.2 :=
  Finset.mem_filter

/-- Every active constraint belongs to `R.constraints`. -/
theorem PolyhedralRep.activeConstraints_subset (R : PolyhedralRep H) (x : H) :
    R.activeConstraints x ⊆ R.constraints := Finset.filter_subset _ _

/-- Any inactive constraint at a feasible point `x ∈ R.carrier` is strictly satisfied. -/
theorem PolyhedralRep.inner_lt_of_mem_constraints_not_active (R : PolyhedralRep H) {x : H}
    (hx : x ∈ R.carrier) {c : H × ℝ} (hc : c ∈ R.constraints) (hna : c ∉ R.activeConstraints x) :
    ⟪c.1, x⟫_ℝ < c.2 :=
  lt_of_le_of_ne (hx c hc) fun heq ↦ hna (R.mem_activeConstraints_iff.mpr ⟨hc, heq⟩)

/-- The active face of `R : PolyhedralRep H` at `x : H`: points of `R.carrier` at which every
constraint active at `x` remains active. -/
def PolyhedralRep.activeFace (R : PolyhedralRep H) (x : H) : Set H :=
  {y ∈ R.carrier | ∀ c ∈ R.activeConstraints x, ⟪c.1, y⟫_ℝ = c.2}

/-- Definitional unfolding of `PolyhedralRep.activeFace`. -/
theorem PolyhedralRep.activeFace_def (R : PolyhedralRep H) (x : H) :
    R.activeFace x = {y ∈ R.carrier | ∀ c ∈ R.activeConstraints x, ⟪c.1, y⟫_ℝ = c.2} := rfl

/-- Membership characterization for `PolyhedralRep.activeFace`. -/
@[simp, grind =] theorem PolyhedralRep.mem_activeFace_iff (R : PolyhedralRep H) {x y : H} :
    y ∈ R.activeFace x ↔ y ∈ R.carrier ∧ ∀ c ∈ R.activeConstraints x, ⟪c.1, y⟫_ℝ = c.2 := Iff.rfl

/-- Every feasible point `x ∈ R.carrier` belongs to its own active face `R.activeFace x`. -/
theorem PolyhedralRep.self_mem_activeFace (R : PolyhedralRep H) {x : H} (hx : x ∈ R.carrier) :
    x ∈ R.activeFace x := ⟨hx, fun _ hc ↦ (R.mem_activeConstraints_iff.mp hc).2⟩

/-- For `x ∈ R.carrier`, the active face `R.activeFace x` is nonempty. -/
theorem PolyhedralRep.activeFace_nonempty (R : PolyhedralRep H) {x : H} (hx : x ∈ R.carrier) :
    (R.activeFace x).Nonempty := ⟨x, R.self_mem_activeFace hx⟩

/-- Every active face is a subset of `R.carrier`. -/
theorem PolyhedralRep.activeFace_subset_carrier (R : PolyhedralRep H) (x : H) :
    R.activeFace x ⊆ R.carrier := fun _ hy ↦ hy.1

/-- Every active face of `R : PolyhedralRep H` is a `TauCeti.IsConvexPolyhedron`. -/
theorem PolyhedralRep.isConvexPolyhedron_activeFace (R : PolyhedralRep H) (x : H) :
    TauCeti.IsConvexPolyhedron (R.activeFace x) := by
  have heq : R.activeFace x =
      R.carrier ∩ {y : H | ∀ c : {c // c ∈ R.activeConstraints x}, ⟪-c.val.1, y⟫_ℝ ≤ -c.val.2} := by
    ext y
    simp only [PolyhedralRep.mem_activeFace_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      inner_neg_left, neg_le_neg_iff, Subtype.forall]
    exact ⟨fun ⟨hy, hact⟩ ↦ ⟨hy, fun c hc ↦ (hact c hc).ge⟩,
      fun ⟨hy, hge⟩ ↦ ⟨hy, fun c hc ↦ le_antisymm (hy c (R.activeConstraints_subset x hc))
        (hge c hc)⟩⟩
  rw [heq]
  exact R.isConvexPolyhedron_carrier.inter <|
    TauCeti.isConvexPolyhedron_halfspaceInter
      (fun c : {c // c ∈ R.activeConstraints x} ↦ -c.val.1)
      (fun c : {c // c ∈ R.activeConstraints x} ↦ -c.val.2)

/-- Every active face of `R : PolyhedralRep H` is closed. -/
theorem PolyhedralRep.isClosed_activeFace (R : PolyhedralRep H) (x : H) :
    IsClosed (R.activeFace x) := (R.isConvexPolyhedron_activeFace x).isClosed

/-- Every active face of `R : PolyhedralRep H` is convex. -/
theorem PolyhedralRep.convex_activeFace (R : PolyhedralRep H) (x : H) :
    Convex ℝ (R.activeFace x) := (R.isConvexPolyhedron_activeFace x).convex

/-- Points in `R.activeFace x` activate at least all constraints active at `x`. -/
theorem PolyhedralRep.activeConstraints_subset_of_mem_activeFace (R : PolyhedralRep H) {x y : H}
    (hy : y ∈ R.activeFace x) : R.activeConstraints x ⊆ R.activeConstraints y :=
  fun c hc ↦ R.mem_activeConstraints_iff.mpr ⟨R.activeConstraints_subset x hc, hy.2 c hc⟩

/-- Larger active constraint sets correspond to smaller active faces. -/
theorem PolyhedralRep.activeFace_subset_of_activeConstraints_subset (R : PolyhedralRep H)
    {x y : H} (hsub : R.activeConstraints x ⊆ R.activeConstraints y) :
    R.activeFace y ⊆ R.activeFace x :=
  fun _ hz ↦ ⟨hz.1, fun c hc ↦ hz.2 c (hsub hc)⟩

/-- Points with identical active constraint sets have identical active faces. -/
theorem PolyhedralRep.activeFace_eq_of_activeConstraints_eq (R : PolyhedralRep H) {x y : H}
    (heq : R.activeConstraints x = R.activeConstraints y) : R.activeFace x = R.activeFace y :=
  Set.Subset.antisymm (R.activeFace_subset_of_activeConstraints_subset heq.symm.subset)
    (R.activeFace_subset_of_activeConstraints_subset heq.subset)

/-- For every feasible point `x ∈ R.carrier`, `R.activeFace x` is a face of `R.carrier`. -/
theorem PolyhedralRep.isFace_activeFace (R : PolyhedralRep H) {x : H} (hx : x ∈ R.carrier) :
    IsFace R.carrier (R.activeFace x) := by
  refine ⟨R.activeFace_nonempty hx, R.activeFace_subset_carrier x, R.convex_activeFace x, ?_⟩
  intro u hu v hv t ht hcomb
  have hact : ∀ c ∈ R.activeConstraints x, ⟪c.1, u⟫_ℝ = c.2 ∧ ⟪c.1, v⟫_ℝ = c.2 := fun c hc ↦ by
    have hu_le : ⟪c.1, u⟫_ℝ ≤ c.2 := hu c (R.activeConstraints_subset x hc)
    have hv_le : ⟪c.1, v⟫_ℝ ≤ c.2 := hv c (R.activeConstraints_subset x hc)
    have h_eq : ⟪c.1, (1 - t) • u + t • v⟫_ℝ = c.2 := hcomb.2 c hc
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h_eq
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  exact ⟨⟨hu, fun c hc ↦ (hact c hc).1⟩, ⟨hv, fun c hc ↦ (hact c hc).2⟩⟩

/-- Every feasible point `x ∈ R.carrier` lies in the intrinsic interior of its active face
`R.activeFace x` (without requiring `FiniteDimensional ℝ H`). -/
theorem PolyhedralRep.mem_intrinsicInterior_activeFace (R : PolyhedralRep H) {x : H}
    (hx : x ∈ R.carrier) : x ∈ intrinsicInterior ℝ (R.activeFace x) := by
  classical
  let inact : Finset (H × ℝ) := R.constraints \ R.activeConstraints x
  let U : Set H := ⋂ c ∈ inact, {z : H | ⟪c.1, z⟫_ℝ < c.2}
  have hU_open : IsOpen U := isOpen_biInter_finset fun c _ ↦
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hxU : x ∈ U := Set.mem_iInter₂.mpr fun c hc ↦
    R.inner_lt_of_mem_constraints_not_active hx
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2
  have hspan_eq : ∀ z ∈ affineSpan ℝ (R.activeFace x),
      ∀ c ∈ R.activeConstraints x, ⟪c.1, z⟫_ℝ = c.2 := fun z hz c hc ↦ by
    let S : AffineSubspace ℝ H :=
      { carrier := {w : H | ⟪c.1, w⟫_ℝ = c.2}
        smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change ⟪c.1, r • (p₁ - p₂) + p₃⟫_ℝ = c.2
          rw [inner_add_right, real_inner_smul_right, inner_sub_right, hp₁, hp₂, hp₃]; ring }
    have hle : affineSpan ℝ (R.activeFace x) ≤ S :=
      affineSpan_le.mpr fun w (hw : w ∈ R.activeFace x) ↦ hw.2 c hc
    exact hle hz
  have hsub : ((↑) : affineSpan ℝ (R.activeFace x) → H) ⁻¹' U ⊆
      ((↑) ⁻¹' R.activeFace x : Set (affineSpan ℝ (R.activeFace x))) := fun z hz ↦ by
    have hact : ∀ c ∈ R.activeConstraints x, ⟪c.1, z.val⟫_ℝ = c.2 := hspan_eq z.val z.property
    refine ⟨fun c hc ↦ ?_, hact⟩
    by_cases hca : c ∈ R.activeConstraints x
    · exact (hact c hca).le
    · exact (Set.mem_iInter₂.mp hz c (Finset.mem_sdiff.mpr ⟨hc, hca⟩)).le
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ _ (R.self_mem_activeFace hx)⟩, ?_, rfl⟩
  exact interior_maximal hsub (hU_open.preimage continuous_subtypeVal) hxU

/-- Every point in the intrinsic interior of `R.activeFace x` activates the exact same constraints
as `x`. -/
theorem PolyhedralRep.activeConstraints_eq_of_mem_intrinsicInterior (R : PolyhedralRep H) {x y : H}
    (hx : x ∈ R.carrier) (hy : y ∈ intrinsicInterior ℝ (R.activeFace x)) :
    R.activeConstraints y = R.activeConstraints x := by
  refine Finset.Subset.antisymm (fun c hc ↦ ?_)
    (R.activeConstraints_subset_of_mem_activeFace (intrinsicInterior_subset hy))
  obtain ⟨hcR, hcy⟩ := R.mem_activeConstraints_iff.mp hc
  obtain ⟨t, ht_pos, hzt⟩ :=
    exists_pos_sub_smul_mem_of_mem_intrinsicInterior hy (R.self_mem_activeFace hx)
  have hx_le : ⟪c.1, x⟫_ℝ ≤ c.2 := hx c hcR
  have hz_le : ⟪c.1, y - t • (x - y)⟫_ℝ ≤ c.2 := hzt.1 c hcR
  rw [inner_sub_right, real_inner_smul_right, inner_sub_right, hcy] at hz_le
  exact R.mem_activeConstraints_iff.mpr ⟨hcR, by nlinarith⟩

/-- For any `y ∈ intrinsicInterior ℝ (R.activeFace x)`, `R.activeFace y = R.activeFace x`. -/
theorem PolyhedralRep.activeFace_eq_of_mem_intrinsicInterior (R : PolyhedralRep H) {x y : H}
    (hx : x ∈ R.carrier) (hy : y ∈ intrinsicInterior ℝ (R.activeFace x)) :
    R.activeFace y = R.activeFace x :=
  R.activeFace_eq_of_activeConstraints_eq (R.activeConstraints_eq_of_mem_intrinsicInterior hx hy)

/-- Any face `F` of `R.carrier` containing `x` in its intrinsic interior equals `R.activeFace x`. -/
theorem PolyhedralRep.eq_activeFace_of_isFace_of_mem_intrinsicInterior (R : PolyhedralRep H)
    {F : Set H} {x : H} (hF : IsFace R.carrier F) (hx : x ∈ intrinsicInterior ℝ F) :
    F = R.activeFace x :=
  hF.eq_of_mem_intrinsicInterior
    (R.isFace_activeFace (hF.subset (intrinsicInterior_subset hx)))
    hx (R.mem_intrinsicInterior_activeFace (hF.subset (intrinsicInterior_subset hx)))

/-- For every feasible point `x ∈ R.carrier`, there is a unique face `F` of `R.carrier` containing
`x` in its intrinsic interior, namely `R.activeFace x`. -/
theorem PolyhedralRep.existsUnique_isFace_and_mem_intrinsicInterior (R : PolyhedralRep H) {x : H}
    (hx : x ∈ R.carrier) : ∃! F : Set H, IsFace R.carrier F ∧ x ∈ intrinsicInterior ℝ F :=
  ⟨R.activeFace x, ⟨R.isFace_activeFace hx, R.mem_intrinsicInterior_activeFace hx⟩,
    fun _ ⟨hF, hxF⟩ ↦ R.eq_activeFace_of_isFace_of_mem_intrinsicInterior hF hxF⟩

/-- For `x ∈ R.carrier`, the face normal cone along `R.activeFace x` equals
`normalCone R.carrier x`. -/
theorem PolyhedralRep.faceNormalCone_activeFace (R : PolyhedralRep H) {x : H} (hx : x ∈ R.carrier) :
    faceNormalCone R.carrier (R.activeFace x) = normalCone R.carrier x :=
  (normalCone_eq_faceNormalCone_of_mem_intrinsicInterior
    (R.activeFace_subset_carrier x) (R.mem_intrinsicInterior_activeFace hx)).symm

/-- For `x ∈ R.carrier` and `y ∈ intrinsicInterior ℝ (R.activeFace x)`, the normal cones of
`R.carrier` at `x` and `y` coincide. -/
theorem PolyhedralRep.normalCone_eq_of_mem_intrinsicInterior (R : PolyhedralRep H) {x y : H}
    (hx : x ∈ R.carrier) (hy : y ∈ intrinsicInterior ℝ (R.activeFace x)) :
    normalCone R.carrier y = normalCone R.carrier x :=
  Optimization.normalCone_eq_of_mem_intrinsicInterior (R.activeFace_subset_carrier x) hy
    (R.mem_intrinsicInterior_activeFace hx)

/-- Monotonicity of `normalCone R.carrier` with respect to active constraint inclusion (without
requiring `FiniteDimensional ℝ H`). -/
theorem PolyhedralRep.normalCone_mono_of_activeConstraints_subset (R : PolyhedralRep H) {x y : H}
    (hx : x ∈ R.carrier) (hy : y ∈ R.carrier)
    (hsub : R.activeConstraints x ⊆ R.activeConstraints y) :
    normalCone R.carrier x ⊆ normalCone R.carrier y :=
  normalCone_subset_of_mem_intrinsicInterior (R.activeFace_subset_carrier x)
    (R.mem_intrinsicInterior_activeFace hx)
    ⟨hy, fun _ hc ↦ (R.mem_activeConstraints_iff.mp (hsub hc)).2⟩

/-- The normal cone `normalCone R.carrier x` depends only on `R.activeConstraints x` (for feasible
`x, y ∈ R.carrier`). -/
theorem PolyhedralRep.normalCone_eq_of_activeConstraints_eq (R : PolyhedralRep H) {x y : H}
    (hx : x ∈ R.carrier) (hy : y ∈ R.carrier)
    (heq : R.activeConstraints x = R.activeConstraints y) :
    normalCone R.carrier x = normalCone R.carrier y :=
  Set.Subset.antisymm (R.normalCone_mono_of_activeConstraints_subset hx hy heq.subset)
    (R.normalCone_mono_of_activeConstraints_subset hy hx heq.symm.subset)

/-- **Farkas active-cone characterization of the polyhedral normal cone.** In a finite-dimensional
real inner product space, `v ∈ normalCone R.carrier x` (for `x ∈ R.carrier`) if and only if `v` is
a nonnegative linear combination of the active constraint normals
`{c.1 | c ∈ R.activeConstraints x}`. -/
theorem PolyhedralRep.mem_normalCone_iff_exists_nonneg_sum [FiniteDimensional ℝ H]
    (R : PolyhedralRep H) {x v : H} (hx : x ∈ R.carrier) :
    v ∈ normalCone R.carrier x ↔
      ∃ μ : H × ℝ → ℝ, (∀ c ∈ R.activeConstraints x, 0 ≤ μ c) ∧
        ∑ c ∈ R.activeConstraints x, μ c • c.1 = v := by
  classical
  constructor
  · intro hv
    have hv' : ∀ y : H, (∀ i : {c // c ∈ R.constraints}, ⟪i.val.1, y⟫_ℝ ≤ i.val.2) →
        ⟪v, y - x⟫_ℝ ≤ 0 := fun y hy ↦
      (mem_normalCone_iff.mp hv).2 y fun c hc ↦ hy ⟨c, hc⟩
    obtain ⟨w, hw_nonneg, hw_inact, hv_eq⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero
        (fun i : {c // c ∈ R.constraints} ↦ i.val.1) (fun i : {c // c ∈ R.constraints} ↦ i.val.2)
        (fun i ↦ hx i.val i.property) hv'
    let μ : H × ℝ → ℝ := fun c ↦ if hc : c ∈ R.constraints then w ⟨c, hc⟩ else 0
    refine ⟨μ, fun c hc ↦ by
      have hcR := R.activeConstraints_subset x hc
      simpa [μ, hcR] using hw_nonneg ⟨c, hcR⟩, ?_⟩
    have hsum_sub : ∑ c ∈ R.activeConstraints x, μ c • c.1 =
        ∑ c ∈ R.constraints, μ c • c.1 := by
      refine Finset.sum_subset (R.activeConstraints_subset x) fun c hcR hcna ↦ ?_
      simp [μ, hcR, hw_inact ⟨c, hcR⟩ (R.inner_lt_of_mem_constraints_not_active hx hcR hcna)]
    rw [hsum_sub, ← Finset.sum_coe_sort R.constraints (fun c ↦ μ c • c.1), hv_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [μ, i.property]
  · rintro ⟨μ, hμ_nonneg, rfl⟩
    refine mem_normalCone_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
    rw [sum_inner]
    refine Finset.sum_nonpos fun c hc ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, (R.mem_activeConstraints_iff.mp hc).2]
    exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg c hc)
      (sub_nonpos.mpr (hy c (R.activeConstraints_subset x hc)))

/-- In finite dimensions, every face of `R.carrier` is the active face of some feasible point. -/
theorem PolyhedralRep.exists_eq_activeFace_of_isFace [FiniteDimensional ℝ H]
    (R : PolyhedralRep H) {F : Set H} (hF : IsFace R.carrier F) :
    ∃ x ∈ R.carrier, F = R.activeFace x := by
  obtain ⟨x, hx⟩ := hF.nonempty.intrinsicInterior hF.convex
  exact ⟨x, hF.subset (intrinsicInterior_subset hx),
    R.eq_activeFace_of_isFace_of_mem_intrinsicInterior hF hx⟩

/-- In finite dimensions, every face of a polyhedral carrier is itself a convex polyhedron. -/
theorem PolyhedralRep.isConvexPolyhedron_of_isFace [FiniteDimensional ℝ H]
    (R : PolyhedralRep H) {F : Set H} (hF : IsFace R.carrier F) :
    TauCeti.IsConvexPolyhedron F := by
  obtain ⟨x, _, rfl⟩ := R.exists_eq_activeFace_of_isFace hF
  exact R.isConvexPolyhedron_activeFace x

/-- In finite dimensions, every face of a polyhedral carrier is closed. -/
theorem PolyhedralRep.isClosed_of_isFace [FiniteDimensional ℝ H]
    (R : PolyhedralRep H) {F : Set H} (hF : IsFace R.carrier F) : IsClosed F :=
  (R.isConvexPolyhedron_of_isFace hF).isClosed
end ActiveFaces

/-! ### Product (`PiLp 2`) face decomposition -/

section ProductHelper
private lemma update_mem_productSet {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    {S : ∀ k : ι, Set (E k)} {x : PiLp 2 E} (hx : x ∈ productSet S) {k : ι} {y : E k}
    (hy : y ∈ S k) : WithLp.toLp 2 (Function.update x.ofLp k y) ∈ productSet S := fun j ↦ by
  change Function.update x.ofLp k y j ∈ S j
  by_cases hj : j = k
  · subst hj; simpa using hy
  · simpa [hj] using hx j

private lemma inner_piLp_single_left {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    (k : ι) (a : E k) (x : PiLp 2 E) : ⟪PiLp.single 2 k a, x⟫_ℝ = ⟪a, x k⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · rw [PiLp.ofLp_single, Pi.single_eq_of_ne hj, inner_zero_left]
  · rw [PiLp.ofLp_single, Pi.single_eq_same]
end ProductHelper

section ProductPolyhedralRepDef
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ k, Zero (E k)]

/-- Product half-space presentation on `PiLp 2 E`, lifting each factor constraint `(a, b)` of
`R k` to `(PiLp.single 2 k a, b)`. -/
noncomputable def productPolyhedralRep (R : ∀ k, PolyhedralRep (E k)) :
    PolyhedralRep (PiLp 2 E) where
  constraints :=
    @Finset.biUnion ι (PiLp 2 E × ℝ) (Classical.decEq _) Finset.univ fun k ↦
      @Finset.image (E k × ℝ) (PiLp 2 E × ℝ) (Classical.decEq _)
        (fun c ↦ (PiLp.single 2 k c.1, c.2)) (R k).constraints

/-- Definitional unfolding of `(productPolyhedralRep R).constraints`. -/
theorem productPolyhedralRep_def (R : ∀ k, PolyhedralRep (E k)) :
    (productPolyhedralRep R).constraints =
      @Finset.biUnion ι (PiLp 2 E × ℝ) (Classical.decEq _) Finset.univ fun k ↦
        @Finset.image (E k × ℝ) (PiLp 2 E × ℝ) (Classical.decEq _)
          (fun c ↦ (PiLp.single 2 k c.1, c.2)) (R k).constraints := rfl

/-- Membership characterization for `(productPolyhedralRep R).constraints`. -/
@[simp, grind =] theorem mem_constraints_productPolyhedralRep_iff (R : ∀ k, PolyhedralRep (E k))
    {c : PiLp 2 E × ℝ} :
    c ∈ (productPolyhedralRep R).constraints ↔
      ∃ k : ι, ∃ ck ∈ (R k).constraints, (PiLp.single 2 k ck.1, ck.2) = c := by
  classical
  rw [productPolyhedralRep_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
end ProductPolyhedralRepDef

section ProductPolyhedralRep
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]

/-- The carrier of `productPolyhedralRep R` is the `PiLp 2` product of the factor carriers. -/
theorem carrier_productPolyhedralRep (R : ∀ k, PolyhedralRep (E k)) :
    (productPolyhedralRep R).carrier = productSet (fun k ↦ (R k).carrier) := by
  ext x
  simp only [PolyhedralRep.mem_carrier_iff, mem_productSet_iff,
    mem_constraints_productPolyhedralRep_iff]
  exact ⟨fun h k ck hck ↦ by
      simpa [inner_piLp_single_left] using h (PiLp.single 2 k ck.1, ck.2) ⟨k, ck, hck, rfl⟩,
    fun h _ ⟨k, ck, hck, heq⟩ ↦ by
      subst heq; simpa [inner_piLp_single_left] using h k ck hck⟩

/-- Active constraints of `productPolyhedralRep R` at `x` are precisely the lifted active
constraints of each factor `R k` at `x k`. -/
@[grind =] theorem mem_activeConstraints_productPolyhedralRep_iff
    (R : ∀ k, PolyhedralRep (E k)) {x : PiLp 2 E} {c : PiLp 2 E × ℝ} :
    c ∈ (productPolyhedralRep R).activeConstraints x ↔
      ∃ k : ι, ∃ ck ∈ (R k).activeConstraints (x k), (PiLp.single 2 k ck.1, ck.2) = c := by
  simp only [PolyhedralRep.mem_activeConstraints_iff, mem_constraints_productPolyhedralRep_iff]
  refine ⟨fun ⟨⟨k, ck, hck, heq⟩, hact⟩ ↦ ?_, fun ⟨k, ck, ⟨hck, hact⟩, heq⟩ ↦ ?_⟩
  · subst heq; rw [inner_piLp_single_left] at hact; exact ⟨k, ck, ⟨hck, hact⟩, rfl⟩
  · subst heq; exact ⟨⟨k, ck, hck, rfl⟩, by rw [inner_piLp_single_left]; exact hact⟩

/-- Inclusion of active constraint sets for `productPolyhedralRep R` splits coordinatewise. -/
theorem activeConstraints_productPolyhedralRep_subset_iff (R : ∀ k, PolyhedralRep (E k))
    {x y : PiLp 2 E} :
    (productPolyhedralRep R).activeConstraints x ⊆
        (productPolyhedralRep R).activeConstraints y ↔
      ∀ k, (R k).activeConstraints (x k) ⊆ (R k).activeConstraints (y k) := by
  refine ⟨fun h k ck hck ↦ ?_, fun h c hc ↦ ?_⟩
  · have hlifted : (PiLp.single 2 k ck.1, ck.2) ∈ (productPolyhedralRep R).activeConstraints x :=
      (mem_activeConstraints_productPolyhedralRep_iff R).mpr ⟨k, ck, hck, rfl⟩
    have hy_act := (PolyhedralRep.mem_activeConstraints_iff _).mp (h hlifted)
    rw [inner_piLp_single_left] at hy_act
    exact (PolyhedralRep.mem_activeConstraints_iff _).mpr
      ⟨(R k).activeConstraints_subset (x k) hck, hy_act.2⟩
  · obtain ⟨k, ck, hck, rfl⟩ := (mem_activeConstraints_productPolyhedralRep_iff R).mp hc
    exact (mem_activeConstraints_productPolyhedralRep_iff R).mpr ⟨k, ck, h k hck, rfl⟩

/-- Equality of active constraint sets for `productPolyhedralRep R` splits coordinatewise. -/
theorem activeConstraints_productPolyhedralRep_eq_iff (R : ∀ k, PolyhedralRep (E k))
    {x y : PiLp 2 E} :
    (productPolyhedralRep R).activeConstraints x =
        (productPolyhedralRep R).activeConstraints y ↔
      ∀ k, (R k).activeConstraints (x k) = (R k).activeConstraints (y k) := by
  simp only [Finset.Subset.antisymm_iff, activeConstraints_productPolyhedralRep_subset_iff,
    forall_and]

/-- The active face of `productPolyhedralRep R` at `x` splits as the `PiLp 2` product of the
factor active faces. -/
theorem activeFace_productPolyhedralRep_eq (R : ∀ k, PolyhedralRep (E k)) (x : PiLp 2 E) :
    (productPolyhedralRep R).activeFace x = productSet (fun k ↦ (R k).activeFace (x k)) := by
  ext y
  simp only [PolyhedralRep.mem_activeFace_iff, carrier_productPolyhedralRep, mem_productSet_iff,
    mem_activeConstraints_productPolyhedralRep_iff]
  refine ⟨fun ⟨hy, hact⟩ k ↦ ⟨hy k, fun ck hck ↦ by
      simpa [inner_piLp_single_left] using hact (PiLp.single 2 k ck.1, ck.2) ⟨k, ck, hck, rfl⟩⟩,
    fun h ↦ ⟨fun k ↦ (h k).1, fun _ ⟨k, ck, hck, heq⟩ ↦ by
      subst heq; simpa [inner_piLp_single_left] using (h k).2 ck hck⟩⟩
end ProductPolyhedralRep

section ProductSetFaces
/-- A product set `productSet F` is a face of `productSet Ω` if and only if each factor `F k` is a
face of `Ω k`. -/
theorem isFace_productSet_iff {ι : Type*} {E : ι → Type*} [∀ k, AddCommGroup (E k)]
    [∀ k, Module ℝ (E k)] {Ω F : ∀ k : ι, Set (E k)} :
    IsFace (productSet Ω) (productSet F) ↔ ∀ k, IsFace (Ω k) (F k) := by
  classical
  constructor
  · intro h k
    obtain ⟨x₀, hx₀⟩ := h.nonempty
    have hx₀O : x₀ ∈ productSet Ω := h.subset hx₀
    refine ⟨⟨x₀ k, hx₀ k⟩, fun y hy ↦ ?_, fun u hu v hv a b ha hb hab ↦ ?_,
      fun u hu v hv t ht hcomb ↦ ?_⟩
    · have hz := h.subset (update_mem_productSet hx₀ hy) k
      simpa only [WithLp.ofLp_toLp, Function.update_self] using hz
    · have hmem := h.convex (update_mem_productSet hx₀ hu) (update_mem_productSet hx₀ hv)
        ha hb hab k
      change a • Function.update x₀.ofLp k u k + b • Function.update x₀.ofLp k v k ∈ F k at hmem
      rwa [Function.update_self, Function.update_self] at hmem
    · have hmid : (1 - t) • WithLp.toLp 2 (Function.update x₀.ofLp k u) +
          t • WithLp.toLp 2 (Function.update x₀.ofLp k v) ∈ productSet F := fun j ↦ by
        change (1 - t) • Function.update x₀.ofLp k u j +
          t • Function.update x₀.ofLp k v j ∈ F j
        by_cases hj : j = k
        · subst hj; rwa [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj, ← add_smul, sub_add_cancel,
            one_smul]
          exact hx₀ j
      have hend := h.mem_endpoints (update_mem_productSet hx₀O hu) (update_mem_productSet hx₀O hv)
        ht hmid
      have huF : Function.update x₀.ofLp k u k ∈ F k := hend.1 k
      have hvF : Function.update x₀.ofLp k v k ∈ F k := hend.2 k
      rw [Function.update_self] at huF hvF
      exact ⟨huF, hvF⟩
  · intro h
    refine ⟨nonempty_productSet_iff.mpr fun k ↦ (h k).nonempty,
      fun _ hx k ↦ (h k).subset (hx k), convex_productSet fun k ↦ (h k).convex,
      fun u hu v hv t ht hcomb ↦
        ⟨fun k ↦ ((h k).mem_endpoints (hu k) (hv k) ht (hcomb k)).1,
         fun k ↦ ((h k).mem_endpoints (hu k) (hv k) ht (hcomb k)).2⟩⟩

/-- **Product face decomposition**: on a finite `PiLp 2` product, every face `F` of `productSet Ω`
is a product of faces of the factors (no convexity assumption on `Ω` is required). -/
theorem exists_isFace_eq_productSet {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] {Ω : ∀ k : ι, Set (E k)}
    {F : Set (PiLp 2 E)} (hF : IsFace (productSet Ω) F) :
    ∃ G : ∀ k : ι, Set (E k), (∀ k, IsFace (Ω k) (G k)) ∧ F = productSet G := by
  classical
  let _ := Fintype.ofFinite ι
  let G : ∀ k : ι, Set (E k) := fun k ↦ (fun x : PiLp 2 E ↦ x k) '' F
  have hswap : ∀ x ∈ F, ∀ x' ∈ F, ∀ k : ι,
      WithLp.toLp 2 (Function.update x.ofLp k (x' k)) ∈ F := fun x hx x' hx' k ↦ by
    let u : PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp k (x' k))
    let v : PiLp 2 E := WithLp.toLp 2 (Function.update x'.ofLp k (x k))
    have huO : u ∈ productSet Ω := update_mem_productSet (hF.subset hx) (hF.subset hx' k)
    have hvO : v ∈ productSet Ω := update_mem_productSet (hF.subset hx') (hF.subset hx k)
    have hmid_eq : (1 - (2⁻¹ : ℝ)) • u + (2⁻¹ : ℝ) • v =
        (1 - (2⁻¹ : ℝ)) • x + (2⁻¹ : ℝ) • x' := by
      ext j
      change (1 - (2⁻¹ : ℝ)) • Function.update x.ofLp k (x' k) j +
          (2⁻¹ : ℝ) • Function.update x'.ofLp k (x k) j =
        (1 - (2⁻¹ : ℝ)) • x j + (2⁻¹ : ℝ) • x' j
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self, Function.update_self, show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num]
        exact add_comm _ _
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hmidF : (1 - (2⁻¹ : ℝ)) • u + (2⁻¹ : ℝ) • v ∈ F :=
      hmid_eq ▸ hF.convex hx hx' (by norm_num) (by norm_num) (by norm_num)
    exact (hF.mem_endpoints huO hvO (by norm_num : (2⁻¹ : ℝ) ∈ Set.Ioo 0 1) hmidF).1
  have hFeq : F = productSet G := by
    refine Set.Subset.antisymm (fun x hx k ↦ ⟨x, hx, rfl⟩) fun y hy ↦ ?_
    have hind : ∀ S : Finset ι, ∃ z ∈ F, ∀ k ∈ S, z k = y k := fun S ↦ by
      induction S using Finset.induction_on with
      | empty =>
          obtain ⟨x₀, hx₀⟩ := hF.nonempty
          exact ⟨x₀, hx₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | @insert k S _ ih =>
          obtain ⟨z, hzF, hzS⟩ := ih
          obtain ⟨x', hx'F, hx'k⟩ := hy k
          refine ⟨WithLp.toLp 2 (Function.update z.ofLp k (x' k)), hswap z hzF x' hx'F k,
            fun j hj ↦ ?_⟩
          change Function.update z.ofLp k (x' k) j = y j
          by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact hx'k
          · rw [Function.update_of_ne hjk]
            exact hzS j ((Finset.mem_insert.mp hj).resolve_left hjk)
    obtain ⟨z, hzF, hz_univ⟩ := hind Finset.univ
    exact (PiLp.ext fun k ↦ hz_univ k (Finset.mem_univ k)) ▸ hzF
  exact ⟨G, isFace_productSet_iff.mp (hFeq ▸ hF), hFeq⟩

private lemma affineSpan_productSet {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)] {F : ∀ k : ι, Set (E k)}
    (hne : ∀ k, (F k).Nonempty) :
    (affineSpan ℝ (productSet F) : Set (PiLp 2 E)) =
      productSet (fun k ↦ (affineSpan ℝ (F k) : Set (E k))) := by
  classical
  let _ := Fintype.ofFinite ι
  ext x
  constructor
  · intro hx
    let S : AffineSubspace ℝ (PiLp 2 E) :=
      { carrier := productSet (fun k ↦ (affineSpan ℝ (F k) : Set (E k)))
        smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ k ↦
          AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (F k)) r (hp₁ k) (hp₂ k) (hp₃ k) }
    have hle : affineSpan ℝ (productSet F) ≤ S :=
      affineSpan_le.mpr fun y (hy : y ∈ productSet F) k ↦ subset_affineSpan ℝ (F k) (hy k)
    exact hle hx
  · intro hx
    let x₀ : PiLp 2 E := WithLp.toLp 2 fun k ↦ (hne k).some
    have hx₀ : x₀ ∈ productSet F := fun k ↦ (hne k).some_mem
    have hx₀_span : x₀ ∈ affineSpan ℝ (productSet F) := subset_affineSpan ℝ _ hx₀
    have hdir : ∀ k : ι,
        PiLp.single 2 k (x k - x₀ k) ∈ (affineSpan ℝ (productSet F)).direction := fun k ↦ by
      let f : E k →ᵃ[ℝ] PiLp 2 E :=
        { toFun := fun u ↦ WithLp.toLp 2 (Function.update x₀.ofLp k u)
          linear :=
            { toFun := fun v ↦ PiLp.single 2 k v
              map_add' := fun u v ↦ PiLp.ext fun j ↦ by
                change Pi.single k (u + v) j = Pi.single k u j + Pi.single k v j
                by_cases hj : j = k
                · subst hj; simp
                · simp [hj]
              map_smul' := fun r v ↦ PiLp.ext fun j ↦ by
                change Pi.single k (r • v) j = r • Pi.single k v j
                by_cases hj : j = k
                · subst hj; simp
                · simp [hj] }
          map_vadd' := fun p v ↦ PiLp.ext fun j ↦ by
            change Function.update x₀.ofLp k (v +ᵥ p) j =
              Pi.single k v j + Function.update x₀.ofLp k p j
            by_cases hj : j = k
            · subst hj; simp
            · simp [hj] }
      have hfim : f '' (F k) ⊆ productSet F := by
        rintro _ ⟨u, hu, rfl⟩; exact update_mem_productSet hx₀ hu
      have hfx : f (x k) ∈ affineSpan ℝ (productSet F) := by
        have hmem : f (x k) ∈ AffineSubspace.map f (affineSpan ℝ (F k)) := ⟨x k, hx k, rfl⟩
        rw [AffineSubspace.map_span] at hmem
        exact affineSpan_mono ℝ hfim hmem
      have hdiff : f (x k) -ᵥ x₀ = PiLp.single 2 k (x k - x₀ k) := PiLp.ext fun j ↦ by
        change Function.update x₀.ofLp k (x k) j - x₀ j = Pi.single k (x k - x₀ k) j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      exact hdiff ▸ AffineSubspace.vsub_mem_direction hfx hx₀_span
    have hsum_dir : (∑ k : ι, PiLp.single 2 k (x k - x₀ k)) ∈
        (affineSpan ℝ (productSet F)).direction := Submodule.sum_mem _ fun k _ ↦ hdir k
    have hsum_eq : ∑ k : ι, PiLp.single 2 k (x k - x₀ k) = x - x₀ := PiLp.ext fun j ↦ by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_) (by simp)).trans ?_
      · exact Pi.single_eq_of_ne hk.symm _
      · exact Pi.single_eq_same j _
    rw [hsum_eq] at hsum_dir
    simpa [vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hsum_dir hx₀_span

/-- On a finite `PiLp 2` product, `intrinsicInterior` commutes with `productSet`. -/
theorem intrinsicInterior_productSet {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    (F : ∀ k : ι, Set (E k)) :
    intrinsicInterior ℝ (productSet F) = productSet (fun k ↦ intrinsicInterior ℝ (F k)) := by
  by_cases hne : ∀ k, (F k).Nonempty
  · have hspan := affineSpan_productSet hne
    have hto : ∀ p : affineSpan ℝ (productSet F), ∀ k : ι, p.val k ∈ affineSpan ℝ (F k) :=
      fun p k ↦ by
        have hp : p.val ∈ (affineSpan ℝ (productSet F) : Set (PiLp 2 E)) := p.property
        rw [hspan] at hp; exact hp k
    have hinv : ∀ q : (∀ k : ι, affineSpan ℝ (F k)),
        WithLp.toLp 2 (fun k ↦ (q k).val) ∈ affineSpan ℝ (productSet F) := fun q ↦ by
      change WithLp.toLp 2 (fun k ↦ (q k).val) ∈ (affineSpan ℝ (productSet F) : Set (PiLp 2 E))
      rw [hspan]; exact fun k ↦ (q k).property
    let e : affineSpan ℝ (productSet F) ≃ₜ (∀ k : ι, affineSpan ℝ (F k)) :=
      { toFun := fun p k ↦ ⟨p.val k, hto p k⟩
        invFun := fun q ↦ ⟨WithLp.toLp 2 fun k ↦ (q k).val, hinv q⟩
        left_inv := fun p ↦ Subtype.ext (PiLp.ext fun _ ↦ rfl)
        right_inv := fun q ↦ funext fun _ ↦ Subtype.ext rfl
        continuous_toFun := continuous_pi fun k ↦
          Continuous.subtype_mk ((PiLp.continuous_apply 2 E k).comp continuous_subtypeVal) _
        continuous_invFun := Continuous.subtype_mk
          ((PiLp.continuous_toLp 2 E).comp
            (continuous_pi fun k ↦ continuous_subtypeVal.comp (continuous_apply k))) _ }
    have hpre : ((↑) ⁻¹' productSet F : Set (affineSpan ℝ (productSet F))) =
        e ⁻¹' Set.univ.pi (fun k ↦ ((↑) ⁻¹' F k : Set (affineSpan ℝ (F k)))) := by
      ext p; simp [e]
    ext x; rw [mem_intrinsicInterior, mem_productSet_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩ k
      rw [hpre, ← e.preimage_interior, interior_pi_set (Set.toFinite Set.univ)] at hp
      exact mem_intrinsicInterior.mpr ⟨e p k, hp k trivial, rfl⟩
    · intro hx
      choose p hp hpeq using fun k ↦ mem_intrinsicInterior.mp (hx k)
      refine ⟨e.symm p, ?_, PiLp.ext fun k ↦ hpeq k⟩
      rw [hpre, ← e.preimage_interior, Set.mem_preimage, e.apply_symm_apply,
        interior_pi_set (Set.toFinite Set.univ)]
      exact fun k _ ↦ hp k
  · push Not at hne
    obtain ⟨k₀, hk₀⟩ := hne
    have hprod_empty : productSet F = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have h := hx k₀; rw [hk₀] at h; exact h
    have hrhs_empty : productSet (fun k ↦ intrinsicInterior ℝ (F k)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have h : x k₀ ∈ intrinsicInterior ℝ (F k₀) := hx k₀
        rw [hk₀, intrinsicInterior_empty] at h; exact h
    rw [hprod_empty, intrinsicInterior_empty, hrhs_empty]

/-- Membership characterization for `intrinsicInterior ℝ (productSet F)`. -/
theorem mem_intrinsicInterior_productSet_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    {F : ∀ k : ι, Set (E k)} {x : PiLp 2 E} :
    x ∈ intrinsicInterior ℝ (productSet F) ↔ ∀ k, x k ∈ intrinsicInterior ℝ (F k) := by
  rw [intrinsicInterior_productSet, mem_productSet_iff]

/-- For a family of nonempty factor sets `F k`, `faceNormalCone (productSet Ω) (productSet F)`
splits coordinatewise. Nonemptiness of every `F k` is sharp (see
`faceNormalCone_productSet_empty_counterexample`). -/
theorem faceNormalCone_productSet {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    {Ω F : ∀ k : ι, Set (E k)} (hne : ∀ k, (F k).Nonempty) :
    faceNormalCone (productSet Ω) (productSet F) =
      productSet (fun k ↦ faceNormalCone (Ω k) (F k)) := by
  classical
  ext v
  simp only [mem_faceNormalCone_iff, mem_productSet_iff, normalCone_productSet]
  refine ⟨fun hv k yk hyk ↦ ?_, fun hv y hy k ↦ hv k (y k) (hy k)⟩
  let y₀ : PiLp 2 E := WithLp.toLp 2 fun j ↦ (hne j).some
  have hy₀ : y₀ ∈ productSet F := fun j ↦ (hne j).some_mem
  have h := hv _ (update_mem_productSet hy₀ hyk) k
  change v k ∈ normalCone (Ω k) (Function.update y₀.ofLp k yk k) at h
  rwa [Function.update_self] at h
end ProductSetFaces

/-! ### Euclidean intervals and boxes -/

section EuclideanBox
/-- Half-space presentation of `[a, b]` by the two constraints `x ≤ b` (`(1, b)`) and
`-x ≤ -a` (`(-1, -a)`), computable via `Finset.cons` since `(1 : ℝ) ≠ -1`. -/
def intervalPolyhedralRep (a b : ℝ) : PolyhedralRep ℝ where
  constraints := Finset.cons ((1 : ℝ), b) {((-1 : ℝ), -a)} (by simp; norm_num)

/-- Definitional unfolding of `(intervalPolyhedralRep a b).constraints`. -/
theorem intervalPolyhedralRep_def (a b : ℝ) :
    (intervalPolyhedralRep a b).constraints =
      Finset.cons ((1 : ℝ), b) {((-1 : ℝ), -a)} (by simp; norm_num) := rfl

/-- Membership characterization for `(intervalPolyhedralRep a b).constraints`. -/
@[simp, grind =] theorem mem_constraints_intervalPolyhedralRep_iff {a b : ℝ} {c : ℝ × ℝ} :
    c ∈ (intervalPolyhedralRep a b).constraints ↔ c = (1, b) ∨ c = (-1, -a) := by
  rw [intervalPolyhedralRep_def, Finset.mem_cons, Finset.mem_singleton]

/-- The carrier of `intervalPolyhedralRep a b` is `Set.Icc a b`. -/
@[simp] theorem carrier_intervalPolyhedralRep (a b : ℝ) :
    (intervalPolyhedralRep a b).carrier = Set.Icc a b := by
  ext x
  simp only [PolyhedralRep.mem_carrier_iff, mem_constraints_intervalPolyhedralRep_iff,
    forall_eq_or_imp, forall_eq, Set.mem_Icc, RCLike.inner_apply, conj_trivial]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- At any strictly interior point `a < x < b`, no constraint of `intervalPolyhedralRep a b` is
active. -/
theorem activeConstraints_intervalPolyhedralRep_eq_empty_of_strict {a b x : ℝ}
    (hax : a < x) (hxb : x < b) : (intervalPolyhedralRep a b).activeConstraints x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [PolyhedralRep.mem_activeConstraints_iff, mem_constraints_intervalPolyhedralRep_iff] at hc
  rcases hc.1 with rfl | rfl <;> (have h := hc.2; simp only [RCLike.inner_apply, conj_trivial] at h)
  · linarith
  · linarith

/-- Active face of `intervalPolyhedralRep a b` at the left endpoint `a` when `a ≤ b`. -/
theorem activeFace_intervalPolyhedralRep_left {a b : ℝ} (hab : a ≤ b) :
    (intervalPolyhedralRep a b).activeFace a = {a} := by
  ext y
  simp only [PolyhedralRep.mem_activeFace_iff, carrier_intervalPolyhedralRep, Set.mem_Icc,
    PolyhedralRep.mem_activeConstraints_iff, mem_constraints_intervalPolyhedralRep_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hact⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨le_rfl, hab⟩, fun _ ⟨_, heq⟩ ↦ heq⟩⟩
  have h := hact (-1, -a) ⟨Or.inr rfl, by simp [RCLike.inner_apply]⟩
  simp only [RCLike.inner_apply, conj_trivial] at h; linarith

/-- Active face of `intervalPolyhedralRep a b` at the right endpoint `b` when `a ≤ b`. -/
theorem activeFace_intervalPolyhedralRep_right {a b : ℝ} (hab : a ≤ b) :
    (intervalPolyhedralRep a b).activeFace b = {b} := by
  ext y
  simp only [PolyhedralRep.mem_activeFace_iff, carrier_intervalPolyhedralRep, Set.mem_Icc,
    PolyhedralRep.mem_activeConstraints_iff, mem_constraints_intervalPolyhedralRep_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hact⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨⟨hab, le_rfl⟩, fun _ ⟨_, heq⟩ ↦ heq⟩⟩
  have h := hact (1, b) ⟨Or.inl rfl, by simp [RCLike.inner_apply]⟩
  simp only [RCLike.inner_apply, conj_trivial] at h; linarith

/-- Active face of `intervalPolyhedralRep a b` at any strictly interior point `a < x < b`. -/
theorem activeFace_intervalPolyhedralRep_interior {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    (intervalPolyhedralRep a b).activeFace x = Set.Icc a b := by
  ext y; simp [PolyhedralRep.mem_activeFace_iff, carrier_intervalPolyhedralRep,
    activeConstraints_intervalPolyhedralRep_eq_empty_of_strict hax hxb]

/-- Coordinate-aligned Euclidean box `{x : EuclideanSpace ℝ (Fin n) | ∀ i, l i ≤ x i ∧ x i ≤ u i}`.
-/
def euclideanBox {n : ℕ} (l u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Definitional unfolding of `Optimization.euclideanBox`. -/
theorem euclideanBox_def {n : ℕ} (l u : Fin n → ℝ) :
    euclideanBox l u = {x : EuclideanSpace ℝ (Fin n) | ∀ i, l i ≤ x i ∧ x i ≤ u i} := rfl

/-- Membership characterization for `Optimization.euclideanBox`. -/
@[simp, grind =] theorem mem_euclideanBox_iff {n : ℕ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ euclideanBox l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

/-- `euclideanBox l u` is the `PiLp 2` product of closed intervals `Set.Icc (l i) (u i)`. -/
theorem euclideanBox_eq_productSet {n : ℕ} (l u : Fin n → ℝ) :
    euclideanBox l u = productSet (fun i : Fin n ↦ Set.Icc (l i) (u i)) := rfl

/-- `euclideanBox l u` is nonempty if and only if `l i ≤ u i` for every coordinate `i`. -/
theorem nonempty_euclideanBox_iff {n : ℕ} {l u : Fin n → ℝ} :
    (euclideanBox l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  rw [euclideanBox_eq_productSet, nonempty_productSet_iff]; simp only [Set.nonempty_Icc]

/-- Canonical `PolyhedralRep` for `euclideanBox l u`, built as the `PiLp 2` product of
one-dimensional `intervalPolyhedralRep (l i) (u i)` presentations. -/
noncomputable def euclideanBoxPolyhedralRep {n : ℕ} (l u : Fin n → ℝ) :
    PolyhedralRep (EuclideanSpace ℝ (Fin n)) :=
  productPolyhedralRep (fun i : Fin n ↦ intervalPolyhedralRep (l i) (u i))

/-- Definitional unfolding of `Optimization.euclideanBoxPolyhedralRep`. -/
theorem euclideanBoxPolyhedralRep_def {n : ℕ} (l u : Fin n → ℝ) :
    euclideanBoxPolyhedralRep l u =
      productPolyhedralRep (fun i : Fin n ↦ intervalPolyhedralRep (l i) (u i)) := rfl

/-- The carrier of `euclideanBoxPolyhedralRep l u` is `euclideanBox l u`. -/
@[simp] theorem carrier_euclideanBoxPolyhedralRep {n : ℕ} (l u : Fin n → ℝ) :
    (euclideanBoxPolyhedralRep l u).carrier = euclideanBox l u := by
  rw [euclideanBoxPolyhedralRep_def, carrier_productPolyhedralRep, euclideanBox_eq_productSet]
  congr 1; funext i; exact carrier_intervalPolyhedralRep (l i) (u i)

/-- Every Euclidean box is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_euclideanBox {n : ℕ} (l u : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (euclideanBox l u) :=
  carrier_euclideanBoxPolyhedralRep l u ▸ (euclideanBoxPolyhedralRep l u).isConvexPolyhedron_carrier

/-- Every Euclidean box is closed. -/
theorem isClosed_euclideanBox {n : ℕ} (l u : Fin n → ℝ) : IsClosed (euclideanBox l u) :=
  (isConvexPolyhedron_euclideanBox l u).isClosed

/-- Every Euclidean box is convex. -/
theorem convex_euclideanBox {n : ℕ} (l u : Fin n → ℝ) : Convex ℝ (euclideanBox l u) :=
  (isConvexPolyhedron_euclideanBox l u).convex

/-- Every Euclidean box `euclideanBox l u` is compact. -/
theorem isCompact_euclideanBox {n : ℕ} (l u : Fin n → ℝ) : IsCompact (euclideanBox l u) := by
  have heq : euclideanBox l u =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.univ.pi (fun i : Fin n ↦ Set.Icc (l i) (u i)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨_, hf, heq⟩ i ↦ heq ▸ hf i trivial⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- At any strictly interior point of `euclideanBox l u`, no constraint of
`euclideanBoxPolyhedralRep l u` is active. -/
theorem activeConstraints_euclideanBoxPolyhedralRep_eq_empty_of_strict {n : ℕ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hstrict : ∀ i, l i < x i ∧ x i < u i) :
    (euclideanBoxPolyhedralRep l u).activeConstraints x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [euclideanBoxPolyhedralRep_def, mem_activeConstraints_productPolyhedralRep_iff] at hc
  rcases hc with ⟨i, ci, hci, _⟩
  rw [activeConstraints_intervalPolyhedralRep_eq_empty_of_strict (hstrict i).1 (hstrict i).2] at hci
  exact Finset.notMem_empty ci hci

/-- The active face of `euclideanBoxPolyhedralRep l u` splits coordinatewise. -/
theorem activeFace_euclideanBoxPolyhedralRep_eq {n : ℕ} (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanBoxPolyhedralRep l u).activeFace x =
      productSet (fun i : Fin n ↦ (intervalPolyhedralRep (l i) (u i)).activeFace (x i)) :=
  activeFace_productPolyhedralRep_eq (fun i : Fin n ↦ intervalPolyhedralRep (l i) (u i)) x
end EuclideanBox

/-! ### Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma unitBox_eq_euclideanBox :
    unitBox = euclideanBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ 1) := by
  ext x; simp [mem_unitBox_iff, mem_euclideanBox_iff]

/-- **Positive witness on the unit square `[0, 1]²`**: using
`R = euclideanBoxPolyhedralRep (fun _ ↦ 0) (fun _ ↦ 1)` with carrier `unitBox`:
- at corner `x_c = (0, 0)`, the active face is `{x_c}` and `normalCone` is
  `{v | v 0 ≤ 0 ∧ v 1 ≤ 0}`;
- at edge midpoint `x_e = (0, 1/2)`, the active face is `{y ∈ unitBox | y 0 = 0}` with
  `x_e ∈ intrinsicInterior ℝ (R.activeFace x_e)` and `normalCone` `{v | v 0 ≤ 0 ∧ v 1 = 0}`;
- at interior point `x_i = (1/2, 1/2)`, `R.activeConstraints x_i = ∅`, the active face is
  `unitBox`, and `normalCone` is `{0}`;
- all three normal cones are pairwise distinct and all three active faces are faces of `unitBox`. -/
theorem unitBox_faces_and_normalCones_witness :
    let R : PolyhedralRep (EuclideanSpace ℝ (Fin 2)) :=
      euclideanBoxPolyhedralRep (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1)
    let xc : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
    let xe : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
    R.carrier = unitBox ∧
      R.activeFace xc = {xc} ∧
      R.activeFace xe = {y ∈ unitBox | y 0 = 0} ∧
      R.activeConstraints xi = ∅ ∧
      R.activeFace xi = unitBox ∧
      IsFace unitBox (R.activeFace xc) ∧
      IsFace unitBox (R.activeFace xe) ∧
      IsFace unitBox (R.activeFace xi) ∧
      xe ∈ intrinsicInterior ℝ (R.activeFace xe) ∧
      normalCone unitBox xc = {v | v 0 ≤ 0 ∧ v 1 ≤ 0} ∧
      normalCone unitBox xe = {v | v 0 ≤ 0 ∧ v 1 = 0} ∧
      normalCone unitBox xi = {0} ∧
      normalCone unitBox xc ≠ normalCone unitBox xe ∧
      normalCone unitBox xe ≠ normalCone unitBox xi ∧
      normalCone unitBox xc ≠ normalCone unitBox xi := by
  intro R xc xe xi
  have hR_car : R.carrier = unitBox := by
    rw [carrier_euclideanBoxPolyhedralRep, ← unitBox_eq_euclideanBox]
  have hxc : xc ∈ R.carrier := by rw [hR_car]; intro i; fin_cases i <;> simp [xc]
  have hxe : xe ∈ R.carrier := by rw [hR_car]; intro i; fin_cases i <;> norm_num [xe]
  have hxi : xi ∈ R.carrier := by rw [hR_car]; intro i; fin_cases i <;> norm_num [xi]
  have hface_c : R.activeFace xc = {xc} := by
    rw [activeFace_euclideanBoxPolyhedralRep_eq]; ext y
    simp only [mem_productSet_iff, Set.mem_singleton_iff, PiLp.ext_iff]
    refine ⟨fun h i ↦ ?_, fun h i ↦ by
      rw [h i]
      exact PolyhedralRep.self_mem_activeFace _
        (by rw [carrier_intervalPolyhedralRep]; fin_cases i <;> simp [xc])⟩
    fin_cases i
    · have h0 : y 0 ∈ (intervalPolyhedralRep 0 1).activeFace 0 := h 0
      rwa [activeFace_intervalPolyhedralRep_left (by norm_num)] at h0
    · have h1 : y 1 ∈ (intervalPolyhedralRep 0 1).activeFace 0 := h 1
      rwa [activeFace_intervalPolyhedralRep_left (by norm_num)] at h1
  have hface_e : R.activeFace xe = {y ∈ unitBox | y 0 = 0} := by
    rw [activeFace_euclideanBoxPolyhedralRep_eq]; ext y
    simp only [mem_productSet_iff, Set.mem_ofPred_eq, mem_unitBox_iff]
    constructor
    · intro h
      have h0 : y 0 ∈ (intervalPolyhedralRep 0 1).activeFace 0 := h 0
      rw [activeFace_intervalPolyhedralRep_left (by norm_num), Set.mem_singleton_iff] at h0
      have h1 : y 1 ∈ (intervalPolyhedralRep 0 1).activeFace (1 / 2) := h 1
      rw [activeFace_intervalPolyhedralRep_interior (by norm_num) (by norm_num)] at h1
      refine ⟨fun i ↦ ?_, h0⟩
      fin_cases i
      · change 0 ≤ y 0 ∧ y 0 ≤ 1; rw [h0]; exact ⟨le_rfl, zero_le_one⟩
      · exact h1
    · rintro ⟨hy, hy0⟩ i
      fin_cases i
      · change y 0 ∈ (intervalPolyhedralRep 0 1).activeFace 0
        rw [activeFace_intervalPolyhedralRep_left (by norm_num), Set.mem_singleton_iff]; exact hy0
      · change y 1 ∈ (intervalPolyhedralRep 0 1).activeFace (1 / 2)
        rw [activeFace_intervalPolyhedralRep_interior (by norm_num) (by norm_num)]; exact hy 1
  have hact_i : R.activeConstraints xi = ∅ :=
    activeConstraints_euclideanBoxPolyhedralRep_eq_empty_of_strict
      (fun i ↦ by fin_cases i <;> norm_num [xi])
  have hface_i : R.activeFace xi = unitBox := by
    ext y; simp [PolyhedralRep.mem_activeFace_iff, hact_i, hR_car]
  have hNc : normalCone unitBox xc = {v | v 0 ≤ 0 ∧ v 1 ≤ 0} := by
    ext v; simp only [mem_normalCone_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ⟨hR_car ▸ hxc, fun y hy ↦ by
      rw [inner_fin2]; have := (hy 0).1; have := (hy 1).1
      change v 0 * (y 0 - 0) + v 1 * (y 1 - 0) ≤ 0; nlinarith⟩⟩
    have h0 := hv (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun i ↦ by fin_cases i <;> simp)
    have h1 := hv (WithLp.toLp 2 ![(0 : ℝ), 1]) (fun i ↦ by fin_cases i <;> simp)
    rw [inner_fin2] at h0 h1
    change v 0 * (1 - 0) + v 1 * (0 - 0) ≤ 0 at h0
    change v 0 * (0 - 0) + v 1 * (1 - 0) ≤ 0 at h1
    exact ⟨by linarith, by linarith⟩
  have hNe : normalCone unitBox xe = {v | v 0 ≤ 0 ∧ v 1 = 0} := by
    ext v; simp only [mem_normalCone_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun ⟨hv0, hv1⟩ ↦ ⟨hR_car ▸ hxe, fun y hy ↦ by
      rw [inner_fin2]; have := (hy 0).1
      change v 0 * (y 0 - 0) + v 1 * (y 1 - 1 / 2) ≤ 0; rw [hv1]; nlinarith⟩⟩
    have h0 := hv (WithLp.toLp 2 ![(1 : ℝ), 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    have h1 := hv (WithLp.toLp 2 ![(0 : ℝ), 1]) (fun i ↦ by fin_cases i <;> norm_num)
    have h2 := hv (WithLp.toLp 2 ![(0 : ℝ), 0]) (fun i ↦ by fin_cases i <;> norm_num)
    rw [inner_fin2] at h0 h1 h2
    change v 0 * (1 - 0) + v 1 * (1 / 2 - 1 / 2) ≤ 0 at h0
    change v 0 * (0 - 0) + v 1 * (1 - 1 / 2) ≤ 0 at h1
    change v 0 * (0 - 0) + v 1 * (0 - 1 / 2) ≤ 0 at h2
    exact ⟨by linarith, by linarith⟩
  have hNi : normalCone unitBox xi = {0} := by
    ext v; simp only [mem_normalCone_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun h ↦ h ▸ zero_mem_normalCone (hR_car ▸ hxi)⟩
    have h0p := hv (WithLp.toLp 2 ![(1 : ℝ), 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    have h0m := hv (WithLp.toLp 2 ![(0 : ℝ), 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    have h1p := hv (WithLp.toLp 2 ![(1 / 2 : ℝ), 1]) (fun i ↦ by fin_cases i <;> norm_num)
    have h1m := hv (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) (fun i ↦ by fin_cases i <;> norm_num)
    rw [inner_fin2] at h0p h0m h1p h1m
    change v 0 * (1 - 1 / 2) + v 1 * (1 / 2 - 1 / 2) ≤ 0 at h0p
    change v 0 * (0 - 1 / 2) + v 1 * (1 / 2 - 1 / 2) ≤ 0 at h0m
    change v 0 * (1 / 2 - 1 / 2) + v 1 * (1 - 1 / 2) ≤ 0 at h1p
    change v 0 * (1 / 2 - 1 / 2) + v 1 * (0 - 1 / 2) ≤ 0 at h1m
    ext i; fin_cases i <;> simp <;> linarith
  have hne_ce : normalCone unitBox xc ≠ normalCone unitBox xe := fun heq ↦ by
    have hm : WithLp.toLp 2 ![(0 : ℝ), -1] ∈ normalCone unitBox xc := by rw [hNc]; norm_num
    rw [heq, hNe] at hm; exact absurd hm.2 (by norm_num)
  have hne_ei : normalCone unitBox xe ≠ normalCone unitBox xi := fun heq ↦ by
    have hm : WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ normalCone unitBox xe := by rw [hNe]; norm_num
    rw [heq, hNi, Set.mem_singleton_iff] at hm
    have h0 : (-1 : ℝ) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hm
    norm_num at h0
  have hne_ci : normalCone unitBox xc ≠ normalCone unitBox xi := fun heq ↦ by
    have hm : WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ normalCone unitBox xc := by rw [hNc]; norm_num
    rw [heq, hNi, Set.mem_singleton_iff] at hm
    have h0 : (-1 : ℝ) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hm
    norm_num at h0
  exact ⟨hR_car, hface_c, hface_e, hact_i, hface_i, hR_car ▸ R.isFace_activeFace hxc,
    hR_car ▸ R.isFace_activeFace hxe, hR_car ▸ R.isFace_activeFace hxi,
    R.mem_intrinsicInterior_activeFace hxe, hNc, hNe, hNi, hne_ce, hne_ei, hne_ci⟩

/-- **Negative `IsFace` witness**: the singleton `{(0, 1/2)}` is a nonempty closed convex subset
of `unitBox`, yet it is not a face of `unitBox` since it is the midpoint of `(0, 0)` and `(0, 1)`.
-/
theorem not_isFace_unitBox_edge_midpoint_singleton :
    ¬ IsFace unitBox ({WithLp.toLp 2 ![(0 : ℝ), 1 / 2]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hF
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hx₀ : x₀ ∈ unitBox := fun i ↦ by fin_cases i <;> simp [x₀]
  have hx₁ : x₁ ∈ unitBox := fun i ↦ by fin_cases i <;> simp [x₁]
  have hmid : (1 - (2⁻¹ : ℝ)) • x₀ + (2⁻¹ : ℝ) • x₁ = WithLp.toLp 2 ![(0 : ℝ), 1 / 2] := by
    ext i; fin_cases i <;> norm_num [x₀, x₁]
  have hmem : x₀ ∈ ({WithLp.toLp 2 ![(0 : ℝ), 1 / 2]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (hF.mem_endpoints hx₀ hx₁ (by norm_num : (2⁻¹ : ℝ) ∈ Set.Ioo 0 1)
      (by rw [hmid]; rfl)).1
  rw [Set.mem_singleton_iff] at hmem
  have h1 : (0 : ℝ) = 1 / 2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hmem
  norm_num at h1

/-- **Negative `PolyhedralRep` witness**: the closed unit disk in `EuclideanSpace ℝ (Fin 2)` is
not a convex polyhedron and therefore admits no finite half-space presentation `PolyhedralRep`. -/
theorem not_exists_polyhedralRep_closedBall_finTwo :
    ¬ TauCeti.IsConvexPolyhedron (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ ∃ R : PolyhedralRep (EuclideanSpace ℝ (Fin 2)),
          R.carrier = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨TauCeti.not_isConvexPolyhedron_closedBall_finTwo,
    fun ⟨R, hR⟩ ↦ TauCeti.not_isConvexPolyhedron_closedBall_finTwo
      (hR ▸ R.isConvexPolyhedron_carrier)⟩

/-- **Sharpness witness for `faceNormalCone_productSet`**: dropping nonemptiness of a factor `F k`
breaks the product splitting identity because `faceNormalCone Ω ∅ = Set.univ`. -/
theorem faceNormalCone_productSet_empty_counterexample :
    let Ω : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let F : Fin 2 → Set ℝ := fun i ↦ if i = 0 then ∅ else {0}
    faceNormalCone (productSet Ω) (productSet F) ≠
      productSet (fun k ↦ faceNormalCone (Ω k) (F k)) := by
  intro Ω F heq
  have hprod_empty : productSet F = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ by have h0 := hx 0; simp [F] at h0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hv_lhs : v ∈ faceNormalCone (productSet Ω) (productSet F) := by
    rw [hprod_empty, faceNormalCone_empty]; trivial
  rw [heq] at hv_lhs
  have hnorm : (1 : ℝ) ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 := by
    have := mem_faceNormalCone_iff.mp (hv_lhs 1) 0 (by simp [F]); simpa [v, Ω] using this
  have hle := (mem_normalCone_iff.mp hnorm).2 1 ⟨zero_le_one, le_rfl⟩
  simp only [RCLike.inner_apply, conj_trivial] at hle; linarith
end Witnesses

end Optimization
