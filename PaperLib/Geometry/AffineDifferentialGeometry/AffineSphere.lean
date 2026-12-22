module

public import PaperLib.Geometry.AffineDifferentialGeometry.TransversalImmersion
public import Mathlib.LinearAlgebra.Trace

/-!
# Affine Spheres, Centroaffine Hypersurfaces, and Monge Graph Normalization

Umbilical equiaffine hypersurfaces (`TauCeti.affineMeanCurvature`,
`TauCeti.IsImproperAffineSphereOn`, `TauCeti.IsProperAffineSphereOn`, `TauCeti.centroaffineNormal`),
Monge graphs `TauCeti.mongeGraph` with `TauCeti.verticalNormal` and `TauCeti.tiltedGraphNormal`,
centroaffine structure equations, constancy of improper normals on open convex domains, Blaschke
volume matching and real Monge-Ampère improper spheres via `TauCeti.bilinFormDet`, and quadrics.

## Main declarations
- `TauCeti.affineMeanCurvature`, `TauCeti.IsImproperAffineSphereOn`,
  `TauCeti.IsProperAffineSphereOn`, `TauCeti.centroaffineNormal`, `TauCeti.mongeGraph`,
  `TauCeti.verticalNormal`, `TauCeti.tiltedGraphNormal`, `TauCeti.bilinFormDet`.
- `TauCeti.IsProperAffineSphereOn.affineShapeOperator_eq_smul_id`,
  `TauCeti.IsProperAffineSphereOn.affineMeanCurvature_eq`,
  `TauCeti.IsProperAffineSphereOn.affineCurvature_eq`,
  `TauCeti.isImproperAffineSphereOn_iff_exists_const`.
- `TauCeti.isImproperAffineSphereOn_mongeGraph_verticalNormal`,
  `TauCeti.isTransversalAt_mongeGraph_tiltedGraphNormal`,
  `TauCeti.transversalOneForm_mongeGraph_tiltedGraphNormal_eq_zero_iff`,
  `TauCeti.blaschke_volume_matching_iff`, `TauCeti.blaschke_volume_matching_verticalNormal_iff`.
- `TauCeti.ellipticParaboloidFn`, `TauCeti.hyperbolicParaboloidFn`,
  `TauCeti.upperHyperboloidSheet`.

## References

* Rolf Schneider, *The copolarity of pseudo-cones*, arXiv:2407.17320 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Module
open scoped Submodule Topology

noncomputable section

namespace TauCeti

/-! ### Affine mean curvature, affine spheres, centroaffine normals, and Monge graphs -/

section MeanCurvature

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Affine mean curvature** `H_{i,ξ}(x) = (dim_ℝ V)⁻¹ * tr(S_{i,ξ}(x))` (`0` if `dim_ℝ V = 0`). -/
def affineMeanCurvature (i ξ : V → E) (x : V) : ℝ :=
  (Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V (affineShapeOperator i ξ x : V →ₗ[ℝ] V)

/-- Definitional equality for `affineMeanCurvature`. -/
theorem affineMeanCurvature_def (i ξ : V → E) (x : V) : affineMeanCurvature i ξ x =
    (Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V (affineShapeOperator i ξ x : V →ₗ[ℝ] V) :=
  (rfl)

/-- On a subsingleton domain (`dim_ℝ V = 0`), `affineMeanCurvature` vanishes identically. -/
@[simp] theorem affineMeanCurvature_of_subsingleton [Subsingleton V] (i ξ : V → E) (x : V) :
    affineMeanCurvature i ξ x = 0 := by
  rw [affineMeanCurvature_def, Module.finrank_zero_of_subsingleton, Nat.cast_zero, inv_zero,
    zero_mul]

variable [FiniteDimensional ℝ V]

/-- Scalar normal rescaling scales `affineMeanCurvature` by `φ x` when `φ x ≠ 0`. -/
theorem affineMeanCurvature_smul_normal {i ξ : V → E} {φ : V → ℝ} {x : V}
    (h : IsTransversalAt i ξ x) (hφ : φ x ≠ 0)
    (hξd : DifferentiableAt ℝ ξ x) (hφd : DifferentiableAt ℝ φ x) :
    affineMeanCurvature i (fun y ↦ φ y • ξ y) x = φ x * affineMeanCurvature i ξ x := by
  rw [affineMeanCurvature_def, affineMeanCurvature_def,
    affineShapeOperator_smul_normal h hφ hξd hφd, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]; ring

variable [FiniteDimensional ℝ E] in
/-- **Full general affine group invariance of affine mean curvature** under `A : E ≃ᵃ[ℝ] E`. -/
theorem affineMeanCurvature_affineEquiv_comp {i ξ : V → E} {x : V} (A : E ≃ᵃ[ℝ] E)
    (hξ : DifferentiableAt ℝ ξ x) :
    affineMeanCurvature (A ∘ i) (A.linear ∘ ξ) x = affineMeanCurvature i ξ x := by
  rw [affineMeanCurvature_def, affineMeanCurvature_def, affineShapeOperator_affineEquiv_comp A hξ]

end MeanCurvature

section AffineSphereDefs

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(i, ξ)` is an **improper affine sphere** on `U` if at every `x ∈ U` it is equiaffine and has
vanishing affine shape operator `S_{i,ξ}(x) = 0`. -/
def IsImproperAffineSphereOn (i ξ : V → E) (U : Set V) : Prop :=
  ∀ x ∈ U, IsEquiaffineAt i ξ x ∧ affineShapeOperator i ξ x = 0

/-- Definitional equality for `IsImproperAffineSphereOn`. -/
theorem isImproperAffineSphereOn_def (i ξ : V → E) (U : Set V) : IsImproperAffineSphereOn i ξ U =
    (∀ x ∈ U, IsEquiaffineAt i ξ x ∧ affineShapeOperator i ξ x = 0) := (rfl)

/-- Pointwise characterization of `IsImproperAffineSphereOn`. -/
@[simp, grind =] theorem isImproperAffineSphereOn_iff {i ξ : V → E} {U : Set V} :
    IsImproperAffineSphereOn i ξ U ↔
      ∀ x ∈ U, IsEquiaffineAt i ξ x ∧ affineShapeOperator i ξ x = 0 := Iff.rfl

/-- An improper affine sphere on `U` is equiaffine at every point `x ∈ U`. -/
theorem IsImproperAffineSphereOn.isEquiaffineAt {i ξ : V → E} {U : Set V} {x : V}
    (h : IsImproperAffineSphereOn i ξ U) (hx : x ∈ U) : IsEquiaffineAt i ξ x := (h x hx).1

/-- An improper affine sphere on `U` is transversal at every point `x ∈ U`. -/
theorem IsImproperAffineSphereOn.isTransversalAt {i ξ : V → E} {U : Set V} {x : V}
    (h : IsImproperAffineSphereOn i ξ U) (hx : x ∈ U) : IsTransversalAt i ξ x :=
  (h.isEquiaffineAt hx).isTransversalAt

/-- An improper affine sphere on `U` has vanishing affine shape operator at every `x ∈ U`. -/
theorem IsImproperAffineSphereOn.affineShapeOperator_eq_zero {i ξ : V → E} {U : Set V} {x : V}
    (h : IsImproperAffineSphereOn i ξ U) (hx : x ∈ U) : affineShapeOperator i ξ x = 0 := (h x hx).2

/-- Being an improper affine sphere restricts to any subset `U' ⊆ U`. -/
theorem IsImproperAffineSphereOn.mono {i ξ : V → E} {U U' : Set V}
    (h : IsImproperAffineSphereOn i ξ U) (hsub : U' ⊆ U) : IsImproperAffineSphereOn i ξ U' :=
  fun x hx ↦ h x (hsub hx)

/-- Every improper affine sphere has vanishing affine mean curvature on `U`. -/
theorem IsImproperAffineSphereOn.affineMeanCurvature_eq_zero {i ξ : V → E} {U : Set V} {x : V}
    (h : IsImproperAffineSphereOn i ξ U) (hx : x ∈ U) : affineMeanCurvature i ξ x = 0 := by
  rw [affineMeanCurvature_def, h.affineShapeOperator_eq_zero hx,
    ContinuousLinearMap.toLinearMap_zero, map_zero, mul_zero]

/-- `(i, ξ)` is a **proper affine sphere** on `U` with center `c₀ : E` and nonzero principal
curvature `lam : ℝ` if `lam ≠ 0` and at every `x ∈ U` it is transversal and
`ξ x = -lam • (i x - c₀)`. -/
def IsProperAffineSphereOn (i ξ : V → E) (U : Set V) (c₀ : E) (lam : ℝ) : Prop :=
  lam ≠ 0 ∧ ∀ x ∈ U, IsTransversalAt i ξ x ∧ ξ x = -lam • (i x - c₀)

/-- Definitional equality for `IsProperAffineSphereOn`. -/
theorem isProperAffineSphereOn_def (i ξ : V → E) (U : Set V) (c₀ : E) (lam : ℝ) :
    IsProperAffineSphereOn i ξ U c₀ lam =
      (lam ≠ 0 ∧ ∀ x ∈ U, IsTransversalAt i ξ x ∧ ξ x = -lam • (i x - c₀)) := (rfl)

/-- Pointwise characterization of `IsProperAffineSphereOn`. -/
@[simp, grind =] theorem isProperAffineSphereOn_iff {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ} :
    IsProperAffineSphereOn i ξ U c₀ lam ↔
      lam ≠ 0 ∧ ∀ x ∈ U, IsTransversalAt i ξ x ∧ ξ x = -lam • (i x - c₀) := Iff.rfl

/-- A proper affine sphere has nonzero principal curvature parameter `lam`. -/
theorem IsProperAffineSphereOn.lam_ne_zero {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ}
    (h : IsProperAffineSphereOn i ξ U c₀ lam) : lam ≠ 0 := h.1

/-- A proper affine sphere on `U` is transversal at every point `x ∈ U`. -/
theorem IsProperAffineSphereOn.isTransversalAt {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ}
    {x : V} (h : IsProperAffineSphereOn i ξ U c₀ lam) (hx : x ∈ U) : IsTransversalAt i ξ x :=
  (h.2 x hx).1

/-- Along a proper affine sphere on `U`, `ξ x = -lam • (i x - c₀)` for every `x ∈ U`. -/
theorem IsProperAffineSphereOn.normal_eq {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ}
    {x : V} (h : IsProperAffineSphereOn i ξ U c₀ lam) (hx : x ∈ U) : ξ x = -lam • (i x - c₀) :=
  (h.2 x hx).2

/-- Being a proper affine sphere restricts to any subset `U' ⊆ U`. -/
theorem IsProperAffineSphereOn.mono {i ξ : V → E} {U U' : Set V} {c₀ : E} {lam : ℝ}
    (h : IsProperAffineSphereOn i ξ U c₀ lam) (hsub : U' ⊆ U) :
    IsProperAffineSphereOn i ξ U' c₀ lam := ⟨h.1, fun x hx ↦ h.2 x (hsub hx)⟩

end AffineSphereDefs

section CentroaffineAndGraphs

/-- **Centroaffine normal** `ξ^{\mathrm{ca}}_{c₀, i}(x) = c₀ - i(x)` centered at `c₀`. -/
def centroaffineNormal {V E : Type*} [Sub E] (c₀ : E) (i : V → E) (x : V) : E := c₀ - i x

/-- Definitional equality for `centroaffineNormal`. -/
theorem centroaffineNormal_def {V E : Type*} [Sub E] (c₀ : E) (i : V → E) :
    centroaffineNormal c₀ i = fun x ↦ c₀ - i x := (rfl)

/-- Pointwise evaluation of `centroaffineNormal`. -/
@[simp, grind =] theorem centroaffineNormal_apply {V E : Type*} [Sub E] (c₀ : E) (i : V → E)
    (x : V) : centroaffineNormal c₀ i x = c₀ - i x := (rfl)

/-- `(i, centroaffineNormal c₀ i)` is a proper affine sphere on `U` with center `c₀` and `lam = 1`
if and only if it is transversal at every point of `U`. -/
theorem isProperAffineSphereOn_centroaffineNormal_iff {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : V → E} {U : Set V} {c₀ : E} :
    IsProperAffineSphereOn i (centroaffineNormal c₀ i) U c₀ 1 ↔
      ∀ x ∈ U, IsTransversalAt i (centroaffineNormal c₀ i) x := by
  rw [isProperAffineSphereOn_iff]
  refine ⟨fun h x hx ↦ (h.2 x hx).1, fun h ↦ ⟨one_ne_zero, fun x hx ↦ ⟨h x hx, ?_⟩⟩⟩
  rw [centroaffineNormal_apply, neg_one_smul, neg_sub]

/-- **Monge graph immersion** `Γ_f(x) = (x, f x)`. -/
def mongeGraph {V : Type*} (f : V → ℝ) (x : V) : V × ℝ := (x, f x)

/-- Definitional equality for `mongeGraph`. -/
theorem mongeGraph_def {V : Type*} (f : V → ℝ) : mongeGraph f = fun x ↦ (x, f x) := (rfl)

/-- Pointwise evaluation of `mongeGraph`. -/
@[simp, grind =] theorem mongeGraph_apply {V : Type*} (f : V → ℝ) (x : V) :
    mongeGraph f x = (x, f x) := (rfl)

/-- **Vertical graph normal** `ξ_{\mathrm{vert}}(x) = (0, 1)`. -/
def verticalNormal {V : Type*} [Zero V] : V → V × ℝ := fun _ ↦ (0, 1)

/-- Definitional equality for `verticalNormal`. -/
theorem verticalNormal_def {V : Type*} [Zero V] : (verticalNormal : V → V × ℝ) = fun _ ↦ (0, 1) :=
  (rfl)

/-- Pointwise evaluation of `verticalNormal`. -/
@[simp, grind =] theorem verticalNormal_apply {V : Type*} [Zero V] (x : V) :
    verticalNormal x = (0, 1) := (rfl)

/-- **Tilted-scaled graph normal** `ξ_{f, Z, φ}(x) = (Z x, Df(x)(Z x) + φ x)`. -/
def tiltedGraphNormal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (Z : V → V) (φ : V → ℝ) (x : V) : V × ℝ :=
  (Z x, fderiv ℝ f x (Z x) + φ x)

/-- Definitional equality for `tiltedGraphNormal`. -/
theorem tiltedGraphNormal_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (Z : V → V) (φ : V → ℝ) :
    tiltedGraphNormal f Z φ = fun x ↦ (Z x, fderiv ℝ f x (Z x) + φ x) := (rfl)

/-- Pointwise evaluation of `tiltedGraphNormal`. -/
@[simp, grind =] theorem tiltedGraphNormal_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : V → ℝ) (Z : V → V) (φ : V → ℝ) (x : V) :
    tiltedGraphNormal f Z φ x = (Z x, fderiv ℝ f x (Z x) + φ x) := (rfl)

/-- Setting `Z = 0` and `φ = 1` in `tiltedGraphNormal` recovers `verticalNormal`. -/
@[simp] theorem tiltedGraphNormal_zero_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) : tiltedGraphNormal f 0 (fun _ ↦ 1) = verticalNormal := by ext x <;> simp

end CentroaffineAndGraphs

/-! ### Centroaffine structure equations and constancy of improper normals -/

section ProperAndImproperStructure

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem IsProperAffineSphereOn.fderiv_normal_eq {i ξ : V → E} {U : Set V} {c₀ : E}
    {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U) (hx : x ∈ U)
    (hi : DifferentiableAt ℝ i x) : fderiv ℝ ξ x = (-lam) • fderiv ℝ i x := by
  have hev : ξ =ᶠ[𝓝 x] fun y ↦ (-lam) • (i y - c₀) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ hsphere.normal_eq hy
  exact (((hi.hasFDerivAt.sub_const c₀).const_smul (-lam)).congr_of_eventuallyEq hev).fderiv

private theorem IsProperAffineSphereOn.transversal_and_contDiffAt_normal {i ξ : V → E} {U : Set V}
    {c₀ : E} {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U)
    (hx : x ∈ U) (hi : ContDiffAt ℝ 3 i x) :
    (∀ᶠ y in 𝓝 x, IsTransversalAt i ξ y) ∧ ContDiffAt ℝ 2 ξ x :=
  ⟨Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ hsphere.isTransversalAt hy,
    (((hi.of_le (by norm_num)).sub contDiffAt_const).const_smul (-lam)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun _ hy ↦ hsphere.normal_eq hy)⟩

private theorem fderiv_centroaffineNormal {i : V → E} {c₀ : E} {x : V}
    (hi : DifferentiableAt ℝ i x) : fderiv ℝ (centroaffineNormal c₀ i) x = -fderiv ℝ i x := by
  rw [centroaffineNormal_def]; exact (hi.hasFDerivAt.const_sub c₀).fderiv

variable [FiniteDimensional ℝ V]

/-- On an open set `U`, a proper affine sphere has vanishing transversal `1`-form `θ_{i,ξ}(x) = 0`
at every differentiable point `x ∈ U` of `i`. -/
theorem IsProperAffineSphereOn.transversalOneForm_eq_zero {i ξ : V → E} {U : Set V} {c₀ : E}
    {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U) (hx : x ∈ U)
    (hi : DifferentiableAt ℝ i x) : transversalOneForm i ξ x = 0 := by
  ext v
  rw [transversalOneForm_apply, hsphere.fderiv_normal_eq hU hx hi, smul_apply, map_smul,
    (hsphere.isTransversalAt hx).conormalForm_fderiv, smul_zero, zero_apply]

/-- On an open set `U`, every proper affine sphere is equiaffine at each differentiable point
`x ∈ U` of `i`. -/
theorem IsProperAffineSphereOn.isEquiaffineAt {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ}
    {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U) (hx : x ∈ U)
    (hi : DifferentiableAt ℝ i x) : IsEquiaffineAt i ξ x :=
  isEquiaffineAt_iff.mpr ⟨hsphere.isTransversalAt hx, hsphere.transversalOneForm_eq_zero hU hx hi⟩

/-- **Proper affine sphere shape operator**: `S_{i,ξ}(x) = lam • id_V` on an open set `U`. -/
theorem IsProperAffineSphereOn.affineShapeOperator_eq_smul_id {i ξ : V → E} {U : Set V} {c₀ : E}
    {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U) (hx : x ∈ U)
    (hi : DifferentiableAt ℝ i x) :
    affineShapeOperator i ξ x = lam • ContinuousLinearMap.id ℝ V := by
  ext v
  rw [affineShapeOperator_apply, hsphere.fderiv_normal_eq hU hx hi, smul_apply, map_smul,
    (hsphere.isTransversalAt hx).tangentialProj_fderiv, neg_smul, neg_neg, smul_apply,
    ContinuousLinearMap.id_apply]

/-- **Proper affine sphere mean curvature**: `H_{i,ξ}(x) = lam` when `[Nontrivial V]`. -/
theorem IsProperAffineSphereOn.affineMeanCurvature_eq [Nontrivial V] {i ξ : V → E} {U : Set V}
    {c₀ : E} {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U)
    (hx : x ∈ U) (hi : DifferentiableAt ℝ i x) : affineMeanCurvature i ξ x = lam := by
  have hdim : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := V)).ne'
  rw [affineMeanCurvature_def, hsphere.affineShapeOperator_eq_smul_id hU hx hi,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, map_smul, LinearMap.trace_id,
    smul_eq_mul, mul_comm lam, ← mul_assoc, inv_mul_cancel₀ hdim, one_mul]

/-- **Proper affine sphere mean curvature** under `1 ≤ Module.finrank ℝ V`: `H_{i,ξ}(x) = lam`. -/
theorem IsProperAffineSphereOn.affineMeanCurvature_eq_of_one_le_finrank {i ξ : V → E} {U : Set V}
    {c₀ : E} {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U)
    (hx : x ∈ U) (hi : DifferentiableAt ℝ i x) (hdim : 1 ≤ Module.finrank ℝ V) :
    affineMeanCurvature i ξ x = lam :=
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hdim)
  hsphere.affineMeanCurvature_eq hU hx hi

/-- **Proper affine sphere Gauss curvature equation**:
`R^{i,ξ}_x(u, v)w = lam • (h(v, w) • u - h(u, w) • v)` at a `C³` point `x ∈ U`. -/
theorem IsProperAffineSphereOn.affineCurvature_eq {i ξ : V → E} {U : Set V} {c₀ : E} {lam : ℝ}
    {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U) (hx : x ∈ U)
    (hi : ContDiffAt ℝ 3 i x) (u v w : V) :
    affineCurvature i ξ x u v w =
      lam • (affineFundamentalForm i ξ x v w • u - affineFundamentalForm i ξ x u w • v) := by
  obtain ⟨htrans, hξ⟩ := hsphere.transversal_and_contDiffAt_normal hU hx hi
  rw [affineCurvature_eq_gauss htrans hi hξ u v w,
    hsphere.affineShapeOperator_eq_smul_id hU hx (hi.differentiableAt (by norm_num))]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [smul_sub, smul_comm, smul_comm (affineFundamentalForm i ξ x u w)]

/-- **Proper affine sphere cubic form symmetry**: `(∇_u h)_x(v, w) = (∇_v h)_x(u, w)` (`C³`). -/
theorem IsProperAffineSphereOn.covDerivAffineFundamentalForm_comm {i ξ : V → E} {U : Set V}
    {c₀ : E} {lam : ℝ} {x : V} (hsphere : IsProperAffineSphereOn i ξ U c₀ lam) (hU : IsOpen U)
    (hx : x ∈ U) (hi : ContDiffAt ℝ 3 i x) (u v w : V) :
    covDerivAffineFundamentalForm i ξ x u v w = covDerivAffineFundamentalForm i ξ x v u w := by
  obtain ⟨htrans, hξ⟩ := hsphere.transversal_and_contDiffAt_normal hU hx hi
  exact covDerivAffineFundamentalForm_swap_first_second_of_isEquiaffineAt htrans
    (hsphere.isEquiaffineAt hU hx (hi.differentiableAt (by norm_num))) hi hξ u v w

/-- Every transversal centroaffine immersion has vanishing transversal `1`-form `θ = 0` at a
differentiable point of `i`. -/
theorem transversalOneForm_centroaffineNormal {i : V → E} {c₀ : E} {x : V}
    (ht : IsTransversalAt i (centroaffineNormal c₀ i) x) (hi : DifferentiableAt ℝ i x) :
    transversalOneForm i (centroaffineNormal c₀ i) x = 0 := by
  ext v
  rw [transversalOneForm_apply, fderiv_centroaffineNormal hi, neg_apply, map_neg,
    ht.conormalForm_fderiv, neg_zero, zero_apply]

/-- Every transversal centroaffine immersion is equiaffine at a differentiable point of `i`. -/
theorem isEquiaffineAt_centroaffineNormal {i : V → E} {c₀ : E} {x : V}
    (ht : IsTransversalAt i (centroaffineNormal c₀ i) x) (hi : DifferentiableAt ℝ i x) :
    IsEquiaffineAt i (centroaffineNormal c₀ i) x :=
  isEquiaffineAt_iff.mpr ⟨ht, transversalOneForm_centroaffineNormal ht hi⟩

/-- **Centroaffine shape operator**: `S = id_V` at a transversal differentiable point of `i`. -/
theorem affineShapeOperator_centroaffineNormal {i : V → E} {c₀ : E} {x : V}
    (ht : IsTransversalAt i (centroaffineNormal c₀ i) x) (hi : DifferentiableAt ℝ i x) :
    affineShapeOperator i (centroaffineNormal c₀ i) x = ContinuousLinearMap.id ℝ V := by
  ext v
  rw [affineShapeOperator_apply, fderiv_centroaffineNormal hi, neg_apply, map_neg,
    ht.tangentialProj_fderiv, neg_neg, ContinuousLinearMap.id_apply]

/-- **Centroaffine mean curvature**: `H = 1` when `dim_ℝ V ≥ 1` (`[Nontrivial V]`). -/
theorem affineMeanCurvature_centroaffineNormal [Nontrivial V] {i : V → E} {c₀ : E} {x : V}
    (ht : IsTransversalAt i (centroaffineNormal c₀ i) x) (hi : DifferentiableAt ℝ i x) :
    affineMeanCurvature i (centroaffineNormal c₀ i) x = 1 := by
  have hdim : (Module.finrank ℝ V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := V)).ne'
  rw [affineMeanCurvature_def, affineShapeOperator_centroaffineNormal ht hi,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, inv_mul_cancel₀ hdim]

/-- **Centroaffine Gauss curvature equation**: `R(u, v)w = h(v, w) • u - h(u, w) • v`. -/
theorem affineCurvature_centroaffineNormal {i : V → E} {c₀ : E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i (centroaffineNormal c₀ i) y)
    (hi : ContDiffAt ℝ 3 i x) (u v w : V) :
    affineCurvature i (centroaffineNormal c₀ i) x u v w =
      affineFundamentalForm i (centroaffineNormal c₀ i) x v w • u -
        affineFundamentalForm i (centroaffineNormal c₀ i) x u w • v := by
  rw [affineCurvature_eq_gauss htrans hi (centroaffineNormal_def c₀ i ▸
      contDiffAt_const.sub (hi.of_le (by norm_num))) u v w,
    affineShapeOperator_centroaffineNormal htrans.self_of_nhds (hi.differentiableAt (by norm_num))]
  simp

/-- **Centroaffine cubic form symmetry**: `(∇_u h)_x(v, w) = (∇_v h)_x(u, w)`. -/
theorem covDerivAffineFundamentalForm_centroaffineNormal_comm {i : V → E} {c₀ : E} {x : V}
    (htrans : ∀ᶠ y in 𝓝 x, IsTransversalAt i (centroaffineNormal c₀ i) y)
    (hi : ContDiffAt ℝ 3 i x) (u v w : V) :
    covDerivAffineFundamentalForm i (centroaffineNormal c₀ i) x u v w =
      covDerivAffineFundamentalForm i (centroaffineNormal c₀ i) x v u w :=
  covDerivAffineFundamentalForm_swap_first_second_of_isEquiaffineAt htrans
    (isEquiaffineAt_centroaffineNormal htrans.self_of_nhds (hi.differentiableAt (by norm_num))) hi
    (centroaffineNormal_def c₀ i ▸ contDiffAt_const.sub (hi.of_le (by norm_num))) u v w

/-- **Parallel-normal characterization of improper affine spheres** on a nonempty open convex set
`U ⊆ V`: `(i, ξ)` is an improper affine sphere on `U` if and only if `ξ` is constant on `U`. -/
theorem isImproperAffineSphereOn_iff_exists_const {i ξ : V → E} {U : Set V}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (htrans : ∀ x ∈ U, IsTransversalAt i ξ x) (hξ : ∀ x ∈ U, DifferentiableAt ℝ ξ x) :
    IsImproperAffineSphereOn i ξ U ↔ ∃ n₀ : E, ∀ x ∈ U, ξ x = n₀ := by
  refine ⟨fun himp ↦ ?_, fun ⟨n₀, hn₀⟩ ↦ ?_⟩
  · rcases hU_ne with ⟨x₀, hx₀⟩
    have hf0 : ∀ y ∈ U, fderiv ℝ ξ y = 0 := fun y hy ↦ by
      ext v
      rw [(htrans y hy).fderiv_normal_eq_weingarten v, himp.affineShapeOperator_eq_zero hy,
        (himp.isEquiaffineAt hy).transversalOneForm_eq_zero]; simp
    refine ⟨ξ x₀, fun x hx ↦ hU_conv.is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hξ y hy).differentiableWithinAt) (fun y hy ↦ ?_) hx hx₀⟩
    rw [fderivWithin_of_isOpen hU_open hy, hf0 y hy]
  · rw [isImproperAffineSphereOn_iff]
    intro x hx
    have hf0 : fderiv ℝ ξ x = 0 :=
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) hn₀).fderiv_eq.trans (fderiv_const_apply n₀)
    exact ⟨isEquiaffineAt_iff.mpr ⟨htrans x hx, by ext v; rw [transversalOneForm_apply, hf0]; simp⟩,
      by ext v; rw [affineShapeOperator_apply, hf0]; simp⟩

end ProperAndImproperStructure

/-! ### Monge graph Gauss-Weingarten calculus, tilted normals, and Blaschke scale -/

section MongeGraphCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem hasFDerivAt_mongeGraph {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (mongeGraph f) ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ f x)) x :=
  (hasFDerivAt_id x).prodMk hf.hasFDerivAt

private theorem fderiv_mongeGraph {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (mongeGraph f) x = (ContinuousLinearMap.id ℝ V).prod (fderiv ℝ f x) :=
  (hasFDerivAt_mongeGraph hf).fderiv

private theorem fderiv_fderiv_mongeGraph {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x)
    (v w : V) : fderiv ℝ (fderiv ℝ (mongeGraph f)) x v w = (0, fderiv ℝ (fderiv ℝ f) x v w) := by
  let inrL := ContinuousLinearMap.compL ℝ V ℝ (V × ℝ) (ContinuousLinearMap.inr ℝ V ℝ)
  have hev : fderiv ℝ (mongeGraph f) =ᶠ[𝓝 x]
      fun y ↦ (ContinuousLinearMap.id ℝ V).prod 0 + inrL (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    rw [fderiv_mongeGraph (hy.differentiableAt (by norm_num))]; ext u <;> simp [inrL]
  have hd : HasFDerivAt (fun y ↦ (ContinuousLinearMap.id ℝ V).prod 0 + inrL (fderiv ℝ f y))
      (0 + inrL.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (hasFDerivAt_const ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)) x).fun_add
      (inrL.hasFDerivAt.comp x (hf.hasFDerivAt_fderiv le_rfl))
  rw [(hd.congr_of_eventuallyEq hev).fderiv]; simp [inrL]

private theorem fderiv_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hZ : DifferentiableAt ℝ Z x) (hφd : DifferentiableAt ℝ φ x)
    (v : V) : fderiv ℝ (tiltedGraphNormal f Z φ) x v =
      (fderiv ℝ Z x v,
        fderiv ℝ (fderiv ℝ f) x v (Z x) + fderiv ℝ f x (fderiv ℝ Z x v) + fderiv ℝ φ x v) := by
  have hDfZ := (hf.hasFDerivAt_fderiv le_rfl).clm_apply hZ.hasFDerivAt
  rw [tiltedGraphNormal_def, (hZ.hasFDerivAt.prodMk (hDfZ.fun_add hφd.hasFDerivAt)).fderiv]
  ext
  · rfl
  · simp only [ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]; ring

/-- For `verticalNormal`, the affine shape operator of any Monge graph vanishes identically. -/
@[simp] theorem affineShapeOperator_mongeGraph_verticalNormal (f : V → ℝ) (x : V) :
    affineShapeOperator (mongeGraph f) verticalNormal x = 0 := by
  ext v; rw [affineShapeOperator_apply, verticalNormal_def, fderiv_const_apply (0, 1)]; simp

/-- For `verticalNormal`, the transversal `1`-form of any Monge graph vanishes identically. -/
@[simp] theorem transversalOneForm_mongeGraph_verticalNormal (f : V → ℝ) (x : V) :
    transversalOneForm (mongeGraph f) verticalNormal x = 0 := by
  ext v; rw [transversalOneForm_apply, verticalNormal_def, fderiv_const_apply (0, 1)]; simp

/-- Transversality of `(mongeGraph f, verticalNormal)` at a differentiable point `x` of `f`. -/
theorem isTransversalAt_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) : IsTransversalAt (mongeGraph f) verticalNormal x := by
  rw [isTransversalAt_iff, fderiv_mongeGraph hf]
  refine ⟨fun u v huv ↦ congrArg Prod.fst huv, fun h0 ↦ one_ne_zero (congrArg Prod.snd h0),
    Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun p ↦ ?_)⟩
  · rintro _ ⟨u, rfl⟩ hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hu : u = 0 := (congrArg Prod.fst hc).symm.trans (smul_zero c)
    subst hu; simp
  · refine Submodule.mem_sup.mpr ⟨(p.1, fderiv ℝ f x p.1), ⟨p.1, rfl⟩,
      (p.2 - fderiv ℝ f x p.1) • verticalNormal x,
      Submodule.mem_span_singleton.mpr ⟨p.2 - fderiv ℝ f x p.1, rfl⟩, by ext <;> simp⟩

/-- **Vertical-normal Monge graph equiaffinity** at any differentiable point `x` of `f`. -/
theorem isEquiaffineAt_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) : IsEquiaffineAt (mongeGraph f) verticalNormal x :=
  isEquiaffineAt_iff.mpr ⟨isTransversalAt_mongeGraph_verticalNormal hf,
    transversalOneForm_mongeGraph_verticalNormal f x⟩

/-- Every differentiable Monge graph equipped with `verticalNormal` is an improper affine sphere. -/
theorem isImproperAffineSphereOn_mongeGraph_verticalNormal {f : V → ℝ} {U : Set V}
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    IsImproperAffineSphereOn (mongeGraph f) verticalNormal U :=
  isImproperAffineSphereOn_iff.mpr fun x hx ↦
    ⟨isEquiaffineAt_mongeGraph_verticalNormal (hf x hx),
      affineShapeOperator_mongeGraph_verticalNormal f x⟩

private theorem decomp_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hφ : φ x ≠ 0) (w : V) (c : ℝ) :
    fderiv ℝ (mongeGraph f) x (w - ((φ x)⁻¹ * (c - fderiv ℝ f x w)) • Z x) +
        ((φ x)⁻¹ * (c - fderiv ℝ f x w)) • tiltedGraphNormal f Z φ x = (w, c) := by
  rw [fderiv_mongeGraph hf]
  ext
  · simp
  · simp only [ContinuousLinearMap.prod_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
      tiltedGraphNormal_apply, smul_eq_mul, map_sub, map_smul]
    have hmul : (φ x)⁻¹ * (c - fderiv ℝ f x w) * φ x = c - fderiv ℝ f x w := by
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
    linarith

/-- **Tilted-scaled graph normal transversality**: `(mongeGraph f, tiltedGraphNormal f Z φ)` is
transversal at `x` whenever `f` is differentiable at `x` and `φ x ≠ 0`. -/
theorem isTransversalAt_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hφ : φ x ≠ 0) :
    IsTransversalAt (mongeGraph f) (tiltedGraphNormal f Z φ) x := by
  refine isTransversalAt_iff.mpr ⟨?_, fun h0 ↦ ?_,
    Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun p ↦ ?_)⟩
  · rw [fderiv_mongeGraph hf]; exact fun u v huv ↦ congrArg Prod.fst huv
  · have hZ : Z x = 0 := congrArg Prod.fst h0
    have h2 : fderiv ℝ f x (Z x) + φ x = 0 := congrArg Prod.snd h0
    rw [hZ, map_zero, zero_add] at h2; exact hφ h2
  · rw [fderiv_mongeGraph hf]
    rintro _ ⟨u, rfl⟩ hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hu : u = c • Z x := (congrArg Prod.fst hc).symm
    have h2 : c * (fderiv ℝ f x (Z x) + φ x) = fderiv ℝ f x u := congrArg Prod.snd hc
    rw [hu, map_smul, smul_eq_mul] at h2
    have hc0 : c = 0 := (mul_eq_zero.mp (by linarith : c * φ x = 0)).resolve_right hφ
    rw [hu, hc0, zero_smul]; simp
  · let s : ℝ := (φ x)⁻¹ * (p.2 - fderiv ℝ f x p.1)
    exact Submodule.mem_sup.mpr ⟨fderiv ℝ (mongeGraph f) x (p.1 - s • Z x), ⟨p.1 - s • Z x, rfl⟩,
      s • tiltedGraphNormal f Z φ x, Submodule.mem_span_singleton.mpr ⟨s, rfl⟩,
      decomp_mongeGraph_tiltedGraphNormal hf hφ p.1 p.2⟩

variable [FiniteDimensional ℝ V]

/-- **Vertical-normal tangential projection**: `τ(w, c) = w`. -/
theorem tangentialProj_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (w : V) (c : ℝ) :
    tangentialProj (mongeGraph f) verticalNormal x (w, c) = w :=
  (isTransversalAt_mongeGraph_verticalNormal hf).tangentialProj_eq_of_decomp
    (c := c - fderiv ℝ f x w) (by rw [fderiv_mongeGraph hf]; ext <;> simp)

/-- **Vertical-normal conormal `1`-form**: `ν(w, c) = c - Df(x) w`. -/
theorem conormalForm_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (w : V) (c : ℝ) :
    conormalForm (mongeGraph f) verticalNormal x (w, c) = c - fderiv ℝ f x w :=
  (isTransversalAt_mongeGraph_verticalNormal hf).conormalForm_eq_of_decomp
    (v := w) (by rw [fderiv_mongeGraph hf]; ext <;> simp)

/-- **Vertical-normal induced connection**: `Γ = 0` at any `C²` point of `f`. -/
theorem affineConnectionForm_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) : affineConnectionForm (mongeGraph f) verticalNormal x = 0 := by
  ext v w
  rw [affineConnectionForm_apply, fderiv_fderiv_mongeGraph hf,
    tangentialProj_mongeGraph_verticalNormal (hf.differentiableAt (by norm_num)),
    zero_apply, zero_apply]

/-- **Vertical-normal affine fundamental form**: `h = D(Df)(x)` at any `C²` point of `f`. -/
theorem affineFundamentalForm_mongeGraph_verticalNormal {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) :
    affineFundamentalForm (mongeGraph f) verticalNormal x = fderiv ℝ (fderiv ℝ f) x := by
  ext v w
  rw [affineFundamentalForm_apply, fderiv_fderiv_mongeGraph hf,
    conormalForm_mongeGraph_verticalNormal (hf.differentiableAt (by norm_num)), map_zero, sub_zero]

/-- **Tilted-scaled graph conormal `1`-form**: `ν(w, c) = (φ x)⁻¹ * (c - Df(x) w)`. -/
theorem conormalForm_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hφ : φ x ≠ 0) (w : V) (c : ℝ) :
    conormalForm (mongeGraph f) (tiltedGraphNormal f Z φ) x (w, c) =
      (φ x)⁻¹ * (c - fderiv ℝ f x w) :=
  (isTransversalAt_mongeGraph_tiltedGraphNormal hf hφ).conormalForm_eq_of_decomp
    (decomp_mongeGraph_tiltedGraphNormal hf hφ w c)

/-- **Tilted-scaled graph tangential projection**:
`τ(w, c) = w - ((φ x)⁻¹ * (c - Df(x) w)) • Z x`. -/
theorem tangentialProj_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hφ : φ x ≠ 0) (w : V) (c : ℝ) :
    tangentialProj (mongeGraph f) (tiltedGraphNormal f Z φ) x (w, c) =
      w - ((φ x)⁻¹ * (c - fderiv ℝ f x w)) • Z x :=
  (isTransversalAt_mongeGraph_tiltedGraphNormal hf hφ).tangentialProj_eq_of_decomp
    (decomp_mongeGraph_tiltedGraphNormal hf hφ w c)

/-- **Tilted-scaled graph affine fundamental form**: `h(x) = (φ x)⁻¹ • D(Df)(x)`. -/
theorem affineFundamentalForm_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ}
    {x : V} (hf : ContDiffAt ℝ 2 f x) (hφ : φ x ≠ 0) :
    affineFundamentalForm (mongeGraph f) (tiltedGraphNormal f Z φ) x =
      (φ x)⁻¹ • fderiv ℝ (fderiv ℝ f) x := by
  ext v w
  rw [affineFundamentalForm_apply, fderiv_fderiv_mongeGraph hf,
    conormalForm_mongeGraph_tiltedGraphNormal (hf.differentiableAt (by norm_num)) hφ]; simp

/-- **Tilted-scaled graph induced connection**: `Γ(x)(v, w) = -h(x)(v, w) • Z x`. -/
theorem affineConnectionForm_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ}
    {x : V} (hf : ContDiffAt ℝ 2 f x) (hφ : φ x ≠ 0) (v w : V) :
    affineConnectionForm (mongeGraph f) (tiltedGraphNormal f Z φ) x v w =
      -affineFundamentalForm (mongeGraph f) (tiltedGraphNormal f Z φ) x v w • Z x := by
  rw [affineConnectionForm_apply, fderiv_fderiv_mongeGraph hf,
    tangentialProj_mongeGraph_tiltedGraphNormal (hf.differentiableAt (by norm_num)) hφ,
    affineFundamentalForm_mongeGraph_tiltedGraphNormal hf hφ]; simp [neg_smul]

/-- **Tilted-scaled graph transversal `1`-form**:
`θ(x) v = (φ x)⁻¹ * (D(Df)(x) v (Z x) + Dφ(x) v)`. -/
theorem transversalOneForm_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ}
    {x : V} (hf : ContDiffAt ℝ 3 f x) (hZ : DifferentiableAt ℝ Z x)
    (hφd : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) (v : V) :
    transversalOneForm (mongeGraph f) (tiltedGraphNormal f Z φ) x v =
      (φ x)⁻¹ * (fderiv ℝ (fderiv ℝ f) x v (Z x) + fderiv ℝ φ x v) := by
  rw [transversalOneForm_apply, fderiv_tiltedGraphNormal (hf.of_le (by norm_num)) hZ hφd v,
    conormalForm_mongeGraph_tiltedGraphNormal (hf.differentiableAt (by norm_num)) hφ]; ring

/-- **Tilted-scaled graph affine shape operator**: `S(x) v = -DZ(x) v + θ(x) v • Z x`. -/
theorem affineShapeOperator_mongeGraph_tiltedGraphNormal {f : V → ℝ} {Z : V → V} {φ : V → ℝ}
    {x : V} (hf : ContDiffAt ℝ 3 f x) (hZ : DifferentiableAt ℝ Z x)
    (hφd : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) (v : V) :
    affineShapeOperator (mongeGraph f) (tiltedGraphNormal f Z φ) x v =
      -fderiv ℝ Z x v + transversalOneForm (mongeGraph f) (tiltedGraphNormal f Z φ) x v • Z x := by
  rw [affineShapeOperator_apply, fderiv_tiltedGraphNormal (hf.of_le (by norm_num)) hZ hφd v,
    tangentialProj_mongeGraph_tiltedGraphNormal (hf.differentiableAt (by norm_num)) hφ,
    transversalOneForm_mongeGraph_tiltedGraphNormal hf hZ hφd hφ v]
  have hsub : fderiv ℝ (fderiv ℝ f) x v (Z x) + fderiv ℝ f x (fderiv ℝ Z x v) + fderiv ℝ φ x v -
      fderiv ℝ f x (fderiv ℝ Z x v) = fderiv ℝ (fderiv ℝ f) x v (Z x) + fderiv ℝ φ x v := by ring
  rw [hsub, neg_sub, sub_eq_add_neg, add_comm]

/-- **Equiaffine criterion for a tilted-scaled graph normal**: `θ(x) = 0` holds if and only if
`D(Df)(x) (Z x) v = -Dφ(x) v` for all `v : V`. -/
theorem transversalOneForm_mongeGraph_tiltedGraphNormal_eq_zero_iff {f : V → ℝ} {Z : V → V}
    {φ : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) (hZ : DifferentiableAt ℝ Z x)
    (hφd : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) :
    transversalOneForm (mongeGraph f) (tiltedGraphNormal f Z φ) x = 0 ↔
      ∀ v : V, fderiv ℝ (fderiv ℝ f) x (Z x) v = -fderiv ℝ φ x v := by
  have hsymm := (hf.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [transversalOneForm_mongeGraph_tiltedGraphNormal hf hZ hφd hφ v, zero_apply, mul_eq_zero,
    inv_eq_zero]
  exact ⟨fun h ↦ by linarith [h.resolve_left hφ, hsymm.eq (Z x) v],
    fun h ↦ Or.inr (by linarith [hsymm.eq (Z x) v])⟩

/-- Equiaffinity characterization for `(mongeGraph f, tiltedGraphNormal f Z φ)` at `x`. -/
theorem isEquiaffineAt_mongeGraph_tiltedGraphNormal_iff {f : V → ℝ} {Z : V → V}
    {φ : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) (hZ : DifferentiableAt ℝ Z x)
    (hφd : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0) :
    IsEquiaffineAt (mongeGraph f) (tiltedGraphNormal f Z φ) x ↔
      ∀ v : V, fderiv ℝ (fderiv ℝ f) x (Z x) v = -fderiv ℝ φ x v := by
  rw [isEquiaffineAt_iff,
    and_iff_right (isTransversalAt_mongeGraph_tiltedGraphNormal
      (hf.differentiableAt (by norm_num)) hφ),
    transversalOneForm_mongeGraph_tiltedGraphNormal_eq_zero_iff hf hZ hφd hφ]

/-- When `transversalOneForm (mongeGraph f) (tiltedGraphNormal f Z φ) x = 0`, the affine shape
operator reduces to `-fderiv ℝ Z x`. -/
theorem affineShapeOperator_mongeGraph_tiltedGraphNormal_of_eq_zero {f : V → ℝ} {Z : V → V}
    {φ : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) (hZ : DifferentiableAt ℝ Z x)
    (hφd : DifferentiableAt ℝ φ x) (hφ : φ x ≠ 0)
    (hθ : transversalOneForm (mongeGraph f) (tiltedGraphNormal f Z φ) x = 0) :
    affineShapeOperator (mongeGraph f) (tiltedGraphNormal f Z φ) x = -fderiv ℝ Z x := by
  ext v
  rw [affineShapeOperator_mongeGraph_tiltedGraphNormal hf hZ hφd hφ v, hθ,
    zero_apply, zero_smul, add_zero, neg_apply]

end MongeGraphCalculus

section BlaschkeVolumeMatching

/-- **Determinant of a continuous bilinear form** `B` with respect to an `ℝ`-basis `b` of `V`:
`det_b B = det (B (b p) (b q))`. -/
def bilinFormDet {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) : ℝ := by
  classical exact Matrix.det (Matrix.of fun p q : ι ↦ B (b p) (b q))

/-- Definitional equality for `bilinFormDet`. -/
theorem bilinFormDet_def {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    bilinFormDet b B = Matrix.det (Matrix.of fun p q : ι ↦ B (b p) (b q)) := by
  dsimp only [bilinFormDet]; congr

/-- Scaling `B` by `c` scales `bilinFormDet b B` by `c ^ dim_ℝ V`. -/
@[simp] theorem bilinFormDet_smul {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis ι ℝ V) (c : ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    bilinFormDet b (c • B) = c ^ Module.finrank ℝ V * bilinFormDet b B := by
  classical
  rw [bilinFormDet_def, bilinFormDet_def, Module.finrank_eq_card_basis b]
  have hmat : (Matrix.of fun p q : ι ↦ (c • B) (b p) (b q)) =
      c • Matrix.of fun p q : ι ↦ B (b p) (b q) := by ext p q; rfl
  rw [hmat, Matrix.det_smul]

/-- **Blaschke volume-matching scale identity**: for `0 < φ x` and nondegenerate Hessian
`bilinFormDet b (fderiv ℝ (fderiv ℝ f) x) ≠ 0`, `(φ x)² = |det_b h(x)|` holds if and only if
`φ x = |det_b D(Df)(x)|^{1 / (dim_ℝ V + 2)}`. -/
theorem blaschke_volume_matching_iff {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) {f : V → ℝ} {Z : V → V} {φ : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hdet : bilinFormDet b (fderiv ℝ (fderiv ℝ f) x) ≠ 0)
    (hφ : 0 < φ x) :
    (φ x) ^ 2 =
        |bilinFormDet b (affineFundamentalForm (mongeGraph f) (tiltedGraphNormal f Z φ) x)| ↔
      φ x = |bilinFormDet b (fderiv ℝ (fderiv ℝ f) x)| ^
        ((1 : ℝ) / ((Module.finrank ℝ V : ℝ) + 2)) := by
  set n := Module.finrank ℝ V
  set D := |bilinFormDet b (fderiv ℝ (fderiv ℝ f) x)|
  have hD : 0 < D := abs_pos.mpr hdet
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [affineFundamentalForm_mongeGraph_tiltedGraphNormal hf hφ.ne', bilinFormDet_smul, abs_mul,
    inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hφ n)), inv_mul_eq_div,
    eq_div_iff (pow_pos hφ n).ne', ← pow_add, add_comm 2 n,
    ← Real.log_injOn_pos.eq_iff (pow_pos hφ (n + 2)) hD,
    ← Real.log_injOn_pos.eq_iff hφ (Real.rpow_pos_of_pos hD _),
    Real.log_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_rpow hD, one_div,
    eq_inv_mul_iff_mul_eq₀ hn2]

/-- **Unimodular real Monge-Ampère specialization** for the vertical graph normal
`verticalNormal = tiltedGraphNormal f 0 (fun _ ↦ 1)`: Blaschke volume matching holds at `x` if and
only if `|det_b D(Df)(x)| = 1`. -/
theorem blaschke_volume_matching_verticalNormal_iff {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis ι ℝ V) {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    (1 : ℝ) ^ 2 = |bilinFormDet b (affineFundamentalForm (mongeGraph f) verticalNormal x)| ↔
      |bilinFormDet b (fderiv ℝ (fderiv ℝ f) x)| = 1 := by
  rw [affineFundamentalForm_mongeGraph_verticalNormal hf, one_pow, eq_comm]

end BlaschkeVolumeMatching

/-! ### Explicit quadric improper and proper affine sphere witnesses -/

section QuadricWitnesses

/-- **Elliptic paraboloid** `f_+(x₀, x₁) = (x₀² + x₁²) / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def ellipticParaboloidFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 + x 1 ^ 2) / 2

/-- Definitional equality for `ellipticParaboloidFn`. -/
theorem ellipticParaboloidFn_def :
    ellipticParaboloidFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + x 1 ^ 2) / 2 := (rfl)

/-- Pointwise evaluation of `ellipticParaboloidFn`. -/
@[simp, grind =] theorem ellipticParaboloidFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticParaboloidFn x = (x 0 ^ 2 + x 1 ^ 2) / 2 := (rfl)

/-- **Hyperbolic paraboloid** `f_-(x₀, x₁) = (x₀² - x₁²) / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def hyperbolicParaboloidFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 - x 1 ^ 2) / 2

/-- Definitional equality for `hyperbolicParaboloidFn`. -/
theorem hyperbolicParaboloidFn_def :
    hyperbolicParaboloidFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 - x 1 ^ 2) / 2 := (rfl)

/-- Pointwise evaluation of `hyperbolicParaboloidFn`. -/
@[simp, grind =] theorem hyperbolicParaboloidFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicParaboloidFn x = (x 0 ^ 2 - x 1 ^ 2) / 2 := (rfl)

private def proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0

private def proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1

private theorem hasFDerivAt_proj_sq (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt (fun y ↦ P y ^ 2) ((2 * P x) • P) x := by
  have h := P.hasFDerivAt (x := x).pow 2
  rwa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h

private theorem contDiff_ellipticParaboloidFn : ContDiff ℝ ⊤ ellipticParaboloidFn :=
  ((proj0.contDiff.pow 2).add (proj1.contDiff.pow 2)).div_const 2

private theorem contDiff_hyperbolicParaboloidFn : ContDiff ℝ ⊤ hyperbolicParaboloidFn :=
  ((proj0.contDiff.pow 2).sub (proj1.contDiff.pow 2)).div_const 2

private theorem fderiv_ellipticParaboloidFn :
    fderiv ℝ ellipticParaboloidFn = ⇑(proj0.smulRight proj0 + proj1.smulRight proj1) := by
  funext x
  have heq : ellipticParaboloidFn = fun y ↦ (2 : ℝ)⁻¹ * (proj0 y ^ 2 + proj1 y ^ 2) := by
    funext y; simp [ellipticParaboloidFn, proj0, proj1, div_eq_inv_mul]
  have hd := ((hasFDerivAt_proj_sq proj0 x).fun_add (hasFDerivAt_proj_sq proj1 x)).const_mul 2⁻¹
  rw [heq, hd.fderiv]; ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, proj0, proj1,
    PiLp.proj_apply, smul_eq_mul]
  ring

private theorem fderiv_hyperbolicParaboloidFn :
    fderiv ℝ hyperbolicParaboloidFn = ⇑(proj0.smulRight proj0 - proj1.smulRight proj1) := by
  funext x
  have heq : hyperbolicParaboloidFn = fun y ↦ (2 : ℝ)⁻¹ * (proj0 y ^ 2 - proj1 y ^ 2) := by
    funext y; simp [hyperbolicParaboloidFn, proj0, proj1, div_eq_inv_mul]
  have hd := ((hasFDerivAt_proj_sq proj0 x).fun_sub (hasFDerivAt_proj_sq proj1 x)).const_mul 2⁻¹
  rw [heq, hd.fderiv]; ext v
  simp only [smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, proj0, proj1,
    PiLp.proj_apply, smul_eq_mul]
  ring

/-- The elliptic paraboloid Monge graph with `verticalNormal` is a global improper affine sphere. -/
theorem isImproperAffineSphereOn_ellipticParaboloid :
    IsImproperAffineSphereOn (mongeGraph ellipticParaboloidFn) verticalNormal Set.univ :=
  isImproperAffineSphereOn_mongeGraph_verticalNormal fun _ _ ↦
    contDiff_ellipticParaboloidFn.contDiffAt.differentiableAt (by simp)

/-- The hyperbolic paraboloid Monge graph with `verticalNormal` is an improper affine sphere. -/
theorem isImproperAffineSphereOn_hyperbolicParaboloid :
    IsImproperAffineSphereOn (mongeGraph hyperbolicParaboloidFn) verticalNormal Set.univ :=
  isImproperAffineSphereOn_mongeGraph_verticalNormal fun _ _ ↦
    contDiff_hyperbolicParaboloidFn.contDiffAt.differentiableAt (by simp)

/-- In the standard basis of `ℝ²`, the Hessian determinant of `ellipticParaboloidFn` is `+1`. -/
theorem bilinFormDet_hessian_ellipticParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    bilinFormDet (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fderiv ℝ ellipticParaboloidFn) x) = 1 := by
  rw [bilinFormDet_def, fderiv_ellipticParaboloidFn, ContinuousLinearMap.fderiv,
    Matrix.det_fin_two]; simp [proj0, proj1]

/-- In the standard basis of `ℝ²`, the Hessian determinant of `hyperbolicParaboloidFn` is `-1`. -/
theorem bilinFormDet_hessian_hyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    bilinFormDet (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fderiv ℝ hyperbolicParaboloidFn) x) = -1 := by
  rw [bilinFormDet_def, fderiv_hyperbolicParaboloidFn, ContinuousLinearMap.fderiv,
    Matrix.det_fin_two]; simp [proj0, proj1]

/-- The elliptic paraboloid with `verticalNormal` satisfies Blaschke volume matching everywhere. -/
theorem blaschke_volume_matching_ellipticParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) ^ 2 = |bilinFormDet (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (affineFundamentalForm (mongeGraph ellipticParaboloidFn) verticalNormal x)| := by
  rw [blaschke_volume_matching_verticalNormal_iff _
    (contDiff_ellipticParaboloidFn.contDiffAt.of_le (by simp)),
    bilinFormDet_hessian_ellipticParaboloid, abs_one]

/-- The hyperbolic paraboloid with `verticalNormal` satisfies Blaschke volume matching. -/
theorem blaschke_volume_matching_hyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) ^ 2 = |bilinFormDet (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (affineFundamentalForm (mongeGraph hyperbolicParaboloidFn) verticalNormal x)| := by
  rw [blaschke_volume_matching_verticalNormal_iff _
    (contDiff_hyperbolicParaboloidFn.contDiffAt.of_le (by simp)),
    bilinFormDet_hessian_hyperbolicParaboloid, abs_neg, abs_one]

/-- Vanishing affine mean curvature of the elliptic paraboloid improper affine sphere. -/
theorem affineMeanCurvature_ellipticParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    affineMeanCurvature (mongeGraph ellipticParaboloidFn) verticalNormal x = 0 :=
  isImproperAffineSphereOn_ellipticParaboloid.affineMeanCurvature_eq_zero (Set.mem_univ x)

/-- Vanishing affine mean curvature of the hyperbolic paraboloid improper affine sphere. -/
theorem affineMeanCurvature_hyperbolicParaboloid (x : EuclideanSpace ℝ (Fin 2)) :
    affineMeanCurvature (mongeGraph hyperbolicParaboloidFn) verticalNormal x = 0 :=
  isImproperAffineSphereOn_hyperbolicParaboloid.affineMeanCurvature_eq_zero (Set.mem_univ x)

/-- **Upper hyperboloid sheet** `x ↦ !₂[x 0, x 1, √(1 + x 0 ^ 2 + x 1 ^ 2)]` in `ℝ³`. -/
def upperHyperboloidSheet (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)]

/-- Definitional equality for `upperHyperboloidSheet`. -/
theorem upperHyperboloidSheet_def : upperHyperboloidSheet =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[x 0, x 1, Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)] := (rfl)

/-- Zeroth coordinate of `upperHyperboloidSheet x`. -/
@[simp] theorem upperHyperboloidSheet_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    upperHyperboloidSheet x 0 = x 0 := (rfl)

/-- First coordinate of `upperHyperboloidSheet x`. -/
@[simp] theorem upperHyperboloidSheet_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    upperHyperboloidSheet x 1 = x 1 := (rfl)

/-- Second coordinate of `upperHyperboloidSheet x`. -/
@[simp] theorem upperHyperboloidSheet_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    upperHyperboloidSheet x 2 = Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2) := (rfl)

private theorem hasFDerivAt_upperHyperboloidSheet (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt upperHyperboloidSheet
      (proj0.smulRight (PiLp.single 2 (0 : Fin 3) 1) +
        proj1.smulRight (PiLp.single 2 (1 : Fin 3) 1) +
        ((1 / (2 * Real.sqrt (1 + proj0 x ^ 2 + proj1 x ^ 2))) •
          ((2 * proj0 x) • proj0 + (2 * proj1 x) • proj1)).smulRight
            (PiLp.single 2 (2 : Fin 3) 1)) x := by
  have heq : upperHyperboloidSheet = fun y : EuclideanSpace ℝ (Fin 2) ↦
      proj0 y • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        proj1 y • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        Real.sqrt (1 + (proj0 y ^ 2 + proj1 y ^ 2)) • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
    funext y; ext k; fin_cases k <;> simp [upperHyperboloidSheet, proj0, proj1, add_assoc]
  have hpos : (0 : ℝ) < 1 + (proj0 x ^ 2 + proj1 x ^ 2) := by positivity
  have hq := (hasFDerivAt_const (1 : ℝ) x).fun_add
    ((hasFDerivAt_proj_sq proj0 x).fun_add (hasFDerivAt_proj_sq proj1 x))
  rw [zero_add] at hq
  have hsq : HasFDerivAt (fun y ↦ Real.sqrt (1 + (proj0 y ^ 2 + proj1 y ^ 2)))
      ((1 / (2 * Real.sqrt (1 + proj0 x ^ 2 + proj1 x ^ 2))) •
        ((2 * proj0 x) • proj0 + (2 * proj1 x) • proj1)) x := by
    simpa [add_assoc] using hq.sqrt hpos.ne'
  rw [heq]
  exact ((proj0.hasFDerivAt.smul_const _).fun_add (proj1.hasFDerivAt.smul_const _)).fun_add
    (hsq.smul_const _)

private theorem isTransversalAt_upperHyperboloidSheet (x : EuclideanSpace ℝ (Fin 2)) :
    IsTransversalAt upperHyperboloidSheet (centroaffineNormal 0 upperHyperboloidSheet) x := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp [finrank_euclideanSpace]
  rw [isTransversalAt_iff_of_finrank_eq_add_one hdim,
    (hasFDerivAt_upperHyperboloidSheet x).fderiv]
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · ext k; fin_cases k
    · simpa [proj0, proj1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) huv
    · simpa [proj0, proj1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) huv
  · rintro ⟨v, hv⟩
    have hv0 : v 0 = -x 0 := by
      simpa [proj0, proj1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hv
    have hv1 : v 1 = -x 1 := by
      simpa [proj0, proj1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hv
    set r := Real.sqrt (1 + x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hv2_eq : 1 / (2 * r) * (2 * x 0 * -x 0 + 2 * x 1 * -x 1) = -r := by
      have hv2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hv
      simpa [proj0, proj1, hv0, hv1, r, mul_add] using hv2
    have hmul := congrArg (fun t ↦ r * t) hv2_eq
    have hsimp : r * (1 / (2 * r) * (2 * x 0 * -x 0 + 2 * x 1 * -x 1)) =
        -(x 0 ^ 2 + x 1 ^ 2) := by field_simp [hr_pos.ne']; ring
    rw [hsimp] at hmul; nlinarith [hmul, hr_sq]

/-- The centroaffine upper hyperboloid sheet is a proper affine sphere (`c₀ = 0`, `lam = 1`). -/
theorem isProperAffineSphereOn_upperHyperboloidSheet : IsProperAffineSphereOn upperHyperboloidSheet
    (centroaffineNormal 0 upperHyperboloidSheet) Set.univ 0 1 :=
  isProperAffineSphereOn_centroaffineNormal_iff.mpr fun x _ ↦
    isTransversalAt_upperHyperboloidSheet x

/-- The centroaffine upper hyperboloid sheet has identity affine shape operator everywhere. -/
theorem affineShapeOperator_upperHyperboloidSheet (x : EuclideanSpace ℝ (Fin 2)) :
    affineShapeOperator upperHyperboloidSheet (centroaffineNormal 0 upperHyperboloidSheet) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  affineShapeOperator_centroaffineNormal (isTransversalAt_upperHyperboloidSheet x)
    (hasFDerivAt_upperHyperboloidSheet x).differentiableAt

/-- The centroaffine upper hyperboloid sheet has unit affine mean curvature `H = 1` everywhere. -/
theorem affineMeanCurvature_upperHyperboloidSheet (x : EuclideanSpace ℝ (Fin 2)) :
    affineMeanCurvature upperHyperboloidSheet (centroaffineNormal 0 upperHyperboloidSheet) x = 1 :=
  affineMeanCurvature_centroaffineNormal (isTransversalAt_upperHyperboloidSheet x)
    (hasFDerivAt_upperHyperboloidSheet x).differentiableAt

/-- The centroaffine upper hyperboloid sheet is not an improper affine sphere on `Set.univ`. -/
theorem not_isImproperAffineSphereOn_upperHyperboloidSheet :
    ¬ IsImproperAffineSphereOn upperHyperboloidSheet
      (centroaffineNormal 0 upperHyperboloidSheet) Set.univ := fun himp ↦
  one_ne_zero ((affineMeanCurvature_upperHyperboloidSheet 0).symm.trans
    (himp.affineMeanCurvature_eq_zero (Set.mem_univ 0)))

/-- **Positive improper affine sphere witness** on `ℝ² → ℝ² × ℝ`. -/
theorem exists_isImproperAffineSphereOn_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsImproperAffineSphereOn i ξ Set.univ :=
  ⟨mongeGraph ellipticParaboloidFn, verticalNormal, isImproperAffineSphereOn_ellipticParaboloid⟩

/-- **Negative improper affine sphere witness** on `ℝ² → ℝ³` (given by a proper affine sphere). -/
theorem exists_not_isImproperAffineSphereOn_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsProperAffineSphereOn i ξ Set.univ 0 1 ∧ ¬ IsImproperAffineSphereOn i ξ Set.univ :=
  ⟨_, _, isProperAffineSphereOn_upperHyperboloidSheet,
    not_isImproperAffineSphereOn_upperHyperboloidSheet⟩

/-- **Positive proper affine sphere witness** on `ℝ² → ℝ³`. -/
theorem exists_isProperAffineSphereOn_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsProperAffineSphereOn i ξ Set.univ 0 1 :=
  ⟨_, _, isProperAffineSphereOn_upperHyperboloidSheet⟩

/-- **Negative proper affine sphere witness** on `ℝ² → ℝ² × ℝ`: the elliptic paraboloid improper
affine sphere is not a proper affine sphere for any center `c₀` and curvature `lam`. -/
theorem exists_not_isProperAffineSphereOn_euclidean :
    ∃ i ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsImproperAffineSphereOn i ξ Set.univ ∧
        ∀ c₀ lam, ¬ IsProperAffineSphereOn i ξ Set.univ c₀ lam := by
  refine ⟨mongeGraph ellipticParaboloidFn, verticalNormal,
    isImproperAffineSphereOn_ellipticParaboloid, fun c₀ lam hsphere ↦ hsphere.lam_ne_zero ?_⟩
  have hdiff : DifferentiableAt ℝ (mongeGraph ellipticParaboloidFn) 0 :=
    (hasFDerivAt_mongeGraph
      (contDiff_ellipticParaboloidFn.contDiffAt.differentiableAt (by simp))).differentiableAt
  exact (hsphere.affineMeanCurvature_eq isOpen_univ (Set.mem_univ 0) hdiff).symm.trans
    (affineMeanCurvature_ellipticParaboloid 0)

end QuadricWitnesses

end TauCeti
