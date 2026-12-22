module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.MeanCurvatureBernstein.TranslationSurface
public import PaperLib.Geometry.MinimalSurface.Basic

/-!
# Minimal Graphs over Planar Domains and Extrinsic Bridges

Planar partial derivatives, the quasilinear minimal surface PDE operator `minimalGraphOp`, and the
minimal graph predicate `IsMinimalGraphOn` for height functions `u : ℝ² → ℝ` over open planar
domains `Ω ⊆ ℝ²`. Reuses `TauCeti.graphImmersion`, `TauCeti.graphAreaElement`,
`TauCeti.graphUpwardNormal`, `TauCeti.graphMetricMatrix`, `TauCeti.graphMeanCurvature`,
`TauCeti.graphGaussCurvature2D`, `TauCeti.IsAffineGraphFunOn`, `TauCeti.scherkSquare`, and
`TauCeti.scherkSurfaceFun` directly without duplicating graph geometry carriers.

Establishes extrinsic bridges linking `minimalGraphOp` and `IsMinimalGraphOn` to both
`ParametricSurface` (`paramTangent`, `normalCross`, `unitNormal`, `firstFundForm`,
`secondFundFormMat`, `gaussCurvature`, `meanCurvature`) and `TauCeti` (`graphMeanCurvature`,
`graphGaussCurvature2D`, `IsMinimalAt`), together with affine, Scherk, and paraboloid non-vacuity
witnesses.

## Main declarations

- `graphImage`: geometric graph `TauCeti.graphImmersion u '' Ω ⊆ ℝ³` with projection/height
  characterizations (`mem_graphImage_iff`, `mem_graphImage_iff_proj`, `graphImage_mono`).
- `partialX`, `partialY`, `partialXX`, `partialXY`, `partialYY`, `graphGradSq`: planar partial
  derivatives and squared gradient norm, bridged to `∇ u` and `TauCeti.graphAreaElement`, with
  Schwarz symmetry (`partialX_partialY_eq_partialXY`), second Fréchet derivative bridges, local
  congruence (`*_congr_nhds`, `partials_eq_of_eqOn_open`), regularity, algebraic laws, 1D slice
  derivatives (`partialX_eq_of_hasDerivAt`, `partialY_eq_of_hasDerivAt`), and separable derivatives.
- `minimalGraphOp`, `IsMinimalGraphOn`, `normalGraphCurvatureSq`: minimal surface PDE operator,
  `C²` minimal graph predicate on open domains, and Hessian Frobenius norm squared.
- Extrinsic bridges to `ParametricSurface` and `TauCeti`: `paramTangent`, `normalCross`,
  `unitNormal`, `firstFundForm`, `secondFundFormMat`, `gaussCurvature`, `graphMeanCurvature`,
  `meanCurvature`, and `IsMinimalAt` equivalences.
- Examples & separating witnesses: affine graphs (`isMinimalGraphOn_affine`,
  `isMinimalGraphOn_of_isAffineGraphFunOn`), Scherk's minimal surface
  (`isMinimalGraphOn_scherkSurfaceFun`, `isMinimalGraphOn_neg_scherkSurfaceFun`,
  `scherkSurfaceFun_curved_at_zero`), and the non-minimal paraboloid
  (`minimalGraphOp_paraboloid`, `four_le_minimalGraphOp_paraboloid`,
  `not_isMinimalGraphOn_paraboloid_of_nonempty`, `not_isMinimalGraphOn_paraboloid`).

## References

* Antonio Bueno, Rafael López, *Horo-shrinkers in the hyperbolic space*, arXiv:2402.05527 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Gradient Matrix RealInnerProductSpace Topology

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Geometric graph image in `ℝ³` -/

/-- Geometric graph `{(x₀, x₁, u(x₀, x₁)) : x ∈ Ω} ⊆ ℝ³` of `u : ℝ² → ℝ` over `Ω ⊆ ℝ²`. -/
noncomputable def graphImage (u : ℝ² → ℝ) (Ω : Set ℝ²) : Set ℝ³ :=
  TauCeti.graphImmersion u '' Ω

/-- Unfolding identity for `MinimalSurface.graphImage`. -/
theorem graphImage_def (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    graphImage u Ω = TauCeti.graphImmersion u '' Ω := by rfl

/-- Membership characterization for `MinimalSurface.graphImage`. -/
@[simp, grind =] theorem mem_graphImage_iff {u : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ³} :
    p ∈ graphImage u Ω ↔ ∃ x ∈ Ω, TauCeti.graphImmersion u x = p := by rfl

/-- Every point `x ∈ Ω` maps into `graphImage u Ω` under `TauCeti.graphImmersion u`. -/
theorem graphImmersion_mem_graphImage {u : ℝ² → ℝ} {Ω : Set ℝ²} {x : ℝ²} (hx : x ∈ Ω) :
    TauCeti.graphImmersion u x ∈ graphImage u Ω := ⟨x, hx, rfl⟩

/-- The horizontal projection of any point in `graphImage u Ω` lies in `Ω`. -/
theorem horizontalProj_mem_of_mem_graphImage {u : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ³}
    (hp : p ∈ graphImage u Ω) : horizontalProj p ∈ Ω := by
  rcases mem_graphImage_iff.mp hp with ⟨x, hx, rfl⟩
  simpa only [horizontalProj_graphImmersion] using hx

/-- The vertical height of any point `p ∈ graphImage u Ω` equals `u (horizontalProj p)`. -/
theorem heightCoord_eq_of_mem_graphImage {u : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ³}
    (hp : p ∈ graphImage u Ω) : heightCoord p = u (horizontalProj p) := by
  rcases mem_graphImage_iff.mp hp with ⟨x, _, rfl⟩
  rw [horizontalProj_graphImmersion, heightCoord_graphImmersion]

/-- Coordinate characterization of membership in `graphImage u Ω`. -/
theorem mem_graphImage_iff_proj {u : ℝ² → ℝ} {Ω : Set ℝ²} {p : ℝ³} :
    p ∈ graphImage u Ω ↔ horizontalProj p ∈ Ω ∧ heightCoord p = u (horizontalProj p) :=
  ⟨fun hp ↦ ⟨horizontalProj_mem_of_mem_graphImage hp, heightCoord_eq_of_mem_graphImage hp⟩,
    fun ⟨hx, hz⟩ ↦ ⟨horizontalProj p, hx, eq_iff_horizontalProj_and_heightCoord.mpr
      ⟨horizontalProj_graphImmersion u _, by rw [heightCoord_graphImmersion, hz]⟩⟩⟩

/-- Monotonicity of `graphImage u` with respect to domain inclusion. -/
theorem graphImage_mono {u : ℝ² → ℝ} {Ω₁ Ω₂ : Set ℝ²} (h : Ω₁ ⊆ Ω₂) :
    graphImage u Ω₁ ⊆ graphImage u Ω₂ := Set.image_mono h

/-! ### Planar partial derivatives and gradient bridges -/

section PartialDefs

variable (u : ℝ² → ℝ) (x : ℝ²)

/-- First coordinate partial derivative `u_x(x) = Du(x)(e₀)` on `ℝ²`. -/
noncomputable def partialX : ℝ := fderiv ℝ u x (EuclideanSpace.single 0 1)

/-- Second coordinate partial derivative `u_y(x) = Du(x)(e₁)` on `ℝ²`. -/
noncomputable def partialY : ℝ := fderiv ℝ u x (EuclideanSpace.single 1 1)

/-- Pure second partial derivative `u_{xx}(x) = ∂_x(u_x)(x)` on `ℝ²`. -/
noncomputable def partialXX : ℝ := partialX (partialX u) x

/-- Mixed second partial derivative `u_{xy}(x) = ∂_y(u_x)(x)` on `ℝ²`. -/
noncomputable def partialXY : ℝ := partialY (partialX u) x

/-- Pure second partial derivative `u_{yy}(x) = ∂_y(u_y)(x)` on `ℝ²`. -/
noncomputable def partialYY : ℝ := partialY (partialY u) x

/-- Squared Euclidean gradient norm `|∇u(x)|² = u_x(x)² + u_y(x)²` on `ℝ²`. -/
noncomputable def graphGradSq : ℝ := partialX u x ^ 2 + partialY u x ^ 2

/-- Unfolding identity for `MinimalSurface.partialX`. -/
theorem partialX_def : partialX u x = fderiv ℝ u x (EuclideanSpace.single 0 1) := by rfl

/-- Unfolding identity for `MinimalSurface.partialY`. -/
theorem partialY_def : partialY u x = fderiv ℝ u x (EuclideanSpace.single 1 1) := by rfl

/-- Unfolding identity for `MinimalSurface.partialXX`. -/
theorem partialXX_def : partialXX u x = partialX (partialX u) x := by rfl

/-- Unfolding identity for `MinimalSurface.partialXY`. -/
theorem partialXY_def : partialXY u x = partialY (partialX u) x := by rfl

/-- Unfolding identity for `MinimalSurface.partialYY`. -/
theorem partialYY_def : partialYY u x = partialY (partialY u) x := by rfl

/-- Unfolding identity for `MinimalSurface.graphGradSq`. -/
theorem graphGradSq_def : graphGradSq u x = partialX u x ^ 2 + partialY u x ^ 2 := by rfl

/-- Coordinate expansion of the Fréchet derivative `Du(x)(v) = v₀ u_x(x) + v₁ u_y(x)`. -/
theorem fderiv_apply_eq_partials (v : ℝ²) :
    fderiv ℝ u x v = v 0 * partialX u x + v 1 * partialY u x := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialX_def, partialY_def]

/-- `partialX u x` equals the `0`-th coordinate `(∇ u x) 0` of the Euclidean gradient. -/
theorem partialX_eq_gradient : partialX u x = (∇ u x) 0 :=
  (TauCeti.gradient_euclidean_apply u x 0).symm

/-- `partialY u x` equals the `1`-st coordinate `(∇ u x) 1` of the Euclidean gradient. -/
theorem partialY_eq_gradient : partialY u x = (∇ u x) 1 :=
  (TauCeti.gradient_euclidean_apply u x 1).symm

/-- The Euclidean gradient `∇ u x` expressed in terms of `partialX` and `partialY`. -/
theorem gradient_eq_partials : ∇ u x = WithLp.toLp 2 ![partialX u x, partialY u x] := by
  ext i; fin_cases i
  · exact (partialX_eq_gradient u x).symm
  · exact (partialY_eq_gradient u x).symm

/-- `graphGradSq u x` equals the squared Euclidean gradient norm `‖∇ u x‖²`. -/
theorem graphGradSq_eq_norm_sq_gradient : graphGradSq u x = ‖∇ u x‖ ^ 2 := by
  rw [graphGradSq_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    partialX_eq_gradient, partialY_eq_gradient]

/-- `graphGradSq u x` is always nonnegative. -/
theorem graphGradSq_nonneg : 0 ≤ graphGradSq u x := by rw [graphGradSq_def]; positivity

/-- Squaring `TauCeti.graphAreaElement u x` yields `1 + u_x(x)² + u_y(x)²`. -/
theorem sq_graphAreaElement_eq_partials :
    TauCeti.graphAreaElement u x ^ 2 = 1 + partialX u x ^ 2 + partialY u x ^ 2 := by
  rw [TauCeti.sq_graphAreaElement, ← graphGradSq_eq_norm_sq_gradient, graphGradSq_def]; ring

/-- Explicit square-root formula for `TauCeti.graphAreaElement u x` in terms of partials. -/
theorem graphAreaElement_eq_sqrt_partials :
    TauCeti.graphAreaElement u x = √(1 + partialX u x ^ 2 + partialY u x ^ 2) := by
  rw [← sq_graphAreaElement_eq_partials, Real.sqrt_sq (TauCeti.graphAreaElement_pos u x).le]

end PartialDefs

/-! ### Second-order Fréchet derivative bridges and Schwarz symmetry -/

section SecondOrder

variable {u : ℝ² → ℝ} {x : ℝ²}

private theorem partial_fderiv_apply_eq (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [(hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv]; rfl

/-- At a `C²` point, `partialXX u x` equals `D²u(x)(e₀, e₀)`. -/
theorem partialXX_eq_fderiv_fderiv (hu : ContDiffAt ℝ 2 u x) :
    partialXX u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) :=
  partial_fderiv_apply_eq hu 0 0

/-- At a `C²` point, `partialXY u x` equals `D²u(x)(e₁, e₀)`. -/
theorem partialXY_eq_fderiv_fderiv_swap (hu : ContDiffAt ℝ 2 u x) :
    partialXY u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
  partial_fderiv_apply_eq hu 1 0

/-- At a `C²` point, `partialXY u x` equals `D²u(x)(e₀, e₁)` by Schwarz symmetry. -/
theorem partialXY_eq_fderiv_fderiv (hu : ContDiffAt ℝ 2 u x) :
    partialXY u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
  (partialXY_eq_fderiv_fderiv_swap hu).trans ((hu.isSymmSndFDerivAt (by simp)).eq _ _)

/-- At a `C²` point, `partialYY u x` equals `D²u(x)(e₁, e₁)`. -/
theorem partialYY_eq_fderiv_fderiv (hu : ContDiffAt ℝ 2 u x) :
    partialYY u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) :=
  partial_fderiv_apply_eq hu 1 1

/-- **Schwarz symmetry of mixed planar partials**: `∂_x(∂_y u)(x) = ∂_y(∂_x u)(x)` at `C²` `x`. -/
theorem partialX_partialY_eq_partialXY (hu : ContDiffAt ℝ 2 u x) :
    partialX (partialY u) x = partialXY u x := by
  rw [partialX_def, partialXY_eq_fderiv_fderiv hu]; exact partial_fderiv_apply_eq hu 0 1

/-- At any `C²` point `x`, both `partialX u` and `partialY u` are differentiable at `x`. -/
theorem differentiableAt_partials_of_contDiffAt (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (partialX u) x ∧ DifferentiableAt ℝ (partialY u) x :=
  ⟨(hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)).differentiableAt,
    (hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)).differentiableAt⟩

end SecondOrder

/-! ### Local congruence and open-domain regularity -/

section CongruenceAndRegularity

variable {u v : ℝ² → ℝ} {x : ℝ²}

/-- `partialX` depends only on the germ of `u` near `x`. -/
theorem partialX_congr_nhds (h : u =ᶠ[𝓝 x] v) : partialX u x = partialX v x := by
  rw [partialX_def, partialX_def, h.fderiv_eq]

/-- `partialY` depends only on the germ of `u` near `x`. -/
theorem partialY_congr_nhds (h : u =ᶠ[𝓝 x] v) : partialY u x = partialY v x := by
  rw [partialY_def, partialY_def, h.fderiv_eq]

/-- `partialXX` depends only on the germ of `u` near `x`. -/
theorem partialXX_congr_nhds (h : u =ᶠ[𝓝 x] v) : partialXX u x = partialXX v x :=
  partialX_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by
    rw [partialX_def, partialX_def, hy]

/-- `partialXY` depends only on the germ of `u` near `x`. -/
theorem partialXY_congr_nhds (h : u =ᶠ[𝓝 x] v) : partialXY u x = partialXY v x :=
  partialY_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by
    rw [partialX_def, partialX_def, hy]

/-- `partialYY` depends only on the germ of `u` near `x`. -/
theorem partialYY_congr_nhds (h : u =ᶠ[𝓝 x] v) : partialYY u x = partialYY v x :=
  partialY_congr_nhds <| (h.fderiv (𝕜 := ℝ)).mono fun _ hy ↦ by
    rw [partialY_def, partialY_def, hy]

/-- Functions agreeing on an open set `Ω` have identical first and second partials on `Ω`. -/
theorem partials_eq_of_eqOn_open {Ω : Set ℝ²} (hΩ : IsOpen Ω) (heq : Set.EqOn u v Ω)
    (hx : x ∈ Ω) :
    partialX u x = partialX v x ∧ partialY u x = partialY v x ∧
      partialXX u x = partialXX v x ∧ partialXY u x = partialXY v x ∧
      partialYY u x = partialYY v x := by
  have h : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) heq
  exact ⟨partialX_congr_nhds h, partialY_congr_nhds h, partialXX_congr_nhds h,
    partialXY_congr_nhds h, partialYY_congr_nhds h⟩

end CongruenceAndRegularity

/-- If `u` is `C^n` on an open set `Ω` and `m + 1 ≤ n`, then `partialX u` and `partialY u` are
`C^m` on `Ω`. -/
theorem contDiffOn_partials_of_isOpen {m n : WithTop ℕ∞} {u : ℝ² → ℝ} {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ n u Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (partialX u) Ω ∧ ContDiffOn ℝ m (partialY u) Ω :=
  ⟨(hu.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const,
    (hu.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const⟩

/-! ### Algebraic laws, slice derivatives, and separable planar functions -/

/-- `partialX` of a constant function vanishes. -/
@[simp] theorem partialX_const (c : ℝ) (x : ℝ²) : partialX (fun _ : ℝ² ↦ c) x = 0 := by
  rw [partialX_def, fderiv_const_apply]; rfl

/-- `partialY` of a constant function vanishes. -/
@[simp] theorem partialY_const (c : ℝ) (x : ℝ²) : partialY (fun _ : ℝ² ↦ c) x = 0 := by
  rw [partialY_def, fderiv_const_apply]; rfl

/-- `partialXX` of a constant function vanishes. -/
@[simp] theorem partialXX_const (c : ℝ) (x : ℝ²) : partialXX (fun _ : ℝ² ↦ c) x = 0 := by
  rw [partialXX_def, show partialX (fun _ : ℝ² ↦ c) = fun _ ↦ (0 : ℝ) from
    funext (partialX_const c), partialX_const]

/-- `partialXY` of a constant function vanishes. -/
@[simp] theorem partialXY_const (c : ℝ) (x : ℝ²) : partialXY (fun _ : ℝ² ↦ c) x = 0 := by
  rw [partialXY_def, show partialX (fun _ : ℝ² ↦ c) = fun _ ↦ (0 : ℝ) from
    funext (partialX_const c), partialY_const]

/-- `partialYY` of a constant function vanishes. -/
@[simp] theorem partialYY_const (c : ℝ) (x : ℝ²) : partialYY (fun _ : ℝ² ↦ c) x = 0 := by
  rw [partialYY_def, show partialY (fun _ : ℝ² ↦ c) = fun _ ↦ (0 : ℝ) from
    funext (partialY_const c), partialY_const]

/-- `partialX` commutes with negation unconditionally. -/
@[simp, grind =] theorem partialX_neg (u : ℝ² → ℝ) (x : ℝ²) : partialX (-u) x = -partialX u x := by
  rw [partialX_def, partialX_def, fderiv_neg, neg_apply]

/-- `partialY` commutes with negation unconditionally. -/
@[simp, grind =] theorem partialY_neg (u : ℝ² → ℝ) (x : ℝ²) : partialY (-u) x = -partialY u x := by
  rw [partialY_def, partialY_def, fderiv_neg, neg_apply]

/-- `partialXX` commutes with negation unconditionally. -/
@[simp, grind =] theorem partialXX_neg (u : ℝ² → ℝ) (x : ℝ²) :
    partialXX (-u) x = -partialXX u x := by
  rw [partialXX_def, show partialX (-u) = -partialX u from funext (partialX_neg u),
    partialX_neg, partialXX_def]

/-- `partialXY` commutes with negation unconditionally. -/
@[simp, grind =] theorem partialXY_neg (u : ℝ² → ℝ) (x : ℝ²) :
    partialXY (-u) x = -partialXY u x := by
  rw [partialXY_def, show partialX (-u) = -partialX u from funext (partialX_neg u),
    partialY_neg, partialXY_def]

/-- `partialYY` commutes with negation unconditionally. -/
@[simp, grind =] theorem partialYY_neg (u : ℝ² → ℝ) (x : ℝ²) :
    partialYY (-u) x = -partialYY u x := by
  rw [partialYY_def, show partialY (-u) = -partialY u from funext (partialY_neg u),
    partialY_neg, partialYY_def]

/-- `graphGradSq` is invariant under negation. -/
@[simp, grind =] theorem graphGradSq_neg (u : ℝ² → ℝ) (x : ℝ²) :
    graphGradSq (-u) x = graphGradSq u x := by
  simp only [graphGradSq_def, partialX_neg, partialY_neg, neg_sq]

/-- Adding a constant leaves `partialX` unchanged unconditionally. -/
@[simp] theorem partialX_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    partialX (fun y ↦ u y + c) x = partialX u x := by
  rw [partialX_def, partialX_def, fderiv_add_const]

/-- Adding a constant leaves `partialY` unchanged unconditionally. -/
@[simp] theorem partialY_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    partialY (fun y ↦ u y + c) x = partialY u x := by
  rw [partialY_def, partialY_def, fderiv_add_const]

/-- Adding a constant leaves `partialXX` unchanged unconditionally. -/
@[simp] theorem partialXX_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    partialXX (fun y ↦ u y + c) x = partialXX u x := by
  rw [partialXX_def, show partialX (fun y ↦ u y + c) = partialX u from
    funext (partialX_add_const u c), partialXX_def]

/-- Adding a constant leaves `partialXY` unchanged unconditionally. -/
@[simp] theorem partialXY_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    partialXY (fun y ↦ u y + c) x = partialXY u x := by
  rw [partialXY_def, show partialX (fun y ↦ u y + c) = partialX u from
    funext (partialX_add_const u c), partialXY_def]

/-- Adding a constant leaves `partialYY` unchanged unconditionally. -/
@[simp] theorem partialYY_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    partialYY (fun y ↦ u y + c) x = partialYY u x := by
  rw [partialYY_def, show partialY (fun y ↦ u y + c) = partialY u from
    funext (partialY_add_const u c), partialYY_def]

/-- Adding a constant leaves `graphGradSq` unchanged. -/
@[simp] theorem graphGradSq_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    graphGradSq (fun y ↦ u y + c) x = graphGradSq u x := by
  simp only [graphGradSq_def, partialX_add_const, partialY_add_const]

section BinaryAlgebra

variable {u v : ℝ² → ℝ} {x : ℝ²}

/-- Additivity of `partialX` for differentiable functions. -/
theorem partialX_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX (fun y ↦ u y + v y) x = partialX u x + partialX v x := by
  rw [partialX_def, partialX_def, partialX_def, fderiv_fun_add hu hv, add_apply]

/-- Additivity of `partialY` for differentiable functions. -/
theorem partialY_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialY (fun y ↦ u y + v y) x = partialY u x + partialY v x := by
  rw [partialY_def, partialY_def, partialY_def, fderiv_fun_add hu hv, add_apply]

/-- Subtractivity of `partialX` for differentiable functions. -/
theorem partialX_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialX (fun y ↦ u y - v y) x = partialX u x - partialX v x := by
  rw [partialX_def, partialX_def, partialX_def, fderiv_fun_sub hu hv, sub_apply]

/-- Subtractivity of `partialY` for differentiable functions. -/
theorem partialY_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialY (fun y ↦ u y - v y) x = partialY u x - partialY v x := by
  rw [partialY_def, partialY_def, partialY_def, fderiv_fun_sub hu hv, sub_apply]

end BinaryAlgebra

/-- Scalar homogeneity of `partialX` holds unconditionally for all `c : ℝ`. -/
@[simp] theorem partialX_const_mul (c : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    partialX (fun y ↦ c * u y) x = c * partialX u x := by
  rw [partialX_def, partialX_def, show (fun y ↦ c * u y) = c • u from rfl,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Scalar homogeneity of `partialY` holds unconditionally for all `c : ℝ`. -/
@[simp] theorem partialY_const_mul (c : ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    partialY (fun y ↦ c * u y) x = c * partialY u x := by
  rw [partialY_def, partialY_def, show (fun y ↦ c * u y) = c • u from rfl,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Recovering `partialX u x` from the 1D slice `t ↦ u (t, x₁)` when `u` is differentiable. -/
theorem partialX_eq_of_hasDerivAt {u : ℝ² → ℝ} {x : ℝ²} {a : ℝ} (hu : DifferentiableAt ℝ u x)
    (h : HasDerivAt (fun t : ℝ ↦ u (WithLp.toLp 2 ![t, x 1])) a (x 0)) : partialX u x = a := by
  let e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, x 1]) e₀ (x 0) := by
    rw [show (fun t : ℝ ↦ WithLp.toLp 2 ![t, x 1]) = fun t ↦ t • e₀ + x 1 • e₁ from by
      ext t i; fin_cases i <;> simp [e₀, e₁]]
    simpa only [one_smul] using ((hasDerivAt_id' (x 0)).smul_const e₀).add_const (x 1 • e₁)
  have hpt : WithLp.toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  exact ((show HasFDerivAt u (fderiv ℝ u x) (WithLp.toLp 2 ![x 0, x 1]) from by
    rw [hpt]; exact hu.hasFDerivAt).comp_hasDerivAt (x 0) hline).unique h

/-- Recovering `partialY u x` from the 1D slice `t ↦ u (x₀, t)` when `u` is differentiable. -/
theorem partialY_eq_of_hasDerivAt {u : ℝ² → ℝ} {x : ℝ²} {a : ℝ} (hu : DifferentiableAt ℝ u x)
    (h : HasDerivAt (fun t : ℝ ↦ u (WithLp.toLp 2 ![x 0, t])) a (x 1)) : partialY u x = a := by
  let e₀ : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![x 0, t]) e₁ (x 1) := by
    rw [show (fun t : ℝ ↦ WithLp.toLp 2 ![x 0, t]) = fun t ↦ x 0 • e₀ + t • e₁ from by
      ext t i; fin_cases i <;> simp [e₀, e₁]]
    simpa only [one_smul] using ((hasDerivAt_id' (x 1)).smul_const e₁).const_add (x 0 • e₀)
  have hpt : WithLp.toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  exact ((show HasFDerivAt u (fderiv ℝ u x) (WithLp.toLp 2 ![x 0, x 1]) from by
    rw [hpt]; exact hu.hasFDerivAt).comp_hasDerivAt (x 1) hline).unique h

/-- Fréchet derivative of a separable planar function `y ↦ f(y₀) + g(y₁)`. -/
theorem hasFDerivAt_separable {f g : ℝ → ℝ} {f' g' : ℝ} {x : ℝ²}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    HasFDerivAt (fun y : ℝ² ↦ f (y 0) + g (y 1))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       g' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
  (hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).fun_add
    (hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)

/-- First partial derivative `∂_x` of a separable planar function `y ↦ f(y₀) + g(y₁)`. -/
theorem partialX_separable {f g : ℝ → ℝ} {f' g' : ℝ} {x : ℝ²}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    partialX (fun y : ℝ² ↦ f (y 0) + g (y 1)) x = f' := by
  rw [partialX_def, (hasFDerivAt_separable hf hg).fderiv]; simp

/-- Second partial derivative `∂_y` of a separable planar function `y ↦ f(y₀) + g(y₁)`. -/
theorem partialY_separable {f g : ℝ → ℝ} {f' g' : ℝ} {x : ℝ²}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    partialY (fun y : ℝ² ↦ f (y 0) + g (y 1)) x = g' := by
  rw [partialY_def, (hasFDerivAt_separable hf hg).fderiv]; simp

/-! ### Minimal surface graph PDE operator and predicate -/

/-- Quasilinear minimal surface graph PDE operator
`ℳ(u)(x) = (1 + u_y²) u_{xx} - 2 u_x u_y u_{xy} + (1 + u_x²) u_{yy}`. -/
noncomputable def minimalGraphOp (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (1 + partialY u x ^ 2) * partialXX u x -
    2 * partialX u x * partialY u x * partialXY u x +
    (1 + partialX u x ^ 2) * partialYY u x

/-- Unfolding identity for `MinimalSurface.minimalGraphOp`. -/
theorem minimalGraphOp_def (u : ℝ² → ℝ) (x : ℝ²) :
    minimalGraphOp u x =
      (1 + partialY u x ^ 2) * partialXX u x -
        2 * partialX u x * partialY u x * partialXY u x +
        (1 + partialX u x ^ 2) * partialYY u x := by rfl

/-- `minimalGraphOp` is odd under vertical reflection `u ↦ -u`. -/
@[simp, grind =] theorem minimalGraphOp_neg (u : ℝ² → ℝ) (x : ℝ²) :
    minimalGraphOp (-u) x = -minimalGraphOp u x := by
  simp only [minimalGraphOp_def, partialX_neg, partialY_neg, partialXX_neg, partialXY_neg,
    partialYY_neg]; ring

/-- `minimalGraphOp` is invariant under vertical translations `u ↦ u + c`. -/
@[simp] theorem minimalGraphOp_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    minimalGraphOp (fun y ↦ u y + c) x = minimalGraphOp u x := by
  simp only [minimalGraphOp_def, partialX_add_const, partialY_add_const, partialXX_add_const,
    partialXY_add_const, partialYY_add_const]

/-- `minimalGraphOp` vanishes on constant functions. -/
@[simp] theorem minimalGraphOp_const (c : ℝ) (x : ℝ²) :
    minimalGraphOp (fun _ : ℝ² ↦ c) x = 0 := by
  simp only [minimalGraphOp_def, partialX_const, partialY_const, partialXX_const, partialXY_const,
    partialYY_const]; ring

/-- `minimalGraphOp` depends only on the germ of `u` near `x`. -/
theorem minimalGraphOp_congr_nhds {u v : ℝ² → ℝ} {x : ℝ²} (h : u =ᶠ[𝓝 x] v) :
    minimalGraphOp u x = minimalGraphOp v x := by
  simp only [minimalGraphOp_def, partialX_congr_nhds h, partialY_congr_nhds h,
    partialXX_congr_nhds h, partialXY_congr_nhds h, partialYY_congr_nhds h]

/-- Predicate asserting that `u : ℝ² → ℝ` defines a `C²` minimal graph over an open domain
`Ω ⊆ ℝ²`: `Ω` is open, `u ∈ C²(Ω)`, and `minimalGraphOp u x = 0` for all `x ∈ Ω`. -/
structure IsMinimalGraphOn (u : ℝ² → ℝ) (Ω : Set ℝ²) : Prop where
  /-- The base domain `Ω ⊆ ℝ²` is open. -/
  isOpen_domain : IsOpen Ω
  /-- The height function `u` is twice continuously differentiable on `Ω`. -/
  contDiffOn : ContDiffOn ℝ 2 u Ω
  /-- The minimal surface graph PDE `minimalGraphOp u x = 0` holds pointwise on `Ω`. -/
  minimal_pde : ∀ x ∈ Ω, minimalGraphOp u x = 0

/-- Equivalence characterizing `MinimalSurface.IsMinimalGraphOn`. -/
@[simp, grind =] theorem isMinimalGraphOn_iff (u : ℝ² → ℝ) (Ω : Set ℝ²) :
    IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, minimalGraphOp u x = 0 :=
  ⟨fun h ↦ ⟨h.isOpen_domain, h.contDiffOn, h.minimal_pde⟩, fun ⟨ho, hc, hp⟩ ↦ ⟨ho, hc, hp⟩⟩

/-- Restriction of a minimal graph to an open subdomain. -/
theorem IsMinimalGraphOn.mono {u : ℝ² → ℝ} {Ω' Ω : Set ℝ²} (hu : IsMinimalGraphOn u Ω)
    (hsub : Ω' ⊆ Ω) (hΩ' : IsOpen Ω') : IsMinimalGraphOn u Ω' :=
  ⟨hΩ', hu.contDiffOn.mono hsub, fun x hx ↦ hu.minimal_pde x (hsub hx)⟩

/-- Vertical reflection `u ↦ -u` preserves `IsMinimalGraphOn`. -/
theorem IsMinimalGraphOn.neg {u : ℝ² → ℝ} {Ω : Set ℝ²} (hu : IsMinimalGraphOn u Ω) :
    IsMinimalGraphOn (-u) Ω :=
  ⟨hu.isOpen_domain, hu.contDiffOn.neg, fun x hx ↦ by
    rw [minimalGraphOp_neg, hu.minimal_pde x hx, neg_zero]⟩

/-- Vertical translation `u ↦ u + c` preserves `IsMinimalGraphOn`. -/
theorem IsMinimalGraphOn.add_const {u : ℝ² → ℝ} {Ω : Set ℝ²} (hu : IsMinimalGraphOn u Ω)
    (c : ℝ) : IsMinimalGraphOn (fun x ↦ u x + c) Ω :=
  ⟨hu.isOpen_domain, hu.contDiffOn.add contDiffOn_const, fun x hx ↦ by
    rw [minimalGraphOp_add_const, hu.minimal_pde x hx]⟩

/-- `IsMinimalGraphOn` is preserved under pointwise agreement on `Ω`. -/
theorem IsMinimalGraphOn.congr {u v : ℝ² → ℝ} {Ω : Set ℝ²} (hu : IsMinimalGraphOn u Ω)
    (heq : Set.EqOn u v Ω) : IsMinimalGraphOn v Ω :=
  ⟨hu.isOpen_domain, hu.contDiffOn.congr fun x hx ↦ (heq hx).symm, fun x hx ↦ by
    rw [← minimalGraphOp_congr_nhds (Filter.eventuallyEq_of_mem (hu.isOpen_domain.mem_nhds hx) heq),
      hu.minimal_pde x hx]⟩

/-- Squared Frobenius norm of the Hessian `u_{xx}² + 2 u_{xy}² + u_{yy}²`, equal to `|A|²` at
any critical point `∇u(x) = 0`. -/
noncomputable def normalGraphCurvatureSq (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  partialXX u x ^ 2 + 2 * partialXY u x ^ 2 + partialYY u x ^ 2

/-- Unfolding identity for `MinimalSurface.normalGraphCurvatureSq`. -/
theorem normalGraphCurvatureSq_def (u : ℝ² → ℝ) (x : ℝ²) :
    normalGraphCurvatureSq u x =
      partialXX u x ^ 2 + 2 * partialXY u x ^ 2 + partialYY u x ^ 2 := by rfl

/-- `normalGraphCurvatureSq u x` is always nonnegative. -/
theorem normalGraphCurvatureSq_nonneg (u : ℝ² → ℝ) (x : ℝ²) :
    0 ≤ normalGraphCurvatureSq u x := by rw [normalGraphCurvatureSq_def]; positivity

/-- `normalGraphCurvatureSq` is invariant under negation `u ↦ -u`. -/
@[simp, grind =] theorem normalGraphCurvatureSq_neg (u : ℝ² → ℝ) (x : ℝ²) :
    normalGraphCurvatureSq (-u) x = normalGraphCurvatureSq u x := by
  simp only [normalGraphCurvatureSq_def, partialXX_neg, partialXY_neg, partialYY_neg, neg_sq]

/-- `normalGraphCurvatureSq` is invariant under vertical translation `u ↦ u + c`. -/
@[simp] theorem normalGraphCurvatureSq_add_const (u : ℝ² → ℝ) (c : ℝ) (x : ℝ²) :
    normalGraphCurvatureSq (fun y ↦ u y + c) x = normalGraphCurvatureSq u x := by
  simp only [normalGraphCurvatureSq_def, partialXX_add_const, partialXY_add_const,
    partialYY_add_const]

/-- `normalGraphCurvatureSq` depends only on the germ of `u` near `x`. -/
theorem normalGraphCurvatureSq_congr_nhds {u v : ℝ² → ℝ} {x : ℝ²} (h : u =ᶠ[𝓝 x] v) :
    normalGraphCurvatureSq u x = normalGraphCurvatureSq v x := by
  simp only [normalGraphCurvatureSq_def, partialXX_congr_nhds h, partialXY_congr_nhds h,
    partialYY_congr_nhds h]

/-! ### Extrinsic bridges to `ParametricSurface` and `TauCeti` -/

/-- Orthogonal decomposition of `TauCeti.graphImmersion u x` in `ℝ³`. -/
theorem graphImmersion_eq_horizontalIncl_add (u : ℝ² → ℝ) (x : ℝ²) :
    TauCeti.graphImmersion u x =
      horizontalIncl x + u x • EuclideanSpace.single 2 (1 : ℝ) := by
  have h := eq_horizontalIncl_add_heightCoord (TauCeti.graphImmersion u x)
  rwa [horizontalProj_graphImmersion, heightCoord_graphImmersion] at h

/-- If `u` is `C^k` at `x`, then `TauCeti.graphImmersion u` is `C^k` at `x`. -/
theorem contDiffAt_graphImmersion {k : WithTop ℕ∞} {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ k u x) : ContDiffAt ℝ k (TauCeti.graphImmersion u) x := by
  rw [show TauCeti.graphImmersion u =
      fun y ↦ horizontalIncl.toContinuousLinearMap y + u y • EuclideanSpace.single 2 (1 : ℝ) from
    funext (graphImmersion_eq_horizontalIncl_add u)]
  exact horizontalIncl.toContinuousLinearMap.contDiff.contDiffAt.add (hu.smul contDiffAt_const)

section PointwiseExtrinsic

variable {u : ℝ² → ℝ} {x : ℝ²}

/-- First coordinate tangent vector `∂₀ X_u(x) = (1, 0, u_x(x))` of `TauCeti.graphImmersion u`. -/
theorem paramTangent_graphImmersion_zero (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.paramTangent (TauCeti.graphImmersion u) x 0 =
      WithLp.toLp 2 ![1, 0, partialX u x] := by
  rw [ParametricSurface.paramTangent_def, TauCeti.fderiv_graphImmersion hu, partialX_def]
  ext k; refine Fin.lastCases (by simp only [Fin.snoc_last]; rfl) (fun i ↦ ?_) k
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Fin.snoc_castSucc]; fin_cases i <;> simp

/-- Second coordinate tangent vector `∂₁ X_u(x) = (0, 1, u_y(x))` of `TauCeti.graphImmersion u`. -/
theorem paramTangent_graphImmersion_one (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.paramTangent (TauCeti.graphImmersion u) x 1 =
      WithLp.toLp 2 ![0, 1, partialY u x] := by
  rw [ParametricSurface.paramTangent_def, TauCeti.fderiv_graphImmersion hu, partialY_def]
  ext k; refine Fin.lastCases (by simp only [Fin.snoc_last]; rfl) (fun i ↦ ?_) k
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Fin.snoc_castSucc]; fin_cases i <;> simp

/-- Cross-product normal `∂₀ X_u(x) × ∂₁ X_u(x) = (-u_x(x), -u_y(x), 1)`. -/
theorem normalCross_graphImmersion (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.normalCross (TauCeti.graphImmersion u) x =
      WithLp.toLp 2 ![-partialX u x, -partialY u x, 1] := by
  rw [ParametricSurface.normalCross_def, paramTangent_graphImmersion_zero hu,
    paramTangent_graphImmersion_one hu]
  ext k; fin_cases k <;> simp [cross_apply]

/-- `normalCross (TauCeti.graphImmersion u) x` never vanishes when `u` is differentiable at `x`. -/
theorem normalCross_graphImmersion_ne_zero (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.normalCross (TauCeti.graphImmersion u) x ≠ 0 := by
  intro h0; have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0
  rw [normalCross_graphImmersion hu] at h2; simp at h2

/-- Euclidean norm of `normalCross (TauCeti.graphImmersion u) x` equals `graphAreaElement u x`. -/
theorem norm_normalCross_graphImmersion (hu : DifferentiableAt ℝ u x) :
    ‖ParametricSurface.normalCross (TauCeti.graphImmersion u) x‖ =
      TauCeti.graphAreaElement u x := by
  refine (sq_eq_sq₀ (norm_nonneg _) (TauCeti.graphAreaElement_pos u x).le).mp ?_
  rw [normalCross_graphImmersion hu, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    sq_graphAreaElement_eq_partials]
  change (-partialX u x) ^ 2 + (-partialY u x) ^ 2 + 1 ^ 2 =
    1 + partialX u x ^ 2 + partialY u x ^ 2
  ring

/-- `ParametricSurface.unitNormal` of `TauCeti.graphImmersion u` equals `graphUpwardNormal u`. -/
theorem unitNormal_graphImmersion (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.unitNormal (TauCeti.graphImmersion u) x =
      TauCeti.graphUpwardNormal u x := by
  rw [ParametricSurface.unitNormal_def, norm_normalCross_graphImmersion hu,
    normalCross_graphImmersion hu]
  ext k; fin_cases k
  · change (TauCeti.graphAreaElement u x)⁻¹ * (-partialX u x) =
      TauCeti.graphUpwardNormal u x (0 : Fin 2).castSucc
    rw [TauCeti.graphUpwardNormal_castSucc, ← partialX_eq_gradient]; ring
  · change (TauCeti.graphAreaElement u x)⁻¹ * (-partialY u x) =
      TauCeti.graphUpwardNormal u x (1 : Fin 2).castSucc
    rw [TauCeti.graphUpwardNormal_castSucc, ← partialY_eq_gradient]; ring
  · change (TauCeti.graphAreaElement u x)⁻¹ * 1 = TauCeti.graphUpwardNormal u x (Fin.last 2)
    rw [TauCeti.graphUpwardNormal_last, mul_one]

/-- `ParametricSurface.firstFundForm` of `graphImmersion u` equals `graphMetricMatrix (∇ u x)`. -/
theorem firstFundForm_graphImmersion (hu : DifferentiableAt ℝ u x) :
    ParametricSurface.firstFundForm (TauCeti.graphImmersion u) x =
      TauCeti.graphMetricMatrix (∇ u x) := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def, TauCeti.inner_fderiv_graphImmersion hu,
    TauCeti.graphMetricMatrix_apply, TauCeti.gradient_euclidean_apply,
    TauCeti.gradient_euclidean_apply, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

/-- Determinant of `firstFundForm (TauCeti.graphImmersion u) x` equals `1 + graphGradSq u x`. -/
theorem det_firstFundForm_graphImmersion (hu : DifferentiableAt ℝ u x) :
    (ParametricSurface.firstFundForm (TauCeti.graphImmersion u) x).det =
      1 + graphGradSq u x := by
  rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
    norm_normalCross_graphImmersion hu, TauCeti.sq_graphAreaElement,
    graphGradSq_eq_norm_sq_gradient]

/-- Entrywise formula for `secondFundFormMat` of `graphImmersion u`: `II_{ij} = D²u(e_i, e_j)/W`. -/
theorem secondFundFormMat_graphImmersion_apply (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) /
        TauCeti.graphAreaElement u x := by
  rw [ParametricSurface.secondFundFormMat_apply_eq_inner_secondFundamentalForm
      (contDiffAt_graphImmersion hu),
    unitNormal_graphImmersion (hu.differentiableAt (by norm_num)),
    TauCeti.inner_graphUpwardNormal_secondFundamentalForm hu, div_eq_inv_mul]

/-- The `(0, 0)` entry of `secondFundFormMat` of a `C²` graph equals `u_{xx} / W`. -/
theorem secondFundFormMat_graphImmersion_zero_zero (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x 0 0 =
      partialXX u x / TauCeti.graphAreaElement u x := by
  rw [secondFundFormMat_graphImmersion_apply hu 0 0, partialXX_eq_fderiv_fderiv hu]

/-- The `(0, 1)` entry of `secondFundFormMat` of a `C²` graph equals `u_{xy} / W`. -/
theorem secondFundFormMat_graphImmersion_zero_one (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x 0 1 =
      partialXY u x / TauCeti.graphAreaElement u x := by
  rw [secondFundFormMat_graphImmersion_apply hu 0 1, partialXY_eq_fderiv_fderiv hu]

/-- The `(1, 0)` entry of `secondFundFormMat` of a `C²` graph equals `u_{xy} / W`. -/
theorem secondFundFormMat_graphImmersion_one_zero (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x 1 0 =
      partialXY u x / TauCeti.graphAreaElement u x := by
  rw [secondFundFormMat_graphImmersion_apply hu 1 0, partialXY_eq_fderiv_fderiv_swap hu]

/-- The `(1, 1)` entry of `secondFundFormMat` of a `C²` graph equals `u_{yy} / W`. -/
theorem secondFundFormMat_graphImmersion_one_one (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x 1 1 =
      partialYY u x / TauCeti.graphAreaElement u x := by
  rw [secondFundFormMat_graphImmersion_apply hu 1 1, partialYY_eq_fderiv_fderiv hu]

/-- Gaussian curvature bridge: `ParametricSurface.gaussCurvature (TauCeti.graphImmersion u) x`
agrees with `TauCeti.graphGaussCurvature2D u x` at any `C²` point. -/
theorem gaussCurvature_graphImmersion (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion u) x =
      TauCeti.graphGaussCurvature2D u x := by
  have hdiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hW : TauCeti.graphAreaElement u x ≠ 0 := TauCeti.graphAreaElement_ne_zero u x
  have hII : ParametricSurface.secondFundFormMat (TauCeti.graphImmersion u) x =
      (TauCeti.graphAreaElement u x)⁻¹ • Matrix.of (fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    ext i j
    rw [secondFundFormMat_graphImmersion_apply hu i j, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [ParametricSurface.gaussCurvature_eq_det_div (normalCross_graphImmersion_ne_zero hdiff),
    hII, Matrix.det_smul, Fintype.card_fin,
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
    norm_normalCross_graphImmersion hdiff, TauCeti.graphGaussCurvature2D_apply,
    ← TauCeti.sq_graphAreaElement]
  field_simp [hW]

/-- Coordinate formula for `TauCeti.graphGaussCurvature2D u x` in terms of second partials. -/
theorem graphGaussCurvature2D_eq_partials (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.graphGaussCurvature2D u x =
      (partialXX u x * partialYY u x - partialXY u x ^ 2) / (1 + graphGradSq u x) ^ 2 := by
  rw [TauCeti.graphGaussCurvature2D_apply, Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply,
    Matrix.of_apply, Matrix.of_apply, ← partialXX_eq_fderiv_fderiv hu,
    ← partialXY_eq_fderiv_fderiv hu, ← partialXY_eq_fderiv_fderiv_swap hu,
    ← partialYY_eq_fderiv_fderiv hu, ← graphGradSq_eq_norm_sq_gradient]; ring

/-- Explicit coordinate formula for `ParametricSurface.gaussCurvature` of a `C²` graph. -/
theorem gaussCurvature_graphImmersion_eq_partials (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion u) x =
      (partialXX u x * partialYY u x - partialXY u x ^ 2) / (1 + graphGradSq u x) ^ 2 := by
  rw [gaussCurvature_graphImmersion hu, graphGaussCurvature2D_eq_partials hu]

/-- **Mean curvature PDE bridge (`TauCeti`)**: at any `C²` point,
`TauCeti.graphMeanCurvature u x = minimalGraphOp u x / (TauCeti.graphAreaElement u x) ^ 3`. -/
theorem graphMeanCurvature_eq_minimalGraphOp_div (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.graphMeanCurvature u x = minimalGraphOp u x / TauCeti.graphAreaElement u x ^ 3 := by
  have hW : TauCeti.graphAreaElement u x ≠ 0 := TauCeti.graphAreaElement_ne_zero u x
  have hden : 1 + ‖∇ u x‖ ^ 2 = TauCeti.graphAreaElement u x ^ 2 :=
    (TauCeti.sq_graphAreaElement u x).symm
  rw [TauCeti.graphMeanCurvature_eq_sum hu, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    ← partialXX_eq_fderiv_fderiv hu, ← partialXY_eq_fderiv_fderiv hu,
    ← partialXY_eq_fderiv_fderiv_swap hu, ← partialYY_eq_fderiv_fderiv hu]
  simp only [TauCeti.invGraphMetricMatrix_apply, ↓reduceIte, hden, ← partialX_eq_gradient,
    ← partialY_eq_gradient, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  rw [minimalGraphOp_def]
  have hsq := sq_graphAreaElement_eq_partials u x
  field_simp [hW]; rw [hsq]; ring

/-- `ParametricSurface.meanCurvature` of a `C²` graph is half of `TauCeti.graphMeanCurvature`. -/
theorem meanCurvature_graphImmersion_eq_half_graphMeanCurvature (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x =
      TauCeti.graphMeanCurvature u x / 2 := by
  rw [ParametricSurface.meanCurvature_eq_half_inner_meanCurvatureVector
      (contDiffAt_graphImmersion hu),
    unitNormal_graphImmersion (hu.differentiableAt (by norm_num)),
    ← TauCeti.graphMeanCurvature_def]; ring

/-- **Mean curvature PDE bridge (`ParametricSurface`)**: at any `C²` point,
`meanCurvature (graphImmersion u) x = minimalGraphOp u x / (2 * (graphAreaElement u x) ^ 3)`. -/
theorem meanCurvature_graphImmersion (hu : ContDiffAt ℝ 2 u x) :
    ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x =
      minimalGraphOp u x / (2 * TauCeti.graphAreaElement u x ^ 3) := by
  rw [meanCurvature_graphImmersion_eq_half_graphMeanCurvature hu,
    graphMeanCurvature_eq_minimalGraphOp_div hu, div_div, mul_comm]

/-- Pointwise minimality of `graphImmersion u` at a `C²` point iff `minimalGraphOp u x = 0`. -/
theorem isMinimalAt_graphImmersion_iff_minimalGraphOp (hu : ContDiffAt ℝ 2 u x) :
    TauCeti.IsMinimalAt (TauCeti.graphImmersion u) x ↔ minimalGraphOp u x = 0 := by
  have hW3 : TauCeti.graphAreaElement u x ^ 3 ≠ 0 :=
    pow_ne_zero 3 (TauCeti.graphAreaElement_ne_zero u x)
  rw [TauCeti.isMinimalAt_graphImmersion_iff (hu.differentiableAt (by norm_num)),
    graphMeanCurvature_eq_minimalGraphOp_div hu, div_eq_zero_iff, or_iff_left hW3]

end PointwiseExtrinsic

/-- `IsMinimalGraphOn u Ω` iff `Ω` is open, `u ∈ C²(Ω)`, and `graphMeanCurvature u = 0` on `Ω`. -/
theorem isMinimalGraphOn_iff_graphMeanCurvature_eq_zero {u : ℝ² → ℝ} {Ω : Set ℝ²} :
    IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, TauCeti.graphMeanCurvature u x = 0 := by
  rw [isMinimalGraphOn_iff]
  refine and_congr_right fun hΩ ↦ and_congr_right fun hc ↦ forall₂_congr fun x hx ↦ ?_
  rw [graphMeanCurvature_eq_minimalGraphOp_div (hc.contDiffAt (hΩ.mem_nhds hx)), div_eq_zero_iff,
    or_iff_left (pow_ne_zero 3 (TauCeti.graphAreaElement_ne_zero u x))]

/-- `IsMinimalGraphOn u Ω` iff `Ω` is open, `u ∈ C²(Ω)`, and `graphImmersion u` is
`TauCeti.IsMinimalAt` at every `x ∈ Ω`. -/
theorem isMinimalGraphOn_iff_isMinimalAt {u : ℝ² → ℝ} {Ω : Set ℝ²} :
    IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω, TauCeti.IsMinimalAt (TauCeti.graphImmersion u) x := by
  rw [isMinimalGraphOn_iff]
  exact and_congr_right fun hΩ ↦ and_congr_right fun hc ↦ forall₂_congr fun x hx ↦
    (isMinimalAt_graphImmersion_iff_minimalGraphOp (hc.contDiffAt (hΩ.mem_nhds hx))).symm

/-- `IsMinimalGraphOn u Ω` iff `Ω` is open, `u ∈ C²(Ω)`, and
`ParametricSurface.meanCurvature (TauCeti.graphImmersion u)` vanishes on `Ω`. -/
theorem isMinimalGraphOn_iff_meanCurvature_eq_zero {u : ℝ² → ℝ} {Ω : Set ℝ²} :
    IsMinimalGraphOn u Ω ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω, ParametricSurface.meanCurvature (TauCeti.graphImmersion u) x = 0 := by
  rw [isMinimalGraphOn_iff_graphMeanCurvature_eq_zero]
  refine and_congr_right fun hΩ ↦ and_congr_right fun hc ↦ forall₂_congr fun x hx ↦ ?_
  rw [meanCurvature_graphImmersion_eq_half_graphMeanCurvature (hc.contDiffAt (hΩ.mem_nhds hx)),
    div_eq_zero_iff, or_iff_left two_ne_zero]

/-! ### Classical examples and separating non-vacuity witnesses -/

/-- First partial derivative `∂_x` of an affine function `x ↦ a x₀ + b x₁ + c`. -/
theorem partialX_affine (a b c : ℝ) (x : ℝ²) :
    partialX (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) x = a := by
  rw [show (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) = fun y ↦ (a * y 0) + (b * y 1 + c) from
    funext fun y ↦ by ring]
  simpa only [mul_one] using partialX_separable
    ((hasDerivAt_id' (x 0)).const_mul a) (((hasDerivAt_id' (x 1)).const_mul b).add_const c)

/-- Second partial derivative `∂_y` of an affine function `x ↦ a x₀ + b x₁ + c`. -/
theorem partialY_affine (a b c : ℝ) (x : ℝ²) :
    partialY (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) x = b := by
  rw [show (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) = fun y ↦ (a * y 0) + (b * y 1 + c) from
    funext fun y ↦ by ring]
  simpa only [mul_one] using partialY_separable
    ((hasDerivAt_id' (x 0)).const_mul a) (((hasDerivAt_id' (x 1)).const_mul b).add_const c)

/-- Pure second partial derivative `∂_{xx}` of an affine function vanishes. -/
theorem partialXX_affine (a b c : ℝ) (x : ℝ²) :
    partialXX (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) x = 0 := by
  rw [partialXX_def, show partialX (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) = fun _ ↦ a from
    funext (partialX_affine a b c), partialX_const]

/-- Mixed second partial derivative `∂_{xy}` of an affine function vanishes. -/
theorem partialXY_affine (a b c : ℝ) (x : ℝ²) :
    partialXY (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) x = 0 := by
  rw [partialXY_def, show partialX (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) = fun _ ↦ a from
    funext (partialX_affine a b c), partialY_const]

/-- Pure second partial derivative `∂_{yy}` of an affine function vanishes. -/
theorem partialYY_affine (a b c : ℝ) (x : ℝ²) :
    partialYY (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) x = 0 := by
  rw [partialYY_def, show partialY (fun y : ℝ² ↦ a * y 0 + b * y 1 + c) = fun _ ↦ b from
    funext (partialY_affine a b c), partialY_const]

/-- **Positive witness 1 (Affine planes)**: every affine function `x ↦ a x₀ + b x₁ + c` is a
minimal graph on every open domain `Ω ⊆ ℝ²`. -/
theorem isMinimalGraphOn_affine (a b c : ℝ) (Ω : Set ℝ²) (hΩ : IsOpen Ω) :
    IsMinimalGraphOn (fun x ↦ a * x 0 + b * x 1 + c) Ω where
  isOpen_domain := hΩ
  contDiffOn :=
    (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).add
      contDiff_const).contDiffOn
  minimal_pde := fun x _ ↦ by
    simp only [minimalGraphOp_def, partialX_affine, partialY_affine, partialXX_affine,
      partialXY_affine, partialYY_affine]; ring

/-- Every function affine on an open set `Ω` (`TauCeti.IsAffineGraphFunOn Ω u`) satisfies
`IsMinimalGraphOn u Ω`. -/
theorem isMinimalGraphOn_of_isAffineGraphFunOn {u : ℝ² → ℝ} {Ω : Set ℝ²} (hΩ : IsOpen Ω)
    (hu : TauCeti.IsAffineGraphFunOn Ω u) : IsMinimalGraphOn u Ω := by
  rcases TauCeti.isAffineGraphFunOn_iff.mp hu with ⟨a, c, heq⟩
  refine (isMinimalGraphOn_affine (c 0) (c 1) a Ω hΩ).congr fun x hx ↦ ?_
  rw [heq x hx, PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem gradient_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    ∇ TauCeti.scherkSurfaceFun x =
      WithLp.toLp 2 ![deriv TauCeti.scherkProfilePos (x 0),
        deriv TauCeti.scherkProfileNeg (x 1)] := by
  obtain ⟨hx0, hx1⟩ := TauCeti.mem_scherkSquare_iff.mp hx
  rw [TauCeti.scherkSurfaceFun_def]
  exact TauCeti.gradient_translationGraphFun
    ((TauCeti.contDiffAt_scherkProfilePos (k := 2) hx0).differentiableAt (by norm_num))
    ((TauCeti.contDiffAt_scherkProfileNeg (k := 2) hx1).differentiableAt (by norm_num))

/-- First partial `∂_x` of `TauCeti.scherkSurfaceFun` on `TauCeti.scherkSquare`. -/
theorem partialX_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    partialX TauCeti.scherkSurfaceFun x = -Real.tan (x 0) := by
  rw [partialX_eq_gradient, gradient_scherkSurfaceFun hx]
  exact TauCeti.deriv_scherkProfilePos (TauCeti.mem_scherkSquare_iff.mp hx).1

/-- First partial `∂_y` of `TauCeti.scherkSurfaceFun` on `TauCeti.scherkSquare`. -/
theorem partialY_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    partialY TauCeti.scherkSurfaceFun x = Real.tan (x 1) := by
  rw [partialY_eq_gradient, gradient_scherkSurfaceFun hx]
  exact TauCeti.deriv_scherkProfileNeg (TauCeti.mem_scherkSquare_iff.mp hx).2

/-- Second partial `∂_{xx}` of `TauCeti.scherkSurfaceFun` on `TauCeti.scherkSquare`. -/
theorem partialXX_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    partialXX TauCeti.scherkSurfaceFun x = -(1 + Real.tan (x 0) ^ 2) := by
  obtain ⟨hx0, hx1⟩ := TauCeti.mem_scherkSquare_iff.mp hx
  rw [partialXX_eq_fderiv_fderiv (TauCeti.contDiffAt_scherkSurfaceFun hx),
    TauCeti.scherkSurfaceFun_def,
    TauCeti.fderiv_fderiv_translationGraphFun_zero_zero
      (TauCeti.contDiffAt_scherkProfilePos hx0) (TauCeti.contDiffAt_scherkProfileNeg hx1),
    TauCeti.deriv_deriv_scherkProfilePos hx0, TauCeti.deriv_scherkProfilePos hx0, neg_sq]

/-- Mixed second partial `∂_{xy}` of `TauCeti.scherkSurfaceFun` vanishes on `scherkSquare`. -/
theorem partialXY_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    partialXY TauCeti.scherkSurfaceFun x = 0 := by
  obtain ⟨hx0, hx1⟩ := TauCeti.mem_scherkSquare_iff.mp hx
  rw [partialXY_eq_fderiv_fderiv (TauCeti.contDiffAt_scherkSurfaceFun hx),
    TauCeti.scherkSurfaceFun_def]
  exact TauCeti.fderiv_fderiv_translationGraphFun_zero_one
    (TauCeti.contDiffAt_scherkProfilePos hx0) (TauCeti.contDiffAt_scherkProfileNeg hx1)

/-- Second partial `∂_{yy}` of `TauCeti.scherkSurfaceFun` on `TauCeti.scherkSquare`. -/
theorem partialYY_scherkSurfaceFun {x : ℝ²} (hx : x ∈ TauCeti.scherkSquare) :
    partialYY TauCeti.scherkSurfaceFun x = 1 + Real.tan (x 1) ^ 2 := by
  obtain ⟨hx0, hx1⟩ := TauCeti.mem_scherkSquare_iff.mp hx
  rw [partialYY_eq_fderiv_fderiv (TauCeti.contDiffAt_scherkSurfaceFun hx),
    TauCeti.scherkSurfaceFun_def,
    TauCeti.fderiv_fderiv_translationGraphFun_one_one
      (TauCeti.contDiffAt_scherkProfilePos hx0) (TauCeti.contDiffAt_scherkProfileNeg hx1),
    TauCeti.deriv_deriv_scherkProfileNeg hx1, TauCeti.deriv_scherkProfileNeg hx1]

/-- **Positive witness 2 (Scherk's minimal surface)**: `TauCeti.scherkSurfaceFun`
(`u(x) = log(cos x₀) - log(cos x₁)`) is a minimal graph on `TauCeti.scherkSquare`. -/
theorem isMinimalGraphOn_scherkSurfaceFun :
    IsMinimalGraphOn TauCeti.scherkSurfaceFun TauCeti.scherkSquare :=
  isMinimalGraphOn_iff_graphMeanCurvature_eq_zero.mpr
    ⟨TauCeti.isOpen_scherkSquare, TauCeti.contDiffOn_scherkSurfaceFun.of_le (by simp),
      fun _ hx ↦ TauCeti.graphMeanCurvature_scherkSurfaceFun_eq_zero hx⟩

/-- Negated Scherk minimal graph `u(x) = log(cos x₁) - log(cos x₀)` on `TauCeti.scherkSquare`. -/
theorem isMinimalGraphOn_neg_scherkSurfaceFun :
    IsMinimalGraphOn (-TauCeti.scherkSurfaceFun) TauCeti.scherkSquare :=
  isMinimalGraphOn_scherkSurfaceFun.neg

/-- **Curvature witness at the origin for Scherk's surface**: at `0 ∈ TauCeti.scherkSquare`,
`TauCeti.scherkSurfaceFun` vanishes together with its gradient, has diagonal Hessian
`diag(-1, 1)`, and satisfies `normalGraphCurvatureSq TauCeti.scherkSurfaceFun 0 = 2`. -/
theorem scherkSurfaceFun_curved_at_zero :
    TauCeti.scherkSurfaceFun 0 = 0 ∧ partialX TauCeti.scherkSurfaceFun 0 = 0 ∧
      partialY TauCeti.scherkSurfaceFun 0 = 0 ∧ partialXX TauCeti.scherkSurfaceFun 0 = -1 ∧
      partialXY TauCeti.scherkSurfaceFun 0 = 0 ∧ partialYY TauCeti.scherkSurfaceFun 0 = 1 ∧
      normalGraphCurvatureSq TauCeti.scherkSurfaceFun 0 = 2 := by
  have h0 : (0 : ℝ²) ∈ TauCeti.scherkSquare := TauCeti.zero_mem_scherkSquare
  refine ⟨by simp, by simp [partialX_scherkSurfaceFun h0], by simp [partialY_scherkSurfaceFun h0],
    by simp [partialXX_scherkSurfaceFun h0], partialXY_scherkSurfaceFun h0,
    by simp [partialYY_scherkSurfaceFun h0], ?_⟩
  rw [normalGraphCurvatureSq_def, partialXX_scherkSurfaceFun h0, partialXY_scherkSurfaceFun h0,
    partialYY_scherkSurfaceFun h0]
  simp only [PiLp.zero_apply, Real.tan_zero]; norm_num

private theorem hasDerivAt_sq_real (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

/-- First partial `∂_x` of the paraboloid `x ↦ x₀² + x₁²`. -/
theorem partialX_paraboloid (x : ℝ²) : partialX (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 2 * x 0 :=
  partialX_separable (hasDerivAt_sq_real (x 0)) (hasDerivAt_sq_real (x 1))

/-- First partial `∂_y` of the paraboloid `x ↦ x₀² + x₁²`. -/
theorem partialY_paraboloid (x : ℝ²) : partialY (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 2 * x 1 :=
  partialY_separable (hasDerivAt_sq_real (x 0)) (hasDerivAt_sq_real (x 1))

/-- Second partial `∂_{xx}` of the paraboloid `x ↦ x₀² + x₁²`. -/
theorem partialXX_paraboloid (x : ℝ²) : partialXX (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 2 := by
  rw [partialXX_def, show partialX (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) =
      fun y : ℝ² ↦ 2 * y 0 + 0 * y 1 + 0 from funext fun y ↦ by rw [partialX_paraboloid]; ring,
    partialX_affine]

/-- Mixed second partial `∂_{xy}` of the paraboloid `x ↦ x₀² + x₁²`. -/
theorem partialXY_paraboloid (x : ℝ²) : partialXY (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 0 := by
  rw [partialXY_def, show partialX (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) =
      fun y : ℝ² ↦ 2 * y 0 + 0 * y 1 + 0 from funext fun y ↦ by rw [partialX_paraboloid]; ring,
    partialY_affine]

/-- Second partial `∂_{yy}` of the paraboloid `x ↦ x₀² + x₁²`. -/
theorem partialYY_paraboloid (x : ℝ²) : partialYY (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 2 := by
  rw [partialYY_def, show partialY (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) =
      fun y : ℝ² ↦ 0 * y 0 + 2 * y 1 + 0 from funext fun y ↦ by rw [partialY_paraboloid]; ring,
    partialY_affine]

/-- Exact minimal graph PDE value on the paraboloid `x ↦ x₀² + x₁²`:
`ℳ(u)(x) = 4 + 8 (x₀² + x₁²)` for all `x ∈ ℝ²`. -/
theorem minimalGraphOp_paraboloid (x : ℝ²) :
    minimalGraphOp (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x = 4 + 8 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [minimalGraphOp_def, partialX_paraboloid, partialY_paraboloid, partialXX_paraboloid,
    partialXY_paraboloid, partialYY_paraboloid]
  ring

/-- Uniform positive lower bound `4 ≤ ℳ(u)(x)` for the paraboloid `x ↦ x₀² + x₁²` everywhere on
`ℝ²`. -/
theorem four_le_minimalGraphOp_paraboloid (x : ℝ²) :
    4 ≤ minimalGraphOp (fun y : ℝ² ↦ y 0 ^ 2 + y 1 ^ 2) x := by
  rw [minimalGraphOp_paraboloid]
  linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The minimal graph operator on the paraboloid `x ↦ x₀² + x₁²` equals `4` at the origin. -/
theorem minimalGraphOp_paraboloid_zero : minimalGraphOp (fun x : ℝ² ↦ x 0 ^ 2 + x 1 ^ 2) 0 = 4 := by
  simpa using minimalGraphOp_paraboloid 0

/-- **Negative witness (Paraboloid on any nonempty domain)**: the paraboloid `x ↦ x₀² + x₁²` fails
to be a minimal graph on every nonempty subset `Ω ⊆ ℝ²`. -/
theorem not_isMinimalGraphOn_paraboloid_of_nonempty {Ω : Set ℝ²} (hΩ : Ω.Nonempty) :
    ¬ IsMinimalGraphOn (fun x : ℝ² ↦ x 0 ^ 2 + x 1 ^ 2) Ω := by
  intro h; rcases hΩ with ⟨x, hx⟩
  linarith [four_le_minimalGraphOp_paraboloid x, h.minimal_pde x hx]

/-- **Negative witness (Paraboloid on any domain containing `0`)**: the paraboloid `x ↦ x₀² + x₁²`
fails to be a minimal graph on any domain containing the origin. -/
theorem not_isMinimalGraphOn_paraboloid_of_zero_mem {Ω : Set ℝ²} (h0 : (0 : ℝ²) ∈ Ω) :
    ¬ IsMinimalGraphOn (fun x : ℝ² ↦ x 0 ^ 2 + x 1 ^ 2) Ω :=
  not_isMinimalGraphOn_paraboloid_of_nonempty ⟨0, h0⟩

/-- **Negative non-vacuity witness (Paraboloid)**: `x ↦ x₀² + x₁²` is not a minimal graph on
`Set.univ`. -/
theorem not_isMinimalGraphOn_paraboloid :
    ¬ IsMinimalGraphOn (fun x : ℝ² ↦ x 0 ^ 2 + x 1 ^ 2) Set.univ :=
  not_isMinimalGraphOn_paraboloid_of_nonempty Set.univ_nonempty

end MinimalSurface
