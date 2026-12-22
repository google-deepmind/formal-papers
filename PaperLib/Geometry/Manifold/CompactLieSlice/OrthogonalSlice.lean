module

public import PaperLib.Geometry.Manifold.CompactLieSlice.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Invariant Riemannian Metrics, Orthogonal Slice Subrepresentations, and Radial Ball Homeomorphisms

Under a smooth action of a compact finite-dimensional Lie group `G` on a boundaryless Hausdorff
second-countable finite-dimensional smooth manifold `X`, Haar averaging produces a smooth
`G`-invariant Riemannian metric (`Manifold.exists_invariant_contMDiffRiemannianMetric`). With
respect to any `G`-invariant Riemannian metric:

1. **Isometric action and exponential equivariance**: every `g : G` acts as a
   `TauCeti.RiemannianIsometry` (`Manifold.smulRiemannianIsometry`), intertwining
   `TauCeti.Manifold.riemannianExp` (`Manifold.riemannianExp_smul_eq` and
   `Manifold.riemannianExp_smul_eq_of_mem_stabilizer`).
2. **Orthogonal slice complement and subrepresentation**: the orthogonal complement
   `(orbitTangentSubspace IG IX G x)ᗮ` is `MulAction.stabilizer G x`-invariant, carries an
   isometric continuous representation `Manifold.orthogonalSubrepresentation`, and maps
   equivariantly and continuously linearly onto `Manifold.OrbitNormalSpace IG IX G x` via
   `Manifold.orthogonalEquivOrbitNormalSpace`.
3. **Equivariant radial ball homeomorphism**: any open ball `Metric.ball (0 : W) ε` (`0 < ε`) in a
   real seminormed space `W` is homeomorphic to `W` via `v ↦ (ε / (1 + ‖v‖)) • v`
   (`Manifold.radialBallHomeomorph`), commuting with every `ℝ`-linear norm-preserving map.

## Main declarations

- `Manifold.exists_invariant_contMDiffRiemannianMetric`.
- `Manifold.smulRiemannianIsometry`, `Manifold.smulRiemannianIsometry_apply`,
  `Manifold.mfderiv_smulRiemannianIsometry`.
- `Manifold.riemannianExp_smul_eq`, `Manifold.riemannianExp_smul_eq_of_mem_stabilizer`,
  `Manifold.inner_isotropyTangentRepresentation`,
  `Manifold.isotropyTangentRepresentation_mem_orthogonal_orbitTangentSubspace`,
  `Manifold.orthogonalSubrepresentation`, `Manifold.coe_orthogonalSubrepresentation_apply`,
  `Manifold.norm_orthogonalSubrepresentation_apply`,
  `Manifold.continuous_orthogonalSubrepresentation`.
- `Manifold.orthogonalEquivOrbitNormalSpace`, `Manifold.orthogonalEquivOrbitNormalSpace_apply`,
  `Manifold.orthogonalEquivOrbitNormalSpace_orthogonalSubrepresentation`,
  `Manifold.orthogonalEquivOrbitNormalSpace_symm_smul`.
- `Manifold.radialBallToFun_mem`, `Manifold.radialBallHomeomorph`,
  `Manifold.coe_radialBallHomeomorph_apply`, `Manifold.radialBallHomeomorph_symm_apply`,
  `Manifold.radialBallHomeomorph_zero`, `Manifold.coe_radialBallHomeomorph_map`.

## References

* Anton Ayzenberg, Dmitry Gugnin, *On actions of tori and quaternionic tori on products of
  spheres*, arXiv:2309.05611 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

open TauCeti TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Invariant Riemannian metrics -/

section InvariantMetric

/-- **Existence of smooth `G`-invariant Riemannian metrics.** Every smooth boundaryless Hausdorff
second-countable finite-dimensional manifold carrying a smooth action of a compact
finite-dimensional Lie group admits a smooth `G`-invariant Riemannian metric. -/
theorem exists_invariant_contMDiffRiemannianMetric
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G]
    (X : Type*) [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [T2Space X] [SecondCountableTopology X] [MulAction G X] [ContMDiffSMul IG IX ∞ G X] :
    ∃ g : Bundle.ContMDiffRiemannianMetric IX (⊤ : ℕ∞) EX (TangentSpace IX : X → Type _),
      ∀ (a : G) (y : X) (v w : TangentSpace IX y),
        g.inner (a • y) (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) =
          g.inner y v w := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have htop : (∞ : ℕ∞ω) + 1 = ∞ := by
    change ((⊤ : ℕ∞) : ℕ∞ω) + ((1 : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
    rw [← WithTop.coe_add, top_add]
  have : ContMDiffSMul IG IX (∞ + 1) G X :=
    htop ▸ (inferInstance : ContMDiffSMul IG IX ∞ G X)
  have : LocallyCompactSpace HX := IX.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace HX X
  obtain ⟨g₀⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := IX) (n := (⊤ : ℕ∞))
    (F := EX) (E := (TangentSpace IX : X → Type _))
  exact TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv IG g₀

end InvariantMetric

/-! ### Isometric action and exponential equivariance -/

section SmulIsometry

open Bundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [RiemannianBundle (fun y : X ↦ TangentSpace IX y)]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

/-- Under a `G`-invariant Riemannian metric on `X`, every group element `g : G` acts on `X` as a
smooth `RiemannianIsometry`. -/
@[expose] def smulRiemannianIsometry
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (g : G) : RiemannianIsometry IX IX X X where
  toDiffeomorph := Diffeomorph.smul IG IX ∞ g
  inner_mfderiv' y v w := hinv g y v w

@[simp]
theorem smulRiemannianIsometry_apply
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (g : G) (y : X) :
    smulRiemannianIsometry IG IX G hinv g y = g • y :=
  rfl

@[simp]
theorem mfderiv_smulRiemannianIsometry
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (g : G) (y : X) :
    mfderiv IX IX (smulRiemannianIsometry IG IX G hinv g) y = mfderiv IX IX (g • ·) y :=
  rfl

end SmulIsometry

/-! ### Orthogonal slice complement and subrepresentation -/

section OrthogonalSlice

open Bundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace IX y)]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

include IG in
omit [CompleteSpace EG] [LieGroup IG ∞ G] in
/-- Under a `G`-invariant Riemannian metric on a boundaryless Hausdorff manifold `X`, the
Riemannian exponential map is `G`-equivariant:
`g • riemannianExp IX X y v = riemannianExp IX X (g • y) (mfderiv IX IX (g • ·) y v)`. -/
theorem riemannianExp_smul_eq
    [IsContMDiffRiemannianBundle IX ∞ EX (fun y : X ↦ TangentSpace IX y)]
    [IX.Boundaryless] [T2Space X]
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (g : G) (y : X) (v : TangentSpace IX y) :
    g • riemannianExp IX X y v = riemannianExp IX X (g • y) (mfderiv IX IX (g • ·) y v) :=
  ((smulRiemannianIsometry IG IX G hinv g).riemannianExp_mfderiv y v).symm

omit [CompleteSpace EG] [LieGroup IG ∞ G] in
/-- For `h : MulAction.stabilizer G x`, `(h : G) • riemannianExp IX X x v` equals
`riemannianExp IX X x (isotropyTangentRepresentation IG IX G x h v)`. -/
theorem riemannianExp_smul_eq_of_mem_stabilizer
    [IsContMDiffRiemannianBundle IX ∞ EX (fun y : X ↦ TangentSpace IX y)]
    [IX.Boundaryless] [T2Space X]
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    {x : X} (h : MulAction.stabilizer G x) (v : TangentSpace IX x) :
    (h : G) • riemannianExp IX X x v =
      riemannianExp IX X x (isotropyTangentRepresentation IG IX G x h v) := by
  let w0 : EX := (isotropyTangentRepresentation IG IX G x h v : EX)
  have h1 := riemannianExp_smul_eq IG IX G hinv (h : G) x v
  have hw0 : (w0 : TangentSpace IX ((h : G) • x)) = mfderiv IX IX ((h : G) • ·) x v :=
    isotropyTangentRepresentation_apply_eq_mfderiv IG IX G x h v
  have h2 : riemannianExp IX X ((h : G) • x) (w0 : TangentSpace IX ((h : G) • x)) =
      riemannianExp IX X x (w0 : TangentSpace IX x) :=
    congrArg (fun p : X ↦ riemannianExp IX X p (w0 : TangentSpace IX p)) h.property
  conv_rhs at h1 => rw [← hw0]
  exact h1.trans h2

omit [CompleteSpace EG] [FiniteDimensional ℝ EX] [LieGroup IG ∞ G] [IsManifold IX ∞ X] in
/-- Under a `G`-invariant Riemannian metric, `isotropyTangentRepresentation IG IX G x h` preserves
the inner product on `TangentSpace IX x`. -/
theorem inner_isotropyTangentRepresentation
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    {x : X} (h : MulAction.stabilizer G x) (v w : TangentSpace IX x) :
    inner ℝ (isotropyTangentRepresentation IG IX G x h v)
      (isotropyTangentRepresentation IG IX G x h w) = inner ℝ v w := by
  let v0 : EX := (isotropyTangentRepresentation IG IX G x h v : EX)
  let w0 : EX := (isotropyTangentRepresentation IG IX G x h w : EX)
  have hv0 : (v0 : TangentSpace IX ((h : G) • x)) = mfderiv IX IX ((h : G) • ·) x v :=
    isotropyTangentRepresentation_apply_eq_mfderiv IG IX G x h v
  have hw0 : (w0 : TangentSpace IX ((h : G) • x)) = mfderiv IX IX ((h : G) • ·) x w :=
    isotropyTangentRepresentation_apply_eq_mfderiv IG IX G x h w
  have hbase : @inner ℝ (TangentSpace IX x) _
        (v0 : TangentSpace IX x) (w0 : TangentSpace IX x) =
      @inner ℝ (TangentSpace IX ((h : G) • x)) _
        (v0 : TangentSpace IX ((h : G) • x)) (w0 : TangentSpace IX ((h : G) • x)) :=
    congrArg (fun p : X ↦
      @inner ℝ (TangentSpace IX p) _ (v0 : TangentSpace IX p)
          (w0 : TangentSpace IX p)) h.property.symm
  conv_rhs at hbase => rw [hv0, hw0]
  exact hbase.trans (hinv (h : G) x v w)

/-- Under a `G`-invariant Riemannian metric, the orthogonal complement
`(orbitTangentSubspace IG IX G x)ᗮ` is preserved by `isotropyTangentRepresentation IG IX G x h`
for every `h : MulAction.stabilizer G x`. -/
theorem isotropyTangentRepresentation_mem_orthogonal_orbitTangentSubspace
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    {x : X} (h : MulAction.stabilizer G x) {w : TangentSpace IX x}
    (hw : w ∈ (orbitTangentSubspace IG IX G x)ᗮ) :
    isotropyTangentRepresentation IG IX G x h w ∈ (orbitTangentSubspace IG IX G x)ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  let u' : TangentSpace IX x := isotropyTangentRepresentation IG IX G x h⁻¹ u
  have hu' : u' ∈ orbitTangentSubspace IG IX G x :=
    isotropyTangentRepresentation_mem_orbitTangentSubspace IG IX G h⁻¹ hu
  have hcancel : isotropyTangentRepresentation IG IX G x h u' = u := by
    change (isotropyTangentRepresentation IG IX G x h)
      ((isotropyTangentRepresentation IG IX G x h⁻¹) u) = u
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [← hcancel, inner_isotropyTangentRepresentation IG IX G hinv h u' w]
  exact hw u' hu'

/-- The isometric subrepresentation of `MulAction.stabilizer G x` on the orthogonal slice subspace
`(orbitTangentSubspace IG IX G x)ᗮ` induced by a `G`-invariant Riemannian metric. -/
@[expose] def orthogonalSubrepresentation (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w) :
    ContRepresentation ℝ (MulAction.stabilizer G x) (orbitTangentSubspace IG IX G x)ᗮ :=
  (isotropyTangentRepresentation IG IX G x).subrepresentation
    (orbitTangentSubspace IG IX G x)ᗮ fun h _ hw ↦
      isotropyTangentRepresentation_mem_orthogonal_orbitTangentSubspace IG IX G hinv h hw

theorem orthogonalSubrepresentation_def (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w) :
    orthogonalSubrepresentation IG IX G x hinv =
      (isotropyTangentRepresentation IG IX G x).subrepresentation
        (orbitTangentSubspace IG IX G x)ᗮ fun h _ hw ↦
          isotropyTangentRepresentation_mem_orthogonal_orbitTangentSubspace IG IX G hinv h hw :=
  rfl

@[simp]
theorem coe_orthogonalSubrepresentation_apply (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (h : MulAction.stabilizer G x) (w : (orbitTangentSubspace IG IX G x)ᗮ) :
    ((orthogonalSubrepresentation IG IX G x hinv h w : (orbitTangentSubspace IG IX G x)ᗮ) :
      TangentSpace IX x) = isotropyTangentRepresentation IG IX G x h w := by
  rw [orthogonalSubrepresentation_def]
  exact ContRepresentation.coe_subrepresentation_apply h w

/-- Every element of `MulAction.stabilizer G x` acts by linear isometries on
`(orbitTangentSubspace IG IX G x)ᗮ`. -/
theorem norm_orthogonalSubrepresentation_apply (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (h : MulAction.stabilizer G x) (w : (orbitTangentSubspace IG IX G x)ᗮ) :
    ‖orthogonalSubrepresentation IG IX G x hinv h w‖ = ‖w‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_orthogonalSubrepresentation_apply,
    norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_isotropyTangentRepresentation IG IX G hinv h w w]

/-- Continuity of `orthogonalSubrepresentation IG IX G x hinv` in the group element. -/
theorem continuous_orthogonalSubrepresentation (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w) :
    Continuous (orthogonalSubrepresentation IG IX G x hinv) := by
  rw [orthogonalSubrepresentation_def]
  exact ContRepresentation.continuous_subrepresentation
    (continuous_isotropyTangentRepresentation IG IX G x)

/-- Under a Riemannian metric on `X`, restricting `mkOrbitNormal IG IX G x` to the orthogonal
complement `(orbitTangentSubspace IG IX G x)ᗮ` gives a continuous linear equivalence onto the
intrinsic normal space `OrbitNormalSpace IG IX G x`. -/
@[expose] def orthogonalEquivOrbitNormalSpace (x : X) :
    (orbitTangentSubspace IG IX G x)ᗮ ≃L[ℝ] OrbitNormalSpace IG IX G x :=
  let _ : T2Space (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) :=
    t2Space_quotient_orbitTangentSubspace IG IX G x
  let e : (orbitTangentSubspace IG IX G x)ᗮ ≃ₗ[ℝ]
      (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) :=
    ((orbitTangentSubspace IG IX G x).quotientEquivOfIsCompl
      (orbitTangentSubspace IG IX G x)ᗮ
      (orbitTangentSubspace IG IX G x).isCompl_orthogonal).symm
  e.toContinuousLinearEquiv.trans (orbitNormalSpaceEquivQuotient IG IX G x).symm

@[simp]
theorem orthogonalEquivOrbitNormalSpace_apply (x : X)
    (w : (orbitTangentSubspace IG IX G x)ᗮ) :
    orthogonalEquivOrbitNormalSpace IG IX G x w = mkOrbitNormal IG IX G x w := by
  apply (orbitNormalSpaceEquivQuotient IG IX G x).injective
  rw [orbitNormalSpaceEquivQuotient_mkOrbitNormal]
  dsimp only [orthogonalEquivOrbitNormalSpace, ContinuousLinearEquiv.trans_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [LinearEquiv.coe_toContinuousLinearEquiv']
  apply ((orbitTangentSubspace IG IX G x).quotientEquivOfIsCompl
    (orbitTangentSubspace IG IX G x)ᗮ
    (orbitTangentSubspace IG IX G x).isCompl_orthogonal).injective
  rw [LinearEquiv.apply_symm_apply,
    Submodule.quotientEquivOfIsCompl_apply_mk_right
      (orbitTangentSubspace IG IX G x).isCompl_orthogonal w]

/-- `orthogonalEquivOrbitNormalSpace` intertwines `orthogonalSubrepresentation` with the canonical
isotropy action on `OrbitNormalSpace IG IX G x`. -/
theorem orthogonalEquivOrbitNormalSpace_orthogonalSubrepresentation (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (h : MulAction.stabilizer G x) (w : (orbitTangentSubspace IG IX G x)ᗮ) :
    orthogonalEquivOrbitNormalSpace IG IX G x
        (orthogonalSubrepresentation IG IX G x hinv h w) =
      h • orthogonalEquivOrbitNormalSpace IG IX G x w := by
  rw [orthogonalEquivOrbitNormalSpace_apply, orthogonalEquivOrbitNormalSpace_apply,
    coe_orthogonalSubrepresentation_apply, smul_mkOrbitNormal]

/-- `orthogonalEquivOrbitNormalSpace.symm` intertwines the canonical isotropy action on
`OrbitNormalSpace IG IX G x` with `orthogonalSubrepresentation`. -/
theorem orthogonalEquivOrbitNormalSpace_symm_smul (x : X)
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (h : MulAction.stabilizer G x) (u : OrbitNormalSpace IG IX G x) :
    (orthogonalEquivOrbitNormalSpace IG IX G x).symm (h • u) =
      orthogonalSubrepresentation IG IX G x hinv h
        ((orthogonalEquivOrbitNormalSpace IG IX G x).symm u) := by
  apply (orthogonalEquivOrbitNormalSpace IG IX G x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    orthogonalEquivOrbitNormalSpace_orthogonalSubrepresentation,
    ContinuousLinearEquiv.apply_symm_apply]

end OrthogonalSlice

/-! ### Equivariant radial homeomorphism between a normed space and an open ball -/

section RadialBall

variable (W : Type*) [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The radial contraction `v ↦ (ε / (1 + ‖v‖)) • v` maps `W` into `Metric.ball (0 : W) ε`. -/
theorem radialBallToFun_mem {ε : ℝ} (hε : 0 < ε) (v : W) :
    (ε / (1 + ‖v‖)) • v ∈ Metric.ball (0 : W) ε := by
  have hpos : 0 < 1 + ‖v‖ := by positivity
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hpos.le)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  linarith

/-- The canonical radial homeomorphism `W ≃ₜ Metric.ball (0 : W) ε` (`0 < ε`) given by
`v ↦ (ε / (1 + ‖v‖)) • v` with inverse `u ↦ (1 / (ε - ‖u‖)) • u`. Commutes with every
`ℝ`-linear norm-preserving group action on `W`. -/
@[expose] def radialBallHomeomorph (ε : ℝ) (hε : 0 < ε) : W ≃ₜ Metric.ball (0 : W) ε where
  toFun v := ⟨(ε / (1 + ‖v‖)) • v, radialBallToFun_mem W hε v⟩
  invFun u := (1 / (ε - ‖(u : W)‖)) • (u : W)
  left_inv v := by
    have hpos : 0 < 1 + ‖v‖ := by positivity
    have hnorm : ‖(ε / (1 + ‖v‖)) • v‖ = ε * ‖v‖ / (1 + ‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hpos.le), div_mul_eq_mul_div]
    have hsub : ε - ε * ‖v‖ / (1 + ‖v‖) = ε / (1 + ‖v‖) := by
      field_simp [hpos.ne']
      ring
    dsimp only
    rw [hnorm, hsub, smul_smul]
    have hmul : 1 / (ε / (1 + ‖v‖)) * (ε / (1 + ‖v‖)) = 1 :=
      one_div_mul_cancel (div_ne_zero hε.ne' hpos.ne')
    rw [hmul, one_smul]
  right_inv u := Subtype.ext <| by
    have hu : ‖(u : W)‖ < ε := mem_ball_zero_iff.mp u.property
    have hsub_pos : 0 < ε - ‖(u : W)‖ := sub_pos.mpr hu
    have hnorm : ‖(1 / (ε - ‖(u : W)‖)) • (u : W)‖ = ‖(u : W)‖ / (ε - ‖(u : W)‖) := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hsub_pos.le), one_div_mul_eq_div]
    have hden : 1 + ‖(u : W)‖ / (ε - ‖(u : W)‖) = ε / (ε - ‖(u : W)‖) := by
      field_simp [hsub_pos.ne']
      ring
    dsimp only
    rw [hnorm, hden, smul_smul]
    have hmul : ε / (ε / (ε - ‖(u : W)‖)) * (1 / (ε - ‖(u : W)‖)) = 1 := by
      field_simp [hε.ne', hsub_pos.ne']
    rw [hmul, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.div (continuous_const.add continuous_norm) fun v ↦ ?_).smul
      continuous_id
    exact (by positivity : (0 : ℝ) < 1 + ‖v‖).ne'
  continuous_invFun := by
    refine (continuous_const.div
      (continuous_const.sub (continuous_norm.comp continuous_subtypeVal)) fun u ↦ ?_).smul
      continuous_subtypeVal
    exact (sub_pos.mpr (mem_ball_zero_iff.mp u.property)).ne'

variable {W}

@[simp]
theorem coe_radialBallHomeomorph_apply {ε : ℝ} (hε : 0 < ε) (v : W) :
    (radialBallHomeomorph W ε hε v : W) = (ε / (1 + ‖v‖)) • v :=
  rfl

@[simp]
theorem radialBallHomeomorph_symm_apply {ε : ℝ} (hε : 0 < ε) (u : Metric.ball (0 : W) ε) :
    (radialBallHomeomorph W ε hε).symm u = (1 / (ε - ‖(u : W)‖)) • (u : W) :=
  rfl

@[simp]
theorem radialBallHomeomorph_zero {ε : ℝ} (hε : 0 < ε) :
    radialBallHomeomorph W ε hε 0 = ⟨0, Metric.mem_ball_self hε⟩ := by
  ext
  simp

/-- Equivariance of `radialBallHomeomorph` under any `ℝ`-linear norm-preserving map `L : W → W`. -/
theorem coe_radialBallHomeomorph_map {ε : ℝ} (hε : 0 < ε) {L : W →ₗ[ℝ] W}
    (hL : ∀ v : W, ‖L v‖ = ‖v‖) (v : W) :
    (radialBallHomeomorph W ε hε (L v) : W) = L (radialBallHomeomorph W ε hε v) := by
  simp only [coe_radialBallHomeomorph_apply, hL, map_smul]

end RadialBall

end Manifold
