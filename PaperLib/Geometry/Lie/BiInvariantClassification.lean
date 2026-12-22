module

public import PaperLib.Geometry.Lie.BiInvariantSplitting

import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Milnor's Classification and Schur Uniqueness of Bi-Invariant Metrics on Connected Lie Groups

This module establishes the full geometric classification and uniqueness theory of bi-invariant
Riemannian metrics on connected finite-dimensional smooth real Lie groups:

1. **Bi-invariant Riemannian metrics & infinitesimal characterization**:
   `TauCeti.IsBiInvariantRiemannianMetric` packages left- and right-translation isometry of a
   smooth Riemannian metric `g` on a Lie group `G`, together with smooth Lie-group isomorphism
   `TauCeti.LieGroupEquiv` (and its automatic-smoothness bridge with `G ≃ₜ* G'`). On a connected
   Lie group, existence of a smooth bi-invariant metric is equivalent to existence of a symmetric
   positive-definite `Ad(G)`-invariant or `ad(𝔤)`-invariant bilinear form on `GroupLieAlgebra I G`.
2. **Milnor's Classification Theorem (Milnor 1976, Lemma 7.5)**:
   A connected finite-dimensional smooth real Lie group `G` admits a smooth bi-invariant Riemannian
   metric if and only if `G` is smoothly (equivalently, topologically) isomorphic as a Lie group to
   a product `K × Multiplicative V` of a compact finite-dimensional smooth real Lie group `K` and a
   finite-dimensional real vector group `Multiplicative V`.
3. **Geometric Schur Uniqueness & Reducible Counterexample**:
   On a connected smooth Lie group `G` carrying a smooth bi-invariant metric `g₀`, every smooth
   bi-invariant metric `g` on `G` is a positive scalar multiple of `g₀` if and only if every
   `g₀`-self-adjoint `ad`-equivariant endomorphism of `GroupLieAlgebra I G` is scalar. We pair this
   with a concrete `[Nontrivial]` counterexample on `Multiplicative (EuclideanSpace ℝ (Fin 2))`
   exhibiting two non-proportional smooth bi-invariant Riemannian metrics.

## Main declarations

* `TauCeti.IsBiInvariantRiemannianMetric`, `TauCeti.isBiInvariantRiemannianMetric_iff`,
  `TauCeti.isBiInvariantRiemannianMetric_leftInvariantMetric_iff`,
  `TauCeti.exists_isBiInvariantRiemannianMetric_iff_exists_posDef_lieInvariant`: bi-invariant
  metric predicate and equivalence with `Ad`-invariant / `ad`-invariant inner products.
* `TauCeti.LieGroupEquiv`, `TauCeti.LieGroupEquiv.ofContinuousMulEquiv`,
  `TauCeti.LieGroupEquiv.nonempty_iff_nonempty_continuousMulEquiv`: smooth Lie-group isomorphisms
  and automatic smoothness.
* `TauCeti.exists_isBiInvariantRiemannianMetric_of_compact_prod_vector`,
  `TauCeti.exists_isBiInvariantRiemannianMetric_iff_compact_prod_vector`: **Milnor's
  Classification Theorem (Lemma 7.5)** in both directions.
* `TauCeti.forall_isBiInvariantRiemannianMetric_exists_pos_smul_iff_isScalar`: geometric Schur
  uniqueness characterization for bi-invariant Riemannian metrics.
* `TauCeti.euclidean2BiInvariantMetric`, `TauCeti.euclidean2AnisotropicBiInvariantMetric`,
  `TauCeti.not_exists_smul_eq_euclidean2_biInvariant`: concrete `[Nontrivial]` negative witness
  showing non-uniqueness of bi-invariant metrics on `ℝ²`.
-/

@[expose] public section

open Bundle Manifold Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

noncomputable section

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Bi-Invariant Riemannian Metrics and Smooth Lie-Group Isomorphisms -/

section BiInvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A smooth Riemannian metric `g` on a Lie group `G` is *bi-invariant* if every left translation
`L_a` and every right translation `R_a` preserves the metric tensor on tangent spaces. -/
def IsBiInvariantRiemannianMetric [IsManifold I 1 G] {m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I m E (fun x : G ↦ TangentSpace I x)) : Prop :=
  (∀ (a x : G) (v w : TangentSpace I x),
    g.inner (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g.inner x v w) ∧
  (∀ (a x : G) (v w : TangentSpace I x),
    g.inner (x * a) (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = g.inner x v w)

/-- Definitional unfolding of `TauCeti.IsBiInvariantRiemannianMetric`. -/
theorem isBiInvariantRiemannianMetric_def [IsManifold I 1 G] {m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I m E (fun x : G ↦ TangentSpace I x)) :
    IsBiInvariantRiemannianMetric g =
      ((∀ (a x : G) (v w : TangentSpace I x),
        g.inner (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g.inner x v w) ∧
      (∀ (a x : G) (v w : TangentSpace I x),
        g.inner (x * a) (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = g.inner x v w)) :=
  rfl

/-- Characterization of `TauCeti.IsBiInvariantRiemannianMetric`. -/
@[simp, grind =]
theorem isBiInvariantRiemannianMetric_iff [IsManifold I 1 G] {m : ℕ∞ω}
    {g : ContMDiffRiemannianMetric I m E (fun x : G ↦ TangentSpace I x)} :
    IsBiInvariantRiemannianMetric g ↔
      (∀ (a x : G) (v w : TangentSpace I x),
        g.inner (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g.inner x v w) ∧
      (∀ (a x : G) (v w : TangentSpace I x),
        g.inner (x * a) (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = g.inner x v w) :=
  Iff.rfl

/-- Left-invariant metrics satisfy `g.inner x (X_u x) (X_v x) = g.inner 1 u v`. -/
theorem IsBiInvariantRiemannianMetric.inner_mulInvariantVectorField [ContMDiffMul I 1 G]
    {m : ℕ∞ω} {g : ContMDiffRiemannianMetric I m E (fun x : G ↦ TangentSpace I x)}
    (hg : IsBiInvariantRiemannianMetric g) (x : G) (u v : GroupLieAlgebra I G) :
    g.inner x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = g.inner 1 u v := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply u x,
    GroupLieAlgebra.mulInvariantVectorField_apply v x]
  have hbase (y : G) (hy : y = x) (a b : E) : g.inner y a b = g.inner x a b := by
    subst hy; rfl
  exact (hbase (x * 1) (mul_one x) _ _).symm.trans (hg.1 x 1 u v)

/-- The inner product at the identity of a bi-invariant Riemannian metric is `Ad(G)`-invariant. -/
theorem IsBiInvariantRiemannianMetric.adjoint_invariant [LieGroup I 1 G]
    {m : ℕ∞ω} {g : ContMDiffRiemannianMetric I m E (fun x : G ↦ TangentSpace I x)}
    (hg : IsBiInvariantRiemannianMetric g) (a : G) (u v : GroupLieAlgebra I G) :
    g.inner 1 (Lie.adjointContinuousLinearMap (I := I) a u)
      (Lie.adjointContinuousLinearMap (I := I) a v) = g.inner 1 u v := by
  have hR := hg.2 a⁻¹ 1 u v
  have hL := hg.1 a ((1 : G) * a⁻¹)
    (mfderiv I I (· * a⁻¹) 1 u) (mfderiv I I (· * a⁻¹) 1 v)
  have hfun : (Lie.conjDiffeomorph (I := I) (n := 1) a : G → G) =
      (a * ·) ∘ (· * a⁻¹) := by
    funext y; simp [mul_assoc]
  have hchain := mfderiv_comp (I := I) (I' := I) (I'' := I) (f := (· * a⁻¹)) (g := (a * ·)) (1 : G)
    (contMDiff_mul_left.mdifferentiable one_ne_zero _)
    (contMDiff_mul_right.mdifferentiable one_ne_zero _)
  have hcong : mfderiv I I (Lie.conjDiffeomorph (I := I) (n := 1) a) 1 =
      mfderiv I I ((a * ·) ∘ (· * a⁻¹)) 1 := by
    rw [hfun]
  have had_eq (w : GroupLieAlgebra I G) :
      @Eq E (Lie.adjointContinuousLinearMap (I := I) a w)
        (mfderiv I I (a * ·) (1 * a⁻¹) (mfderiv I I (· * a⁻¹) 1 w)) := by
    rw [Lie.adjointContinuousLinearMap_apply]
    have h1 := congrArg (fun L ↦ L w) (hcong.trans hchain)
    have h2 : @Eq E ((mfderiv I I (Lie.conjDiffeomorph (I := I) (n := 1) a) 1) w)
        ((mfderiv I I (a * ·) (1 * a⁻¹) ∘L mfderiv I I (· * a⁻¹) 1) w) := h1
    exact h2
  have hbase (y : G) (hy : y = 1) (a₁ a₂ : E) : g.inner y a₁ a₂ = g.inner 1 a₁ a₂ := by
    subst hy; rfl
  have hL_eq :
      g.inner 1 (Lie.adjointContinuousLinearMap (I := I) a u)
          (Lie.adjointContinuousLinearMap (I := I) a v) =
        g.inner (a * ((1 : G) * a⁻¹))
          (mfderiv I I (a * ·) ((1 : G) * a⁻¹) (mfderiv I I (· * a⁻¹) 1 u))
          (mfderiv I I (a * ·) ((1 : G) * a⁻¹) (mfderiv I I (· * a⁻¹) 1 v)) := by
    refine Eq.trans ?_ (hbase (a * ((1 : G) * a⁻¹)) (by simp) _ _).symm
    rw [had_eq u, had_eq v]
  exact hL_eq.trans (hL.trans hR)

/-- Every bi-invariant metric on a finite-dimensional smooth Lie group coincides with the
left-invariant extension of its inner product at the identity. -/
theorem IsBiInvariantRiemannianMetric.eq_leftInvariantMetric [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : IsBiInvariantRiemannianMetric g) :
    g = leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
      (g.inner 1) (g.symm 1) (g.pos 1) :=
  TauCeti.eq_leftInvariantMetric (by simp) (g.inner 1) (g.symm 1) (g.pos 1) g
    (fun x u v ↦ hg.inner_mulInvariantVectorField x u v)

/-- The left-invariant metric induced by a symmetric positive-definite bilinear form `b` on `T₁ G`
is bi-invariant if and only if `b` is `Ad(G)`-invariant. -/
theorem isBiInvariantRiemannianMetric_leftInvariantMetric_iff [FiniteDimensional ℝ E]
    [LieGroup I ∞ G]
    (b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    IsBiInvariantRiemannianMetric
      (leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b hsymm hpos) ↔
      ∀ (a : G) (u v : GroupLieAlgebra I G),
        b (Lie.adjointContinuousLinearMap (I := I) a u)
          (Lie.adjointContinuousLinearMap (I := I) a v) = b u v := by
  refine ⟨fun h a u v ↦ ?_, fun had ↦
    ⟨leftInvariantMetric_inner_mfderiv_mul_left (by simp) b hsymm hpos,
      leftInvariantMetric_inner_mfderiv_mul_right (by simp) b hsymm hpos had⟩⟩
  simpa only [leftInvariantMetric_inner_one] using h.adjoint_invariant a u v

/-- A finite-dimensional smooth Lie group admits a smooth bi-invariant Riemannian metric if and
only if its tangent Lie algebra admits a symmetric positive-definite `Ad(G)`-invariant bilinear
form. -/
theorem exists_isBiInvariantRiemannianMetric_iff_exists_posDef_adjoint_invariant
    [FiniteDimensional ℝ E] [LieGroup I ∞ G] :
    (∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
        IsBiInvariantRiemannianMetric g) ↔
      ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
        B.IsSymm ∧ B.toQuadraticMap.PosDef ∧
          ∀ (a : G) (u v : GroupLieAlgebra I G),
            B (Lie.adjointContinuousLinearMap (I := I) a u)
              (Lie.adjointContinuousLinearMap (I := I) a v) = B u v := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(g.inner 1).toBilinForm,
      LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ g.symm 1 u v,
      fun u hu ↦ g.pos 1 u hu,
      fun a u v ↦ hg.adjoint_invariant a u v⟩
  · rintro ⟨B, hsymm, hpos, had⟩
    let b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ := B.toContinuousBilinearMap
    have hbsymm : ∀ u v, b u v = b v u := fun u v ↦ by
      simpa only [b, LinearMap.toContinuousBilinearMap_apply] using hsymm.eq u v
    have hbpos : ∀ u, u ≠ 0 → 0 < b u u := fun u hu ↦ by
      change 0 < B.toQuadraticMap u
      exact hpos u hu
    refine ⟨leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b hbsymm hbpos,
      (isBiInvariantRiemannianMetric_leftInvariantMetric_iff b hbsymm hbpos).mpr fun a u v ↦ ?_⟩
    simpa only [b, LinearMap.toContinuousBilinearMap_apply] using had a u v

/-- On a connected finite-dimensional smooth real Lie group `G`, existence of a smooth bi-invariant
Riemannian metric is equivalent to existence of a symmetric positive-definite `ad`-invariant
bilinear form on `GroupLieAlgebra I G`. -/
theorem exists_isBiInvariantRiemannianMetric_iff_exists_posDef_lieInvariant
    [FiniteDimensional ℝ E] [LieGroup I ∞ G] [PreconnectedSpace G] :
    (∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
        IsBiInvariantRiemannianMetric g) ↔
      ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
        B.IsSymm ∧ B.toQuadraticMap.PosDef ∧ B.lieInvariant (GroupLieAlgebra I G) := by
  rw [exists_isBiInvariantRiemannianMetric_iff_exists_posDef_adjoint_invariant]
  refine ⟨fun ⟨B, hs, hp, had⟩ ↦ ⟨B, hs, hp, ?_⟩, fun ⟨B, hs, hp, hinv⟩ ↦ ⟨B, hs, hp, ?_⟩⟩
  · have h := (Lie.lieInvariant_iff_adjoint_invariant
      (b := B.toContinuousBilinearMap)).mpr fun a u v ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using had a u v
    intro x y z
    simpa only [ContinuousLinearMap.toBilinForm_apply,
      LinearMap.toContinuousBilinearMap_apply] using h x y z
  · have h := (Lie.lieInvariant_iff_adjoint_invariant
      (b := B.toContinuousBilinearMap)).mp fun x y z ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply,
        LinearMap.toContinuousBilinearMap_apply] using hinv x y z
    intro a u v
    simpa only [LinearMap.toContinuousBilinearMap_apply] using h a u v

end BiInvariantMetric

section LieGroupEquiv

/-- A *smooth Lie group isomorphism* between two Lie groups `G` and `G'`: a group isomorphism
whose forward and inverse maps are `C^∞`. -/
structure LieGroupEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    (G G' : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] extends G ≃* G' where
  /-- The forward map is smooth. -/
  contMDiff_toFun : ContMDiff I I' ∞ toEquiv
  /-- The inverse map is smooth. -/
  contMDiff_invFun : ContMDiff I' I ∞ toEquiv.symm

namespace LieGroupEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']

instance : EquivLike (LieGroupEquiv I I' G G') G G' where
  coe e := e.toMulEquiv
  inv e := e.toMulEquiv.symm
  left_inv e := e.toMulEquiv.left_inv
  right_inv e := e.toMulEquiv.right_inv
  coe_injective' := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ h _
    congr 1
    exact DFunLike.coe_injective h

instance : MulEquivClass (LieGroupEquiv I I' G G') G G' where
  map_mul e := e.toMulEquiv.map_mul

/-- Extensionality for smooth Lie group isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : LieGroupEquiv I I' G G'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext _ _ h

/-- The underlying smooth diffeomorphism of a Lie group isomorphism. -/
def toDiffeomorph (e : LieGroupEquiv I I' G G') : Diffeomorph I I' G G' ∞ where
  toEquiv := e.toEquiv
  contMDiff_toFun := e.contMDiff_toFun
  contMDiff_invFun := e.contMDiff_invFun

/-- The underlying topological group isomorphism of a Lie group isomorphism. -/
def toContinuousMulEquiv (e : LieGroupEquiv I I' G G') : G ≃ₜ* G' where
  toMulEquiv := e.toMulEquiv
  continuous_toFun := e.contMDiff_toFun.continuous
  continuous_invFun := e.contMDiff_invFun.continuous

/-- The inverse of a smooth Lie group isomorphism. -/
def symm (e : LieGroupEquiv I I' G G') : LieGroupEquiv I' I G' G where
  toMulEquiv := e.toMulEquiv.symm
  contMDiff_toFun := e.contMDiff_invFun
  contMDiff_invFun := e.contMDiff_toFun

/-- The identity Lie group isomorphism. -/
def refl {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
    (G₀ : Type*) [TopologicalSpace G₀] [ChartedSpace H₀ G₀] [Group G₀] :
    LieGroupEquiv I₀ I₀ G₀ G₀ where
  toMulEquiv := MulEquiv.refl G₀
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

/-- Composition of smooth Lie group isomorphisms. -/
def trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    (e₁ : LieGroupEquiv I I' G G') (e₂ : LieGroupEquiv I' I'' G' G'') :
    LieGroupEquiv I I'' G G'' where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  contMDiff_toFun := e₂.contMDiff_toFun.comp e₁.contMDiff_toFun
  contMDiff_invFun := e₁.contMDiff_invFun.comp e₂.contMDiff_invFun

@[simp]
theorem refl_apply (x : G) : refl I G x = x := rfl

@[simp]
theorem symm_apply_apply (e : LieGroupEquiv I I' G G') (x : G) : e.symm (e x) = x :=
  e.toMulEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : LieGroupEquiv I I' G G') (y : G') : e (e.symm y) = y :=
  e.toMulEquiv.apply_symm_apply y

@[simp]
theorem trans_apply {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    (e₁ : LieGroupEquiv I I' G G') (e₂ : LieGroupEquiv I' I'' G' G'') (x : G) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- **Automatic smoothness for topological Lie group isomorphisms.** Every topological group
isomorphism `G ≃ₜ* G'` between finite-dimensional smooth real Lie groups is automatically a smooth
Lie group isomorphism (`TauCeti.Lie.contMDiff_of_continuous_monoidHom`). -/
def ofContinuousMulEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup I' ∞ G'] (e : G ≃ₜ* G') : LieGroupEquiv I I' G G' where
  toMulEquiv := e.toMulEquiv
  contMDiff_toFun := Lie.contMDiff_of_continuous_monoidHom e e.continuous
  contMDiff_invFun := Lie.contMDiff_of_continuous_monoidHom e.symm e.symm.continuous

@[simp]
theorem ofContinuousMulEquiv_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup I' ∞ G'] (e : G ≃ₜ* G') (x : G) :
    ofContinuousMulEquiv (I := I) (I' := I') e x = e x := rfl

@[simp]
theorem ofContinuousMulEquiv_symm_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup I' ∞ G'] (e : G ≃ₜ* G') (y : G') :
    (ofContinuousMulEquiv (I := I) (I' := I') e).symm y = e.symm y := rfl

/-- Two finite-dimensional smooth real Lie groups are smoothly isomorphic if and only if they are
isomorphic as topological groups. -/
theorem nonempty_iff_nonempty_continuousMulEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [LieGroup I ∞ G] [LieGroup I' ∞ G'] :
    Nonempty (LieGroupEquiv I I' G G') ↔ Nonempty (G ≃ₜ* G') :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toContinuousMulEquiv⟩, fun ⟨e⟩ ↦ ⟨ofContinuousMulEquiv e⟩⟩

/-- Pulling back a bi-invariant Riemannian metric along a smooth Lie group isomorphism produces
a bi-invariant Riemannian metric. -/
theorem isBiInvariant_pullback [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [LieGroup I' ∞ G'] (e : LieGroupEquiv I I' G G')
    {g' : ContMDiffRiemannianMetric I' ∞ E' (fun y : G' ↦ TangentSpace I' y)}
    (hg' : IsBiInvariantRiemannianMetric g') :
    let hinj : ∀ x : G, Function.Injective (mfderiv I I' e x) := fun x ↦ by
      have hcoe :
          ((e.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x :
              TangentSpace I x ≃L[ℝ] TangentSpace I' (e.toDiffeomorph x)) :
            TangentSpace I x →L[ℝ] TangentSpace I' (e.toDiffeomorph x)) =
            mfderiv I I' (e.toDiffeomorph : G → G') x :=
        e.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)
      change Function.Injective (mfderiv I I' (e.toDiffeomorph : G → G') x)
      rw [← hcoe]
      exact (e.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective
    IsBiInvariantRiemannianMetric
      (g'.pullback e (e.contMDiff_toFun.of_le (by simp)) hinj) := by
  intro hinj
  have hcomp_left (a x : G) (v : TangentSpace I x) :
      mfderiv I I' e (a * x) (mfderiv I I (a * ·) x v) =
        mfderiv I' I' (e a * ·) (e x) (mfderiv I I' e x v) := by
    have hfun : (e : G → G') ∘ (a * ·) = (e a * ·) ∘ (e : G → G') :=
      funext fun y ↦ map_mul e a y
    have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I') (f := (a * ·)) (g := (e : G → G')) x
      (e.contMDiff_toFun.mdifferentiable (by simp) (a * x))
      ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiable (by simp) x)
    have h2 := mfderiv_comp (I := I) (I' := I') (I'' := I') (f := (e : G → G')) (g := (e a * ·)) x
      ((contMDiff_mul_left (I := I') (n := ∞) (a := e a)).mdifferentiable (by simp) (e x))
      (e.contMDiff_toFun.mdifferentiable (by simp) x)
    have hcong : mfderiv I I' ((e : G → G') ∘ (a * ·)) x =
        mfderiv I I' ((e a * ·) ∘ (e : G → G')) x := by
      rw [hfun]
    have heq0 := congrArg (fun L ↦ L v) ((h1.symm.trans hcong).trans h2)
    have heq :
        @Eq E' (mfderiv I I' (e : G → G') (a * x) (mfderiv I I (a * ·) x v))
          (mfderiv I' I' (e a * ·) (e x) (mfderiv I I' e x v)) := heq0
    exact heq
  have hcomp_right (a x : G) (v : TangentSpace I x) :
      mfderiv I I' e (x * a) (mfderiv I I (· * a) x v) =
        mfderiv I' I' (· * e a) (e x) (mfderiv I I' e x v) := by
    have hfun : (e : G → G') ∘ (· * a) = (· * e a) ∘ (e : G → G') :=
      funext fun y ↦ map_mul e y a
    have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I') (f := (· * a)) (g := (e : G → G')) x
      (e.contMDiff_toFun.mdifferentiable (by simp) (x * a))
      ((contMDiff_mul_right (I := I) (n := ∞) (a := a)).mdifferentiable (by simp) x)
    have h2 := mfderiv_comp (I := I) (I' := I') (I'' := I') (f := (e : G → G')) (g := (· * e a)) x
      ((contMDiff_mul_right (I := I') (n := ∞) (a := e a)).mdifferentiable (by simp) (e x))
      (e.contMDiff_toFun.mdifferentiable (by simp) x)
    have hcong : mfderiv I I' ((e : G → G') ∘ (· * a)) x =
        mfderiv I I' ((· * e a) ∘ (e : G → G')) x := by
      rw [hfun]
    have heq0 := congrArg (fun L ↦ L v) ((h1.symm.trans hcong).trans h2)
    have heq :
        @Eq E' (mfderiv I I' (e : G → G') (x * a) (mfderiv I I (· * a) x v))
          (mfderiv I' I' (· * e a) (e x) (mfderiv I I' e x v)) := heq0
    exact heq
  constructor
  · intro a x v w
    rw [g'.pullback_inner, g'.pullback_inner, hcomp_left a x v, hcomp_left a x w,
      map_mul e a x, hg'.1 (e a) (e x)]
  · intro a x v w
    rw [g'.pullback_inner, g'.pullback_inner, hcomp_right a x v, hcomp_right a x w,
      map_mul e x a, hg'.2 (e a) (e x)]

end LieGroupEquiv

end LieGroupEquiv

/-! ### 2. Milnor's Classification Theorem (Milnor 1976, Lemma 7.5) -/

section MilnorClassification

/-- Any finite-dimensional real normed vector space carries a symmetric positive-definite real
bilinear form (obtained by transporting the standard Euclidean inner product via a basis). -/
private theorem exists_posDef_bilinForm_of_finiteDimensional (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ B.toQuadraticMap.PosDef := by
  let b := Module.finBasis ℝ V
  let B : LinearMap.BilinForm ℝ V :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i, b.repr x i * b.repr y i
          map_add' := fun y z ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by simp [map_smul, mul_left_comm, Finset.mul_sum] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ LinearMap.ext fun z ↦ by
        simp [map_smul, mul_assoc, Finset.mul_sum] }
  refine ⟨B, LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change ∑ i, b.repr x i * b.repr y i = ∑ i, b.repr y i * b.repr x i
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · change 0 < ∑ i, b.repr x i * b.repr x i
    have hne : ∃ i, b.repr x i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply b.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (b.repr x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- **Reverse direction of Milnor's Classification Theorem.** Every product `K × Multiplicative V`
of a compact finite-dimensional smooth real Lie group `K` and a finite-dimensional real vector
space `V` admits a smooth bi-invariant Riemannian metric; consequently, any smooth Lie group `G`
isomorphic to `K × Multiplicative V` admits a smooth bi-invariant Riemannian metric. -/
theorem exists_isBiInvariantRiemannianMetric_of_compact_prod_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
    {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup IK ∞ K]
    [CompactSpace K]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : LieGroupEquiv I (IK.prod 𝓘(ℝ, V)) G (K × Multiplicative V)) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
      IsBiInvariantRiemannianMetric g := by
  let _ : T2Space K := IK.t2Space_of_lieGroup ∞
  let _ : IsNormableSpace ℝ (GroupLieAlgebra IK K) := inferInstanceAs (IsNormableSpace ℝ EK)
  let _ : IsNormableSpace ℝ (GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :=
    inferInstanceAs (IsNormableSpace ℝ (EK × V))
  obtain ⟨bK, hKsymm, hKpos, hKad⟩ :=
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IK) (G := K)
  obtain ⟨BV, hVsymm, hVpos⟩ := exists_posDef_bilinForm_of_finiteDimensional V
  let bV : V →L[ℝ] V →L[ℝ] ℝ := BV.toContinuousBilinearMap
  -- Combine `bK` and `bV` into a symmetric positive-definite `Ad`-invariant form on `T₁(K × V)`.
  let cProd := tangentSpaceCastModel (IK.prod 𝓘(ℝ, V)) (1 : K × Multiplicative V)
  let cK := tangentSpaceCastModel IK (1 : K)
  let pK : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V) →L[ℝ] GroupLieAlgebra IK K :=
    cK.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ EK V).comp cProd.toContinuousLinearMap)
  let pV : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V) →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ EK V).comp cProd.toContinuousLinearMap
  let bProdBilin :
      LinearMap.BilinForm ℝ (GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :=
    (LinearMap.compl₁₂ bK.toBilinForm pK.toLinearMap pK.toLinearMap) +
      (LinearMap.compl₁₂ BV pV.toLinearMap pV.toLinearMap)
  let bProd : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V) →L[ℝ]
      GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V) →L[ℝ] ℝ :=
    bProdBilin.toContinuousBilinearMap
  have hbProd_apply (u v : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
      bProd u v = bK (pK u) (pK v) + bV (pV u) (pV v) := rfl
  have hpK_eq (u : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
      pK u = u.1 := rfl
  have hpV_eq (u : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
      pV u = u.2 := rfl
  have hbProd_symm (u v : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
      bProd u v = bProd v u := by
    rw [hbProd_apply, hbProd_apply, hKsymm (pK u) (pK v)]
    have hV : bV (pV u) (pV v) = bV (pV v) (pV u) := by
      simpa only [bV, LinearMap.toContinuousBilinearMap_apply] using hVsymm.eq (pV u) (pV v)
    rw [hV]
  have hbProd_pos (u : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) (hu : u ≠ 0) :
      0 < bProd u u := by
    rw [hbProd_apply]
    have hKnn : 0 ≤ bK (pK u) (pK u) := by
      by_cases h1 : pK u = 0
      · simp [h1]
      · exact (hKpos (pK u) h1).le
    have hVnn : 0 ≤ bV (pV u) (pV u) := by
      by_cases h2 : pV u = 0
      · simp [h2]
      · exact (by change 0 < BV (pV u) (pV u); exact hVpos (pV u) h2 : 0 < bV (pV u) (pV u)).le
    by_cases h1 : pK u = 0
    · have h2 : pV u ≠ 0 := by
        intro h2
        apply hu
        apply cProd.injective
        ext
        · change cK (pK u) = 0
          rw [h1, map_zero]
        · exact h2
      have h2p : 0 < bV (pV u) (pV u) := by
        change 0 < BV (pV u) (pV u)
        exact hVpos (pV u) h2
      have hK0 : bK (pK u) (pK u) = 0 := by simp [h1]
      linarith
    · linarith [hKpos (pK u) h1]
  have hbProd_ad (p : K × Multiplicative V)
      (u v : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
      bProd (Lie.adjointContinuousLinearMap (I := IK.prod 𝓘(ℝ, V)) p u)
        (Lie.adjointContinuousLinearMap (I := IK.prod 𝓘(ℝ, V)) p v) = bProd u v := by
    -- Conjugation on `K × Multiplicative V` acts as `conj p.1` on the first factor and `id` on
    -- the abelian second factor.
    have had_fst (w : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
        pK (Lie.adjointContinuousLinearMap (I := IK.prod 𝓘(ℝ, V)) p w) =
          Lie.adjointContinuousLinearMap (I := IK) p.1 (pK w) := by
      have hnat :=
        (MonoidHom.fst K (Multiplicative V)).groupLieAlgebraMap_adjointContinuousLinearMap
          (J := IK.prod 𝓘(ℝ, V)) (I := IK) p w
      have hmap (z : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
          (MonoidHom.fst K (Multiplicative V)).groupLieAlgebraMap (IK.prod 𝓘(ℝ, V)) IK z =
            pK z := by
        rw [MonoidHom.groupLieAlgebraMap_apply]
        change mfderiv (IK.prod 𝓘(ℝ, V)) IK (@Prod.fst K (Multiplicative V)) 1 z = pK z
        rw [mfderiv_fst]
        rfl
      rwa [hmap, hmap] at hnat
    have had_snd (w : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
        pV (Lie.adjointContinuousLinearMap (I := IK.prod 𝓘(ℝ, V)) p w) = pV w := by
      have hnat :=
        (MonoidHom.snd K (Multiplicative V)).groupLieAlgebraMap_adjointContinuousLinearMap
          (J := IK.prod 𝓘(ℝ, V)) (I := 𝓘(ℝ, V)) p w
      have hmap (z : GroupLieAlgebra (IK.prod 𝓘(ℝ, V)) (K × Multiplicative V)) :
          (MonoidHom.snd K (Multiplicative V)).groupLieAlgebraMap
            (IK.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) z = pV z := by
        rw [MonoidHom.groupLieAlgebraMap_apply]
        change mfderiv (IK.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) (@Prod.snd K (Multiplicative V)) 1 z = pV z
        rw [mfderiv_snd]
        rfl
      have htriv (x : GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V)) :
          Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, V)) p.2 x = x := by
        rw [Lie.adjointContinuousLinearMap_apply]
        have hfun : (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) p.2 :
            Multiplicative V → Multiplicative V) = id := funext fun y ↦ by
          rw [Lie.conjDiffeomorph_apply, mul_comm p.2 y, mul_inv_cancel_right, id_eq]
        have hcong : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
            (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) p.2) 1 =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) id 1 := by
          rw [hfun]
        have hL1 := congrArg (fun L ↦ L x) (hcong.trans mfderiv_id)
        have hL2 : @Eq V ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
            (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) p.2) 1) x) x := hL1
        exact hL2
      rw [hmap, hmap] at hnat
      exact hnat.trans (htriv (pV w))
    rw [hbProd_apply, hbProd_apply, had_fst u, had_fst v, had_snd u, had_snd v,
      hKad p.1 (pK u) (pK v)]
  let gProd := leftInvariantMetric (I := IK.prod 𝓘(ℝ, V)) (G := K × Multiplicative V)
    (m := ∞) (n := ∞) (by simp) bProd hbProd_symm hbProd_pos
  have hgProd_bi : IsBiInvariantRiemannianMetric gProd :=
    (isBiInvariantRiemannianMetric_leftInvariantMetric_iff bProd hbProd_symm hbProd_pos).mpr
      hbProd_ad
  let hinj : ∀ x : G, Function.Injective (mfderiv I (IK.prod 𝓘(ℝ, V)) e x) := fun x ↦ by
    have hcoe :
        ((e.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x :
            TangentSpace I x ≃L[ℝ] TangentSpace (IK.prod 𝓘(ℝ, V)) (e.toDiffeomorph x)) :
          TangentSpace I x →L[ℝ] TangentSpace (IK.prod 𝓘(ℝ, V)) (e.toDiffeomorph x)) =
          mfderiv I (IK.prod 𝓘(ℝ, V)) (e.toDiffeomorph : G → K × Multiplicative V) x :=
      e.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)
    change Function.Injective
      (mfderiv I (IK.prod 𝓘(ℝ, V)) (e.toDiffeomorph : G → K × Multiplicative V) x)
    rw [← hcoe]
    exact (e.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨gProd.pullback e (e.contMDiff_toFun.of_le (by simp)) hinj,
    e.isBiInvariant_pullback hgProd_bi⟩

/-- **Classification of connected Lie groups admitting a bi-invariant Riemannian metric**: a
connected finite-dimensional smooth real Lie group `G` admits a smooth bi-invariant Riemannian
metric if and only if `G` is smoothly isomorphic as a Lie group to a product
`K × Multiplicative V`, where `K` is a compact finite-dimensional smooth real Lie group and `V` is
a finite-dimensional real normed vector space. -/
theorem exists_isBiInvariantRiemannianMetric_iff_compact_prod_vector.{u_E, u_H, u_G}
    {E : Type u_E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u_H} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type u_G} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [ConnectedSpace G] :
    (∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
        IsBiInvariantRiemannianMetric g) ↔
      ∃ (K : Type u_G) (_ : TopologicalSpace K) (_ : Group K)
        (EK : Type u_G) (_ : NormedAddCommGroup EK) (_ : NormedSpace ℝ EK)
        (_ : FiniteDimensional ℝ EK)
        (HK : Type u_G) (_ : TopologicalSpace HK) (IK : ModelWithCorners ℝ EK HK)
        (_ : ChartedSpace HK K) (_ : LieGroup IK ∞ K) (_ : CompactSpace K)
        (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (_ : FiniteDimensional ℝ V),
        Nonempty (LieGroupEquiv I (IK.prod 𝓘(ℝ, V)) G (K × Multiplicative V)) := by
  constructor
  · intro hbi
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let _ : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
    let _ : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace H G
    let _ : SemilocallySimplyConnectedSpace G := I.semilocallySimplyConnectedSpace G
    let _ : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
    -- 1. Extract an `ad`-invariant inner product on `GroupLieAlgebra I G` and transport it to
    --    the simply connected universal cover `Gt := UniversalCover (1 : G)`.
    obtain ⟨B, hsymm, hpos, hinv⟩ :=
      exists_isBiInvariantRiemannianMetric_iff_exists_posDef_lieInvariant.mp hbi
    let Gt := UniversalCover (1 : G)
    let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    let eGt := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := Gt)
      BoundarylessManifold.isInteriorPoint
    let eCov : GroupLieAlgebra I Gt ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
      eGt.symm.trans ((UniversalCover.lieEquivProjHom I G).trans eG)
    let BGt : LinearMap.BilinForm ℝ (GroupLieAlgebra I Gt) :=
      B.compl₁₂ eCov.toLinearMap eCov.toLinearMap
    have hBGt_symm : BGt.IsSymm := hsymm.compl₁₂ eCov.toLinearMap
    have hBGt_pos : BGt.toQuadraticMap.PosDef :=
      B.posDef_toQuadraticMap_compl₁₂ hpos eCov.toLinearMap eCov.injective
    have hBGt_inv : BGt.lieInvariant (GroupLieAlgebra I Gt) := hinv.compl₁₂ eCov.toLieHom
    -- 2. Split the simply connected cover `Gt ≃ₜ* K₀ × Multiplicative Z` with `K₀` compact and
    --    `Finite (Subgroup.center K₀)`.
    obtain ⟨K₀, _, _, EK₀, _, _, _, _, _, _, _, _, Z, _, _, _, ⟨splitGt⟩⟩ :=
      Lie.simplyConnected_biInvariant_splitting BGt hBGt_symm hBGt_pos hBGt_inv
    -- 3. Push the discrete central covering kernel `ker projHom ≤ Gt` across `splitGt`.
    let p : Gt →ₜ* G := UniversalCover.projHom
    let Γ₀ : Subgroup Gt := (p : Gt →* G).ker
    have hΓ₀_cent : Γ₀ ≤ Subgroup.center Gt := UniversalCover.ker_projHom_le_center
    have _ : DiscreteTopology Γ₀ := UniversalCover.discreteTopology_ker_projHom
    have _ : Γ₀.Normal := Subgroup.normal_of_le_center hΓ₀_cent
    let Γ : Subgroup (K₀ × Multiplicative Z) := Γ₀.map splitGt.toMulEquiv.toMonoidHom
    have hΓ_cent : Γ ≤ Subgroup.center (K₀ × Multiplicative Z) := by
      rintro y ⟨x, hx, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro w
      have hcomm := Subgroup.mem_center_iff.mp (hΓ₀_cent hx) (splitGt.symm w)
      have h1 := congrArg splitGt hcomm
      simpa [map_mul] using h1
    have _ : DiscreteTopology Γ := by
      have hinV (y : Γ) : splitGt.symm y.val ∈ Γ₀ := by
        obtain ⟨x, hx, hxy⟩ := y.property
        have : splitGt.symm y.val = x := by rw [← hxy]; simp
        rwa [this]
      let eΓ : Γ₀ ≃ₜ Γ :=
        { toFun := fun x ↦ ⟨splitGt x.val, ⟨x.val, x.property, rfl⟩⟩
          invFun := fun y ↦ ⟨splitGt.symm y.val, hinV y⟩
          left_inv := fun x ↦ Subtype.ext (splitGt.symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext (splitGt.apply_symm_apply y.val)
          continuous_toFun :=
            (splitGt.continuous.comp continuous_subtypeVal).subtype_mk fun x ↦ ⟨x.val, x.property,
                rfl⟩
          continuous_invFun :=
            (splitGt.symm.continuous.comp continuous_subtypeVal).subtype_mk hinV }
      exact eΓ.discreteTopology
    have _ : Γ.Normal := Subgroup.normal_of_le_center hΓ_cent
    -- 4. Identify `G ≃ₜ* (K₀ × Multiplicative Z) ⧸ Γ`.
    let p' : (K₀ × Multiplicative Z) →* G := (p : Gt →* G).comp splitGt.symm.toMulEquiv.toMonoidHom
    have hp'_cont : Continuous p' := p.continuous.comp splitGt.symm.continuous
    have hp'_open : IsOpenMap p' :=
      (UniversalCover.isCoveringMap_projHom (G := G)).isOpenMap.comp
        splitGt.symm.toHomeomorph.isOpenMap
    have hp'_surj : Function.Surjective p' := by
      intro g
      obtain ⟨gt, hgt⟩ := UniversalCover.proj_surjective (x₀ := (1 : G)) g
      refine ⟨splitGt gt, ?_⟩
      change UniversalCover.projHom (splitGt.symm (splitGt gt)) = g
      rw [splitGt.symm_apply_apply, congrFun UniversalCover.coe_projHom gt]
      exact hgt
    have hp'_ker : p'.ker = Γ := by
      ext y
      simp only [MonoidHom.mem_ker, p', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Γ, Subgroup.mem_map, Γ₀]
      refine ⟨fun h ↦ ⟨splitGt.symm y, h, splitGt.apply_symm_apply y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      simpa using hx
    let equivG : G ≃ₜ* ((K₀ × Multiplicative Z) ⧸ Γ) :=
      (ContinuousMulEquiv.quotientKerEquivOfSurjective p'
        (hp'_open.isStrictMap hp'_cont) hp'_surj).symm.trans
        (ContinuousMulEquiv.quotientCongr (ContinuousMulEquiv.refl _) p'.ker Γ
          (by rw [hp'_ker]; exact Subgroup.map_id _))
    -- 5. Apply lattice descent to `(K₀ × Multiplicative Z) ⧸ Γ` and upgrade via automatic
    --    smoothness.
    obtain ⟨K, _, _, EK, _, _, _, HK, _, IK, _, _, _, V, _, _, _, ⟨equivDesc⟩⟩ :=
      Lie.compact_prod_vector_quotient_of_discrete_central (IH := 𝓘(ℝ, EK₀)) Γ hΓ_cent
    exact ⟨K, inferInstance, inferInstance, EK, inferInstance, inferInstance, inferInstance,
      HK, inferInstance, IK, inferInstance, inferInstance, inferInstance,
      V, inferInstance, inferInstance, inferInstance,
      ⟨LieGroupEquiv.ofContinuousMulEquiv (equivG.trans equivDesc)⟩⟩
  · rintro ⟨K, _, _, EK, _, _, _, HK, _, IK, _, _, _, V, _, _, _, ⟨e⟩⟩
    exact exists_isBiInvariantRiemannianMetric_of_compact_prod_vector e

end MilnorClassification

/-! ### 3. Geometric Schur Uniqueness and Concrete `ℝ²` Non-Uniqueness Counterexample -/

section GeometricSchur

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Geometric Schur uniqueness characterization.** Let `G` be a connected finite-dimensional
smooth real Lie group equipped with a smooth bi-invariant Riemannian metric `g₀`. Every smooth
bi-invariant Riemannian metric `g` on `G` is a positive scalar multiple of `g₀` (i.e.
`∃ c > 0, ∀ x v w, g.inner x v w = c * g₀.inner x v w`) if and only if every `g₀`-self-adjoint
`ad`-equivariant linear endomorphism of `GroupLieAlgebra I G` is a scalar multiple of the
identity. -/
theorem forall_isBiInvariantRiemannianMetric_exists_pos_smul_iff_isScalar [PreconnectedSpace G]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (hg₀ : IsBiInvariantRiemannianMetric g₀) :
    (∀ g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x),
        IsBiInvariantRiemannianMetric g →
          ∃ c : ℝ, 0 < c ∧ ∀ (x : G) (v w : TangentSpace I x),
            g.inner x v w = c * g₀.inner x v w) ↔
      ∀ T : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G,
        (∀ u v : GroupLieAlgebra I G, g₀.inner 1 (T u) v = g₀.inner 1 u (T v)) →
        LieAlgebra.IsAdEquivariant T →
          ∃ c : ℝ, T = c • LinearMap.id := by
  let _ : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let B₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) := (g₀.inner 1).toBilinForm
  have hsymm₀ : B₀.IsSymm := LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ g₀.symm 1 u v
  have hpos₀ : B₀.toQuadraticMap.PosDef := fun u hu ↦ g₀.pos 1 u hu
  have hinv₀ : B₀.lieInvariant (GroupLieAlgebra I G) :=
    Lie.lieInvariant_of_adjoint_invariant (I := I) (G := G) hg₀.adjoint_invariant
  have hB₀_inner (u v : GroupLieAlgebra I G) : B₀ u v = g₀.inner 1 u v := rfl
  simp_rw [← hB₀_inner]
  rw [← LieAlgebra.forall_exists_pos_smul_eq_iff_isScalar B₀ hsymm₀ hpos₀ hinv₀]
  constructor
  · intro huniq B hsymm hpos hinv
    let b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ := B.toContinuousBilinearMap
    have hbsymm : ∀ u v, b u v = b v u := fun u v ↦ by
      simpa only [b, LinearMap.toContinuousBilinearMap_apply] using hsymm.eq u v
    have hbpos : ∀ u, u ≠ 0 → 0 < b u u := fun u hu ↦ by
      change 0 < B.toQuadraticMap u; exact hpos u hu
    have had : ∀ (a : G) (u v : GroupLieAlgebra I G),
        b (Lie.adjointContinuousLinearMap (I := I) a u)
          (Lie.adjointContinuousLinearMap (I := I) a v) = b u v :=
      (Lie.lieInvariant_iff_adjoint_invariant (b := b)).mp fun x y z ↦ by
        simpa only [ContinuousLinearMap.toBilinForm_apply, b,
          LinearMap.toContinuousBilinearMap_apply] using hinv x y z
    let g := leftInvariantMetric (I := I) (G := G) (m := ∞) (n := ∞) (by simp) b hbsymm hbpos
    have hg : IsBiInvariantRiemannianMetric g :=
      (isBiInvariantRiemannianMetric_leftInvariantMetric_iff b hbsymm hbpos).mpr had
    obtain ⟨c, hc, hgc⟩ := huniq g hg
    refine ⟨c, hc, ?_⟩
    ext u v
    have h1 := hgc 1 u v
    have hL : g.inner 1 u v = b u v := by
      simpa only [g] using DFunLike.congr_fun
        (DFunLike.congr_fun (leftInvariantMetric_inner_one (by simp) b hbsymm hbpos) u) v
    have hR : B₀ u v = g₀.inner 1 u v := rfl
    rw [hL] at h1
    change B u v = (c • B₀) u v
    simpa only [b, LinearMap.toContinuousBilinearMap_apply, hR, LinearMap.smul_apply,
      smul_eq_mul] using h1
  · intro huniq g hg
    let B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) := (g.inner 1).toBilinForm
    have hsymm : B.IsSymm := LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ g.symm 1 u v
    have hpos : B.toQuadraticMap.PosDef := fun u hu ↦ g.pos 1 u hu
    have hinv : B.lieInvariant (GroupLieAlgebra I G) :=
      Lie.lieInvariant_of_adjoint_invariant (I := I) (G := G) hg.adjoint_invariant
    obtain ⟨c, hc, hBc⟩ := huniq B hsymm hpos hinv
    refine ⟨c, hc, fun x v w ↦ ?_⟩
    obtain ⟨u, rfl⟩ := exists_mulInvariantVectorField_eq v
    obtain ⟨z, rfl⟩ := exists_mulInvariantVectorField_eq w
    rw [hg.inner_mulInvariantVectorField x u z, hg₀.inner_mulInvariantVectorField x u z]
    simpa only [B, B₀, ContinuousLinearMap.toBilinForm_apply, LinearMap.smul_apply,
      smul_eq_mul] using DFunLike.congr_fun (DFunLike.congr_fun hBc u) z

end GeometricSchur

section EuclideanCounterexample

/-- Coordinate identification `T₁(ℝ²) ≃L[ℝ] ℝ²` for the counterexample metrics. -/
def euclidean2Cast :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (1 : Multiplicative (EuclideanSpace ℝ (Fin 2)))

/-- Standard Euclidean inner product on `T₁(ℝ²)`. -/
def euclideanBilin2 :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) →L[ℝ] ℝ :=
  (LinearMap.compl₁₂ (innerSL ℝ).toBilinForm
    euclidean2Cast.toLinearMap euclidean2Cast.toLinearMap).toContinuousBilinearMap

private theorem euclideanBilin2_apply
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2)))) :
    euclideanBilin2 u v = inner ℝ (euclidean2Cast u) (euclidean2Cast v) := rfl

/-- Symmetry of the standard Euclidean bilinear form `euclideanBilin2` on `T₁(ℝ²)`. -/
theorem euclideanBilin2_symm
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2)))) :
    euclideanBilin2 u v = euclideanBilin2 v u := by
  rw [euclideanBilin2_apply, euclideanBilin2_apply]
  exact real_inner_comm (euclidean2Cast v) (euclidean2Cast u)

/-- Positive definiteness of the standard Euclidean bilinear form `euclideanBilin2` on `T₁(ℝ²)`. -/
theorem euclideanBilin2_pos
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))))
    (hu : u ≠ 0) : 0 < euclideanBilin2 u u := by
  rw [euclideanBilin2_apply]
  exact real_inner_self_pos.mpr fun h ↦ hu (euclidean2Cast.injective (by simpa using h))

/-- The standard Euclidean bi-invariant Riemannian metric on
`Multiplicative (EuclideanSpace ℝ (Fin 2))`, with inner product `u 0 * v 0 + u 1 * v 1` at every
point. -/
def euclidean2BiInvariantMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Multiplicative (EuclideanSpace ℝ (Fin 2)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  leftInvariantMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (G := Multiplicative (EuclideanSpace ℝ (Fin 2))) (m := ∞) (n := ∞) (by simp)
    euclideanBilin2 euclideanBilin2_symm euclideanBilin2_pos

/-- Anisotropic bilinear form `(u, v) ↦ u 0 * v 0 + 2 * (u 1 * v 1)` on `T₁(ℝ²)`. -/
def anisotropicBilin2 :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) →L[ℝ] ℝ :=
  let b : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ u 0 * v 0 + 2 * (u 1 * v 1)
          map_add' := fun v w ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring }
      map_add' := fun u w ↦ LinearMap.ext fun v ↦ by simp; ring
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simp; ring }
  (LinearMap.compl₁₂ b
    euclidean2Cast.toLinearMap euclidean2Cast.toLinearMap).toContinuousBilinearMap

private theorem anisotropicBilin2_apply
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2)))) :
    anisotropicBilin2 u v =
      (euclidean2Cast u) 0 * (euclidean2Cast v) 0 +
        2 * ((euclidean2Cast u) 1 * (euclidean2Cast v) 1) := rfl

/-- Symmetry of the anisotropic bilinear form `anisotropicBilin2` on `T₁(ℝ²)`. -/
theorem anisotropicBilin2_symm
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2)))) :
    anisotropicBilin2 u v = anisotropicBilin2 v u := by
  simp only [anisotropicBilin2_apply]; ring

/-- Positive definiteness of the anisotropic bilinear form `anisotropicBilin2` on `T₁(ℝ²)`. -/
theorem anisotropicBilin2_pos
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))))
    (hu : u ≠ 0) : 0 < anisotropicBilin2 u u := by
  rw [anisotropicBilin2_apply]
  have hne : euclidean2Cast u 0 ≠ 0 ∨ euclidean2Cast u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    apply euclidean2Cast.injective
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (euclidean2Cast u 1)]
  · nlinarith [mul_self_nonneg (euclidean2Cast u 0), mul_self_pos.mpr h1]

/-- An anisotropic smooth bi-invariant Riemannian metric on
`Multiplicative (EuclideanSpace ℝ (Fin 2))`, with inner product `u 0 * v 0 + 2 * u 1 * v 1` at
every point. -/
def euclidean2AnisotropicBiInvariantMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Multiplicative (EuclideanSpace ℝ (Fin 2)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  leftInvariantMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (G := Multiplicative (EuclideanSpace ℝ (Fin 2))) (m := ∞) (n := ∞) (by simp)
    anisotropicBilin2 anisotropicBilin2_symm anisotropicBilin2_pos

private theorem adjoint_eq_id_multiplicative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Multiplicative V) (u : GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V)) :
    Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, V)) a u = u := by
  rw [Lie.adjointContinuousLinearMap_apply]
  have hfun : (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) a :
      Multiplicative V → Multiplicative V) = id := funext fun y ↦ by
    rw [Lie.conjDiffeomorph_apply, mul_comm a y, mul_inv_cancel_right, id_eq]
  have hcong : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
      (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) a) 1 =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) id 1 := by
    rw [hfun]
  have hL1 := congrArg (fun L ↦ L u) (hcong.trans mfderiv_id)
  have hL2 : @Eq V ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
      (Lie.conjDiffeomorph (I := 𝓘(ℝ, V)) (n := 1) a) 1) u) u := hL1
  exact hL2

/-- `euclidean2BiInvariantMetric` is a smooth bi-invariant Riemannian metric on `ℝ²`. -/
theorem isBiInvariantRiemannianMetric_euclidean2BiInvariantMetric :
    IsBiInvariantRiemannianMetric euclidean2BiInvariantMetric :=
  (isBiInvariantRiemannianMetric_leftInvariantMetric_iff euclideanBilin2
    euclideanBilin2_symm euclideanBilin2_pos).mpr fun a u v ↦ by
    rw [adjoint_eq_id_multiplicative, adjoint_eq_id_multiplicative]

/-- `euclidean2AnisotropicBiInvariantMetric` is a smooth bi-invariant Riemannian metric on `ℝ²`. -/
theorem isBiInvariantRiemannianMetric_euclidean2AnisotropicBiInvariantMetric :
    IsBiInvariantRiemannianMetric euclidean2AnisotropicBiInvariantMetric :=
  (isBiInvariantRiemannianMetric_leftInvariantMetric_iff anisotropicBilin2
    anisotropicBilin2_symm anisotropicBilin2_pos).mpr fun a u v ↦ by
    rw [adjoint_eq_id_multiplicative, adjoint_eq_id_multiplicative]

/-- **Reducible non-uniqueness counterexample on `ℝ²`.** On the connected abelian Lie group
`Multiplicative (EuclideanSpace ℝ (Fin 2))`, the two smooth bi-invariant metrics
`euclidean2BiInvariantMetric` and `euclidean2AnisotropicBiInvariantMetric` are not scalar
multiples of each other. -/
theorem not_exists_smul_eq_euclidean2_biInvariant :
    ¬ ∃ c : ℝ, ∀ (x : Multiplicative (EuclideanSpace ℝ (Fin 2)))
      (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        euclidean2AnisotropicBiInvariantMetric.inner x v w =
          c * euclidean2BiInvariantMetric.inner x v w := by
  rintro ⟨c, hc⟩
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
    euclidean2Cast.symm (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) :=
    euclidean2Cast.symm (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have h0 := hc 1 e0 e0
  have h1 := hc 1 e1 e1
  simp only [euclidean2AnisotropicBiInvariantMetric, euclidean2BiInvariantMetric,
    leftInvariantMetric_inner_one, anisotropicBilin2_apply, euclideanBilin2_apply] at h0 h1
  have he0_0 : euclidean2Cast e0 0 = 1 := by simp [e0]
  have he0_1 : euclidean2Cast e0 1 = 0 := by simp [e0]
  have he1_0 : euclidean2Cast e1 0 = 0 := by simp [e1]
  have he1_1 : euclidean2Cast e1 1 = 1 := by simp [e1]
  have hi0 : inner ℝ (euclidean2Cast e0) (euclidean2Cast e0) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [he0_0, he0_1]
  have hi1 : inner ℝ (euclidean2Cast e1) (euclidean2Cast e1) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [he1_0, he1_1]
  rw [he0_0, he0_1, hi0] at h0
  rw [he1_0, he1_1, hi1] at h1
  linarith

/-- Non-tautology `[Nontrivial]` negative witness for `IsBiInvariantRiemannianMetric`: on
`Multiplicative (EuclideanSpace ℝ (Fin 2))`, conformal rescaling of `euclidean2BiInvariantMetric`
by `x ↦ Real.exp (Multiplicative.toAdd x 0)` yields a smooth Riemannian metric that is not
bi-invariant. -/
theorem exists_not_isBiInvariantRiemannianMetric_euclidean2 :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Multiplicative (EuclideanSpace ℝ (Fin 2)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      ¬ IsBiInvariantRiemannianMetric g := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (inner ℝ (b 0) x)
  have hf₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f₀ :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (innerSL ℝ (b 0)).contDiff)
  let f : Multiplicative (EuclideanSpace ℝ (Fin 2)) → ℝ := fun x ↦ f₀ (Multiplicative.toAdd x)
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f := hf₀
  have hf_pos : ∀ x, 0 < f x := fun x ↦ Real.exp_pos _
  refine ⟨euclidean2BiInvariantMetric.rescale f hf hf_pos, fun hg ↦ ?_⟩
  let a : Multiplicative (EuclideanSpace ℝ (Fin 2)) := Multiplicative.ofAdd (b 0)
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) := euclidean2Cast.symm (b 0)
  have he0_ne : e0 ≠ 0 := fun h ↦
    b.orthonormal.ne_zero 0 (by simpa [e0] using congrArg euclidean2Cast h)
  have h1 := hg.1 a 1 e0 e0
  simp only [ContMDiffRiemannianMetric.rescale_inner,
    isBiInvariantRiemannianMetric_euclidean2BiInvariantMetric.1 a 1 e0 e0, mul_one] at h1
  have hpos : 0 < euclidean2BiInvariantMetric.inner 1 e0 e0 :=
    euclidean2BiInvariantMetric.pos 1 e0 he0_ne
  have hfeq : f a = f 1 := mul_right_cancel₀ hpos.ne' h1
  have hfa : f a = Real.exp 1 := by simp [f, f₀, a, b.orthonormal.1 0]
  have hf1 : f 1 = 1 := by simp [f, f₀]
  have hlt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end EuclideanCounterexample

end TauCeti
