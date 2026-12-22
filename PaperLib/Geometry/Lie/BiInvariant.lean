module

public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.InvariantForm.Positive
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric

import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Bi-Invariant Riemannian Geometry, Killing Curvature, and Unimodularity of Lie Groups

Let $G$ be a finite-dimensional smooth real Lie group with Lie algebra $\mathfrak{g} = T_1 G$.
For an $\mathrm{ad}(\mathfrak{g})$-invariant left-invariant Riemannian metric, the identities
$\nabla_{X^L} Y^L = \frac{1}{2}[X, Y]^L$ and $R(X^L, Y^L) Z^L = -\frac{1}{4}[[X, Y], Z]^L$ yield
parallel curvature ($\nabla R = 0$), the Killing--Ricci formula
$\mathrm{Ric} = -\frac{1}{4}\kappa_{\mathfrak{g}}$, nonnegativity and flatness rigidity of Ricci
and scalar curvature, and Killing invariance of right- and left-invariant vector fields. We also
develop algebraic unimodularity (`LieAlgebra.IsUnimodular R L`) and `LieAlgebra.traceAd R L` over
commutative rings with closure laws, `[Nontrivial]` witnesses (`TauCeti.heisenberg R` and
`TauCeti.LieAlgebra.AffineLine R`), the Riemannian divergence formula
$\mathrm{div}(X^L)(g) = -\mathrm{tr}(\mathrm{ad}_X)$, and compact-group unimodularity.

## Main declarations

* `LieAlgebra.IsUnimodular`, `LieAlgebra.traceAd`,
  `LieAlgebra.isUnimodular_of_center_sup_derivedSeries_one_eq_top`,
  `TauCeti.LieAlgebra.AffineLine.traceAd_dilation`,
  `TauCeti.LieAlgebra.AffineLine.not_isUnimodular`, `TauCeti.instIsUnimodularHeisenberg`:
  algebraic unimodularity, adjoint trace, closure laws, and nontrivial positive and negative
  witnesses.
* `CovariantDerivative.IsLeviCivitaConnection.hasParallelCurvature`,
  `TauCeti.hasParallelCurvature_leftInvariantMetric`,
  `CovariantDerivative.IsLeviCivitaConnection.ricciTensor_mulInvariantVectorField`,
  `CovariantDerivative.IsLeviCivitaConnection.ricciTensor_self_nonneg`,
  `CovariantDerivative.IsLeviCivitaConnection.scalarCurvature_one_eq_zero_iff_isLieAbelian`,
  `CovariantDerivative.IsLeviCivitaConnection.scalarCurvature_one_eq_zero_iff_flat`: parallel
  curvature, Killing--Ricci identity, and nonnegativity and flatness rigidity.
* `TauCeti.Manifold.isKillingField_mulRightInvariantVectorField`,
  `TauCeti.Manifold.isKillingField_mulInvariantVectorField`,
  `TauCeti.Manifold.divergence_mulInvariantVectorField`,
  `TauCeti.isUnimodular_groupLieAlgebra_of_compactSpace`, `TauCeti.sq_det_tangentAd_eq_one`:
  Killing vector fields, Riemannian divergence, and compact Lie group unimodularity.
-/

@[expose] public section

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Basic

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra $L$ over a commutative ring $R$ is *unimodular* if every adjoint endomorphism
$\mathrm{ad}_x \in \mathrm{End}_R(L)$ has trace zero. -/
class IsUnimodular : Prop where
  /-- Every adjoint endomorphism of an algebraically unimodular Lie algebra has trace zero. -/
  trace_ad_eq_zero : ∀ x : L, LinearMap.trace R L (ad R L x) = 0

/-- A Lie algebra $L$ over $R$ is unimodular if and only if every adjoint endomorphism
$\mathrm{ad}_x$ has trace zero. -/
@[simp, grind =]
theorem isUnimodular_iff : IsUnimodular R L ↔ ∀ x : L, LinearMap.trace R L (ad R L x) = 0 :=
  ⟨fun h ↦ h.trace_ad_eq_zero, fun h ↦ ⟨h⟩⟩

/-- In a unimodular Lie algebra over $R$, every adjoint endomorphism $\mathrm{ad}_x$ has trace
zero. -/
@[simp]
theorem trace_ad_eq_zero [IsUnimodular R L] (x : L) : LinearMap.trace R L (ad R L x) = 0 :=
  IsUnimodular.trace_ad_eq_zero x

/-- The $R$-linear *adjoint trace* functional $L \to R$ sending
$x \mapsto \mathrm{tr}(\mathrm{ad}_x)$. -/
noncomputable def traceAd : L →ₗ[R] R :=
  (LinearMap.trace R L).comp (ad R L).toLinearMap

/-- Definitional unfolding of `LieAlgebra.traceAd`. -/
theorem traceAd_def : traceAd R L = (LinearMap.trace R L).comp (ad R L).toLinearMap := rfl

/-- Evaluation of `LieAlgebra.traceAd R L` at $x \in L$ equals $\mathrm{tr}(\mathrm{ad}_x)$. -/
@[simp, grind =]
theorem traceAd_apply (x : L) : traceAd R L x = LinearMap.trace R L (ad R L x) := rfl

/-- Unimodularity of $L$ over $R$ is equivalent to vanishing of `traceAd R L`. -/
theorem isUnimodular_iff_traceAd_eq_zero : IsUnimodular R L ↔ traceAd R L = 0 := by
  simp [isUnimodular_iff, LinearMap.ext_iff]

/-- On a unimodular Lie algebra, the adjoint trace linear map is identically zero. -/
theorem traceAd_eq_zero_of_isUnimodular [IsUnimodular R L] : traceAd R L = 0 :=
  (isUnimodular_iff_traceAd_eq_zero R L).mp inferInstance

/-- The adjoint trace of a Lie bracket vanishes because $\mathrm{ad}_{[x, y]}$ is a commutator. -/
theorem traceAd_lie (x y : L) : traceAd R L ⁅x, y⁆ = 0 := by
  rw [traceAd_apply, LieHom.map_lie, LinearMap.trace_lie]

variable {R L} in
/-- The adjoint trace linear form `traceAd R L` vanishes on every element of the derived ideal
$[L, L] = \mathrm{derivedSeries}\;R\;L\;1$. -/
theorem traceAd_eq_zero_of_mem_derivedSeries_one {x : L} (hx : x ∈ derivedSeries R L 1) :
    traceAd R L x = 0 := by
  replace hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rwa [← LieAlgebra.coe_derivedSeries_one_eq]
  induction hx using Submodule.span_induction with
  | mem u hu => obtain ⟨a, b, rfl⟩ := hu; exact traceAd_lie R L a b
  | zero => exact map_zero _
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul t _ _ hu => rw [map_smul, hu, smul_zero]

/-- The derived ideal $[L, L]$ lies in the kernel of `traceAd R L`. -/
theorem derivedSeries_one_le_ker_traceAd :
    (derivedSeries R L 1).toSubmodule ≤ LinearMap.ker (traceAd R L) :=
  fun _ hx ↦ traceAd_eq_zero_of_mem_derivedSeries_one hx

variable {R L} in
/-- Every central element $x \in \mathfrak{z}(L)$ has vanishing adjoint trace. -/
theorem traceAd_eq_zero_of_mem_center {x : L} (hx : x ∈ center R L) :
    traceAd R L x = 0 := by
  have had0 : ad R L x = 0 :=
    LinearMap.ext (by rwa [← self_module_ker_eq_center, LieModule.mem_ker] at hx)
  rw [traceAd_apply, had0, map_zero]

end Basic

section Equiv

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieRing L₂]
  [LieAlgebra R L₁] [LieAlgebra R L₂]

/-- A Lie algebra isomorphism preserves the adjoint trace functional. -/
theorem _root_.LieEquiv.traceAd_apply (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    traceAd R L₂ (e x) = traceAd R L₁ x := by
  rw [LieAlgebra.traceAd_apply, LieAlgebra.traceAd_apply, ← conj_ad_apply, LinearMap.trace_conj']

/-- Algebraic unimodularity is invariant under Lie algebra isomorphism. -/
theorem _root_.LieEquiv.isUnimodular_iff (e : L₁ ≃ₗ⁅R⁆ L₂) :
    IsUnimodular R L₁ ↔ IsUnimodular R L₂ := by
  rw [LieAlgebra.isUnimodular_iff, LieAlgebra.isUnimodular_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [← LieAlgebra.traceAd_apply, ← e.traceAd_apply, e.apply_symm_apply] using
      h (e.symm y)
  · simpa only [← LieAlgebra.traceAd_apply, e.traceAd_apply] using h (e x)

end Equiv

section Closure

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every abelian Lie algebra over a commutative ring is unimodular. -/
instance instIsUnimodularOfIsLieAbelian [IsLieAbelian L] : IsUnimodular R L where
  trace_ad_eq_zero x := by
    have had0 : ad R L x = 0 := LinearMap.ext fun y ↦ LieModule.IsTrivial.trivial x y
    rw [had0, map_zero]

variable {R L} in
/-- Every perfect Lie algebra ($[L, L] = L$) over a commutative ring is unimodular. -/
theorem isUnimodular_of_derivedSeries_one_eq_top (h : derivedSeries R L 1 = ⊤) :
    IsUnimodular R L where
  trace_ad_eq_zero x := traceAd_eq_zero_of_mem_derivedSeries_one (h ▸ LieSubmodule.mem_top x)

variable {R L} in
/-- A Lie algebra over a commutative ring whose center and derived ideal span the whole algebra
($\mathfrak{z}(L) + [L, L] = L$) is unimodular. -/
theorem isUnimodular_of_center_sup_derivedSeries_one_eq_top
    (h : center R L ⊔ derivedSeries R L 1 = ⊤) : IsUnimodular R L where
  trace_ad_eq_zero x := by
    have hmem : x ∈ (center R L).toSubmodule ⊔ (derivedSeries R L 1).toSubmodule := by
      rw [← LieSubmodule.sup_toSubmodule, h]
      exact Submodule.mem_top
    obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hmem
    rw [← traceAd_apply, map_add, traceAd_eq_zero_of_mem_center hz,
      traceAd_eq_zero_of_mem_derivedSeries_one hd, add_zero]

/-- Every nilpotent Lie algebra over a reduced commutative ring $R$ is unimodular, since each
adjoint endomorphism is nilpotent and therefore has nilpotent trace. -/
theorem isUnimodular_of_isNilpotent_of_isReduced [IsReduced R] [LieRing.IsNilpotent L] :
    IsUnimodular R L where
  trace_ad_eq_zero x :=
    (LinearMap.isNilpotent_trace_of_isNilpotent
      (LieModule.isNilpotent_toEnd_of_isNilpotent R L L x)).eq_zero

end Closure

section FieldClosure

/-- A finite-dimensional Lie algebra over a field admitting a reflexive invariant bilinear form with
anisotropic diagonal splits as $\mathfrak{z}(L) \oplus [L, L]$ and is therefore unimodular. -/
theorem isUnimodular_of_anisotropic {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (B : LinearMap.BilinForm F L) (hrefl : B.IsRefl)
    (hani : B.toQuadraticMap.Anisotropic) (hinv : B.lieInvariant L) : IsUnimodular F L :=
  isUnimodular_of_center_sup_derivedSeries_one_eq_top
    (B.isCompl_center_derivedSeries_one_of_anisotropic hrefl hani hinv).sup_eq_top

/-- A finite-dimensional Lie algebra over a linearly ordered field (in particular over $\mathbb{R}$)
admitting a positive-definite symmetric invariant bilinear form is unimodular. -/
theorem isUnimodular_of_posDef {F L : Type*} [Field F] [LinearOrder F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (B : LinearMap.BilinForm F L)
    (hsymm : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hinv : B.lieInvariant L) :
    IsUnimodular F L :=
  isUnimodular_of_anisotropic B hsymm.isRefl hpos.anisotropic hinv

end FieldClosure

end LieAlgebra

namespace TauCeti.LieAlgebra.AffineLine

variable (R : Type*) [CommRing R]

/-- In the two-dimensional non-abelian affine Lie algebra `TauCeti.LieAlgebra.AffineLine R`, the
adjoint operator of `dilation R` has trace $1$. -/
theorem traceAd_dilation : _root_.LieAlgebra.traceAd R (AffineLine R) (dilation R) = 1 := by
  nontriviality R
  have had : _root_.LieAlgebra.ad R (AffineLine R) (dilation R) =
      LinearMap.prodMap (0 : R →ₗ[R] R) (LinearMap.id : R →ₗ[R] R) := by
    ext <;> simp
  rw [_root_.LieAlgebra.traceAd_apply, had, LinearMap.trace_prodMap' 0 LinearMap.id, map_zero,
    zero_add, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

/-- Over any nontrivial commutative ring $R$, the two-dimensional non-abelian affine Lie algebra
`TauCeti.LieAlgebra.AffineLine R` is not unimodular. -/
theorem not_isUnimodular [Nontrivial R] : ¬ _root_.LieAlgebra.IsUnimodular R (AffineLine R) := by
  intro h
  have h0 : _root_.LieAlgebra.traceAd R (AffineLine R) (dilation R) = 0 :=
    _root_.LieAlgebra.trace_ad_eq_zero R (AffineLine R) (dilation R)
  rw [traceAd_dilation] at h0
  exact one_ne_zero h0

end TauCeti.LieAlgebra.AffineLine

namespace TauCeti

/-- Over any nontrivial commutative ring $R$, the three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg R` is nontrivial. -/
instance instNontrivialHeisenberg {R : Type*} [CommRing R] [Nontrivial R] :
    Nontrivial (heisenberg R) :=
  ⟨⟨heisenbergZ R, 0, heisenbergZ_ne_zero⟩⟩

/-- Over any commutative ring $R$, the three-dimensional $2$-step nilpotent Heisenberg Lie algebra
`TauCeti.heisenberg R` is unimodular. -/
instance instIsUnimodularHeisenberg (R : Type*) [CommRing R] :
    LieAlgebra.IsUnimodular R (heisenberg R) where
  trace_ad_eq_zero A := by
    let b := heisenbergBasis R
    rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace, Fin.sum_univ_three]
    have hZ0 : b.repr (heisenbergZ R) 0 = 0 := by
      rw [← heisenbergBasis_two (R := R), b.repr_self]; simp
    have hZ1 : b.repr (heisenbergZ R) 1 = 0 := by
      rw [← heisenbergBasis_two (R := R), b.repr_self]; simp
    have h0 : b.repr ⁅A, b 0⁆ 0 = 0 := by
      rw [heisenbergBasis_zero, lie_eq_smul_heisenbergZ, map_smul, smul_apply, hZ0,
        smul_zero]
    have h1 : b.repr ⁅A, b 1⁆ 1 = 0 := by
      rw [heisenbergBasis_one, lie_eq_smul_heisenbergZ, map_smul, smul_apply, hZ1,
        smul_zero]
    have h2 : b.repr ⁅A, b 2⁆ 2 = 0 := by
      rw [heisenbergBasis_two, lie_heisenbergZ, map_zero, zero_apply]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply, h0, h1, h2,
      add_zero]

end TauCeti

/-! ### Bi-Invariant Riemannian Geometry: Parallel Curvature, Killing--Ricci, and Rigidity -/

noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section LeftTranslationEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

private def mulInvariantLinearEquiv [ContMDiffMul I 1 G] (g : G) :
    TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I g where
  toFun a := mulInvariantVectorField a g
  map_add' a b := by
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add]
    exact Eq.refl _
  map_smul' c a := by
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_smul, RingHom.id_apply]
    exact Eq.refl _
  invFun v := mfderiv I I (g⁻¹ * ·) g v
  left_inv a := TauCeti.mfderiv_inv_mul_mulInvariantVectorField a g
  right_inv v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v

private theorem mulInvariantLinearEquiv_apply [ContMDiffMul I 1 G] (g : G)
    (a : TangentSpace I (1 : G)) :
    mulInvariantLinearEquiv (I := I) g a = mulInvariantVectorField a g := rfl

private def mulInvariantLinearIsometryEquiv [ContMDiffMul I 1 G]
    [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (g : G) : TangentSpace I (1 : G) ≃ₗᵢ[ℝ] TangentSpace I g :=
  (mulInvariantLinearEquiv (I := I) g).isometryOfInner (hL g)

private def mulInvariantOrthonormalBasis [FiniteDimensional ℝ E] [ContMDiffMul I 1 G]
    [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (g : G) :
    OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) ℝ (TangentSpace I g) :=
  (stdOrthonormalBasis ℝ (TangentSpace I (1 : G))).map
    (mulInvariantLinearIsometryEquiv (I := I) hL g)

private theorem mulInvariantOrthonormalBasis_apply [FiniteDimensional ℝ E] [ContMDiffMul I 1 G]
    [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (g : G) (i : Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) :
    mulInvariantOrthonormalBasis hL g i =
      mulInvariantVectorField (stdOrthonormalBasis ℝ (TangentSpace I (1 : G)) i) g := rfl

end LeftTranslationEquiv

namespace CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
  [ContMDiffCovariantDerivative cov ∞]

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group, the
covariant derivative of the curvature tensor vanishes on all left-invariant vector fields:
$(\nabla_{X_w} R)(X_a, X_b) X_c = 0$. -/
theorem derivCurvatureTensor_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (w a b c : TangentSpace I (1 : G)) (g : G) :
    (cov.derivCurvatureTensor cov g) (mulInvariantVectorField w g)
        (mulInvariantVectorField a g) (mulInvariantVectorField b g)
        (mulInvariantVectorField c g) = 0 := by
  have happ (u : TangentSpace I (1 : G)) :
      (fun y ↦ cov (mulInvariantVectorField u) y (mulInvariantVectorField w y)) =
        mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅w, u⁆) :=
    funext (hcov.apply_mulInvariantVectorField hL had w u)
  rw [derivCurvatureTensor_apply_eq_curvatureOperator cov cov g
      (contMDiff_mulInvariantVectorField_infty w)
      (contMDiff_mulInvariantVectorField_infty a)
      (contMDiff_mulInvariantVectorField_infty b)
      (contMDiff_mulInvariantVectorField_infty c),
    happ a, happ b, happ c,
    hcov.curvatureOperator_mulInvariantVectorField hL had a b c,
    hcov.curvatureOperator_mulInvariantVectorField hL had ((2 : ℝ)⁻¹ • ⁅w, a⁆) b c,
    hcov.curvatureOperator_mulInvariantVectorField hL had a ((2 : ℝ)⁻¹ • ⁅w, b⁆) c,
    hcov.curvatureOperator_mulInvariantVectorField hL had a b ((2 : ℝ)⁻¹ • ⁅w, c⁆),
    hcov.apply_mulInvariantVectorField hL had w (-(4 : ℝ)⁻¹ • ⁅⁅a, b⁆, c⁆)]
  let w' : GroupLieAlgebra I G := w; let a' : GroupLieAlgebra I G := a
  let b' : GroupLieAlgebra I G := b; let c' : GroupLieAlgebra I G := c
  have hzero : (2 : ℝ)⁻¹ • ⁅w', -(4 : ℝ)⁻¹ • ⁅⁅a', b'⁆, c'⁆⁆ -
      (-(4 : ℝ)⁻¹ • ⁅⁅(2 : ℝ)⁻¹ • ⁅w', a'⁆, b'⁆, c'⁆) -
      (-(4 : ℝ)⁻¹ • ⁅⁅a', (2 : ℝ)⁻¹ • ⁅w', b'⁆⁆, c'⁆) -
      (-(4 : ℝ)⁻¹ • ⁅⁅a', b'⁆, (2 : ℝ)⁻¹ • ⁅w', c'⁆⁆) = 0 := by
    rw [lie_smul (-(4 : ℝ)⁻¹) w' ⁅⁅a', b'⁆, c'⁆,
      smul_lie (2 : ℝ)⁻¹ ⁅w', a'⁆ b', smul_lie (2 : ℝ)⁻¹ ⁅⁅w', a'⁆, b'⁆ c',
      lie_smul (2 : ℝ)⁻¹ a' ⁅w', b'⁆, smul_lie (2 : ℝ)⁻¹ ⁅a', ⁅w', b'⁆⁆ c',
      lie_smul (2 : ℝ)⁻¹ ⁅a', b'⁆ ⁅w', c'⁆,
      leibniz_lie w' ⁅a', b'⁆ c', leibniz_lie w' a' b', add_lie]
    module
  simpa only [map_sub, map_zero, mulInvariantLinearEquiv_apply] using
    congrArg (mulInvariantLinearEquiv (I := I) g) hzero

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group, the
covariant derivative $\nabla R$ of the curvature tensor vanishes at every point. -/
theorem derivCurvatureTensor_eq_zero (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (g : G) :
    cov.derivCurvatureTensor cov g = 0 := by
  ext v u p q
  obtain ⟨w, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq p
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq q
  exact hcov.derivCurvatureTensor_mulInvariantVectorField hL had w a b c g

/-- An $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group has parallel
curvature ($\nabla R = 0$), hence is locally symmetric. -/
theorem hasParallelCurvature (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    cov.HasParallelCurvature :=
  cov.hasParallelCurvature_iff.mpr (hcov.derivCurvatureTensor_eq_zero hL had)

/-- **Killing--Ricci identity on left-invariant vector fields.** For an $\mathrm{ad}$-invariant
left-invariant Riemannian metric on a smooth Lie group,
$\mathrm{Ric}_g(X_a(g), X_b(g)) = -\frac{1}{4}\kappa_{\mathfrak{g}}(a, b)$. -/
theorem ricciTensor_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (a b : TangentSpace I (1 : G)) (g : G) :
    cov.ricciTensor g (mulInvariantVectorField a g) (mulInvariantVectorField b g) =
      -(4 : ℝ)⁻¹ * killingForm ℝ (TangentSpace I (1 : G)) a b := by
  let e := mulInvariantLinearEquiv (I := I) g
  have hconj : (((cov.curvatureTensor g).flip (mulInvariantVectorField a g)).flip
        (mulInvariantVectorField b g)) =
      e.conj (-(4 : ℝ)⁻¹ •
        (LieAlgebra.ad ℝ (TangentSpace I (1 : G)) b).comp
          (LieAlgebra.ad ℝ (TangentSpace I (1 : G)) a)) := by
    apply LinearMap.ext fun v ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : TangentSpace I (1 : G), e c = v := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    simp only [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LieAlgebra.ad_apply, e, mulInvariantLinearEquiv_apply]
    rw [hcov.curvatureTensor_mulInvariantVectorField hL had c a b g]
    have hbr : ⁅⁅c, a⁆, b⁆ = ⁅b, ⁅a, c⁆⁆ := by
      rw [← lie_skew ⁅c, a⁆ b, ← lie_skew c a, lie_neg (b : GroupLieAlgebra I G), neg_neg]
    rw [hbr]
  rw [cov.ricciTensor_apply, hconj, LinearMap.trace_conj', map_smul, smul_eq_mul,
    ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
    ← killingForm_apply_apply]

/-- At the identity element of a smooth Lie group with an $\mathrm{ad}$-invariant left-invariant
metric, $\mathrm{Ric}_1(a, b) = -\frac{1}{4}\kappa_{\mathfrak{g}}(a, b)$. -/
theorem ricciTensor_one (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (a b : TangentSpace I (1 : G)) :
    cov.ricciTensor 1 a b =
      -(4 : ℝ)⁻¹ * killingForm ℝ (TangentSpace I (1 : G)) a b := by
  simpa only [mulInvariantVectorField_one] using
    hcov.ricciTensor_mulInvariantVectorField hL had a b 1

/-- An $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group has
nonnegative Ricci curvature everywhere: $0 \le \mathrm{Ric}_g(v, v)$. -/
theorem ricciTensor_self_nonneg (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (g : G) (v : TangentSpace I g) :
    0 ≤ cov.ricciTensor g v v := by
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  rw [hcov.ricciTensor_mulInvariantVectorField hL had a a g]
  have hpos := (LinearMap.BilinForm.posDef_toQuadraticMap_iff
    (innerₗ (TangentSpace I (1 : G)))).mpr fun x hx ↦ by
      simpa only [innerₗ_apply_apply] using real_inner_self_pos.mpr hx
  have hk := LinearMap.BilinForm.killingForm_self_nonpos_of_posDef _
    (LinearMap.BilinForm.isSymm_iff.mpr isSymm_inner) hpos had a
  linarith

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group, the
diagonal Ricci curvature $\mathrm{Ric}_g(X_a(g), X_a(g))$ vanishes if and only if $a$ lies in the
center $\mathfrak{z}(\mathfrak{g})$. -/
theorem ricciTensor_mulInvariantVectorField_self_eq_zero_iff (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (a : TangentSpace I (1 : G)) (g : G) :
    cov.ricciTensor g (mulInvariantVectorField a g) (mulInvariantVectorField a g) = 0 ↔
      a ∈ LieAlgebra.center ℝ (TangentSpace I (1 : G)) := by
  rw [hcov.ricciTensor_mulInvariantVectorField hL had a a g, mul_eq_zero,
    or_iff_right (by norm_num : -(4 : ℝ)⁻¹ ≠ 0)]
  have hpos := (LinearMap.BilinForm.posDef_toQuadraticMap_iff
    (innerₗ (TangentSpace I (1 : G)))).mpr fun x hx ↦ by
      simpa only [innerₗ_apply_apply] using real_inner_self_pos.mpr hx
  exact LinearMap.BilinForm.killingForm_self_eq_zero_iff_of_posDef _
    (LinearMap.BilinForm.isSymm_iff.mpr isSymm_inner) hpos had a

/-- At the identity of a smooth Lie group with an $\mathrm{ad}$-invariant left-invariant metric,
$\mathrm{Ric}_1(a, a) = 0$ if and only if $a \in \mathfrak{z}(\mathfrak{g})$. -/
theorem ricciTensor_one_self_eq_zero_iff (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (a : TangentSpace I (1 : G)) :
    cov.ricciTensor 1 a a = 0 ↔ a ∈ LieAlgebra.center ℝ (TangentSpace I (1 : G)) := by
  simpa only [mulInvariantVectorField_one] using
    hcov.ricciTensor_mulInvariantVectorField_self_eq_zero_iff hL had a 1

/-- The scalar curvature of an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth
Lie group is constant: $\mathrm{Scal}(g) = \mathrm{Scal}(1)$ for every $g \in G$. -/
theorem scalarCurvature_eq_one (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (g : G) :
    cov.scalarCurvature g = cov.scalarCurvature 1 := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  rw [cov.scalarCurvature_eq_sum g (mulInvariantOrthonormalBasis hL g),
    cov.scalarCurvature_eq_sum 1 b₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulInvariantOrthonormalBasis_apply,
    hcov.ricciTensor_mulInvariantVectorField hL had (b₀ i) (b₀ i) g,
    hcov.ricciTensor_one hL had (b₀ i) (b₀ i)]

/-- An $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group has
nonnegative scalar curvature everywhere: $0 \le \mathrm{Scal}(g)$. -/
theorem scalarCurvature_nonneg (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (g : G) :
    0 ≤ cov.scalarCurvature g := by
  rw [cov.scalarCurvature_eq_sum g (stdOrthonormalBasis ℝ (TangentSpace I g))]
  exact Finset.sum_nonneg fun i _ ↦ hcov.ricciTensor_self_nonneg hL had g _

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group, the
scalar curvature at the identity vanishes if and only if the tangent Lie algebra $\mathfrak{g}$ is
abelian. -/
theorem scalarCurvature_one_eq_zero_iff_isLieAbelian (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    cov.scalarCurvature 1 = 0 ↔ IsLieAbelian (TangentSpace I (1 : G)) := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  rw [cov.scalarCurvature_eq_sum 1 b₀,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hcov.ricciTensor_self_nonneg hL had 1 (b₀ i))]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h i _ ↦ ?_⟩
  · have hcent (i : Fin (Module.finrank ℝ (TangentSpace I (1 : G)))) :
        b₀ i ∈ LieAlgebra.center ℝ (TangentSpace I (1 : G)) :=
      (hcov.ricciTensor_one_self_eq_zero_iff hL had (b₀ i)).mp (h i (Finset.mem_univ i))
    have hx : x ∈ LieAlgebra.center ℝ (TangentSpace I (1 : G)) := by
      rw [← b₀.toBasis.sum_repr x]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hcent i)
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hx
    exact hx y
  · rw [hcov.ricciTensor_one_self_eq_zero_iff hL had (b₀ i),
      ← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
    intro y
    exact h.trivial (b₀ i) y

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group, the
Riemann curvature tensor vanishes everywhere if and only if the tangent Lie algebra $\mathfrak{g}$
is abelian. -/
theorem curvatureTensor_eq_zero_iff_isLieAbelian (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    (∀ g : G, cov.curvatureTensor g = 0) ↔ IsLieAbelian (TangentSpace I (1 : G)) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_⟩, fun h g ↦ ?_⟩
  · refine (hcov.inner_curvatureTensor_one_eq_zero_iff hL had a b).mp ?_
    simp [h 1]
  · ext u v w
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
    obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    rw [hcov.curvatureTensor_mulInvariantVectorField hL had a b c g, h.trivial a b, zero_lie,
      smul_zero, mulInvariantVectorField_zero]
    rfl

/-- For an $\mathrm{ad}$-invariant left-invariant Riemannian metric on a smooth Lie group,
$\mathrm{Scal}(1) = 0$ if and only if the curvature tensor vanishes identically on $G$. -/
theorem scalarCurvature_one_eq_zero_iff_flat (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G)))) :
    cov.scalarCurvature 1 = 0 ↔ ∀ g : G, cov.curvatureTensor g = 0 :=
  (hcov.scalarCurvature_one_eq_zero_iff_isLieAbelian hL had).trans
    (hcov.curvatureTensor_eq_zero_iff_isLieAbelian hL had).symm

end CovariantDerivative.IsLeviCivitaConnection

namespace TauCeti

/-- The smooth left-invariant Riemannian metric constructed from an $\mathrm{Ad}$-invariant
positive-definite symmetric bilinear form on the Lie algebra of a smooth Lie group has parallel
curvature ($\nabla R = 0$). -/
theorem hasParallelCurvature_leftInvariantMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    (had : ∀ (g : G) (a c : TangentSpace I (1 : G)),
      b (Lie.adjointContinuousLinearMap g a) (Lie.adjointContinuousLinearMap g c) = b a c) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let m := leftInvariantMetric (m := ∞) (n := ∞) (by simp) b hsymm hpos
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle m
    (CovariantDerivative.leviCivitaConnection I G).HasParallelCurvature := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let m := leftInvariantMetric (m := ∞) (n := ∞) (by simp) b hsymm hpos
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨m.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle m
  exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I)
    |>.hasParallelCurvature
      (inner_mulInvariantVectorField_leftInvariantMetric (by simp) b hsymm hpos)
      (ContinuousLinearMap.lieInvariant_inner_leftInvariantMetric b hsymm hpos had)

end TauCeti

namespace TauCeti.Manifold

section KillingFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]

/-- On a smooth Lie group equipped with any $C^1$ left-invariant Riemannian metric, every
right-invariant vector field $X^R$ ($a \in \mathfrak{g}$) is a Killing vector field. -/
theorem isKillingField_mulRightInvariantVectorField
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (a : TangentSpace I (1 : G)) :
    IsKillingField I (mulRightInvariantVectorField a) := by
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  have htor := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := G) I
  rw [hcov.isMetricCompatible.isKillingField_iff htor]
  refine ⟨contMDiff_mulRightInvariantVectorField_infty a, fun g u v ↦ ?_⟩
  obtain ⟨(b : TangentSpace I (1 : G)), rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨(c : TangentSpace I (1 : G)), rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hLie := hcov.isMetricCompatible.mvfderiv_inner_sub_inner_mlieBracket htor
    ((contMDiff_mulRightInvariantVectorField_infty a).mdifferentiable (by simp) g)
    (mdifferentiableAt_mulInvariantVectorField b)
    (mdifferentiableAt_mulInvariantVectorField c)
  have hconst : (fun y : G ↦ inner ℝ (mulInvariantVectorField b y) (mulInvariantVectorField c y)) =
      fun _ ↦ inner ℝ b c :=
    funext fun y ↦ hL y b c
  rw [hconst, mvfderiv_const, zero_apply,
    TauCeti.Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField,
    TauCeti.Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField] at hLie
  simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, sub_zero] at hLie
  linarith

/-- On a smooth Lie group equipped with an $\mathrm{ad}$-invariant $C^1$ left-invariant Riemannian
metric, every left-invariant vector field $X^L$ ($a \in \mathfrak{g}$) is a Killing vector field. -/
theorem isKillingField_mulInvariantVectorField
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (a : TangentSpace I (1 : G)) :
    IsKillingField I (mulInvariantVectorField a) := by
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  have htor := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := G) I
  rw [hcov.isMetricCompatible.isKillingField_iff_inner_self htor]
  refine ⟨contMDiff_mulInvariantVectorField_infty a, fun g u ↦ ?_⟩
  obtain ⟨(b : TangentSpace I (1 : G)), rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  rw [hcov.apply_mulInvariantVectorField hL had b a g, hL, real_inner_smul_left,
    ← lie_skew b a, inner_neg_left]
  have hskew : inner ℝ ⁅a, b⁆ b = -inner ℝ b ⁅a, b⁆ := by
    simpa only [innerₗ_apply_apply] using had a b b
  have hcomm := real_inner_comm b ⁅a, b⁆
  linarith

end KillingFields

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]

/-- For any $C^1$ left-invariant Riemannian metric on a smooth finite-dimensional real Lie group,
the Riemannian divergence of every left-invariant vector field $X_a$ is constant and equals
$-\mathrm{tr}(\mathrm{ad}_a)$. -/
theorem divergence_mulInvariantVectorField
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (a : TangentSpace I (1 : G)) (g : G) :
    divergence I (mulInvariantVectorField a) g =
      -LieAlgebra.traceAd ℝ (TangentSpace I (1 : G)) a := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  rw [divergence_eq_sum_inner I (mulInvariantVectorField a) g (mulInvariantOrthonormalBasis hL g),
    LieAlgebra.traceAd_apply, LinearMap.trace_eq_sum_inner _ b₀, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulInvariantOrthonormalBasis_apply,
    hcov.inner_apply_mulInvariantVectorField hL (b₀ i) a (b₀ i) g,
    ← lie_skew (b₀ i) a, lie_self, inner_neg_left, inner_zero_left, LieAlgebra.ad_apply,
    real_inner_comm (b₀ i)]
  ring

/-- For any $C^1$ left-invariant Riemannian metric on a smooth finite-dimensional real Lie group,
every left-invariant vector field is divergence-free if and only if the tangent Lie algebra
$\mathfrak{g} = T_1 G$ is unimodular. -/
theorem forall_divergence_mulInvariantVectorField_eq_zero_iff
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b) :
    (∀ a : TangentSpace I (1 : G), divergence I (mulInvariantVectorField a) = 0) ↔
      LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)) := by
  rw [LieAlgebra.isUnimodular_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ funext fun g ↦ ?_⟩
  · have h1 := congrFun (h a) (1 : G)
    rw [divergence_mulInvariantVectorField hL a 1, Pi.zero_apply, neg_eq_zero,
      LieAlgebra.traceAd_apply] at h1
    exact h1
  · rw [divergence_mulInvariantVectorField hL a g, LieAlgebra.traceAd_apply, h a, neg_zero,
      Pi.zero_apply]

end Divergence

end TauCeti.Manifold

namespace TauCeti

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompactSpace G]

/-- The derivation Lie algebra `LeftInvariantDerivation I G` of a compact smooth finite-dimensional
real Lie group is unimodular. -/
theorem isUnimodular_leftInvariantDerivation_of_compactSpace :
    LieAlgebra.IsUnimodular ℝ (LeftInvariantDerivation I G) :=
  LieAlgebra.isUnimodular_of_center_sup_derivedSeries_one_eq_top
    (Lie.isCompl_center_derivedSeries_one_of_compactSpace (I := I) (G := G)).sup_eq_top

/-- The tangent Lie algebra `GroupLieAlgebra I G` of a compact smooth finite-dimensional real Lie
group is unimodular. -/
theorem isUnimodular_groupLieAlgebra_of_compactSpace :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I G) :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).isUnimodular_iff.mp
    isUnimodular_leftInvariantDerivation_of_compactSpace

/-- On a compact smooth finite-dimensional real Lie group $G$, every group adjoint automorphism
$\mathrm{Ad}_g \colon \mathfrak{g} \to \mathfrak{g}$ satisfies $\det(\mathrm{Ad}_g)^2 = 1$. -/
theorem sq_det_tangentAd_eq_one (g : G) :
    LinearMap.det (Lie.tangentAd (I := I) g).toLinearMap ^ 2 = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨b, -, hpos, had⟩ :=
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  have hnd : b.toBilinForm.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_of_anisotropic b.toBilinForm
      ((b.toBilinForm.posDef_toQuadraticMap_iff).mpr hpos).anisotropic
  have hiso : TauCeti.BilinForm.IsIsometry b.toBilinForm (Lie.tangentAd (I := I) g).toLinearMap :=
    TauCeti.BilinForm.isIsometry_iff.mpr fun x y ↦ by
      simpa only [ContinuousLinearMap.toBilinForm_apply, LieHom.coe_toLinearMap,
        LieEquiv.coe_toLieHom, Lie.tangentAd_apply] using had g x y
  exact hiso.det_sq_eq_one (Module.finBasis ℝ (GroupLieAlgebra I G))
    (mem_nonZeroDivisors_of_ne_zero
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp hnd))

end Compact

end TauCeti
