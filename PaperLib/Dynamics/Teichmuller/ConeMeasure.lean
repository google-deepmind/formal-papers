module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Radial Cone Scaling, Complexified Real Subspaces, and Homogeneous Cone Measures

We develop the topological, period-linear, and measure-theoretic cone infrastructure underlying
affine invariant submanifolds of strata of Abelian differentials:

1. **Quadratic radial cone scaling and proper immersions**: a positive-real scaling action on $X$
   with continuous positive area functional $A(r \cdot x) = r^2 A(x)$ identifies $X \simeq_t
   (0, \infty) \times X_1$ over $X_1 = A^{-1}(\{1\})$, while proper maps $\iota : N \to Y$ are
   closed with closed cone ranges and finite subcovers on compact preimages.
2. **Complexified real subspaces and Lebesgue scaling**: for an $m$-dimensional subspace $V \le W$,
   $V_{\mathbb{C}} = V \times V$ has dimension $2m$, is preserved by $J(x, y) = (-y, x)$ and
   $B \otimes \mathrm{id}_W$ ($\det = (\det B)^m$), transforms under $\gamma \in \mathrm{GL}(W)$
   with determinant $(\det(\gamma|_V))^2 > 0$, scales additive Haar measures by $(\det B)^m$, and is
   recovered among $J$-invariant subspaces from $(e^{t_0}, e^{-t_0})$ invariance ($t_0 \ne 0$).
3. **Homogeneous cone measures and mutual recovery**: pushing forward $\sigma_m(dr) = 2m r^{2m - 1}
   \,dr$ against a unit-area probability measure $\nu$ yields a $\sigma$-finite $2m$-homogeneous
   measure $\widetilde{\nu}_m$ satisfying $\widetilde{\nu}_m(C_R(B)) = R^{2m}\nu(B)$, polar
   integration, support compatibility, mutual recovery, and $\mathrm{SL}_2(\mathbb{R})$-invariance.

## Main declarations

- `Dynamics.IsQuadraticConeScaling`, `Dynamics.unitAreaLocus`, `Dynamics.radialConeMap`,
  `Dynamics.truncatedCone`, `Dynamics.radialConeHomeomorph`,
  `Dynamics.isClosed_cone_range_of_isProperMap`.
- `Dynamics.complexifiedSubspace`, `Dynamics.prodComplexStructure`, `Dynamics.prodMatTwoRealAct`,
  `Dynamics.prodMatTwoRealActSubspace`, `Dynamics.complexifiedTransitionEquiv`,
  `Dynamics.eq_complexifiedSubspace_of_hyperbolic_invariant`,
  `Dynamics.det_prodMatTwoRealActSubspace`, `Dynamics.addHaar_image_prodMatTwoRealActSubspace`,
  `Dynamics.map_specialLinearGroup_addHaar_complexifiedSubspace`.
- `Dynamics.radialWeightMeasure`, `Dynamics.homogeneousConeMeasure`,
  `Dynamics.homogeneousConeMeasure_smul_set`, `Dynamics.homogeneousConeMeasure_truncatedCone`,
  `Dynamics.lintegral_homogeneousConeMeasure`, `Dynamics.support_homogeneousConeMeasure`,
  `Dynamics.eq_smul_homogeneousConeMeasure_of_homogeneous`,
  `Dynamics.smulInvariantMeasure_homogeneousConeMeasure_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasurableSpace Set Filter Topology intervalIntegral
open scoped ENNReal Pointwise MatrixGroups

namespace Dynamics

/-! ### Quadratic radial cone scaling and radial homeomorphisms -/

section RadialConeDefs

/-- The unit-area hypersurface `{x : X | A x = 1}` cut out by `A : X → ℝ`. -/
def unitAreaLocus {X : Type*} (A : X → ℝ) : Set X := {x : X | A x = 1}

/-- Definitional expansion of `Dynamics.unitAreaLocus`. -/
lemma unitAreaLocus_def {X : Type*} (A : X → ℝ) : unitAreaLocus A = {x : X | A x = 1} := rfl

/-- Membership characterization for `Dynamics.unitAreaLocus`. -/
@[simp, grind =] lemma mem_unitAreaLocus_iff {X : Type*} {A : X → ℝ} {x : X} :
    x ∈ unitAreaLocus A ↔ A x = 1 := Iff.rfl

section RadialConeSMul
variable {X : Type*} [MulAction {r : ℝ // 0 < r} X]

/-- The radial cone parametrization `(r, y) ↦ r • y` on `{r : ℝ // 0 < r} × unitAreaLocus A`. -/
def radialConeMap (A : X → ℝ) (p : {r : ℝ // 0 < r} × unitAreaLocus A) : X := p.1 • (p.2 : X)

/-- Definitional expansion of `Dynamics.radialConeMap`. -/
lemma radialConeMap_def (A : X → ℝ) : radialConeMap A = fun p ↦ p.1 • (p.2 : X) := rfl

/-- Evaluation of `Dynamics.radialConeMap` on a pair `(r, y)`. -/
@[simp, grind =] lemma radialConeMap_apply (A : X → ℝ) (p : {r : ℝ // 0 < r} × unitAreaLocus A) :
    radialConeMap A p = p.1 • (p.2 : X) := rfl

/-- The truncated cone `{r • y | 0 < r ≤ R, y ∈ B}` of radius `R` over `B ⊆ unitAreaLocus A`. -/
def truncatedCone (A : X → ℝ) (R : ℝ) (B : Set (unitAreaLocus A)) : Set X :=
  {x : X | ∃ r : {r : ℝ // 0 < r}, (r : ℝ) ≤ R ∧ ∃ y ∈ B, r • (y : X) = x}

/-- Definitional expansion of `Dynamics.truncatedCone`. -/
lemma truncatedCone_def (A : X → ℝ) (R : ℝ) (B : Set (unitAreaLocus A)) :
    truncatedCone A R B = {x | ∃ r : {r : ℝ // 0 < r}, (r : ℝ) ≤ R ∧ ∃ y ∈ B, r • (y : X) = x} :=
  rfl

/-- Membership characterization for `Dynamics.truncatedCone`. -/
@[simp, grind =] lemma mem_truncatedCone_iff {A : X → ℝ} {R : ℝ} {B : Set (unitAreaLocus A)}
    {x : X} : x ∈ truncatedCone A R B ↔
      ∃ r : {r : ℝ // 0 < r}, (r : ℝ) ≤ R ∧ ∃ y ∈ B, r • (y : X) = x := Iff.rfl
end RadialConeSMul
end RadialConeDefs

section RadialCone
variable {X : Type*} [TopologicalSpace X] [MulAction {r : ℝ // 0 < r} X]

/-- Mixin predicate asserting that `A : X → ℝ` is a continuous positive area functional transforming
quadratically under a continuous action of `{r : ℝ // 0 < r}` on `X`. -/
class IsQuadraticConeScaling (A : X → ℝ) : Prop where
  /-- Continuity of the area functional `A : X → ℝ`. -/
  continuous_area : Continuous A
  /-- Joint continuity of the positive-real radial scaling action on `X`. -/
  continuousSMul : ContinuousSMul {r : ℝ // 0 < r} X
  /-- Strict positivity of `A x` at every point `x : X`. -/
  area_pos : ∀ x : X, 0 < A x
  /-- Quadratic scaling law `A (r • x) = r^2 * A x` for positive real scalars `r`. -/
  area_smul : ∀ (r : {r : ℝ // 0 < r}) (x : X), A (r • x) = (r : ℝ) ^ 2 * A x

/-- Unpack `IsQuadraticConeScaling A` into continuity, continuous scaling, positivity, and
quadratic homogeneity. -/
@[simp, grind =] theorem isQuadraticConeScaling_iff {A : X → ℝ} :
    IsQuadraticConeScaling A ↔
      Continuous A ∧ ContinuousSMul {r : ℝ // 0 < r} X ∧ (∀ x : X, 0 < A x) ∧
        ∀ (r : {r : ℝ // 0 < r}) (x : X), A (r • x) = (r : ℝ) ^ 2 * A x :=
  ⟨fun h ↦ ⟨h.continuous_area, h.continuousSMul, h.area_pos, h.area_smul⟩,
    fun ⟨hc, hsmul, hpos, hsq⟩ ↦ ⟨hc, hsmul, hpos, hsq⟩⟩

/-- Under `IsQuadraticConeScaling A`, the unit-area locus `unitAreaLocus A` is closed in `X`. -/
theorem isClosed_unitAreaLocus (A : X → ℝ) [IsQuadraticConeScaling A] :
    IsClosed (unitAreaLocus A) :=
  isClosed_singleton.preimage (IsQuadraticConeScaling.continuous_area (A := A))

/-- Normalizing any `x : X` by `(√(A x))⁻¹` lands in `unitAreaLocus A`. -/
theorem inv_sqrt_smul_mem_unitAreaLocus (A : X → ℝ) [IsQuadraticConeScaling A] (x : X) :
    (⟨(√(A x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x))⟩ :
        {r : ℝ // 0 < r}) • x ∈ unitAreaLocus A := by
  have hpos : 0 < A x := IsQuadraticConeScaling.area_pos (A := A) x
  rw [mem_unitAreaLocus_iff, IsQuadraticConeScaling.area_smul (A := A)]
  dsimp only; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Under `IsQuadraticConeScaling A`, `{r : ℝ // 0 < r} × unitAreaLocus A ≃ₜ X` via `(r, y) ↦ r • y`
with inverse `x ↦ (√(A x), (√(A x))⁻¹ • x)`. -/
def radialConeHomeomorph (A : X → ℝ) [IsQuadraticConeScaling A] :
    ({r : ℝ // 0 < r} × unitAreaLocus A) ≃ₜ X where
  toFun := radialConeMap A
  invFun x :=
    (⟨√(A x), Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x)⟩,
      ⟨(⟨(√(A x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x))⟩ :
          {r : ℝ // 0 < r}) • x, inv_sqrt_smul_mem_unitAreaLocus A x⟩)
  left_inv := by
    rintro ⟨r, y, hy⟩
    have hsqrt : √(A (r • y)) = (r : ℝ) := by
      rw [IsQuadraticConeScaling.area_smul (A := A), show A y = 1 from hy, mul_one,
        Real.sqrt_sq r.property.le]
    ext
    · exact hsqrt
    · dsimp only [radialConeMap]
      rw [show (⟨(√(A (r • y)))⁻¹, inv_pos.2 (Real.sqrt_pos.2
          (IsQuadraticConeScaling.area_pos (A := A) (r • y)))⟩ : {r : ℝ // 0 < r}) = r⁻¹ from
        Subtype.ext (congrArg Inv.inv hsqrt), inv_smul_smul]
  right_inv x := by
    dsimp only [radialConeMap]; rw [← mul_smul]
    rw [show (⟨√(A x), Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x)⟩ :
          {r : ℝ // 0 < r}) * ⟨(√(A x))⁻¹, inv_pos.2 (Real.sqrt_pos.2
            (IsQuadraticConeScaling.area_pos (A := A) x))⟩ = 1 from
        Subtype.ext (mul_inv_cancel₀ (Real.sqrt_pos.2
          (IsQuadraticConeScaling.area_pos (A := A) x)).ne'), one_smul]
  continuous_toFun := by
    have : ContinuousSMul {r : ℝ // 0 < r} X := IsQuadraticConeScaling.continuousSMul (A := A)
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  continuous_invFun := by
    have : ContinuousSMul {r : ℝ // 0 < r} X := IsQuadraticConeScaling.continuousSMul (A := A)
    have hsqrt : Continuous fun x : X ↦ √(A x) :=
      Real.continuous_sqrt.comp (IsQuadraticConeScaling.continuous_area (A := A))
    have hinv := (Continuous.inv₀ hsqrt fun x ↦
      (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x)).ne').subtype_mk
      fun x ↦ inv_pos.2 (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x))
    exact (hsqrt.subtype_mk _).prodMk ((hinv.smul continuous_id).subtype_mk _)

/-- The underlying map of `Dynamics.radialConeHomeomorph` is `Dynamics.radialConeMap`. -/
lemma radialConeHomeomorph_def (A : X → ℝ) [IsQuadraticConeScaling A] :
    (radialConeHomeomorph A : ({r : ℝ // 0 < r} × unitAreaLocus A) → X) = radialConeMap A := rfl

/-- Forward evaluation of `Dynamics.radialConeHomeomorph` as scalar multiplication. -/
@[simp, grind =] lemma radialConeHomeomorph_apply (A : X → ℝ) [IsQuadraticConeScaling A]
    (p : {r : ℝ // 0 < r} × unitAreaLocus A) : radialConeHomeomorph A p = p.1 • (p.2 : X) := rfl

/-- Explicit formula for the inverse of `Dynamics.radialConeHomeomorph`. -/
@[simp, grind =] lemma radialConeHomeomorph_symm_apply (A : X → ℝ) [IsQuadraticConeScaling A]
    (x : X) : (radialConeHomeomorph A).symm x =
      (⟨√(A x), Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x)⟩,
        ⟨(⟨(√(A x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x))⟩ :
            {r : ℝ // 0 < r}) • x, inv_sqrt_smul_mem_unitAreaLocus A x⟩) := rfl

/-- The radial coordinate of `(radialConeHomeomorph A).symm x` equals `√(A x)`. -/
@[simp, grind =] lemma coe_radialConeHomeomorph_symm_fst (A : X → ℝ) [IsQuadraticConeScaling A]
    (x : X) : (((radialConeHomeomorph A).symm x).1 : ℝ) = √(A x) := rfl

/-- The unit-area coordinate of `(radialConeHomeomorph A).symm x` equals `(√(A x))⁻¹ • x`. -/
@[simp, grind =] lemma coe_radialConeHomeomorph_symm_snd (A : X → ℝ) [IsQuadraticConeScaling A]
    (x : X) : (((radialConeHomeomorph A).symm x).2 : X) =
      (⟨(√(A x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (IsQuadraticConeScaling.area_pos (A := A) x))⟩ :
        {r : ℝ // 0 < r}) • x := rfl

/-- Preimage of a truncated cone under `Dynamics.radialConeHomeomorph` for `0 < R`. -/
@[simp] lemma preimage_radialConeHomeomorph_truncatedCone (A : X → ℝ) [IsQuadraticConeScaling A]
    {R : ℝ} (hR : 0 < R) (B : Set (unitAreaLocus A)) :
    radialConeHomeomorph A ⁻¹' truncatedCone A R B = Iic ⟨R, hR⟩ ×ˢ B := by
  ext ⟨r, y⟩; simp only [mem_preimage, mem_truncatedCone_iff, mem_prod, mem_Iic]
  refine ⟨fun ⟨r', hr'R, y', hy'B, heq⟩ ↦ ?_, fun ⟨hrR, hyB⟩ ↦ ⟨r, hrR, y, hyB, rfl⟩⟩
  rcases Prod.mk.inj ((radialConeHomeomorph A).injective heq) with ⟨rfl, rfl⟩; exact ⟨hr'R, hy'B⟩

end RadialCone

/-! ### Proper immersions and closedness of radial cones -/

section ProperImmersion

/-- If `ι : N → unitAreaLocus A` is proper, `radialConeMap A '' (univ ×ˢ range ι)` is closed. -/
theorem isClosed_cone_range_of_isProperMap {N X : Type*} [TopologicalSpace N]
    [TopologicalSpace X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsQuadraticConeScaling A]
    {ι : N → unitAreaLocus A} (hι : IsProperMap ι) :
    IsClosed (radialConeMap A '' (univ ×ˢ range ι)) :=
  (radialConeHomeomorph A).isClosedMap _ (isClosed_univ.prod hι.isClosed_range)

end ProperImmersion

/-! ### Complexified real subspaces, hyperbolic real-structure recovery, and Haar scaling -/

section ComplexifiedSubspace

section ExplicitCarrier
variable (W : Type*) [AddCommGroup W] [Module ℝ W]

/-- The standard product complex structure `J (x, y) = (-y, x)` on `W × W`. -/
def prodComplexStructure : (W × W) →ₗ[ℝ] (W × W) := (LinearEquiv.skewSwap ℝ W W).toLinearMap

/-- Definitional expansion of `Dynamics.prodComplexStructure`. -/
lemma prodComplexStructure_def :
    prodComplexStructure W = (LinearEquiv.skewSwap ℝ W W).toLinearMap := rfl

end ExplicitCarrier

section GeneralMatTwoAct
variable {R : Type*} [CommSemiring R] (W : Type*) [AddCommMonoid W] [Module R W]

/-- The `R`-linear action `B ⊗ id_W` of `B : Matrix (Fin 2) (Fin 2) R` on `W × W`. -/
def prodMatTwoRealAct (B : Matrix (Fin 2) (Fin 2) R) : (W × W) →ₗ[R] (W × W) where
  toFun z := (B 0 0 • z.1 + B 0 1 • z.2, B 1 0 • z.1 + B 1 1 • z.2)
  map_add' z w := by ext <;> simp [smul_add, add_add_add_comm]
  map_smul' c z := by ext <;> simp [smul_add, smul_comm c]

/-- Coordinate evaluation of `Dynamics.prodMatTwoRealAct`. -/
@[simp, grind =] lemma prodMatTwoRealAct_apply (B : Matrix (Fin 2) (Fin 2) R) (z : W × W) :
    prodMatTwoRealAct W B z = (B 0 0 • z.1 + B 0 1 • z.2, B 1 0 • z.1 + B 1 1 • z.2) := rfl

/-- The identity matrix acts as `LinearMap.id` under `Dynamics.prodMatTwoRealAct`. -/
@[simp] lemma prodMatTwoRealAct_one : prodMatTwoRealAct (R := R) W 1 = LinearMap.id := by
  ext z <;> simp

/-- Multiplicativity of `Dynamics.prodMatTwoRealAct` under matrix multiplication. -/
@[simp] lemma prodMatTwoRealAct_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    prodMatTwoRealAct W (A * B) = prodMatTwoRealAct W A ∘ₗ prodMatTwoRealAct W B := by
  ext z <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_smul]
end GeneralMatTwoAct

section ModuleDefs
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Coordinate evaluation `prodComplexStructure W (x, y) = (-y, x)`. -/
@[simp, grind =] lemma prodComplexStructure_apply (z : W × W) :
    prodComplexStructure W z = (-z.2, z.1) := rfl

/-- The complexification `V × V` of a real subspace `V : Submodule ℝ W` inside `W × W`. -/
def complexifiedSubspace (V : Submodule ℝ W) : Submodule ℝ (W × W) := V.prod V

/-- Definitional expansion of `Dynamics.complexifiedSubspace`. -/
lemma complexifiedSubspace_def (V : Submodule ℝ W) : complexifiedSubspace V = V.prod V := rfl

/-- Membership characterization for `Dynamics.complexifiedSubspace`. -/
@[simp, grind =] lemma mem_complexifiedSubspace_iff {V : Submodule ℝ W} {z : W × W} :
    z ∈ complexifiedSubspace V ↔ z.1 ∈ V ∧ z.2 ∈ V := Iff.rfl

/-- Every `complexifiedSubspace V` is `prodComplexStructure W`-invariant. -/
theorem mem_complexifiedSubspace_prodComplexStructure (V : Submodule ℝ W) {z : W × W}
    (hz : z ∈ complexifiedSubspace V) : prodComplexStructure W z ∈ complexifiedSubspace V :=
  ⟨V.neg_mem hz.2, hz.1⟩

/-- Every `complexifiedSubspace V` is invariant under `prodMatTwoRealAct W B`. -/
theorem mem_complexifiedSubspace_prodMatTwoRealAct (V : Submodule ℝ W)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    {z : W × W} (hz : z ∈ complexifiedSubspace V) :
    prodMatTwoRealAct W B z ∈ complexifiedSubspace V :=
  ⟨V.add_mem (V.smul_mem _ hz.1) (V.smul_mem _ hz.2),
    V.add_mem (V.smul_mem _ hz.1) (V.smul_mem _ hz.2)⟩

/-- Restriction of `prodMatTwoRealAct W B` to an endomorphism of `complexifiedSubspace V`. -/
def prodMatTwoRealActSubspace (V : Submodule ℝ W) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    complexifiedSubspace V →ₗ[ℝ] complexifiedSubspace V :=
  (prodMatTwoRealAct W B).restrict fun _ ↦ mem_complexifiedSubspace_prodMatTwoRealAct V B

/-- Definitional expansion of `Dynamics.prodMatTwoRealActSubspace`. -/
lemma prodMatTwoRealActSubspace_def (V : Submodule ℝ W) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatTwoRealActSubspace V B =
      (prodMatTwoRealAct W B).restrict fun _ ↦ mem_complexifiedSubspace_prodMatTwoRealAct V B :=
  rfl

/-- Coercion evaluation of `Dynamics.prodMatTwoRealActSubspace` into `W × W`. -/
@[simp, grind =] lemma coe_prodMatTwoRealActSubspace_apply (V : Submodule ℝ W)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (z : complexifiedSubspace V) :
    (prodMatTwoRealActSubspace V B z : W × W) = prodMatTwoRealAct W B z := rfl

/-- The identity matrix acts as `LinearMap.id` on `complexifiedSubspace V`. -/
@[simp] lemma prodMatTwoRealActSubspace_one (V : Submodule ℝ W) :
    prodMatTwoRealActSubspace V 1 = LinearMap.id := by ext ⟨z, hz⟩ <;> simp

/-- Multiplicativity of `Dynamics.prodMatTwoRealActSubspace` under matrix multiplication. -/
@[simp] lemma prodMatTwoRealActSubspace_mul (V : Submodule ℝ W) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatTwoRealActSubspace V (A * B) =
      prodMatTwoRealActSubspace V A ∘ₗ prodMatTwoRealActSubspace V B := by
  ext ⟨z, hz⟩ <;> simp [smul_add, smul_smul]

private def complexifiedProdEquiv (V : Submodule ℝ W) : complexifiedSubspace V ≃ₗ[ℝ] V × V where
  toFun z := (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
  invFun z := ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- **Hyperbolic real-structure criterion**: if `L ≤ W × W` is `prodComplexStructure W`-invariant
and preserved by `(x, y) ↦ (e^{t₀} • x, e^{-t₀} • y)` for some `t₀ ≠ 0`, then
`L = complexifiedSubspace (L.comap (LinearMap.inl ℝ W W))`. -/
theorem eq_complexifiedSubspace_of_hyperbolic_invariant {L : Submodule ℝ (W × W)}
    (hJ : ∀ z ∈ L, prodComplexStructure W z ∈ L) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (hgt : ∀ z : W × W, z ∈ L → (Real.exp t₀ • z.1, Real.exp (-t₀) • z.2) ∈ L) :
    L = complexifiedSubspace (L.comap (LinearMap.inl ℝ W W)) := by
  have hdiff : Real.exp t₀ - Real.exp (-t₀) ≠ 0 := fun hsub ↦
    ht₀ (by linarith [Real.exp_injective (sub_eq_zero.mp hsub)])
  ext ⟨x, y⟩; simp only [mem_complexifiedSubspace_iff, Submodule.mem_comap, LinearMap.inl_apply]
  refine ⟨fun hxy ↦ ?_, fun ⟨hx, hy⟩ ↦ by simpa using L.add_mem hx (hJ (y, 0) hy)⟩
  have hsub : ((Real.exp t₀ - Real.exp (-t₀)) • x, (0 : W)) ∈ L := by
    simpa [sub_smul] using L.sub_mem (hgt (x, y) hxy) (L.smul_mem (Real.exp (-t₀)) hxy)
  have hx : (x, (0 : W)) ∈ L := by
    simpa [inv_smul_smul₀ hdiff] using L.smul_mem (Real.exp t₀ - Real.exp (-t₀))⁻¹ hsub
  exact ⟨hx, by simpa using L.neg_mem (hJ (0, y) (by simpa using L.sub_mem hxy hx))⟩

/-- For any `γ : W ≃ₗ[ℝ] W`, `(x, y) ↦ (γ x, γ y)` restricts to an isomorphism
`complexifiedSubspace V ≃ₗ[ℝ] complexifiedSubspace (V.map γ)`. -/
def complexifiedTransitionEquiv (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W) :
    complexifiedSubspace V ≃ₗ[ℝ] complexifiedSubspace (V.map (γ : W →ₗ[ℝ] W)) where
  toFun z := ⟨(γ z.val.1, γ z.val.2), ⟨z.val.1, z.property.1, rfl⟩, ⟨z.val.2, z.property.2, rfl⟩⟩
  invFun z := ⟨(γ.symm z.val.1, γ.symm z.val.2),
    by rcases z.property.1 with ⟨u, hu, hu_eq⟩; simpa [← hu_eq] using hu,
    by rcases z.property.2 with ⟨v, hv, hv_eq⟩; simpa [← hv_eq] using hv⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Coercion evaluation of `Dynamics.complexifiedTransitionEquiv` into `W × W`. -/
@[simp, grind =] lemma coe_complexifiedTransitionEquiv_apply (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W)
    (z : complexifiedSubspace V) :
    (complexifiedTransitionEquiv V γ z : W × W) = (γ z.val.1, γ z.val.2) := rfl

/-- Coercion evaluation of `(complexifiedTransitionEquiv V γ).symm` into `W × W`. -/
@[simp, grind =] lemma coe_complexifiedTransitionEquiv_symm_apply (V : Submodule ℝ W)
    (γ : W ≃ₗ[ℝ] W) (z : complexifiedSubspace (V.map (γ : W →ₗ[ℝ] W))) :
    ((complexifiedTransitionEquiv V γ).symm z : W × W) = (γ.symm z.val.1, γ.symm z.val.2) := rfl

/-- When `γ : W ≃ₗ[ℝ] W` preserves `V`, `(x, y) ↦ (γ x, γ y)` induces an endomorphism of
`complexifiedSubspace V`. -/
def complexifiedTransitionEnd (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W) (hγ : ∀ v ∈ V, γ v ∈ V) :
    complexifiedSubspace V →ₗ[ℝ] complexifiedSubspace V :=
  LinearMap.restrict ((γ : W →ₗ[ℝ] W).prodMap (γ : W →ₗ[ℝ] W))
    (p := complexifiedSubspace V) (q := complexifiedSubspace V) fun _ hz ↦ ⟨hγ _ hz.1, hγ _ hz.2⟩

/-- Definitional expansion of `Dynamics.complexifiedTransitionEnd`. -/
lemma complexifiedTransitionEnd_def (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W) (hγ : ∀ v ∈ V, γ v ∈ V) :
    complexifiedTransitionEnd V γ hγ =
      LinearMap.restrict ((γ : W →ₗ[ℝ] W).prodMap (γ : W →ₗ[ℝ] W))
        (p := complexifiedSubspace V) (q := complexifiedSubspace V)
        fun _ hz ↦ ⟨hγ _ hz.1, hγ _ hz.2⟩ := rfl

/-- Coercion evaluation of `Dynamics.complexifiedTransitionEnd` into `W × W`. -/
@[simp, grind =] lemma coe_complexifiedTransitionEnd_apply (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W)
    (hγ : ∀ v ∈ V, γ v ∈ V) (z : complexifiedSubspace V) :
    (complexifiedTransitionEnd V γ hγ z : W × W) = (γ z.val.1, γ z.val.2) := rfl

end ModuleDefs

section FiniteDimSubspace
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- The real dimension of `complexifiedSubspace V` is `2 * Module.finrank ℝ V`. -/
theorem finrank_complexifiedSubspace (V : Submodule ℝ W) :
    Module.finrank ℝ (complexifiedSubspace V) = 2 * Module.finrank ℝ V := by
  rw [(complexifiedProdEquiv V).finrank_eq, Module.finrank_prod, two_mul]

/-- On any `γ`-invariant subspace `V ≤ W` (`[FiniteDimensional ℝ W]`),
`complexifiedTransitionEnd V γ hγ` has determinant `(LinearMap.det (γ|_V)) ^ 2`. -/
theorem det_complexifiedTransitionEnd (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W)
    (hγ : ∀ v ∈ V, γ v ∈ V) :
    LinearMap.det (complexifiedTransitionEnd V γ hγ) =
      LinearMap.det ((γ : W →ₗ[ℝ] W).restrict hγ) ^ 2 := by
  let e1 : complexifiedSubspace V ≃ₗ[ℝ] V × V := complexifiedProdEquiv V
  let γV : V →ₗ[ℝ] V := (γ : W →ₗ[ℝ] W).restrict hγ
  have hconj : complexifiedTransitionEnd V γ hγ =
      (e1.symm : V × V →ₗ[ℝ] complexifiedSubspace V) ∘ₗ
        γV.prodMap γV ∘ₗ (e1.symm.symm : complexifiedSubspace V →ₗ[ℝ] V × V) := by
    ext ⟨⟨x, y⟩, hx, hy⟩ <;> rfl
  rw [hconj, LinearMap.det_conj (γV.prodMap γV) e1.symm, LinearMap.det_prodMap, sq]

/-- When `V.map γ = V`, `complexifiedTransitionEnd` has strictly positive determinant. -/
theorem det_complexifiedTransitionEnd_pos (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W)
    (hγ : V.map (γ : W →ₗ[ℝ] W) = V) :
    0 < LinearMap.det (complexifiedTransitionEnd V γ
      (fun _ hu ↦ hγ ▸ Submodule.mem_map_of_mem hu)) := by
  have hmem : ∀ u ∈ V, γ u ∈ V := fun _ hu ↦ hγ ▸ Submodule.mem_map_of_mem hu
  have hmem_symm : ∀ w ∈ V, γ.symm w ∈ V := fun w hw ↦ by
    rw [← hγ] at hw; rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; simpa using hu
  let γV_equiv : V ≃ₗ[ℝ] V :=
    { toFun := (γ : W →ₗ[ℝ] W).restrict hmem, invFun := (γ.symm : W →ₗ[ℝ] W).restrict hmem_symm
      left_inv := fun v ↦ Subtype.ext (γ.symm_apply_apply v.val)
      right_inv := fun v ↦ Subtype.ext (γ.apply_symm_apply v.val)
      map_add' := map_add _, map_smul' := map_smul _ }
  rw [det_complexifiedTransitionEnd V γ hmem]
  exact sq_pos_of_ne_zero (LinearEquiv.isUnit_det' γV_equiv).ne_zero

/-- When `|LinearMap.det (γ|_V)| = 1`, `complexifiedTransitionEnd V γ hγ` has determinant `1`. -/
theorem det_complexifiedTransitionEnd_eq_one_of_abs_eq_one (V : Submodule ℝ W) (γ : W ≃ₗ[ℝ] W)
    (hγ : ∀ v ∈ V, γ v ∈ V) (hdet : |LinearMap.det ((γ : W →ₗ[ℝ] W).restrict hγ)| = 1) :
    LinearMap.det (complexifiedTransitionEnd V γ hγ) = 1 := by
  rw [det_complexifiedTransitionEnd V γ hγ, ← sq_abs, hdet, one_pow]

private def sumEquivProdFinTwo (α : Type*) : (α ⊕ α) ≃ (Fin 2 × α) where
  toFun | Sum.inl a => (0, a) | Sum.inr a => (1, a)
  invFun p := match p.1 with | 0 => Sum.inl p.2 | 1 => Sum.inr p.2
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases i <;> rfl

/-- For every subspace `V ≤ W` (`[FiniteDimensional ℝ W]`) and `B : Matrix (Fin 2) (Fin 2) ℝ`,
`prodMatTwoRealActSubspace V B` has real determinant `B.det ^ Module.finrank ℝ V`. -/
theorem det_prodMatTwoRealActSubspace (V : Submodule ℝ W) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (prodMatTwoRealActSubspace V B) = B.det ^ Module.finrank ℝ V := by
  classical
  let m := Module.finrank ℝ V
  let bV : Module.Basis (Fin m) ℝ V := Module.finBasis ℝ V
  let e1 : complexifiedSubspace V ≃ₗ[ℝ] V × V := complexifiedProdEquiv V
  have hconj : prodMatTwoRealActSubspace V B =
      (e1.symm : V × V →ₗ[ℝ] complexifiedSubspace V) ∘ₗ
        prodMatTwoRealAct V B ∘ₗ (e1.symm.symm : complexifiedSubspace V →ₗ[ℝ] V × V) := by
    ext ⟨⟨x, y⟩, hx, hy⟩ <;> rfl
  let b : Module.Basis (Fin 2 × Fin m) ℝ (V × V) :=
    (bV.prod bV).reindex (sumEquivProdFinTwo (Fin m))
  rw [hconj, LinearMap.det_conj (prodMatTwoRealAct V B) e1.symm, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (prodMatTwoRealAct V B) =
      Matrix.blockDiagonal (fun _ : Fin m ↦ B) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [b, LinearMap.toMatrix_apply, Module.Basis.coe_reindex, Function.comp_apply,
      Module.Basis.repr_reindex_apply, Matrix.blockDiagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [sumEquivProdFinTwo, prodMatTwoRealAct, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, bV.repr_self,
        Finsupp.single_apply]
  rw [hmat, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end FiniteDimSubspace

section HaarScaling
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- For any additive Haar measure `μ` on `complexifiedSubspace V` and `0 < B.det`,
`prodMatTwoRealActSubspace V B` scales `μ E` by `B.det ^ Module.finrank ℝ V`. -/
theorem addHaar_image_prodMatTwoRealActSubspace (V : Submodule ℝ W)
    (μ : Measure (complexifiedSubspace V)) [μ.IsAddHaarMeasure]
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (E : Set (complexifiedSubspace V)) :
    μ (prodMatTwoRealActSubspace V B '' E) = ENNReal.ofReal (B.det ^ Module.finrank ℝ V) * μ E := by
  rw [Measure.addHaar_image_linearMap, det_prodMatTwoRealActSubspace, abs_of_pos (pow_pos hB _)]

/-- For any additive Haar measure `μ` on `complexifiedSubspace V` and `0 < B.det`,
`Measure.map (prodMatTwoRealActSubspace V B) μ = (B.det ^ Module.finrank ℝ V)⁻¹ • μ`. -/
theorem map_prodMatTwoRealActSubspace_addHaar (V : Submodule ℝ W)
    (μ : Measure (complexifiedSubspace V)) [μ.IsAddHaarMeasure]
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) :
    Measure.map (prodMatTwoRealActSubspace V B) μ =
      ENNReal.ofReal ((B.det ^ Module.finrank ℝ V)⁻¹) • μ := by
  have hdet : LinearMap.det (prodMatTwoRealActSubspace V B) ≠ 0 := by
    rw [det_prodMatTwoRealActSubspace]; exact (pow_pos hB _).ne'
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet, det_prodMatTwoRealActSubspace,
    abs_of_pos (inv_pos.2 (pow_pos hB _))]

/-- Pushforward mass `((prodMatTwoRealActSubspace V B)_* μ) E = (det B)^{-m} μ E` (`0 < B.det`). -/
theorem addHaar_preimage_prodMatTwoRealActSubspace (V : Submodule ℝ W)
    (μ : Measure (complexifiedSubspace V)) [μ.IsAddHaarMeasure]
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) (E : Set (complexifiedSubspace V)) :
    (Measure.map (prodMatTwoRealActSubspace V B) μ) E =
      ENNReal.ofReal ((B.det ^ Module.finrank ℝ V)⁻¹) * μ E := by
  rw [map_prodMatTwoRealActSubspace_addHaar V μ hB, smul_apply, smul_eq_mul]

/-- Every `g : SL(2, ℝ)` preserves every additive Haar measure `μ` on `complexifiedSubspace V`. -/
theorem map_specialLinearGroup_addHaar_complexifiedSubspace (V : Submodule ℝ W)
    (μ : Measure (complexifiedSubspace V)) [μ.IsAddHaarMeasure] (g : SL(2, ℝ)) :
    Measure.map (prodMatTwoRealActSubspace V (g : Matrix (Fin 2) (Fin 2) ℝ)) μ = μ := by
  rw [map_prodMatTwoRealActSubspace_addHaar V μ (by simp)]; simp

/-- Positive scaling `r • E` (`0 < r`) scales additive Haar `μ` by `r ^ (2 * finrank ℝ V)`. -/
theorem addHaar_smul_complexifiedSubspace (V : Submodule ℝ W)
    (μ : Measure (complexifiedSubspace V)) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) (E : Set (complexifiedSubspace V)) :
    μ (r • E) = ENNReal.ofReal (r ^ (2 * Module.finrank ℝ V)) * μ E := by
  rw [Measure.addHaar_smul μ r E, finrank_complexifiedSubspace, abs_of_pos (pow_pos hr _)]

end HaarScaling
end ComplexifiedSubspace

/-! ### Homogeneous cone measures, polar integration, and mutual cone normalization recovery -/

section ConeMeasure

/-- The radial weight measure `σ_m(dr) = 2m r^{2m - 1} dr` on `{r : ℝ // 0 < r}`. -/
def radialWeightMeasure (m : ℕ) : Measure {r : ℝ // 0 < r} :=
  (Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ)).withDensity
    fun r ↦ ENNReal.ofReal (2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1))

/-- Definitional expansion of `Dynamics.radialWeightMeasure`. -/
lemma radialWeightMeasure_def (m : ℕ) :
    radialWeightMeasure m =
      (Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ)).withDensity
        fun r ↦ ENNReal.ofReal (2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1)) := rfl

private lemma measurableEmbedding_posReal_val :
    MeasurableEmbedding (Subtype.val : {r : ℝ // 0 < r} → ℝ) :=
  MeasurableEmbedding.subtypeVal (s := {r : ℝ | 0 < r}) measurableSet_Ioi

private lemma lintegral_comap_posReal (f : ℝ → ℝ≥0∞) :
    ∫⁻ r : {r : ℝ // 0 < r}, f r
        ∂Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ) =
      ∫⁻ r in Ioi (0 : ℝ), f r := by
  have hmap : Measure.map (Subtype.val : {r : ℝ // 0 < r} → ℝ)
      (Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ)) =
      (volume : Measure ℝ).restrict {r : ℝ | 0 < r} :=
    map_comap_subtypeVal (s := {r : ℝ | 0 < r}) measurableSet_Ioi _
  rw [← measurableEmbedding_posReal_val.lintegral_map, hmap]; rfl

private lemma setLIntegral_comap_posReal (t : Set {r : ℝ // 0 < r}) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in t, f r ∂Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ) =
      ∫⁻ r in (Subtype.val : {r : ℝ // 0 < r} → ℝ) '' t, f r := by
  have hmeas : MeasurableSet {r : ℝ | 0 < r} := measurableSet_Ioi
  have hmap : Measure.map (Subtype.val : {r : ℝ // 0 < r} → ℝ)
      (Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ)
        ((volume : Measure ℝ).restrict ((Subtype.val : {r : ℝ // 0 < r} → ℝ) '' t))) =
      ((volume : Measure ℝ).restrict ((Subtype.val : {r : ℝ // 0 < r} → ℝ) '' t)).restrict
        {r : ℝ | 0 < r} := map_comap_subtypeVal (s := {r : ℝ | 0 < r}) hmeas _
  rw [measurableEmbedding_posReal_val.restrict_comap,
    ← measurableEmbedding_posReal_val.lintegral_map, hmap, Measure.restrict_restrict hmeas,
    inter_eq_right.2 (by rintro _ ⟨r, _, rfl⟩; exact r.property)]

/-- Lower Lebesgue integration against `radialWeightMeasure m` with weight `2m r^{2m - 1}`. -/
theorem lintegral_radialWeightMeasure (m : ℕ) (f : {r : ℝ // 0 < r} → ℝ≥0∞) :
    ∫⁻ r, f r ∂radialWeightMeasure m =
      ∫⁻ r : {r : ℝ // 0 < r}, ENNReal.ofReal (2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1)) * f r
        ∂Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ) :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable _
    ((continuous_const.mul (continuous_subtypeVal.pow _)).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f

/-- For `1 ≤ m` and `R > 0`, `radialWeightMeasure m (Iic R) = R ^ (2 * m)`. -/
@[simp, grind =] theorem radialWeightMeasure_apply_Iic {m : ℕ} (hm : 1 ≤ m)
    (R : {r : ℝ // 0 < r}) :
    radialWeightMeasure m (Iic R) = ENNReal.ofReal ((R : ℝ) ^ (2 * m)) := by
  have hsub : (Subtype.val : {r : ℝ // 0 < r} → ℝ) '' (Iic R : Set {r : ℝ // 0 < r}) =
      Ioc (0 : ℝ) R := by
    ext x; simp only [mem_image, mem_Iic, Subtype.exists, exists_and_right, exists_eq_right,
      mem_Ioc]; exact ⟨fun ⟨hx, hxR⟩ ↦ ⟨hx, hxR⟩, fun ⟨hx, hxR⟩ ↦ ⟨hx, hxR⟩⟩
  rw [radialWeightMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_comap_posReal (Iic R)
      (fun r : ℝ ↦ ENNReal.ofReal (2 * (m : ℝ) * r ^ (2 * m - 1))),
    hsub, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le R.property.le, show (fun x : ℝ ↦
      2 * (m : ℝ) * x ^ (2 * m -
    1)) =
        fun x : ℝ ↦ (2 * (m : ℝ)) * x ^ (2 * m - 1) from rfl,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hexp : 2 * m - 1 + 1 = 2 * m := by omega
    have hdenom : (↑(2 * m - 1) : ℝ) + 1 = 2 * (m : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hexp; push_cast at h; exact h
    rw [hexp, hdenom, mul_div_cancel₀ _ (by positivity)]
  · exact ((intervalIntegrable_pow (2 * m - 1)).const_mul (2 * (m : ℝ))).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := hx.1.le; positivity

/-- The radial weight measure `radialWeightMeasure m` is `σ`-finite for every `m : ℕ`. -/
instance instSigmaFiniteRadialWeightMeasure (m : ℕ) : SigmaFinite (radialWeightMeasure m) :=
  (show Measure.FiniteSpanningSetsIn (radialWeightMeasure m) (range Iic) from
    { set := fun k ↦ Iic ⟨(k : ℝ) + 1, by positivity⟩, set_mem := fun _ ↦ mem_range_self _
      finite := fun _ ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [radialWeightMeasure]
        · simp [radialWeightMeasure_apply_Iic hm]
      spanning := iUnion_eq_univ_iff.2 fun r ↦
        ⟨⌊(r : ℝ)⌋₊, (Nat.lt_floor_add_one (r : ℝ)).le⟩ }).sigmaFinite

private def posRealMulEquiv (c : {r : ℝ // 0 < r}) : {r : ℝ // 0 < r} ≃ₜ {r : ℝ // 0 < r} where
  toFun r := c * r; invFun r := c⁻¹ * r
  left_inv := inv_mul_cancel_left c; right_inv := mul_inv_cancel_left c
  continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _

private lemma map_mul_radialWeightMeasure {m : ℕ} (hm : 1 ≤ m) (c : {r : ℝ // 0 < r}) :
    Measure.map (c * ·) (radialWeightMeasure m) =
      ENNReal.ofReal (((c : ℝ) ^ (2 * m))⁻¹) • radialWeightMeasure m := by
  let e : {r : ℝ // 0 < r} ≃ᵐ {r : ℝ // 0 < r} := (posRealMulEquiv c).toMeasurableEquiv
  have hbase : Measure.map e
      (Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ)) =
      ENNReal.ofReal ((c : ℝ)⁻¹) •
        Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ) := by
    ext s hs; rw [e.map_apply, smul_apply, smul_eq_mul,
      measurableEmbedding_posReal_val.comap_apply, measurableEmbedding_posReal_val.comap_apply]
    have himg : (Subtype.val : {r : ℝ // 0 < r} → ℝ) '' (e ⁻¹' s) =
        ((c : ℝ)⁻¹) • ((Subtype.val : {r : ℝ // 0 < r} → ℝ) '' s) := by
      ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        Set.mem_smul_set]
      refine ⟨fun ⟨hx, hcs⟩ ↦ ⟨(c : ℝ) * x, ⟨mul_pos c.property hx, hcs⟩,
        inv_mul_cancel_left₀ c.property.ne' x⟩, fun ⟨y, ⟨hy, hys⟩, hxy⟩ ↦ ⟨?_, ?_⟩⟩
      · subst hxy; exact mul_pos (inv_pos.2 c.property) hy
      · subst hxy; convert hys using 1; ext; exact mul_inv_cancel_left₀ c.property.ne' y
    rw [himg, Measure.addHaar_smul_of_nonneg _ (inv_nonneg.2 c.property.le), Module.finrank_self,
      pow_one]
  rw [show Measure.map (c * ·) (radialWeightMeasure m) = Measure.map e (radialWeightMeasure m)
      from rfl, radialWeightMeasure, MeasurableEquiv.map_withDensity, hbase,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext r
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 c.property.le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg c.property.le _))]
  congr 1
  rw [show ((e.symm r : {r : ℝ // 0 < r}) : ℝ) = (c : ℝ)⁻¹ * (r : ℝ) from rfl, mul_pow]
  have hcpow : (c : ℝ)⁻¹ * ((c : ℝ)⁻¹) ^ (2 * m - 1) = ((c : ℝ) ^ (2 * m))⁻¹ := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega, inv_pow]
  linear_combination (2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1)) * hcpow

private lemma support_radialWeightMeasure {m : ℕ} (hm : 1 ≤ m) :
    (radialWeightMeasure m).support = univ := by
  let μ₀ := Measure.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (volume : Measure ℝ)
  have : μ₀.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap (volume : Measure ℝ)
    (isOpen_Ioi (a := (0 : ℝ))).isOpenEmbedding_subtypeVal
  have hcont : Continuous (fun r : {r : ℝ // 0 < r} ↦ 2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1)) :=
    continuous_const.mul (continuous_subtypeVal.pow _)
  have hnn : 0 ≤ (fun r : {r : ℝ // 0 < r} ↦ 2 * (m : ℝ) * (r : ℝ) ^ (2 * m - 1)) := fun r ↦ by
    have hr : 0 ≤ (r : ℝ) := r.property.le; positivity
  rw [radialWeightMeasure, Measure.support_withDensity_ofReal hcont hnn]
  refine eq_univ_of_forall fun r ↦ subset_closure ?_
  rw [Function.mem_support]; have hr : 0 < (r : ℝ) := r.property; positivity

private lemma support_prod_eq {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SigmaFinite ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext ⟨x, y⟩; simp only [mem_prod, Measure.mem_support_iff_forall]
  refine ⟨fun h ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hx, hy⟩ W hW ↦ ?_⟩
  · have hpos := h (U ×ˢ univ) (prod_mem_nhds hU univ_mem)
    rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (left_ne_zero_of_mul hpos.ne')
  · have hpos := h (univ ×ˢ V) (prod_mem_nhds univ_mem hV)
    rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul hpos.ne')
  · rw [nhds_prod_eq, Filter.mem_prod_iff] at hW; obtain ⟨U, hU, V, hV, hsub⟩ := hW
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]; exact ENNReal.mul_pos (hx U hU).ne' (hy V hV).ne'

/-- The `2m`-homogeneous cone measure `Υ_* (σ_m ⊗ ν)` on `X` associated to `ν`. -/
def homogeneousConeMeasure {X : Type*} [MeasurableSpace X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) (m : ℕ) (ν : Measure (unitAreaLocus A)) : Measure X :=
  Measure.map (radialConeMap A) ((radialWeightMeasure m).prod ν)

/-- Definitional expansion of `Dynamics.homogeneousConeMeasure`. -/
lemma homogeneousConeMeasure_def {X : Type*} [MeasurableSpace X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) (m : ℕ) (ν : Measure (unitAreaLocus A)) :
    homogeneousConeMeasure A m ν =
      Measure.map (radialConeMap A) ((radialWeightMeasure m).prod ν) := rfl

/-- Normalized unit-slice measure `B ↦ (μ (truncatedCone A 1 univ))⁻¹ * μ (truncatedCone A 1 B)`. -/
def recoveredUnitAreaMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsQuadraticConeScaling A] (μ : Measure X) :
    Measure (unitAreaLocus A) :=
  (μ (truncatedCone A 1 univ))⁻¹ •
    ((Measure.map (radialConeHomeomorph A).symm μ).restrict
      (Iic (1 : {r : ℝ // 0 < r}) ×ˢ univ)).snd

/-- Definitional expansion of `Dynamics.recoveredUnitAreaMeasure`. -/
lemma recoveredUnitAreaMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) [IsQuadraticConeScaling A] (μ : Measure X) :
    recoveredUnitAreaMeasure A μ = (μ (truncatedCone A 1 univ))⁻¹ •
      ((Measure.map (radialConeHomeomorph A).symm μ).restrict
        (Iic (1 : {r : ℝ // 0 < r}) ×ˢ univ)).snd := rfl

/-- Restricted `SL(2, ℝ)`-action on `unitAreaLocus A` from an area-preserving action on `X`. -/
@[instance_reducible] def unitAreaSpecialLinearAct {X : Type*} [MulAction SL(2, ℝ) X] (A : X → ℝ)
    (hA : ∀ (g : SL(2, ℝ)) (x : X), A (g • x) = A x) : MulAction SL(2, ℝ) (unitAreaLocus A) where
  smul g y := ⟨g • (y : X), by rw [mem_unitAreaLocus_iff, hA, y.property]⟩
  one_smul y := Subtype.ext (one_smul _ (y : X))
  mul_smul g₁ g₂ y := Subtype.ext (mul_smul g₁ g₂ (y : X))

/-- Coercion evaluation of `Dynamics.unitAreaSpecialLinearAct` into `X`. -/
@[simp, grind =] lemma coe_unitAreaSpecialLinearAct_smul {X : Type*} [MulAction SL(2, ℝ) X]
    (A : X → ℝ) (hA : ∀ (g : SL(2, ℝ)) (x : X), A (g • x) = A x) (g : SL(2, ℝ))
    (y : unitAreaLocus A) :
    ((@SMul.smul _ _ (unitAreaSpecialLinearAct A hA).toSMul g y : unitAreaLocus A) : X) =
      g • (y : X) := rfl

section SecondCountableCone
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction {r : ℝ // 0 < r} X]
  (A : X → ℝ) [IsQuadraticConeScaling A]

/-- Evaluation formula for `homogeneousConeMeasure A m ν` on Borel sets `E ⊆ X`. -/
theorem homogeneousConeMeasure_apply (m : ℕ) (ν : Measure (unitAreaLocus A)) [SFinite ν]
    {E : Set X} (hE : MeasurableSet E) :
    homogeneousConeMeasure A m ν E =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * (m : ℝ) * r ^ (2 * m - 1)) *
        ν {y : unitAreaLocus A | ∃ hr : 0 < r, (⟨r, hr⟩ : {t : ℝ // 0 < t}) • (y : X) ∈ E} := by
  have hcont : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
  rw [homogeneousConeMeasure, Measure.map_apply hcont.measurable hE,
    Measure.prod_apply (hcont.measurable hE), lintegral_radialWeightMeasure,
    ← lintegral_comap_posReal
      (fun r : ℝ ↦ ENNReal.ofReal (2 * (m : ℝ) * r ^ (2 * m - 1)) *
        ν {y : unitAreaLocus A | ∃ hr : 0 < r, (⟨r, hr⟩ : {t : ℝ // 0 < t}) • (y : X) ∈ E})]
  exact lintegral_congr fun r ↦ by congr 2; ext y; simp [radialConeMap, r.property]

/-- When `ν` is `σ`-finite, `homogeneousConeMeasure A m ν` is `σ`-finite on `X`. -/
instance instSigmaFiniteHomogeneousConeMeasure (m : ℕ) (ν : Measure (unitAreaLocus A))
    [SigmaFinite ν] : SigmaFinite (homogeneousConeMeasure A m ν) :=
  (radialConeHomeomorph A).toMeasurableEquiv.sigmaFinite_map

/-- Polar Fubini--Tonelli lower Lebesgue integral identity for `homogeneousConeMeasure A m ν`. -/
theorem lintegral_homogeneousConeMeasure (m : ℕ) (ν : Measure (unitAreaLocus A)) [SFinite ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂homogeneousConeMeasure A m ν =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * (m : ℝ) * r ^ (2 * m - 1)) *
        ∫⁻ y : unitAreaLocus A,
          (if hr : 0 < r then F ((⟨r, hr⟩ : {t : ℝ // 0 < t}) • (y : X)) else 0) ∂ν := by
  have hcont : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
  rw [homogeneousConeMeasure, lintegral_map hF hcont.measurable,
    MeasureTheory.lintegral_prod (fun p ↦ F (radialConeMap A p))
      (hF.comp hcont.measurable).aemeasurable, lintegral_radialWeightMeasure,
    ← lintegral_comap_posReal
      (fun r : ℝ ↦ ENNReal.ofReal (2 * (m : ℝ) * r ^ (2 * m - 1)) *
        ∫⁻ y : unitAreaLocus A,
          (if hr : 0 < r then F ((⟨r, hr⟩ : {t : ℝ // 0 < t}) • (y : X)) else 0) ∂ν)]
  exact lintegral_congr fun r ↦ by simp [radialConeMap, r.property]

/-- For `1 ≤ m`, `homogeneousConeMeasure A m ν` is `2m`-homogeneous under `{r : ℝ // 0 < r}`. -/
theorem homogeneousConeMeasure_smul_set {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (unitAreaLocus A)) [SFinite ν] (c : {r : ℝ // 0 < r}) (E : Set X) :
    homogeneousConeMeasure A m ν (c • E) =
      ENNReal.ofReal ((c : ℝ) ^ (2 * m)) * homogeneousConeMeasure A m ν E := by
  have : ContinuousSMul {r : ℝ // 0 < r} X := IsQuadraticConeScaling.continuousSMul (A := A)
  have hmap_smul : Measure.map (c⁻¹ • ·) (homogeneousConeMeasure A m ν) =
      ENNReal.ofReal ((c : ℝ) ^ (2 * m)) • homogeneousConeMeasure A m ν := by
    have heq : (c⁻¹ • · : X → X) ∘ radialConeMap A =
        radialConeMap A ∘ Prod.map (c⁻¹ * ·) id := by funext ⟨r, y⟩; simp [radialConeMap, mul_smul]
    have hm1 : Measurable (c⁻¹ • · : X → X) := (Homeomorph.smul c⁻¹).continuous.measurable
    have hm2 : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
    have hm_mul : Measurable (c⁻¹ * · : {r : ℝ // 0 < r} → {r : ℝ // 0 < r}) :=
      (posRealMulEquiv c⁻¹).continuous.measurable
    rw [homogeneousConeMeasure, Measure.map_map hm1 hm2, heq,
      ← Measure.map_map hm2 (hm_mul.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hm_mul measurable_id,
      Measure.map_id, map_mul_radialWeightMeasure hm c⁻¹]
    simp only [Positive.coe_inv, inv_pow, inv_inv]
    rw [Measure.prod_smul_left, Measure.map_smul _ hm2.aemeasurable]
  have heq_map : Measure.map (c⁻¹ • ·) (homogeneousConeMeasure A m ν) E =
      homogeneousConeMeasure A m ν ((c⁻¹ • ·) ⁻¹' E) :=
    (Homeomorph.smul c⁻¹).toMeasurableEquiv.map_apply E
  rw [show c • E = (c⁻¹ • ·) ⁻¹' E by ext x; simp [mem_smul_set_iff_inv_smul_mem],
    ← heq_map, hmap_smul, smul_apply, smul_eq_mul]

/-- Truncated cone mass: `homogeneousConeMeasure A m ν (truncatedCone A R B) = R^{2m} * ν B`. -/
@[simp, grind =] theorem homogeneousConeMeasure_truncatedCone {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (unitAreaLocus A)) [SFinite ν] {R : ℝ} (hR : 0 < R) (B : Set (unitAreaLocus A)) :
    homogeneousConeMeasure A m ν (truncatedCone A R B) =
      ENNReal.ofReal (R ^ (2 * m)) * ν B := by
  have hmap : Measure.map (radialConeMap A) ((radialWeightMeasure m).prod ν)
      (truncatedCone A R B) =
      ((radialWeightMeasure m).prod ν) (radialConeHomeomorph A ⁻¹' truncatedCone A R B) :=
    (radialConeHomeomorph A).toMeasurableEquiv.map_apply (truncatedCone A R B)
  rw [homogeneousConeMeasure, hmap, preimage_radialConeHomeomorph_truncatedCone A hR B,
    Measure.prod_prod, radialWeightMeasure_apply_Iic hm ⟨R, hR⟩]

/-- Unit-cone recovery: `homogeneousConeMeasure A m ν (truncatedCone A 1 B) = ν B` for `1 ≤ m`. -/
theorem homogeneousConeMeasure_truncatedCone_one {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (unitAreaLocus A)) [SFinite ν] (B : Set (unitAreaLocus A)) :
    homogeneousConeMeasure A m ν (truncatedCone A 1 B) = ν B := by
  rw [homogeneousConeMeasure_truncatedCone A hm ν one_pos B, one_pow, ENNReal.ofReal_one, one_mul]

/-- For `1 ≤ m`, `(homogeneousConeMeasure A m ν).support = radialConeMap A '' (univ ×ˢ ν.support)`.
-/
theorem support_homogeneousConeMeasure {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (unitAreaLocus A)) [SigmaFinite ν] :
    (homogeneousConeMeasure A m ν).support = radialConeMap A '' (univ ×ˢ ν.support) := by
  rw [homogeneousConeMeasure, ← radialConeHomeomorph_def,
    Measure.support_map_homeomorph _ (radialConeHomeomorph A),
    support_prod_eq, support_radialWeightMeasure hm, radialConeHomeomorph_def]

/-- Evaluation of `recoveredUnitAreaMeasure A μ` on any Borel set `B ⊆ unitAreaLocus A`. -/
@[simp, grind =] theorem recoveredUnitAreaMeasure_apply (μ : Measure X)
    {B : Set (unitAreaLocus A)} (hB : MeasurableSet B) :
    recoveredUnitAreaMeasure A μ B =
      (μ (truncatedCone A 1 univ))⁻¹ * μ (truncatedCone A 1 B) := by
  rw [recoveredUnitAreaMeasure, smul_apply, smul_eq_mul, Measure.snd_apply hB,
    Measure.restrict_apply (measurable_snd hB)]
  have hset : (Prod.snd ⁻¹' B) ∩ (Iic (1 : {r : ℝ // 0 < r}) ×ˢ (univ : Set (unitAreaLocus A))) =
      Iic (1 : {r : ℝ // 0 < r}) ×ˢ B := by ext ⟨r, y⟩; simp [and_comm]
  have hmap : Measure.map (radialConeHomeomorph A).symm μ
      (Iic (1 : {r : ℝ // 0 < r}) ×ˢ B) =
      μ ((radialConeHomeomorph A).symm ⁻¹' (Iic (1 : {r : ℝ // 0 < r}) ×ˢ B)) :=
    (radialConeHomeomorph A).symm.toMeasurableEquiv.map_apply _
  rw [hset, hmap, ← Homeomorph.image_eq_preimage_symm,
    show (1 : {r : ℝ // 0 < r}) = ⟨1, one_pos⟩ from rfl,
    ← preimage_radialConeHomeomorph_truncatedCone A one_pos B,
    (radialConeHomeomorph A).image_preimage]

/-- Whenever `Z = μ (truncatedCone A 1 univ)` satisfies `Z ≠ 0` and `Z ≠ ⊤`,
`recoveredUnitAreaMeasure A μ` is a Borel probability measure on `unitAreaLocus A`. -/
theorem isProbabilityMeasure_recoveredUnitAreaMeasure (μ : Measure X)
    (hZ0 : μ (truncatedCone A 1 univ) ≠ 0) (hZtop : μ (truncatedCone A 1 univ) ≠ ⊤) :
    IsProbabilityMeasure (recoveredUnitAreaMeasure A μ) :=
  ⟨by rw [recoveredUnitAreaMeasure_apply A μ MeasurableSet.univ, ENNReal.inv_mul_cancel hZ0 hZtop]⟩

private instance instOrderTopologyPosReal : OrderTopology {r : ℝ // 0 < r} :=
  ⟨(Subtype.val_strictMono (0 < ·)).induced_topology_eq_preorder <| by
    rw [show range (Subtype.val : {r : ℝ // 0 < r} → ℝ) = Ioi (0 : ℝ) by ext x; simp]
    exact ordConnected_Ioi⟩

private lemma measurableSet_truncatedCone_one {B : Set (unitAreaLocus A)} (hB : MeasurableSet B) :
    MeasurableSet (truncatedCone A 1 B) := by
  rw [← (radialConeHomeomorph A).image_preimage (truncatedCone A 1 B),
    preimage_radialConeHomeomorph_truncatedCone A one_pos B]
  exact (radialConeHomeomorph A).toMeasurableEquiv.measurableEmbedding.measurableSet_image.2
    (measurableSet_Iic.prod hB)

/-- **Converse mutual cone normalization recovery**: if a Borel measure `μ` on `X` is
`2m`-homogeneous (`1 ≤ m`) with finite nonzero unit-cone mass `Z = μ (truncatedCone A 1 univ)`,
then `μ = Z • homogeneousConeMeasure A m (recoveredUnitAreaMeasure A μ)`. -/
theorem eq_smul_homogeneousConeMeasure_of_homogeneous {m : ℕ} (hm : 1 ≤ m) (μ : Measure X)
    (hhom : ∀ (c : {r : ℝ // 0 < r}) (E : Set X), MeasurableSet E →
      μ (c • E) = ENNReal.ofReal ((c : ℝ) ^ (2 * m)) * μ E)
    (hZ0 : μ (truncatedCone A 1 univ) ≠ 0) (hZtop : μ (truncatedCone A 1 univ) ≠ ⊤) :
    μ = μ (truncatedCone A 1 univ) • homogeneousConeMeasure A m (recoveredUnitAreaMeasure A μ) := by
  let Z := μ (truncatedCone A 1 univ)
  let ν := recoveredUnitAreaMeasure A μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_recoveredUnitAreaMeasure A μ hZ0 hZtop
  have htrunc : ∀ (R : {r : ℝ // 0 < r}) {B : Set (unitAreaLocus A)}, MeasurableSet B →
      μ (truncatedCone A R B) = Z * (ENNReal.ofReal ((R : ℝ) ^ (2 * m)) * ν B) := by
    intro R B hB
    have hsmul : R • truncatedCone A 1 B = truncatedCone A R B := by
      ext x; simp only [mem_smul_set_iff_inv_smul_mem, mem_truncatedCone_iff]
      refine ⟨fun ⟨r, hr1, y, hyB, hrx⟩ ↦ ⟨R * r, mul_le_of_le_one_right R.property.le hr1, y, hyB,
        ?_⟩,
        fun ⟨r, hrR, y, hyB, hrx⟩ ↦ ⟨R⁻¹ * r, ?_, y, hyB, by rw [mul_smul, hrx]⟩⟩
      · rw [mul_smul, hrx, smul_inv_smul]
      · change (R : ℝ)⁻¹ * (r : ℝ) ≤ 1; exact (inv_mul_le_iff₀ R.property).2 (by linarith)
    rw [← hsmul, hhom R (truncatedCone A 1 B) (measurableSet_truncatedCone_one A hB),
      recoveredUnitAreaMeasure_apply A μ hB, mul_left_comm Z, ← mul_assoc Z Z⁻¹,
      ENNReal.mul_inv_cancel hZ0 hZtop, one_mul]
  let e := radialConeHomeomorph A
  suffices hpull : Measure.map e.symm μ = (Z • radialWeightMeasure m).prod ν by
    calc μ = Measure.map e (Measure.map e.symm μ) := by
            rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
              show (e : _ → X) ∘ e.symm = id by funext x; exact e.apply_symm_apply x,
              Measure.map_id]
      _ = Measure.map e ((Z • radialWeightMeasure m).prod ν) := by rw [hpull]
      _ = Z • homogeneousConeMeasure A m ν := by
            rw [Measure.prod_smul_left, Measure.map_smul _ e.continuous.measurable.aemeasurable,
              homogeneousConeMeasure, ← radialConeHomeomorph_def]
  have hspan : Measure.FiniteSpanningSetsIn (Z • radialWeightMeasure m) (range Iic) :=
    { set := fun k ↦ Iic ⟨(k : ℝ) + 1, by positivity⟩, set_mem := fun _ ↦ mem_range_self _
      finite := fun _ ↦ by
        rw [smul_apply, smul_eq_mul, radialWeightMeasure_apply_Iic hm]
        exact ENNReal.mul_lt_top hZtop.lt_top ENNReal.ofReal_lt_top
      spanning := iUnion_eq_univ_iff.2 fun r ↦ ⟨⌊(r : ℝ)⌋₊, (Nat.lt_floor_add_one (r : ℝ)).le⟩ }
  have : SigmaFinite (Z • radialWeightMeasure m) := hspan.sigmaFinite
  refine (Measure.prod_eq_generateFrom
    ((borel_eq_generateFrom_Iic {r : ℝ // 0 < r}).symm.trans BorelSpace.measurable_eq.symm)
    generateFrom_measurableSet isPiSystem_Iic isPiSystem_measurableSet
    hspan ν.toFiniteSpanningSetsIn ?_).symm
  rintro _ ⟨R, rfl⟩ B hB
  have hmap : Measure.map e.symm μ (Iic R ×ˢ B) = μ (e.symm ⁻¹' (Iic R ×ˢ B)) :=
    e.symm.toMeasurableEquiv.map_apply (Iic R ×ˢ B)
  rw [hmap, ← Homeomorph.image_eq_preimage_symm,
    ← preimage_radialConeHomeomorph_truncatedCone A R.property B,
    e.image_preimage, htrunc R hB, smul_apply, smul_eq_mul,
    radialWeightMeasure_apply_Iic hm R, mul_assoc]

/-- If `SL(2, ℝ)` acts measurably on `X` preserving `A` and commuting with `{r : ℝ // 0 < r}`
scaling, then a Borel probability measure `ν` on `unitAreaLocus A` is `SL(2, ℝ)`-invariant iff
`homogeneousConeMeasure A m ν` (`1 ≤ m`) is `SL(2, ℝ)`-invariant. -/
theorem smulInvariantMeasure_homogeneousConeMeasure_iff {m : ℕ} (hm : 1 ≤ m)
    [MulAction SL(2, ℝ) X] [MeasurableConstSMul SL(2, ℝ) X]
    [SMulCommClass SL(2, ℝ) {r : ℝ // 0 < r} X]
    (hA : ∀ (g : SL(2, ℝ)) (x : X), A (g • x) = A x)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] :
    (let _ := unitAreaSpecialLinearAct A hA
     SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν) ↔
      SMulInvariantMeasure SL(2, ℝ) X (homogeneousConeMeasure A m ν) := by
  let _ := unitAreaSpecialLinearAct A hA
  have : MeasurableConstSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨fun g ↦ ((measurable_const_smul g).comp measurable_subtypeVal).subtype_mk⟩
  constructor
  · intro hinv; refine ⟨fun g E hE ↦ ?_⟩
    have heq : ((g • · : X → X) ∘ radialConeMap A) = radialConeMap A ∘ Prod.map id (g • ·) := by
      funext ⟨r, y⟩; exact smul_comm g r (y : X)
    have hm_cone : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
    have hmap_g : Measure.map (g • · : X → X) (homogeneousConeMeasure A m ν) =
        homogeneousConeMeasure A m ν := by
      rw [homogeneousConeMeasure, Measure.map_map (measurable_const_smul g) hm_cone, heq,
        ← Measure.map_map hm_cone (measurable_id.prodMap (measurable_const_smul g)),
        ← Measure.map_prod_map _ _ measurable_id (measurable_const_smul g),
        Measure.map_id, MeasureTheory.map_smul g ν]
    rw [← Measure.map_apply (measurable_const_smul g) hE, hmap_g]
  · intro hinv; refine ⟨fun g B hB ↦ ?_⟩
    rw [← homogeneousConeMeasure_truncatedCone_one A hm ν ((g • ·) ⁻¹' B),
      ← homogeneousConeMeasure_truncatedCone_one A hm ν B]
    have hpre : truncatedCone A 1 ((g • ·) ⁻¹' B) = (g • ·) ⁻¹' truncatedCone A 1 B := by
      ext x; simp only [mem_truncatedCone_iff, mem_preimage]
      refine ⟨fun ⟨r, hr1, y, hyB, hrx⟩ ↦ ⟨r, hr1, g • y, hyB, ?_⟩, ?_⟩
      · rw [← hrx]; exact (smul_comm g r (y : X)).symm
      · rintro ⟨r, hr1, y, hyB, hgx⟩
        refine ⟨r, hr1, g⁻¹ • y, by simpa using hyB, ?_⟩
        have h1 : g⁻¹ • (r • (y : X)) = x := by
          simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hgx
        exact (smul_comm g⁻¹ r (y : X)).symm.trans h1
    rw [hpre, SMulInvariantMeasure.measure_preimage_smul g (measurableSet_truncatedCone_one A hB)]

end SecondCountableCone
end ConeMeasure

/-! ### Domain-authentic `[Nontrivial]` witnesses for `IsQuadraticConeScaling` -/

section Witnesses

private instance instContinuousSMulPosRealPosReal :
    ContinuousSMul {r : ℝ // 0 < r} {x : ℝ // 0 < x} :=
  ⟨(continuous_subtypeVal.fst'.mul continuous_subtypeVal.snd').subtype_mk _⟩

/-- Positive `[Nontrivial]` witness: `x ↦ x^2` on `{x : ℝ // 0 < x}` is quadratic cone scaling. -/
theorem exists_isQuadraticConeScaling : ∃ A : {x : ℝ // 0 < x} → ℝ, IsQuadraticConeScaling A :=
  ⟨fun x ↦ (x : ℝ) ^ 2, ⟨continuous_subtypeVal.pow 2, inferInstance,
    fun x ↦ sq_pos_of_pos x.property, fun r x ↦ mul_pow (r : ℝ) (x : ℝ) 2⟩⟩

/-- Negative `[Nontrivial]` witness: `x ↦ x` fails `IsQuadraticConeScaling` on `{x : ℝ // 0 < x}`.
-/
theorem exists_not_isQuadraticConeScaling :
    ∃ A : {x : ℝ // 0 < x} → ℝ, Continuous A ∧ (∀ x, 0 < A x) ∧ ¬ IsQuadraticConeScaling A := by
  refine ⟨fun x ↦ (x : ℝ), continuous_subtypeVal, fun x ↦ x.property, fun h ↦ ?_⟩
  have h2 := h.area_smul ⟨2, two_pos⟩ ⟨1, one_pos⟩
  change ((2 : ℝ) * 1 : ℝ) = (2 : ℝ) ^ 2 * 1 at h2; norm_num at h2

end Witnesses
end Dynamics
end
