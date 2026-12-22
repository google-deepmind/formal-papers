module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Hilbert-Space Operator Ranges and Contraction Defect Ranges

Given a bounded linear operator `A : E →L[𝕜] F` between Hilbert spaces over `𝕜` (`[RCLike 𝕜]`),
its *operator range* $\mathcal{M}(A) = \mathrm{ran}(A)$
(`PaperLib.ContinuousLinearMap.OperatorRange A`) is the algebraic range of `A` equipped with the
Hilbert-space norm and inner product pulled back from the orthogonal complement $(\ker A)^\perp$
along the restricted bijection
`PaperLib.ContinuousLinearMap.OperatorRange.quotEquiv A : ↥((A.ker)ᗮ) ≃ₗᵢ[𝕜] OperatorRange A`.
Unlike the ambient subspace topology inherited from `F`, `OperatorRange A` is always a complete
Hilbert space even when $\mathrm{ran}(A)$ is not closed in `F`, and the ambient inclusion
`PaperLib.ContinuousLinearMap.OperatorRange.inclusionCLM A : OperatorRange A →L[𝕜] F` has operator
norm at most `‖A‖` (so it is contractive whenever `‖A‖ ≤ 1`) with adjoint satisfying
`((inclusionCLM A)† y).val = (A ∘L A†) y`.

Combining this reproducing-type adjoint formula with Douglas's range-inclusion theorem
(`PaperLib.Analysis.InnerProductSpace.DouglasFactorization`), any bounded endomorphism
`T : F →L[𝕜] F` satisfying the Loewner majorization
`T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)` (`0 ≤ c`) restricts to a bounded
endomorphism `PaperLib.ContinuousLinearMap.OperatorRange.liftEnd A T hc hmaj` of
`OperatorRange A` of norm at most `c`.

Specializing to positive square roots `CFC.sqrt D` on a complex Hilbert space `H` and contraction
defect operators $D_{T^*} = (I_F - T T^*)^{1/2}$ and $D_T = (I_E - T^* T)^{1/2}$ for a
contraction `T : E →L[ℂ] F` (`‖T‖ ≤ 1`) between two complex Hilbert spaces `E` and `F`, we
establish the functional-calculus defect intertwining
$T^* (I_F - T T^*)^{1/2} = (I_E - T^* T)^{1/2} T^*$, the exact defect Pythagorean identity, the
de Branges–Rovnyak variational inequality
`‖CFC.sqrt (1 - T ∘L T†) v + T x‖ ^ 2 - ‖x‖ ^ 2 ≤ ‖v‖ ^ 2`, and the dual defect-form bound
`PaperLib.ContinuousLinearMap.exists_inner_sq_le_defect_of_map_mem_range_sqrt`. Finally, we
provide boundary and strict infinite-dimensional witnesses for `A = 0`, `A = 1`, and
`invSuccDiagLp` on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `PaperLib.ContinuousLinearMap.OperatorRange`: the operator range $\mathcal{M}(A)$ of
  `A : E →L[𝕜] F`, equipped with `AddCommGroup`, `Module 𝕜`, `NormedAddCommGroup`,
  `InnerProductSpace 𝕜`, and `CompleteSpace`.
* `PaperLib.ContinuousLinearMap.OperatorRange.preimageOrth`,
  `PaperLib.ContinuousLinearMap.OperatorRange.preimageOrthLinear`,
  `PaperLib.ContinuousLinearMap.OperatorRange.quotEquiv`,
  `PaperLib.ContinuousLinearMap.OperatorRange.ofApply`: minimal-norm preimage in `(A.ker)ᗮ`,
  canonical linear isometric equivalence `↥((A.ker)ᗮ) ≃ₗᵢ[𝕜] OperatorRange A`, and canonical
  range surjection `E → OperatorRange A`.
* `PaperLib.ContinuousLinearMap.OperatorRange.inclusionCLM`,
  `PaperLib.ContinuousLinearMap.OperatorRange.opNorm_inclusionCLM_le`,
  `PaperLib.ContinuousLinearMap.OperatorRange.norm_val_le_of_opNorm_le_one`,
  `PaperLib.ContinuousLinearMap.OperatorRange.adjoint_inclusionCLM_eq_ofApply`,
  `PaperLib.ContinuousLinearMap.OperatorRange.val_adjoint_inclusionCLM`: bounded ambient inclusion
  and its Hilbert-space adjoint.
* `PaperLib.ContinuousLinearMap.OperatorRange.liftEnd`,
  `PaperLib.ContinuousLinearMap.OperatorRange.val_liftEnd`,
  `PaperLib.ContinuousLinearMap.OperatorRange.inclusionCLM_comp_liftEnd`,
  `PaperLib.ContinuousLinearMap.OperatorRange.opNorm_liftEnd_le`: bounded endomorphism lifting on
  $\mathcal{M}(A)$ under Loewner majorization.
* `PaperLib.ContinuousLinearMap.sqrt_comp_adjoint_sqrt`,
  `PaperLib.ContinuousLinearMap.opNorm_sqrt_le_one`,
  `PaperLib.ContinuousLinearMap.one_sub_comp_adjoint_nonneg`,
  `PaperLib.ContinuousLinearMap.one_sub_comp_adjoint_le_one`,
  `PaperLib.ContinuousLinearMap.one_sub_adjoint_comp_nonneg`,
  `PaperLib.ContinuousLinearMap.one_sub_adjoint_comp_le_one`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_sqrt_one_sub_comp_adjoint`,
  `PaperLib.ContinuousLinearMap.sqrt_one_sub_comp_adjoint_comp`,
  `PaperLib.ContinuousLinearMap.norm_sqrt_one_sub_add_apply_sq`,
  `PaperLib.ContinuousLinearMap.norm_sqrt_one_sub_add_apply_sq_sub_le`,
  `PaperLib.ContinuousLinearMap.exists_inner_sq_le_defect_of_map_mem_range_sqrt`: positive
  square-root ranges, contraction defect intertwining, and the de Branges–Rovnyak variational
  inequality.
* `PaperLib.ContinuousLinearMap.OperatorRange.instSubsingletonZero`,
  `PaperLib.ContinuousLinearMap.OperatorRange.equivOne`,
  `PaperLib.ContinuousLinearMap.not_surjective_inclusionCLM_invSuccDiagLp`,
  `PaperLib.ContinuousLinearMap.exists_norm_val_lt_norm_invSuccDiagLp`: degenerate, isometric, and
  strict non-closed infinite-dimensional operator-range witnesses.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal lp

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Operator range carrier and algebraic module structure -/

section Semiring

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- The **operator range** $\mathcal{M}(A)$ of a continuous linear map `A : E →L[𝕜] F`, consisting
of vectors in `F` lying in the algebraic range of `A`, equipped (when `E` and `F` are Hilbert
spaces with `E` complete) with the Hilbert-space structure pulled back from `(A.ker)ᗮ`. -/
@[ext]
public structure OperatorRange (A : E →L[𝕜] F) where
  /-- The underlying ambient vector in `F`. -/
  val : F
  /-- Membership of `val` in the algebraic range of `A`. -/
  property : val ∈ LinearMap.range (A : E →ₗ[𝕜] F)

namespace OperatorRange

variable {A : E →L[𝕜] F}

/-- `OperatorRange.val` is injective. -/
public theorem val_injective : Function.Injective (OperatorRange.val (A := A)) :=
  fun _ _ ↦ OperatorRange.ext

/-- The zero element of `OperatorRange A`. -/
public instance instZero : Zero (OperatorRange A) where
  zero := ⟨0, Submodule.zero_mem _⟩

/-- Pointwise addition on `OperatorRange A`. -/
public instance instAdd : Add (OperatorRange A) where
  add x y := ⟨x.val + y.val, Submodule.add_mem _ x.property y.property⟩

/-- Scalar multiplication by `𝕜` on `OperatorRange A`. -/
public instance instSMul : SMul 𝕜 (OperatorRange A) where
  smul c x := ⟨c • x.val, Submodule.smul_mem _ c x.property⟩

@[simp, grind =] public theorem val_zero : (0 : OperatorRange A).val = 0 := by rfl

@[simp, grind =] public theorem val_add (x y : OperatorRange A) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] public theorem val_smul (c : 𝕜) (x : OperatorRange A) :
    (c • x).val = c • x.val := by rfl

@[simp, grind =] public theorem val_eq_zero {x : OperatorRange A} : x.val = 0 ↔ x = 0 :=
  ⟨fun h ↦ OperatorRange.ext h, fun h ↦ h ▸ rfl⟩

/-- Canonical surjection `x ↦ A x` from `E` onto `OperatorRange A`. -/
public def ofApply (A : E →L[𝕜] F) (x : E) : OperatorRange A := ⟨A x, ⟨x, rfl⟩⟩

public theorem ofApply_def (A : E →L[𝕜] F) (x : E) : ofApply A x = ⟨A x, ⟨x, rfl⟩⟩ := by rfl

@[simp, grind =] public theorem val_ofApply (A : E →L[𝕜] F) (x : E) :
    (ofApply A x).val = A x := by rfl

@[simp] public theorem ofApply_zero (A : E →L[𝕜] F) :
    ofApply A 0 = 0 := OperatorRange.ext (map_zero A)

public theorem ofApply_add (A : E →L[𝕜] F) (x y : E) :
    ofApply A (x + y) = ofApply A x + ofApply A y :=
  OperatorRange.ext (map_add A x y)

public theorem ofApply_smul (A : E →L[𝕜] F) (c : 𝕜) (x : E) :
    ofApply A (c • x) = c • ofApply A x :=
  OperatorRange.ext (map_smul A c x)

/-- Every element of `OperatorRange A` is of the form `ofApply A x`. -/
public theorem surjective_ofApply (A : E →L[𝕜] F) : Function.Surjective (ofApply A) :=
  fun z ↦ let ⟨x, hx⟩ := z.property; ⟨x, OperatorRange.ext hx⟩

/-- The operator range of `0 : E →L[𝕜] F` is a subsingleton. -/
public instance instSubsingletonZero : Subsingleton (OperatorRange (0 : E →L[𝕜] F)) where
  allEq y₁ y₂ := by
    obtain ⟨x₁, hx₁⟩ := y₁.property
    obtain ⟨x₂, hx₂⟩ := y₂.property
    exact OperatorRange.ext (by simpa using hx₁.symm.trans hx₂)

end OperatorRange

end Semiring

section Ring

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

namespace OperatorRange

variable {A : E →L[𝕜] F}

/-- Pointwise negation on `OperatorRange A`. -/
public instance instNeg : Neg (OperatorRange A) where
  neg x := ⟨-x.val, Submodule.neg_mem _ x.property⟩

/-- Pointwise subtraction on `OperatorRange A`. -/
public instance instSub : Sub (OperatorRange A) where
  sub x y := ⟨x.val - y.val, Submodule.sub_mem _ x.property y.property⟩

@[simp, grind =] public theorem val_neg (x : OperatorRange A) : (-x).val = -x.val := by rfl

@[simp, grind =] public theorem val_sub (x y : OperatorRange A) :
    (x - y).val = x.val - y.val := by rfl

/-- Additive commutative group structure on `OperatorRange A` induced by `.val`. -/
public instance instAddCommGroup : AddCommGroup (OperatorRange A) where
  add_assoc x y z := OperatorRange.ext (add_assoc x.val y.val z.val)
  zero_add x := OperatorRange.ext (zero_add x.val)
  add_zero x := OperatorRange.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val, nsmul_mem x.property n⟩
  nsmul_zero x := OperatorRange.ext (zero_smul ℕ x.val)
  nsmul_succ n x := OperatorRange.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, zsmul_mem x.property n⟩
  zsmul_zero' x := OperatorRange.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := OperatorRange.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := OperatorRange.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := OperatorRange.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := OperatorRange.ext (sub_eq_add_neg x.val y.val)
  add_comm x y := OperatorRange.ext (add_comm x.val y.val)

@[simp, grind =] public theorem val_nsmul (n : ℕ) (x : OperatorRange A) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] public theorem val_zsmul (n : ℤ) (x : OperatorRange A) :
    (n • x).val = n • x.val := by rfl

/-- `𝕜`-module structure on `OperatorRange A` induced by `.val`. -/
public instance instModule : Module 𝕜 (OperatorRange A) where
  one_smul x := OperatorRange.ext (one_smul 𝕜 x.val)
  mul_smul c d x := OperatorRange.ext (mul_smul c d x.val)
  smul_zero c := OperatorRange.ext (smul_zero c)
  smul_add c x y := OperatorRange.ext (smul_add c x.val y.val)
  add_smul c d x := OperatorRange.ext (add_smul c d x.val)
  zero_smul x := OperatorRange.ext (zero_smul 𝕜 x.val)

public theorem ofApply_neg (A : E →L[𝕜] F) (x : E) : ofApply A (-x) = -ofApply A x :=
  OperatorRange.ext (map_neg A x)

public theorem ofApply_sub (A : E →L[𝕜] F) (x y : E) :
    ofApply A (x - y) = ofApply A x - ofApply A y :=
  OperatorRange.ext (map_sub A x y)

end OperatorRange

end Ring

/-! ### 2. Hilbert-space structure, `quotEquiv`, and bounded ambient inclusion -/

namespace OperatorRange

section HilbertDomain

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The unique minimal-norm preimage of `y : OperatorRange A` lying in `(A.ker)ᗮ`, obtained by
orthogonally projecting any preimage onto `(A.ker)ᗮ`. -/
public def preimageOrth (A : E →L[𝕜] F) (y : OperatorRange A) : ↥((A.ker)ᗮ) :=
  ((A.ker)ᗮ).orthogonalProjectionOnto (Classical.choose y.property)

public theorem preimageOrth_def (A : E →L[𝕜] F) (y : OperatorRange A) :
    preimageOrth A y = ((A.ker)ᗮ).orthogonalProjectionOnto (Classical.choose y.property) := by rfl

/-- Independence of choice of preimage: for every `x : E` with `A x = y.val`, `preimageOrth A y`
equals the orthogonal projection of `x` onto `(A.ker)ᗮ`. -/
public theorem preimageOrth_eq_orthogonalProjectionOnto {A : E →L[𝕜] F} {x : E}
    {y : OperatorRange A} (hx : A x = y.val) :
    preimageOrth A y = ((A.ker)ᗮ).orthogonalProjectionOnto x := by
  let z := Classical.choose y.property
  have hz : A z = y.val := Classical.choose_spec y.property
  have hdiff : z - x ∈ A.ker := by
    change A (z - x) = 0
    rw [map_sub, hz, hx, sub_self]
  have hproj : ((A.ker)ᗮ).orthogonalProjectionOnto (z - x) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (A.ker.le_orthogonal_orthogonal hdiff)
  rw [map_sub, sub_eq_zero] at hproj
  exact hproj

/-- Ambient-vector form of preimage independence: `(preimageOrth A y : E)` equals
`((A.ker)ᗮ).starProjection x` whenever `A x = y.val`. -/
public theorem coe_preimageOrth_eq_starProjection {A : E →L[𝕜] F} {x : E}
    {y : OperatorRange A} (hx : A x = y.val) :
    (preimageOrth A y : E) = ((A.ker)ᗮ).starProjection x := by
  rw [preimageOrth_eq_orthogonalProjectionOnto hx, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Applying `A` to `preimageOrth A y` recovers `y.val`. -/
@[simp, grind =]
public theorem apply_preimageOrth (A : E →L[𝕜] F) (y : OperatorRange A) :
    A (preimageOrth A y : E) = y.val := by
  let z := Classical.choose y.property
  have hz : A z = y.val := Classical.choose_spec y.property
  have : CompleteSpace ↥A.ker := A.isClosed_ker.completeSpace_coe
  have hmem : z - ((A.ker)ᗮ).starProjection z ∈ A.ker := by
    have horth : z - ((A.ker)ᗮ).starProjection z ∈ ((A.ker)ᗮ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal z
    rwa [A.ker.orthogonal_orthogonal] at horth
  have hA0 : A (z - ((A.ker)ᗮ).starProjection z) = 0 := hmem
  rw [map_sub, sub_eq_zero] at hA0
  rw [preimageOrth_def, Submodule.coe_orthogonalProjectionOnto_apply, ← hA0, hz]

@[simp, grind =]
public theorem ofApply_coe_preimageOrth (A : E →L[𝕜] F) (y : OperatorRange A) :
    ofApply A (preimageOrth A y : E) = y :=
  OperatorRange.ext (apply_preimageOrth A y)

@[simp, grind =]
public theorem preimageOrth_ofApply (A : E →L[𝕜] F) (x : E) :
    preimageOrth A (ofApply A x) = ((A.ker)ᗮ).orthogonalProjectionOnto x :=
  preimageOrth_eq_orthogonalProjectionOnto rfl

/-- Ambient coercion of `preimageOrth A (ofApply A x)` equals the orthogonal projection onto
`(A.ker)ᗮ`. -/
@[grind =]
public theorem coe_preimageOrth_ofApply (A : E →L[𝕜] F) (x : E) :
    (preimageOrth A (ofApply A x) : E) = ((A.ker)ᗮ).starProjection x :=
  coe_preimageOrth_eq_starProjection rfl

/-- Minimal-norm preimage `y ↦ preimageOrth A y` bundled as an injective `𝕜`-linear map into
`↥((A.ker)ᗮ)`. -/
@[expose]
public def preimageOrthLinear (A : E →L[𝕜] F) : OperatorRange A →ₗ[𝕜] ↥((A.ker)ᗮ) where
  toFun := preimageOrth A
  map_add' y₁ y₂ := by
    have hsum : A ((preimageOrth A y₁ : E) + (preimageOrth A y₂ : E)) = (y₁ + y₂).val := by
      rw [map_add, apply_preimageOrth, apply_preimageOrth, val_add]
    rw [preimageOrth_eq_orthogonalProjectionOnto hsum, map_add,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  map_smul' c y := by
    have hsmul : A (c • (preimageOrth A y : E)) = (c • y).val := by
      rw [map_smul, apply_preimageOrth, val_smul]
    rw [preimageOrth_eq_orthogonalProjectionOnto hsmul, map_smul, RingHom.id_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

@[simp, grind =] public theorem preimageOrthLinear_apply (A : E →L[𝕜] F) (y : OperatorRange A) :
    preimageOrthLinear A y = preimageOrth A y := by rfl

public theorem injective_preimageOrthLinear (A : E →L[𝕜] F) :
    Function.Injective (preimageOrthLinear A) := fun y₁ y₂ h ↦ by
  ext
  rw [← apply_preimageOrth A y₁, ← apply_preimageOrth A y₂,
    show preimageOrth A y₁ = preimageOrth A y₂ from h]

/-- Normed additive commutative group structure on `OperatorRange A`, pulled back from `(A.ker)ᗮ`
along `preimageOrthLinear A`. -/
public instance instNormedAddCommGroup (A : E →L[𝕜] F) :
    NormedAddCommGroup (OperatorRange A) :=
  NormedAddCommGroup.induced (OperatorRange A) ↥((A.ker)ᗮ)
    (preimageOrthLinear A) (injective_preimageOrthLinear A)

/-- Inner product space structure on `OperatorRange A`, pulled back from `(A.ker)ᗮ` along
`preimageOrthLinear A`. -/
public instance instInnerProductSpace (A : E →L[𝕜] F) :
    InnerProductSpace 𝕜 (OperatorRange A) :=
  InnerProductSpace.induced (preimageOrthLinear A)

public theorem norm_def (A : E →L[𝕜] F) (y : OperatorRange A) :
    ‖y‖ = ‖preimageOrth A y‖ := by rfl

public theorem dist_def (A : E →L[𝕜] F) (y₁ y₂ : OperatorRange A) :
    dist y₁ y₂ = dist (preimageOrth A y₁) (preimageOrth A y₂) := by rfl

public theorem inner_def (A : E →L[𝕜] F) (y₁ y₂ : OperatorRange A) :
    ⟪y₁, y₂⟫_𝕜 = ⟪preimageOrth A y₁, preimageOrth A y₂⟫_𝕜 := by rfl

/-- Canonical linear isometric equivalence `↥((A.ker)ᗮ) ≃ₗᵢ[𝕜] OperatorRange A` sending `u` to
`⟨A u.1, ⟨u.1, rfl⟩⟩` with inverse `preimageOrth A`. -/
public def quotEquiv (A : E →L[𝕜] F) : ↥((A.ker)ᗮ) ≃ₗᵢ[𝕜] OperatorRange A where
  toFun u := ofApply A u.val
  map_add' u v := ofApply_add A u.val v.val
  map_smul' c u := ofApply_smul A c u.val
  invFun := preimageOrth A
  left_inv u := by
    rw [preimageOrth_ofApply]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  right_inv y := ofApply_coe_preimageOrth A y
  norm_map' u := by
    change ‖preimageOrth A (ofApply A u.val)‖ = ‖u‖
    rw [preimageOrth_ofApply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

public theorem quotEquiv_def (A : E →L[𝕜] F) (u : ↥((A.ker)ᗮ)) :
    quotEquiv A u = ⟨A u.val, ⟨u.val, rfl⟩⟩ := by rfl

@[simp, grind =] public theorem quotEquiv_apply (A : E →L[𝕜] F) (u : ↥((A.ker)ᗮ)) :
    quotEquiv A u = ofApply A u.val := by rfl

/-- Ambient value of `quotEquiv A u` equals `A u.1`. -/
@[grind =] public theorem val_quotEquiv (A : E →L[𝕜] F) (u : ↥((A.ker)ᗮ)) :
    (quotEquiv A u).val = A u.val := by rfl

@[simp, grind =] public theorem quotEquiv_symm_apply (A : E →L[𝕜] F) (y : OperatorRange A) :
    (quotEquiv A).symm y = preimageOrth A y := by rfl

/-- `OperatorRange A` is a complete Hilbert space whenever `E` is complete, transported from the
closed subspace `(A.ker)ᗮ` along `quotEquiv A`. -/
public instance instCompleteSpace (A : E →L[𝕜] F) : CompleteSpace (OperatorRange A) :=
  (quotEquiv A).symm.toIsometryEquiv.completeSpace

/-- Range inner product of `ofApply A x` and `ofApply A y` in terms of orthogonal projections onto
`(A.ker)ᗮ`. -/
public theorem inner_ofApply_eq_inner_starProjection (A : E →L[𝕜] F) (x y : E) :
    ⟪ofApply A x, ofApply A y⟫_𝕜 =
      ⟪((A.ker)ᗮ).starProjection x, ((A.ker)ᗮ).starProjection y⟫_𝕜 := by
  rw [inner_def, preimageOrth_ofApply, preimageOrth_ofApply, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- For vectors `x, y ∈ (A.ker)ᗮ`, the inner product of `ofApply A x` and `ofApply A y` in
`OperatorRange A` equals `⟪x, y⟫_𝕜`. -/
public theorem inner_ofApply_of_mem_orthogonal {A : E →L[𝕜] F} {x y : E}
    (hx : x ∈ (A.ker)ᗮ) (hy : y ∈ (A.ker)ᗮ) :
    ⟪ofApply A x, ofApply A y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [inner_ofApply_eq_inner_starProjection, Submodule.starProjection_eq_self_iff.mpr hx,
    Submodule.starProjection_eq_self_iff.mpr hy]

/-- Range norm of `ofApply A x` equals `‖((A.ker)ᗮ).starProjection x‖`. -/
public theorem norm_ofApply_eq_norm_starProjection (A : E →L[𝕜] F) (x : E) :
    ‖ofApply A x‖ = ‖((A.ker)ᗮ).starProjection x‖ := by
  rw [norm_def, preimageOrth_ofApply, ← Submodule.norm_coe,
    Submodule.coe_orthogonalProjectionOnto_apply]

/-- For `x ∈ (A.ker)ᗮ`, the range norm of `ofApply A x` equals `‖x‖`. -/
public theorem norm_ofApply_of_mem_orthogonal {A : E →L[𝕜] F} {x : E} (hx : x ∈ (A.ker)ᗮ) :
    ‖ofApply A x‖ = ‖x‖ := by
  rw [norm_ofApply_eq_norm_starProjection, Submodule.starProjection_eq_self_iff.mpr hx]

/-- The canonical surjection `ofApply A : E → OperatorRange A` is contractive:
`‖ofApply A x‖ ≤ ‖x‖`. -/
public theorem norm_ofApply_le (A : E →L[𝕜] F) (x : E) : ‖ofApply A x‖ ≤ ‖x‖ := by
  rw [norm_ofApply_eq_norm_starProjection]
  exact ((A.ker)ᗮ).norm_starProjection_apply_le x

/-- Every ambient value `z.val` in `F` is bounded in norm by `‖A‖ * ‖z‖`. -/
public theorem norm_val_le (A : E →L[𝕜] F) (z : OperatorRange A) : ‖z.val‖ ≤ ‖A‖ * ‖z‖ := by
  rw [← apply_preimageOrth A z, norm_def, ← Submodule.norm_coe]
  exact A.le_opNorm (preimageOrth A z : E)

/-- Bounded linear inclusion `z ↦ z.val` of `OperatorRange A` into the ambient space `F`. -/
public def inclusionCLM (A : E →L[𝕜] F) : OperatorRange A →L[𝕜] F :=
  LinearMap.mkContinuous { toFun := OperatorRange.val, map_add' := val_add, map_smul' := val_smul }
    ‖A‖ (norm_val_le A)

public theorem inclusionCLM_def (A : E →L[𝕜] F) :
    inclusionCLM A = LinearMap.mkContinuous
      { toFun := OperatorRange.val, map_add' := val_add, map_smul' := val_smul }
      ‖A‖ (norm_val_le A) := by rfl

@[simp, grind =] public theorem inclusionCLM_apply (A : E →L[𝕜] F) (z : OperatorRange A) :
    inclusionCLM A z = z.val := by rfl

/-- The inclusion `inclusionCLM A` is injective. -/
public theorem injective_inclusionCLM (A : E →L[𝕜] F) : Function.Injective (inclusionCLM A) :=
  val_injective

@[simp] public theorem ker_inclusionCLM (A : E →L[𝕜] F) : (inclusionCLM A).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_inclusionCLM A)

@[simp] public theorem range_inclusionCLM (A : E →L[𝕜] F) :
    (inclusionCLM A).range = A.range := by
  ext y
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- The ambient inclusion `inclusionCLM A : OperatorRange A →L[𝕜] F` has operator norm at most
`‖A‖`. -/
public theorem opNorm_inclusionCLM_le (A : E →L[𝕜] F) : ‖inclusionCLM A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) (norm_val_le A)

/-- **Contractive containment.** When `‖A‖ ≤ 1`, `OperatorRange A` is contractively contained in
`F`: `‖z.val‖ ≤ ‖z‖` for every `z : OperatorRange A`. -/
public theorem norm_val_le_of_opNorm_le_one {A : E →L[𝕜] F} (hA : ‖A‖ ≤ 1) (z : OperatorRange A) :
    ‖z.val‖ ≤ ‖z‖ :=
  (norm_val_le A z).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg z))

end HilbertDomain

/-! ### 3. Adjoint of inclusion and Douglas endomorphism lifting -/

section AdjointAndLift

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem adjoint_apply_mem_orthogonal_ker (A : E →L[𝕜] F) (y : F) :
    (A†) y ∈ (A.ker)ᗮ := by
  refine (A.ker.mem_orthogonal' _).mpr fun w hw ↦ ?_
  rw [adjoint_inner_left, show A w = 0 from hw, inner_zero_right]

/-- The Hilbert-space adjoint of `inclusionCLM A : OperatorRange A →L[𝕜] F` maps `y : F` to
`ofApply A ((A†) y)`. -/
public theorem adjoint_inclusionCLM_eq_ofApply (A : E →L[𝕜] F) (y : F) :
    ((inclusionCLM A)†) y = ofApply A ((A†) y) := by
  refine ext_inner_right 𝕜 fun z ↦ ?_
  let u := preimageOrth A z
  have hz : z = ofApply A u.val := (ofApply_coe_preimageOrth A z).symm
  calc ⟪((inclusionCLM A)†) y, z⟫_𝕜
      = ⟪y, A u.val⟫_𝕜 := by rw [adjoint_inner_left, inclusionCLM_apply, ← apply_preimageOrth A z]
    _ = ⟪(A†) y, u.val⟫_𝕜 := (adjoint_inner_left A u.val y).symm
    _ = ⟪ofApply A ((A†) y), ofApply A u.val⟫_𝕜 :=
        (inner_ofApply_of_mem_orthogonal (adjoint_apply_mem_orthogonal_ker A y) u.property).symm
    _ = ⟪ofApply A ((A†) y), z⟫_𝕜 := by rw [← hz]

/-- Ambient value of the adjoint of `inclusionCLM A`:
`(((inclusionCLM A)†) y).val = (A ∘L A†) y`. -/
@[simp, grind =] public theorem val_adjoint_inclusionCLM (A : E →L[𝕜] F) (y : F) :
    (((inclusionCLM A)†) y).val = (A ∘L A†) y := by
  rw [adjoint_inclusionCLM_eq_ofApply, val_ofApply, comp_apply]

@[simp] public theorem inclusionCLM_comp_adjoint_inclusionCLM (A : E →L[𝕜] F) :
    inclusionCLM A ∘L (inclusionCLM A)† = A ∘L A† := by
  ext y; exact val_adjoint_inclusionCLM A y

private theorem exists_liftEnd (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) :
    ∃ L : OperatorRange A →L[𝕜] OperatorRange A,
      inclusionCLM A ∘L L = T ∘L inclusionCLM A ∧ ‖L‖ ≤ c := by
  have hgram : (T ∘L inclusionCLM A) ∘L (T ∘L inclusionCLM A)† ≤
      ((c ^ 2 : ℝ) : 𝕜) • (inclusionCLM A ∘L (inclusionCLM A)†) := by
    rw [adjoint_comp, comp_assoc T (inclusionCLM A), ← comp_assoc (inclusionCLM A),
      inclusionCLM_comp_adjoint_inclusionCLM, ← comp_assoc T]
    exact hmaj
  exact ((douglas_range_le_tfae (T ∘L inclusionCLM A) (inclusionCLM A) hc).out 2 3).mp hgram

/-- **Douglas endomorphism lifting on $\mathcal{M}(A)$.** Any bounded operator `T : F →L[𝕜] F`
satisfying `T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)` (`0 ≤ c`) restricts to a
bounded operator `liftEnd A T hc hmaj` on `OperatorRange A` of norm at most `c`. -/
public def liftEnd (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) :
    OperatorRange A →L[𝕜] OperatorRange A :=
  Classical.choose (exists_liftEnd A T hc hmaj)

/-- `liftEnd` intertwines `inclusionCLM A` with `T`. -/
public theorem inclusionCLM_comp_liftEnd (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) :
    inclusionCLM A ∘L liftEnd A T hc hmaj = T ∘L inclusionCLM A :=
  (Classical.choose_spec (exists_liftEnd A T hc hmaj)).1

/-- Pointwise action of `liftEnd` on `.val` agrees with `T`. -/
@[simp, grind =] public theorem val_liftEnd (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) (z : OperatorRange A) :
    (liftEnd A T hc hmaj z).val = T z.val := by
  simpa only [comp_apply, inclusionCLM_apply] using
    DFunLike.congr_fun (inclusionCLM_comp_liftEnd A T hc hmaj) z

/-- The lifted endomorphism `liftEnd A T hc hmaj` has operator norm at most `c`. -/
public theorem opNorm_liftEnd_le (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) :
    ‖liftEnd A T hc hmaj‖ ≤ c :=
  (Classical.choose_spec (exists_liftEnd A T hc hmaj)).2

/-- Uniqueness characterization of `liftEnd` by intertwining with `inclusionCLM A`. -/
public theorem eq_liftEnd_iff (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†))
    {L : OperatorRange A →L[𝕜] OperatorRange A} :
    L = liftEnd A T hc hmaj ↔ inclusionCLM A ∘L L = T ∘L inclusionCLM A := by
  refine ⟨fun h ↦ h ▸ inclusionCLM_comp_liftEnd A T hc hmaj, fun hL ↦ ?_⟩
  ext z
  simpa only [comp_apply, inclusionCLM_apply, val_liftEnd] using DFunLike.congr_fun hL z

/-- `liftEnd` coincides canonically with the reduced right Douglas factor
`(T ∘L inclusionCLM A).rightFactorThru (inclusionCLM A)`. -/
public theorem liftEnd_eq_rightFactorThru (A : E →L[𝕜] F) (T : F →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hmaj : T ∘L (A ∘L A†) ∘L T† ≤ ((c ^ 2 : ℝ) : 𝕜) • (A ∘L A†)) :
    liftEnd A T hc hmaj = (T ∘L inclusionCLM A).rightFactorThru (inclusionCLM A) := by
  have hcomp := inclusionCLM_comp_liftEnd A T hc hmaj
  have hle : (T ∘L inclusionCLM A).range ≤ (inclusionCLM A).range := by
    rw [← hcomp]; rintro _ ⟨z, rfl⟩; exact ⟨liftEnd A T hc hmaj z, rfl⟩
  refine (eq_rightFactorThru_iff hle).mpr ⟨hcomp, fun z _ ↦ ?_⟩
  refine ((inclusionCLM A).ker.mem_orthogonal' z).mpr fun w hw ↦ ?_
  rw [ker_inclusionCLM, Submodule.mem_bot] at hw
  rw [hw, inner_zero_right]

end AdjointAndLift

section EquivOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Canonical linear isometric equivalence `OperatorRange (1 : H →L[𝕜] H) ≃ₗᵢ[𝕜] H`. -/
public def equivOne : OperatorRange (1 : H →L[𝕜] H) ≃ₗᵢ[𝕜] H where
  toFun z := z.val
  map_add' := val_add
  map_smul' := val_smul
  invFun x := ofApply (1 : H →L[𝕜] H) x
  left_inv z := OperatorRange.ext rfl
  right_inv _ := rfl
  norm_map' z := by
    change ‖z.val‖ = ‖z‖
    have hz : z = ofApply (1 : H →L[𝕜] H) z.val := OperatorRange.ext rfl
    have hmem : z.val ∈ ((1 : H →L[𝕜] H).ker)ᗮ := by
      refine ((1 : H →L[𝕜] H).ker.mem_orthogonal' z.val).mpr fun w hw ↦ ?_
      change (1 : H →L[𝕜] H) w = 0 at hw
      rw [one_apply_eq_self] at hw
      rw [hw, inner_zero_right]
    conv_rhs => rw [hz, norm_ofApply_of_mem_orthogonal hmem]

public theorem equivOne_def (z : OperatorRange (1 : H →L[𝕜] H)) : equivOne z = z.val := by rfl

@[simp, grind =] public theorem equivOne_apply (z : OperatorRange (1 : H →L[𝕜] H)) :
    equivOne z = z.val := by rfl

@[simp, grind =] public theorem equivOne_symm_apply (x : H) :
    (equivOne (𝕜 := 𝕜) (H := H)).symm x = ofApply (1 : H →L[𝕜] H) x := by rfl

end EquivOne

end OperatorRange

/-! ### 4. Positive square roots, contraction defect intertwining, and variational inequality -/

section ContractionDefect

section SingleSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_sqrt (D : H →L[ℂ] H) : (CFC.sqrt D)† = CFC.sqrt D :=
  (CFC.sqrt_nonneg D).isSelfAdjoint.adjoint_eq

private lemma sqrt_comp_sqrt {D : H →L[ℂ] H} (hD : 0 ≤ D) : CFC.sqrt D ∘L CFC.sqrt D = D :=
  CFC.sqrt_mul_sqrt_self D hD

/-- For a positive operator `0 ≤ D`, `CFC.sqrt D ∘L (CFC.sqrt D)† = D`. -/
public theorem sqrt_comp_adjoint_sqrt {D : H →L[ℂ] H} (hD : 0 ≤ D) :
    CFC.sqrt D ∘L (CFC.sqrt D)† = D := by
  rw [adjoint_sqrt, sqrt_comp_sqrt hD]

/-- For `0 ≤ D`, the ambient value of `(((OperatorRange.inclusionCLM (CFC.sqrt D))†) y)` equals
`D y`. -/
public theorem OperatorRange.val_adjoint_inclusionCLM_sqrt {D : H →L[ℂ] H} (hD : 0 ≤ D) (y : H) :
    (((OperatorRange.inclusionCLM (CFC.sqrt D))†) y).val = D y := by
  rw [OperatorRange.val_adjoint_inclusionCLM, sqrt_comp_adjoint_sqrt hD]

/-- If `0 ≤ D` and `D ≤ 1`, then `‖CFC.sqrt D‖ ≤ 1`. -/
public theorem opNorm_sqrt_le_one {D : H →L[ℂ] H} (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1) :
    ‖CFC.sqrt D‖ ≤ 1 := by
  have hsa : IsSelfAdjoint (CFC.sqrt D) := (CFC.sqrt_nonneg D).isSelfAdjoint
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← hsa.isSymmetric.apply_clm _ _, ← comp_apply (f := CFC.sqrt D), sqrt_comp_sqrt hD₀]
  have hre := (le_def.mp hD₁).re_inner_nonneg_left x
  simpa only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq,
    sub_nonneg] using hre

/-- If `0 ≤ D` and `D ≤ 1`, then `OperatorRange (CFC.sqrt D)` is contractively contained in `H`:
`‖z.val‖ ≤ ‖z‖`. -/
public theorem OperatorRange.norm_val_le_of_le_one {D : H →L[ℂ] H} (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1)
    (z : OperatorRange (CFC.sqrt D)) : ‖z.val‖ ≤ ‖z‖ :=
  OperatorRange.norm_val_le_of_opNorm_le_one (opNorm_sqrt_le_one hD₀ hD₁) z

private lemma cfc_eq_sqrt_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have hnn : 0 ≤ cfc Real.sqrt A := cfc_nonneg fun r _ ↦ Real.sqrt_nonneg r
  have hsq : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
    rw [← cfc_mul Real.sqrt Real.sqrt A Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn,
      cfc_congr (g := fun r : ℝ ↦ r) fun r hr ↦
        Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hr),
      cfc_id' ℝ A]
  exact CFC.sqrt_unique hsq hnn

private lemma spectrum_subset_Icc_of_norm_le {S : H →L[ℂ] H} (M : ℝ)
    (hS : IsSelfAdjoint S) (hSM : ‖S‖ ≤ M) : spectrum ℝ S ⊆ Set.Icc (-M) M := fun r hr ↦
  abs_le.mp <| (by simpa [Real.norm_eq_abs] using
    IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) S hr hS : |r| ≤ ‖S‖).trans hSM

private lemma norm_cfc_sqrt_sub_aeval_le {S : H →L[ℂ] H} {M δ : ℝ} {p : Polynomial ℝ}
    (hS : IsSelfAdjoint S) (hSub : spectrum ℝ S ⊆ Set.Icc (-M) M) (hδ : 0 ≤ δ)
    (hp : ∀ r ∈ Set.Icc (-M) M, |p.eval r - Real.sqrt r| < δ) :
    ‖cfc Real.sqrt S - Polynomial.aeval S p‖ ≤ δ := by
  rw [← cfc_polynomial p S hS, ← cfc_sub Real.sqrt (fun r ↦ p.eval r) S
    Real.continuous_sqrt.continuousOn p.continuous.continuousOn]
  exact norm_cfc_le hδ fun r hr ↦ by
    simpa [Real.norm_eq_abs, abs_sub_comm] using (hp r (hSub hr)).le

end SingleSpace

section TwoSpaces

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- For any operator `T : E →L[ℂ] F`, `(1 : E →L[ℂ] E) - T† ∘L T ≤ 1`. -/
public theorem one_sub_adjoint_comp_le_one (T : E →L[ℂ] F) : (1 : E →L[ℂ] E) - T† ∘L T ≤ 1 := by
  rw [le_def, sub_sub_cancel]; exact isPositive_adjoint_comp_self T

/-- For any operator `T : E →L[ℂ] F`, `(1 : F →L[ℂ] F) - T ∘L T† ≤ 1`. -/
public theorem one_sub_comp_adjoint_le_one (T : E →L[ℂ] F) : (1 : F →L[ℂ] F) - T ∘L T† ≤ 1 := by
  simpa only [adjoint_adjoint] using one_sub_adjoint_comp_le_one (T†)

/-- For any contraction `‖T‖ ≤ 1`, the defect operator `(1 : E →L[ℂ] E) - T† ∘L T` is positive. -/
public theorem one_sub_adjoint_comp_nonneg {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : E →L[ℂ] E) - T† ∘L T := by
  have hle : T† ∘L T ≤ ((1 ^ 2 : ℝ) : ℂ) • ((1 : E →L[ℂ] E)† ∘L 1) :=
    (forall_norm_le_iff_adjoint_comp_self_le T (1 : E →L[ℂ] E) zero_le_one).mp fun x ↦ by
      rw [one_apply_eq_self]
      exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  exact sub_nonneg.mpr <|
    by simpa only [one_pow, Complex.ofReal_one, one_smul, one_def, adjoint_id, comp_id] using hle

/-- For any contraction `‖T‖ ≤ 1`, the adjoint defect operator `(1 : F →L[ℂ] F) - T ∘L T†` is
positive. -/
public theorem one_sub_comp_adjoint_nonneg {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : F →L[ℂ] F) - T ∘L T† := by
  have hT_adj : ‖T†‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  simpa only [adjoint_adjoint] using one_sub_adjoint_comp_nonneg hT_adj

omit [CompleteSpace E] [CompleteSpace F] in
private lemma aeval_comp_eq_comp_aeval {A : F →L[ℂ] F} {B : E →L[ℂ] E} {V : F →L[ℂ] E}
    (hV : V ∘L A = B ∘L V) (p : Polynomial ℝ) :
    V ∘L Polynomial.aeval A p = Polynomial.aeval B p ∘L V := by
  induction p using Polynomial.induction_on with
  | C r => ext x; simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, comp_add, add_comp, hp, hq]
  | monomial n r _ =>
    have hpow : ∀ k : ℕ, V ∘L (A ^ k) = (B ^ k) ∘L V := by
      intro k
      induction k with
      | zero => ext x; simp
      | succ k ih =>
        calc V ∘L (A ^ (k + 1)) = (V ∘L (A ^ k)) ∘L A := by rw [pow_succ, mul_def, comp_assoc]
          _ = ((B ^ k) ∘L V) ∘L A := by rw [ih]
          _ = (B ^ k) ∘L (V ∘L A) := comp_assoc _ _ _
          _ = (B ^ k) ∘L (B ∘L V) := by rw [hV]
          _ = (B ^ (k + 1)) ∘L V := by rw [pow_succ, mul_def, comp_assoc]
    ext x
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, comp_apply, mul_def, smul_apply, one_apply_eq_self]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    exact congrArg (r • ·) (DFunLike.congr_fun (hpow (n + 1)) x)

private lemma comp_sqrt_eq_sqrt_comp {A : F →L[ℂ] F} {B : E →L[ℂ] E} {V : F →L[ℂ] E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : V ∘L A = B ∘L V) :
    V ∘L CFC.sqrt A = CFC.sqrt B ∘L V := by
  rw [cfc_eq_sqrt_of_nonneg hA, cfc_eq_sqrt_of_nonneg hB]
  have hA_sa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hB_sa : IsSelfAdjoint B := hB.isSelfAdjoint
  set M : ℝ := max ‖A‖ ‖B‖ + 1
  have hA_sub := spectrum_subset_Icc_of_norm_le M hA_sa (by linarith [le_max_left ‖A‖ ‖B‖])
  have hB_sub := spectrum_subset_Icc_of_norm_le M hB_sa (by linarith [le_max_right ‖A‖ ‖B‖])
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  set δ : ℝ := ε / (2 * (‖V‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M Real.sqrt
    Real.continuous_sqrt.continuousOn δ hδ
  have hpA := norm_cfc_sqrt_sub_aeval_le hA_sa hA_sub hδ.le hp
  have hpB := norm_cfc_sqrt_sub_aeval_le hB_sa hB_sub hδ.le hp
  have hsplit : V ∘L cfc Real.sqrt A - cfc Real.sqrt B ∘L V =
      V ∘L (cfc Real.sqrt A - Polynomial.aeval A p) -
        (cfc Real.sqrt B - Polynomial.aeval B p) ∘L V := by
    rw [comp_sub, sub_comp, aeval_comp_eq_comp_aeval hV p]
    abel
  calc ‖V ∘L cfc Real.sqrt A - cfc Real.sqrt B ∘L V‖
      = ‖V ∘L (cfc Real.sqrt A - Polynomial.aeval A p) -
          (cfc Real.sqrt B - Polynomial.aeval B p) ∘L V‖ := by rw [hsplit]
    _ ≤ ‖V‖ * ‖cfc Real.sqrt A - Polynomial.aeval A p‖ +
          ‖cfc Real.sqrt B - Polynomial.aeval B p‖ * ‖V‖ :=
        (norm_sub_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))
    _ ≤ ‖V‖ * δ + δ * ‖V‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hpA (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hpB (norm_nonneg _))
    _ ≤ 2 * (‖V‖ + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Contraction defect intertwining (adjoint form).** For any contraction `‖T‖ ≤ 1`,
`T† ∘L CFC.sqrt (1 - T ∘L T†) = CFC.sqrt (1 - T† ∘L T) ∘L T†`. -/
public theorem adjoint_comp_sqrt_one_sub_comp_adjoint {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) :
    T† ∘L CFC.sqrt (1 - T ∘L T†) = CFC.sqrt (1 - T† ∘L T) ∘L T† := by
  refine comp_sqrt_eq_sqrt_comp (one_sub_comp_adjoint_nonneg hT) (one_sub_adjoint_comp_nonneg hT) ?_
  ext x; simp [comp_assoc]

/-- **Contraction defect intertwining (forward form).** For any contraction `‖T‖ ≤ 1`,
`CFC.sqrt (1 - T ∘L T†) ∘L T = T ∘L CFC.sqrt (1 - T† ∘L T)`. -/
public theorem sqrt_one_sub_comp_adjoint_comp {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) :
    CFC.sqrt (1 - T ∘L T†) ∘L T = T ∘L CFC.sqrt (1 - T† ∘L T) := by
  have h := congrArg adjoint (adjoint_comp_sqrt_one_sub_comp_adjoint hT)
  simpa only [adjoint_comp, adjoint_adjoint, adjoint_sqrt] using h

private theorem norm_sqrt_one_sub_adjoint_comp_apply_sq {B : E →L[ℂ] F}
    (hB : 0 ≤ 1 - B† ∘L B) (u : E) :
    ‖CFC.sqrt (1 - B† ∘L B) u‖ ^ 2 = ‖u‖ ^ 2 - ‖B u‖ ^ 2 := by
  have hsa : IsSelfAdjoint (CFC.sqrt (1 - B† ∘L B)) := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← comp_apply (f := CFC.sqrt (1 - B† ∘L B)), sqrt_comp_sqrt hB]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    inner_self_eq_norm_sq, adjoint_inner_left]

/-- **Exact contraction-defect Pythagorean identity.** For any contraction `‖T‖ ≤ 1` and all
`v : F` and `x : E`, `‖CFC.sqrt (1 - T ∘L T†) v + T x‖ ^ 2` plus
`‖(T†) v - CFC.sqrt (1 - T† ∘L T) x‖ ^ 2` equals `‖v‖ ^ 2 + ‖x‖ ^ 2`. -/
public theorem norm_sqrt_one_sub_add_apply_sq {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1) (v : F) (x : E) :
    ‖CFC.sqrt (1 - T ∘L T†) v + T x‖ ^ 2 + ‖(T†) v - CFC.sqrt (1 - T† ∘L T) x‖ ^ 2 =
      ‖v‖ ^ 2 + ‖x‖ ^ 2 := by
  set Dstar : F →L[ℂ] F := CFC.sqrt (1 - T ∘L T†)
  set D : E →L[ℂ] E := CFC.sqrt (1 - T† ∘L T)
  have hDstar_sq : ‖Dstar v‖ ^ 2 = ‖v‖ ^ 2 - ‖(T†) v‖ ^ 2 := by
    simpa only [Dstar, adjoint_adjoint] using norm_sqrt_one_sub_adjoint_comp_apply_sq
      (B := T.adjoint) (by simpa only [adjoint_adjoint] using one_sub_comp_adjoint_nonneg hT) v
  have hD_sq : ‖D x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 :=
    norm_sqrt_one_sub_adjoint_comp_apply_sq (one_sub_adjoint_comp_nonneg hT) x
  have hD_sa : IsSelfAdjoint D := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hcross : ⟪Dstar v, T x⟫_ℂ = ⟪(T†) v, D x⟫_ℂ := by
    have hint := DFunLike.congr_fun (adjoint_comp_sqrt_one_sub_comp_adjoint hT) v
    simp only [comp_apply] at hint
    rw [← adjoint_inner_left T, hint, hD_sa.isSymmetric.apply_clm]
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hDstar_sq, hD_sq, hcross]
  ring

/-- **De Branges–Rovnyak variational inequality.** For any contraction `‖T‖ ≤ 1` and all
`v : F` and `x : E`, `‖CFC.sqrt (1 - T ∘L T†) v + T x‖ ^ 2 - ‖x‖ ^ 2 ≤ ‖v‖ ^ 2`. -/
public theorem norm_sqrt_one_sub_add_apply_sq_sub_le {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1)
    (v : F) (x : E) :
    ‖CFC.sqrt (1 - T ∘L T†) v + T x‖ ^ 2 - ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  linarith [norm_sqrt_one_sub_add_apply_sq hT v x,
    sq_nonneg ‖(T†) v - CFC.sqrt (1 - T† ∘L T) x‖]

/-- **Defect quadratic-form bound from defect-range membership.** If `‖T‖ ≤ 1` and
`T g ∈ LinearMap.range (CFC.sqrt (1 - T ∘L T†))`, then there exists `K ≥ 0` such that
`‖⟪g, u⟫_ℂ‖ ^ 2 ≤ K * (‖u‖ ^ 2 - ‖T u‖ ^ 2)` for every `u : E`. -/
public theorem exists_inner_sq_le_defect_of_map_mem_range_sqrt {T : E →L[ℂ] F} (hT : ‖T‖ ≤ 1)
    {g : E}
    (hg : T g ∈ LinearMap.range ((CFC.sqrt (1 - T ∘L T†) : F →L[ℂ] F) : F →ₗ[ℂ] F)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E, ‖⟪g, u⟫_ℂ‖ ^ 2 ≤ K * (‖u‖ ^ 2 - ‖T u‖ ^ 2) := by
  obtain ⟨v, hv⟩ := hg
  change CFC.sqrt (1 - T ∘L T†) v = T g at hv
  set D : E →L[ℂ] E := CFC.sqrt (1 - T† ∘L T)
  set w : E := D g + (T†) v
  refine ⟨‖w‖ ^ 2, sq_nonneg ‖w‖, fun u ↦ ?_⟩
  have hDu_sq : ‖D u‖ ^ 2 = ‖u‖ ^ 2 - ‖T u‖ ^ 2 :=
    norm_sqrt_one_sub_adjoint_comp_apply_sq (one_sub_adjoint_comp_nonneg hT) u
  have hDw : D w = g := by
    have hint := DFunLike.congr_fun (adjoint_comp_sqrt_one_sub_comp_adjoint hT) v
    simp only [comp_apply, hv] at hint
    calc D w = (D ∘L D) g + D ((T†) v) := by rw [map_add, comp_apply]
      _ = (1 - T† ∘L T) g + (T†) (T g) := by
          rw [sqrt_comp_sqrt (one_sub_adjoint_comp_nonneg hT), hint]
      _ = g := by simp [sub_apply, comp_apply]
  have hinner : ⟪g, u⟫_ℂ = ⟪w, D u⟫_ℂ := by
    have hD_sa : IsSelfAdjoint D := (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [← hDw, hD_sa.isSymmetric.apply_clm]
  rw [hinner, ← hDu_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w (D u)) 2

end TwoSpaces

end ContractionDefect

/-! ### 5. Non-closed strict infinite-dimensional operator-range witness on `ℓ²(ℕ, ℂ)` -/

section StrictWitness

/-- The diagonal multiplier `invSuccDiagLp` on `lp (fun _ : ℕ ↦ ℂ) 2` has trivial kernel. -/
public theorem ker_invSuccDiagLp : (invSuccDiagLp (𝕜 := ℂ)).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  ext n
  have hn : invSuccDiagLp u n = 0 := by
    rw [LinearMap.mem_ker, coe_coe] at hu
    rw [hu, FunLike.coe_zero, Pi.zero_apply]
  rw [invSuccDiagLp_apply, mul_eq_zero] at hn
  have hne : ((n + 1 : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  exact hn.resolve_left hne

/-- The ambient inclusion `OperatorRange.inclusionCLM (invSuccDiagLp (𝕜 := ℂ))` is not surjective,
since the range of `invSuccDiagLp` is dense and non-closed in `ℓ²(ℕ, ℂ)`. -/
public theorem not_surjective_inclusionCLM_invSuccDiagLp :
    ¬ Function.Surjective (OperatorRange.inclusionCLM (invSuccDiagLp (𝕜 := ℂ))) := by
  intro hsurj
  apply not_isClosed_range_invSuccDiagLp (𝕜 := ℂ)
  have hrange : ((invSuccDiagLp (𝕜 := ℂ)).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) = Set.univ := by
    rw [← OperatorRange.range_inclusionCLM, LinearMap.coe_range, coe_coe, hsurj.range_eq]
  rw [hrange]
  exact isClosed_univ

/-- On standard basis vectors `lp.single 2 n 1` in `ℓ²(ℕ, ℂ)`, `ofApply` has unit operator-range
norm `1` while its ambient `ℓ²` norm equals `((n : ℝ) + 1)⁻¹`. -/
public theorem norm_ofApply_invSuccDiagLp_single (n : ℕ) :
    ‖OperatorRange.ofApply (invSuccDiagLp (𝕜 := ℂ)) (lp.single 2 n (1 : ℂ))‖ = 1 ∧
      ‖(OperatorRange.ofApply (invSuccDiagLp (𝕜 := ℂ)) (lp.single 2 n (1 : ℂ))).val‖ =
        ((n : ℝ) + 1)⁻¹ := by
  have hmem : lp.single 2 n (1 : ℂ) ∈ ((invSuccDiagLp (𝕜 := ℂ)).ker)ᗮ := by
    refine ((invSuccDiagLp (𝕜 := ℂ)).ker.mem_orthogonal' _).mpr fun w hw ↦ ?_
    rw [ker_invSuccDiagLp, Submodule.mem_bot] at hw
    rw [hw, inner_zero_right]
  constructor
  · rw [OperatorRange.norm_ofApply_of_mem_orthogonal hmem, lp.norm_single (by positivity)]
    exact norm_one
  · rw [OperatorRange.val_ofApply, invSuccDiagLp_single, mul_one, lp.norm_single (by positivity),
      norm_inv]
    have hcast : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_natCast]
    push_cast
    rfl

/-- Strict norm-separation witness in `OperatorRange (invSuccDiagLp (𝕜 := ℂ))`: there exists a
nonzero vector `z` with `0 < ‖z.val‖` and `‖z.val‖ < ‖z‖`. -/
public theorem exists_norm_val_lt_norm_invSuccDiagLp :
    ∃ z : OperatorRange (invSuccDiagLp (𝕜 := ℂ)), 0 < ‖z.val‖ ∧ ‖z.val‖ < ‖z‖ := by
  refine ⟨OperatorRange.ofApply (invSuccDiagLp (𝕜 := ℂ)) (lp.single 2 1 (1 : ℂ)), ?_⟩
  obtain ⟨hnorm, hval⟩ := norm_ofApply_invSuccDiagLp_single 1
  rw [hnorm, hval]
  norm_num

end StrictWitness

end PaperLib.ContinuousLinearMap
