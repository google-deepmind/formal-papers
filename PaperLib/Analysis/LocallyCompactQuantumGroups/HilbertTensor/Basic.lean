module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Completed Hilbert Tensor Products, Functoriality, and Symmetric Monoidal Coherence

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module constructs the completed Hilbert tensor
product `HilbertTensor 𝕜 E F` of inner product spaces, establishes pure-tensor calculus, norm
density, continuous-linear and inner-product extensionality, bounded and isometric tensor
functoriality, Hilbert-space adjoint compatibility, unital `⋆`-algebra factor embeddings, symmetric
braiding, scalar unitors, and Mac Lane's pentagon-coherent completed associator without
finite-dimensionality or factor-completeness hypotheses.

## Main declarations

* `HilbertTensor`, `HilbertTensor.tmul`, `HilbertTensor.tmulRight`, `HilbertTensor.tmulLeft`:
  the uniform metric completion of `E ⊗[𝕜] F`, completed pure tensors, and bounded pure-tensor
  insertion operators.
* `HilbertTensor.dense_span_tmul`, `HilbertTensor.hom_ext`,
  `HilbertTensor.ext_inner_tmul_left`, `HilbertTensor.ext_inner_tmul_right`: norm density of the
  pure-tensor span and continuous-linear / inner-product extensionality principles.
* `HilbertTensor.mapL`, `HilbertTensor.adjoint_mapL`, `HilbertTensor.includeLeftStarAlgHom`,
  `HilbertTensor.includeRightStarAlgHom`, `HilbertTensor.congrIsometry`: completed bounded and
  isometric tensor functoriality, Hilbert-space adjoint compatibility, and unital `⋆`-algebra
  factor embeddings.
* `HilbertTensor.commIsometry`, `HilbertTensor.lidCompletionIsometry`,
  `HilbertTensor.ridCompletionIsometry`, `HilbertTensor.lidIsometry`, `HilbertTensor.ridIsometry`,
  `HilbertTensor.nonempty_lidEquiv_iff_completeSpace`,
  `HilbertTensor.nonempty_ridEquiv_iff_completeSpace`, `HilbertTensor.denseRange_mapIsometry`,
  `HilbertTensor.assocIsometry`, `HilbertTensor.assocIsometry_pentagon`: symmetric monoidal
  isometries, completeness characterization of scalar unitors, dense-range tensor isometries, and
  Mac Lane's pentagon identity without finite-dimensionality hypotheses.

## References

* Nabin Kumar Sahu, Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of
  Hardy Spaces*, arXiv:2308.11330 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open UniformSpace

/-- The completed Hilbert tensor product $E \mathbin{\widehat{\otimes}}_{\mathbb{K}} F$ of two
inner product spaces over $\mathbb{K}$, defined as the uniform metric completion of
$E \otimes_{\mathbb{K}} F$. -/
abbrev HilbertTensor (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] : Type _ := Completion (E ⊗[𝕜] F)

namespace HilbertTensor

/-! ### Pure tensors, bounded insertion maps, density, and extensionality -/

section PureTensors
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable (𝕜) in
/-- Completed pure tensor $x \mathbin{\widehat{\otimes}} y$, defined as the image of $x \otimes y$
in the uniform completion of $E \otimes_{\mathbb{K}} F$. -/
noncomputable def tmul (x : E) (y : F) : HilbertTensor 𝕜 E F :=
  ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F)

/-- Definitional unfolding of `tmul 𝕜 x y` as the completion embedding of `x ⊗ₜ[𝕜] y`. -/
theorem tmul_def (x : E) (y : F) :
    tmul 𝕜 x y = ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) := by rfl

/-- On completed pure tensors, the inner product is the product of the factor inner products. -/
@[simp, grind =] theorem inner_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    inner 𝕜 (tmul 𝕜 x₁ y₁) (tmul 𝕜 x₂ y₂) = inner 𝕜 x₁ x₂ * inner 𝕜 y₁ y₂ := by
  rw [tmul_def, tmul_def, Completion.inner_coe, TensorProduct.inner_tmul]

/-- The norm of a completed pure tensor is the product of the norms of its factors. -/
@[simp, grind =] theorem norm_tmul (x : E) (y : F) : ‖tmul 𝕜 x y‖ = ‖x‖ * ‖y‖ := by
  rw [tmul_def, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Tensoring on the right with `0` yields `0`. -/
@[simp, grind =] theorem tmul_zero (x : E) : tmul 𝕜 x (0 : F) = 0 := by simp [tmul_def]

/-- Tensoring on the left with `0` yields `0`. -/
@[simp, grind =] theorem zero_tmul (y : F) : tmul 𝕜 (0 : E) y = 0 := by simp [tmul_def]

/-- Right additivity of completed pure tensors. -/
theorem tmul_add (x : E) (y₁ y₂ : F) : tmul 𝕜 x (y₁ + y₂) = tmul 𝕜 x y₁ + tmul 𝕜 x y₂ := by
  rw [tmul_def, TensorProduct.tmul_add, Completion.coe_add, ← tmul_def, ← tmul_def]

/-- Left additivity of completed pure tensors. -/
theorem add_tmul (x₁ x₂ : E) (y : F) : tmul 𝕜 (x₁ + x₂) y = tmul 𝕜 x₁ y + tmul 𝕜 x₂ y := by
  rw [tmul_def, TensorProduct.add_tmul, Completion.coe_add, ← tmul_def, ← tmul_def]

/-- Bilinear balancing of scalar multiplication across the two factors of `tmul`. -/
theorem smul_tmul (c : 𝕜) (x : E) (y : F) : tmul 𝕜 (c • x) y = tmul 𝕜 x (c • y) := by
  rw [tmul_def, TensorProduct.smul_tmul, ← tmul_def]

/-- Right scalar homogeneity of completed pure tensors. -/
@[simp, grind =] theorem tmul_smul (c : 𝕜) (x : E) (y : F) :
    tmul 𝕜 x (c • y) = c • tmul 𝕜 x y := by
  rw [tmul_def, TensorProduct.tmul_smul, Completion.coe_smul, ← tmul_def]

/-- Left scalar homogeneity of completed pure tensors. -/
@[simp, grind =] theorem smul_tmul' (c : 𝕜) (x : E) (y : F) :
    tmul 𝕜 (c • x) y = c • tmul 𝕜 x y := by rw [smul_tmul, tmul_smul]

/-- Negation in the right factor of a completed pure tensor pulls out. -/
@[simp, grind =] theorem tmul_neg (x : E) (y : F) : tmul 𝕜 x (-y) = -tmul 𝕜 x y := by
  simpa using tmul_smul (-1 : 𝕜) x y

/-- Negation in the left factor of a completed pure tensor pulls out. -/
@[simp, grind =] theorem neg_tmul (x : E) (y : F) : tmul 𝕜 (-x) y = -tmul 𝕜 x y := by
  simpa using smul_tmul' (-1 : 𝕜) x y

/-- The completed Hilbert tensor product of two nontrivial inner product spaces is nontrivial. -/
instance instNontrivial [Nontrivial E] [Nontrivial F] : Nontrivial (HilbertTensor 𝕜 E F) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  refine ⟨⟨tmul 𝕜 x y, 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖tmul 𝕜 x y‖ = 0 := by simp [h]
  rw [norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
  exact hnorm.elim hx hy

variable (𝕜) in
/-- Bounded right pure-tensor insertion map $R_x(y) = x \mathbin{\widehat{\otimes}} y$. -/
noncomputable def tmulRight (x : E) : F →L[𝕜] HilbertTensor 𝕜 E F :=
  Completion.toComplL ∘L TensorProduct.mkL 𝕜 E F x

/-- Definitional unfolding of `tmulRight 𝕜 x` as
`Completion.toComplL ∘L TensorProduct.mkL 𝕜 E F x`. -/
theorem tmulRight_def (x : E) : (tmulRight 𝕜 x : F →L[𝕜] HilbertTensor 𝕜 E F) =
    Completion.toComplL ∘L TensorProduct.mkL 𝕜 E F x := by rfl

/-- Evaluation of `tmulRight 𝕜 x` at `y` gives `tmul 𝕜 x y`. -/
@[simp, grind =] theorem tmulRight_apply (x : E) (y : F) : tmulRight 𝕜 x y = tmul 𝕜 x y := by rfl

/-- Operator-norm bound $\|R_x\| \le \|x\|$ for right pure-tensor insertion. -/
theorem norm_tmulRight_le (x : E) : ‖(tmulRight 𝕜 x : F →L[𝕜] HilbertTensor 𝕜 E F)‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by simp

/-- Right pure-tensor insertion at `0` is the zero operator. -/
@[simp, grind =] theorem tmulRight_zero :
    (tmulRight 𝕜 (0 : E) : F →L[𝕜] HilbertTensor 𝕜 E F) = 0 := by ext y; simp

/-- Additivity of `tmulRight 𝕜 x` in `x`. -/
theorem tmulRight_add (x₁ x₂ : E) : (tmulRight 𝕜 (x₁ + x₂) : F →L[𝕜] HilbertTensor 𝕜 E F) =
    tmulRight 𝕜 x₁ + tmulRight 𝕜 x₂ := by ext y; simp [add_tmul]

/-- Scalar homogeneity of `tmulRight 𝕜 x` in `x`. -/
theorem tmulRight_smul (c : 𝕜) (x : E) :
    (tmulRight 𝕜 (c • x) : F →L[𝕜] HilbertTensor 𝕜 E F) = c • tmulRight 𝕜 x := by ext y; simp

variable (𝕜) in
/-- Bounded left pure-tensor insertion map $L_y(x) = x \mathbin{\widehat{\otimes}} y$. -/
noncomputable def tmulLeft (y : F) : E →L[𝕜] HilbertTensor 𝕜 E F :=
  Completion.toComplL ∘L (TensorProduct.mkL 𝕜 E F).flip y

/-- Definitional unfolding of `tmulLeft 𝕜 y` as
`Completion.toComplL ∘L (TensorProduct.mkL 𝕜 E F).flip y`. -/
theorem tmulLeft_def (y : F) : (tmulLeft 𝕜 y : E →L[𝕜] HilbertTensor 𝕜 E F) =
    Completion.toComplL ∘L (TensorProduct.mkL 𝕜 E F).flip y := by rfl

/-- Evaluation of `tmulLeft 𝕜 y` at `x` gives `tmul 𝕜 x y`. -/
@[simp, grind =] theorem tmulLeft_apply (y : F) (x : E) : tmulLeft 𝕜 y x = tmul 𝕜 x y := by rfl

/-- Operator-norm bound $\|L_y\| \le \|y\|$ for left pure-tensor insertion. -/
theorem norm_tmulLeft_le (y : F) : ‖(tmulLeft 𝕜 y : E →L[𝕜] HilbertTensor 𝕜 E F)‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun x ↦ by simp [mul_comm]

/-- Left pure-tensor insertion at `0` is the zero operator. -/
@[simp, grind =] theorem tmulLeft_zero :
    (tmulLeft 𝕜 (0 : F) : E →L[𝕜] HilbertTensor 𝕜 E F) = 0 := by ext x; simp

/-- Additivity of `tmulLeft 𝕜 y` in `y`. -/
theorem tmulLeft_add (y₁ y₂ : F) : (tmulLeft 𝕜 (y₁ + y₂) : E →L[𝕜] HilbertTensor 𝕜 E F) =
    tmulLeft 𝕜 y₁ + tmulLeft 𝕜 y₂ := by ext x; simp [tmul_add]

/-- Scalar homogeneity of `tmulLeft 𝕜 y` in `y`. -/
theorem tmulLeft_smul (c : 𝕜) (y : F) :
    (tmulLeft 𝕜 (c • y) : E →L[𝕜] HilbertTensor 𝕜 E F) = c • tmulLeft 𝕜 y := by ext x; simp

/-- The topological closure of the `𝕜`-span of completed pure tensors is `⊤`. -/
theorem topologicalClosure_span_tmul :
    (Submodule.span 𝕜
      {z : HilbertTensor 𝕜 E F | ∃ (x : E) (y : F), tmul 𝕜 x y = z}).topologicalClosure = ⊤ := by
  let K : Submodule 𝕜 (HilbertTensor 𝕜 E F) :=
    (Submodule.span 𝕜
      {z : HilbertTensor 𝕜 E F | ∃ (x : E) (y : F), tmul 𝕜 x y = z}).topologicalClosure
  rw [eq_top_iff]; intro w _
  refine Completion.induction_on w (Submodule.isClosed_topologicalClosure _) fun t ↦ ?_
  refine TensorProduct.inductionOn t
    (fun x y ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩))
    fun a b ha hb ↦ by rw [Completion.coe_add]; exact K.add_mem ha hb

/-- The `𝕜`-linear span of completed pure tensors is norm-dense in `HilbertTensor 𝕜 E F`. -/
theorem dense_span_tmul : Dense (Submodule.span 𝕜
    {z : HilbertTensor 𝕜 E F | ∃ (x : E) (y : F), tmul 𝕜 x y = z} : Set (HilbertTensor 𝕜 E F)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, topologicalClosure_span_tmul,
    Submodule.top_coe]

/-- Two continuous semilinear maps from `HilbertTensor 𝕜 E F` into a Hausdorff topological module
coincide when they agree on all completed pure tensors. -/
theorem hom_ext {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensor 𝕜 E F →SL[σ] M}
    (h : ∀ (x : E) (y : F), f (tmul 𝕜 x y) = g (tmul 𝕜 x y)) : f = g := by
  ext w
  refine Completion.induction_on w (isClosed_eq f.continuous g.continuous) fun t ↦ ?_
  refine TensorProduct.inductionOn t (fun x y ↦ h x y) fun a b ha hb ↦ ?_
  rw [Completion.coe_add, map_add, map_add, ha, hb]

/-- Two continuous semilinear maps out of `HilbertTensor 𝕜 E F` into a Hausdorff topological
module are equal if and only if they agree on all completed pure tensors. -/
theorem hom_ext_iff {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensor 𝕜 E F →SL[σ] M} :
    f = g ↔ ∀ (x : E) (y : F), f (tmul 𝕜 x y) = g (tmul 𝕜 x y) := ⟨fun h _ _ ↦ h ▸ rfl, hom_ext⟩

/-- Two semilinear isometric equivalences out of `HilbertTensor 𝕜 E F` coincide when they agree on
all completed pure tensors. -/
theorem isometryEquiv_ext {𝕜₂ M : Type*} [NormedField 𝕜₂]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [NormedAddCommGroup M] [NormedSpace 𝕜₂ M] {e₁ e₂ : HilbertTensor 𝕜 E F ≃ₛₗᵢ[σ₁₂] M}
    (h : ∀ (x : E) (y : F), e₁ (tmul 𝕜 x y) = e₂ (tmul 𝕜 x y)) : e₁ = e₂ := by
  have hc :
      e₁.toLinearIsometry.toContinuousLinearMap = e₂.toLinearIsometry.toContinuousLinearMap :=
    hom_ext h
  ext w; exact DFunLike.congr_fun hc w

/-- Right inner-product extensionality against completed pure tensors in `HilbertTensor 𝕜 E F`. -/
theorem ext_inner_tmul_right {u v : HilbertTensor 𝕜 E F}
    (h : ∀ (x : E) (y : F), inner 𝕜 u (tmul 𝕜 x y) = inner 𝕜 v (tmul 𝕜 x y)) : u = v := by
  have hSL : innerSL 𝕜 u = innerSL 𝕜 v := hom_ext h
  exact ext_inner_right 𝕜 fun w ↦ DFunLike.congr_fun hSL w

/-- Left inner-product extensionality against completed pure tensors in `HilbertTensor 𝕜 E F`. -/
theorem ext_inner_tmul_left {u v : HilbertTensor 𝕜 E F}
    (h : ∀ (x : E) (y : F), inner 𝕜 (tmul 𝕜 x y) u = inner 𝕜 (tmul 𝕜 x y) v) : u = v :=
  ext_inner_tmul_right fun x y ↦ by
    simpa only [← inner_conj_symm u, ← inner_conj_symm v, starRingEnd_apply, star_inj] using h x y

/-- Equivalence form of left inner-product extensionality against completed pure tensors. -/
theorem ext_inner_tmul_left_iff {u v : HilbertTensor 𝕜 E F} :
    u = v ↔ ∀ (x : E) (y : F), inner 𝕜 (tmul 𝕜 x y) u = inner 𝕜 (tmul 𝕜 x y) v :=
  ⟨fun h _ _ ↦ h ▸ rfl, ext_inner_tmul_left⟩
end PureTensors

section IteratedExt
variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- Extensionality for continuous semilinear maps out of a right-associated threefold completed
Hilbert tensor product `HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)`. -/
theorem hom_ext_threefold {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →SL[σ] M}
    (h : ∀ (x : E) (y : F) (z : G),
      f (tmul 𝕜 x (tmul 𝕜 y z)) = g (tmul 𝕜 x (tmul 𝕜 y z))) : f = g :=
  hom_ext fun x w ↦ DFunLike.congr_fun (hom_ext fun y z ↦ h x y z :
    f.comp (tmulRight 𝕜 x) = g.comp (tmulRight 𝕜 x)) w

/-- Extensionality for continuous semilinear maps out of a left-associated threefold completed
Hilbert tensor product `HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G`. -/
theorem hom_ext_threefold_left {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G →SL[σ] M}
    (h : ∀ (x : E) (y : F) (z : G),
      f (tmul 𝕜 (tmul 𝕜 x y) z) = g (tmul 𝕜 (tmul 𝕜 x y) z)) : f = g :=
  hom_ext fun u z ↦ DFunLike.congr_fun (hom_ext fun x y ↦ h x y z :
    f.comp (tmulLeft 𝕜 z) = g.comp (tmulLeft 𝕜 z)) u

/-- Extensionality for semilinear isometric equivalences out of a right-associated threefold
completed Hilbert tensor product `HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)`. -/
theorem isometryEquiv_ext_threefold {𝕜₂ M : Type*} [NormedField 𝕜₂]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [NormedAddCommGroup M] [NormedSpace 𝕜₂ M]
    {e₁ e₂ : HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) ≃ₛₗᵢ[σ₁₂] M}
    (h : ∀ (x : E) (y : F) (z : G),
      e₁ (tmul 𝕜 x (tmul 𝕜 y z)) = e₂ (tmul 𝕜 x (tmul 𝕜 y z))) : e₁ = e₂ := by
  have hc :
      e₁.toLinearIsometry.toContinuousLinearMap = e₂.toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold h
  ext w; exact DFunLike.congr_fun hc w
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Extensionality for semilinear isometric equivalences out of a left-associated fourfold
completed Hilbert tensor product `HilbertTensor 𝕜 (HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G) H`. -/
theorem isometryEquiv_ext_fourfold_left {𝕜₂ M : Type*} [NormedField 𝕜₂]
    {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [NormedAddCommGroup M] [NormedSpace 𝕜₂ M]
    {e₁ e₂ : HilbertTensor 𝕜 (HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G) H ≃ₛₗᵢ[σ₁₂] M}
    (h : ∀ (x : E) (y : F) (z : G) (w : H),
      e₁ (tmul 𝕜 (tmul 𝕜 (tmul 𝕜 x y) z) w) = e₂ (tmul 𝕜 (tmul 𝕜 (tmul 𝕜 x y) z) w)) :
    e₁ = e₂ := by
  have hc :
      e₁.toLinearIsometry.toContinuousLinearMap = e₂.toLinearIsometry.toContinuousLinearMap :=
    hom_ext fun u w ↦ DFunLike.congr_fun
      (hom_ext_threefold_left fun x y z ↦ h x y z w :
        e₁.toLinearIsometry.toContinuousLinearMap.comp (tmulLeft 𝕜 w) =
          e₂.toLinearIsometry.toContinuousLinearMap.comp (tmulLeft 𝕜 w)) u
  ext v; exact DFunLike.congr_fun hc v
end IteratedExt

/-! ### Completed tensor operators, adjoints, and `⋆`-algebra factor embeddings -/

section MapL
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Completed tensor product $S \mathbin{\widehat{\otimes}} T$ of bounded linear operators. -/
noncomputable def mapL (S : E →L[𝕜] F) (T : G →L[𝕜] H) :
    HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 F H := (TensorProduct.mapL S T).completion

/-- Definitional unfolding of `mapL S T` as `(TensorProduct.mapL S T).completion`. -/
theorem mapL_def (S : E →L[𝕜] F) (T : G →L[𝕜] H) :
    mapL S T = (TensorProduct.mapL S T).completion := by rfl

/-- On completed pure tensors, $(S \mathbin{\widehat{\otimes}} T)(x \mathbin{\widehat{\otimes}} z)
= S x \mathbin{\widehat{\otimes}} T z$. -/
@[simp, grind =] theorem mapL_tmul (S : E →L[𝕜] F) (T : G →L[𝕜] H) (x : E) (z : G) :
    mapL S T (tmul 𝕜 x z) = tmul 𝕜 (S x) (T z) := by
  rw [tmul_def, mapL_def, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ← tmul_def]

/-- Submultiplicative operator-norm bound $\|S \mathbin{\widehat{\otimes}} T\| \le \|S\|\,\|T\|$. -/
theorem norm_mapL_le (S : E →L[𝕜] F) (T : G →L[𝕜] H) : ‖mapL S T‖ ≤ ‖S‖ * ‖T‖ := by
  rw [mapL_def, ContinuousLinearMap.norm_completion]; exact TensorProduct.norm_mapL_le S T

/-- Completed tensor product with the zero operator on the left vanishes. -/
@[simp, grind =] theorem mapL_zero_left (T : G →L[𝕜] H) : mapL (0 : E →L[𝕜] F) T = 0 :=
  hom_ext fun x z ↦ by simp

/-- Completed tensor product with the zero operator on the right vanishes. -/
@[simp, grind =] theorem mapL_zero_right (S : E →L[𝕜] F) : mapL S (0 : G →L[𝕜] H) = 0 :=
  hom_ext fun x z ↦ by simp

/-- Additivity of `mapL` in its left operator argument. -/
theorem mapL_add_left (S₁ S₂ : E →L[𝕜] F) (T : G →L[𝕜] H) :
    mapL (S₁ + S₂) T = mapL S₁ T + mapL S₂ T := hom_ext fun x z ↦ by simp [add_tmul]

/-- Additivity of `mapL` in its right operator argument. -/
theorem mapL_add_right (S : E →L[𝕜] F) (T₁ T₂ : G →L[𝕜] H) :
    mapL S (T₁ + T₂) = mapL S T₁ + mapL S T₂ := hom_ext fun x z ↦ by simp [tmul_add]

/-- Scalar homogeneity of `mapL` in its left operator argument. -/
theorem mapL_smul_left (c : 𝕜) (S : E →L[𝕜] F) (T : G →L[𝕜] H) :
    mapL (c • S) T = c • mapL S T := hom_ext fun x z ↦ by simp

/-- Scalar homogeneity of `mapL` in its right operator argument. -/
theorem mapL_smul_right (c : 𝕜) (S : E →L[𝕜] F) (T : G →L[𝕜] H) :
    mapL S (c • T) = c • mapL S T := hom_ext fun x z ↦ by simp
end MapL

section MapLIdComp
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
/-- Completed tensor product of identity operators is the identity operator. -/
@[simp, grind =] theorem mapL_id_id : mapL (.id 𝕜 E) (.id 𝕜 F) = .id 𝕜 (HilbertTensor 𝕜 E F) :=
  hom_ext fun x y ↦ by simp

/-- Multiplicative-unit form of `mapL_id_id`: `mapL 1 1 = 1`. -/
theorem mapL_one_one : mapL (1 : E →L[𝕜] E) (1 : F →L[𝕜] F) = 1 := mapL_id_id

/-- Functoriality of `mapL` with respect to operator composition. -/
theorem mapL_comp {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃]
    (S₁ : E₂ →L[𝕜] E₃) (S₂ : E₁ →L[𝕜] E₂) (T₁ : F₂ →L[𝕜] F₃) (T₂ : F₁ →L[𝕜] F₂) :
    mapL (S₁ ∘L S₂) (T₁ ∘L T₂) = mapL S₁ T₁ ∘L mapL S₂ T₂ := hom_ext fun x y ↦ by simp

/-- Multiplicative form of `mapL_comp` for endomorphisms. -/
theorem mapL_mul (S₁ S₂ : E →L[𝕜] E) (T₁ T₂ : F →L[𝕜] F) :
    mapL (S₁ * S₂) (T₁ * T₂) = mapL S₁ T₁ * mapL S₂ T₂ := mapL_comp S₁ S₂ T₁ T₂
end MapLIdComp

private noncomputable def mkOpStarAlgHom {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (f : (X →L[𝕜] X) → (Y →L[𝕜] Y)) (h1 : f 1 = 1) (hm : ∀ a b, f (a ∘L b) = f a ∘L f b)
    (h0 : f 0 = 0) (ha : ∀ a b, f (a + b) = f a + f b) (hs : ∀ (c : 𝕜) a, f (c • a) = c • f a)
    (hst : ∀ a, (f a).adjoint = f a.adjoint) : (X →L[𝕜] X) →⋆ₐ[𝕜] (Y →L[𝕜] Y) where
  toFun := f
  map_one' := h1
  map_mul' := hm
  map_zero' := h0
  map_add' := ha
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hs, h1]
  map_star' a := (hst a).symm

section AdjointMapL
variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- Adjoint of `mapL S (.id 𝕜 G)` when `E` and `F` are complete (without assuming completeness of
`G`). -/
@[simp, grind =] theorem adjoint_mapL_id_right [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (S : E →L[𝕜] F) :
    (mapL S (.id 𝕜 G)).adjoint = mapL S.adjoint (.id 𝕜 G) := by
  refine hom_ext fun y w ↦ ext_inner_tmul_right fun x z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint of `mapL (.id 𝕜 E) T` when `G` and `H` are complete (without assuming completeness of
`E`). -/
@[simp, grind =] theorem adjoint_mapL_id_left [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : G →L[𝕜] H) :
    (mapL (.id 𝕜 E) T).adjoint = mapL (.id 𝕜 E) T.adjoint := by
  refine hom_ext fun x w ↦ ext_inner_tmul_right fun x' z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Hilbert-space adjoint compatibility $(S \mathbin{\widehat{\otimes}} T)^* =
S^* \mathbin{\widehat{\otimes}} T^*$ on complete Hilbert spaces. -/
@[simp, grind =] theorem adjoint_mapL [CompleteSpace E] [CompleteSpace G]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S : E →L[𝕜] F) (T : G →L[𝕜] H) : (mapL S T).adjoint = mapL S.adjoint T.adjoint := by
  refine hom_ext fun y w ↦ ext_inner_tmul_right fun x z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Involution (`star`) compatibility of `mapL` on complete Hilbert spaces. -/
@[simp, grind =] theorem star_mapL [CompleteSpace E] [CompleteSpace G]
    (S : E →L[𝕜] E) (T : G →L[𝕜] G) : star (mapL S T) = mapL (star S) (star T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_mapL]
section IncludeLeft
variable [CompleteSpace E]
variable (𝕜 E G) in
/-- Unital `⋆`-algebra homomorphism $S \mapsto S \mathbin{\widehat{\otimes}} \mathrm{id}_G$. -/
noncomputable def includeLeftStarAlgHom :
    (E →L[𝕜] E) →⋆ₐ[𝕜] (HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :=
  mkOpStarAlgHom (fun S ↦ mapL S (.id 𝕜 G)) mapL_id_id
    (fun S₁ S₂ ↦ by rw [← mapL_comp, ContinuousLinearMap.id_comp]) (mapL_zero_left _)
    (fun S₁ S₂ ↦ mapL_add_left S₁ S₂ _) (fun c S ↦ mapL_smul_left c S _) adjoint_mapL_id_right

/-- Evaluation of `includeLeftStarAlgHom 𝕜 E G` at `S` is `mapL S (.id 𝕜 G)`. -/
@[simp, grind =] theorem includeLeftStarAlgHom_apply (S : E →L[𝕜] E) :
    includeLeftStarAlgHom 𝕜 E G S = mapL S (.id 𝕜 G) := by rfl
end IncludeLeft
section IncludeRight
variable [CompleteSpace G]
variable (𝕜 E G) in
/-- Unital `⋆`-algebra homomorphism $T \mapsto \mathrm{id}_E \mathbin{\widehat{\otimes}} T$. -/
noncomputable def includeRightStarAlgHom :
    (G →L[𝕜] G) →⋆ₐ[𝕜] (HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :=
  mkOpStarAlgHom (fun T ↦ mapL (.id 𝕜 E) T) mapL_id_id
    (fun T₁ T₂ ↦ by rw [← mapL_comp, ContinuousLinearMap.id_comp]) (mapL_zero_right _)
    (fun T₁ T₂ ↦ mapL_add_right _ T₁ T₂) (fun c T ↦ mapL_smul_right c _ T) adjoint_mapL_id_left

/-- Evaluation of `includeRightStarAlgHom 𝕜 E G` at `T` is `mapL (.id 𝕜 E) T`. -/
@[simp, grind =] theorem includeRightStarAlgHom_apply (T : G →L[𝕜] G) :
    includeRightStarAlgHom 𝕜 E G T = mapL (.id 𝕜 E) T := by rfl
end IncludeRight
end AdjointMapL

/-! ### Isometric functoriality, braiding, scalar unitors, and Mac Lane coherence -/

section MonoidalIsometries
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Completed isometric tensor product $U \mathbin{\widehat{\otimes}}_{\mathrm{iso}} V$. -/
noncomputable def congrIsometry (U : E ≃ₗᵢ[𝕜] F) (V : G ≃ₗᵢ[𝕜] H) :
    HilbertTensor 𝕜 E G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F H := (TensorProduct.congrIsometry U V).completion

/-- Definitional unfolding of `congrIsometry U V` as
`(TensorProduct.congrIsometry U V).completion`. -/
theorem congrIsometry_def (U : E ≃ₗᵢ[𝕜] F) (V : G ≃ₗᵢ[𝕜] H) :
    congrIsometry U V = (TensorProduct.congrIsometry U V).completion := by rfl

/-- Action of `congrIsometry U V` on completed pure tensors. -/
@[simp, grind =] theorem congrIsometry_tmul (U : E ≃ₗᵢ[𝕜] F) (V : G ≃ₗᵢ[𝕜] H) (x : E) (z : G) :
    congrIsometry U V (tmul 𝕜 x z) = tmul 𝕜 (U x) (V z) := by
  rw [congrIsometry_def, tmul_def, tmul_def, LinearIsometryEquiv.completion_apply_coe]; rfl

/-- The inverse of `congrIsometry U V` is `congrIsometry U.symm V.symm`. -/
@[simp, grind =] theorem congrIsometry_symm (U : E ≃ₗᵢ[𝕜] F) (V : G ≃ₗᵢ[𝕜] H) :
    (congrIsometry U V).symm = congrIsometry U.symm V.symm := by
  rw [congrIsometry_def, LinearIsometryEquiv.completion_symm, TensorProduct.congrIsometry_symm,
    ← congrIsometry_def]

/-- As a continuous linear map, `congrIsometry U V` agrees with `mapL U V`. -/
theorem toContinuousLinearMap_congrIsometry (U : E ≃ₗᵢ[𝕜] F) (V : G ≃ₗᵢ[𝕜] H) :
    (congrIsometry U V : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 F H) =
      mapL (U : E →L[𝕜] F) (V : G →L[𝕜] H) := hom_ext fun x z ↦ by simp

/-- Completed isometric tensor product of identity equivalences is the identity equivalence. -/
@[simp, grind =] theorem congrIsometry_refl_refl :
    congrIsometry (.refl 𝕜 E) (.refl 𝕜 G) = .refl 𝕜 (HilbertTensor 𝕜 E G) :=
  isometryEquiv_ext fun x z ↦ by simp

/-- Functoriality of `congrIsometry` with respect to composition of isometric equivalences. -/
theorem congrIsometry_trans {E₁ E₂ E₃ G₁ G₂ G₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    [NormedAddCommGroup G₃] [InnerProductSpace 𝕜 G₃]
    (U₁ : E₁ ≃ₗᵢ[𝕜] E₂) (U₂ : E₂ ≃ₗᵢ[𝕜] E₃) (V₁ : G₁ ≃ₗᵢ[𝕜] G₂) (V₂ : G₂ ≃ₗᵢ[𝕜] G₃) :
    (congrIsometry U₁ V₁).trans (congrIsometry U₂ V₂) =
      congrIsometry (U₁.trans U₂) (V₁.trans V₂) := isometryEquiv_ext fun x z ↦ by simp

variable (𝕜 E F) in
/-- Completed tensor flip $\Sigma_{E, F}$ exchanging pure-tensor factors. -/
noncomputable def commIsometry : HilbertTensor 𝕜 E F ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F E :=
  (TensorProduct.commIsometry 𝕜 E F).completion

/-- Definitional unfolding of `commIsometry 𝕜 E F` as
`(TensorProduct.commIsometry 𝕜 E F).completion`. -/
theorem commIsometry_def :
    commIsometry 𝕜 E F = (TensorProduct.commIsometry 𝕜 E F).completion := by rfl

/-- Action of `commIsometry` on completed pure tensors: `tmul 𝕜 x y ↦ tmul 𝕜 y x`. -/
@[simp, grind =] theorem commIsometry_tmul (x : E) (y : F) :
    commIsometry 𝕜 E F (tmul 𝕜 x y) = tmul 𝕜 y x := by
  rw [commIsometry_def, tmul_def, tmul_def, LinearIsometryEquiv.completion_apply_coe]; rfl

/-- The inverse of `commIsometry 𝕜 E F` is `commIsometry 𝕜 F E`. -/
@[simp, grind =] theorem commIsometry_symm : (commIsometry 𝕜 E F).symm = commIsometry 𝕜 F E := by
  rw [commIsometry_def, LinearIsometryEquiv.completion_symm, TensorProduct.commIsometry_symm,
    ← commIsometry_def]

/-- Involutivity $\Sigma_{F, E} \circ \Sigma_{E, F} = \mathrm{id}$ of the completed tensor flip. -/
@[simp, grind =] theorem commIsometry_trans_commIsometry :
    (commIsometry 𝕜 E F).trans (commIsometry 𝕜 F E) = .refl 𝕜 (HilbertTensor 𝕜 E F) :=
  isometryEquiv_ext fun x y ↦ by simp

/-- Pointwise involutivity of `commIsometry`. -/
@[simp, grind =] theorem commIsometry_commIsometry (u : HilbertTensor 𝕜 E F) :
    commIsometry 𝕜 F E (commIsometry 𝕜 E F u) = u :=
  DFunLike.congr_fun commIsometry_trans_commIsometry u

/-- Naturality $\Sigma_{F, H} \circ (S \mathbin{\widehat{\otimes}} T) =
(T \mathbin{\widehat{\otimes}} S) \circ \Sigma_{E, G}$ of the completed tensor flip. -/
theorem commIsometry_comp_mapL (S : E →L[𝕜] F) (T : G →L[𝕜] H) :
    (commIsometry 𝕜 F H : HilbertTensor 𝕜 F H →L[𝕜] HilbertTensor 𝕜 H F) ∘L mapL S T =
      mapL T S ∘L (commIsometry 𝕜 E G : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 G E) :=
  hom_ext fun x z ↦ by simp

/-- The Hilbert-space adjoint of `commIsometry 𝕜 E F` is `commIsometry 𝕜 F E`. -/
@[grind =] theorem adjoint_commIsometry :
    (commIsometry 𝕜 E F : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 F E).adjoint =
      (commIsometry 𝕜 F E : HilbertTensor 𝕜 F E →L[𝕜] HilbertTensor 𝕜 E F) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, commIsometry_symm]
end MonoidalIsometries

section ScalarUnitors
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (𝕜 E) in
/-- Unconditional completed left scalar unitor onto $\widehat{E}$. -/
noncomputable def lidCompletionIsometry : HilbertTensor 𝕜 𝕜 E ≃ₗᵢ[𝕜] Completion E :=
  (TensorProduct.lidIsometry 𝕜 E).completion

/-- Definitional unfolding of `lidCompletionIsometry 𝕜 E` as
`(TensorProduct.lidIsometry 𝕜 E).completion`. -/
theorem lidCompletionIsometry_def :
    lidCompletionIsometry 𝕜 E = (TensorProduct.lidIsometry 𝕜 E).completion := by rfl

/-- Action of `lidCompletionIsometry` on completed pure tensors:
`tmul 𝕜 c x ↦ c • (x : Completion E)`. -/
@[simp, grind =] theorem lidCompletionIsometry_tmul (c : 𝕜) (x : E) :
    lidCompletionIsometry 𝕜 E (tmul 𝕜 c x) = c • (x : Completion E) := by
  rw [lidCompletionIsometry_def, tmul_def, LinearIsometryEquiv.completion_apply_coe,
    TensorProduct.lidIsometry_apply, TensorProduct.lid_tmul, Completion.coe_smul]

variable (𝕜 E) in
/-- Unconditional completed right scalar unitor onto $\widehat{E}$. -/
noncomputable def ridCompletionIsometry : HilbertTensor 𝕜 E 𝕜 ≃ₗᵢ[𝕜] Completion E :=
  (TensorProduct.ridIsometry 𝕜 E).completion

/-- Definitional unfolding of `ridCompletionIsometry 𝕜 E` as
`(TensorProduct.ridIsometry 𝕜 E).completion`. -/
theorem ridCompletionIsometry_def :
    ridCompletionIsometry 𝕜 E = (TensorProduct.ridIsometry 𝕜 E).completion := by rfl

/-- Action of `ridCompletionIsometry` on completed pure tensors:
`tmul 𝕜 x c ↦ c • (x : Completion E)`. -/
@[simp, grind =] theorem ridCompletionIsometry_tmul (x : E) (c : 𝕜) :
    ridCompletionIsometry 𝕜 E (tmul 𝕜 x c) = c • (x : Completion E) := by
  rw [ridCompletionIsometry_def, tmul_def, LinearIsometryEquiv.completion_apply_coe,
    TensorProduct.ridIsometry_apply, TensorProduct.rid_tmul, Completion.coe_smul]

section CompleteUnitor
variable [CompleteSpace E]
variable (𝕜 E) in
/-- Completed left scalar unitor $\lambda_E(c \mathbin{\widehat{\otimes}} x) = c x$ on a complete
Hilbert space $E$. -/
noncomputable def lidIsometry : HilbertTensor 𝕜 𝕜 E ≃ₗᵢ[𝕜] E :=
  (TensorProduct.lidIsometry 𝕜 E).toLinearEquiv.extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe denseRange_id fun t ↦ by simp

/-- Action of `lidIsometry` on completed pure tensors: `tmul 𝕜 c x ↦ c • x`. -/
@[simp, grind =] theorem lidIsometry_tmul (c : 𝕜) (x : E) : lidIsometry 𝕜 E (tmul 𝕜 c x) = c • x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (c ⊗ₜ[𝕜] x)

/-- Evaluation of `(lidIsometry 𝕜 E).symm` at `x` is `tmul 𝕜 1 x`. -/
@[simp, grind =] theorem lidIsometry_symm_apply (x : E) : (lidIsometry 𝕜 E).symm x = tmul 𝕜 1 x :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ x

variable (𝕜 E) in
/-- Completed right scalar unitor $\rho_E(x \mathbin{\widehat{\otimes}} c) = c x$ on a complete
Hilbert space $E$. -/
noncomputable def ridIsometry : HilbertTensor 𝕜 E 𝕜 ≃ₗᵢ[𝕜] E :=
  (TensorProduct.ridIsometry 𝕜 E).toLinearEquiv.extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe denseRange_id fun t ↦ by simp

/-- Action of `ridIsometry` on completed pure tensors: `tmul 𝕜 x c ↦ c • x`. -/
@[simp, grind =] theorem ridIsometry_tmul (x : E) (c : 𝕜) : ridIsometry 𝕜 E (tmul 𝕜 x c) = c • x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (x ⊗ₜ[𝕜] c)

/-- Evaluation of `(ridIsometry 𝕜 E).symm` at `x` is `tmul 𝕜 x 1`. -/
@[simp, grind =] theorem ridIsometry_symm_apply (x : E) : (ridIsometry 𝕜 E).symm x = tmul 𝕜 x 1 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ x

/-- Braiding compatibility between the left and right scalar unitors:
`commIsometry 𝕜 E 𝕜` followed by `lidIsometry 𝕜 E` equals `ridIsometry 𝕜 E`. -/
@[simp, grind =] theorem commIsometry_trans_lidIsometry :
    (commIsometry 𝕜 E 𝕜).trans (lidIsometry 𝕜 E) = ridIsometry 𝕜 E :=
  isometryEquiv_ext fun x c ↦ by simp

/-- Braiding compatibility between the right and left scalar unitors:
`commIsometry 𝕜 𝕜 E` followed by `ridIsometry 𝕜 E` equals `lidIsometry 𝕜 E`. -/
@[simp, grind =] theorem commIsometry_trans_ridIsometry :
    (commIsometry 𝕜 𝕜 E).trans (ridIsometry 𝕜 E) = lidIsometry 𝕜 E :=
  isometryEquiv_ext fun c x ↦ by simp
end CompleteUnitor
/-- A linear isometric equivalence $\mathbb{K} \mathbin{\widehat{\otimes}}_{\mathbb{K}} E
\simeq_{\ell^2} E$ exists if and only if $E$ is complete. -/
theorem nonempty_lidEquiv_iff_completeSpace :
    Nonempty (HilbertTensor 𝕜 𝕜 E ≃ₗᵢ[𝕜] E) ↔ CompleteSpace E :=
  ⟨fun ⟨e⟩ ↦ e.toIsometryEquiv.completeSpace_iff.mp inferInstance, fun _ ↦ ⟨lidIsometry 𝕜 E⟩⟩

/-- A linear isometric equivalence $E \mathbin{\widehat{\otimes}}_{\mathbb{K}} \mathbb{K}
\simeq_{\ell^2} E$ exists if and only if $E$ is complete. -/
theorem nonempty_ridEquiv_iff_completeSpace :
    Nonempty (HilbertTensor 𝕜 E 𝕜 ≃ₗᵢ[𝕜] E) ↔ CompleteSpace E :=
  ⟨fun ⟨e⟩ ↦ e.toIsometryEquiv.completeSpace_iff.mp inferInstance, fun _ ↦ ⟨ridIsometry 𝕜 E⟩⟩
end ScalarUnitors

section Associator
variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- If `f` and `g` are linear isometries with dense ranges, then composing
`TensorProduct.mapIsometry f g` with the completion embedding has dense range in
`HilbertTensor 𝕜 X₂ Y₂`. -/
theorem denseRange_mapIsometry {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace 𝕜 X₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace 𝕜 Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace 𝕜 Y₂]
    {f : X₁ →ₗᵢ[𝕜] X₂} {g : Y₁ →ₗᵢ[𝕜] Y₂} (hf : DenseRange f) (hg : DenseRange g) :
    DenseRange (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry f g) :
      X₁ ⊗[𝕜] Y₁ →ₗᵢ[𝕜] HilbertTensor 𝕜 X₂ Y₂) := by
  let L := (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry f g)).toLinearMap
  have htop : (LinearMap.range L).topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro w _
    refine Completion.induction_on w (Submodule.isClosed_topologicalClosure _) fun t ↦ ?_
    refine TensorProduct.inductionOn t (fun u v ↦ ?_) fun a b ha hb ↦ by
      rw [Completion.coe_add]; exact (LinearMap.range L).topologicalClosure.add_mem ha hb
    refine hf.induction_on u ((Submodule.isClosed_topologicalClosure _).preimage
      (tmulLeft 𝕜 v).continuous) fun x ↦ ?_
    refine hg.induction_on v ((Submodule.isClosed_topologicalClosure _).preimage
      (tmulRight 𝕜 (f x)).continuous) fun y ↦ ?_
    exact Submodule.le_topologicalClosure _ ⟨x ⊗ₜ[𝕜] y, rfl⟩
  have hr : Set.range (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry f g)) =
      (LinearMap.range L : Set (HilbertTensor 𝕜 X₂ Y₂)) := rfl
  rw [denseRange_iff_closure_range, hr, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

variable (𝕜 E F G) in
/-- Completed associator $\alpha_{E, F, G}$ for arbitrary inner product spaces without
finite-dimensionality or completeness hypotheses. -/
noncomputable def assocIsometry :
    HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) :=
  (TensorProduct.assocIsometry 𝕜 E F G).toLinearEquiv.extendOfIsometry
    (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry Completion.toComplₗᵢ .id)).toLinearMap
    (Completion.toComplₗᵢ.comp (TensorProduct.mapIsometry .id Completion.toComplₗᵢ)).toLinearMap
    (denseRange_mapIsometry Completion.denseRange_coe denseRange_id)
    (denseRange_mapIsometry denseRange_id Completion.denseRange_coe) fun t ↦ by
      simpa using (Completion.toComplₗᵢ.comp
        (TensorProduct.mapIsometry (.id : E →ₗᵢ[𝕜] E) Completion.toComplₗᵢ)).norm_map
        (TensorProduct.assocIsometry 𝕜 E F G t) |>.trans <|
        (TensorProduct.assocIsometry 𝕜 E F G).norm_map t |>.trans <|
        ((Completion.toComplₗᵢ.comp
          (TensorProduct.mapIsometry Completion.toComplₗᵢ (.id : G →ₗᵢ[𝕜] G))).norm_map t).symm

/-- Action of `assocIsometry` on left-associated completed pure tensors. -/
@[simp, grind =] theorem assocIsometry_tmul (x : E) (y : F) (z : G) :
    assocIsometry 𝕜 E F G (tmul 𝕜 (tmul 𝕜 x y) z) = tmul 𝕜 x (tmul 𝕜 y z) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)

/-- Action of `(assocIsometry 𝕜 E F G).symm` on right-associated completed pure tensors. -/
@[simp, grind =] theorem assocIsometry_symm_tmul (x : E) (y : F) (z : G) :
    (assocIsometry 𝕜 E F G).symm (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 (tmul 𝕜 x y) z :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))

/-- Naturality of the completed associator with respect to bounded tensor operators. -/
theorem assocIsometry_comp_mapL {E₁ E₂ F₁ F₂ G₁ G₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    (S₁ : E₁ →L[𝕜] E₂) (S₂ : F₁ →L[𝕜] F₂) (S₃ : G₁ →L[𝕜] G₂) :
    (assocIsometry 𝕜 E₂ F₂ G₂ :
      HilbertTensor 𝕜 (HilbertTensor 𝕜 E₂ F₂) G₂ →L[𝕜]
        HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F₂ G₂)) ∘L mapL (mapL S₁ S₂) S₃ =
      mapL S₁ (mapL S₂ S₃) ∘L
        (assocIsometry 𝕜 E₁ F₁ G₁ :
          HilbertTensor 𝕜 (HilbertTensor 𝕜 E₁ F₁) G₁ →L[𝕜]
            HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F₁ G₁)) :=
  hom_ext_threefold_left fun x y z ↦ by simp

/-- The Hilbert-space adjoint of `assocIsometry 𝕜 E F G` is its inverse
`(assocIsometry 𝕜 E F G).symm`. -/
@[grind =] theorem adjoint_assocIsometry :
    (assocIsometry 𝕜 E F G :
      HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G →L[𝕜]
        HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)).adjoint =
      ((assocIsometry 𝕜 E F G).symm :
        HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜]
          HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G) := LinearIsometryEquiv.adjoint_eq_symm _
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Mac Lane's pentagon identity for the completed associator on
`HilbertTensor 𝕜 (HilbertTensor 𝕜 (HilbertTensor 𝕜 E F) G) H`. -/
theorem assocIsometry_pentagon :
    (congrIsometry (assocIsometry 𝕜 E F G) (.refl 𝕜 H)).trans
        ((assocIsometry 𝕜 E (HilbertTensor 𝕜 F G) H).trans
          (congrIsometry (.refl 𝕜 E) (assocIsometry 𝕜 F G H))) =
      (assocIsometry 𝕜 (HilbertTensor 𝕜 E F) G H).trans
        (assocIsometry 𝕜 E F (HilbertTensor 𝕜 G H)) :=
  isometryEquiv_ext_fourfold_left fun x y z w ↦ by simp
end Associator

end HilbertTensor
