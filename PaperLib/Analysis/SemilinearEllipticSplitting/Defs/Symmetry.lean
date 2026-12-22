module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Dirichlet Sobolev Symmetries: Extension, Translations, and Dilations

Algebraic bridges, value-map injectivity, zero-extension indicator formulas, spatial translations,
spatial dilations, and $L^2$-norm-preserving fiber dilations on homogeneous Dirichlet Sobolev
spaces $H_0^1(\Omega) = W_0^{1,2}(\Omega)$ and whole-space
$H^1(\mathbb{R}^N) = W_0^{1,2}(\mathbb{R}^N)$.

## Main declarations

* `TauCeti.W1p.inner_gradient_eq_setIntegral`, `TauCeti.W1p0.ext_value`,
  `TauCeti.W1p0.norm_sq_eq`: weak-gradient $L^2$ set-integral pairing, value-map extensionality,
  and the $H_0^1(\Omega)$ graph-norm identity.
* `TauCeti.W1p0.translateUniv`: whole-space spatial translation linear isometry
  $T_y : H^1(\mathbb{R}^N) \simeq_{\ell i} H^1(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(x - y)$,
  with a.e. value/gradient formulas, group action laws, and $L^2$/$L^p$ invariances.
* `TauCeti.W1p0.dilateUniv`: whole-space spatial dilation continuous linear isomorphism
  $D_t : H^1(\mathbb{R}^N) \simeq_L H^1(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(t x)$ ($t > 0$),
  with a.e. value/gradient formulas, multiplicative group laws, and Jacobian scaling identities.
* `TauCeti.W1p0.fiberDilateUniv`: $L^2$-norm-preserving fiber dilation
  $u_t = t^{N/2} D_t u \in H^1(\mathbb{R}^N)$ ($t > 0$) with exact value and gradient norm laws.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Homogeneous Dirichlet Sobolev spaces, zero extension, translations, and dilations -/

section Symmetries

section AlgebraicBridges

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- The `L²` pairing of the weak gradients of two Sobolev functions, as a set integral over `Ω`. -/
theorem W1p.inner_gradient_eq_setIntegral (u v : W1p mu Omega 2) :
    ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
      ∫ x in Omega, ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu := by
  rw [MeasureTheory.L2.inner_def]

end AlgebraicBridges

section BridgesAndExtension

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Two elements of `W^{1,p}_0(Ω)` are equal whenever their `L^p(Ω)` value components agree. -/
theorem W1p0.ext_value {u v : W1p0 mu Omega p}
    (h : W1p.value (u : W1p mu Omega p) = W1p.value (v : W1p mu Omega p)) : u = v :=
  Subtype.ext (W1p.ext_value h)

/-- Graph-norm identity
$\|u\|_{W_0^{1,2}(\Omega)}^2 = \|u\|_{L^2(\Omega)}^2 + \|\nabla u\|_{L^2(\Omega)}^2$. -/
theorem W1p0.norm_sq_eq (u : W1p0 mu Omega 2) :
    ‖u‖ ^ 2 = ‖W1p.value (u : W1p mu Omega 2)‖ ^ 2 + ‖W1p.gradient (u : W1p mu Omega 2)‖ ^ 2 := by
  rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]

end BridgesAndExtension

private def subRightAIE {N : ℕ} (y : ℝ^[N]) : ℝ^[N] ≃ᵃⁱ[ℝ] ℝ^[N] :=
  AffineIsometryEquiv.vaddConst ℝ (-y)

private lemma subRightAIE_symm {N : ℕ} (y : ℝ^[N]) : (subRightAIE y).symm = subRightAIE (-y) := by
  ext x; simp [subRightAIE, vadd_eq_add]

private lemma subRightAIE_apply {N : ℕ} (y x : ℝ^[N]) : subRightAIE y x = x - y := by
  simp [subRightAIE, vadd_eq_add, sub_eq_add_neg]

private lemma preimage_subRightAIE {N : ℕ} (y : ℝ^[N]) :
    (⊤Ω[N] : Set ℝ^[N]) = subRightAIE y ⁻¹' (⊤Ω[N] : Set ℝ^[N]) := rfl

private def translateUnivCLM {N : ℕ} (y : ℝ^[N]) : H₀¹(⊤Ω[N]) →L[ℝ] H₀¹(⊤Ω[N]) :=
  (W1p.compAffineIsometryEquivL (subRightAIE y) (preimage_subRightAIE y)).restrict
    (fun _ hu ↦
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule (subRightAIE y) (preimage_subRightAIE y) hu)

private lemma coe_translateUnivCLM {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    (translateUnivCLM y u : H¹(⊤Ω[N])) =
      W1p.compAffineIsometryEquivL (subRightAIE y) (preimage_subRightAIE y) (u : H¹(⊤Ω[N])) := rfl

private lemma norm_translateUnivCLM_le {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ‖translateUnivCLM y u‖ ≤ ‖u‖ :=
  W1p.norm_compAffineIsometryEquivL_le (subRightAIE y) (preimage_subRightAIE y) (u : H¹(⊤Ω[N]))

private lemma translateUnivCLM_comp_neg {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    translateUnivCLM (-y) (translateUnivCLM y u) = u := by
  refine Subtype.ext ?_
  rw [coe_translateUnivCLM, coe_translateUnivCLM, ← subRightAIE_symm y]
  exact W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL (subRightAIE y)
    (preimage_subRightAIE y) (by ext; simp) (u : H¹(⊤Ω[N]))

/-- **Whole-space spatial translation linear isometry** $T_y : H^1(\mathbb{R}^N) \simeq_{\ell i}
H^1(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(x - y)$. -/
def W1p0.translateUniv {N : ℕ} (y : ℝ^[N]) : H₀¹(⊤Ω[N]) ≃ₗᵢ[ℝ] H₀¹(⊤Ω[N]) :=
  LinearIsometryEquiv.ofBounds
    (LinearEquiv.ofLinearMap (translateUnivCLM y).toLinearMap (translateUnivCLM (-y)).toLinearMap
      (LinearMap.ext fun u ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          neg_neg] using translateUnivCLM_comp_neg (-y) u)
      (LinearMap.ext fun u ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] using
          translateUnivCLM_comp_neg y u))
    (norm_translateUnivCLM_le y)
    (norm_translateUnivCLM_le (-y))

/-- Definitional equality for `TauCeti.W1p0.translateUniv` as composition with the affine
isometry $x \mapsto x - y$. -/
theorem W1p0.translateUniv_def {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N]))
    (hUV : (⊤Ω[N] : Set ℝ^[N]) =
      AffineIsometryEquiv.vaddConst ℝ (-y) ⁻¹' (⊤Ω[N] : Set ℝ^[N])) :
    (W1p0.translateUniv y u : H¹(⊤Ω[N])) =
      W1p.compAffineIsometryEquivL (AffineIsometryEquiv.vaddConst ℝ (-y)) hUV
        (u : H¹(⊤Ω[N])) := by rfl

/-- Almost-everywhere value formula $(T_y u)(x) = u(x - y)$ on $\mathbb{R}^N$. -/
theorem W1p0.value_translateUniv_ae {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    (W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (u : H¹(⊤Ω[N])) (x - y) := by
  change (W1p.value (translateUnivCLM y u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] _
  rw [coe_translateUnivCLM]
  have h := W1p.value_compAffineIsometryEquivL_ae (subRightAIE y) (preimage_subRightAIE y)
    (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, subRightAIE_apply]

private lemma linearIsometryEquiv_symm_subRightAIE {N : ℕ} (y v : ℝ^[N]) :
    (subRightAIE y).linearIsometryEquiv.symm v = v := by
  change (LinearIsometryEquiv.refl ℝ ℝ^[N]).symm v = v; rfl

/-- Almost-everywhere weak-gradient formula $\nabla(T_y u)(x) = \nabla u(x - y)$. -/
theorem W1p0.gradient_translateUniv_ae {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    (W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ W1p.gradient (u : H¹(⊤Ω[N])) (x - y) := by
  change (W1p.gradient (translateUnivCLM y u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] _
  rw [coe_translateUnivCLM]
  have h := W1p.gradient_compAffineIsometryEquivL_ae (subRightAIE y) (preimage_subRightAIE y)
    (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, linearIsometryEquiv_symm_subRightAIE, subRightAIE_apply]

/-- Spatial translation by $0 \in \mathbb{R}^N$ is the identity isometry on $H^1(\mathbb{R}^N)$. -/
@[simp] theorem W1p0.translateUniv_zero {N : ℕ} :
    W1p0.translateUniv (0 : ℝ^[N]) = LinearIsometryEquiv.refl ℝ H₀¹(⊤Ω[N]) := by
  refine LinearIsometryEquiv.ext fun u ↦ W1p0.ext_value (p := 2) (Lp.ext ?_)
  simp only [Opens.coe_top, Measure.restrict_univ, LinearIsometryEquiv.coe_refl, id_eq]
  filter_upwards [W1p0.value_translateUniv_ae 0 u] with x hx
  rw [hx, sub_zero]

/-- Translation group action law $T_{y_1}(T_{y_2} u) = T_{y_1 + y_2} u$ on $H^1(\mathbb{R}^N)$. -/
theorem W1p0.translateUniv_translateUniv {N : ℕ} (y₁ y₂ : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    W1p0.translateUniv y₁ (W1p0.translateUniv y₂ u) = W1p0.translateUniv (y₁ + y₂) u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_translateUniv_ae y₁ (W1p0.translateUniv y₂ u)
  have h2 := (measurePreserving_sub_right volume y₁).quasiMeasurePreserving.ae_eq_comp
    (W1p0.value_translateUniv_ae y₂ u)
  have h12 := W1p0.value_translateUniv_ae (y₁ + y₂) u
  simp only [Opens.coe_top, Measure.restrict_univ]
  exact h1.trans <| (h2.trans (Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; rw [sub_sub])).trans h12.symm

/-- The inverse of spatial translation $T_y$ on $H^1(\mathbb{R}^N)$ is $T_{-y}$. -/
@[simp] theorem W1p0.translateUniv_symm {N : ℕ} (y : ℝ^[N]) :
    (W1p0.translateUniv y).symm = W1p0.translateUniv (-y) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma norm_l2_eq_of_ae_sub {N : ℕ} {F : Type*} [NormedAddCommGroup F] (y : ℝ^[N])
    (f g : Lp F 2 (volume.restrict ⊤Ω[N]))
    (hae : (f : ℝ^[N] → F) =ᵐ[volume] fun x ↦ g (x - y)) : ‖f‖ = ‖g‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g]
  simp only [Opens.coe_top, Measure.restrict_univ]
  rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ ‖g x‖ ^ 2)

/-- Translation invariance of the $L^2(\mathbb{R}^N)$ value norm. -/
theorem W1p0.norm_value_translateUniv {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N]))‖ = ‖W1p.value (u : H¹(⊤Ω[N]))‖ :=
  norm_l2_eq_of_ae_sub y (W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])))
    (W1p.value (u : H¹(⊤Ω[N]))) (W1p0.value_translateUniv_ae y u)

/-- Translation invariance of the $L^2(\mathbb{R}^N)$ weak-gradient norm. -/
theorem W1p0.norm_gradient_translateUniv {N : ℕ} (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[N]))‖ = ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ :=
  norm_l2_eq_of_ae_sub y (W1p.gradient (W1p0.translateUniv y u : H¹(⊤Ω[N])))
    (W1p.gradient (u : H¹(⊤Ω[N]))) (W1p0.gradient_translateUniv_ae y u)

/-- Translation invariance of $\int_{\mathbb{R}^N} |u(x)|^p \, dx$ for all $p \in \mathbb{R}$. -/
theorem W1p0.integral_abs_rpow_translateUniv {N : ℕ} (y : ℝ^[N]) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    (∫ x, |W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) x| ^ p) =
      ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [integral_congr_ae
    ((W1p0.value_translateUniv_ae y u).mono fun x hx ↦ congrArg (fun v : ℝ ↦ |v| ^ p) hx)]
  exact (measurePreserving_sub_right volume y).integral_comp
    (Homeomorph.subRight y).measurableEmbedding (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p)

private lemma two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

private lemma diffOn_smul_univ {N : ℕ} (t : ℝ) :
    DifferentiableOn ℝ (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N] :=
  (differentiable_id.const_smul t).differentiableOn

private lemma injOn_smul_univ {N : ℕ} {t : ℝ} (ht : 0 < t) :
    InjOn (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N] := fun _ _ _ _ h ↦ smul_right_injective _ ht.ne' h

private lemma mapsTo_smul_univ {N : ℕ} (t : ℝ) :
    MapsTo (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N] ⊤Ω[N] := fun _ _ ↦ trivial

private lemma fderiv_smul_univ {N : ℕ} (t : ℝ) (x : ℝ^[N]) :
    fderiv ℝ (fun y : ℝ^[N] ↦ t • y) x = t • ContinuousLinearMap.id ℝ ℝ^[N] := by
  have h := fderiv_const_smul (𝕜 := ℝ) (R := ℝ)
    (f := fun y : ℝ^[N] ↦ y) (x := x) differentiableAt_id t
  rwa [fderiv_fun_id] at h

private lemma norm_fderiv_smul_le {N : ℕ} {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ (⊤Ω[N] : Set ℝ^[N]), ‖fderiv ℝ (fun y : ℝ^[N] ↦ t • y) x‖ ≤ t := by
  intro x _; rw [fderiv_smul_univ, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_right ht.le ContinuousLinearMap.norm_id_le

private lemma det_fderiv_smul_ge {N : ℕ} {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ (⊤Ω[N] : Set ℝ^[N]), t ^ N ≤ |(fderiv ℝ (fun y : ℝ^[N] ↦ t • y) x).det| := by
  intro x _; rw [fderiv_smul_univ, ContinuousLinearMap.det]
  change t ^ N ≤ |(t • LinearMap.id : ℝ^[N] →ₗ[ℝ] ℝ^[N]).det|
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos ht N)]

private def dilateUnivCLM {N : ℕ} (t : ℝ) (ht : 0 < t) : H₀¹(⊤Ω[N]) →L[ℝ] H₀¹(⊤Ω[N]) :=
  (W1p.compL (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t)
    (injOn_smul_univ ht) (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N)
    (det_fderiv_smul_ge ht)).restrict
    (fun _ hu ↦ W1p.compL_mem_w1p0Submodule_of_leftInvOn
      (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t) (injOn_smul_univ ht)
      (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N) (det_fderiv_smul_ge ht)
      (continuous_id.const_smul t⁻¹).continuousOn
      (mapsTo_smul_univ t⁻¹) (fun x _ ↦ inv_smul_smul₀ ht.ne' x) hu)

private lemma coe_dilateUnivCLM {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (dilateUnivCLM (N := N) t ht u : H¹(⊤Ω[N])) =
      W1p.compL (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t) (injOn_smul_univ ht)
        (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N) (det_fderiv_smul_ge ht)
        (u : H¹(⊤Ω[N])) := rfl

private lemma dilateUnivCLM_comp_inv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    dilateUnivCLM (N := N) t⁻¹ (inv_pos.mpr ht) (dilateUnivCLM (N := N) t ht u) = u :=
  Subtype.ext <| W1p.compL_compL_of_leftInvOn (fun x : ℝ^[N] ↦ t⁻¹ • x) two_ne_top
    (diffOn_smul_univ t⁻¹) (injOn_smul_univ (inv_pos.mpr ht)) (mapsTo_smul_univ t⁻¹)
    (norm_fderiv_smul_le (inv_pos.mpr ht)) (pow_pos (inv_pos.mpr ht) N)
    (det_fderiv_smul_ge (inv_pos.mpr ht)) (diffOn_smul_univ t)
    (injOn_smul_univ ht) (mapsTo_smul_univ t)
    (norm_fderiv_smul_le ht) (pow_pos ht N)
    (det_fderiv_smul_ge ht) (fun x _ ↦ smul_inv_smul₀ ht.ne' x) (u : H¹(⊤Ω[N]))

/-- **Whole-space spatial dilation continuous linear isomorphism**
$D_t : H^1(\mathbb{R}^N) \simeq_L H^1(\mathbb{R}^N)$ sending $u$ to $x \mapsto u(t x)$ ($t > 0$). -/
def W1p0.dilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) : H₀¹(⊤Ω[N]) ≃L[ℝ] H₀¹(⊤Ω[N]) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (dilateUnivCLM (N := N) t ht) (dilateUnivCLM (N := N) t⁻¹ (inv_pos.mpr ht))
    (ContinuousLinearMap.ext fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inv_inv] using
        dilateUnivCLM_comp_inv t⁻¹ (inv_pos.mpr ht) u)
    (ContinuousLinearMap.ext fun u ↦ dilateUnivCLM_comp_inv t ht u)

/-- Definitional equality for `TauCeti.W1p0.dilateUniv` as composition with the homothety
$x \mapsto t x$ ($t > 0$). -/
theorem W1p0.dilateUniv_def {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N]))
    (hpt : (2 : ℝ≥0∞) ≠ ⊤) (hdiff : DifferentiableOn ℝ (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N])
    (hinj : InjOn (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N])
    (hmaps : MapsTo (fun x : ℝ^[N] ↦ t • x) ⊤Ω[N] ⊤Ω[N])
    (hL : ∀ x ∈ (⊤Ω[N] : Set ℝ^[N]), ‖fderiv ℝ (fun y : ℝ^[N] ↦ t • y) x‖ ≤ t)
    (hc : ∀ x ∈ (⊤Ω[N] : Set ℝ^[N]), t ^ N ≤ |(fderiv ℝ (fun y : ℝ^[N] ↦ t • y) x).det|) :
    (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N])) =
      W1p.compL (fun x : ℝ^[N] ↦ t • x) hpt hdiff hinj hmaps hL (pow_pos ht N) hc
        (u : H¹(⊤Ω[N])) :=
  W1p.ext_value <| Lp.ext <|
    (W1p.value_compL_ae (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t)
      (injOn_smul_univ ht) (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N)
      (det_fderiv_smul_ge ht) (u : H¹(⊤Ω[N]))).trans
      (W1p.value_compL_ae (fun x : ℝ^[N] ↦ t • x) hpt hdiff hinj hmaps hL (pow_pos ht N) hc
        (u : H¹(⊤Ω[N]))).symm

/-- Almost-everywhere value formula $(D_t u)(x) = u(t x)$ on $\mathbb{R}^N$. -/
theorem W1p0.value_dilateUniv_ae {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.value (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (u : H¹(⊤Ω[N])) (t • x) := by
  change (W1p.value (dilateUnivCLM (N := N) t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] _
  rw [coe_dilateUnivCLM]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    W1p.value_compL_ae (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t) (injOn_smul_univ ht)
      (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N) (det_fderiv_smul_ge ht)
      (u : H¹(⊤Ω[N]))

/-- Almost-everywhere weak-gradient formula $\nabla(D_t u)(x) = t \nabla u(t x)$. -/
theorem W1p0.gradient_dilateUniv_ae {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.gradient (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ t • W1p.gradient (u : H¹(⊤Ω[N])) (t • x) := by
  change (W1p.gradient (dilateUnivCLM (N := N) t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] _
  rw [coe_dilateUnivCLM]
  have h := W1p.gradient_compL_ae (fun x : ℝ^[N] ↦ t • x) two_ne_top (diffOn_smul_univ t)
    (injOn_smul_univ ht) (mapsTo_smul_univ t) (norm_fderiv_smul_le ht) (pow_pos ht N)
    (det_fderiv_smul_ge ht) (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, fderiv_smul_univ, map_smulₛₗ, RCLike.conj_to_real, ContinuousLinearMap.adjoint_id,
    smul_apply, ContinuousLinearMap.id_apply]

/-- Spatial dilation by $1$ is the identity continuous linear equivalence on $H^1(\mathbb{R}^N)$. -/
@[simp] theorem W1p0.dilateUniv_one {N : ℕ} :
    W1p0.dilateUniv (N := N) 1 one_pos = ContinuousLinearEquiv.refl ℝ H₀¹(⊤Ω[N]) := by
  refine ContinuousLinearEquiv.ext (funext fun u ↦
    W1p0.ext_value (mu := volume) (Omega := ⊤Ω[N]) (p := 2) (Lp.ext ?_))
  simp only [Opens.coe_top, Measure.restrict_univ, ContinuousLinearEquiv.refl_apply]
  filter_upwards [W1p0.value_dilateUniv_ae 1 one_pos u] with x hx
  rw [hx, one_smul]

private lemma quasiMeasurePreserving_smul_univ {N : ℕ} {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (fun x : ℝ^[N] ↦ t • x) volume volume := by
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn volume ⊤Ω[N].isOpen
    (diffOn_smul_univ t) (injOn_smul_univ ht) (mapsTo_smul_univ t) (pow_pos ht N)
    (det_fderiv_smul_ge ht)
  simp only [Opens.coe_top, Measure.restrict_univ] at hmap
  exact ⟨(continuous_id.const_smul t).aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap⟩

/-- Multiplicative group action law $D_{t_1}(D_{t_2} u) = D_{t_1 t_2} u$ on $H^1(\mathbb{R}^N)$. -/
theorem W1p0.dilateUniv_dilateUniv {N : ℕ} (t₁ : ℝ) (ht₁ : 0 < t₁) (t₂ : ℝ) (ht₂ : 0 < t₂)
    (u : H₀¹(⊤Ω[N])) :
    W1p0.dilateUniv (N := N) t₁ ht₁ (W1p0.dilateUniv (N := N) t₂ ht₂ u) =
      W1p0.dilateUniv (N := N) (t₁ * t₂) (mul_pos ht₁ ht₂) u := by
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := W1p0.value_dilateUniv_ae t₁ ht₁ (W1p0.dilateUniv (N := N) t₂ ht₂ u)
  have h2 := (quasiMeasurePreserving_smul_univ ht₁).ae_eq_comp (W1p0.value_dilateUniv_ae t₂ ht₂ u)
  have h12 := W1p0.value_dilateUniv_ae (t₁ * t₂) (mul_pos ht₁ ht₂) u
  simp only [Opens.coe_top, Measure.restrict_univ]
  exact h1.trans <| (h2.trans (Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; rw [mul_comm t₁ t₂, mul_smul])).trans h12.symm

/-- The inverse of spatial dilation $D_t$ on $H^1(\mathbb{R}^N)$ is $D_{t^{-1}}$ ($t > 0$). -/
@[simp] theorem W1p0.dilateUniv_symm {N : ℕ} (t : ℝ) (ht : 0 < t) :
    (W1p0.dilateUniv (N := N) t ht).symm = W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) := by
  ext; rfl

private lemma integral_comp_smul_eucl {N : ℕ} {t : ℝ} (ht : 0 < t) (g : ℝ^[N] → ℝ) :
    (∫ x, g (t • x)) = t ^ (-(N : ℝ)) * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma norm_l2_eq_of_ae_smul {N : ℕ} {t : ℝ} (ht : 0 < t)
    (f g : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])))
    (hae : (f : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g (t • x)) :
    ‖f‖ = t ^ (-(N : ℝ) / 2) * ‖g‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)) |>.mp ?_
  have h1 : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.integral_norm_sq_eq_norm_sq f
  have h2 : (∫ x, ‖g x‖ ^ 2) = ‖g‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.integral_norm_sq_eq_norm_sq g
  have hint : (∫ x, ‖f x‖ ^ 2) = t ^ (-(N : ℝ)) * ∫ x, ‖g x‖ ^ 2 := by
    rw [integral_congr_ae (hae.mono fun x hx ↦ congrArg (fun v : ℝ ↦ ‖v‖ ^ 2) hx)]
    exact integral_comp_smul_eucl ht (fun x ↦ ‖g x‖ ^ 2)
  rw [h1, h2] at hint
  rw [hint, mul_pow, ← Real.rpow_natCast (t ^ (-(N : ℝ) / 2)) 2, ← Real.rpow_mul ht.le]
  congr 2; push_cast; ring

private lemma norm_l2_vec_eq_of_ae_smul {N : ℕ} {t : ℝ} (ht : 0 < t)
    (f g : Lp ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])))
    (hae : (f : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t • g (t • x)) :
    ‖f‖ = t ^ (1 - (N : ℝ) / 2) * ‖g‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)) |>.mp ?_
  have h1 : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.integral_norm_sq_eq_norm_sq f
  have h2 : (∫ x, ‖g x‖ ^ 2) = ‖g‖ ^ 2 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.integral_norm_sq_eq_norm_sq g
  have hae2 : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume] fun x ↦ t ^ 2 * ‖g (t • x)‖ ^ 2 :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hint : (∫ x, ‖f x‖ ^ 2) = t ^ 2 * (t ^ (-(N : ℝ)) * ∫ x, ‖g x‖ ^ 2) := by
    rw [integral_congr_ae hae2, integral_const_mul, integral_comp_smul_eucl ht (fun x ↦ ‖g x‖ ^ 2)]
  rw [h1, h2] at hint
  rw [hint, ← mul_assoc, mul_pow, ← Real.rpow_natCast (t ^ (1 - (N : ℝ) / 2)) 2,
    ← Real.rpow_mul ht.le]
  congr 1; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring

/-- Jacobian scaling law $\|D_t u\|_{L^2(\mathbb{R}^N)} = t^{-N/2} \|u\|_{L^2(\mathbb{R}^N)}$. -/
theorem W1p0.norm_value_dilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N]))‖ =
      t ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ :=
  norm_l2_eq_of_ae_smul ht _ _ (W1p0.value_dilateUniv_ae t ht u)

/-- Jacobian scaling law $\|\nabla(D_t u)\|_{L^2(\mathbb{R}^N)} = t^{1 - N/2}
\|\nabla u\|_{L^2(\mathbb{R}^N)}$. -/
theorem W1p0.norm_gradient_dilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N]))‖ =
      t ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ :=
  norm_l2_vec_eq_of_ae_smul ht _ _ (W1p0.gradient_dilateUniv_ae t ht u)

/-- Jacobian integral scaling $\int_{\mathbb{R}^N} |(D_t u)(x)|^p \, dx = t^{-N}
\int_{\mathbb{R}^N} |u(x)|^p \, dx$ for $t > 0$ and all $p \in \mathbb{R}$. -/
theorem W1p0.integral_abs_rpow_dilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (p : ℝ) (u : H₀¹(⊤Ω[N])) :
    (∫ x, |W1p.value (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N])) x| ^ p) =
      t ^ (-(N : ℝ)) * ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [integral_congr_ae
    ((W1p0.value_dilateUniv_ae t ht u).mono fun x hx ↦ congrArg (fun v : ℝ ↦ |v| ^ p) hx)]
  exact integral_comp_smul_eucl ht (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p)

/-- **$L^2$-norm-preserving fiber dilation** $u_t = t^{N/2} D_t u \in H^1(\mathbb{R}^N)$. -/
def W1p0.fiberDilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) : H₀¹(⊤Ω[N]) :=
  (t ^ ((N : ℝ) / 2)) • W1p0.dilateUniv (N := N) t ht u

/-- Definitional equality for `TauCeti.W1p0.fiberDilateUniv`. -/
theorem W1p0.fiberDilateUniv_def {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    W1p0.fiberDilateUniv t ht u = (t ^ ((N : ℝ) / 2)) • W1p0.dilateUniv (N := N) t ht u := by rfl

/-- Almost-everywhere value formula $u_t(x) = t^{N/2} u(t x)$ on $\mathbb{R}^N$. -/
theorem W1p0.value_fiberDilateUniv_ae {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ t ^ ((N : ℝ) / 2) * W1p.value (u : H¹(⊤Ω[N])) (t • x) := by
  rw [W1p0.fiberDilateUniv_def, Submodule.coe_smul]
  have hsmul := W1p.value_smul_ae (t ^ ((N : ℝ) / 2)) (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
  filter_upwards [hsmul, W1p0.value_dilateUniv_ae t ht u] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- Almost-everywhere weak-gradient formula $\nabla u_t(x) = t^{1 + N/2} \nabla u(t x)$. -/
theorem W1p0.gradient_fiberDilateUniv_ae {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    (W1p.gradient (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (t ^ ((N : ℝ) / 2) * t) • W1p.gradient (u : H¹(⊤Ω[N])) (t • x) := by
  rw [W1p0.fiberDilateUniv_def, Submodule.coe_smul, map_smul]
  have hsmul := Lp.coeFn_smul (t ^ ((N : ℝ) / 2))
    (W1p.gradient (W1p0.dilateUniv (N := N) t ht u : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
  filter_upwards [hsmul, W1p0.gradient_dilateUniv_ae t ht u] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_smul]

private lemma norm_smul_of_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 ≤ c) (x : F) : ‖c • x‖ = c * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc]

/-- Preservation of the $L^2(\mathbb{R}^N)$ value norm under `W1p0.fiberDilateUniv`. -/
theorem W1p0.norm_value_fiberDilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N]))‖ = ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
  rw [W1p0.fiberDilateUniv_def, Submodule.coe_smul, map_smul,
    norm_smul_of_nonneg (Real.rpow_nonneg ht.le _),
    W1p0.norm_value_dilateUniv t ht u, ← mul_assoc, ← Real.rpow_add ht,
    show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Gradient $L^2$-norm linear scaling $\|\nabla u_t\|_{L^2(\mathbb{R}^N)} = t \|\nabla
u\|_{L^2(\mathbb{R}^N)}$ for $t > 0$. -/
theorem W1p0.norm_gradient_fiberDilateUniv {N : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (W1p0.fiberDilateUniv t ht u : H¹(⊤Ω[N]))‖ =
      t * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ := by
  rw [W1p0.fiberDilateUniv_def, Submodule.coe_smul, map_smul,
    norm_smul_of_nonneg (Real.rpow_nonneg ht.le _),
    W1p0.norm_gradient_dilateUniv t ht u, ← mul_assoc, ← Real.rpow_add ht,
    show (N : ℝ) / 2 + (1 - (N : ℝ) / 2) = 1 by ring, Real.rpow_one]

end Symmetries

end TauCeti
