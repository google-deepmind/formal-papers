/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Layer-Wise Smoothness and Block Descent Inequalities

Theory of block- and layer-wise $L_i$-smooth functions on finite Euclidean
$\ell^2$-product Hilbert spaces `PiLp 2 H`, bridges with coordinate-free global smoothness
`TauCeti.HasLipschitzGrad` and separable/quadratic objectives, Young's squared-norm inequality,
and one-step block-coordinate gradient descent inequalities:

- **Layer-wise smoothness (`Optimization.IsLayerSmooth`)**:
  for a coordinate family of smoothness moduli `L : ι → ℝ`, `IsLayerSmooth L f g` requires
  `0 ≤ L i` for every `i : ι`, Fréchet differentiability `HasFDerivAt f (innerSL ℝ (g x)) x`
  at every `x : PiLp 2 H`, and the anisotropic quadratic upper bound
  `f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2) * ∑ i, L i * ‖s i‖ ^ 2`.
- **Global and separable bridges**:
  - `Optimization.isLayerSmooth_const_of_hasLipschitzGrad`: every globally `L`-smooth function on
    `PiLp 2 H` is layer-wise smooth with constant weight `fun _ ↦ L`.
  - `Optimization.IsLayerSmooth.apply_le_const` and `Optimization.IsLayerSmooth.mono_const`:
    when `[Nonempty ι]`, `IsLayerSmooth L f g` yields a global quadratic upper bound with
    constant `Finset.univ.sup' Finset.univ_nonempty L`.
  - `Optimization.isLayerSmooth_of_separable` and `Optimization.hasLipschitzGrad_of_separable`:
    a separable sum `∑ i, f_i (x i)` of `L i`-smooth components satisfies `IsLayerSmooth L`
    and `TauCeti.HasLipschitzGrad (Finset.univ.fold max 0 L)`.
  - `Optimization.isLayerSmooth_half_norm_sq_weighted`,
    `Optimization.hasLipschitzGrad_half_norm_sq_weighted`, and
    `Optimization.isLayerSmooth_half_norm_sq`: weighted and unweighted quadratic potentials
    `(1 / 2) * ∑ i, w i * ‖x i‖ ^ 2`.
- **Young's inequality and one-step layer-wise descent**:
  - `Optimization.norm_add_sq_le_young` and `Optimization.norm_sub_sq_le_young`:
    `‖x + y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2` for `0 < ζ` in any real
    seminormed additive commutative group.
  - `Optimization.inner_add_half_norm_sq_step_eq`: exact Hilbert-space completion-of-squares
    identity for a step `xNext = x - γ • uHat` (`γ ≠ 0`).
  - `Optimization.IsLayerSmooth.descent_step_le`,
    `Optimization.IsLayerSmooth.descent_step_exact_le`, and
    `Optimization.IsLayerSmooth.descent_step_young_le`: one-step descent bounds for block-wise
    step sizes `γ : ι → ℝ` (`∀ i, 0 < γ i`) and arbitrary gradient estimators `uHat`.
- **Nontrivial positive and sharpness witnesses**:
  - `Optimization.exists_nontrivial_isLayerSmooth_witness`: anisotropic quadratic on
    `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))` with weights `(1, 4)` that is
    `IsLayerSmooth ![1, 4]` and `TauCeti.HasLipschitzGrad 4` and achieves strict descent under
    a coordinate-weighted step.
  - `Optimization.not_isLayerSmooth_half_norm_sq_of_lt`: sharpness showing `(1 / 2) * ‖x‖ ^ 2`
    fails `IsLayerSmooth ![L₀, L₁]` whenever `L₀ < 1`.

## Main declarations

- **Layer-wise smoothness**: `Optimization.IsLayerSmooth`, `Optimization.isLayerSmooth_def`,
  `Optimization.isLayerSmooth_iff`, `Optimization.IsLayerSmooth.nonneg`,
  `Optimization.IsLayerSmooth.hasFDerivAt`, `Optimization.IsLayerSmooth.differentiable`,
  `Optimization.IsLayerSmooth.continuous`, `Optimization.IsLayerSmooth.apply_add_le`,
  `Optimization.IsLayerSmooth.apply_le`, `Optimization.IsLayerSmooth.mono`,
  `Optimization.IsLayerSmooth.add`, `Optimization.IsLayerSmooth.smul`,
  `Optimization.isLayerSmooth_zero`.
- **Global & separable bridges**: `Optimization.isLayerSmooth_const_of_hasLipschitzGrad`,
  `Optimization.IsLayerSmooth.apply_le_const`, `Optimization.IsLayerSmooth.mono_const`,
  `Optimization.isLayerSmooth_of_separable`, `Optimization.hasLipschitzGrad_of_separable`,
  `Optimization.isLayerSmooth_half_norm_sq_weighted`,
  `Optimization.hasLipschitzGrad_half_norm_sq_weighted`,
  `Optimization.isLayerSmooth_half_norm_sq`.
- **Young's inequality & block descent**: `Optimization.norm_add_sq_le_young`,
  `Optimization.norm_sub_sq_le_young`, `Optimization.inner_add_half_norm_sq_step_eq`,
  `Optimization.IsLayerSmooth.descent_step_le`,
  `Optimization.IsLayerSmooth.descent_step_exact_le`,
  `Optimization.IsLayerSmooth.descent_step_young_le`.
- **Witnesses**: `Optimization.exists_nontrivial_isLayerSmooth_witness`,
  `Optimization.not_isLayerSmooth_half_norm_sq_of_lt`.

## References

* Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, Peter Richtárik, *Kimad: Adaptive Gradient
  Compression with Bandwidth Awareness*, arXiv:2312.08053 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### Layer-wise smoothness on Euclidean product Hilbert spaces -/

section LayerSmooth

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Layer-wise `L`-smoothness on a finite Euclidean $\ell^2$-product Hilbert space `PiLp 2 H`:
each coordinate smoothness weight `L i` is nonnegative, `f` is Fréchet differentiable everywhere
with Riesz gradient `g x`, and `f (x + s)` satisfies the coordinate-weighted quadratic upper
bound `f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2) * ∑ i, L i * ‖s i‖ ^ 2`. -/
def IsLayerSmooth (L : ι → ℝ) (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) : Prop :=
  (∀ i : ι, 0 ≤ L i) ∧ (∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x s : PiLp 2 H, f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2

/-- Defining condition for `Optimization.IsLayerSmooth`. -/
theorem isLayerSmooth_def (L : ι → ℝ) (f : PiLp 2 H → ℝ) (g : PiLp 2 H → PiLp 2 H) :
    IsLayerSmooth L f g =
      ((∀ i : ι, 0 ≤ L i) ∧ (∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x s : PiLp 2 H,
          f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2) :=
  rfl

/-- Characterization of `Optimization.IsLayerSmooth` in terms of coordinate weight nonnegativity,
Fréchet differentiability, and the block quadratic upper bound. -/
@[simp, grind =]
theorem isLayerSmooth_iff {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H} :
    IsLayerSmooth L f g ↔
      (∀ i : ι, 0 ≤ L i) ∧ (∀ x : PiLp 2 H, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x s : PiLp 2 H,
          f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2 :=
  Iff.rfl

namespace IsLayerSmooth

/-- Each coordinate smoothness constant `L i` is nonnegative. -/
theorem nonneg {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (i : ι) : 0 ≤ L i :=
  h.1 i

/-- The Fréchet derivative of `f` at `x` is given by the inner product with `g x`. -/
theorem hasFDerivAt {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x : PiLp 2 H) : HasFDerivAt f (innerSL ℝ (g x)) x :=
  h.2.1 x

/-- Every layer-wise smooth function is globally Fréchet differentiable. -/
theorem differentiable {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) : Differentiable ℝ f :=
  fun x ↦ (h.hasFDerivAt x).differentiableAt

/-- Every layer-wise smooth function is globally continuous. -/
theorem continuous {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) : Continuous f :=
  h.differentiable.continuous

/-- Incremental block quadratic upper bound `f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + ...`. -/
theorem apply_add_le {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x s : PiLp 2 H) :
    f (x + s) ≤ f x + ⟪g x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2 :=
  h.2.2 x s

/-- Two-point block quadratic upper bound `f y ≤ f x + ⟪g x, y - x⟫_ℝ + ...`. -/
theorem apply_le {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x y : PiLp 2 H) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖y i - x i‖ ^ 2 := by
  have hle := h.apply_add_le x (y - x)
  rwa [add_sub_cancel] at hle

/-- Coordinatewise monotonicity of `Optimization.IsLayerSmooth` in the weight family `L ≤ L'`. -/
theorem mono {L L' : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (hLL' : ∀ i : ι, L i ≤ L' i) (h : IsLayerSmooth L f g) : IsLayerSmooth L' f g := by
  refine ⟨fun i ↦ (h.nonneg i).trans (hLL' i), h.hasFDerivAt, fun x s ↦ ?_⟩
  have hsum : ∑ i : ι, L i * ‖s i‖ ^ 2 ≤ ∑ i : ι, L' i * ‖s i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hLL' i) (sq_nonneg _)
  linarith [h.apply_add_le x s]

/-- Additivity of `Optimization.IsLayerSmooth` under pointwise sums of objectives and gradients. -/
theorem add {L₁ L₂ : ι → ℝ} {f₁ f₂ : PiLp 2 H → ℝ} {g₁ g₂ : PiLp 2 H → PiLp 2 H}
    (h₁ : IsLayerSmooth L₁ f₁ g₁) (h₂ : IsLayerSmooth L₂ f₂ g₂) :
    IsLayerSmooth (L₁ + L₂) (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨fun i ↦ add_nonneg (h₁.nonneg i) (h₂.nonneg i), fun x ↦ ?_, fun x s ↦ ?_⟩
  · refine ((h₁.hasFDerivAt x).add (h₂.hasFDerivAt x)).congr_fderiv ?_
    ext v
    simp
  · have h1 := h₁.apply_add_le x s
    have h2 := h₂.apply_add_le x s
    simp only [Pi.add_apply, inner_add_left, add_mul, Finset.sum_add_distrib]
    linarith

/-- Nonnegative scalar homogeneity of `Optimization.IsLayerSmooth`. -/
theorem smul {c : ℝ} (hc : 0 ≤ c) {L : ι → ℝ} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (h : IsLayerSmooth L f g) :
    IsLayerSmooth (c • L) (c • f) (c • g) := by
  refine ⟨fun i ↦ mul_nonneg hc (h.nonneg i), fun x ↦ ?_, fun x s ↦ ?_⟩
  · refine ((h.hasFDerivAt x).const_smul c).congr_fderiv ?_
    ext v
    simp
  · have h1 := mul_le_mul_of_nonneg_left (h.apply_add_le x s) hc
    have hsum :
        c * ((1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2) =
          (1 / 2 : ℝ) * ∑ i : ι, (c * L i) * ‖s i‖ ^ 2 := by
      rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    simp only [Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real] at h1 ⊢
    linarith

end IsLayerSmooth

/-- The identically zero function and zero gradient field are layer-wise `0`-smooth. -/
theorem isLayerSmooth_zero :
    IsLayerSmooth (0 : ι → ℝ) (0 : PiLp 2 H → ℝ) (0 : PiLp 2 H → PiLp 2 H) := by
  refine ⟨fun _ ↦ le_rfl, fun x ↦ ?_, fun x s ↦ by simp⟩
  have h0 : innerSL ℝ ((0 : PiLp 2 H → PiLp 2 H) x) = 0 := by
    ext v
    simp
  rw [h0]
  exact hasFDerivAt_const (0 : ℝ) x

end LayerSmooth

/-! ### Bridges with global Lipschitz gradients and separable potentials -/

section GlobalAndSeparable

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Any globally `L`-smooth function (`TauCeti.HasLipschitzGrad L f g`) on `PiLp 2 H` is
layer-wise smooth with constant weight family `fun _ ↦ L`. -/
theorem isLayerSmooth_const_of_hasLipschitzGrad {L : ℝ} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (h : TauCeti.HasLipschitzGrad L f g) :
    IsLayerSmooth (fun _ : ι ↦ L) f g := by
  refine ⟨fun _ ↦ h.nonneg, h.hasFDerivAt, fun x s ↦ ?_⟩
  have hle := h.apply_le_add_inner_add_div_norm_sq x (x + s)
  rw [add_sub_cancel_left, PiLp.norm_sq_eq_of_L2] at hle
  have hsum : L / 2 * ∑ i : ι, ‖s i‖ ^ 2 = (1 / 2 : ℝ) * ∑ i : ι, L * ‖s i‖ ^ 2 := by
    rw [← Finset.mul_sum]
    ring
  linarith

/-- On a nonempty finite index type `ι`, any layer-wise `L`-smooth function satisfies the
uniform quadratic upper bound with constant `Finset.univ.sup' Finset.univ_nonempty L`. -/
theorem IsLayerSmooth.apply_le_const [Nonempty ι] {L : ι → ℝ} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (h : IsLayerSmooth L f g) (x y : PiLp 2 H) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ +
      (Finset.univ.sup' Finset.univ_nonempty L) / 2 * ‖y - x‖ ^ 2 := by
  set Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hsum : ∑ i : ι, L i * ‖y i - x i‖ ^ 2 ≤ Lmax * ‖y - x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (sq_nonneg _)
  linarith [h.apply_le x y]

/-- On a nonempty finite index type `ι`, any layer-wise `L`-smooth function is layer-wise smooth
with constant weight `Finset.univ.sup' Finset.univ_nonempty L`. -/
theorem IsLayerSmooth.mono_const [Nonempty ι] {L : ι → ℝ} {f : PiLp 2 H → ℝ}
    {g : PiLp 2 H → PiLp 2 H} (h : IsLayerSmooth L f g) :
    IsLayerSmooth (fun _ : ι ↦ Finset.univ.sup' Finset.univ_nonempty L) f g :=
  h.mono fun i ↦ Finset.le_sup' L (Finset.mem_univ i)

private lemma hasFDerivAt_separable {fi : ∀ i : ι, H i → ℝ} {gi : ∀ i : ι, H i → H i}
    (hf : ∀ (i : ι) (v : H i), HasFDerivAt (fi i) (innerSL ℝ (gi i v)) v) (x : PiLp 2 H) :
    HasFDerivAt (fun z : PiLp 2 H ↦ ∑ i : ι, fi i (z i))
      (innerSL ℝ (WithLp.toLp 2 (fun i : ι ↦ gi i (x i)))) x := by
  have hterm : ∀ i : ι, HasFDerivAt (fun z : PiLp 2 H ↦ fi i (z i))
      ((innerSL ℝ (gi i (x i))).comp (PiLp.proj 2 H i)) x := fun i ↦
    (hf i (x i)).comp x (PiLp.proj 2 H i).hasFDerivAt
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦ hterm i
  have hsum : HasFDerivAt (fun z : PiLp 2 H ↦ ∑ i : ι, fi i (z i))
      (∑ i : ι, (innerSL ℝ (gi i (x i))).comp (PiLp.proj 2 H i)) x := by
    convert hsum_raw using 1
    ext z
    simp
  refine hsum.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, PiLp.proj_apply]

/-- A separable objective `x ↦ ∑ i, fi i (x i)` whose coordinate functions `fi i` satisfy
`TauCeti.HasLipschitzGrad (L i) (fi i) (gi i)` is layer-wise `L`-smooth with block gradient
`x ↦ WithLp.toLp 2 (fun i ↦ gi i (x i))`. -/
theorem isLayerSmooth_of_separable {L : ι → ℝ} {fi : ∀ i : ι, H i → ℝ}
    {gi : ∀ i : ι, H i → H i} (h : ∀ i : ι, TauCeti.HasLipschitzGrad (L i) (fi i) (gi i)) :
    IsLayerSmooth L (fun x : PiLp 2 H ↦ ∑ i : ι, fi i (x i))
      (fun x ↦ WithLp.toLp 2 (fun i ↦ gi i (x i))) := by
  refine ⟨fun i ↦ (h i).nonneg, hasFDerivAt_separable fun i v ↦ (h i).hasFDerivAt v,
    fun x s ↦ ?_⟩
  have hsum : ∑ i : ι, fi i ((x + s) i) ≤
      ∑ i : ι, (fi i (x i) + ⟪gi i (x i), s i⟫_ℝ + L i / 2 * ‖s i‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (h i).apply_le_add_inner_add_div_norm_sq (x i) (x i + s i)
    rwa [add_sub_cancel_left] at hi
  have hquad : ∑ i : ι, L i / 2 * ‖s i‖ ^ 2 = (1 / 2 : ℝ) * ∑ i : ι, L i * ‖s i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [Finset.sum_add_distrib, PiLp.inner_apply] at hsum ⊢
  linarith

/-- A separable objective `x ↦ ∑ i, fi i (x i)` whose coordinate functions `fi i` satisfy
`TauCeti.HasLipschitzGrad (L i) (fi i) (gi i)` has globally `(Finset.univ.fold max 0 L)`-Lipschitz
gradient `x ↦ WithLp.toLp 2 (fun i ↦ gi i (x i))`. -/
theorem hasLipschitzGrad_of_separable {L : ι → ℝ} {fi : ∀ i : ι, H i → ℝ}
    {gi : ∀ i : ι, H i → H i} (h : ∀ i : ι, TauCeti.HasLipschitzGrad (L i) (fi i) (gi i)) :
    TauCeti.HasLipschitzGrad (Finset.univ.fold max 0 L)
      (fun x : PiLp 2 H ↦ ∑ i : ι, fi i (x i))
      (fun x ↦ WithLp.toLp 2 (fun i ↦ gi i (x i))) := by
  set Lmax : ℝ := Finset.univ.fold max 0 L
  have hLmax_nn : 0 ≤ Lmax := (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  refine ⟨hLmax_nn, hasFDerivAt_separable fun i v ↦ (h i).hasFDerivAt v, fun x y ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hLmax_nn (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hLi : L i ≤ Lmax :=
    (Finset.le_fold_max (L i)).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hlip : ‖gi i (x i) - gi i (y i)‖ ≤ Lmax * ‖x i - y i‖ :=
    ((h i).lipschitz (x i) (y i)).trans (mul_le_mul_of_nonneg_right hLi (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rwa [mul_pow] at hsq

private lemma hasLipschitzGrad_weighted_coord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun v : E ↦ (1 / 2 : ℝ) * (c * ‖v‖ ^ 2)) (fun v : E ↦ c • v) := by
  refine ⟨hc, fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hd : HasFDerivAt (fun y : E ↦ ((1 / 2 : ℝ) * c) • ‖y‖ ^ 2)
        (((1 / 2 : ℝ) * c) • (2 • innerSL ℝ v)) v :=
      ((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_smul ((1 / 2 : ℝ) * c)
    have hd' : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * (c * ‖y‖ ^ 2))
        (((1 / 2 : ℝ) * c) • (2 • innerSL ℝ v)) v := by
      convert hd using 1
      ext y
      simp [smul_eq_mul, mul_assoc]
    refine hd'.congr_fderiv ?_
    ext w
    simp only [smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_eq_mul]
    ring
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]

/-- For nonnegative weights `w : ι → ℝ`, the weighted quadratic potential
`x ↦ (1 / 2) * ∑ i, w i * ‖x i‖ ^ 2` is layer-wise `w`-smooth with gradient
`x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)`. -/
theorem isLayerSmooth_half_norm_sq_weighted {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i) :
    IsLayerSmooth w (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ∑ i : ι, w i * ‖x i‖ ^ 2)
      (fun x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)) := by
  have heq : (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ∑ i : ι, w i * ‖x i‖ ^ 2) =
      (fun x : PiLp 2 H ↦ ∑ i : ι, (1 / 2 : ℝ) * (w i * ‖x i‖ ^ 2)) := by
    ext x
    rw [Finset.mul_sum]
  rw [heq]
  exact isLayerSmooth_of_separable fun i ↦ hasLipschitzGrad_weighted_coord (hw i)

/-- For nonnegative weights `w : ι → ℝ`, the weighted quadratic potential
`x ↦ (1 / 2) * ∑ i, w i * ‖x i‖ ^ 2` has globally `(Finset.univ.fold max 0 w)`-Lipschitz
gradient `x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)`. -/
theorem hasLipschitzGrad_half_norm_sq_weighted {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i) :
    TauCeti.HasLipschitzGrad (Finset.univ.fold max 0 w)
      (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ∑ i : ι, w i * ‖x i‖ ^ 2)
      (fun x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)) := by
  have heq : (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ∑ i : ι, w i * ‖x i‖ ^ 2) =
      (fun x : PiLp 2 H ↦ ∑ i : ι, (1 / 2 : ℝ) * (w i * ‖x i‖ ^ 2)) := by
    ext x
    rw [Finset.mul_sum]
  rw [heq]
  exact hasLipschitzGrad_of_separable fun i ↦ hasLipschitzGrad_weighted_coord (hw i)

/-- Half the squared norm `x ↦ (1 / 2) * ‖x‖ ^ 2` on `PiLp 2 H` is layer-wise `1`-smooth with
identity gradient `id`. -/
theorem isLayerSmooth_half_norm_sq :
    IsLayerSmooth (fun _ : ι ↦ (1 : ℝ)) (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
  have hf : (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      (fun x : PiLp 2 H ↦ (1 / 2 : ℝ) * ∑ i : ι, (1 : ℝ) * ‖x i‖ ^ 2) := by
    ext x
    simp [PiLp.norm_sq_eq_of_L2]
  have hg : (id : PiLp 2 H → PiLp 2 H) = (fun x ↦ WithLp.toLp 2 (fun i : ι ↦ (1 : ℝ) • x i)) := by
    ext x i
    simp
  rw [hf, hg]
  exact isLayerSmooth_half_norm_sq_weighted fun _ ↦ zero_le_one

end GlobalAndSeparable

/-! ### Young's inequality and one-step layer-wise descent -/

section DescentInequalities

/-- **Young's squared-norm inequality**: in any real seminormed additive commutative group,
`‖x + y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2` for every `ζ > 0`. -/
theorem norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] (x y : E) {ζ : ℝ}
    (hζ : 0 < ζ) :
    ‖x + y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 := by
  have htri : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hmul : ζ * (‖x‖ + ‖y‖) ^ 2 ≤ ζ * ((1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2) := by
    have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ.ne'
    have hid : ζ * ((1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2) - ζ * (‖x‖ + ‖y‖) ^ 2 =
        (ζ * ‖x‖ - ‖y‖) ^ 2 + (ζ * ζ⁻¹ - 1) * ‖y‖ ^ 2 := by ring
    rw [hinv, sub_self, zero_mul, add_zero] at hid
    linarith [sq_nonneg (ζ * ‖x‖ - ‖y‖)]
  exact htri.trans (le_of_mul_le_mul_left hmul hζ)

/-- Difference form of Young's squared-norm inequality:
`‖x - y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2` for every `ζ > 0`. -/
theorem norm_sub_sq_le_young {E : Type*} [SeminormedAddCommGroup E] (x y : E) {ζ : ℝ}
    (hζ : 0 < ζ) :
    ‖x - y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young x (-y) hζ

/-- Exact Hilbert-space quadratic identity for an inexact step `xNext = x - γ • uHat` (`γ ≠ 0`):
`⟪h, xNext - x⟫_ℝ + (M / 2) * ‖xNext - x‖ ^ 2 =
  -(γ / 2) * ‖h‖ ^ 2 - (1 / (2 * γ) - M / 2) * ‖xNext - x‖ ^ 2 + (γ / 2) * ‖uHat - h‖ ^ 2`. -/
theorem inner_add_half_norm_sq_step_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x uHat h : E) {γ : ℝ} (hγ : γ ≠ 0) (M : ℝ) :
    let xNext : E := x - γ • uHat
    ⟪h, xNext - x⟫_ℝ + (M / 2) * ‖xNext - x‖ ^ 2 =
      -(γ / 2) * ‖h‖ ^ 2 - (1 / (2 * γ) - M / 2) * ‖xNext - x‖ ^ 2 +
        (γ / 2) * ‖uHat - h‖ ^ 2 := by
  dsimp only
  have hdiff : x - γ • uHat - x = -(γ • uHat) := sub_sub_cancel_left x (γ • uHat)
  have hinner : ⟪h, x - γ • uHat - x⟫_ℝ = -γ * ⟪h, uHat⟫_ℝ := by
    rw [hdiff, inner_neg_right, inner_smul_right]
    ring
  have hnorm_step : ‖x - γ • uHat - x‖ ^ 2 = γ ^ 2 * ‖uHat‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_err : ‖uHat - h‖ ^ 2 = ‖uHat‖ ^ 2 - 2 * ⟪h, uHat⟫_ℝ + ‖h‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [hinner, hnorm_step, hnorm_err]
  have hcancel : (1 / (2 * γ)) * (γ ^ 2 * ‖uHat‖ ^ 2) = (γ / 2) * ‖uHat‖ ^ 2 := by
    field_simp [hγ]
  calc
    -γ * ⟪h, uHat⟫_ℝ + (M / 2) * (γ ^ 2 * ‖uHat‖ ^ 2)
        = -(γ / 2) * ‖h‖ ^ 2 - (1 / (2 * γ)) * (γ ^ 2 * ‖uHat‖ ^ 2) +
            (M / 2) * (γ ^ 2 * ‖uHat‖ ^ 2) +
            (γ / 2) * (‖uHat‖ ^ 2 - 2 * ⟪h, uHat⟫_ℝ + ‖h‖ ^ 2) := by
          rw [hcancel]
          ring
    _ = -(γ / 2) * ‖h‖ ^ 2 - (1 / (2 * γ) - M / 2) * (γ ^ 2 * ‖uHat‖ ^ 2) +
          (γ / 2) * (‖uHat‖ ^ 2 - 2 * ⟪h, uHat⟫_ℝ + ‖h‖ ^ 2) := by
          ring

/-- **One-step layer-wise gradient descent lemma**: for any `IsLayerSmooth L f g` function,
any gradient estimator `uHat : PiLp 2 H`, and any positive block step sizes `γ : ι → ℝ`
(`∀ i, 0 < γ i`), the block update `xNext i = x i - γ i • uHat i` satisfies
`f xNext ≤ f x + ∑ i, (-(γ i / 2) * ‖g x i‖ ^ 2 - (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 +
  (γ i / 2) * ‖uHat i - g x i‖ ^ 2)`. -/
theorem IsLayerSmooth.descent_step_le {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x uHat : PiLp 2 H) (γ : ι → ℝ) (hγ : ∀ i : ι, 0 < γ i) :
    let xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • uHat i)
    f xNext ≤ f x + ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 -
      (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 + (γ i / 2) * ‖uHat i - g x i‖ ^ 2) := by
  dsimp only
  set xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • uHat i)
  have hle := h.apply_le x xNext
  have hsum : ⟪g x, xNext - x⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L i * ‖xNext i - x i‖ ^ 2 =
      ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 - (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 +
        (γ i / 2) * ‖uHat i - g x i‖ ^ 2) := by
    rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := inner_add_half_norm_sq_step_eq (x i) (uHat i) (g x i) (hγ i).ne' (L i)
    dsimp only at hi
    have hcoeff : (1 / 2 : ℝ) * (L i * ‖xNext i - x i‖ ^ 2) =
        (L i / 2) * ‖xNext i - x i‖ ^ 2 := by ring
    change ⟪g x i, xNext i - x i⟫_ℝ + (1 / 2 : ℝ) * (L i * ‖xNext i - x i‖ ^ 2) = _
    rw [hcoeff]
    exact hi
  linarith

/-- Exact-gradient specialization of `Optimization.IsLayerSmooth.descent_step_le`: when
`uHat = g x` and `L i * γ i ≤ 1` for every `i : ι`, the block step `xNext i = x i - γ i • g x i`
satisfies `f xNext ≤ f x - ∑ i, (γ i / 2) * ‖g x i‖ ^ 2`. -/
theorem IsLayerSmooth.descent_step_exact_le {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x : PiLp 2 H) (γ : ι → ℝ) (hγ : ∀ i : ι, 0 < γ i)
    (hstep : ∀ i : ι, L i * γ i ≤ 1) :
    let xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • g x i)
    f xNext ≤ f x - ∑ i : ι, (γ i / 2) * ‖g x i‖ ^ 2 := by
  dsimp only
  set xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • g x i)
  have hle := h.descent_step_le x (g x) γ hγ
  dsimp only at hle
  have hsum :
      ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 -
        (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 + (γ i / 2) * ‖g x i - g x i‖ ^ 2) ≤
      -∑ i : ι, (γ i / 2) * ‖g x i‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    have hγi : 0 < γ i := hγ i
    have hcoeff : 0 ≤ 1 / (2 * γ i) - L i / 2 := by
      have hid : 1 / (2 * γ i) - L i / 2 = (1 - L i * γ i) / (2 * γ i) := by
        field_simp [hγi.ne']
      rw [hid]
      exact div_nonneg (sub_nonneg.2 (hstep i)) (by positivity)
    have hterm : 0 ≤ (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 :=
      mul_nonneg hcoeff (sq_nonneg _)
    linarith
  linarith

/-- Young-split error specialization of `Optimization.IsLayerSmooth.descent_step_le`: decomposing
`uHat i - g x i = (uHat i - v i) + (v i - g x i)` with parameter `ζ > 0` yields the two-error
one-step descent bound. -/
theorem IsLayerSmooth.descent_step_young_le {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {L : ι → ℝ} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
    (h : IsLayerSmooth L f g) (x uHat v : PiLp 2 H) (γ : ι → ℝ) (hγ : ∀ i : ι, 0 < γ i)
    {ζ : ℝ} (hζ : 0 < ζ) :
    let xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • uHat i)
    f xNext ≤ f x + ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 -
      (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 +
      (γ i / 2) * (1 + ζ) * ‖uHat i - v i‖ ^ 2 +
      (γ i / 2) * (1 + ζ⁻¹) * ‖v i - g x i‖ ^ 2) := by
  dsimp only
  set xNext : PiLp 2 H := WithLp.toLp 2 (fun i ↦ x i - γ i • uHat i)
  have hle := h.descent_step_le x uHat γ hγ
  dsimp only at hle
  have hsum :
      ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 -
        (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 + (γ i / 2) * ‖uHat i - g x i‖ ^ 2) ≤
      ∑ i : ι, (-(γ i / 2) * ‖g x i‖ ^ 2 -
        (1 / (2 * γ i) - L i / 2) * ‖xNext i - x i‖ ^ 2 +
        (γ i / 2) * (1 + ζ) * ‖uHat i - v i‖ ^ 2 +
        (γ i / 2) * (1 + ζ⁻¹) * ‖v i - g x i‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy := norm_add_sq_le_young (uHat i - v i) (v i - g x i) hζ
    rw [sub_add_sub_cancel] at hy
    have hγi : 0 < γ i := hγ i
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ γ i / 2)
    linarith
  linarith

end DescentInequalities

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- **Nontrivial anisotropic witness**: on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))`
with weights `w = ![1, 4]`, the quadratic potential `f x = (1 / 2) * ∑ i, w i * ‖x i‖ ^ 2`
satisfies both `IsLayerSmooth ![1, 4] f g` and `TauCeti.HasLipschitzGrad 4 f g`, and achieves
strict objective decrease under a positive coordinate-weighted gradient step. -/
theorem exists_nontrivial_isLayerSmooth_witness :
    let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let w : Fin 2 → ℝ := ![1, 4]
    let f : PiLp 2 H₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, w i * ‖x i‖ ^ 2
    let g : PiLp 2 H₂ → PiLp 2 H₂ := fun x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)
    IsLayerSmooth w f g ∧ TauCeti.HasLipschitzGrad 4 f g ∧
      ∃ (x : PiLp 2 H₂) (γ : Fin 2 → ℝ), (∀ i : Fin 2, 0 < γ i) ∧
        f (WithLp.toLp 2 (fun i : Fin 2 ↦ x i - γ i • g x i)) < f x := by
  let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
  let w : Fin 2 → ℝ := ![1, 4]
  let f : PiLp 2 H₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, w i * ‖x i‖ ^ 2
  let g : PiLp 2 H₂ → PiLp 2 H₂ := fun x ↦ WithLp.toLp 2 (fun i ↦ w i • x i)
  change IsLayerSmooth w f g ∧ TauCeti.HasLipschitzGrad 4 f g ∧
    ∃ (x : PiLp 2 H₂) (γ : Fin 2 → ℝ), (∀ i : Fin 2, 0 < γ i) ∧
      f (WithLp.toLp 2 (fun i : Fin 2 ↦ x i - γ i • g x i)) < f x
  have hw : ∀ i : Fin 2, 0 ≤ w i := by
    intro i
    fin_cases i <;> norm_num [w]
  have hfold : Finset.univ.fold max (0 : ℝ) w = 4 := by
    refine le_antisymm ?_ ?_
    · rw [Finset.fold_max_le]
      refine ⟨by norm_num, fun i _ ↦ ?_⟩
      fin_cases i <;> norm_num [w]
    · exact (Finset.le_fold_max 4).2 (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [w]⟩)
  have hlip : TauCeti.HasLipschitzGrad 4 f g := by
    rw [← hfold]
    exact hasLipschitzGrad_half_norm_sq_weighted hw
  refine ⟨isLayerSmooth_half_norm_sq_weighted hw, hlip, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : PiLp 2 H₂ := WithLp.toLp 2 (fun _ : Fin 2 ↦ e₀)
  let γ : Fin 2 → ℝ := ![1, 1 / 4]
  refine ⟨x, γ, fun i ↦ by fin_cases i <;> norm_num [γ], ?_⟩
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [e₀]
  have hnext_zero : WithLp.toLp 2 (fun i : Fin 2 ↦ x i - γ i • g x i) = (0 : PiLp 2 H₂) := by
    refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    fin_cases i
    · change e₀ - (1 : ℝ) • ((1 : ℝ) • e₀) = 0
      simp
    · change e₀ - (1 / 4 : ℝ) • ((4 : ℝ) • e₀) = 0
      rw [smul_smul]
      norm_num
  have hfx : f x = 5 / 2 := by
    simp only [f, Fin.sum_univ_two, w, x]
    change (1 / 2 : ℝ) * (1 * ‖e₀‖ ^ 2 + 4 * ‖e₀‖ ^ 2) = 5 / 2
    rw [he₀_sq]
    ring
  have hfnext : f (WithLp.toLp 2 (fun i : Fin 2 ↦ x i - γ i • g x i)) = 0 := by
    rw [hnext_zero]
    simp [f]
  rw [hfnext, hfx]
  norm_num

/-- **Sharpness witness**: on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))`, the unweighted
quadratic `x ↦ (1 / 2) * ‖x‖ ^ 2` with gradient `id` fails `IsLayerSmooth ![L₀, L₁]` whenever
`L₀ < 1`. -/
theorem not_isLayerSmooth_half_norm_sq_of_lt {L₀ L₁ : ℝ} (hL₀ : L₀ < 1) :
    ¬ IsLayerSmooth ![L₀, L₁]
      (fun x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      id := by
  intro h
  let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s : PiLp 2 H₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then e₀ else 0)
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [e₀]
  have hs0 : s 0 = e₀ := rfl
  have hs1 : s 1 = 0 := rfl
  have hs_sq : ‖s‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hs0, hs1, he₀_sq]
    simp
  have hle := h.apply_add_le 0 s
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, id_eq, inner_zero_left, add_zero, Fin.sum_univ_two, hs0, hs1, he₀_sq] at hle
  change (1 / 2 : ℝ) * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * (L₀ * 1) at hle
  rw [hs_sq] at hle
  linarith

end Witnesses

end Optimization

end
