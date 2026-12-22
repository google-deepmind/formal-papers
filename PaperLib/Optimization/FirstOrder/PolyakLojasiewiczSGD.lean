/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Local Polyak–Łojasiewicz Conditions and Stochastic Gradient Descent

Local Polyak–Łojasiewicz (PL) gradient dominance on subsets, coordinate-free `L`-smoothness
self-bounding and finite-sum calculus, nonlinear least-squares tangent-kernel lower bounds and
gradient-competition sum rules, and finite-sample stochastic gradient descent (SGD) geometric
convergence with high-probability closed-ball trajectory retention (Liu–Zhu–Belkin).

## Main declarations

- **Local Polyak–Łojasiewicz predicate**: `Optimization.IsPolyakLojasiewiczOn`, unfolding and
  projection/monotonicity API (`.pos`, `.le_apply`, `.sub_nonneg`, `.two_mul_sub_le_norm_sq`,
  `.of_subset`, `.mono`, `.apply_eq_of_eq_zero`), and global/unscaled equivalences.
- **Smoothness self-bounding and calculus**: `Optimization.norm_grad_sq_le_two_mul_of_nonneg`,
  `Optimization.hasLipschitzGrad_of_hasFDerivAt_grad`, and sum rules (`hasLipschitzGrad_add`,
  `hasLipschitzGrad_sum`, `hasLipschitzGrad_const_sum`, `hasLipschitzGrad_fintype_const_sum`).
- **Tangent-kernel lower bounds and gradient-competition sum rules**:
  `Optimization.isPolyakLojasiewiczOn_half_norm_sq_of_adjoint`,
  `Optimization.isPolyakLojasiewiczOn_half_norm_sq_of_subspace_adjoint`,
  `Optimization.isPolyakLojasiewiczOn_half_norm_sq_of_fst_adjoint`,
  `Optimization.isPolyakLojasiewiczOn_add_of_inner_ge`, and
  `Optimization.exists_isPolyakLojasiewiczOn_add_of_compact_gt`.
- **Finite-sample SGD convergence and witnesses**: `Optimization.uniformFinMeasure`,
  `Optimization.sgdPathMeasure`, `Optimization.sgdIter`, `Optimization.inBallUntil`,
  `Optimization.le_card_mul_of_isPolyakLojasiewiczOn`,
  `Optimization.integral_indicator_inBallUntil_le`,
  `Optimization.integral_indicator_inBallUntil_le_of_ne_zero`,
  `Optimization.measureReal_inBallUntil_ge`, and concrete nonconvex/sharpness witnesses.

## References

* Fabio V. Difonzo, Luciano Lopez, Sabrina F. Pellegrino, *Physics Informed Neural Networks for
  Learning the Horizon Size in Bond-Based Peridynamic Models*, arXiv:2501.03911 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### Local Polyak–Łojasiewicz predicate -/

section LocalPL

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Local Polyak–Łojasiewicz condition on `S : Set E`: `0 < μ`, `fStar ≤ f x` on `S`, and
`2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2` for all `x ∈ S`. -/
def IsPolyakLojasiewiczOn (μ fStar : ℝ) (S : Set E) (f : E → ℝ) (g : E → E) : Prop :=
  0 < μ ∧ ∀ x ∈ S, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2

/-- Defining formula for `Optimization.IsPolyakLojasiewiczOn`. -/
theorem isPolyakLojasiewiczOn_def (μ fStar : ℝ) (S : Set E) (f : E → ℝ) (g : E → E) :
    IsPolyakLojasiewiczOn μ fStar S f g =
      (0 < μ ∧ ∀ x ∈ S, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2) := rfl

/-- Unfolding equivalence for `Optimization.IsPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem isPolyakLojasiewiczOn_iff {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E} :
    IsPolyakLojasiewiczOn μ fStar S f g ↔
      0 < μ ∧ ∀ x ∈ S, fStar ≤ f x ∧ 2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := Iff.rfl

namespace IsPolyakLojasiewiczOn

/-- The local Polyak–Łojasiewicz parameter `μ` is strictly positive. -/
theorem pos {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) : 0 < μ := h.1

/-- On `S`, every value `f x` is bounded below by `fStar`. -/
theorem le_apply {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) {x : E} (hx : x ∈ S) : fStar ≤ f x := (h.2 x hx).1

/-- On `S`, suboptimality `f x - fStar` is nonnegative. -/
theorem sub_nonneg {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) {x : E} (hx : x ∈ S) : 0 ≤ f x - fStar :=
  _root_.sub_nonneg.2 (h.le_apply hx)

/-- Local gradient dominance inequality `2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2` on `S`. -/
theorem two_mul_sub_le_norm_sq {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) {x : E} (hx : x ∈ S) :
    2 * μ * (f x - fStar) ≤ ‖g x‖ ^ 2 := (h.2 x hx).2

/-- Restriction of `IsPolyakLojasiewiczOn` to a subset `S ⊆ T`. -/
theorem of_subset {μ fStar : ℝ} {S T : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar T f g) (hST : S ⊆ T) :
    IsPolyakLojasiewiczOn μ fStar S f g := ⟨h.pos, fun _ hx ↦ h.2 _ (hST hx)⟩

/-- Monotonicity of `IsPolyakLojasiewiczOn` in the parameter `0 < μ' ≤ μ`. -/
theorem mono {μ μ' fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    IsPolyakLojasiewiczOn μ' fStar S f g :=
  ⟨hμ', fun _ hx ↦ ⟨h.le_apply hx,
    (mul_le_mul_of_nonneg_right (by linarith) (h.sub_nonneg hx)).trans
      (h.two_mul_sub_le_norm_sq hx)⟩⟩

/-- On `S`, every stationary point `g x = 0` achieves `f x = fStar`. -/
theorem apply_eq_of_eq_zero {μ fStar : ℝ} {S : Set E} {f : E → ℝ} {g : E → E}
    (h : IsPolyakLojasiewiczOn μ fStar S f g) {x : E} (hx : x ∈ S) (hg : g x = 0) :
    f x = fStar := by
  have hle := h.two_mul_sub_le_norm_sq hx
  rw [hg, norm_zero, zero_pow two_ne_zero] at hle
  linarith [h.le_apply hx, nonpos_of_mul_nonpos_right hle (mul_pos two_pos h.pos)]

end IsPolyakLojasiewiczOn

/-- Equivalence between `IsPolyakLojasiewiczOn` on `Set.univ` and `TauCeti.IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewiczOn_univ_iff {μ fStar : ℝ} {f : E → ℝ} {g : E → E} :
    IsPolyakLojasiewiczOn μ fStar Set.univ f g ↔ TauCeti.IsPolyakLojasiewicz μ fStar f g := by
  simp [isPolyakLojasiewiczOn_iff, TauCeti.isPolyakLojasiewicz_iff]

/-- Equivalence between the unscaled `μ * f x ≤ ‖g x‖ ^ 2` convention and
`IsPolyakLojasiewiczOn (μ / 2) 0 S f g`. -/
theorem isPolyakLojasiewiczOn_half_iff {μ : ℝ} {S : Set E} {f : E → ℝ} {g : E → E} :
    (0 < μ ∧ ∀ x ∈ S, 0 ≤ f x ∧ μ * f x ≤ ‖g x‖ ^ 2) ↔
      IsPolyakLojasiewiczOn (μ / 2) 0 S f g := by
  rw [isPolyakLojasiewiczOn_iff]
  refine and_congr (by constructor <;> intro h <;> linarith) (forall₂_congr fun x _ ↦ ?_)
  rw [sub_zero, show 2 * (μ / 2) * f x = μ * f x by ring]

end LocalPL

/-! ### Smoothness self-bounding and calculus -/

section SmoothnessCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Self-bounding gradient inequality `‖g x‖ ^ 2 ≤ 2 * β * f x` for globally nonnegative
`β`-smooth functions, valid for all `0 ≤ β` including `β = 0`. -/
theorem norm_grad_sq_le_two_mul_of_nonneg {β : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad β f g) (hf_nonneg : ∀ x : E, 0 ≤ f x) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * β * f x := by
  rcases h.nonneg.eq_or_lt with hβ0 | hβpos
  · rw [← hβ0, mul_zero, zero_mul]
    by_contra! hpos
    have hg_ne : ‖g x‖ ^ 2 ≠ 0 := hpos.ne'
    set t : ℝ := (f x + 1) / ‖g x‖ ^ 2
    have hdesc := h.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← hβ0, zero_div, zero_mul, add_zero] at hdesc
    have ht_mul : t * ‖g x‖ ^ 2 = f x + 1 := div_mul_cancel₀ _ hg_ne
    linarith [hf_nonneg (x - t • g x)]
  · simpa only [sub_zero] using TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hβpos
      (h.apply_le_add_inner_add_div_norm_sq x) hf_nonneg

/-- Second-order Fréchet derivative criterion for `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_of_hasFDerivAt_grad {β : ℝ} {f : E → ℝ} {g : E → E}
    {H : E → E →L[ℝ] E} (hβ : 0 ≤ β) (hf : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x : E, HasFDerivAt g (H x) x) (hH : ∀ x : E, ‖H x‖ ≤ β) :
    TauCeti.HasLipschitzGrad β f g := by
  refine ⟨hβ, hf, fun x y ↦ ?_⟩
  have hbound : ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ g z‖ ≤ β := fun z _ ↦ by
    rw [(hg z).fderiv]; exact hH z
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ (hg z).differentiableAt)
    hbound convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- Pairwise sum rule for `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_add {β₁ β₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad β₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad β₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (β₁ + β₂) (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (h₁.hasFDerivAt x).add (h₂.hasFDerivAt x); rwa [← map_add (innerSL ℝ)] at hd
  · calc ‖(g₁ + g₂) x - (g₁ + g₂) y‖
        = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by simp only [Pi.add_apply]; congr 1; abel
      _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ β₁ * ‖x - y‖ + β₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (β₁ + β₂) * ‖x - y‖ := by ring

/-- Finite-sum rule for `TauCeti.HasLipschitzGrad` over `Finset`. -/
theorem hasLipschitzGrad_sum {ι : Type*} (s : Finset ι) {β : ι → ℝ} {f : ι → E → ℝ}
    {g : ι → E → E} (h : ∀ i ∈ s, TauCeti.HasLipschitzGrad (β i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (∑ i ∈ s, β i) (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  refine ⟨Finset.sum_nonneg fun i hi ↦ (h i hi).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := HasFDerivAt.fun_sum fun i hi ↦ (h i hi).hasFDerivAt x
    rwa [← map_sum (innerSL ℝ)] at hd
  · calc ‖(∑ i ∈ s, g i x) - (∑ i ∈ s, g i y)‖
        = ‖∑ i ∈ s, (g i x - g i y)‖ := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, β i * ‖x - y‖ := Finset.sum_le_sum fun i hi ↦ (h i hi).lipschitz x y
      _ = (∑ i ∈ s, β i) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm

/-- Constant-smoothness `Finset` sum rule for `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_const_sum {ι : Type*} (s : Finset ι) {β : ℝ} {f : ι → E → ℝ}
    {g : ι → E → E} (h : ∀ i ∈ s, TauCeti.HasLipschitzGrad β (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((s.card : ℝ) * β)
      (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using hasLipschitzGrad_sum s (β := fun _ ↦ β) h

/-- Constant-smoothness `Fintype` sum rule for `TauCeti.HasLipschitzGrad`. -/
theorem hasLipschitzGrad_fintype_const_sum {ι : Type*} [Fintype ι] {β : ℝ} {f : ι → E → ℝ}
    {g : ι → E → E} (h : ∀ i : ι, TauCeti.HasLipschitzGrad β (f i) (g i)) :
    TauCeti.HasLipschitzGrad ((Fintype.card ι : ℝ) * β)
      (fun x ↦ ∑ i : ι, f i x) (fun x ↦ ∑ i : ι, g i x) := by
  simpa only [Finset.card_univ] using hasLipschitzGrad_const_sum Finset.univ fun i _ ↦ h i

end SmoothnessCalculus

/-! ### Tangent-kernel lower bounds and gradient-competition sum rules -/

section TangentKernelAndSumRules

/-- Nonlinear least-squares tangent-kernel lower bound: if `r : E → F` has Fréchet derivative
`J x` and `μ * ‖v‖ ^ 2 ≤ ‖(J x).adjoint v‖ ^ 2` on `S`, then `f x = (1 / 2) * ‖r x‖ ^ 2`
has gradient `g x = (J x).adjoint (r x)` and satisfies `IsPolyakLojasiewiczOn μ 0 S f g`. -/
theorem isPolyakLojasiewiczOn_half_norm_sq_of_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : ℝ} {S : Set E} {r : E → F} {J : E → E →L[ℝ] F}
    (hr : ∀ x : E, HasFDerivAt r (J x) x) (hμ : 0 < μ)
    (hJ : ∀ x ∈ S, ∀ v : F, μ * ‖v‖ ^ 2 ≤ ‖(J x).adjoint v‖ ^ 2) :
    (∀ x : E, HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
      (innerSL ℝ ((J x).adjoint (r x))) x) ∧
      IsPolyakLojasiewiczOn μ 0 S (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
        (fun x ↦ (J x).adjoint (r x)) := by
  refine ⟨fun x ↦ ?_, ⟨hμ, fun x hx ↦ ⟨by positivity, ?_⟩⟩⟩
  · have hcomp := ((hasStrictFDerivAt_norm_sq (r x)).hasFDerivAt.comp x (hr x)).const_mul
      (1 / 2 : ℝ)
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      nsmul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    ring
  · rw [sub_zero, show 2 * μ * ((1 / 2 : ℝ) * ‖r x‖ ^ 2) = μ * ‖r x‖ ^ 2 by ring]
    exact hJ x hx (r x)

/-- Orthogonal block-sum tangent-kernel lower bound: if `J x = J₁ x + J₂ x` on a Hilbert space
`E` with `0 ≤ ⟪(J₁ x).adjoint v, (J₂ x).adjoint v⟫` and `μ * ‖v‖ ^ 2 ≤ ‖(J₁ x).adjoint v‖ ^ 2`
on `S`, then `f x = (1 / 2) * ‖r x‖ ^ 2` satisfies `IsPolyakLojasiewiczOn μ 0 S f g` for
`g x = (J x).adjoint (r x)`. -/
theorem isPolyakLojasiewiczOn_half_norm_sq_of_subspace_adjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : ℝ} {S : Set E} {r : E → F} {J J₁ J₂ : E → E →L[ℝ] F}
    (hr : ∀ x : E, HasFDerivAt r (J x) x) (hsum : ∀ x ∈ S, J x = J₁ x + J₂ x)
    (horth : ∀ x ∈ S, ∀ v : F, 0 ≤ ⟪(J₁ x).adjoint v, (J₂ x).adjoint v⟫)
    (hμ : 0 < μ) (hJ₁ : ∀ x ∈ S, ∀ v : F, μ * ‖v‖ ^ 2 ≤ ‖(J₁ x).adjoint v‖ ^ 2) :
    (∀ x : E, HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
      (innerSL ℝ ((J x).adjoint (r x))) x) ∧
      IsPolyakLojasiewiczOn μ 0 S (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
        (fun x ↦ (J x).adjoint (r x)) := by
  refine isPolyakLojasiewiczOn_half_norm_sq_of_adjoint hr hμ fun x hx v ↦ ?_
  rw [hsum x hx, map_add, add_apply, norm_add_sq_real]
  linarith [hJ₁ x hx v, horth x hx v, sq_nonneg ‖(J₂ x).adjoint v‖]

/-- Block-augmented `L²`-product tangent-kernel lower bound: when `E = WithLp 2 (E₁ × E₂)` and
`J x = (J₁ x).coprod (J₂ x) ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : ...)` with
`μ * ‖v‖ ^ 2 ≤ ‖(J₁ x).adjoint v‖ ^ 2` on `S`, `f x = (1 / 2) * ‖r x‖ ^ 2` satisfies
`IsPolyakLojasiewiczOn μ 0 S f g` for `g x = (J x).adjoint (r x)`. -/
theorem isPolyakLojasiewiczOn_half_norm_sq_of_fst_adjoint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : ℝ} {S : Set (WithLp 2 (E₁ × E₂))} {r : WithLp 2 (E₁ × E₂) → F}
    {J₁ : WithLp 2 (E₁ × E₂) → E₁ →L[ℝ] F} {J₂ : WithLp 2 (E₁ × E₂) → E₂ →L[ℝ] F}
    (hr : ∀ x, HasFDerivAt r
      ((J₁ x).coprod (J₂ x) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ :
          WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)) x)
    (hμ : 0 < μ) (hJ₁ : ∀ x ∈ S, ∀ v : F, μ * ‖v‖ ^ 2 ≤ ‖(J₁ x).adjoint v‖ ^ 2) :
    (∀ x, HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
      (innerSL ℝ (((J₁ x).coprod (J₂ x) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ :
          WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)).adjoint (r x))) x) ∧
      IsPolyakLojasiewiczOn μ 0 S (fun y ↦ (1 / 2 : ℝ) * ‖r y‖ ^ 2)
        (fun x ↦ ((J₁ x).coprod (J₂ x) ∘L
          (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ :
            WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)).adjoint (r x)) := by
  let inlL : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ E₁ E₂
  let inrL : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ E₁ E₂
  have hinl : ∀ w₁ u, ⟪inlL w₁, u⟫ = ⟪w₁, WithLp.fstL 2 ℝ E₁ E₂ u⟫ :=
    fun w₁ u ↦ by simp [inlL, WithLp.prod_inner_apply]
  have hinr : ∀ w₂ u, ⟪inrL w₂, u⟫ = ⟪w₂, WithLp.sndL 2 ℝ E₁ E₂ u⟫ :=
    fun w₂ u ↦ by simp [inrL, WithLp.prod_inner_apply]
  have hadj₁ : (WithLp.fstL 2 ℝ E₁ E₂).adjoint = inlL :=
    ((ContinuousLinearMap.eq_adjoint_iff inlL (WithLp.fstL 2 ℝ E₁ E₂)).2 hinl).symm
  have hadj₂ : (WithLp.sndL 2 ℝ E₁ E₂).adjoint = inrL :=
    ((ContinuousLinearMap.eq_adjoint_iff inrL (WithLp.sndL 2 ℝ E₁ E₂)).2 hinr).symm
  refine isPolyakLojasiewiczOn_half_norm_sq_of_subspace_adjoint
    (J₁ := fun x ↦ J₁ x ∘L WithLp.fstL 2 ℝ E₁ E₂)
    (J₂ := fun x ↦ J₂ x ∘L WithLp.sndL 2 ℝ E₁ E₂) hr ?_ ?_ hμ ?_
  · exact fun x _ ↦ by ext u; simp [ContinuousLinearMap.coprod_apply]
  · intro x _ v
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj₁, hadj₂]
    simp [inlL, inrL, WithLp.prod_inner_apply]
  · intro x hx v
    rw [ContinuousLinearMap.adjoint_comp, hadj₁, ContinuousLinearMap.comp_apply]
    simpa [inlL] using hJ₁ x hx v

/-- Gradient-competition sum rule for `IsPolyakLojasiewiczOn` under an explicit inner-product
lower bound `-(μ - μBar) * (f₁ x + f₂ x) ≤ ⟪g₁ x, g₂ x⟫` on `S`. -/
theorem isPolyakLojasiewiczOn_add_of_inner_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ₁ μ₂ μ μBar : ℝ} {S : Set E} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : IsPolyakLojasiewiczOn μ₁ 0 S f₁ g₁) (h₂ : IsPolyakLojasiewiczOn μ₂ 0 S f₂ g₂)
    (hμ : μ ≤ min μ₁ μ₂) (hμBar : 0 < μBar)
    (hinner : ∀ x ∈ S, -(μ - μBar) * (f₁ x + f₂ x) ≤ ⟪g₁ x, g₂ x⟫) :
    IsPolyakLojasiewiczOn μBar 0 S (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨hμBar, fun x hx ↦ ⟨add_nonneg (h₁.le_apply hx) (h₂.le_apply hx), ?_⟩⟩
  have hle₁ : 2 * μ * f₁ x ≤ ‖g₁ x‖ ^ 2 := by
    have hpl₁ := h₁.two_mul_sub_le_norm_sq hx
    rw [sub_zero] at hpl₁
    exact (mul_le_mul_of_nonneg_right (by linarith [le_min_iff.1 hμ])
      (h₁.le_apply hx)).trans hpl₁
  have hle₂ : 2 * μ * f₂ x ≤ ‖g₂ x‖ ^ 2 := by
    have hpl₂ := h₂.two_mul_sub_le_norm_sq hx
    rw [sub_zero] at hpl₂
    exact (mul_le_mul_of_nonneg_right (by linarith [le_min_iff.1 hμ])
      (h₂.le_apply hx)).trans hpl₂
  have hin := hinner x hx
  rw [Pi.add_apply, Pi.add_apply, sub_zero, norm_add_sq_real]
  linarith

/-- Compact-domain gradient-competition sum rule: on a nonempty compact set `K`, strict
pointwise alignment `-μ * (f₁ x + f₂ x) < ⟪g₁ x, g₂ x⟫` with `0 < f₁ x + f₂ x` yields
`μBar ∈ Set.Ioc 0 μ` such that `IsPolyakLojasiewiczOn μBar 0 K (f₁ + f₂) (g₁ + g₂)`. -/
theorem exists_isPolyakLojasiewiczOn_add_of_compact_gt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ₁ μ₂ μ : ℝ} {K : Set E} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (hK : IsCompact K) (hne : K.Nonempty)
    (h₁ : IsPolyakLojasiewiczOn μ₁ 0 K f₁ g₁) (h₂ : IsPolyakLojasiewiczOn μ₂ 0 K f₂ g₂)
    (hμ_pos : 0 < μ) (hμ : μ ≤ min μ₁ μ₂)
    (hf₁ : ContinuousOn f₁ K) (hf₂ : ContinuousOn f₂ K)
    (hg₁ : ContinuousOn g₁ K) (hg₂ : ContinuousOn g₂ K)
    (hpos : ∀ x ∈ K, 0 < f₁ x + f₂ x)
    (hgt : ∀ x ∈ K, -μ * (f₁ x + f₂ x) < ⟪g₁ x, g₂ x⟫) :
    ∃ μBar ∈ Set.Ioc 0 μ, IsPolyakLojasiewiczOn μBar 0 K (f₁ + f₂) (g₁ + g₂) := by
  let φ : E → ℝ := fun x ↦ ⟪g₁ x, g₂ x⟫ / (f₁ x + f₂ x)
  have hφ_cont : ContinuousOn φ K :=
    (hg₁.inner hg₂).div (hf₁.add hf₂) fun x hx ↦ (hpos x hx).ne'
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hφ_cont
  have hx₀_pos : 0 < f₁ x₀ + f₂ x₀ := hpos x₀ hx₀
  have hlt_ratio : -μ < φ x₀ := (lt_div_iff₀ hx₀_pos).2 (hgt x₀ hx₀)
  set μBar : ℝ := min μ (μ + φ x₀)
  have hμBar_pos : 0 < μBar := lt_min hμ_pos (by linarith)
  have hμBar_le : μBar ≤ μ := min_le_left _ _
  refine ⟨μBar, ⟨hμBar_pos, hμBar_le⟩,
    isPolyakLojasiewiczOn_add_of_inner_ge h₁ h₂ hμ hμBar_pos fun x hx ↦ ?_⟩
  have hx_pos : 0 < f₁ x + f₂ x := hpos x hx
  have hratio : -(μ - μBar) ≤ ⟪g₁ x, g₂ x⟫ / (f₁ x + f₂ x) := by
    have h1 : -(μ - μBar) ≤ φ x₀ := by linarith [min_le_right μ (μ + φ x₀)]
    exact h1.trans (hmin hx)
  exact (le_div_iff₀ hx_pos).1 hratio

end TangentKernelAndSumRules

/-! ### Finite-sample SGD measure, iterates, and closed-ball retention -/

section SGDDefs

/-- Uniform probability measure on `Fin N` for `[NeZero N]`. -/
noncomputable def uniformFinMeasure (N : ℕ) [NeZero N] : Measure (Fin N) :=
  (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (ENNReal.natCast_ne_top N))).toMeasure

/-- Defining formula for `Optimization.uniformFinMeasure`. -/
theorem uniformFinMeasure_def (N : ℕ) [NeZero N] :
    uniformFinMeasure N =
      (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
          (ENNReal.natCast_ne_top N))).toMeasure := rfl

instance instIsProbabilityMeasureUniformFinMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformFinMeasure N) := by
  rw [uniformFinMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Singleton mass of `Optimization.uniformFinMeasure`. -/
@[simp, grind =]
theorem uniformFinMeasure_apply_singleton (N : ℕ) [NeZero N] (k : Fin N) :
    uniformFinMeasure N {k} = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    PMF.ofFintype_apply]

/-- Integral against `Optimization.uniformFinMeasure` is the uniform average over `Fin N`. -/
theorem integral_uniformFinMeasure (N : ℕ) [NeZero N] (φ : Fin N → ℝ) :
    ∫ k, φ k ∂(uniformFinMeasure N) = (N : ℝ)⁻¹ * ∑ k : Fin N, φ k := by
  rw [uniformFinMeasure_def, PMF.integral_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PMF.ofFintype_apply, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Countable i.i.d. product probability measure on `ℕ → Fin N` for SGD index trajectories. -/
noncomputable def sgdPathMeasure (N : ℕ) [NeZero N] : Measure (ℕ → Fin N) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N)

/-- Defining formula for `Optimization.sgdPathMeasure`. -/
theorem sgdPathMeasure_def (N : ℕ) [NeZero N] :
    sgdPathMeasure N = Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure N) := rfl

instance instIsProbabilityMeasureSgdPathMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (sgdPathMeasure N) := by
  rw [sgdPathMeasure_def]
  infer_instance

/-- Stochastic gradient descent iterate sequence `θ_{k+1} = θ_k - η • g_{ω_k}(θ_k)` from `θ₀`. -/
def sgdIter {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (g : Fin N → E → E) (η : ℝ) (θ₀ : E) (ω : ℕ → Fin N) : ℕ → E
  | 0 => θ₀
  | k + 1 => sgdIter g η θ₀ ω k - η • g (ω k) (sgdIter g η θ₀ ω k)

/-- Initial SGD iterate `sgdIter g η θ₀ ω 0 = θ₀`. -/
@[simp, grind =]
theorem sgdIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (g : Fin N → E → E) (η : ℝ) (θ₀ : E) (ω : ℕ → Fin N) : sgdIter g η θ₀ ω 0 = θ₀ := rfl

/-- Successor SGD iterate `sgdIter g η θ₀ ω (k + 1)`. -/
@[simp, grind =]
theorem sgdIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (g : Fin N → E → E) (η : ℝ) (θ₀ : E) (ω : ℕ → Fin N) (k : ℕ) :
    sgdIter g η θ₀ ω (k + 1) = sgdIter g η θ₀ ω k - η • g (ω k) (sgdIter g η θ₀ ω k) := rfl

private theorem sgdIter_eq_of_prefix {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (g : Fin N → E → E) (η : ℝ) (θ₀ : E) {ω₁ ω₂ : ℕ → Fin N} {k : ℕ}
    (h : ∀ j < k, ω₁ j = ω₂ j) : sgdIter g η θ₀ ω₁ k = sgdIter g η θ₀ ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sgdIter_succ, sgdIter_succ, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h k (Nat.lt_succ_self k)]

/-- Event `{ω | ∀ k ≤ n, sgdIter g η θ₀ ω k ∈ Metric.closedBall θ₀ R}` that the SGD trajectory
remains inside `Metric.closedBall θ₀ R` through step `n`. -/
def inBallUntil {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) (n : ℕ) : Set (ℕ → Fin N) :=
  {ω | ∀ k ≤ n, sgdIter g η θ₀ ω k ∈ Metric.closedBall θ₀ R}

/-- Defining formula for `Optimization.inBallUntil`. -/
theorem inBallUntil_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) (n : ℕ) :
    inBallUntil θ₀ R g η n = {ω | ∀ k ≤ n, sgdIter g η θ₀ ω k ∈ Metric.closedBall θ₀ R} := rfl

/-- Membership characterization for `Optimization.inBallUntil`. -/
@[simp, grind =]
theorem mem_inBallUntil {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {θ₀ : E} {R : ℝ} {g : Fin N → E → E} {η : ℝ} {n : ℕ} {ω : ℕ → Fin N} :
    ω ∈ inBallUntil θ₀ R g η n ↔ ∀ k ≤ n, sgdIter g η θ₀ ω k ∈ Metric.closedBall θ₀ R := Iff.rfl

/-- At step `0`, `inBallUntil θ₀ R g η 0 = Set.univ` whenever `0 ≤ R`. -/
theorem inBallUntil_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {θ₀ : E} {R : ℝ} (hR : 0 ≤ R) (g : Fin N → E → E) (η : ℝ) :
    inBallUntil θ₀ R g η 0 = Set.univ := by ext ω; simp [hR]

/-- Successor decomposition of `inBallUntil`. -/
theorem inBallUntil_succ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) (n : ℕ) :
    inBallUntil θ₀ R g η (n + 1) =
      inBallUntil θ₀ R g η n ∩ {ω | sgdIter g η θ₀ ω (n + 1) ∈ Metric.closedBall θ₀ R} := by
  ext ω
  simp only [mem_inBallUntil, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩, ?_⟩
  rintro ⟨h1, h2⟩ k hk
  rcases Nat.of_le_succ hk with hk | rfl
  · exact h1 k hk
  · exact h2

/-- Antitonicity of `inBallUntil` in the horizon `m ≤ n`. -/
theorem inBallUntil_antitone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    inBallUntil θ₀ R g η n ⊆ inBallUntil θ₀ R g η m := fun _ hω k hk ↦ hω k (hk.trans hmn)

private theorem mem_inBallUntil_iff_of_prefix
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) {ω₁ ω₂ : ℕ → Fin N} {n : ℕ}
    (h : ∀ j < n, ω₁ j = ω₂ j) :
    ω₁ ∈ inBallUntil θ₀ R g η n ↔ ω₂ ∈ inBallUntil θ₀ R g η n :=
  forall₂_congr fun k hk ↦ by rw [sgdIter_eq_of_prefix g η θ₀ fun j hj ↦ h j (hj.trans_le hk)]

end SGDDefs

/-! ### Finite-prefix product-measure integration helpers -/

section PrefixIntegration

private def finRangeEquiv (n : ℕ) : Fin n ≃ Finset.range n where
  toFun i := ⟨i.val, Finset.mem_range.2 i.isLt⟩
  invFun j := ⟨j.val, Finset.mem_range.1 j.property⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def prefixProj (N n : ℕ) : (ℕ → Fin N) → (Fin n → Fin N) := fun ω i ↦ ω i.val

private def extendPrefix (N : ℕ) [NeZero N] (n : ℕ) (σ : Fin n → Fin N) : ℕ → Fin N :=
  fun k ↦ if h : k < n then σ ⟨k, h⟩ else 0

private lemma measurePreserving_prefixProj (N : ℕ) [NeZero N] (n : ℕ) :
    MeasurePreserving (prefixProj N n) (sgdPathMeasure N)
      (Measure.pi (fun _ : Fin n ↦ uniformFinMeasure N)) := by
  have h1 : MeasurePreserving (Finset.range n).restrict (sgdPathMeasure N)
      (Measure.pi (fun _ : Finset.range n ↦ uniformFinMeasure N)) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Finset.range n ↦ Fin N) (finRangeEquiv n)).symm
      (Measure.pi (fun _ : Finset.range n ↦ uniformFinMeasure N))
      (Measure.pi (fun _ : Fin n ↦ uniformFinMeasure N)) :=
    (measurePreserving_piCongrLeft (fun _ : Finset.range n ↦ uniformFinMeasure N)
      (finRangeEquiv n)).symm
  exact ⟨Measurable.of_eval fun k ↦ measurable_pi_apply k.val, (h2.comp h1).map_eq⟩

private lemma extendPrefix_prefixProj_eq {N : ℕ} [NeZero N] {n : ℕ}
    {Φ : (ℕ → Fin N) → ℝ} (hΦ : ∀ ω₁ ω₂, (∀ k < n, ω₁ k = ω₂ k) → Φ ω₁ = Φ ω₂)
    (ω : ℕ → Fin N) : Φ (extendPrefix N n (prefixProj N n ω)) = Φ ω :=
  hΦ _ _ fun k hk ↦ by simp [extendPrefix, prefixProj, hk]

private lemma integrable_sgdPathMeasure_of_prefix {N : ℕ} [NeZero N] (n : ℕ)
    {Φ : (ℕ → Fin N) → ℝ} (hΦ : ∀ ω₁ ω₂, (∀ k < n, ω₁ k = ω₂ k) → Φ ω₁ = Φ ω₂) :
    Integrable Φ (sgdPathMeasure N) := by
  have hmp := measurePreserving_prefixProj N n
  have hfin : Integrable (fun σ : Fin n → Fin N ↦ Φ (extendPrefix N n σ))
      ((sgdPathMeasure N).map (prefixProj N n)) := hmp.map_eq ▸ .of_finite
  have hint := (integrable_map_measure hfin.aestronglyMeasurable hmp.measurable.aemeasurable).1 hfin
  exact hint.congr (ae_of_all _ fun ω ↦ extendPrefix_prefixProj_eq hΦ ω)

private lemma integral_sgdPathMeasure_eq_piFin {N : ℕ} [NeZero N] (n : ℕ)
    {Φ : (ℕ → Fin N) → ℝ} (hΦ : ∀ ω₁ ω₂, (∀ k < n, ω₁ k = ω₂ k) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω ∂sgdPathMeasure N =
      ∫ σ : Fin n → Fin N, Φ (extendPrefix N n σ)
        ∂Measure.pi (fun _ : Fin n ↦ uniformFinMeasure N) := by
  have hmp := measurePreserving_prefixProj N n
  have hfin : Integrable (fun σ : Fin n → Fin N ↦ Φ (extendPrefix N n σ))
      (Measure.pi (fun _ : Fin n ↦ uniformFinMeasure N)) := .of_finite
  rw [← hmp.map_eq] at hfin ⊢
  rw [integral_map hmp.measurable.aemeasurable hfin.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (extendPrefix_prefixProj_eq hΦ ω).symm)

private lemma extendPrefix_succ_snoc_eq {N : ℕ} [NeZero N] (n : ℕ)
    (σ : Fin n → Fin N) (i : Fin N) (k : ℕ) (hk : k < n + 1) :
    extendPrefix N (n + 1)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin N) (Fin.last n)).symm
        (i, σ)) k = Function.update (extendPrefix N n σ) n i k := by
  simp only [extendPrefix, dite_eq_left hk, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkn | hkn
  · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (Fin.last n).succAbove ⟨k, hkn⟩ := by ext; simp
    rw [hcast, Fin.insertNth_apply_succAbove]
    simp [Function.update, extendPrefix, hkn, hkn.ne]
  · subst hkn
    rw [show (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.insertNth_apply_same]
    simp [Function.update]

private lemma integral_sgdPathMeasure_succ {N : ℕ} [NeZero N] (n : ℕ)
    (Φ : (ℕ → Fin N) → ℝ) (hΦ : ∀ ω₁ ω₂, (∀ k < n + 1, ω₁ k = ω₂ k) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω ∂sgdPathMeasure N =
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Φ (Function.update ω n i)) ∂sgdPathMeasure N := by
  let Ψ : (ℕ → Fin N) → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Φ (Function.update ω n i)
  have hΨ : ∀ ω₁ ω₂, (∀ k < n, ω₁ k = ω₂ k) → Ψ ω₁ = Ψ ω₂ := by
    intro ω₁ ω₂ hω; dsimp only [Ψ]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ hΦ _ _ fun k hk ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkn | rfl
    · simp [Function.update, hkn.ne, hω k hkn]
    · simp [Function.update]
  rw [integral_sgdPathMeasure_eq_piFin (n + 1) hΦ, integral_sgdPathMeasure_eq_piFin n hΨ]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ uniformFinMeasure N)
    (Fin.last n)
  rw [← hmp.symm.integral_comp' (fun τ ↦ Φ (extendPrefix N (n + 1) τ)),
    integral_prod_symm _ .of_finite]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  dsimp only; rw [integral_uniformFinMeasure N]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hΦ _ _ (extendPrefix_succ_snoc_eq n σ i)

private lemma indicator_eq_of_iff {α : Type*} {s t : Set α} {f g : α → ℝ} {a b : α}
    (hst : a ∈ s ↔ b ∈ t) (hfg : b ∈ t → f a = g b) : s.indicator f a = t.indicator g b := by
  by_cases ha : a ∈ s
  · have hb : b ∈ t := hst.1 ha; rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, hfg hb]
  · have hb : b ∉ t := fun h ↦ ha (hst.2 h)
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]

/-- Measurability of `Optimization.inBallUntil θ₀ R g η n` under `Optimization.sgdPathMeasure N`. -/
@[measurability]
theorem measurableSet_inBallUntil {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} [NeZero N] (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) (n : ℕ) :
    MeasurableSet (inBallUntil θ₀ R g η n) := by
  rw [show inBallUntil θ₀ R g η n =
      (prefixProj N n) ⁻¹' {σ : Fin n → Fin N | extendPrefix N n σ ∈ inBallUntil θ₀ R g η n} from
    Set.ext fun _ ↦ (mem_inBallUntil_iff_of_prefix θ₀ R g η
      fun k hk ↦ by simp [extendPrefix, prefixProj, hk]).symm]
  exact (Set.toFinite _).measurableSet.preimage
      (Measurable.of_eval fun k ↦ measurable_pi_apply k.val)

end PrefixIntegration

/-! ### Local Polyak–Łojasiewicz SGD convergence and ball retention -/

section SGDConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compatibility bound `μ ≤ N * β` whenever `∑ i, f i θ` is locally `μ`-PL on
`Metric.closedBall θ₀ R`, each `f i` is nonnegative and `β`-smooth, and `∑ i, f i` is not
identically zero on `Metric.closedBall θ₀ R`. -/
theorem le_card_mul_of_isPolyakLojasiewiczOn {N : ℕ}
    {β μ R : ℝ} {θ₀ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hPL : IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun θ ↦ ∑ i : Fin N, f i θ) (fun θ ↦ ∑ i : Fin N, g i θ))
    (hne : ∃ θ ∈ Metric.closedBall θ₀ R, ∑ i : Fin N, f i θ ≠ 0) :
    μ ≤ (N : ℝ) * β := by
  obtain ⟨θ, hθ_ball, hθ_ne⟩ := hne
  have hF_smooth : TauCeti.HasLipschitzGrad ((N : ℝ) * β)
      (fun x ↦ ∑ i : Fin N, f i x) (fun x ↦ ∑ i : Fin N, g i x) := by
    simpa only [Fintype.card_fin] using hasLipschitzGrad_fintype_const_sum hf_smooth
  have hF_nonneg : ∀ x : E, 0 ≤ ∑ i : Fin N, f i x :=
    fun x ↦ Finset.sum_nonneg fun i _ ↦ hf_nonneg i x
  have hF_pos : 0 < ∑ i : Fin N, f i θ := lt_of_le_of_ne (hF_nonneg θ) (Ne.symm hθ_ne)
  have hpl_le := hPL.two_mul_sub_le_norm_sq hθ_ball
  rw [sub_zero] at hpl_le
  have hself := norm_grad_sq_le_two_mul_of_nonneg hF_smooth hF_nonneg θ
  have hmul : 2 * μ * (∑ i : Fin N, f i θ) ≤ 2 * ((N : ℝ) * β) * (∑ i : Fin N, f i θ) :=
    hpl_le.trans hself
  have hle : 2 * μ ≤ 2 * ((N : ℝ) * β) := le_of_mul_le_mul_right hmul hF_pos
  linarith

private lemma one_sub_mu_mul_eta_div_nonneg {N : ℕ} [NeZero N] {β μ η : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ ≤ (N : ℝ) * β)
    (hη_le : η ≤ μ / ((N : ℝ) ^ 2 * β ^ 2)) :
    0 ≤ 1 - μ * η / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hden_pos : 0 < (N : ℝ) ^ 2 * β ^ 2 := by positivity
  have h1 : μ * η / (N : ℝ) ≤ μ ^ 2 / ((N : ℝ) ^ 3 * β ^ 2) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hμ.le) hN_pos.le).trans_eq
      (by ring)
  have h3 : μ ^ 2 ≤ ((N : ℝ) * β) ^ 2 := sq_le_sq' (by linarith [mul_pos hN_pos hβ]) hμβ
  have h4 : ((N : ℝ) * β) ^ 2 ≤ (N : ℝ) ^ 3 * β ^ 2 := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
    nlinarith [sq_nonneg β, sq_nonneg (N : ℝ)]
  have h5 : μ ^ 2 / ((N : ℝ) ^ 3 * β ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (h3.trans h4)
  linarith

private lemma expected_sgdStep_sum_le {N : ℕ} [NeZero N]
    {β μ R η : ℝ} {θ₀ θ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hf_nonneg : ∀ i : Fin N, ∀ x : E, 0 ≤ f i x)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hPL : IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun x ↦ ∑ i : Fin N, f i x) (fun x ↦ ∑ i : Fin N, g i x))
    (hθ : θ ∈ Metric.closedBall θ₀ R)
    (hη_pos : 0 < η) (hη_le : η ≤ μ / ((N : ℝ) ^ 2 * β ^ 2)) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, f j (θ - η • g i θ) ≤
      (1 - μ * η / (N : ℝ)) * ∑ j : Fin N, f j θ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let F : E → ℝ := fun x ↦ ∑ j : Fin N, f j x
  let G : E → E := fun x ↦ ∑ j : Fin N, g j x
  have hF_smooth : TauCeti.HasLipschitzGrad ((N : ℝ) * β) F G := by
    simpa only [Fintype.card_fin] using hasLipschitzGrad_fintype_const_sum hf_smooth
  have hstep : ∀ i : Fin N,
      F (θ - η • g i θ) ≤ F θ - η * ⟪G θ, g i θ⟫ + ((N : ℝ) * β * η ^ 2 / 2) * ‖g i θ‖ ^ 2 := by
    intro i
    have hd := hF_smooth.apply_le_add_inner_add_div_norm_sq θ (θ - η • g i θ)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hd
    linarith
  have hsum_step : ∑ i : Fin N, F (θ - η • g i θ) ≤
      (N : ℝ) * F θ - η * ‖G θ‖ ^ 2 + ((N : ℝ) * β * η ^ 2 / 2) * ∑ i : Fin N, ‖g i θ‖ ^ 2 := by
    calc ∑ i : Fin N, F (θ - η • g i θ)
        ≤ ∑ i : Fin N, (F θ - η * ⟪G θ, g i θ⟫ + ((N : ℝ) * β * η ^ 2 / 2) * ‖g i θ‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (∑ _i : Fin N, F θ) - η * (∑ i : Fin N, ⟪G θ, g i θ⟫) +
            ((N : ℝ) * β * η ^ 2 / 2) * ∑ i : Fin N, ‖g i θ‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (N : ℝ) * F θ - η * ‖G θ‖ ^ 2 +
            ((N : ℝ) * β * η ^ 2 / 2) * ∑ i : Fin N, ‖g i θ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← inner_sum, real_inner_self_eq_norm_sq]
  have hgrad_sq : ∑ i : Fin N, ‖g i θ‖ ^ 2 ≤ 2 * β * F θ := by
    calc ∑ i : Fin N, ‖g i θ‖ ^ 2
        ≤ ∑ i : Fin N, 2 * β * f i θ := Finset.sum_le_sum fun i _ ↦
          norm_grad_sq_le_two_mul_of_nonneg (hf_smooth i) (hf_nonneg i) θ
      _ = 2 * β * F θ := (Finset.mul_sum _ _ _).symm
  have hpl := hPL.two_mul_sub_le_norm_sq hθ
  rw [sub_zero] at hpl
  have hsum_le : ∑ i : Fin N, F (θ - η • g i θ) ≤
      ((N : ℝ) - 2 * μ * η + (N : ℝ) * β ^ 2 * η ^ 2) * F θ := by
    have h1 : ((N : ℝ) * β * η ^ 2 / 2) * ∑ i : Fin N, ‖g i θ‖ ^ 2 ≤
        (N : ℝ) * β ^ 2 * η ^ 2 * F θ :=
      (mul_le_mul_of_nonneg_left hgrad_sq (by positivity)).trans_eq (by ring)
    have h2 : η * (2 * μ * F θ) ≤ η * ‖G θ‖ ^ 2 := mul_le_mul_of_nonneg_left hpl hη_pos.le
    linarith
  have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, F (θ - η • g i θ) ≤
      (1 - 2 * μ * η / (N : ℝ) + β ^ 2 * η ^ 2) * F θ := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hN_pos.le)
    refine hmul.trans_eq ?_
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    field_simp
  have hη_bound : β ^ 2 * η ^ 2 ≤ μ * η / (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
    have hN_sq : (N : ℝ) * β ^ 2 ≤ (N : ℝ) ^ 2 * β ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg β)
    have hden_pos : 0 < (N : ℝ) ^ 2 * β ^ 2 := by positivity
    have hmul1 : (N : ℝ) * β ^ 2 * η ≤ μ := by
      calc (N : ℝ) * β ^ 2 * η
          ≤ ((N : ℝ) ^ 2 * β ^ 2) * η := mul_le_mul_of_nonneg_right hN_sq hη_pos.le
        _ ≤ ((N : ℝ) ^ 2 * β ^ 2) * (μ / ((N : ℝ) ^ 2 * β ^ 2)) :=
            mul_le_mul_of_nonneg_left hη_le hden_pos.le
        _ = μ := mul_div_cancel₀ _ hden_pos.ne'
    have hmul2 : β ^ 2 * η ≤ μ / (N : ℝ) := (le_div_iff₀ hN_pos).2 (by linarith)
    calc β ^ 2 * η ^ 2 = (β ^ 2 * η) * η := by ring
      _ ≤ (μ / (N : ℝ)) * η := mul_le_mul_of_nonneg_right hmul2 hη_pos.le
      _ = μ * η / (N : ℝ) := by ring
  have hF_nonneg : 0 ≤ F θ := Finset.sum_nonneg fun j _ ↦ hf_nonneg j θ
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, F (θ - η • g i θ)
      ≤ (1 - 2 * μ * η / (N : ℝ) + β ^ 2 * η ^ 2) * F θ := havg_le
    _ ≤ (1 - 2 * μ * η / (N : ℝ) + μ * η / (N : ℝ)) * F θ :=
        mul_le_mul_of_nonneg_right (by linarith) hF_nonneg
    _ = (1 - μ * η / (N : ℝ)) * F θ := by ring

private lemma integrable_indicator_inBallUntil_of_prefix {N : ℕ} [NeZero N]
    (θ₀ : E) (R : ℝ) (g : Fin N → E → E) (η : ℝ) {m k : ℕ} (hmk : m ≤ k)
    {φ : (ℕ → Fin N) → ℝ} (hφ : ∀ ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → φ ω₁ = φ ω₂) :
    Integrable ((inBallUntil θ₀ R g η m).indicator φ) (sgdPathMeasure N) :=
  integrable_sgdPathMeasure_of_prefix k fun ω₁ ω₂ hω ↦
    indicator_eq_of_iff
      (mem_inBallUntil_iff_of_prefix θ₀ R g η fun j hj ↦ hω j (hj.trans_le hmk))
      fun _ ↦ hφ ω₁ ω₂ hω

/-- **Expected objective decay along trajectories retained in `Metric.closedBall θ₀ R`:**
under local `μ`-PL on `Metric.closedBall θ₀ R`, componentwise `β`-smoothness and nonnegativity,
and step size `0 < η ≤ μ / (N^2 * β^2)` (with `μ ≤ N * β`), the contraction factor
`1 - μ * η / N` is nonnegative and `𝔼[1_{A_n} ∑_i f_i(θ_n)] ≤ (1 - μ * η / N)^n ∑_i f_i(θ₀)`. -/
theorem integral_indicator_inBallUntil_le {N : ℕ} [NeZero N]
    {β μ R η : ℝ} {θ₀ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hμ : 0 < μ) (hμβ : μ ≤ (N : ℝ) * β) (hR : 0 ≤ R)
    (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hPL : IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun θ ↦ ∑ i : Fin N, f i θ) (fun θ ↦ ∑ i : Fin N, g i θ))
    (hη_pos : 0 < η) (hη_le : η ≤ μ / ((N : ℝ) ^ 2 * β ^ 2)) :
    0 ≤ 1 - μ * η / (N : ℝ) ∧
      ∀ n : ℕ,
        ∫ ω, (inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ ∑ i : Fin N, f i (sgdIter g η θ₀ ω n)) ω ∂sgdPathMeasure N ≤
          (1 - μ * η / (N : ℝ)) ^ n * ∑ i : Fin N, f i θ₀ := by
  set q : ℝ := 1 - μ * η / (N : ℝ)
  have hq : 0 ≤ q := one_sub_mu_mul_eta_div_nonneg hβ hμ hμβ hη_le
  refine ⟨hq, fun n ↦ ?_⟩
  induction n with
  | zero =>
    rw [inBallUntil_zero hR, Set.indicator_univ]
    simp
  | succ n ih =>
    let F : E → ℝ := fun θ ↦ ∑ i : Fin N, f i θ
    have h_ind_le : ∀ ω,
        (inBallUntil θ₀ R g η (n + 1)).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω ≤
        (inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω :=
      Set.indicator_le_indicator_of_subset (inBallUntil_antitone θ₀ R g η (Nat.le_succ n))
        fun _ ↦ Finset.sum_nonneg fun i _ ↦ hf_nonneg i _
    have hint1 : Integrable
        ((inBallUntil θ₀ R g η (n + 1)).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))))
        (sgdPathMeasure N) :=
      integrable_indicator_inBallUntil_of_prefix θ₀ R g η le_rfl fun _ _ hω ↦ by
        rw [sgdIter_eq_of_prefix g η θ₀ hω]
    have hΦ_pref : ∀ ω₁ ω₂, (∀ k < n + 1, ω₁ k = ω₂ k) →
        (inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω₁ =
        (inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω₂ :=
      fun _ _ hω ↦ indicator_eq_of_iff
        (mem_inBallUntil_iff_of_prefix θ₀ R g η fun j hj ↦ hω j (Nat.lt_succ_of_lt hj))
        fun _ ↦ by rw [sgdIter_eq_of_prefix g η θ₀ hω]
    have hint2 : Integrable
        ((inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))))
        (sgdPathMeasure N) :=
      integrable_sgdPathMeasure_of_prefix (n + 1) hΦ_pref
    have hstep_int :
        ∫ ω, (inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω ∂sgdPathMeasure N =
        ∫ ω, (inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F (sgdIter g η θ₀ ω n - η • g i (sgdIter g η θ₀ ω n)))
          ω ∂sgdPathMeasure N := by
      rw [integral_sgdPathMeasure_succ n _ hΦ_pref]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hupd : ∀ i : Fin N,
          (inBallUntil θ₀ R g η n).indicator
            (fun ω' ↦ F (sgdIter g η θ₀ ω' (n + 1))) (Function.update ω n i) =
          (inBallUntil θ₀ R g η n).indicator
            (fun ω' ↦ F (sgdIter g η θ₀ ω' n - η • g i (sgdIter g η θ₀ ω' n))) ω := by
        intro i
        refine indicator_eq_of_iff
          (mem_inBallUntil_iff_of_prefix θ₀ R g η fun j hj ↦ by simp [Function.update, hj.ne])
          fun _ ↦ ?_
        have hiter : sgdIter g η θ₀ (Function.update ω n i) n = sgdIter g η θ₀ ω n :=
          sgdIter_eq_of_prefix g η θ₀ fun j hj ↦ by simp [Function.update, hj.ne]
        rw [sgdIter_succ, hiter, Function.update_self]
      simp_rw [hupd]
      by_cases hω : ω ∈ inBallUntil θ₀ R g η n
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    have hpt : ∀ ω,
        (inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F (sgdIter g η θ₀ ω n - η • g i (sgdIter g η θ₀ ω n)))
          ω ≤
        q * (inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω n)) ω := by
      intro ω
      by_cases hω : ω ∈ inBallUntil θ₀ R g η n
      · simp only [Set.indicator_of_mem hω]
        exact expected_sgdStep_sum_le hβ hf_nonneg hf_smooth hPL
          (mem_inBallUntil.1 hω n le_rfl) hη_pos hη_le
      · simp only [Set.indicator_of_notMem hω, mul_zero, le_rfl]
    have hint3 : Integrable
        ((inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F (sgdIter g η θ₀ ω n - η • g i (sgdIter g η θ₀ ω n))))
        (sgdPathMeasure N) :=
      integrable_indicator_inBallUntil_of_prefix θ₀ R g η le_rfl
        fun _ _ hω ↦ by rw [sgdIter_eq_of_prefix g η θ₀ hω]
    have hint4 : Integrable
        ((inBallUntil θ₀ R g η n).indicator (fun ω ↦ F (sgdIter g η θ₀ ω n)))
        (sgdPathMeasure N) :=
      integrable_indicator_inBallUntil_of_prefix θ₀ R g η le_rfl
        fun _ _ hω ↦ by rw [sgdIter_eq_of_prefix g η θ₀ hω]
    calc ∫ ω, (inBallUntil θ₀ R g η (n + 1)).indicator
          (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω ∂sgdPathMeasure N
        ≤ ∫ ω, (inBallUntil θ₀ R g η n).indicator
            (fun ω ↦ F (sgdIter g η θ₀ ω (n + 1))) ω ∂sgdPathMeasure N :=
          integral_mono hint1 hint2 h_ind_le
      _ = ∫ ω, (inBallUntil θ₀ R g η n).indicator
            (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
              F (sgdIter g η θ₀ ω n - η • g i (sgdIter g η θ₀ ω n))) ω
            ∂sgdPathMeasure N := hstep_int
      _ ≤ ∫ ω, q * (inBallUntil θ₀ R g η n).indicator
            (fun ω ↦ F (sgdIter g η θ₀ ω n)) ω ∂sgdPathMeasure N :=
          integral_mono hint3 (hint4.const_mul q) hpt
      _ = q * ∫ ω, (inBallUntil θ₀ R g η n).indicator
            (fun ω ↦ F (sgdIter g η θ₀ ω n)) ω ∂sgdPathMeasure N := integral_const_mul _ _
      _ ≤ q * (q ^ n * F θ₀) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * F θ₀ := by ring

/-- Variant of `Optimization.integral_indicator_inBallUntil_le` inferring `μ ≤ N * β`
automatically whenever `∑ i, f i θ₀ ≠ 0`. -/
theorem integral_indicator_inBallUntil_le_of_ne_zero {N : ℕ} [NeZero N]
    {β μ R η : ℝ} {θ₀ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hμ : 0 < μ) (hR : 0 ≤ R)
    (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hPL : IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun θ ↦ ∑ i : Fin N, f i θ) (fun θ ↦ ∑ i : Fin N, g i θ))
    (hη_pos : 0 < η) (hη_le : η ≤ μ / ((N : ℝ) ^ 2 * β ^ 2))
    (h₀ : ∑ i : Fin N, f i θ₀ ≠ 0) :
    0 ≤ 1 - μ * η / (N : ℝ) ∧
      ∀ n : ℕ,
        ∫ ω, (inBallUntil θ₀ R g η n).indicator
          (fun ω ↦ ∑ i : Fin N, f i (sgdIter g η θ₀ ω n)) ω ∂sgdPathMeasure N ≤
          (1 - μ * η / (N : ℝ)) ^ n * ∑ i : Fin N, f i θ₀ :=
  integral_indicator_inBallUntil_le hβ hμ
    (le_card_mul_of_isPolyakLojasiewiczOn hf_nonneg hf_smooth hPL
      ⟨θ₀, Metric.mem_closedBall_self hR, h₀⟩)
    hR hf_nonneg hf_smooth hPL hη_pos hη_le

private lemma sq_integral_le_integral_sq_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Integrable Z P) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P) :
    (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, Z ω ∂P
  have hnonneg : 0 ≤ ∫ ω, ((Z ω ^ 2 - 2 * c * Z ω) + c ^ 2) ∂P :=
    integral_nonneg (by intro ω; change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (Z ω - c)])
  have hadd : ∫ ω, ((Z ω ^ 2 - 2 * c * Z ω) + c ^ 2) ∂P =
      ∫ ω, (Z ω ^ 2 - 2 * c * Z ω) ∂P + ∫ _ : Ω, c ^ 2 ∂P :=
    integral_add (hZ2.sub (hZ.const_mul (2 * c))) (integrable_const (c ^ 2))
  have hsub : ∫ ω, (Z ω ^ 2 - 2 * c * Z ω) ∂P = ∫ ω, Z ω ^ 2 ∂P - ∫ ω, 2 * c * Z ω ∂P :=
    integral_sub hZ2 (hZ.const_mul (2 * c))
  rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ ∫ ω, Z ω ^ 2 ∂P - 2 * c * c + c ^ 2 at hnonneg
  linarith

private lemma avg_norm_grad_le_sqrt {N : ℕ} [NeZero N] {β : ℝ}
    {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i)) (θ : E) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i θ‖ ≤ Real.sqrt (2 * β * ∑ i : Fin N, f i θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hF_nonneg : 0 ≤ ∑ i : Fin N, f i θ := Finset.sum_nonneg fun i _ ↦ hf_nonneg i θ
  have hcs : (∑ i : Fin N, ‖g i θ‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖g i θ‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i ↦ ‖g i θ‖)
  have hgrad_sq : ∑ i : Fin N, ‖g i θ‖ ^ 2 ≤ 2 * β * ∑ i : Fin N, f i θ := by
    calc ∑ i : Fin N, ‖g i θ‖ ^ 2
        ≤ ∑ i : Fin N, 2 * β * f i θ := Finset.sum_le_sum fun i _ ↦
          norm_grad_sq_le_two_mul_of_nonneg (hf_smooth i) (hf_nonneg i) θ
      _ = 2 * β * ∑ i : Fin N, f i θ := (Finset.mul_sum _ _ _).symm
  have hsq : (∑ i : Fin N, ‖g i θ‖) ^ 2 ≤
      ((N : ℝ) * Real.sqrt (2 * β * ∑ i : Fin N, f i θ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (N : ℝ) * ∑ i : Fin N, ‖g i θ‖ ^ 2 ≤ (N : ℝ) * (2 * β * ∑ i : Fin N, f i θ) :=
      mul_le_mul_of_nonneg_left hgrad_sq hN_pos.le
    have h2 : (N : ℝ) * (2 * β * ∑ i : Fin N, f i θ) ≤
        (N : ℝ) ^ 2 * (2 * β * ∑ i : Fin N, f i θ) := by
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * β) hF_nonneg]
    exact hcs.trans (h1.trans h2)
  have hle : ∑ i : Fin N, ‖g i θ‖ ≤ (N : ℝ) * Real.sqrt (2 * β * ∑ i : Fin N, f i θ) :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hN_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul

private lemma integral_sgdStepNorm_indicator_le {N : ℕ} [NeZero N]
    {β R η q : ℝ} {θ₀ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hη_pos : 0 < η) (hq_nonneg : 0 ≤ q)
    (hdecay : ∀ j : ℕ,
      ∫ ω, (inBallUntil θ₀ R g η j).indicator
        (fun ω' ↦ ∑ i : Fin N, f i (sgdIter g η θ₀ ω' j)) ω ∂sgdPathMeasure N ≤
        q ^ j * ∑ i : Fin N, f i θ₀)
    (j : ℕ) :
    ∫ ω, (inBallUntil θ₀ R g η j).indicator
      (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω ∂sgdPathMeasure N ≤
      η * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j := by
  let Y : (ℕ → Fin N) → ℝ := fun ω ↦
    (inBallUntil θ₀ R g η j).indicator (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω
  have hY_pref : ∀ ω₁ ω₂, (∀ k < j + 1, ω₁ k = ω₂ k) → Y ω₁ = Y ω₂ :=
    fun _ _ hω ↦ indicator_eq_of_iff
      (mem_inBallUntil_iff_of_prefix θ₀ R g η fun k hk ↦ hω k (Nat.lt_succ_of_lt hk))
      fun _ ↦ by
        rw [sgdIter_eq_of_prefix g η θ₀ fun k hk ↦ hω k (Nat.lt_succ_of_lt hk),
          hω j (Nat.lt_succ_self j)]
  rw [show ∫ ω, Y ω ∂sgdPathMeasure N =
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω j i)) ∂sgdPathMeasure N from
    integral_sgdPathMeasure_succ j Y hY_pref]
  let Z : (ℕ → Fin N) → ℝ := fun ω ↦
    (inBallUntil θ₀ R g η j).indicator
      (fun ω' ↦ Real.sqrt (2 * β * ∑ i : Fin N, f i (sgdIter g η θ₀ ω' j))) ω
  have hZ_int : Integrable Z (sgdPathMeasure N) :=
    integrable_indicator_inBallUntil_of_prefix θ₀ R g η le_rfl fun _ _ hω ↦ by
      rw [sgdIter_eq_of_prefix g η θ₀ hω]
  have hZ2_ind : (fun ω ↦ Z ω ^ 2) = (inBallUntil θ₀ R g η j).indicator
      (fun ω' ↦ 2 * β * ∑ i : Fin N, f i (sgdIter g η θ₀ ω' j)) := by
    ext ω
    by_cases hω : ω ∈ inBallUntil θ₀ R g η j
    · simp only [Z, Set.indicator_of_mem hω]
      rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf_nonneg i _))]
    · simp [Z, Set.indicator_of_notMem hω]
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) (sgdPathMeasure N) := by
    rw [hZ2_ind]
    exact integrable_indicator_inBallUntil_of_prefix θ₀ R g η le_rfl
      fun _ _ hω ↦ by rw [sgdIter_eq_of_prefix g η θ₀ hω]
  have hinner_le : ∀ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω j i) ≤ η * Z ω := by
    intro ω
    have hupd : ∀ i : Fin N, Y (Function.update ω j i) =
        (inBallUntil θ₀ R g η j).indicator (fun ω' ↦ η * ‖g i (sgdIter g η θ₀ ω' j)‖) ω := by
      intro i
      have hmem : Function.update ω j i ∈ inBallUntil θ₀ R g η j ↔
          ω ∈ inBallUntil θ₀ R g η j :=
        mem_inBallUntil_iff_of_prefix θ₀ R g η fun k hk ↦ by simp [Function.update, hk.ne]
      refine indicator_eq_of_iff hmem fun _ ↦ ?_
      have hiter : sgdIter g η θ₀ (Function.update ω j i) j = sgdIter g η θ₀ ω j :=
        sgdIter_eq_of_prefix g η θ₀ fun k hk ↦ by simp [Function.update, hk.ne]
      rw [hiter, Function.update_self]
    simp_rw [hupd]
    by_cases hω : ω ∈ inBallUntil θ₀ R g η j
    · simp only [Z, Set.indicator_of_mem hω]
      rw [← Finset.mul_sum, show (N : ℝ)⁻¹ * (η * ∑ i : Fin N, ‖g i (sgdIter g η θ₀ ω j)‖) =
        η * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i (sgdIter g η θ₀ ω j)‖) by ring]
      exact mul_le_mul_of_nonneg_left
        (avg_norm_grad_le_sqrt hβ hf_nonneg hf_smooth (sgdIter g η θ₀ ω j)) hη_pos.le
    · simp only [Z, Set.indicator_of_notMem hω, Finset.sum_const_zero, mul_zero, le_rfl]
  have havg_pref : ∀ ω₁ ω₂, (∀ k < j, ω₁ k = ω₂ k) →
      (N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω₁ j i) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω₂ j i) := by
    intro ω₁ ω₂ hω
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ hY_pref _ _ fun k hk ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkj | rfl
    · simp [Function.update, hkj.ne, hω k hkj]
    · simp [Function.update]
  have hstep1 :
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω j i)) ∂sgdPathMeasure N ≤
        η * ∫ ω, Z ω ∂sgdPathMeasure N :=
    (integral_mono (integrable_sgdPathMeasure_of_prefix j havg_pref)
      (hZ_int.const_mul η) hinner_le).trans_eq (integral_const_mul _ _)
  have hF0_nonneg : 0 ≤ ∑ i : Fin N, f i θ₀ := Finset.sum_nonneg fun i _ ↦ hf_nonneg i θ₀
  have hZ_sq : (∫ ω, Z ω ∂sgdPathMeasure N) ^ 2 ≤
      (Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j) ^ 2 := by
    calc (∫ ω, Z ω ∂sgdPathMeasure N) ^ 2
        ≤ ∫ ω, Z ω ^ 2 ∂sgdPathMeasure N :=
          sq_integral_le_integral_sq_prob (sgdPathMeasure N) hZ_int hZ2_int
      _ = 2 * β * ∫ ω, (inBallUntil θ₀ R g η j).indicator
            (fun ω' ↦ ∑ i : Fin N, f i (sgdIter g η θ₀ ω' j)) ω ∂sgdPathMeasure N := by
          rw [hZ2_ind, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : ω ∈ inBallUntil θ₀ R g η j <;> simp [hω]
      _ ≤ 2 * β * (q ^ j * ∑ i : Fin N, f i θ₀) :=
          mul_le_mul_of_nonneg_left (hdecay j) (by positivity)
      _ = (Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2, pow_mul,
            Real.sq_sqrt hq_nonneg]
          ring
  have hZ_le : ∫ ω, Z ω ∂sgdPathMeasure N ≤
      Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j :=
    (abs_le_of_sq_le_sq' hZ_sq (by positivity)).2
  calc ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Y (Function.update ω j i)) ∂sgdPathMeasure N
      ≤ η * ∫ ω, Z ω ∂sgdPathMeasure N := hstep1
    _ ≤ η * (Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j) :=
        mul_le_mul_of_nonneg_left hZ_le hη_pos.le
    _ = η * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j := by ring

private lemma geom_sum_sqrt_mul_le {N : ℕ} [NeZero N] {μ η : ℝ}
    (hμ : 0 < μ) (hη_pos : 0 < η) (hq_nonneg : 0 ≤ 1 - μ * η / (N : ℝ)) (n : ℕ) :
    η * ∑ j ∈ Finset.range n, Real.sqrt (1 - μ * η / (N : ℝ)) ^ j ≤ 2 * (N : ℝ) / μ := by
  set q : ℝ := 1 - μ * η / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hq_lt : q < 1 := sub_lt_self 1 (by positivity)
  have hr_lt : Real.sqrt q < 1 := (Real.sqrt_lt_sqrt hq_nonneg hq_lt).trans_eq Real.sqrt_one
  have hr_le : Real.sqrt q ≤ 1 := hr_lt.le
  have h1r_pos : 0 < 1 - Real.sqrt q := sub_pos.2 hr_lt
  have hmul : (1 - Real.sqrt q) * ∑ j ∈ Finset.range n, Real.sqrt q ^ j = 1 - Real.sqrt q ^ n := by
    rw [mul_comm]; exact geom_sum_mul_neg (Real.sqrt q) n
  have hgeom : ∑ j ∈ Finset.range n, Real.sqrt q ^ j ≤ (1 - Real.sqrt q)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1r_pos, mul_comm, hmul]
    linarith [pow_nonneg (Real.sqrt_nonneg q) n]
  have hprod : (1 - Real.sqrt q) * (1 + Real.sqrt q) = μ * η / (N : ℝ) := by
    calc (1 - Real.sqrt q) * (1 + Real.sqrt q) = 1 - Real.sqrt q ^ 2 := by ring
      _ = 1 - q := by rw [Real.sq_sqrt hq_nonneg]
      _ = μ * η / (N : ℝ) := by dsimp only [q]; ring
  have h1p_pos : 0 < 1 + Real.sqrt q := by positivity
  have h1r_ge : μ * η / (2 * (N : ℝ)) ≤ 1 - Real.sqrt q := by
    rw [eq_div_of_mul_eq h1p_pos.ne' hprod, div_div, mul_comm (N : ℝ) (1 + Real.sqrt q)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hN_pos.le)
  have hinv : (1 - Real.sqrt q)⁻¹ ≤ (μ * η / (2 * (N : ℝ)))⁻¹ := inv_anti₀ (by positivity) h1r_ge
  calc η * ∑ j ∈ Finset.range n, Real.sqrt q ^ j
      ≤ η * (1 - Real.sqrt q)⁻¹ := mul_le_mul_of_nonneg_left hgeom hη_pos.le
    _ ≤ η * (μ * η / (2 * (N : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left hinv hη_pos.le
    _ = 2 * (N : ℝ) / μ := by
        have hη_ne : η ≠ 0 := hη_pos.ne'; have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp

private lemma compl_inBallUntil_subset_sum {N : ℕ} {θ₀ : E} {R η : ℝ}
    (hR : 0 ≤ R) (hη_pos : 0 < η) (g : Fin N → E → E) (n : ℕ) :
    (inBallUntil θ₀ R g η n)ᶜ ⊆
      {ω | R ≤ ∑ j ∈ Finset.range n, (inBallUntil θ₀ R g η j).indicator
        (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω} := by
  classical
  intro ω hω
  rw [Set.mem_compl_iff, mem_inBallUntil, not_forall] at hω
  let bad : Finset ℕ := (Finset.range (n + 1)).filter
    (fun k ↦ ¬ (sgdIter g η θ₀ ω k ∈ Metric.closedBall θ₀ R))
  have hbad_ne : bad.Nonempty := by
    obtain ⟨k, hk⟩ := hω; rw [not_imp] at hk
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk.1), hk.2⟩⟩
  set m := bad.min' hbad_ne
  have hm_mem : m ∈ bad := bad.min'_mem hbad_ne
  rw [Finset.mem_filter] at hm_mem
  have hm_le : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm_mem.1)
  have hm_not : sgdIter g η θ₀ ω m ∉ Metric.closedBall θ₀ R := hm_mem.2
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ hm_not (by simp [hm0, hR])
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  have hk_le : k ≤ n := by omega
  have hprev_in : ∀ j ≤ k, sgdIter g η θ₀ ω j ∈ Metric.closedBall θ₀ R := by
    intro j hj; by_contra hnot
    have hle_m := bad.min'_le j (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hj.trans hk_le)), hnot⟩)
    omega
  have hY_eq : ∀ j ∈ Finset.range (k + 1),
      ‖sgdIter g η θ₀ ω (j + 1) - sgdIter g η θ₀ ω j‖ =
        (inBallUntil θ₀ R g η j).indicator
          (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmemA : ω ∈ inBallUntil θ₀ R g η j :=
      mem_inBallUntil.2 fun r hr ↦ hprev_in r (hr.trans hj_le)
    rw [Set.indicator_of_mem hmemA, sgdIter_succ, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_of_nonneg hη_pos.le]
  have htel : sgdIter g η θ₀ ω (k + 1) - θ₀ =
      ∑ j ∈ Finset.range (k + 1), (sgdIter g η θ₀ ω (j + 1) - sgdIter g η θ₀ ω j) := by
    simpa only [sgdIter_zero] using (Finset.sum_range_sub (fun j ↦ sgdIter g η θ₀ ω j) (k + 1)).symm
  have hR_lt : R < ‖sgdIter g η θ₀ ω (k + 1) - θ₀‖ := by
    rw [show k + 1 = m from hk_eq.symm]
    rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hm_not
  have hsum_k : R ≤ ∑ j ∈ Finset.range (k + 1),
      (inBallUntil θ₀ R g η j).indicator (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω := by
    calc R ≤ ‖sgdIter g η θ₀ ω (k + 1) - θ₀‖ := hR_lt.le
      _ = ‖∑ j ∈ Finset.range (k + 1),
            (sgdIter g η θ₀ ω (j + 1) - sgdIter g η θ₀ ω j)‖ := by rw [htel]
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            ‖sgdIter g η θ₀ ω (j + 1) - sgdIter g η θ₀ ω j‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl hY_eq
  exact hsum_k.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : k + 1 ≤ n))
    fun j _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hη_pos.le (norm_nonneg _)) ω)

/-- **High-probability closed-ball trajectory retention for SGD under local PL:**
if `2 * N * √(2 * β * ∑_i f_i(θ₀)) / (μ * α) ≤ R` (`0 < α ≤ 1`), then at every step `n`,
`(sgdPathMeasure N).real (inBallUntil θ₀ R g η n) ≥ 1 - α`. -/
theorem measureReal_inBallUntil_ge {N : ℕ} [NeZero N]
    {β μ R η α : ℝ} {θ₀ : E} {f : Fin N → E → ℝ} {g : Fin N → E → E}
    (hβ : 0 < β) (hμ : 0 < μ) (hR : 0 ≤ R)
    (hf_nonneg : ∀ i : Fin N, ∀ θ : E, 0 ≤ f i θ)
    (hf_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hPL : IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun θ ↦ ∑ i : Fin N, f i θ) (fun θ ↦ ∑ i : Fin N, g i θ))
    (hη_pos : 0 < η) (hη_le : η ≤ μ / ((N : ℝ) ^ 2 * β ^ 2))
    (hα_pos : 0 < α) (_hα_le : α ≤ 1)
    (hR_ge : 2 * (N : ℝ) * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) / (μ * α) ≤ R)
    (n : ℕ) :
    1 - α ≤ (sgdPathMeasure N).real (inBallUntil θ₀ R g η n) := by
  by_cases h₀ : ∑ i : Fin N, f i θ₀ = 0
  · have hf0 : ∀ i : Fin N, f i θ₀ = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf_nonneg j θ₀).1 h₀ i (Finset.mem_univ i)
    have hg0 : ∀ i : Fin N, g i θ₀ = 0 := fun i ↦ by
      have hsq := norm_grad_sq_le_two_mul_of_nonneg (hf_smooth i) (hf_nonneg i) θ₀
      rw [hf0 i, mul_zero] at hsq
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    have hiter0 : ∀ ω k, sgdIter g η θ₀ ω k = θ₀ := fun ω k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [sgdIter_succ, ih, hg0 (ω k), smul_zero, sub_zero]
    have huniv : inBallUntil θ₀ R g η n = Set.univ := by ext ω; simp [hiter0, hR]
    rw [huniv, probReal_univ]
    linarith
  · have hF0_pos : 0 < ∑ i : Fin N, f i θ₀ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hf_nonneg i θ₀) (Ne.symm h₀)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    have hR_pos : 0 < R := by
      have hnum : 0 < 2 * (N : ℝ) * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) :=
        mul_pos (mul_pos two_pos hN_pos) (Real.sqrt_pos.2 (by positivity))
      exact lt_of_lt_of_le (div_pos hnum (mul_pos hμ hα_pos)) hR_ge
    obtain ⟨hq_nonneg, hdecay⟩ := integral_indicator_inBallUntil_le_of_ne_zero
      hβ hμ hR hf_nonneg hf_smooth hPL hη_pos hη_le h₀
    set q : ℝ := 1 - μ * η / (N : ℝ)
    let Y : ℕ → (ℕ → Fin N) → ℝ := fun j ω ↦
      (inBallUntil θ₀ R g η j).indicator (fun ω' ↦ η * ‖g (ω' j) (sgdIter g η θ₀ ω' j)‖) ω
    let S : (ℕ → Fin N) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, Y j ω
    have hY_nonneg : ∀ j ω, 0 ≤ Y j ω := fun j ω ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hη_pos.le (norm_nonneg _)) ω
    have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun j _ ↦ hY_nonneg j ω
    have hcompl_sub : (inBallUntil θ₀ R g η n)ᶜ ⊆ {ω | R ≤ S ω} :=
      compl_inBallUntil_subset_sum hR hη_pos g n
    have hY_int : ∀ j, Integrable (Y j) (sgdPathMeasure N) := fun j ↦
      integrable_indicator_inBallUntil_of_prefix θ₀ R g η (Nat.le_succ j) fun ω₁ ω₂ hω ↦ by
        rw [sgdIter_eq_of_prefix g η θ₀ fun k hk ↦ hω k (Nat.lt_succ_of_lt hk),
          hω j (Nat.lt_succ_self j)]
    have hS_int : Integrable S (sgdPathMeasure N) :=
      integrable_finsetSum (Finset.range n) fun j _ ↦ hY_int j
    have hS_exp : ∫ ω, S ω ∂sgdPathMeasure N ≤ α * R := by
      calc ∫ ω, S ω ∂sgdPathMeasure N
          = ∑ j ∈ Finset.range n, ∫ ω, Y j ω ∂sgdPathMeasure N :=
            integral_finsetSum (Finset.range n) fun j _ ↦ hY_int j
        _ ≤ ∑ j ∈ Finset.range n,
              η * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * Real.sqrt q ^ j :=
            Finset.sum_le_sum fun j _ ↦
              integral_sgdStepNorm_indicator_le hβ hf_nonneg hf_smooth hη_pos hq_nonneg hdecay j
        _ = Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) *
              (η * ∑ j ∈ Finset.range n, Real.sqrt q ^ j) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) * (2 * (N : ℝ) / μ) :=
            mul_le_mul_of_nonneg_left (geom_sum_sqrt_mul_le hμ hη_pos hq_nonneg n)
              (Real.sqrt_nonneg _)
        _ = α * (2 * (N : ℝ) * Real.sqrt (2 * β * ∑ i : Fin N, f i θ₀) / (μ * α)) := by
            have hα_ne : α ≠ 0 := hα_pos.ne'; field_simp
        _ ≤ α * R := mul_le_mul_of_nonneg_left hR_ge hα_pos.le
    have hmarkov : (sgdPathMeasure N).real (inBallUntil θ₀ R g η n)ᶜ * R ≤ α * R := by
      calc (sgdPathMeasure N).real (inBallUntil θ₀ R g η n)ᶜ * R
          = R * (sgdPathMeasure N).real (inBallUntil θ₀ R g η n)ᶜ := mul_comm _ _
        _ ≤ R * (sgdPathMeasure N).real {ω | R ≤ S ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hcompl_sub) hR
        _ ≤ ∫ ω, S ω ∂sgdPathMeasure N :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS_nonneg) hS_int R
        _ ≤ α * R := hS_exp
    have hcompl_le : (sgdPathMeasure N).real (inBallUntil θ₀ R g η n)ᶜ ≤ α :=
      le_of_mul_le_mul_right hmarkov hR_pos
    rw [measureReal_compl (measurableSet_inBallUntil θ₀ R g η n), probReal_univ] at hcompl_le
    linarith

end SGDConvergence

/-! ### Non-vacuity and step-size sharpness witnesses -/

section Witnesses

private noncomputable def nonconvexPLFun (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * θ ^ 2 + (3 / 2 : ℝ) * (1 - Real.cos θ)

private noncomputable def nonconvexPLGrad (θ : ℝ) : ℝ := θ + (3 / 2 : ℝ) * Real.sin θ

private lemma hasDerivAt_nonconvexPLFun (θ : ℝ) :
    HasDerivAt nonconvexPLFun (nonconvexPLGrad θ) θ :=
  (((hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)).add
    (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul
      (3 / 2 : ℝ))).congr_deriv (by simp [nonconvexPLGrad])

private lemma hasLipschitzGrad_nonconvexPLFun :
    TauCeti.HasLipschitzGrad (5 / 2 : ℝ) nonconvexPLFun nonconvexPLGrad := by
  refine hasLipschitzGrad_of_hasFDerivAt_grad
    (H := fun θ ↦ ContinuousLinearMap.mul ℝ ℝ (1 + (3 / 2 : ℝ) * Real.cos θ))
    (by norm_num) (fun θ ↦ ?_) (fun θ ↦ ?_) (fun θ ↦ ?_)
  · exact (hasDerivAt_nonconvexPLFun θ).hasFDerivAt.congr_fderiv (by ext; simp)
  · exact ((hasDerivAt_id θ).add
      ((Real.hasDerivAt_sin θ).const_mul (3 / 2 : ℝ))).hasFDerivAt.congr_fderiv (by ext; simp)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have habs : |1 + (3 / 2 : ℝ) * Real.cos θ| ≤ 5 / 2 := by
      calc |1 + (3 / 2 : ℝ) * Real.cos θ|
          ≤ |(1 : ℝ)| + |(3 / 2 : ℝ) * Real.cos θ| := abs_add_le _ _
        _ = 1 + (3 / 2 : ℝ) * |Real.cos θ| := by
            rw [abs_one, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 5 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg u)

private lemma not_convexOn_nonconvexPLFun : ¬ ConvexOn ℝ Set.univ nonconvexPLFun := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ (2 * Real.pi / 3)) (Set.mem_univ (4 * Real.pi / 3))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (2 * Real.pi / 3) + (1 / 2 : ℝ) • (4 * Real.pi / 3) = Real.pi := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hineq
  have hcos1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos2 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  simp only [nonconvexPLFun, smul_eq_mul, Real.cos_pi, hcos1, hcos2] at hineq
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_gt_three]

private lemma isPolyakLojasiewiczOn_nonconvexPLFun :
    IsPolyakLojasiewiczOn (1 / 10 : ℝ) 0 Set.univ nonconvexPLFun nonconvexPLGrad := by
  refine ⟨by norm_num, fun θ _ ↦ ⟨?_, ?_⟩⟩
  · have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
    dsimp only [nonconvexPLFun]; linarith
  · have hsub_cos : 1 - Real.cos θ ≤ (1 / 2 : ℝ) * θ ^ 2 := by
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have hsc := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h
        linarith
      have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
        sq_le_sq.2 (@Real.abs_sin_le_abs (θ / 2))
      linarith
    have hf_ub : nonconvexPLFun θ ≤ (5 / 4 : ℝ) * θ ^ 2 := by
      dsimp only [nonconvexPLFun]; linarith
    have hg_lb : (1 / 4 : ℝ) * θ ^ 2 ≤ nonconvexPLGrad θ ^ 2 := by
      dsimp only [nonconvexPLGrad]
      rcases le_or_gt |θ| Real.pi with hle | hgt
      · have hprod : 0 ≤ θ * Real.sin θ := by
          rcases le_total 0 θ with h0 | h0
          · exact mul_nonneg h0
              (Real.sin_nonneg_of_nonneg_of_le_pi h0 (le_trans (le_abs_self θ) hle))
          · have hneg_pi : -Real.pi ≤ θ := by
              have habs : -θ ≤ Real.pi := by rwa [abs_of_nonpos h0] at hle
              linarith
            exact mul_nonneg_of_nonpos_of_nonpos h0
              (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hneg_pi)
        have hsq : θ ^ 2 ≤ (θ + (3 / 2 : ℝ) * Real.sin θ) ^ 2 := by
          nlinarith [sq_nonneg (Real.sin θ)]
        linarith [sq_nonneg θ]
      · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have habs_sin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hrev : (1 / 2 : ℝ) * |θ| ≤ |θ + (3 / 2 : ℝ) * Real.sin θ| := by
          have htri : |θ| - |(3 / 2 : ℝ) * Real.sin θ| ≤ |θ + (3 / 2 : ℝ) * Real.sin θ| := by
            simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub θ (-((3 / 2 : ℝ) * Real.sin θ))
          have h2 : |(3 / 2 : ℝ) * Real.sin θ| ≤ 3 / 2 := by
            rw [abs_mul, abs_of_pos (by norm_num)]; linarith
          linarith
        have hsq : ((1 / 2 : ℝ) * |θ|) ^ 2 ≤ |θ + (3 / 2 : ℝ) * Real.sin θ| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg θ]) hrev
        rw [mul_pow, sq_abs, sq_abs] at hsq
        linarith
    rw [sub_zero, Real.norm_eq_abs, sq_abs]; linarith

/-- **Concrete nonconvex 1D Polyak–Łojasiewicz SGD convergence witness:** there exist globally
nonconvex smooth functions `f : Fin 2 → ℝ → ℝ` with gradients `g : Fin 2 → ℝ → ℝ` satisfying
global `1/5`-PL (hence local `1/5`-PL on `Metric.closedBall 1 480`), such that SGD from `θ₀ = 1`
with step size `η = 1 / 125` exhibits geometric expected objective decay
`(1 - 1 / 1250) ^ n * ∑ i, f i 1` and remains in `Metric.closedBall 1 480` with probability
at least `3 / 4` for every `n : ℕ`. -/
theorem exists_nonconvex_pl_sgd_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, ¬ ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (5 / 2 : ℝ) (f i) (g i)) ∧
      IsPolyakLojasiewiczOn (1 / 5 : ℝ) 0 (Metric.closedBall (1 : ℝ) 480)
        (fun θ ↦ ∑ i : Fin 2, f i θ) (fun θ ↦ ∑ i : Fin 2, g i θ) ∧
      (∀ n : ℕ,
        ∫ ω, (inBallUntil (1 : ℝ) 480 g (1 / 125 : ℝ) n).indicator
          (fun ω ↦ ∑ i : Fin 2, f i (sgdIter g (1 / 125 : ℝ) 1 ω n)) ω
          ∂sgdPathMeasure 2 ≤
          (1 - (1 / 5 : ℝ) * (1 / 125 : ℝ) / 2) ^ n * ∑ i : Fin 2, f i 1) ∧
      (∀ n : ℕ,
        (3 / 4 : ℝ) ≤ (sgdPathMeasure 2).real (inBallUntil (1 : ℝ) 480 g (1 / 125 : ℝ) n)) := by
  have hPL : IsPolyakLojasiewiczOn (1 / 5 : ℝ) 0 (Metric.closedBall (1 : ℝ) 480)
      (fun θ ↦ ∑ _i : Fin 2, nonconvexPLFun θ)
      (fun θ ↦ ∑ _i : Fin 2, nonconvexPLGrad θ) := by
    refine ⟨by norm_num, fun θ _ ↦ ⟨?_, ?_⟩⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_nonneg (by norm_num)
        (isPolyakLojasiewiczOn_nonconvexPLFun.le_apply (Set.mem_univ θ))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero,
        Real.norm_eq_abs, sq_abs]
      have hpl := isPolyakLojasiewiczOn_nonconvexPLFun.two_mul_sub_le_norm_sq (Set.mem_univ θ)
      rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl
      linarith
  refine ⟨fun _ ↦ nonconvexPLFun, fun _ ↦ nonconvexPLGrad,
    fun _ ↦ not_convexOn_nonconvexPLFun, fun _ ↦ hasLipschitzGrad_nonconvexPLFun, hPL, ?_, ?_⟩
  · exact (integral_indicator_inBallUntil_le (N := 2) (β := 5 / 2) (μ := 1 / 5) (R := 480)
      (η := 1 / 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ θ ↦ isPolyakLojasiewiczOn_nonconvexPLFun.le_apply (Set.mem_univ θ))
      (fun _ ↦ hasLipschitzGrad_nonconvexPLFun) hPL (by norm_num) (by norm_num)).2
  · have hsum1 : ∑ _i : Fin 2, nonconvexPLFun 1 ≤ 7 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nonconvexPLFun]
      have hcos : -1 ≤ Real.cos 1 := Real.neg_one_le_cos 1
      norm_num; linarith
    have hsqrt : Real.sqrt (2 * (5 / 2 : ℝ) * ∑ _i : Fin 2, nonconvexPLFun 1) ≤ 6 :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by norm_num))
    have hR_ge : 2 * ((2 : ℕ) : ℝ) *
        Real.sqrt (2 * (5 / 2 : ℝ) * ∑ _i : Fin 2, nonconvexPLFun 1) /
          ((1 / 5 : ℝ) * (1 / 4 : ℝ)) ≤ 480 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 5 : ℝ) * (1 / 4 : ℝ))]
      have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
      rw [h4]; linarith
    have hprob := measureReal_inBallUntil_ge (N := 2) (β := 5 / 2) (μ := 1 / 5) (R := 480)
      (η := 1 / 125) (α := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (fun _ θ ↦ isPolyakLojasiewiczOn_nonconvexPLFun.le_apply (Set.mem_univ θ))
      (fun _ ↦ hasLipschitzGrad_nonconvexPLFun) hPL (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR_ge
    exact fun n ↦ by linarith [hprob n]

/-- **Sharpness of the step-size threshold `η ≤ μ / (N^2 * β^2)`:** for `N = 1`, `β = 1`, `μ = 1`
on `f₀(θ) = (1 / 2) * θ ^ 2` (so `μ / (N^2 * β^2) = 1`), any `η > 1` violates `0 ≤ 1 - μ * η / N`
and strictly violates the one-step contraction bound `∫ ... ≤ (1 - μ * η / N) ^ 1 * f₀(1)`. -/
theorem exists_stepsize_sharpness_counterexample {η : ℝ} (hη : 1 < η) :
    let f : Fin 1 → ℝ → ℝ := fun _ θ ↦ (1 / 2 : ℝ) * θ ^ 2
    let g : Fin 1 → ℝ → ℝ := fun _ θ ↦ θ
    (∀ i θ, 0 ≤ f i θ) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      IsPolyakLojasiewiczOn 1 0 (Metric.closedBall (1 : ℝ) η)
        (fun θ ↦ ∑ i : Fin 1, f i θ) (fun θ ↦ ∑ i : Fin 1, g i θ) ∧
      ¬ (0 ≤ 1 - (1 : ℝ) * η / ((1 : ℕ) : ℝ)) ∧
      (1 - (1 : ℝ) * η / ((1 : ℕ) : ℝ)) ^ 1 * (∑ i : Fin 1, f i 1) <
        ∫ ω, (inBallUntil (1 : ℝ) η g η 1).indicator
          (fun ω ↦ ∑ i : Fin 1, f i (sgdIter g η 1 ω 1)) ω ∂sgdPathMeasure 1 := by
  intro f g
  have hsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (g i) := fun _ ↦ by
    convert TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ) using 1
    · ext θ; simp [f]; ring
    · ext θ; rfl
  have hPL : IsPolyakLojasiewiczOn 1 0 (Metric.closedBall (1 : ℝ) η)
      (fun θ ↦ ∑ i : Fin 1, f i θ) (fun θ ↦ ∑ i : Fin 1, g i θ) := by
    refine ⟨zero_lt_one, fun θ _ ↦ ⟨?_, ?_⟩⟩
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      dsimp only [f]; positivity
    · simp only [f, g, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero,
        Real.norm_eq_abs, sq_abs]
      linarith
  have hin1 : ∀ ω : ℕ → Fin 1, ω ∈ inBallUntil (1 : ℝ) η g η 1 := by
    intro ω k hk
    rw [Metric.mem_closedBall, Real.dist_eq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simp only [sgdIter_zero, sub_self, abs_zero]; linarith
    · simp only [sgdIter_succ, sgdIter_zero, g, smul_eq_mul, mul_one, sub_sub_cancel_left,
        abs_neg, abs_of_pos (zero_lt_one.trans hη), le_rfl]
  have hint_eq :
      ∫ ω, (inBallUntil (1 : ℝ) η g η 1).indicator
        (fun ω ↦ ∑ i : Fin 1, f i (sgdIter g η 1 ω 1)) ω ∂sgdPathMeasure 1 =
      (1 / 2 : ℝ) * (1 - η) ^ 2 := by
    rw [show (fun ω : ℕ → Fin 1 ↦ (inBallUntil (1 : ℝ) η g η 1).indicator
        (fun ω' ↦ ∑ i : Fin 1, f i (sgdIter g η 1 ω' 1)) ω) =
        fun _ ↦ (1 / 2 : ℝ) * (1 - η) ^ 2 from
      funext fun ω ↦ by rw [Set.indicator_of_mem (hin1 ω)]; simp [f, g],
      integral_const, probReal_univ, one_smul]
  refine ⟨fun _ θ ↦ by positivity, hsmooth, hPL, by norm_num; linarith, ?_⟩
  rw [hint_eq]
  simp only [Nat.cast_one, div_one, one_mul, pow_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, f, one_pow, mul_one]
  nlinarith [sq_nonneg (1 - η)]

/-- **Multi-component SGD divergence and ball-escape witness:** for `N = 2` with
`f₀(θ) = (1 / 2) * θ ^ 2`, `f₁(θ) = 0` (`β = 1`, `μ = 1`, threshold `μ / (N^2 * β^2) = 1 / 4`),
and step size `η = 4 > 1 / 4` from `θ₀ = 1` with `R = 2`, the trajectory exits
`Metric.closedBall 1 2` at step `1` whenever `ω 0 = 0`, so
`(sgdPathMeasure 2).real (inBallUntil 1 2 g 4 1) ≤ 1 / 2`. -/
theorem exists_sgd_escape_counterexample :
    let f : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then (1 / 2 : ℝ) * θ ^ 2 else 0
    let g : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then θ else 0
    (∀ i θ, 0 ≤ f i θ) ∧
      (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      IsPolyakLojasiewiczOn 1 0 (Metric.closedBall (1 : ℝ) 2)
        (fun θ ↦ ∑ i : Fin 2, f i θ) (fun θ ↦ ∑ i : Fin 2, g i θ) ∧
      (sgdPathMeasure 2).real (inBallUntil (1 : ℝ) 2 g 4 1) ≤ 1 / 2 := by
  intro f g
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := by
    intro i; fin_cases i
    · convert TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ) using 1
      · ext θ; simp [f]; ring
      · ext θ; simp [g]
    · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
      · convert hasFDerivAt_const (0 : ℝ) x using 1 <;> simp [f, g]
      · simp [g]
  have hPL : IsPolyakLojasiewiczOn 1 0 (Metric.closedBall (1 : ℝ) 2)
      (fun θ ↦ ∑ i : Fin 2, f i θ) (fun θ ↦ ∑ i : Fin 2, g i θ) := by
    refine ⟨zero_lt_one, fun θ _ ↦ ⟨?_, ?_⟩⟩
    · simp only [Fin.sum_univ_two, Fin.isValue]
      dsimp only [f]; positivity
    · simp only [Fin.sum_univ_two, f, g, ↓reduceIte, one_ne_zero, add_zero, sub_zero,
        Real.norm_eq_abs, sq_abs]
      linarith
  have hsub : inBallUntil (1 : ℝ) 2 g 4 1 ⊆ {ω : ℕ → Fin 2 | ω 0 = 1} := by
    intro ω hω
    have h1 := mem_inBallUntil.1 hω 1 le_rfl
    rw [Metric.mem_closedBall, Real.dist_eq, sgdIter_succ, sgdIter_zero] at h1
    rcases h0 : ω 0 with ⟨v, hv⟩
    interval_cases v
    · exfalso
      have h00 : ω 0 = 0 := h0
      simp only [h00, g, ↓reduceIte, smul_eq_mul, mul_one] at h1
      norm_num at h1
    · exact h0
  have hmeas_eq : (sgdPathMeasure 2) {ω : ℕ → Fin 2 | ω 0 = 1} = (2 : ℝ≥0∞)⁻¹ := by
    rw [show {ω : ℕ → Fin 2 | ω 0 = 1} = (fun ω : ℕ → Fin 2 ↦ ω 0) ⁻¹' {(1 : Fin 2)} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (1 : Fin 2)),
      sgdPathMeasure_def, Measure.infinitePi_map_eval, uniformFinMeasure_apply_singleton]
    rfl
  refine ⟨fun i θ ↦ by dsimp only [f]; split_ifs <;> positivity, hsmooth, hPL, ?_⟩
  have hle := measureReal_mono (μ := sgdPathMeasure 2) hsub
  rw [measureReal_def] at hle
  rw [measureReal_def] at hle
  rw [hmeas_eq, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hle
  rw [measureReal_def]
  exact hle.trans_eq (by norm_num)

end Witnesses

end Optimization

end
