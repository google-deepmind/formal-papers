/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Strong

/-!
# Weakly Convex Functions, Domain-Restricted Smoothness, and Smooth Penalty Calculus

First-order calculus for domain-restricted `L`-smooth and `ρ`-weakly convex functions on real
inner product spaces, Hilbert-space regular subdifferentials and normal cones on constraint sets,
and smooth quadratic equality and Moreau-envelope convex inequality penalties.

## Main definitions

* `PaperLib.Optimization.IsLipschitzGradOn`: domain-restricted `L`-smoothness on a set `C`.
* `PaperLib.Optimization.IsWeaklyConvexOn`: `ρ`-weak convexity on a set `C`.
* `PaperLib.Optimization.hilbertNormalCone`, `PaperLib.Optimization.hilbertSubdiffOn`:
  Riesz-identified regular normal cones and subdifferentials on `C`.
* `PaperLib.Optimization.equalityPenalty`, `PaperLib.Optimization.equalityPenaltyGrad`:
  quadratic equality penalty and its gradient field.
* `PaperLib.Optimization.moreauIneqPenalty`, `PaperLib.Optimization.moreauIneqPenaltyGrad`:
  Moreau-envelope convex inequality penalty and its gradient field.

## Main results

* `PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad`,
  `PaperLib.Optimization.IsLipschitzGradOn.apply_le_add_inner_add_div_norm_sq`,
  `PaperLib.Optimization.IsLipschitzGradOn.abs_sub_sub_inner_le`: global equivalence, algebraic
  closure, and quadratic bounds on convex `C`.
* `PaperLib.Optimization.isWeaklyConvexOn_iff_convexOn_add_norm_sub_sq`,
  `PaperLib.Optimization.IsWeaklyConvexOn.strongConvexOn_add_mul_norm_sub_sq`,
  `PaperLib.Optimization.IsWeaklyConvexOn.strongConvexOn_add_norm_sub_sq`,
  `PaperLib.Optimization.IsWeaklyConvexOn.add_inner_sub_half_le_of_hasFDerivAt`,
  `PaperLib.Optimization.IsLipschitzGradOn.isWeaklyConvexOn`: proximal strong convexity,
  first-order quadratic lower bounds, and smoothness bridges.
* `PaperLib.Optimization.mem_hilbertNormalCone_iff_of_convex`,
  `PaperLib.Optimization.hilbertSubdiffOn_zero_eq_hilbertNormalCone`,
  `PaperLib.Optimization.mem_hilbertSubdiffOn_iff_of_convexOn`,
  `PaperLib.Optimization.hilbertSubdiffOn_add_of_hasFDerivAt`,
  `PaperLib.Optimization.hilbertSubdiffOn_eq_subdifferential_of_convexOn`: convex exactness and
  smooth-perturbation rules for Riesz-identified regular subdifferentials.
* `PaperLib.Optimization.hasFDerivAt_equalityPenalty`,
  `PaperLib.Optimization.isLipschitzGradOn_equalityPenalty`,
  `PaperLib.Optimization.isLipschitzGradOn_equalityPenalty_of_jacobianBound`,
  `PaperLib.Optimization.isWeaklyConvexOn_equalityPenalty`,
  `PaperLib.Optimization.isWeaklyConvexOn_equalityPenalty_of_nonneg`,
  `PaperLib.Optimization.convexOn_equalityPenalty_of_affine`,
  `PaperLib.Optimization.hasFDerivAt_moreauIneqPenalty`,
  `PaperLib.Optimization.convexOn_moreauIneqPenalty`,
  `PaperLib.Optimization.isLipschitzGradOn_moreauIneqPenalty`: smooth penalty calculus.
* `PaperLib.Optimization.isWeaklyConvexOn_neg_half_norm_sq`,
  `PaperLib.Optimization.not_isWeaklyConvexOn_neg_half_norm_sq_of_lt`: non-vacuity and sharpness
  of the weak-convexity modulus.

## References

* J.-P. Vial, *Strong and Weak Convexity of Sets and Functions*, Math. Oper. Res. 8 (1983),
  231–259, DOI: 10.1287/moor.8.2.231.
* D. Davis and D. Drusvyatskiy, *Stochastic Model-Based Minimization of Weakly Convex Functions*,
  SIAM J. Optim. 29 (2019), 207–239, DOI: 10.1137/18M1178244.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, Vol. 317, Springer, Berlin, 1998, DOI: 10.1007/978-3-642-02431-3.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  DOI: 10.1007/978-3-319-48311-5.
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Domain-restricted `L`-smoothness -/

section IsLipschitzGradOn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L L' L₁ L₂ : ℝ} {f f₁ f₂ : E → ℝ} {g g₁ g₂ : E → E} {C C' : Set E}

/-- Domain-restricted `L`-smoothness on `C : Set E`: `0 ≤ L`, `f` has Fréchet derivative
`innerSL ℝ (g x)` at every `x ∈ C`, and `g` is `L`-Lipschitz on `C`. -/
def IsLipschitzGradOn (L : ℝ) (f : E → ℝ) (g : E → E) (C : Set E) : Prop :=
  0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `PaperLib.Optimization.IsLipschitzGradOn`. -/
theorem isLipschitzGradOn_def (L : ℝ) (f : E → ℝ) (g : E → E) (C : Set E) :
    IsLipschitzGradOn L f g C =
      (0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖) := by
  unfold IsLipschitzGradOn; rfl

@[grind =] theorem isLipschitzGradOn_iff :
    IsLipschitzGradOn L f g C ↔
      0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Domain-restricted `L`-smoothness on `Set.univ` coincides with global `HasLipschitzGrad`. -/
theorem isLipschitzGradOn_univ_iff_hasLipschitzGrad :
    IsLipschitzGradOn L f g univ ↔ HasLipschitzGrad L f g := by
  simp [isLipschitzGradOn_iff, hasLipschitzGrad_iff]

namespace IsLipschitzGradOn

/-- The smoothness constant `L` is nonnegative. -/
theorem nonneg (h : IsLipschitzGradOn L f g C) : 0 ≤ L := h.1

/-- At every `x ∈ C`, `f` has Fréchet derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt (h : IsLipschitzGradOn L f g C) {x : E} (hx : x ∈ C) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x hx

/-- The gradient field `g` is `L`-Lipschitz on `C`. -/
theorem lipschitz (h : IsLipschitzGradOn L f g C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := h.2.2 x hx y hy

/-- Monotonicity of `IsLipschitzGradOn` in the smoothness constant `L ≤ L'`. -/
theorem mono (h : IsLipschitzGradOn L f g C) (hLL' : L ≤ L') : IsLipschitzGradOn L' f g C :=
  ⟨h.nonneg.trans hLL', h.2.1, fun _ hx _ hy ↦
    (h.lipschitz hx hy).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Restriction of `IsLipschitzGradOn` to a subset `C' ⊆ C`. -/
theorem subset (h : IsLipschitzGradOn L f g C) (hsub : C' ⊆ C) : IsLipschitzGradOn L f g C' :=
  ⟨h.nonneg, fun _ hx ↦ h.hasFDerivAt (hsub hx), fun _ hx _ hy ↦ h.lipschitz (hsub hx) (hsub hy)⟩

/-- Every function satisfying `IsLipschitzGradOn` on `C` is continuous on `C`. -/
theorem continuousOn (h : IsLipschitzGradOn L f g C) : ContinuousOn f C :=
  fun _ hx ↦ (h.hasFDerivAt hx).continuousAt.continuousWithinAt

/-- Every gradient field satisfying `IsLipschitzGradOn` on `C` is continuous on `C`. -/
theorem continuousOn_grad (h : IsLipschitzGradOn L f g C) : ContinuousOn g C :=
  ((lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal L)).2 fun _ hx _ hy ↦ by
    simpa [Real.coe_toNNReal L h.nonneg] using h.lipschitz hx hy).continuousOn

/-- Negating an `L`-smooth pair on `C` preserves `L`-smoothness on `C`. -/
theorem neg (h : IsLipschitzGradOn L f g C) : IsLipschitzGradOn L (-f) (-g) C :=
  ⟨h.nonneg, fun _ hx ↦ by simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt hx).neg,
    fun _ hx _ hy ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]; exact h.lipschitz hx hy⟩

/-- Adding two domain-restricted smooth pairs adds their smoothness constants. -/
theorem add (h₁ : IsLipschitzGradOn L₁ f₁ g₁ C) (h₂ : IsLipschitzGradOn L₂ f₂ g₂ C) :
    IsLipschitzGradOn (L₁ + L₂) (f₁ + f₂) (g₁ + g₂) C := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun _ hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.add_apply, map_add] using (h₁.hasFDerivAt hx).add (h₂.hasFDerivAt hx)
  · have hsplit : (g₁ + g₂) x - (g₁ + g₂) y = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by
      simp only [Pi.add_apply]; abel
    have htri : ‖(g₁ + g₂) x - (g₁ + g₂) y‖ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ :=
      hsplit ▸ norm_add_le _ _
    linarith [h₁.lipschitz hx hy, h₂.lipschitz hx hy]

/-- Scaling an `L`-smooth pair by any `c : ℝ` scales the smoothness constant by `|c|`. -/
theorem smul (h : IsLipschitzGradOn L f g C) (c : ℝ) :
    IsLipschitzGradOn (|c| * L) (c • f) (c • g) C :=
  ⟨mul_nonneg (abs_nonneg c) h.nonneg,
    fun _ hx ↦ by simpa only [Pi.smul_apply, map_smul] using (h.hasFDerivAt hx).const_smul c,
    fun _ hx _ hy ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.lipschitz hx hy) (abs_nonneg c)⟩

/-- Finite sums of domain-restricted smooth pairs are smooth with the sum of constants. -/
theorem sum {ι : Type*} (s : Finset ι) {L : ι → ℝ} {f : ι → E → ℝ} {g : ι → E → E}
    (h : ∀ i ∈ s, IsLipschitzGradOn (L i) (f i) (g i) C) :
    IsLipschitzGradOn (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun x _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩
    simpa only [Finset.sum_empty, map_zero] using hasFDerivAt_const (0 : ℝ) x
  | insert a s ha ih =>
    have hf : f a + (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ insert a s, f i x :=
      funext fun x ↦ by simp [Finset.sum_insert ha]
    have hg : g a + (fun x ↦ ∑ i ∈ s, g i x) = fun x ↦ ∑ i ∈ insert a s, g i x :=
      funext fun x ↦ by simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ← hf, ← hg]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Domain-restricted quadratic descent lemma:** on convex `C`, `IsLipschitzGradOn L f g C`
implies `f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem apply_le_add_inner_add_div_norm_sq (h : IsLipschitzGradOn L f g C) (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg := hC.mapsTo_lineMap hx hy
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := ℝ) t
      (h.hasFDerivAt (hseg ht)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤ ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := h.lipschitz (hseg (Ico_subset_Icc_self ht)) hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  linarith

/-- **Domain-restricted quadratic sandwich:** on convex `C`, `IsLipschitzGradOn L f g C` implies
`|f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem abs_sub_sub_inner_le (h : IsLipschitzGradOn L f g C) (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪g x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, by linarith [h.apply_le_add_inner_add_div_norm_sq hC hx hy]⟩
  have hneg := h.neg.apply_le_add_inner_add_div_norm_sq hC hx hy
  simp only [Pi.neg_apply, inner_neg_left] at hneg; linarith

end IsLipschitzGradOn
end IsLipschitzGradOn

/-! ### Weak convexity on convex sets -/

section IsWeaklyConvexOn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ ρ' ρ₁ ρ₂ μ c L : ℝ} {f f₁ f₂ : E → ℝ} {g : E → E} {C C' : Set E}

/-- `ρ`-weak convexity of `f : E → ℝ` on `C : Set E`: `0 ≤ ρ` and `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2`
is convex on `C`. -/
def IsWeaklyConvexOn (ρ : ℝ) (f : E → ℝ) (C : Set E) : Prop :=
  0 ≤ ρ ∧ ConvexOn ℝ C (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.IsWeaklyConvexOn`. -/
theorem isWeaklyConvexOn_def (ρ : ℝ) (f : E → ℝ) (C : Set E) :
    IsWeaklyConvexOn ρ f C = (0 ≤ ρ ∧ ConvexOn ℝ C (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2)) := by
  unfold IsWeaklyConvexOn; rfl

@[simp, grind =] theorem isWeaklyConvexOn_iff :
    IsWeaklyConvexOn ρ f C ↔ 0 ≤ ρ ∧ ConvexOn ℝ C (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2) := Iff.rfl

/-- `IsWeaklyConvexOn ρ f C` is equivalent to `0 ≤ ρ` together with `(-ρ)`-strong convexity. -/
theorem isWeaklyConvexOn_iff_strongConvexOn :
    IsWeaklyConvexOn ρ f C ↔ 0 ≤ ρ ∧ StrongConvexOn C (-ρ) f := by
  rw [isWeaklyConvexOn_iff, strongConvexOn_iff_convex]; simp only [neg_div, neg_mul, sub_neg_eq_add]

/-- Every convex function on `C` is `0`-weakly convex on `C`. -/
theorem isWeaklyConvexOn_of_convexOn (hf : ConvexOn ℝ C f) : IsWeaklyConvexOn 0 f C :=
  ⟨le_rfl, by simpa only [zero_div, zero_mul, add_zero] using hf⟩

/-- A function is `0`-weakly convex on `C` if and only if it is convex on `C`. -/
@[grind =] theorem isWeaklyConvexOn_zero_iff :
    IsWeaklyConvexOn 0 f C ↔ ConvexOn ℝ C f := by simp [isWeaklyConvexOn_iff]

private lemma convexOn_affine_inner (hC : Convex ℝ C) (a : ℝ) (z : E) (b : ℝ) :
    ConvexOn ℝ C (fun x : E ↦ a * ⟪x, z⟫ + b) :=
  ⟨hC, fun _ _ _ _ s t _ _ hst ↦ by
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linarith [show b = s * b + t * b by rw [← add_mul, hst, one_mul]]⟩

/-- Shifted-center characterization: `IsWeaklyConvexOn ρ f C` holds iff `0 ≤ ρ` and
`x ↦ f x + (ρ / 2) * ‖x - z‖ ^ 2` is convex on `C` for any center `z : E`. -/
theorem isWeaklyConvexOn_iff_convexOn_add_norm_sub_sq (z : E) :
    IsWeaklyConvexOn ρ f C ↔ 0 ≤ ρ ∧ ConvexOn ℝ C (fun x ↦ f x + ρ / 2 * ‖x - z‖ ^ 2) := by
  rw [isWeaklyConvexOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (h.add (convexOn_affine_inner h.1 (-ρ) z (ρ / 2 * ‖z‖ ^ 2))).congr fun _ _ ↦ by
      simp only [Pi.add_apply, norm_sub_sq_real]; ring
  · exact (h.add (convexOn_affine_inner h.1 ρ z (-(ρ / 2 * ‖z‖ ^ 2)))).congr fun _ _ ↦ by
      simp only [Pi.add_apply, norm_sub_sq_real]; ring

namespace IsWeaklyConvexOn

/-- The weak-convexity parameter `ρ` is nonnegative. -/
theorem nonneg (h : IsWeaklyConvexOn ρ f C) : 0 ≤ ρ := h.1

/-- The quadratically shifted function `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` is convex on `C`. -/
theorem convexOn (h : IsWeaklyConvexOn ρ f C) :
    ConvexOn ℝ C (fun x ↦ f x + ρ / 2 * ‖x‖ ^ 2) := h.2

/-- The domain `C` of a weakly convex function is convex. -/
theorem convex_domain (h : IsWeaklyConvexOn ρ f C) : Convex ℝ C := h.2.1

/-- `IsWeaklyConvexOn ρ f C` implies `StrongConvexOn C (-ρ) f`. -/
theorem strongConvexOn_neg (h : IsWeaklyConvexOn ρ f C) : StrongConvexOn C (-ρ) f :=
  (isWeaklyConvexOn_iff_strongConvexOn.1 h).2

/-- Monotonicity of `IsWeaklyConvexOn` in the parameter `ρ ≤ ρ'`. -/
theorem mono (h : IsWeaklyConvexOn ρ f C) (hρ : ρ ≤ ρ') : IsWeaklyConvexOn ρ' f C :=
  isWeaklyConvexOn_iff_strongConvexOn.2
    ⟨h.nonneg.trans hρ, h.strongConvexOn_neg.mono (neg_le_neg hρ)⟩

/-- Restriction of `IsWeaklyConvexOn` to a convex subset `C' ⊆ C`. -/
theorem subset (h : IsWeaklyConvexOn ρ f C) (hsub : C' ⊆ C) (hC' : Convex ℝ C') :
    IsWeaklyConvexOn ρ f C' := ⟨h.nonneg, h.convexOn.subset hsub hC'⟩

/-- Adding two weakly convex functions on `C` adds their weak-convexity constants. -/
theorem add (h₁ : IsWeaklyConvexOn ρ₁ f₁ C) (h₂ : IsWeaklyConvexOn ρ₂ f₂ C) :
    IsWeaklyConvexOn (ρ₁ + ρ₂) (f₁ + f₂) C :=
  ⟨add_nonneg h₁.nonneg h₂.nonneg,
    (h₁.convexOn.add h₂.convexOn).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring⟩

/-- Nonnegative scalar multiplication scales the weak-convexity constant accordingly. -/
theorem smul (h : IsWeaklyConvexOn ρ f C) (hc : 0 ≤ c) : IsWeaklyConvexOn (c * ρ) (c • f) C :=
  ⟨mul_nonneg hc h.nonneg,
    (h.convexOn.smul hc).congr fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- Finite sums of weakly convex functions on convex `C` are weakly convex with summed constants. -/
theorem sum {ι : Type*} (s : Finset ι) {ρ : ι → ℝ} {f : ι → E → ℝ} (hC : Convex ℝ C)
    (h : ∀ i ∈ s, IsWeaklyConvexOn (ρ i) (f i) C) :
    IsWeaklyConvexOn (∑ i ∈ s, ρ i) (fun x ↦ ∑ i ∈ s, f i x) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isWeaklyConvexOn_of_convexOn (convexOn_const (0 : ℝ) hC)
  | insert a s ha ih =>
    have hf : f a + (fun x ↦ ∑ i ∈ s, f i x) = fun x ↦ ∑ i ∈ insert a s, f i x :=
      funext fun x ↦ by simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ← hf]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Proximal strong convexity:** adding `μ * ‖x - z‖ ^ 2` to a `ρ`-weakly convex function on `C`
produces a `(2 * μ - ρ)`-strongly convex function on `C`. -/
theorem strongConvexOn_add_mul_norm_sub_sq (h : IsWeaklyConvexOn ρ f C) (z : E) :
    StrongConvexOn C (2 * μ - ρ) (fun x ↦ f x + μ * ‖x - z‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine (h.convexOn.add (convexOn_affine_inner h.convex_domain (-2 * μ) z (μ * ‖z‖ ^ 2))).congr
    fun _ _ ↦ by simp only [Pi.add_apply, norm_sub_sq_real]; ring

/-- When `ρ ≤ 2 * μ`, `x ↦ f x + μ * ‖x - z‖ ^ 2` is convex on `C`. -/
theorem convexOn_add_mul_norm_sub_sq (h : IsWeaklyConvexOn ρ f C) (hμ : ρ ≤ 2 * μ) (z : E) :
    ConvexOn ℝ C (fun x ↦ f x + μ * ‖x - z‖ ^ 2) :=
  (h.strongConvexOn_add_mul_norm_sub_sq z).convexOn fun r ↦ by
    have : 0 ≤ 2 * μ - ρ := by linarith
    positivity

/-- Proximal strong convexity at `μ = ρ`: `x ↦ f x + ρ * ‖x - z‖ ^ 2` is `ρ`-strongly convex. -/
theorem strongConvexOn_add_norm_sub_sq (h : IsWeaklyConvexOn ρ f C) (z : E) :
    StrongConvexOn C ρ (fun x ↦ f x + ρ * ‖x - z‖ ^ 2) := by
  have hs := h.strongConvexOn_add_mul_norm_sub_sq (μ := ρ) z
  rwa [show 2 * ρ - ρ = ρ by ring] at hs

/-- **First-order quadratic lower bound:** if `f` is `ρ`-weakly convex on `C` with gradient `g x`
at `x ∈ C`, then `f x + ⟪g x, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `y ∈ C`. -/
theorem add_inner_sub_half_le_of_hasFDerivAt (h : IsWeaklyConvexOn ρ f C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    f x + ⟪g x, y - x⟫ - ρ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hle := h.strongConvexOn_neg.add_add_le_of_hasFDerivWithinAt hx hy hd.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at hle; linarith

end IsWeaklyConvexOn

/-- Every `L`-smooth function on a convex set `C` is `L`-weakly convex on `C`. -/
theorem IsLipschitzGradOn.isWeaklyConvexOn (h : IsLipschitzGradOn L f g C) (hC : Convex ℝ C) :
    IsWeaklyConvexOn L f C := by
  rw [isWeaklyConvexOn_iff_strongConvexOn]
  refine ⟨h.nonneg, hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y; have hz : z ∈ C := hC hx hy ha hb hab
  have hlowx := h.neg.apply_le_add_inner_add_div_norm_sq hC hz hx
  have hlowy := h.neg.apply_le_add_inner_add_div_norm_sq hC hz hy
  simp only [Pi.neg_apply, inner_neg_left] at hlowx hlowy
  obtain rfl : b = 1 - a := by linarith
  have hxz : x - z = (1 - a) • (x - y) := by simp only [z, sub_smul, one_smul, smul_sub]; abel
  have hyz : y - z = (-a) • (x - y) := by
    simp only [z, sub_smul, one_smul, neg_smul, smul_sub]; abel
  have hcomb : a * ⟪g z, x - z⟫ + (1 - a) * ⟪g z, y - z⟫ = 0 := by
    rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]; ring
  have hnorm : a * ‖x - z‖ ^ 2 + (1 - a) * ‖y - z‖ ^ 2 = a * (1 - a) * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]; ring
  have hquad : a * (L / 2 * ‖x - z‖ ^ 2) + (1 - a) * (L / 2 * ‖y - z‖ ^ 2) =
      L / 2 * (a * (1 - a) * ‖x - y‖ ^ 2) := by rw [← hnorm]; ring
  simp only [smul_eq_mul, neg_div]
  linarith [mul_le_mul_of_nonneg_left hlowx ha, mul_le_mul_of_nonneg_left hlowy hb]

/-- Negating an `L`-smooth function on convex `C` also yields an `L`-weakly convex function. -/
theorem IsLipschitzGradOn.isWeaklyConvexOn_neg (h : IsLipschitzGradOn L f g C) (hC : Convex ℝ C) :
    IsWeaklyConvexOn L (-f) C := h.neg.isWeaklyConvexOn hC

end IsWeaklyConvexOn

/-! ### Hilbert-space regular normal cone and subdifferential on `C` -/

section HilbertSubdiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f f₁ f₂ g h : E → ℝ} {gradg : E → E} {C : Set E} {x v w : E}

/-- The Riesz-identified Fréchet (regular) normal cone to `C : Set E` at `x : E`. -/
def hilbertNormalCone (C : Set E) (x : E) : Set E :=
  {v : E | innerSL ℝ v ∈ VariationalAnalysis.frechetNormalCone C x}

/-- Definitional unfolding of `PaperLib.Optimization.hilbertNormalCone`. -/
theorem hilbertNormalCone_def (C : Set E) (x : E) :
    hilbertNormalCone C x = {v : E | innerSL ℝ v ∈ VariationalAnalysis.frechetNormalCone C x} := by
  unfold hilbertNormalCone; rfl

@[simp, grind =] theorem mem_hilbertNormalCone_iff :
    v ∈ hilbertNormalCone C x ↔ innerSL ℝ v ∈ VariationalAnalysis.frechetNormalCone C x := Iff.rfl

/-- The Riesz-identified Fréchet (regular) subdifferential of `f : E → ℝ` restricted to `C` at `x`,
defined via `VariationalAnalysis.frechetSubdiff` of `(f · : EReal) + charIndicator C`. -/
def hilbertSubdiffOn (f : E → ℝ) (C : Set E) (x : E) : Set E :=
  {v : E | innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff
    (fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator C y) x}

/-- Definitional unfolding of `PaperLib.Optimization.hilbertSubdiffOn`. -/
theorem hilbertSubdiffOn_def (f : E → ℝ) (C : Set E) (x : E) :
    hilbertSubdiffOn f C x = {v : E | innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff
      (fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator C y) x} := by
  unfold hilbertSubdiffOn; rfl

@[simp, grind =] theorem mem_hilbertSubdiffOn_iff :
    v ∈ hilbertSubdiffOn f C x ↔ innerSL ℝ v ∈ VariationalAnalysis.frechetSubdiff
      (fun y ↦ (f y : EReal) + VariationalAnalysis.charIndicator C y) x := Iff.rfl

/-- At every point `x : E`, `hilbertNormalCone C x` is closed. -/
theorem isClosed_hilbertNormalCone (C : Set E) (x : E) : IsClosed (hilbertNormalCone C x) :=
  (VariationalAnalysis.isClosed_frechetNormalCone C x).preimage (innerSL ℝ).continuous

/-- At every point `x : E`, `hilbertNormalCone C x` is convex. -/
theorem convex_hilbertNormalCone (C : Set E) (x : E) : Convex ℝ (hilbertNormalCone C x) :=
  (VariationalAnalysis.convex_frechetNormalCone C x).linear_preimage (innerSL ℝ).toLinearMap

/-- At every point `x : E`, `hilbertSubdiffOn f C x` is closed. -/
theorem isClosed_hilbertSubdiffOn (f : E → ℝ) (C : Set E) (x : E) :
    IsClosed (hilbertSubdiffOn f C x) :=
  (VariationalAnalysis.isClosed_frechetSubdiff _ x).preimage (innerSL ℝ).continuous

/-- At every point `x : E`, `hilbertSubdiffOn f C x` is convex. -/
theorem convex_hilbertSubdiffOn (f : E → ℝ) (C : Set E) (x : E) :
    Convex ℝ (hilbertSubdiffOn f C x) :=
  (VariationalAnalysis.convex_frechetSubdiff _ x).linear_preimage (innerSL ℝ).toLinearMap

/-- On convex `C`, `hilbertNormalCone C x` is `{v | x ∈ C ∧ ∀ y ∈ C, ⟪v, y - x⟫ ≤ 0}`. -/
theorem mem_hilbertNormalCone_iff_of_convex (hC : Convex ℝ C) :
    v ∈ hilbertNormalCone C x ↔ x ∈ C ∧ ∀ y ∈ C, ⟪v, y - x⟫ ≤ 0 := by
  by_cases hx : x ∈ C
  · simp only [mem_hilbertNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC hx,
      innerSL_apply_apply, hx, true_and]
  · simp only [mem_hilbertNormalCone_iff, VariationalAnalysis.frechetNormalCone_of_notMem hx,
      mem_empty_iff_false, hx, false_and]

/-- The regular subdifferential of the zero function on `C` equals `hilbertNormalCone C`. -/
theorem hilbertSubdiffOn_zero_eq_hilbertNormalCone (C : Set E) (x : E) :
    hilbertSubdiffOn (fun _ ↦ 0) C x = hilbertNormalCone C x := by
  ext v
  simp only [mem_hilbertSubdiffOn_iff, mem_hilbertNormalCone_iff, EReal.coe_zero, zero_add,
    VariationalAnalysis.mem_frechetSubdiff_iff, VariationalAnalysis.mem_frechetNormalCone_iff]
  by_cases hx : x ∈ C
  · simp only [hx, VariationalAnalysis.charIndicator_of_mem, ne_eq, EReal.zero_ne_bot,
      EReal.zero_ne_top, not_false_eq_true, EReal.toReal_zero, zero_add, true_and]
    refine forall₂_congr fun ε _ ↦ ?_
    rw [eventually_nhdsWithin_iff]
    refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ C
    · simp only [hy, VariationalAnalysis.charIndicator_of_mem, true_implies]
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, sub_nonpos]
    · simp [hy]
  · simp [hx]

/-- `hilbertSubdiffOn f C x` depends only on the values of `f` on `C`. -/
theorem hilbertSubdiffOn_eq_of_eqOn (hfg : EqOn f₁ f₂ C) (x : E) :
    hilbertSubdiffOn f₁ C x = hilbertSubdiffOn f₂ C x := by
  have hfun : (fun y ↦ (f₁ y : EReal) + VariationalAnalysis.charIndicator C y) =
      (fun y ↦ (f₂ y : EReal) + VariationalAnalysis.charIndicator C y) :=
    funext fun y ↦ by classical exact if hy : y ∈ C then by rw [hfg hy] else by simp [hy]
  simp only [hilbertSubdiffOn_def, hfun]

/-- Membership form of exact smooth perturbation invariance for `hilbertSubdiffOn`. -/
theorem mem_hilbertSubdiffOn_add_iff_of_hasFDerivAt
    (hg : HasFDerivAt g (innerSL ℝ (gradg x)) x) :
    w ∈ hilbertSubdiffOn (fun y ↦ g y + h y) C x ↔ w - gradg x ∈ hilbertSubdiffOn h C x := by
  have hfun : (fun y ↦ ((g y + h y : ℝ) : EReal) + VariationalAnalysis.charIndicator C y) =
      (fun y ↦ ((h y : EReal) + VariationalAnalysis.charIndicator C y) + (g y : EReal)) :=
    funext fun y ↦ by
      rw [EReal.coe_add, add_comm (g y : EReal), add_assoc, add_comm (g y : EReal), ← add_assoc]
  rw [mem_hilbertSubdiffOn_iff, mem_hilbertSubdiffOn_iff, hfun,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg, ← map_sub]

/-- Exact smooth perturbation rule: adding `g` with gradient `gradg x` at `x` translates
`hilbertSubdiffOn h C x` by `gradg x`. -/
theorem hilbertSubdiffOn_add_of_hasFDerivAt (hg : HasFDerivAt g (innerSL ℝ (gradg x)) x) :
    hilbertSubdiffOn (fun y ↦ g y + h y) C x =
      (fun v ↦ gradg x + v) '' hilbertSubdiffOn h C x := by
  ext w; rw [mem_hilbertSubdiffOn_add_iff_of_hasFDerivAt hg]
  exact ⟨fun hw ↦ ⟨w - gradg x, hw, add_sub_cancel _ _⟩,
    fun ⟨_, hv, hEq⟩ ↦ hEq ▸ by simpa only [add_sub_cancel_left] using hv⟩

private lemma convex_epigraph_add_charIndicator (hh : ConvexOn ℝ C h) :
    Convex ℝ {p : E × ℝ | (h p.1 : EReal) + VariationalAnalysis.charIndicator C p.1 ≤
      (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have mem_of_le {r : E × ℝ}
      (hr : (h r.1 : EReal) + VariationalAnalysis.charIndicator C r.1 ≤ (r.2 : EReal)) : r.1 ∈ C :=
    by_contra fun hnot ↦ EReal.coe_ne_top _ (top_le_iff.1 <| by
      simpa only [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top] using hr)
  have hpC := mem_of_le hp; have hqC := mem_of_le hq
  have hp' : h p.1 ≤ p.2 := by simpa [VariationalAnalysis.charIndicator_of_mem hpC] using hp
  have hq' : h q.1 ≤ q.2 := by simpa [VariationalAnalysis.charIndicator_of_mem hqC] using hq
  have hle := hh.2 hpC hqC ha hb hab; simp only [smul_eq_mul] at hle
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    VariationalAnalysis.charIndicator_of_mem (hh.1 hpC hqC ha hb hab), add_zero,
    EReal.coe_le_coe_iff]
  nlinarith

/-- Bridge to `TauCeti.subdifferential`: for `h` convex on `C`, `hilbertSubdiffOn h C x` equals
`TauCeti.subdifferential (innerₗ E) (erealCompositeObj h (charIndicator C)) x`. -/
theorem hilbertSubdiffOn_eq_subdifferential_of_convexOn (hh : ConvexOn ℝ C h) (x : E) :
    hilbertSubdiffOn h C x =
      subdifferential (innerₗ E) (erealCompositeObj h (VariationalAnalysis.charIndicator C)) x := by
  ext v
  rw [mem_hilbertSubdiffOn_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph
      (convex_epigraph_add_charIndicator hh),
    mem_subdifferential_iff, mem_subdifferential_iff]
  simp only [erealCompositeObj_def, LinearMap.flip_apply, topDualPairing_apply,
    innerSL_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- For `h` convex on `C`, `hilbertSubdiffOn h C x` coincides with
`{v | x ∈ C ∧ ∀ y ∈ C, h x + ⟪v, y - x⟫ ≤ h y}`. -/
theorem mem_hilbertSubdiffOn_iff_of_convexOn (hh : ConvexOn ℝ C h) :
    v ∈ hilbertSubdiffOn h C x ↔ x ∈ C ∧ ∀ y ∈ C, h x + ⟪v, y - x⟫ ≤ h y := by
  rw [hilbertSubdiffOn_eq_subdifferential_of_convexOn hh, mem_subdifferential_iff]
  simp only [erealCompositeObj_def, innerₗ_apply_apply, real_inner_comm]
  by_cases hx : x ∈ C
  · simp only [hx, VariationalAnalysis.charIndicator_of_mem, add_zero, ne_eq, EReal.coe_ne_bot,
      EReal.coe_ne_top, not_false_eq_true, true_and]
    refine ⟨fun hle y hy ↦ by
      simpa only [VariationalAnalysis.charIndicator_of_mem hy, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] using hle y, fun hle y ↦ ?_⟩
    by_cases hy : y ∈ C
    · simpa only [VariationalAnalysis.charIndicator_of_mem hy, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] using hle y hy
    · rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.coe_add_top]; exact le_top
  · simp [hx]

end HilbertSubdiff

/-! ### Quadratic equality penalty and Moreau-envelope convex inequality penalty calculus -/

section PenaltyDefs
variable {E : Type*}

/-- Quadratic equality penalty `(β / 2) * ∑ i, (c i x) ^ 2` for `l` equality constraints. -/
def equalityPenalty (l : ℕ) (c : Fin l → E → ℝ) (β : ℝ) (x : E) : ℝ := (β / 2) * ∑ i, (c i x) ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.equalityPenalty`. -/
theorem equalityPenalty_def (l : ℕ) (c : Fin l → E → ℝ) (β : ℝ) (x : E) :
    equalityPenalty l c β x = (β / 2) * ∑ i, (c i x) ^ 2 := by
  unfold equalityPenalty; rfl

@[simp, grind =] theorem equalityPenalty_zero_penalty (l : ℕ) (c : Fin l → E → ℝ) (x : E) :
    equalityPenalty l c 0 x = 0 := by simp [equalityPenalty_def]

@[simp, grind =] theorem equalityPenalty_zero_dim (c : Fin 0 → E → ℝ) (β : ℝ) (x : E) :
    equalityPenalty 0 c β x = 0 := by simp [equalityPenalty_def]

/-- For `0 ≤ β`, `equalityPenalty` is nonnegative everywhere. -/
theorem equalityPenalty_nonneg {l : ℕ} {c : Fin l → E → ℝ} {β : ℝ} (hβ : 0 ≤ β) (x : E) :
    0 ≤ equalityPenalty l c β x :=
  mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Moreau-envelope penalty `(1 / (2 * β)) * (∑ i, (max 0 (z i + β * f i x)) ^ 2 - ∑ i, (z i) ^ 2)`
for `m` inequality constraints `f i x ≤ 0`. -/
def moreauIneqPenalty (m : ℕ) (f : Fin m → E → ℝ) (β : ℝ) (z : Fin m → ℝ) (x : E) : ℝ :=
  (1 / (2 * β)) * (∑ i, (max 0 (z i + β * f i x)) ^ 2 - ∑ i, (z i) ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.moreauIneqPenalty`. -/
theorem moreauIneqPenalty_def (m : ℕ) (f : Fin m → E → ℝ) (β : ℝ) (z : Fin m → ℝ) (x : E) :
    moreauIneqPenalty m f β z x =
      (1 / (2 * β)) * (∑ i, (max 0 (z i + β * f i x)) ^ 2 - ∑ i, (z i) ^ 2) := by
  unfold moreauIneqPenalty; rfl

@[simp, grind =] theorem moreauIneqPenalty_zero_dim
    (f : Fin 0 → E → ℝ) (β : ℝ) (z : Fin 0 → ℝ) (x : E) :
    moreauIneqPenalty 0 f β z x = 0 := by simp [moreauIneqPenalty_def]

end PenaltyDefs

section PenaltyGradDefs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Gradient field `β • ∑ i, c i x • gc i x` of `PaperLib.Optimization.equalityPenalty`. -/
def equalityPenaltyGrad (l : ℕ) (c : Fin l → E → ℝ) (gc : Fin l → E → E) (β : ℝ) (x : E) : E :=
  β • ∑ i, c i x • gc i x

/-- Definitional unfolding of `PaperLib.Optimization.equalityPenaltyGrad`. -/
theorem equalityPenaltyGrad_def (l : ℕ) (c : Fin l → E → ℝ) (gc : Fin l → E → E) (β : ℝ)
    (x : E) : equalityPenaltyGrad l c gc β x = β • ∑ i, c i x • gc i x := by
  unfold equalityPenaltyGrad; rfl

@[simp, grind =] theorem equalityPenaltyGrad_zero_penalty
    (l : ℕ) (c : Fin l → E → ℝ) (gc : Fin l → E → E) (x : E) :
    equalityPenaltyGrad l c gc 0 x = 0 := by simp [equalityPenaltyGrad_def]

@[simp, grind =] theorem equalityPenaltyGrad_zero_dim
    (c : Fin 0 → E → ℝ) (gc : Fin 0 → E → E) (β : ℝ) (x : E) :
    equalityPenaltyGrad 0 c gc β x = 0 := by simp [equalityPenaltyGrad_def]

/-- Gradient field `∑ i, max 0 (z i + β * f i x) • gf i x` of
`PaperLib.Optimization.moreauIneqPenalty`. -/
def moreauIneqPenaltyGrad (m : ℕ) (f : Fin m → E → ℝ) (gf : Fin m → E → E) (β : ℝ)
    (z : Fin m → ℝ) (x : E) : E := ∑ i, max 0 (z i + β * f i x) • gf i x

/-- Definitional unfolding of `PaperLib.Optimization.moreauIneqPenaltyGrad`. -/
theorem moreauIneqPenaltyGrad_def (m : ℕ) (f : Fin m → E → ℝ) (gf : Fin m → E → E) (β : ℝ)
    (z : Fin m → ℝ) (x : E) :
    moreauIneqPenaltyGrad m f gf β z x = ∑ i, max 0 (z i + β * f i x) • gf i x := by
  unfold moreauIneqPenaltyGrad; rfl

@[simp, grind =] theorem moreauIneqPenaltyGrad_zero_dim
    (f : Fin 0 → E → ℝ) (gf : Fin 0 → E → E) (β : ℝ) (z : Fin 0 → ℝ) (x : E) :
    moreauIneqPenaltyGrad 0 f gf β z x = 0 := by simp [moreauIneqPenaltyGrad_def]

end PenaltyGradDefs

section PenaltyCalculus

private lemma sq_convex_comb_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `equalityPenalty l c β` at `x` is `innerSL ℝ (equalityPenaltyGrad ...)`.
-/
theorem hasFDerivAt_equalityPenalty {l : ℕ} {c : Fin l → E → ℝ} {gc : Fin l → E → E} {β : ℝ}
    {x : E} (hc : ∀ i, HasFDerivAt (c i) (innerSL ℝ (gc i x)) x) :
    HasFDerivAt (equalityPenalty l c β) (innerSL ℝ (equalityPenaltyGrad l c gc β x)) x := by
  have hmul := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hc i).pow 2).const_mul (β / 2)
  have hfun : (fun y ↦ β / 2 * ∑ i, (c i y) ^ 2) = equalityPenalty l c β :=
    funext fun y ↦ (equalityPenalty_def l c β y).symm
  have heq : (β / 2) • ∑ i : Fin l, (2 • c i x ^ (2 - 1)) • innerSL ℝ (gc i x) =
      innerSL ℝ (equalityPenaltyGrad l c gc β x) := by
    ext v
    simp only [equalityPenaltyGrad_def, FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_smul_left, sum_inner, nsmul_eq_mul, Nat.cast_ofNat,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [hfun, heq] using hmul

private lemma abs_sub_le_of_norm_grad_le {f : E → ℝ} {g : E → E} {C : Set E} {M : ℝ}
    (hC : Convex ℝ C) (hf : ∀ z ∈ C, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hM : ∀ z ∈ C, ‖g z‖ ≤ M) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f x - f y| ≤ M * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using hC.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hf z hz).hasFDerivWithinAt)
    (fun z hz ↦ by rw [innerSL_apply_norm]; exact hM z hz) hy hx

private lemma isLipschitzGradOn_equalityPenalty_of_tail {l : ℕ} {c : Fin l → E → ℝ}
    {gc : Fin l → E → E} {L B : Fin l → ℝ} {β K : ℝ} {C : Set E}
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hB0 : ∀ i, 0 ≤ B i)
    (hc : ∀ i, IsLipschitzGradOn (L i) (c i) (gc i) C) (hB : ∀ i, ∀ x ∈ C, |c i x| ≤ B i)
    (htail : ∀ x ∈ C, ∀ y ∈ C, ‖∑ i, (c i x - c i y) • gc i y‖ ≤ K * ‖x - y‖) :
    IsLipschitzGradOn (β * (∑ i, B i * L i + K))
      (equalityPenalty l c β) (equalityPenaltyGrad l c gc β) C := by
  refine ⟨mul_nonneg hβ (add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hB0 i) (hc i).nonneg) hK),
    fun x hx ↦ hasFDerivAt_equalityPenalty fun i ↦ (hc i).hasFDerivAt hx, fun x hx y hy ↦ ?_⟩
  rw [equalityPenaltyGrad_def, equalityPenaltyGrad_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hβ, ← Finset.sum_sub_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hsplit : ∑ i : Fin l, (c i x • gc i x - c i y • gc i y) =
      (∑ i : Fin l, c i x • (gc i x - gc i y)) + ∑ i : Fin l, (c i x - c i y) • gc i y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_sub, sub_smul]; abel
  have h1 : ‖∑ i : Fin l, c i x • (gc i x - gc i y)‖ ≤ (∑ i, B i * L i) * ‖x - y‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hB i x hx) ((hc i).lipschitz hx hy) (norm_nonneg _) (hB0 i)
  linarith [hsplit ▸ norm_add_le (∑ i, c i x • (gc i x - gc i y))
    (∑ i, (c i x - c i y) • gc i y), htail x hx y hy]

/-- Domain-restricted `L`-smoothness of `equalityPenalty` from coordinatewise bounds
`|c i x| ≤ B i`, `‖gc i x‖ ≤ B i`, and `IsLipschitzGradOn (L i) (c i) (gc i) C` on convex `C`. -/
theorem isLipschitzGradOn_equalityPenalty {l : ℕ} {c : Fin l → E → ℝ} {gc : Fin l → E → E}
    {L B : Fin l → ℝ} {β : ℝ} {C : Set E} (hβ : 0 ≤ β) (hC : Convex ℝ C)
    (hB0 : ∀ i, 0 ≤ B i) (hc : ∀ i, IsLipschitzGradOn (L i) (c i) (gc i) C)
    (hB : ∀ i, ∀ x ∈ C, |c i x| ≤ B i) (hBg : ∀ i, ∀ x ∈ C, ‖gc i x‖ ≤ B i) :
    IsLipschitzGradOn (β * ∑ i, (B i * L i + (B i) ^ 2))
      (equalityPenalty l c β) (equalityPenaltyGrad l c gc β) C := by
  have hres := isLipschitzGradOn_equalityPenalty_of_tail hβ
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB0 hc hB fun x hx y hy ↦ by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hd := abs_sub_le_of_norm_grad_le hC (fun z hz ↦ (hc i).hasFDerivAt hz) (hBg i) hx hy
      rw [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul hd (hBg i y hy) (norm_nonneg _) (mul_nonneg (hB0 i) (norm_nonneg _))]
  rwa [← Finset.sum_add_distrib] at hres

/-- Jacobian-norm smoothness of `equalityPenalty`: given `|c i x| ≤ B i`, `IsLipschitzGradOn` of
each `c i`, and operator bound `‖∑ i, a i • gc i x‖ ≤ B_c * √(∑ i, (a i) ^ 2)` on convex `C`, the
penalty is smooth with constant `β * (∑ i, B i * L i + B_c ^ 2)`. -/
theorem isLipschitzGradOn_equalityPenalty_of_jacobianBound {l : ℕ} {c : Fin l → E → ℝ}
    {gc : Fin l → E → E} {L B : Fin l → ℝ} {β B_c : ℝ} {C : Set E}
    (hβ : 0 ≤ β) (hC : Convex ℝ C) (hB0 : ∀ i, 0 ≤ B i) (hBc0 : 0 ≤ B_c)
    (hc : ∀ i, IsLipschitzGradOn (L i) (c i) (gc i) C)
    (hB : ∀ i, ∀ x ∈ C, |c i x| ≤ B i)
    (hJ : ∀ x ∈ C, ∀ a : Fin l → ℝ, ‖∑ i, a i • gc i x‖ ≤ B_c * Real.sqrt (∑ i, (a i) ^ 2)) :
    IsLipschitzGradOn (β * (∑ i, B i * L i + B_c ^ 2))
      (equalityPenalty l c β) (equalityPenaltyGrad l c gc β) C := by
  refine isLipschitzGradOn_equalityPenalty_of_tail hβ (sq_nonneg _) hB0 hc hB fun x hx y hy ↦ ?_
  set u : Fin l → ℝ := fun i ↦ c i x - c i y
  have hsqrt : Real.sqrt (∑ i, (u i) ^ 2) ≤ B_c * ‖x - y‖ := by
    let φ : E → ℝ := fun z ↦ ∑ i, u i * c i z
    have hφ : ∀ z ∈ C, HasFDerivAt φ (innerSL ℝ (∑ i, u i • gc i z)) z := fun z hz ↦ by
      have heq : ∑ i : Fin l, u i • innerSL ℝ (gc i z) = innerSL ℝ (∑ i, u i • gc i z) := by
        ext v; simp
      simpa only [φ, heq] using
        HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ((hc i).hasFDerivAt hz).const_mul (u i)
    have hφ_lip := abs_sub_le_of_norm_grad_le hC hφ (fun z hz ↦ hJ z hz u) hx hy
    have hsum_nn : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [show φ x - φ y = ∑ i, (u i) ^ 2 by
      simp only [φ, ← Finset.sum_sub_distrib, ← mul_sub, sq, u], abs_of_nonneg hsum_nn] at hφ_lip
    rcases (Real.sqrt_nonneg (∑ i, (u i) ^ 2)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hBc0 (norm_nonneg _)
    · exact le_of_mul_le_mul_left (by rw [Real.mul_self_sqrt hsum_nn]; linarith) hpos
  linarith [(hJ y hy u).trans (mul_le_mul_of_nonneg_left hsqrt hBc0)]

private lemma isWeaklyConvexOn_equalityPenalty_of_step {l : ℕ} {c : Fin l → E → ℝ}
    {ρ B : Fin l → ℝ} {β : ℝ} {C : Set E} (hβ : 0 ≤ β) (hC : Convex ℝ C)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hB0 : ∀ i, 0 ≤ B i)
    (hstep : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (c i (a • x + b • y)) ^ 2 - (a * c i x + b * c i y) ^ 2 ≤
        B i * ρ i * a * b * ‖x - y‖ ^ 2) :
    IsWeaklyConvexOn (β * ∑ i, B i * ρ i) (equalityPenalty l c β) C := by
  have hscaled := (IsWeaklyConvexOn.sum (s := Finset.univ)
    (f := fun i x ↦ (1 / 2 : ℝ) * (c i x) ^ 2) hC fun i _ ↦
    isWeaklyConvexOn_iff_strongConvexOn.2 ⟨mul_nonneg (hB0 i) (hρ0 i), hC,
      fun x hx y hy a b ha hb hab ↦ by
        simp only [smul_eq_mul, neg_div]
        linarith [hstep i x hx y hy a b ha hb hab,
          sq_convex_comb_le (u := c i x) (v := c i y) ha hb hab]⟩).smul hβ
  have heq : β • (fun x ↦ ∑ i : Fin l, (1 / 2 : ℝ) * (c i x) ^ 2) = equalityPenalty l c β :=
    funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, equalityPenalty_def, ← Finset.mul_sum]; ring
  rwa [heq] at hscaled

/-- **Weak convexity of quadratic equality penalty (two-sided):** if each `c i` and `-c i` are
`ρ i`-weakly convex on convex `C` with `|c i x| ≤ B i` (`0 ≤ B i`) and `0 ≤ β`, then
`equalityPenalty l c β` is `(β * ∑ i, B i * ρ i)`-weakly convex on `C`. -/
theorem isWeaklyConvexOn_equalityPenalty {l : ℕ} {c : Fin l → E → ℝ} {ρ B : Fin l → ℝ} {β : ℝ}
    {C : Set E} (hβ : 0 ≤ β) (hC : Convex ℝ C) (hB0 : ∀ i, 0 ≤ B i)
    (hB : ∀ i, ∀ x ∈ C, |c i x| ≤ B i)
    (hpos : ∀ i, IsWeaklyConvexOn (ρ i) (c i) C)
    (hneg : ∀ i, IsWeaklyConvexOn (ρ i) (-c i) C) :
    IsWeaklyConvexOn (β * ∑ i, B i * ρ i) (equalityPenalty l c β) C := by
  refine isWeaklyConvexOn_equalityPenalty_of_step hβ hC (fun i ↦ (hpos i).nonneg) hB0
    fun i x hx y hy a b ha hb hab ↦ ?_
  have h1 := (hpos i).strongConvexOn_neg.2 hx hy ha hb hab
  have h2 := (hneg i).strongConvexOn_neg.2 hx hy ha hb hab
  simp only [Pi.neg_apply, smul_eq_mul, neg_div] at h1 h2
  set z : E := a • x + b • y; set m : ℝ := a * c i x + b * c i y
  have hdiff : |c i z - m| ≤ ρ i / 2 * a * b * ‖x - y‖ ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hm : |m| ≤ B i := by
    have htri := abs_add_le (a * c i x) (b * c i y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    nlinarith [hB i x hx, hB i y hy, show a * B i + b * B i = B i by rw [← add_mul, hab, one_mul]]
  have hsum : |c i z + m| ≤ 2 * B i := by
    linarith [abs_add_le (c i z) m, hB i z (hC hx hy ha hb hab)]
  have hmul := mul_le_mul hdiff hsum (abs_nonneg _) (by have := (hpos i).nonneg; positivity)
  have hle : (c i z) ^ 2 - m ^ 2 ≤ |c i z - m| * |c i z + m| := by
    rw [← abs_mul, show (c i z - m) * (c i z + m) = (c i z) ^ 2 - m ^ 2 by ring]
    exact le_abs_self _
  linarith

/-- **Weak convexity of quadratic equality penalty (nonnegative one-sided):** if `0 ≤ c i x ≤ B i`
on convex `C` and each `c i` is `ρ i`-weakly convex on `C` (`0 ≤ β`), then `equalityPenalty l c β`
is `(β * ∑ i, B i * ρ i)`-weakly convex on `C`. -/
theorem isWeaklyConvexOn_equalityPenalty_of_nonneg {l : ℕ} {c : Fin l → E → ℝ} {ρ B : Fin l → ℝ}
    {β : ℝ} {C : Set E} (hβ : 0 ≤ β) (hC : Convex ℝ C) (hB0 : ∀ i, 0 ≤ B i)
    (h0 : ∀ i, ∀ x ∈ C, 0 ≤ c i x) (hB : ∀ i, ∀ x ∈ C, c i x ≤ B i)
    (hpos : ∀ i, IsWeaklyConvexOn (ρ i) (c i) C) :
    IsWeaklyConvexOn (β * ∑ i, B i * ρ i) (equalityPenalty l c β) C := by
  refine isWeaklyConvexOn_equalityPenalty_of_step hβ hC (fun i ↦ (hpos i).nonneg) hB0
    fun i x hx y hy a b ha hb hab ↦ ?_
  have h1 := (hpos i).strongConvexOn_neg.2 hx hy ha hb hab
  simp only [smul_eq_mul, neg_div] at h1
  set z : E := a • x + b • y; set m : ℝ := a * c i x + b * c i y
  have hnn : 0 ≤ c i z + m := add_nonneg (h0 i z (hC hx hy ha hb hab))
    (add_nonneg (mul_nonneg ha (h0 i x hx)) (mul_nonneg hb (h0 i y hy)))
  have hsum : c i z + m ≤ 2 * B i := by
    nlinarith [hB i x hx, hB i y hy, hB i z (hC hx hy ha hb hab),
      show a * B i + b * B i = B i by rw [← add_mul, hab, one_mul]]
  have hδ : 0 ≤ ρ i / 2 * a * b * ‖x - y‖ ^ 2 := by have := (hpos i).nonneg; positivity
  have hcm : c i z - m ≤ ρ i / 2 * a * b * ‖x - y‖ ^ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hcm hnn, mul_le_mul_of_nonneg_left hsum hδ]

/-- If each constraint `c i` is affine on convex `C` (convex and concave on `C`) and `0 ≤ β`, then
`equalityPenalty l c β` is convex on `C`. -/
theorem convexOn_equalityPenalty_of_affine {l : ℕ} {c : Fin l → E → ℝ} {β : ℝ} {C : Set E}
    (hβ : 0 ≤ β) (hC : Convex ℝ C) (hconv : ∀ i, ConvexOn ℝ C (c i))
    (hconc : ∀ i, ConcaveOn ℝ C (c i)) :
    ConvexOn ℝ C (equalityPenalty l c β) := by
  have hsum : ConvexOn ℝ C (fun x ↦ ∑ i : Fin l, (c i x) ^ 2) := by
    simpa only [Finset.sum_const_zero, isWeaklyConvexOn_zero_iff] using
      IsWeaklyConvexOn.sum (s := Finset.univ) hC (ρ := fun _ ↦ 0) fun i _ ↦
        isWeaklyConvexOn_of_convexOn ⟨hC, fun x hx y hy a b ha hb hab ↦ by
          have heq : c i (a • x + b • y) = a * c i x + b * c i y := by
            have hle := (hconv i).2 hx hy ha hb hab; have hge := (hconc i).2 hx hy ha hb hab
            simp only [smul_eq_mul] at hle hge; exact le_antisymm hle hge
          simp only [smul_eq_mul, heq]; exact sq_convex_comb_le ha hb hab⟩
  exact (hsum.smul (by linarith : 0 ≤ β / 2)).congr fun _ _ ↦ by simp [equalityPenalty_def]

private lemma hasDerivAt_half_posPart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2 / 2) (max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left hs.le])
  · rw [hasDerivAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    have hmax : (max 0 s) ^ 2 ≤ s ^ 2 := by
      by_cases hs0 : 0 ≤ s
      · rw [max_eq_right hs0]
      · rw [max_eq_left (le_of_not_ge hs0)]; simpa using sq_nonneg s
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
    nlinarith [abs_nonneg s, show s ^ 2 = |s| * |s| by rw [← sq, sq_abs]]
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    simpa [max_eq_right ht.le] using hd.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right hs.le])

/-- For `0 < β`, the Fréchet derivative of `moreauIneqPenalty m f β z` at `x` is
`innerSL ℝ (moreauIneqPenaltyGrad m f gf β z x)`. -/
theorem hasFDerivAt_moreauIneqPenalty {m : ℕ} {f : Fin m → E → ℝ} {gf : Fin m → E → E} {β : ℝ}
    {z : Fin m → ℝ} {x : E} (hβ : 0 < β)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (gf i x)) x) :
    HasFDerivAt (moreauIneqPenalty m f β z)
      (innerSL ℝ (moreauIneqPenaltyGrad m f gf β z x)) x := by
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun y ↦ (1 / (2 * β)) * (max 0 (z i + β * f i y)) ^ 2)
      (innerSL ℝ (max 0 (z i + β * f i x) • gf i x)) x := fun i ↦ by
    have hdiv := ((hasDerivAt_half_posPart_sq (z i + β * f i x)).comp_hasFDerivAt x
      (((hf i).const_mul β).const_add (z i))).const_mul (1 / β)
    have hfun : (fun y ↦ (1 / β) * ((max 0 (z i + β * f i y)) ^ 2 / 2)) =
        (fun y ↦ (1 / (2 * β)) * (max 0 (z i + β * f i y)) ^ 2) := funext fun _ ↦ by ring
    have hlin : (1 / β) • (max 0 (z i + β * f i x) • (β • innerSL ℝ (gf i x))) =
        innerSL ℝ (max 0 (z i + β * f i x) • gf i x) := by
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]; field_simp [hβ.ne']
    simpa only [Function.comp_def, hfun, hlin] using hdiv
  have hfun : (fun y ↦ (∑ i : Fin m, (1 / (2 * β)) * (max 0 (z i + β * f i y)) ^ 2) -
        (1 / (2 * β)) * ∑ i, (z i) ^ 2) = moreauIneqPenalty m f β z :=
    funext fun _ ↦ by simp only [moreauIneqPenalty_def, ← Finset.mul_sum, mul_sub]
  have hlin : ∑ i : Fin m, innerSL ℝ (max 0 (z i + β * f i x) • gf i x) =
      innerSL ℝ (moreauIneqPenaltyGrad m f gf β z x) := by ext v; simp [moreauIneqPenaltyGrad_def]
  have hsub := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).sub_const
    ((1 / (2 * β)) * ∑ i, (z i) ^ 2)
  simpa only [hfun, hlin] using hsub

/-- For `0 < β` and convex constraints `f i` on convex `C`, `moreauIneqPenalty m f β z` is convex
on `C`. -/
theorem convexOn_moreauIneqPenalty {m : ℕ} {f : Fin m → E → ℝ} {β : ℝ} {z : Fin m → ℝ} {C : Set E}
    (hβ : 0 < β) (hC : Convex ℝ C) (hf : ∀ i, ConvexOn ℝ C (f i)) :
    ConvexOn ℝ C (moreauIneqPenalty m f β z) := by
  have hsum : ConvexOn ℝ C (fun x ↦ ∑ i : Fin m, (max 0 (z i + β * f i x)) ^ 2) := by
    simpa only [Finset.sum_const_zero, isWeaklyConvexOn_zero_iff] using
      IsWeaklyConvexOn.sum (s := Finset.univ) hC (ρ := fun _ ↦ 0) fun i _ ↦
        isWeaklyConvexOn_of_convexOn ⟨hC, fun x hx y hy a b ha hb hab ↦ by
          have hfi := (hf i).2 hx hy ha hb hab; simp only [smul_eq_mul] at hfi ⊢
          have harg : z i + β * f i (a • x + b • y) ≤
              a * (z i + β * f i x) + b * (z i + β * f i y) := by
            nlinarith [show z i = a * z i + b * z i by rw [← add_mul, hab, one_mul]]
          have hmax : max 0 (z i + β * f i (a • x + b • y)) ≤
              a * max 0 (z i + β * f i x) + b * max 0 (z i + β * f i y) :=
            max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
              (harg.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
          exact (pow_le_pow_left₀ (le_max_left _ _) hmax 2).trans (sq_convex_comb_le ha hb hab)⟩
  refine ((hsum.add (convexOn_const (-∑ i : Fin m, (z i) ^ 2) hC)).smul
    (by positivity : 0 ≤ 1 / (2 * β))).congr fun _ _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, moreauIneqPenalty_def, sub_eq_add_neg]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| :=
  abs_le.2
    ⟨by linarith [max_le (add_nonneg (le_max_left (0 : ℝ) a) (abs_nonneg (a - b)))
          (by linarith [le_max_right (0 : ℝ) a, neg_le_abs (a - b)] : b ≤ max 0 a + |a - b|)],
     by linarith [max_le (add_nonneg (le_max_left (0 : ℝ) b) (abs_nonneg (a - b)))
          (by linarith [le_max_right (0 : ℝ) b, le_abs_self (a - b)] : a ≤ max 0 b + |a - b|)]⟩

/-- Domain-restricted `L`-smoothness of `moreauIneqPenalty` on convex `C`, given `0 < β`,
`|f i x| ≤ B_f`, `‖gf i x‖ ≤ B_f` (`0 ≤ B_f`), and `IsLipschitzGradOn (L i) (f i) (gf i) C`. -/
theorem isLipschitzGradOn_moreauIneqPenalty {m : ℕ} {f : Fin m → E → ℝ} {gf : Fin m → E → E}
    {L : Fin m → ℝ} {β B_f : ℝ} {z : Fin m → ℝ} {C : Set E}
    (hβ : 0 < β) (hC : Convex ℝ C) (hBf0 : 0 ≤ B_f)
    (hf : ∀ i, IsLipschitzGradOn (L i) (f i) (gf i) C)
    (hBf : ∀ i, ∀ x ∈ C, |f i x| ≤ B_f) (hBg : ∀ i, ∀ x ∈ C, ‖gf i x‖ ≤ B_f) :
    IsLipschitzGradOn (∑ i, ((|z i| + β * B_f) * L i + β * B_f ^ 2))
      (moreauIneqPenalty m f β z) (moreauIneqPenaltyGrad m f gf β z) C := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ add_nonneg
      (mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hβ.le hBf0)) (hf i).nonneg)
      (mul_nonneg hβ.le (sq_nonneg _)),
    fun x hx ↦ hasFDerivAt_moreauIneqPenalty hβ fun i ↦ (hf i).hasFDerivAt hx, fun x hx y hy ↦ ?_⟩
  rw [moreauIneqPenaltyGrad_def, moreauIneqPenaltyGrad_def, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set a : ℝ := max 0 (z i + β * f i x); set b : ℝ := max 0 (z i + β * f i y)
  have hsplit : a • gf i x - b • gf i y = a • (gf i x - gf i y) + (a - b) • gf i y := by
    rw [smul_sub, sub_smul]; abel
  have ha_le : |a| ≤ |z i| + β * B_f := by
    rw [abs_of_nonneg (le_max_left _ _)]
    refine max_le (add_nonneg (abs_nonneg _) (mul_nonneg hβ.le hBf0)) ?_
    linarith [le_abs_self (z i),
      mul_le_mul_of_nonneg_left ((le_abs_self (f i x)).trans (hBf i x hx)) hβ.le]
  have h1 : ‖a • (gf i x - gf i y)‖ ≤ (|z i| + β * B_f) * L i * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul ha_le ((hf i).lipschitz hx hy) (norm_nonneg _)
      (add_nonneg (abs_nonneg _) (mul_nonneg hβ.le hBf0))
  have hdiff := abs_sub_le_of_norm_grad_le hC (fun w hw ↦ (hf i).hasFDerivAt hw) (hBg i) hx hy
  have hab : |a - b| ≤ β * B_f * ‖x - y‖ := by
    have hs := abs_max_zero_sub_max_zero_le (z i + β * f i x) (z i + β * f i y)
    rw [show z i + β * f i x - (z i + β * f i y) = β * (f i x - f i y) by ring,
      abs_mul, abs_of_pos hβ] at hs
    linarith [mul_le_mul_of_nonneg_left hdiff hβ.le]
  have h2 : ‖(a - b) • gf i y‖ ≤ β * B_f ^ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul hab (hBg i y hy) (norm_nonneg _) (by positivity : 0 ≤ β * B_f * ‖x - y‖)]
  linarith [hsplit ▸ norm_add_le (a • (gf i x - gf i y)) ((a - b) • gf i y)]

end PenaltyCalculus

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Concrete non-vacuity witness: `x ↦ -(1 / 2) * ‖x‖ ^ 2` is `1`-weakly convex on `Set.univ`. -/
theorem isWeaklyConvexOn_neg_half_norm_sq :
    IsWeaklyConvexOn 1 (fun x : E ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) univ :=
  ⟨zero_le_one, (convexOn_const (0 : ℝ) convex_univ).congr fun _ _ ↦ by ring⟩

/-- Sharpness witness: on any nontrivial real inner product space, `x ↦ -(1 / 2) * ‖x‖ ^ 2` is not
`ρ`-weakly convex on `Set.univ` for any `ρ < 1`. -/
theorem not_isWeaklyConvexOn_neg_half_norm_sq_of_lt [Nontrivial E] {ρ : ℝ} (hρ : ρ < 1) :
    ¬ IsWeaklyConvexOn ρ (fun x : E ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2) univ := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := h.convexOn.2 (mem_univ v) (mem_univ (-v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by rw [smul_neg, add_neg_cancel]
  dsimp only at hle; rw [hmid, norm_zero, norm_neg] at hle; simp only [smul_eq_mul] at hle
  nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

/-- One-sided convex witness on `[-1, 1]`: `c(x) = (1 / 2) * x ^ 2 - 1 / 4` is `0`-weakly convex
(convex) on `[-1, 1]` and satisfies `|c(x)| ≤ 1` on `[-1, 1]`. -/
private theorem isWeaklyConvexOn_quadratic_witness :
    IsWeaklyConvexOn 0 (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 - 1 / 4) (Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(1 / 2 : ℝ) * x ^ 2 - 1 / 4| ≤ 1 := by
  refine ⟨isWeaklyConvexOn_zero_iff.2 ⟨convex_Icc (-1 : ℝ) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun x hx ↦ abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩⟩
  simp only [smul_eq_mul]; linarith [sq_convex_comb_le (u := x) (v := y) ha hb hab]

/-- Sharpness of two-sidedness in `isWeaklyConvexOn_equalityPenalty`: for
`c(x) = (1 / 2) * x ^ 2 - 1 / 4` on `[-1, 1]`, `equalityPenalty 1 (fun _ ↦ c) 1` is not convex. -/
private theorem not_isWeaklyConvexOn_equalityPenalty_quadratic_witness :
    ¬ IsWeaklyConvexOn 0
      (equalityPenalty 1 (fun (_ : Fin 1) (x : ℝ) ↦ (1 / 2 : ℝ) * x ^ 2 - 1 / 4) 1)
      (Icc (-1 : ℝ) 1) := by
  rw [isWeaklyConvexOn_zero_iff]; intro h
  have hle := h.2 (show (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (show (-1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [equalityPenalty_def, Fin.sum_univ_one, smul_eq_mul] at hle; norm_num at hle

end Witnesses

end PaperLib.Optimization
