module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Difference-of-Convex (DC) Functions, Calculus, Surrogate Monotonicity, and Witnesses

Foundational infrastructure for difference-of-convex (DC) functions over real topological vector
spaces, real inner product and Hilbert spaces, finite-dimensional normed spaces, and `ℝ`:

1. **Definition and constructors**: `NonsmoothOptimization.IsDC` (`isDC_def`, `isDC_iff`,
   `IsDC.continuous`, `isDC_const`, `isDC_zero`, `ConvexOn.isDC`, `ConcaveOn.isDC`,
   `ContinuousLinearMap.isDC`, `ContinuousAffineMap.isDC`).
2. **Algebraic, lattice, and affine calculus**: `IsDC.neg`, `isDC_neg_iff`, `IsDC.add`, `IsDC.sub`,
   `IsDC.add_const`, `IsDC.sub_const`, `IsDC.const_sub`, `IsDC.smul` (arbitrary `c : ℝ`),
   `IsDC.sum`, `IsDC.sum_apply`, `IsDC.max`, `IsDC.sup`, `IsDC.min`, `IsDC.inf`, `IsDC.abs`,
   `IsDC.posPart`, `IsDC.negPart`, `IsDC.sup'`, `IsDC.inf'`, `IsDC.comp_continuousLinearMap`,
   `IsDC.comp_continuousLinear_add`, `IsDC.comp_continuousAffineMap`.
3. **Weak convexity embedding and DC surrogate monotonicity**: `isDC_norm`, `isDC_norm_sq`,
   `IsWeaklyConvex.isDC` (handling both `0 ≤ ρ` and `ρ < 0`), `IsWeaklyConcave.isDC`,
   `dcSurrogate` (`_def`, `_apply`, `_self`, `convexOn_dcSurrogate`, `continuous_dcSurrogate`,
   `sub_le_dcSurrogate`, `mem_subdifferential_dcSurrogate_iff`),
   `subdifferential_inner_nonneg`, `dc_subgradient_surrogate_inner_nonneg`,
   `dcSurrogate_inner_nonneg`, and Hilbert `clarkeGradSet` counterparts
   `clarkeGradSet_inner_nonneg_of_convexOn`,
   `clarkeGradSet_dc_subgradient_surrogate_inner_nonneg`, `mem_clarkeGradSet_dcSurrogate_iff`,
   `sub_le_dcSurrogate_of_mem_clarkeGradSet`, `dcSurrogate_clarkeGradSet_inner_nonneg`.
4. **Finite-dimensional Lipschitz regularity**: `ConvexOn.exists_lipschitzOnWith_closedBall`,
   `IsDC.exists_lipschitzOnWith_closedBall`, `IsDC.isLocallyLipschitzAt`, `IsDC.locallyLipschitz`,
   `ConvexOn.exists_lipschitzOnWith_Icc`, `IsDC.exists_lipschitzOnWith_Icc`,
   `IsDC.exists_lipschitzOnWith_neg_one_one`.
5. **Separating witnesses**: tent witness `dcTentPos` (`isDC_dcTent`, `not_convexOn_dcTent`,
   `not_isWeaklyConvex_dcTent`, `not_isWeaklyConcave_dcTent`, `exists_dc_not_isWeaklyConvex`),
   continuous non-DC cusp `continuous_sqrt_abs` / `not_isDC_sqrt_abs` /
   `exists_continuous_not_isDC`, and `[Nontrivial E]` generalizations
   `exists_nontrivial_isDC_not_isWeaklyConvex`, `not_isDC_sqrt_norm`,
   `exists_nontrivial_continuous_not_isDC`.

## References

* Gulcin Dinc Yalcin, Frank E. Curtis, *Incremental Quasi-Newton Algorithms for Solving
  Nonconvex, Nonsmooth, Finite-Sum Optimization Problems*, arXiv:2207.09788 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### Definition and Basic Constructors -/

section Basic

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A continuous function `f : E → ℝ` is *difference-of-convex (DC)* if there exist globally
convex functions `g h : E → ℝ` with `f = g - h`. -/
def IsDC (f : E → ℝ) : Prop :=
  Continuous f ∧ ∃ g h : E → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧ f = g - h

/-- Definitional characterization of `IsDC`. -/
theorem isDC_def (f : E → ℝ) :
    IsDC f ↔
      Continuous f ∧ ∃ g h : E → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧ f = g - h :=
  Iff.rfl

/-- Logical characterization of `IsDC`. -/
@[simp, grind =]
theorem isDC_iff {f : E → ℝ} :
    IsDC f ↔
      Continuous f ∧ ∃ g h : E → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧ f = g - h :=
  Iff.rfl

/-- Every DC function is continuous. -/
theorem IsDC.continuous {f : E → ℝ} (hf : IsDC f) : Continuous f := hf.1

/-- Every DC function admits a global convex-difference decomposition `f = g - h`. -/
theorem IsDC.exists_convexOn_sub {f : E → ℝ} (hf : IsDC f) :
    ∃ g h : E → ℝ, ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ h ∧ f = g - h :=
  hf.2

/-- Constant real-valued functions are DC. -/
theorem isDC_const (c : ℝ) : IsDC (fun _ : E ↦ c) :=
  ⟨continuous_const, fun _ ↦ c, 0, convexOn_const c convex_univ,
    convexOn_const (0 : ℝ) convex_univ, by ext x; simp⟩

/-- The zero function is DC. -/
theorem isDC_zero : IsDC (0 : E → ℝ) := isDC_const 0

/-- Every continuous globally convex function is DC. -/
theorem _root_.ConvexOn.isDC {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    IsDC f :=
  ⟨hcont, f, 0, hf, convexOn_const (0 : ℝ) convex_univ, by ext x; simp⟩

/-- Every continuous globally concave function is DC. -/
theorem _root_.ConcaveOn.isDC {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hcont : Continuous f) :
    IsDC f :=
  ⟨hcont, 0, -f, convexOn_const (0 : ℝ) convex_univ, hf.neg, by ext x; simp⟩

/-- Every continuous real-valued linear functional is DC. -/
theorem _root_.ContinuousLinearMap.isDC (ℓ : E →L[ℝ] ℝ) : IsDC ℓ :=
  (ℓ.toLinearMap.convexOn convex_univ).isDC ℓ.continuous

end Basic

/-! ### Algebraic, Lattice, and Affine Calculus -/

section Calculus

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Negation preserves `IsDC`. -/
theorem IsDC.neg {f : E → ℝ} (hf : IsDC f) : IsDC (-f) := by
  rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
  exact ⟨hcont.neg, h, g, hh, hg, neg_sub g h⟩

/-- Logical equivalence for negation of DC functions. -/
theorem isDC_neg_iff {f : E → ℝ} : IsDC (-f) ↔ IsDC f :=
  ⟨fun h ↦ by simpa [neg_neg] using h.neg, IsDC.neg⟩

/-- Sum of two DC functions is DC. -/
theorem IsDC.add {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ + f₂) := by
  rcases hf₁ with ⟨hc₁, g₁, h₁, hg₁, hh₁, rfl⟩
  rcases hf₂ with ⟨hc₂, g₂, h₂, hg₂, hh₂, rfl⟩
  exact ⟨hc₁.add hc₂, g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂,
    by ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring⟩

/-- Difference of two DC functions is DC. -/
theorem IsDC.sub {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add hf₂.neg

/-- Adding a constant preserves `IsDC`. -/
theorem IsDC.add_const {f : E → ℝ} (hf : IsDC f) (c : ℝ) : IsDC (fun x ↦ f x + c) :=
  hf.add (isDC_const c)

/-- Subtracting a constant preserves `IsDC`. -/
theorem IsDC.sub_const {f : E → ℝ} (hf : IsDC f) (c : ℝ) : IsDC (fun x ↦ f x - c) :=
  hf.sub (isDC_const c)

/-- Subtracting a DC function from a constant is DC. -/
theorem IsDC.const_sub {f : E → ℝ} (hf : IsDC f) (c : ℝ) : IsDC (fun x ↦ c - f x) :=
  (isDC_const c).sub hf

/-- Arbitrary real scalar multiplication `c • f` preserves `IsDC` for every `c : ℝ`. -/
theorem IsDC.smul {f : E → ℝ} (hf : IsDC f) (c : ℝ) : IsDC (c • f) := by
  rcases le_total 0 c with hc | hc
  · rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
    refine ⟨hcont.const_smul c, c • g, c • h, hg.smul hc, hh.smul hc, ?_⟩
    ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  · have hpos : IsDC ((-c) • f) := by
      rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
      refine ⟨hcont.const_smul (-c), (-c) • g, (-c) • h, hg.smul (neg_nonneg.2 hc),
        hh.smul (neg_nonneg.2 hc), ?_⟩
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    simpa [neg_smul, neg_neg] using hpos.neg

/-- Finite sums of DC functions are DC. -/
theorem IsDC.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsDC (f i)) : IsDC (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDC_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise finite sums of DC functions are DC. -/
theorem IsDC.sum_apply {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsDC (f i)) : IsDC (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from
    funext fun x ↦ (Finset.sum_apply x s f).symm]
  exact IsDC.sum s hf

/-- Pointwise maximum of two DC functions is DC. -/
theorem IsDC.max {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) :
    IsDC (fun x ↦ max (f₁ x) (f₂ x)) := by
  rcases hf₁ with ⟨hc₁, g₁, h₁, hg₁, hh₁, rfl⟩
  rcases hf₂ with ⟨hc₂, g₂, h₂, hg₂, hh₂, rfl⟩
  refine ⟨hc₁.max hc₂, (g₁ + h₂) ⊔ (g₂ + h₁), h₁ + h₂,
    (hg₁.add hh₂).sup (hg₂.add hh₁), hh₁.add hh₂, ?_⟩
  ext x
  simp only [Pi.sub_apply, Pi.sup_apply, Pi.add_apply]
  rcases le_total (g₁ x - h₁ x) (g₂ x - h₂ x) with hle | hle
  · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
  · rw [max_eq_left hle, max_eq_left (by linarith)]; ring

/-- Lattice supremum `f₁ ⊔ f₂` of two DC functions is DC. -/
theorem IsDC.sup {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ ⊔ f₂) :=
  hf₁.max hf₂

/-- Pointwise minimum of two DC functions is DC. -/
theorem IsDC.min {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) :
    IsDC (fun x ↦ min (f₁ x) (f₂ x)) := by
  have hmax : IsDC (fun x ↦ Max.max (-f₁ x) (-f₂ x)) := hf₁.neg.max hf₂.neg
  convert hmax.neg using 1
  ext x
  simp only [Pi.neg_apply]
  rcases le_total (f₁ x) (f₂ x) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

/-- Lattice infimum `f₁ ⊓ f₂` of two DC functions is DC. -/
theorem IsDC.inf {f₁ f₂ : E → ℝ} (hf₁ : IsDC f₁) (hf₂ : IsDC f₂) : IsDC (f₁ ⊓ f₂) :=
  hf₁.min hf₂

/-- Absolute value of a DC function is DC. -/
theorem IsDC.abs {f : E → ℝ} (hf : IsDC f) : IsDC (fun x ↦ |f x|) := by
  simpa [abs_eq_max_neg] using hf.max hf.neg

/-- Positive part `x ↦ max 0 (f x)` of a DC function is DC. -/
theorem IsDC.posPart {f : E → ℝ} (hf : IsDC f) : IsDC (fun x ↦ Max.max 0 (f x)) :=
  isDC_zero.max hf

/-- Negative part `x ↦ max 0 (-f x)` of a DC function is DC. -/
theorem IsDC.negPart {f : E → ℝ} (hf : IsDC f) : IsDC (fun x ↦ Max.max 0 (-f x)) :=
  isDC_zero.max hf.neg

/-- Finite nonempty pointwise supremum of DC functions is DC. -/
theorem IsDC.sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsDC (f i)) : IsDC (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hf' : ∀ i ∈ s, IsDC (f i) := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have hmax := (hf a (Finset.mem_cons_self a s)).max (ih hf')
      rw [show (fun x ↦ (Finset.cons a s ha).sup' _ fun i ↦ f i x) =
        fun x ↦ Max.max (f a x) (s.sup' hs fun i ↦ f i x) from
        funext fun x ↦ Finset.sup'_cons hs (f := fun i ↦ f i x)]
      exact hmax

/-- Finite nonempty pointwise infimum of DC functions is DC. -/
theorem IsDC.inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsDC (f i)) : IsDC (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hf' : ∀ i ∈ s, IsDC (f i) := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have hmin := (hf a (Finset.mem_cons_self a s)).min (ih hf')
      rw [show (fun x ↦ (Finset.cons a s ha).inf' _ fun i ↦ f i x) =
        fun x ↦ Min.min (f a x) (s.inf' hs fun i ↦ f i x) from
        funext fun x ↦ Finset.inf'_cons hs (f := fun i ↦ f i x)]
      exact hmin

end Calculus

section Composition

/-- Precomposition of a DC function with a continuous linear map is DC. -/
theorem IsDC.comp_continuousLinearMap {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {f : F → ℝ} (hf : IsDC f) (L : E →L[ℝ] F) : IsDC (f ∘ L) := by
  rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
  refine ⟨hcont.comp L.continuous, g ∘ L, h ∘ L, ?_, ?_, rfl⟩
  · simpa using hg.comp_linearMap L.toLinearMap
  · simpa using hh.comp_linearMap L.toLinearMap

/-- Precomposition of a DC function with an affine shift `x ↦ L x + b` is DC. -/
theorem IsDC.comp_continuousLinear_add {E F : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F] [Module ℝ F]
    {f : F → ℝ} (hf : IsDC f) (L : E →L[ℝ] F) (b : F) :
    IsDC (fun x ↦ f (L x + b)) := by
  rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
  refine ⟨hcont.comp (L.continuous.add continuous_const),
    fun x ↦ g (L x + b), fun x ↦ h (L x + b), ?_, ?_, rfl⟩
  · simpa [Function.comp_def] using (hg.translate_left b).comp_linearMap L.toLinearMap
  · simpa [Function.comp_def] using (hh.translate_left b).comp_linearMap L.toLinearMap

variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]

/-- Precomposition of a DC function with a `ContinuousAffineMap` is DC. -/
theorem IsDC.comp_continuousAffineMap {f : F → ℝ} (hf : IsDC f) (A : E →ᴬ[ℝ] F) :
    IsDC (f ∘ A) := by
  rcases hf with ⟨hcont, g, h, hg, hh, rfl⟩
  refine ⟨hcont.comp A.continuous, g ∘ A, h ∘ A, ?_, ?_, rfl⟩
  · simpa using hg.comp_affineMap (A : E →ᵃ[ℝ] F)
  · simpa using hh.comp_affineMap (A : E →ᵃ[ℝ] F)

/-- Every continuous real-valued affine functional is DC. -/
theorem _root_.ContinuousAffineMap.isDC (a : E →ᴬ[ℝ] ℝ) : IsDC a := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.id ℝ ℝ).isDC).comp_continuousAffineMap a

end Composition

/-! ### Weak Convexity Embedding and DC Surrogate Monotonicity -/

section NormedDC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm `x ↦ ‖x‖` is DC on any real normed space. -/
theorem isDC_norm : IsDC (fun x : E ↦ ‖x‖) :=
  convexOn_univ_norm.isDC continuous_norm

private lemma convexOn_univ_norm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hconv : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  exact hsq.trans hconv

/-- The squared norm `x ↦ ‖x‖ ^ 2` is DC on any real normed space. -/
theorem isDC_norm_sq : IsDC (fun x : E ↦ ‖x‖ ^ 2) :=
  convexOn_univ_norm_sq.isDC (continuous_norm.pow 2)

end NormedDC

section InnerProductDC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every continuous globally weakly convex function is DC (handling both `0 ≤ ρ` and `ρ < 0`). -/
theorem IsWeaklyConvex.isDC {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) : IsDC f := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · refine ⟨hcont, fun x ↦ f x + (ρ / 2) * ‖x‖ ^ 2, fun x ↦ (ρ / 2) * ‖x‖ ^ 2,
      isWeaklyConvex_iff.1 hf, ?_, by ext x; simp only [Pi.sub_apply]; ring⟩
    simpa [Pi.smul_apply, smul_eq_mul] using
      convexOn_univ_norm_sq.smul (by positivity : 0 ≤ ρ / 2)
  · have hf0 : IsWeaklyConvex 0 f := hf.mono hρ.le
    have hcvx : ConvexOn ℝ Set.univ f := by
      simpa [isWeaklyConvex_iff] using hf0
    exact hcvx.isDC hcont

/-- Every continuous globally weakly concave function is DC. -/
theorem IsWeaklyConcave.isDC {ρ : ℝ} {f : E → ℝ}
    (hf : IsWeaklyConcave ρ f) (hcont : Continuous f) : IsDC f := by
  have hneg : IsDC (-f) := (isWeaklyConcave_iff.1 hf).isDC hcont.neg
  simpa [neg_neg] using hneg.neg

/-- The convex DC surrogate (majorant) obtained by linearizing `h` at `x₀` with subgradient `v_h`:
`dcSurrogate g h x₀ v_h z = g z - (h x₀ + ⟪v_h, z - x₀⟫)`. -/
def dcSurrogate (g h : E → ℝ) (x₀ v_h z : E) : ℝ :=
  g z - (h x₀ + ⟪v_h, z - x₀⟫)

/-- Definitional unfolding of `dcSurrogate`. -/
theorem dcSurrogate_def (g h : E → ℝ) (x₀ v_h z : E) :
    dcSurrogate g h x₀ v_h z = g z - (h x₀ + ⟪v_h, z - x₀⟫) := rfl

/-- Evaluation formula for `dcSurrogate`. -/
@[simp, grind =]
theorem dcSurrogate_apply (g h : E → ℝ) (x₀ v_h z : E) :
    dcSurrogate g h x₀ v_h z = g z - (h x₀ + ⟪v_h, z - x₀⟫) := rfl

/-- At the base point `x₀`, `dcSurrogate g h x₀ v_h` matches `g - h`. -/
theorem dcSurrogate_self (g h : E → ℝ) (x₀ v_h : E) :
    dcSurrogate g h x₀ v_h x₀ = (g - h) x₀ := by
  simp [dcSurrogate]

/-- If `g` is globally convex, then `dcSurrogate g h x₀ v_h` is globally convex. -/
theorem convexOn_dcSurrogate {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (h : E → ℝ) (x₀ v_h : E) :
    ConvexOn ℝ Set.univ (dcSurrogate g h x₀ v_h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dcSurrogate_apply, smul_eq_mul]
  have hcvx := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hcvx
  have hlin : ⟪v_h, a • x + b • y - x₀⟫ = a * ⟪v_h, x - x₀⟫ + b * ⟪v_h, y - x₀⟫ := by
    have hcomb : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      conv_lhs => rw [← one_smul ℝ x₀, ← hab, add_smul]
      module
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hconst : h x₀ = a * h x₀ + b * h x₀ := by rw [← add_mul, hab, one_mul]
  linarith

/-- Continuity of `dcSurrogate g h x₀ v_h` whenever `g` is continuous. -/
theorem continuous_dcSurrogate {g : E → ℝ} (hcont : Continuous g) (h : E → ℝ) (x₀ v_h : E) :
    Continuous (dcSurrogate g h x₀ v_h) :=
  hcont.sub (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))

/-- Majorization property: whenever `v_h ∈ ∂h(x₀)`, `g - h ≤ dcSurrogate g h x₀ v_h`. -/
theorem sub_le_dcSurrogate {g h : E → ℝ} {x₀ v_h : E}
    (hv_h : v_h ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (h z : EReal)) x₀) (z : E) :
    (g - h) z ≤ dcSurrogate g h x₀ v_h z := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv_h
  have hsub := hv_h z
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  simp only [Pi.sub_apply, dcSurrogate_apply]
  linarith

/-- Subdifferential shift equivalence for `dcSurrogate g h x₀ v_h`. -/
theorem mem_subdifferential_dcSurrogate_iff {g h : E → ℝ} {x₀ v_h x w : E} :
    w ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (dcSurrogate g h x₀ v_h z : EReal)) x ↔
      w + v_h ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [innerₗ_apply_apply, dcSurrogate_apply]
  have hsplit : ⟪v_h, z - x₀⟫ = ⟪v_h, z - x⟫ + ⟪v_h, x - x₀⟫ := by
    rw [show z - x₀ = (z - x) + (x - x₀) by abel, inner_add_right]
  have hadd : ⟪z - x, w + v_h⟫ = ⟪z - x, w⟫ + ⟪v_h, z - x⟫ := by
    rw [inner_add_right, real_inner_comm (z - x) v_h]
  exact ⟨fun hz ↦ by linarith, fun hz ↦ by linarith⟩

/-- Direct convex subgradient monotonicity for `TauCeti.subdifferential`. -/
theorem subdifferential_inner_nonneg {g : E → ℝ} {x y v_g v_g' : E}
    (hv : v_g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) x)
    (hv' : v_g' ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) y) :
    0 ≤ ⟪v_g' - v_g, y - x⟫ := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv hv'
  have h1 := hv y
  have h2 := hv' x
  rw [innerₗ_apply_apply, real_inner_comm] at h1 h2
  rw [show x - y = -(y - x) by abel, inner_neg_right] at h2
  rw [inner_sub_left]
  linarith

/-- Monotonicity of shifted DC surrogate subgradients `v_g - v_h`: for any `v_h : E`,
`0 ≤ ⟪(v_g' - v_h) - (v_g - v_h), y - x⟫`. -/
theorem dc_subgradient_surrogate_inner_nonneg {g : E → ℝ} {x y v_g v_g' : E} (v_h : E)
    (hv : v_g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) x)
    (hv' : v_g' ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (g z : EReal)) y) :
    0 ≤ ⟪(v_g' - v_h) - (v_g - v_h), y - x⟫ := by
  rw [show (v_g' - v_h) - (v_g - v_h) = v_g' - v_g by abel]
  exact subdifferential_inner_nonneg hv hv'

/-- Direct subdifferential monotonicity on `dcSurrogate g h x₀ v_h`. -/
theorem dcSurrogate_inner_nonneg {g h : E → ℝ} {x₀ v_h x y w w' : E}
    (hw : w ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (dcSurrogate g h x₀ v_h z : EReal)) x)
    (hw' : w' ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (dcSurrogate g h x₀ v_h z : EReal)) y) :
    0 ≤ ⟪w' - w, y - x⟫ :=
  subdifferential_inner_nonneg hw hw'

section Complete

variable [CompleteSpace E]

/-- Direct convex subgradient monotonicity for `clarkeGradSet` via
`clarkeGradSet_eq_subdifferential_of_convexOn`. -/
theorem clarkeGradSet_inner_nonneg_of_convexOn {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g) {x y v_g v_g' : E}
    (hv : v_g ∈ clarkeGradSet g x) (hv' : v_g' ∈ clarkeGradSet g y) :
    0 ≤ ⟪v_g' - v_g, y - x⟫ := by
  rw [clarkeGradSet_eq_subdifferential_of_convexOn hg hcont.continuousAt] at hv hv'
  exact subdifferential_inner_nonneg hv hv'

/-- `clarkeGradSet` version of DC affine-underestimator surrogate monotonicity: for continuous
convex `g`, `v_g ∈ clarkeGradSet g x`, `v_g' ∈ clarkeGradSet g y`, and any `v_h : E`,
`0 ≤ ⟪(v_g' - v_h) - (v_g - v_h), y - x⟫`. -/
theorem clarkeGradSet_dc_subgradient_surrogate_inner_nonneg {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g) {x y v_g v_g' : E} (v_h : E)
    (hv : v_g ∈ clarkeGradSet g x) (hv' : v_g' ∈ clarkeGradSet g y) :
    0 ≤ ⟪(v_g' - v_h) - (v_g - v_h), y - x⟫ := by
  rw [clarkeGradSet_eq_subdifferential_of_convexOn hg hcont.continuousAt] at hv hv'
  exact dc_subgradient_surrogate_inner_nonneg v_h hv hv'

/-- Clarke subdifferential shift rule for `dcSurrogate g h x₀ v_h`. -/
theorem mem_clarkeGradSet_dcSurrogate_iff {g h : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g) {x₀ v_h x w : E} :
    w ∈ clarkeGradSet (dcSurrogate g h x₀ v_h) x ↔ w + v_h ∈ clarkeGradSet g x := by
  rw [clarkeGradSet_eq_subdifferential_of_convexOn
      (convexOn_dcSurrogate hg h x₀ v_h) (continuous_dcSurrogate hcont h x₀ v_h).continuousAt,
    clarkeGradSet_eq_subdifferential_of_convexOn hg hcont.continuousAt]
  exact mem_subdifferential_dcSurrogate_iff

/-- Majorization property of `dcSurrogate` from a Clarke subgradient of `h`. -/
theorem sub_le_dcSurrogate_of_mem_clarkeGradSet {g h : E → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hcont : Continuous h) {x₀ v_h : E}
    (hv_h : v_h ∈ clarkeGradSet h x₀) (z : E) :
    (g - h) z ≤ dcSurrogate g h x₀ v_h z := by
  rw [clarkeGradSet_eq_subdifferential_of_convexOn hh hcont.continuousAt] at hv_h
  exact sub_le_dcSurrogate hv_h z

/-- Monotonicity of `clarkeGradSet (dcSurrogate g h x₀ v_h)`. -/
theorem dcSurrogate_clarkeGradSet_inner_nonneg {g h : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g) {x₀ v_h x y w w' : E}
    (hw : w ∈ clarkeGradSet (dcSurrogate g h x₀ v_h) x)
    (hw' : w' ∈ clarkeGradSet (dcSurrogate g h x₀ v_h) y) :
    0 ≤ ⟪w' - w, y - x⟫ :=
  clarkeGradSet_inner_nonneg_of_convexOn (convexOn_dcSurrogate hg h x₀ v_h)
    (continuous_dcSurrogate hcont h x₀ v_h) hw hw'

end Complete

end InnerProductDC

/-! ### Finite-Dimensional Local Lipschitz Regularity -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every globally convex function on a finite-dimensional real normed space is Lipschitz on every
closed ball `Metric.closedBall x₀ r`. -/
theorem _root_.ConvexOn.exists_lipschitzOnWith_closedBall {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x₀ : E) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Metric.closedBall x₀ r) := by
  let R : ℝ := max r 0 + 1
  have hcomp : IsCompact (Metric.closedBall x₀ (R + 1)) := isCompact_closedBall x₀ (R + 1)
  have hbdd : Bornology.IsBounded (g '' Metric.ball x₀ (R + 1)) :=
    (hcomp.image hg.locallyLipschitz.continuous).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  obtain ⟨K, hK⟩ :=
    (hg.subset (Set.subset_univ _) (convex_ball x₀ (R + 1))).exists_lipschitzOnWith_of_isBounded
      (r' := R) (lt_add_one R) hbdd
  refine ⟨K, hK.mono (Metric.closedBall_subset_ball ?_)⟩
  dsimp [R]; linarith [le_max_left r 0]

/-- Every DC function on a finite-dimensional real normed space is Lipschitz on every closed ball
`Metric.closedBall x₀ r`. -/
theorem IsDC.exists_lipschitzOnWith_closedBall {f : E → ℝ} (hf : IsDC f) (x₀ : E) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall x₀ r) := by
  rcases hf with ⟨_, g, h, hg, hh, rfl⟩
  obtain ⟨Kg, hKg⟩ := hg.exists_lipschitzOnWith_closedBall x₀ r
  obtain ⟨Kh, hKh⟩ := hh.exists_lipschitzOnWith_closedBall x₀ r
  refine ⟨Kg + Kh, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hgx := hKg.dist_le_mul x hx y hy
  have hhx := hKh.dist_le_mul x hx y hy
  rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply, NNReal.coe_add, add_mul]
  calc |(g x - h x) - (g y - h y)|
      = |(g x - g y) - (h x - h y)| := by ring_nf
    _ ≤ |g x - g y| + |h x - h y| := abs_sub _ _
    _ ≤ (Kg : ℝ) * dist x y + (Kh : ℝ) * dist x y := by
        rw [Real.dist_eq] at hgx hhx; exact add_le_add hgx hhx

/-- Every DC function on a finite-dimensional real normed space is locally Lipschitz at every point.
-/
theorem IsDC.isLocallyLipschitzAt {f : E → ℝ} (hf : IsDC f) (x : E) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  rcases hf with ⟨_, g, h, hg, hh, rfl⟩
  have hg_at := VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg
    hg.locallyLipschitz.continuous.continuousAt (x := x)
  have hh_at := VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hh
    hh.locallyLipschitz.continuous.continuousAt (x := x)
  rw [sub_eq_add_neg]
  exact hg_at.add hh_at.neg

/-- Every DC function on a finite-dimensional real normed space is globally `LocallyLipschitz`. -/
theorem IsDC.locallyLipschitz {f : E → ℝ} (hf : IsDC f) : LocallyLipschitz f :=
  VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 hf.isLocallyLipschitzAt

end FiniteDim

section RealIntervals

private lemma Icc_subset_closedBall_abs (a b : ℝ) :
    Set.Icc a b ⊆ Metric.closedBall (0 : ℝ) (max |a| |b|) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  have ha : -max |a| |b| ≤ a :=
    neg_le.2 ((le_abs_self (-a)).trans (by rw [abs_neg]; exact le_max_left _ _))
  have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
  exact ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- Every globally convex function `g : ℝ → ℝ` is Lipschitz on any closed interval `[a, b]`. -/
theorem _root_.ConvexOn.exists_lipschitzOnWith_Icc {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Set.Icc a b) := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith_closedBall 0 (max |a| |b|)
  exact ⟨K, hK.mono (Icc_subset_closedBall_abs a b)⟩

/-- Every DC function `f : ℝ → ℝ` is Lipschitz on any closed interval `[a, b]`. -/
theorem IsDC.exists_lipschitzOnWith_Icc {f : ℝ → ℝ} (hf : IsDC f) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Set.Icc a b) := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_closedBall 0 (Max.max |a| |b|)
  exact ⟨K, hK.mono (Icc_subset_closedBall_abs a b)⟩

/-- Every DC function on `ℝ` is Lipschitz on `[-1, 1]`. -/
theorem IsDC.exists_lipschitzOnWith_neg_one_one {f : ℝ → ℝ} (hf : IsDC f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Set.Icc (-1 : ℝ) 1) :=
  hf.exists_lipschitzOnWith_Icc (-1) 1

end RealIntervals

/-! ### Separating and Non-DC Witnesses -/

section Witnesses

/-- The compactly supported piecewise-linear tent function `t ↦ max 0 (1 - |t|)` on `ℝ`. -/
def dcTentPos (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- Definitional unfolding of `dcTentPos`. -/
theorem dcTentPos_def (t : ℝ) : dcTentPos t = max 0 (1 - |t|) := rfl

/-- Evaluation formula for `dcTentPos`. -/
@[simp, grind =]
theorem dcTentPos_apply (t : ℝ) : dcTentPos t = max 0 (1 - |t|) := rfl

/-- `dcTentPos` is DC via `max 0 (|t| - 1) - (|t| - 1)`. -/
theorem isDC_dcTent : IsDC dcTentPos := by
  have hh : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| - 1) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have h1 : |a * x + b * y| ≤ a * |x| + b * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      linarith [show (1 : ℝ) = a * 1 + b * 1 by rw [← add_mul, hab, one_mul]]⟩
  have hg : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max 0 (|t| - 1)) :=
    (convexOn_const (0 : ℝ) convex_univ).sup hh
  refine ⟨continuous_const.max (continuous_const.sub continuous_abs),
    fun t ↦ max 0 (|t| - 1), fun t ↦ |t| - 1, hg, hh, ?_⟩
  ext t
  simp only [dcTentPos_apply, Pi.sub_apply]
  rcases le_total |t| 1 with ht | ht
  · rw [max_eq_left (by linarith : |t| - 1 ≤ 0), max_eq_right (by linarith : 0 ≤ 1 - |t|)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ |t| - 1), max_eq_left (by linarith : 1 - |t| ≤ 0)]
    ring

/-- The tent function `t ↦ max 0 (1 - |t|)` is not `ρ`-weakly convex for any `ρ : ℝ`. -/
theorem not_isWeaklyConvex_dcTent :
    ∀ ρ : ℝ, ¬ IsWeaklyConvex ρ (fun t : ℝ ↦ max 0 (1 - |t|)) := by
  intro ρ hρ
  let t : ℝ := 1 / (|ρ| + 2)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]; linarith [abs_nonneg ρ]
  have hc := (isWeaklyConvex_iff_secant.1 hρ) t (-t) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (-t) = 0 by ring,
    show t - -t = 2 * t by ring, Real.norm_eq_abs, abs_mul, abs_two, abs_of_pos ht_pos,
    abs_zero, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    abs_neg, abs_of_pos ht_pos, max_eq_right (by linarith : 0 ≤ 1 - t)] at hc
  have hρt : ρ * t < 1 := by
    calc ρ * t ≤ |ρ| * t := mul_le_mul_of_nonneg_right (le_abs_self ρ) ht_pos.le
      _ = |ρ| / (|ρ| + 2) := by dsimp [t]; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  nlinarith

/-- The tent function `dcTentPos` is not globally convex on `ℝ`. -/
theorem not_convexOn_dcTent : ¬ ConvexOn ℝ Set.univ dcTentPos := by
  intro h
  have hc := h.2 (mem_univ (-1)) (mem_univ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, dcTentPos_apply] at hc
  norm_num at hc

/-- The tent function `t ↦ max 0 (1 - |t|)` is not `ρ`-weakly concave for any `ρ : ℝ`. -/
theorem not_isWeaklyConcave_dcTent :
    ∀ ρ : ℝ, ¬ IsWeaklyConcave ρ (fun t : ℝ ↦ max 0 (1 - |t|)) := by
  intro ρ hρ
  let s : ℝ := 1 / (|ρ| + 2)
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 2 := by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg ρ]
  have hc := (isWeaklyConvex_iff_secant.1 (isWeaklyConcave_iff.1 hρ)) (1 - s) (1 + s)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Pi.neg_apply, smul_eq_mul] at hc
  rw [show (1 / 2) * (1 - s) + (1 / 2) * (1 + s) = 1 by ring,
    show (1 - s) - (1 + s) = -(2 * s) by ring, Real.norm_eq_abs, abs_neg, abs_mul, abs_two,
    abs_of_pos hs_pos, abs_one, sub_self, max_self, neg_zero,
    abs_of_nonneg (by linarith : 0 ≤ 1 - s),
    abs_of_nonneg (by linarith : 0 ≤ 1 + s),
    show 1 - (1 - s) = s by ring, max_eq_right hs_pos.le,
    max_eq_left (by linarith : 1 - (1 + s) ≤ 0)] at hc
  have hρs : ρ * s < 1 := by
    calc ρ * s ≤ |ρ| * s := mul_le_mul_of_nonneg_right (le_abs_self ρ) hs_pos.le
      _ = |ρ| / (|ρ| + 2) := by dsimp [s]; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  nlinarith

/-- Separating witness on `ℝ`: existence of a DC function that is not `ρ`-weakly convex for any
`ρ : ℝ`. -/
theorem exists_dc_not_isWeaklyConvex :
    ∃ f : ℝ → ℝ, IsDC f ∧ ∀ ρ : ℝ, ¬ IsWeaklyConvex ρ f :=
  ⟨dcTentPos, isDC_dcTent, not_isWeaklyConvex_dcTent⟩

/-- Continuity of `t ↦ Real.sqrt |t|` on `ℝ`. -/
theorem continuous_sqrt_abs : Continuous (fun t : ℝ ↦ Real.sqrt |t|) :=
  Real.continuous_sqrt.comp continuous_abs

/-- The continuous function `t ↦ Real.sqrt |t|` is not DC on `ℝ` (every DC function on `ℝ` is
Lipschitz on `[-1, 1]`). -/
theorem not_isDC_sqrt_abs : ¬ IsDC (fun t : ℝ ↦ Real.sqrt |t|) := by
  intro hf
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_neg_one_one
  let t : ℝ := 1 / ((K : ℝ) ^ 2 + 2)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]; nlinarith
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht_le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist := hK.dist_le_mul t ht_mem 0 h0_mem
  rw [Real.dist_eq, Real.dist_eq, abs_zero, Real.sqrt_zero, sub_zero, sub_zero,
    abs_of_pos ht_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
  have hsq : t ≤ (K : ℝ) ^ 2 * t ^ 2 := by
    calc t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht_pos.le).symm
      _ ≤ ((K : ℝ) * t) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg t]) hdist
      _ = (K : ℝ) ^ 2 * t ^ 2 := mul_pow _ _ 2
  have hmul : (K : ℝ) ^ 2 * t < 1 := by
    calc (K : ℝ) ^ 2 * t = (K : ℝ) ^ 2 / ((K : ℝ) ^ 2 + 2) := by dsimp [t]; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  nlinarith

/-- Continuous non-DC witness on `ℝ`: `t ↦ Real.sqrt |t|` is continuous yet not DC. -/
theorem exists_continuous_not_isDC : ∃ f : ℝ → ℝ, Continuous f ∧ ¬ IsDC f :=
  ⟨fun t ↦ Real.sqrt |t|, continuous_sqrt_abs, not_isDC_sqrt_abs⟩

/-- On any nontrivial real inner product space `E`, `x ↦ max 0 (1 - ‖x‖)` is a non-constant DC
function that is not `ρ`-weakly convex for any `ρ : ℝ`. -/
theorem exists_nontrivial_isDC_not_isWeaklyConvex (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x y : E), f x ≠ f y ∧ IsDC f ∧ ∀ ρ : ℝ, ¬ IsWeaklyConvex ρ f := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let f : E → ℝ := fun x ↦ max 0 (1 - ‖x‖)
  refine ⟨f, 0, (1 / ‖u‖) • u, ?_, ?_, fun ρ hρ ↦ ?_⟩
  · dsimp only [f]
    rw [norm_zero, sub_zero, max_eq_right zero_le_one, norm_smul,
      Real.norm_of_nonneg (by positivity), one_div_mul_cancel hu_pos.ne', sub_self, max_self]
    norm_num
  · simpa [f, Pi.sub_apply] using IsDC.posPart ((isDC_const 1).sub (isDC_norm (E := E)))
  · let t : ℝ := 1 / ((|ρ| + 2) * ‖u‖)
    have ht_pos : 0 < t := by positivity
    have htu_le : t * ‖u‖ ≤ 1 := by
      dsimp [t]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg ρ]
    have hc := (isWeaklyConvex_iff_secant.1 hρ) (t • u) (-(t • u)) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (t • u) + (1 / 2 : ℝ) • (-(t • u)) = 0 by rw [smul_neg, add_neg_cancel],
      show t • u - -(t • u) = (2 * t) • u by module] at hc
    simp only [f, norm_zero, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), norm_neg,
      norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * t),
      max_eq_right (by linarith : 0 ≤ 1 - t * ‖u‖)] at hc
    have hρtu : ρ * (t * ‖u‖) < 1 := by
      calc ρ * (t * ‖u‖) ≤ |ρ| * (t * ‖u‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self ρ) (mul_nonneg ht_pos.le hu_pos.le)
        _ = |ρ| / (|ρ| + 2) := by dsimp [t]; field_simp
        _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
    nlinarith [mul_pos ht_pos hu_pos]

/-- On any nontrivial real normed space `E`, `x ↦ Real.sqrt ‖x‖` is not DC. -/
theorem not_isDC_sqrt_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsDC (fun x : E ↦ Real.sqrt ‖x‖) := by
  intro hf
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hcomp : IsDC (fun t : ℝ ↦ Real.sqrt (|t| * ‖u‖)) := by
    have hL := hf.comp_continuousLinearMap L
    simpa [L, Function.comp_def, norm_smul, Real.norm_eq_abs] using hL
  have hscaled : IsDC (fun t : ℝ ↦ Real.sqrt |t|) := by
    have hs := hcomp.smul (Real.sqrt ‖u‖)⁻¹
    convert hs using 1
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.sqrt_mul (abs_nonneg t)]
    have hsqrt_ne : Real.sqrt ‖u‖ ≠ 0 := Real.sqrt_ne_zero'.2 hu_pos
    field_simp
  exact not_isDC_sqrt_abs hscaled

/-- On any nontrivial real normed space `E`, `x ↦ Real.sqrt ‖x‖` is continuous yet not DC. -/
theorem exists_nontrivial_continuous_not_isDC (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f : E → ℝ, Continuous f ∧ ¬ IsDC f :=
  ⟨fun x ↦ Real.sqrt ‖x‖, Real.continuous_sqrt.comp continuous_norm, not_isDC_sqrt_norm⟩

end Witnesses

end NonsmoothOptimization
