module

public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Local Zero-Trace First-Order Sobolev Spaces `W^{1,p}_{0,\mathrm{loc}}(Ω)`

This module develops local homogeneous Dirichlet first-order Sobolev spaces on arbitrary
(possibly unbounded) open subsets `Ω` of finite-dimensional real inner product spaces `E`,
proved under standard Lean axioms:

1. **Real local zero-trace Sobolev predicate (`MeasureTheory.MemW1p0Loc`)**: `u : E → ℝ` belongs to
   `W^{1,p}_{0,\mathrm{loc}}(Ω, μ)` (`1 ≤ p ≤ ∞`) when on every bounded open subset `W ≤ Ω` it is
   represented almost everywhere by an element of `TauCeti.W1p μ W p` lying in the closure of
   restricted test functions from `𝓓(Ω, ℝ)`. On bounded `Ω`, this coincides with
   `TauCeti.w1p0Submodule μ Ω p`.
2. **Pointwise weak gradient (`MeasureTheory.weakGrad`, `MeasureTheory.weakGradRe`,
   `MeasureTheory.weakGradIm`)**: canonical pointwise representative of the Riesz weak gradient on
   `Ω` (defaulting to `0` when none exists), almost-everywhere uniqueness, congruence, consistency
   with `gradient` and `TauCeti.W1p.gradient`, and `Lᵖ` integrability on bounded and compact sets.
3. **Complex local zero-trace Hilbert Sobolev space (`MeasureTheory.MemW12ZeroLoc`)**: complex
   space `W^{1,2}_{0,\mathrm{loc}}(Ω, μ; ℂ)` via real and imaginary components, bounded-domain
   equivalence with `TauCeti.w12ZeroSubmodule`, and classical boundary-zero criterion for `C¹`
   functions continuous on `closure Ω` and vanishing on `frontier Ω`.
4. **Diffeomorphism invariance, linear isometries, and cylindrical product lift**: pullback under
   bi-Lipschitz smooth diffeomorphisms and linear isometries, adjoint weak-gradient chain rules,
   and cylindrical lifting from `Ω₁ ⊆ E₁` to `Ω₁ × E₂ ⊆ WithLp 2 (E₁ × E₂)`.
5. **Non-vacuity and boundary-trace sharpness**: existence of a nonzero element on `ℝ`, and proof
   that the smooth constant `1` on `(-1, 1)` fails `MemW12ZeroLoc`.

## Main declarations

* `MeasureTheory.MemW1p0Loc`, `MeasureTheory.memW1p0Loc_ofTestFunction`,
  `MeasureTheory.memW1p0Loc_of_mem_w1p0Submodule`,
  `MeasureTheory.memW1p0Loc_iff_exists_w1p0_of_isBounded`.
* `MeasureTheory.weakGrad`, `MeasureTheory.weakGradRe`, `MeasureTheory.weakGradIm`,
  `MeasureTheory.hasWeakFDerivOn_weakGrad_of_exists`,
  `MeasureTheory.weakGrad_ae_eq_of_hasWeakFDerivOn`, `MeasureTheory.weakGrad_congr_ae`,
  `MeasureTheory.weakGrad_ae_eq_gradient_of_contDiffOn`, `MeasureTheory.weakGrad_w1p_value_ae`,
  `MeasureTheory.MemW1p0Loc.hasWeakFDerivOn_weakGrad`,
  `MeasureTheory.MemW1p0Loc.memLp_of_isCompact`.
* `MeasureTheory.MemW12ZeroLoc`, `MeasureTheory.memW12ZeroLoc_ofTestFunction`,
  `MeasureTheory.memW12ZeroLoc_of_mem_w12ZeroSubmodule`,
  `MeasureTheory.memW12ZeroLoc_iff_exists_w12Zero_of_isBounded`,
  `MeasureTheory.MemW12ZeroLoc.memLp_of_isCompact`,
  `MeasureTheory.memW1p0Loc_of_contDiffOn_zero_frontier`,
  `MeasureTheory.memW12ZeroLoc_of_contDiffOn_zero_frontier`.
* `MeasureTheory.MemW1p0Loc.comp_diffeo`, `MeasureTheory.MemW12ZeroLoc.comp_diffeo`,
  `MeasureTheory.memW1p0Loc_comp_diffeo_iff`, `MeasureTheory.memW12ZeroLoc_comp_diffeo_iff`,
  `MeasureTheory.weakGrad_comp_diffeo_ae`, `MeasureTheory.MemW1p0Loc.weakGrad_comp_diffeo_ae`,
  `MeasureTheory.MemW12ZeroLoc.weakGradRe_comp_diffeo_ae`,
  `MeasureTheory.MemW12ZeroLoc.weakGradIm_comp_diffeo_ae`.
* `MeasureTheory.MemW1p0Loc.comp_linearIsometryEquiv`,
  `MeasureTheory.MemW12ZeroLoc.comp_linearIsometryEquiv`,
  `MeasureTheory.weakGrad_comp_linearIsometryEquiv_ae`,
  `MeasureTheory.weakGrad_prod_univ_w1p_value_ae`,
  `MeasureTheory.memW1p0Loc_prod_univ_of_mem_w1p0Submodule`,
  `MeasureTheory.memW12ZeroLoc_prod_univ_of_mem_w12ZeroSubmodule`.
* `MeasureTheory.exists_nonzero_memW12ZeroLoc`, `MeasureTheory.not_memW12ZeroLoc_const_one_Ioo`.

## References

* Jay Gopalakrishnan, Michael Neunteufel, *Guided modes of helical waveguides*, arXiv:2506.03276
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Real local zero-trace Sobolev predicate `MemW1p0Loc` -/

section RealZeroLoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local homogeneous Dirichlet first-order Sobolev membership `u ∈ W^{1,p}_{0,\mathrm{loc}}(Ω, μ)`:
on every bounded open subset `W ≤ Ω`, `u` agrees almost everywhere with an element of
`TauCeti.W1p μ W p` in the closure of restricted test functions from `𝓓(Ω, ℝ)`. -/
def MemW1p0Loc (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : E → ℝ) : Prop :=
  ∀ (W : Opens E) (hW : W ≤ Ω), Bornology.IsBounded (W : Set E) →
    ∃ v : TauCeti.W1p μ W p, TauCeti.W1p.value v =ᵐ[μ.restrict W] u ∧
      v ∈ closure (Set.range fun φ : 𝓓(Ω, ℝ) ↦
        TauCeti.W1p.restrictL hW (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ))

theorem memW1p0Loc_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : E → ℝ) :
    MemW1p0Loc μ Ω p u =
      ∀ (W : Opens E) (hW : W ≤ Ω), Bornology.IsBounded (W : Set E) →
        ∃ v : TauCeti.W1p μ W p, TauCeti.W1p.value v =ᵐ[μ.restrict W] u ∧
          v ∈ closure (Set.range fun φ : 𝓓(Ω, ℝ) ↦
            TauCeti.W1p.restrictL hW (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ)) := by
  rfl

theorem memW1p0Loc_iff {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : E → ℝ} :
    MemW1p0Loc μ Ω p u ↔
      ∀ (W : Opens E) (hW : W ≤ Ω), Bornology.IsBounded (W : Set E) →
        ∃ v : TauCeti.W1p μ W p, TauCeti.W1p.value v =ᵐ[μ.restrict W] u ∧
          v ∈ closure (Set.range fun φ : 𝓓(Ω, ℝ) ↦
            TauCeti.W1p.restrictL hW (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ)) := by
  rfl

private def restrictedTestClosureSubmodule (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω W : Opens E} (hW : W ≤ Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (TauCeti.W1p μ W p) :=
  (LinearMap.range ((TauCeti.W1p.restrictL hW).toLinearMap.comp
    (TauCeti.W1p.ofTestFunctionₗ μ Ω p))).topologicalClosure

private lemma mem_restrictedTestClosure_iff {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω W : Opens E} (hW : W ≤ Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : TauCeti.W1p μ W p} :
    v ∈ closure (Set.range fun φ : 𝓓(Ω, ℝ) ↦
        TauCeti.W1p.restrictL hW (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ)) ↔
      v ∈ restrictedTestClosureSubmodule μ hW p := by
  rw [← SetLike.mem_coe, restrictedTestClosureSubmodule, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]
  rfl

/-- The zero function belongs to `MemW1p0Loc`. -/
@[simp]
theorem memW1p0Loc_zero (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : MemW1p0Loc μ Ω p 0 := fun W hW _ ↦ by
  refine ⟨0, ?_, (mem_restrictedTestClosure_iff hW).mpr (Submodule.zero_mem _)⟩
  rw [map_zero]
  exact Lp.coeFn_zero ℝ p (μ.restrict W)

@[simp]
theorem memW1p0Loc_fun_zero (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : MemW1p0Loc μ Ω p (fun _ ↦ 0) :=
  memW1p0Loc_zero μ Ω p

/-- Every real test function `φ ∈ 𝓓(Ω, ℝ)` belongs to `MemW1p0Loc μ Ω p`. -/
theorem memW1p0Loc_ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : 𝓓(Ω, ℝ)) : MemW1p0Loc μ Ω p φ :=
  fun _ hW _ ↦ ⟨TauCeti.W1p.restrictL hW (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ),
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae hW φ, subset_closure ⟨φ, rfl⟩⟩

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost-everywhere congruence of `MemW1p0Loc` on `Ω`. -/
theorem MemW1p0Loc.congr_ae {u u' : E → ℝ} (hu : MemW1p0Loc μ Ω p u)
    (h : u =ᵐ[μ.restrict Ω] u') : MemW1p0Loc μ Ω p u' := fun W hW hbdd ↦ by
  obtain ⟨v, hv, hmem⟩ := hu W hW hbdd
  exact ⟨v, hv.trans (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hW) h),
    hmem⟩

/-- `MemW1p0Loc` is closed under addition. -/
theorem MemW1p0Loc.add {u₁ u₂ : E → ℝ} (hu₁ : MemW1p0Loc μ Ω p u₁)
    (hu₂ : MemW1p0Loc μ Ω p u₂) : MemW1p0Loc μ Ω p (u₁ + u₂) := fun W hW hbdd ↦ by
  obtain ⟨v₁, hv₁, hm₁⟩ := hu₁ W hW hbdd
  obtain ⟨v₂, hv₂, hm₂⟩ := hu₂ W hW hbdd
  refine ⟨v₁ + v₂, ?_, (mem_restrictedTestClosure_iff hW).mpr
    (Submodule.add_mem _ ((mem_restrictedTestClosure_iff hW).mp hm₁)
      ((mem_restrictedTestClosure_iff hW).mp hm₂))⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.value v₁) (TauCeti.W1p.value v₂), hv₁, hv₂]
    with x hx h1 h2
  rw [hx, Pi.add_apply, Pi.add_apply, h1, h2]

/-- `MemW1p0Loc` is closed under negation. -/
theorem MemW1p0Loc.neg {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u) :
    MemW1p0Loc μ Ω p (-u) := fun W hW hbdd ↦ by
  obtain ⟨v, hv, hm⟩ := hu W hW hbdd
  refine ⟨-v, ?_, (mem_restrictedTestClosure_iff hW).mpr
    (Submodule.neg_mem _ ((mem_restrictedTestClosure_iff hW).mp hm))⟩
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (TauCeti.W1p.value v), hv] with x hx h1
  rw [hx, Pi.neg_apply, Pi.neg_apply, h1]

/-- `MemW1p0Loc` is closed under subtraction. -/
theorem MemW1p0Loc.sub {u₁ u₂ : E → ℝ} (hu₁ : MemW1p0Loc μ Ω p u₁)
    (hu₂ : MemW1p0Loc μ Ω p u₂) : MemW1p0Loc μ Ω p (u₁ - u₂) := by
  rw [sub_eq_add_neg]; exact hu₁.add hu₂.neg

/-- `MemW1p0Loc` is closed under real scalar multiplication. -/
theorem MemW1p0Loc.const_smul (c : ℝ) {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u) :
    MemW1p0Loc μ Ω p (c • u) := fun W hW hbdd ↦ by
  obtain ⟨v, hv, hm⟩ := hu W hW hbdd
  refine ⟨c • v, ?_, (mem_restrictedTestClosure_iff hW).mpr
    (Submodule.smul_mem _ c ((mem_restrictedTestClosure_iff hW).mp hm))⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value v), hv] with x hx h1
  rw [hx, Pi.smul_apply, Pi.smul_apply, h1]

/-- Every global homogeneous Dirichlet function `w ∈ w1p0Submodule μ Ω p` defines an element of
`MemW1p0Loc μ Ω p`. -/
theorem memW1p0Loc_of_mem_w1p0Submodule {w : TauCeti.W1p μ Ω p}
    (hw : w ∈ TauCeti.w1p0Submodule μ Ω p) :
    MemW1p0Loc μ Ω p (TauCeti.W1p.value w) := fun W hW _ ↦ by
  refine ⟨TauCeti.W1p.restrictL hW w, TauCeti.W1p.value_restrictL_ae hW w, ?_⟩
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    (isClosed_closure.preimage (TauCeti.W1p.restrictL hW).continuous) (fun φ ↦ ?_) hw
  exact Set.mem_preimage.mpr (subset_closure ⟨φ, rfl⟩)

/-- On a bounded open set `Ω`, `MemW1p0Loc μ Ω p u` is equivalent to `u` being represented almost
everywhere on `Ω` by an element of `TauCeti.w1p0Submodule μ Ω p`. -/
theorem memW1p0Loc_iff_exists_w1p0_of_isBounded (hbdd : Bornology.IsBounded (Ω : Set E))
    {u : E → ℝ} :
    MemW1p0Loc μ Ω p u ↔
      ∃ w ∈ TauCeti.w1p0Submodule μ Ω p, TauCeti.W1p.value w =ᵐ[μ.restrict Ω] u := by
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw, hval⟩ ↦ (memW1p0Loc_of_mem_w1p0Submodule hw).congr_ae hval⟩
  obtain ⟨w, hval, hmem⟩ := hu Ω le_rfl hbdd
  have hrange : (Set.range fun φ : 𝓓(Ω, ℝ) ↦
      TauCeti.W1p.restrictL (le_rfl : Ω ≤ Ω) (TauCeti.W1p.ofTestFunctionₗ μ Ω p φ)) =
      Set.range (TauCeti.W1p.ofTestFunctionₗ μ Ω p) := by
    ext v; simp only [Set.mem_range, TauCeti.W1p.restrictL_self]
  rw [hrange, ← TauCeti.coe_w1p0Submodule, SetLike.mem_coe] at hmem
  exact ⟨w, hmem, hval⟩

end RealZeroLoc

/-! ### 2. Pointwise weak gradient `weakGrad`, `weakGradRe`, `weakGradIm` -/

section WeakGrad

/-- Pointwise Riesz weak gradient of `u : E → ℝ` on `Ω` with respect to `μ`, defaulting to `0`
when `u` admits no Riesz weak Fréchet derivative on `Ω`. -/
noncomputable def weakGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : E → E :=
  @dite _ (∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Pointwise weak gradient of the real part of `u : E → ℂ` on `Ω`. -/
noncomputable def weakGradRe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) : E → E :=
  weakGrad μ Ω (fun x ↦ (u x).re)

/-- Pointwise weak gradient of the imaginary part of `u : E → ℂ` on `Ω`. -/
noncomputable def weakGradIm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) : E → E :=
  weakGrad μ Ω (fun x ↦ (u x).im)

theorem weakGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    weakGrad μ Ω u =
      @dite _ (∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x)))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

theorem weakGradRe_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) :
    weakGradRe μ Ω u = weakGrad μ Ω (fun x ↦ (u x).re) := by
  rfl

theorem weakGradIm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) :
    weakGradIm μ Ω u = weakGrad μ Ω (fun x ↦ (u x).im) := by
  rfl

@[simp]
theorem weakGradRe_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) (x : E) :
    weakGradRe μ Ω u x = weakGrad μ Ω (fun y ↦ (u y).re) x := by
  rfl

@[simp]
theorem weakGradIm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E) (u : E → ℂ) (x : E) :
    weakGradIm μ Ω u x = weakGrad μ Ω (fun y ↦ (u y).im) x := by
  rfl

/-- Totalization guard: when `u` admits no Riesz weak Fréchet derivative on `Ω`, `weakGrad`
evaluates identically to `0`. -/
theorem weakGrad_eq_zero_of_not_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u : E → ℝ}
    (h : ¬ ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    weakGrad μ Ω u = 0 := by
  unfold weakGrad
  split_ifs with hex
  · exact False.elim (h hex)
  · rfl

/-- Whenever `u` admits a Riesz weak Fréchet derivative on `Ω`, `weakGrad μ Ω u` is a valid Riesz
weak gradient for `u` on `Ω`. -/
theorem hasWeakFDerivOn_weakGrad_of_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (weakGrad μ Ω u x)) := by
  unfold weakGrad
  split_ifs with hex
  · exact hex.choose_spec
  · exact False.elim (hex ⟨g, hg⟩)

section FiniteDimWeakGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E}

/-- Uniqueness of the Riesz weak gradient: if `g` is a Riesz weak gradient of `u` on `Ω`, then
`weakGrad μ Ω u` agrees with `g` almost everywhere on `Ω`. -/
theorem weakGrad_ae_eq_of_hasWeakFDerivOn {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    weakGrad μ Ω u =ᵐ[μ.restrict Ω] g := by
  filter_upwards [(hasWeakFDerivOn_weakGrad_of_exists hg).ae_eq hg] with x hx
  exact innerSL_inj.mp hx

/-- Almost-everywhere congruence of `weakGrad` on `Ω`. -/
theorem weakGrad_congr_ae {u₁ u₂ : E → ℝ} (h : u₁ =ᵐ[μ.restrict Ω] u₂) :
    weakGrad μ Ω u₁ =ᵐ[μ.restrict Ω] weakGrad μ Ω u₂ := by
  by_cases hex₁ : ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u₁ (fun x ↦ innerSL ℝ (g x))
  · obtain ⟨g, hg⟩ := hex₁
    exact (weakGrad_ae_eq_of_hasWeakFDerivOn ((hasWeakFDerivOn_weakGrad_of_exists hg).congr_ae
      h)).symm
  · have hex₂ : ¬ ∃ g : E → E, TauCeti.HasWeakFDerivOn μ Ω u₂ (fun x ↦ innerSL ℝ (g x)) := by
      rintro ⟨g, hg⟩; exact hex₁ ⟨g, hg.congr_ae h.symm⟩
    rw [weakGrad_eq_zero_of_not_exists hex₁, weakGrad_eq_zero_of_not_exists hex₂]

variable [μ.IsAddHaarMeasure]

/-- Consistency with classical differentiation: for `u ∈ C¹(Ω)`, `weakGrad μ Ω u` agrees almost
everywhere on `Ω` with the classical gradient `∇ u`. -/
theorem weakGrad_ae_eq_gradient_of_contDiffOn {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (gradient u x)) ∧
      weakGrad μ Ω u =ᵐ[μ.restrict Ω] gradient u := by
  have hweak := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := μ) hu
  exact ⟨hweak, weakGrad_ae_eq_of_hasWeakFDerivOn hweak⟩

/-- Consistency with `TauCeti.W1p`: for `v : TauCeti.W1p μ Ω p`, `weakGrad` of `W1p.value v`
agrees almost everywhere on `Ω` with `W1p.gradient v`. -/
theorem weakGrad_w1p_value_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : TauCeti.W1p μ Ω p) :
    weakGrad μ Ω (TauCeti.W1p.value v) =ᵐ[μ.restrict Ω] TauCeti.W1p.gradient v :=
  weakGrad_ae_eq_of_hasWeakFDerivOn (TauCeti.W1p.hasWeakFDerivOn v)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every `u ∈ MemW1p0Loc μ Ω p` is weakly differentiable on all of `Ω` with Riesz weak gradient
`weakGrad μ Ω u`. -/
theorem MemW1p0Loc.hasWeakFDerivOn_weakGrad {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u) :
    TauCeti.HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (weakGrad μ Ω u x)) := by
  have hloc : ∃ D : E → E →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn μ Ω u D := by
    refine TauCeti.exists_hasWeakFDerivOn_iff_locally.mpr fun x hx ↦ ?_
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    let B : Opens E := ⟨Metric.ball x r, Metric.isOpen_ball⟩
    obtain ⟨v, hv, -⟩ := hu B hrΩ Metric.isBounded_ball
    exact ⟨B, Metric.mem_ball_self hr, _, (TauCeti.W1p.hasWeakFDerivOn v).congr_ae hv⟩
  obtain ⟨D, hD⟩ := hloc
  refine hasWeakFDerivOn_weakGrad_of_exists
    (g := fun x ↦ (InnerProductSpace.toDual ℝ E).symm (D x))
    (hD.congr_ae_deriv (.of_forall fun x ↦ ?_))
  ext w; simp [InnerProductSpace.toDual_symm_apply]

/-- Every `u ∈ MemW1p0Loc μ Ω p` is locally integrable on `Ω`. -/
theorem MemW1p0Loc.locallyIntegrableOn {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u) :
    LocallyIntegrableOn u Ω μ :=
  hu.hasWeakFDerivOn_weakGrad.locallyIntegrableOn

/-- For `u ∈ MemW1p0Loc μ Ω p`, `weakGrad μ Ω u` is locally integrable on `Ω`. -/
theorem MemW1p0Loc.locallyIntegrableOn_weakGrad {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u) :
    LocallyIntegrableOn (weakGrad μ Ω u) Ω μ :=
  hu.hasWeakFDerivOn_weakGrad.locallyIntegrableOn_gradient

/-- On every bounded open subset `W ≤ Ω`, both `u` and `weakGrad μ Ω u` lie in `Lᵖ(W, μ)`. -/
theorem MemW1p0Loc.memLp_of_isBounded {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u)
    {W : Opens E} (hW : W ≤ Ω) (hbdd : Bornology.IsBounded (W : Set E)) :
    MemLp u p (μ.restrict W) ∧ MemLp (weakGrad μ Ω u) p (μ.restrict W) := by
  obtain ⟨v, hv, -⟩ := hu W hW hbdd
  have hg_ae : TauCeti.W1p.gradient v =ᵐ[μ.restrict W] weakGrad μ Ω u := by
    filter_upwards [((TauCeti.W1p.hasWeakFDerivOn v).congr_ae hv).ae_eq
      (hu.hasWeakFDerivOn_weakGrad.mono hW)] with x hx
    exact innerSL_inj.mp hx
  exact ⟨(Lp.memLp (TauCeti.W1p.value v)).ae_eq hv,
    (Lp.memLp (TauCeti.W1p.gradient v)).ae_eq hg_ae⟩

/-- On every compact subset `K ⊆ Ω`, both `u` and `weakGrad μ Ω u` lie in `Lᵖ(K, μ)`. -/
theorem MemW1p0Loc.memLp_of_isCompact {u : E → ℝ} (hu : MemW1p0Loc μ Ω p u)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) :
    MemLp u p (μ.restrict K) ∧ MemLp (weakGrad μ Ω u) p (μ.restrict K) := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  have ⟨h1, h2⟩ := hu.memLp_of_isBounded (W := ⟨V, hVo⟩) (subset_closure.trans hVΩ)
    (hVc.isBounded.subset subset_closure)
  have hmono : μ.restrict K ≤ μ.restrict V := Measure.restrict_mono hKV le_rfl
  exact ⟨h1.mono_measure hmono, h2.mono_measure hmono⟩

end FiniteDimWeakGrad

end WeakGrad

/-! ### 3. Complex local zero-trace Sobolev space `MemW12ZeroLoc` & boundary criterion -/

section ComplexZeroLoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Complex local homogeneous Dirichlet Sobolev membership
`u ∈ W^{1,2}_{0,\mathrm{loc}}(Ω, μ; ℂ)`, defined via real and imaginary components at `p = 2`. -/
def MemW12ZeroLoc (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (u : E → ℂ) : Prop :=
  MemW1p0Loc μ Ω 2 (fun x ↦ (u x).re) ∧ MemW1p0Loc μ Ω 2 (fun x ↦ (u x).im)

theorem memW12ZeroLoc_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (u : E → ℂ) :
    MemW12ZeroLoc μ Ω u =
      (MemW1p0Loc μ Ω 2 (fun x ↦ (u x).re) ∧ MemW1p0Loc μ Ω 2 (fun x ↦ (u x).im)) := by
  rfl

@[simp]
theorem memW12ZeroLoc_iff {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℂ} :
    MemW12ZeroLoc μ Ω u ↔
      MemW1p0Loc μ Ω 2 (fun x ↦ (u x).re) ∧ MemW1p0Loc μ Ω 2 (fun x ↦ (u x).im) := by
  rfl

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Real-part projection from `MemW12ZeroLoc`. -/
theorem MemW12ZeroLoc.re {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    MemW1p0Loc μ Ω 2 (fun x ↦ (u x).re) := hu.1

/-- Imaginary-part projection from `MemW12ZeroLoc`. -/
theorem MemW12ZeroLoc.im {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    MemW1p0Loc μ Ω 2 (fun x ↦ (u x).im) := hu.2

/-- Almost-everywhere congruence of `MemW12ZeroLoc` on `Ω`. -/
theorem MemW12ZeroLoc.congr_ae {u u' : E → ℂ} (hu : MemW12ZeroLoc μ Ω u)
    (h : u =ᵐ[μ.restrict Ω] u') : MemW12ZeroLoc μ Ω u' :=
  ⟨hu.re.congr_ae (h.mono fun _ hx ↦ congrArg Complex.re hx),
    hu.im.congr_ae (h.mono fun _ hx ↦ congrArg Complex.im hx)⟩

/-- The zero function belongs to `MemW12ZeroLoc`. -/
theorem memW12ZeroLoc_zero (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    MemW12ZeroLoc μ Ω 0 := by simp

/-- `MemW12ZeroLoc` is closed under addition. -/
theorem MemW12ZeroLoc.add {u₁ u₂ : E → ℂ} (hu₁ : MemW12ZeroLoc μ Ω u₁)
    (hu₂ : MemW12ZeroLoc μ Ω u₂) : MemW12ZeroLoc μ Ω (u₁ + u₂) :=
  ⟨hu₁.re.add hu₂.re, hu₁.im.add hu₂.im⟩

/-- `MemW12ZeroLoc` is closed under negation. -/
theorem MemW12ZeroLoc.neg {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    MemW12ZeroLoc μ Ω (-u) := ⟨hu.re.neg, hu.im.neg⟩

/-- `MemW12ZeroLoc` is closed under subtraction. -/
theorem MemW12ZeroLoc.sub {u₁ u₂ : E → ℂ} (hu₁ : MemW12ZeroLoc μ Ω u₁)
    (hu₂ : MemW12ZeroLoc μ Ω u₂) : MemW12ZeroLoc μ Ω (u₁ - u₂) :=
  ⟨hu₁.re.sub hu₂.re, hu₁.im.sub hu₂.im⟩

/-- `MemW12ZeroLoc` is closed under complex scalar multiplication. -/
theorem MemW12ZeroLoc.const_smul (c : ℂ) {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    MemW12ZeroLoc μ Ω (c • u) := by
  refine ⟨?_, ?_⟩
  · rw [show (fun x ↦ ((c • u) x).re) =
        c.re • (fun x ↦ (u x).re) - c.im • (fun x ↦ (u x).im) by
      ext x; simp [Pi.smul_apply, Complex.mul_re]]
    exact (hu.re.const_smul c.re).sub (hu.im.const_smul c.im)
  · rw [show (fun x ↦ ((c • u) x).im) =
        c.im • (fun x ↦ (u x).re) + c.re • (fun x ↦ (u x).im) by
      ext x; simp [Pi.smul_apply, Complex.mul_im, add_comm]]
    exact (hu.re.const_smul c.im).add (hu.im.const_smul c.re)

/-- Every complex test function `φ ∈ 𝓓(Ω, ℂ)` belongs to `MemW12ZeroLoc μ Ω`. -/
theorem memW12ZeroLoc_ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E}
    (φ : 𝓓(Ω, ℂ)) : MemW12ZeroLoc μ Ω φ :=
  ⟨memW1p0Loc_ofTestFunction μ 2 (TestFunction.postcompCLM Complex.reCLM φ),
    memW1p0Loc_ofTestFunction μ 2 (TestFunction.postcompCLM Complex.imCLM φ)⟩

/-- Every global zero-trace complex Sobolev element `w ∈ w12ZeroSubmodule μ Ω` defines a member of
`MemW12ZeroLoc μ Ω`. -/
theorem memW12ZeroLoc_of_mem_w12ZeroSubmodule {w : TauCeti.W12Complex μ Ω}
    (hw : w ∈ TauCeti.w12ZeroSubmodule μ Ω) :
    MemW12ZeroLoc μ Ω (TauCeti.W12Complex.value w) := by
  obtain ⟨hre, him⟩ := (TauCeti.mem_w12ZeroSubmodule_iff w).mp hw
  exact ⟨(memW1p0Loc_of_mem_w1p0Submodule hre).congr_ae
      ((TauCeti.W12Complex.re_value_apply_ae w).mono fun _ hx ↦ hx.symm),
    (memW1p0Loc_of_mem_w1p0Submodule him).congr_ae
      ((TauCeti.W12Complex.im_value_apply_ae w).mono fun _ hx ↦ hx.symm)⟩

/-- On a bounded open set `Ω`, `MemW12ZeroLoc μ Ω u` is equivalent to `u` being represented almost
everywhere on `Ω` by an element of `TauCeti.w12ZeroSubmodule μ Ω`. -/
theorem memW12ZeroLoc_iff_exists_w12Zero_of_isBounded (hbdd : Bornology.IsBounded (Ω : Set E))
    {u : E → ℂ} :
    MemW12ZeroLoc μ Ω u ↔
      ∃ w ∈ TauCeti.w12ZeroSubmodule μ Ω, TauCeti.W12Complex.value w =ᵐ[μ.restrict Ω] u := by
  refine ⟨fun ⟨hre, him⟩ ↦ ?_,
    fun ⟨w, hw, hval⟩ ↦ (memW12ZeroLoc_of_mem_w12ZeroSubmodule hw).congr_ae hval⟩
  obtain ⟨wRe, hwRe, hvRe⟩ := (memW1p0Loc_iff_exists_w1p0_of_isBounded hbdd).mp hre
  obtain ⟨wIm, hwIm, hvIm⟩ := (memW1p0Loc_iff_exists_w1p0_of_isBounded hbdd).mp him
  refine ⟨TauCeti.W12Complex.mk wRe wIm,
    (TauCeti.mem_w12ZeroSubmodule_iff _).mpr ⟨hwRe, hwIm⟩, ?_⟩
  filter_upwards [TauCeti.W12Complex.value_apply_ae (TauCeti.W12Complex.mk wRe wIm), hvRe, hvIm]
    with x hx hr hi
  rw [hx, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hr, hi]
  simp [mul_comm Complex.I]

/-- Weak differentiability of the real part of `u ∈ MemW12ZeroLoc μ Ω`. -/
theorem MemW12ZeroLoc.hasWeakFDerivOn_weakGradRe {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x ↦ (u x).re)
      (fun x ↦ innerSL ℝ (weakGradRe μ Ω u x)) :=
  hu.re.hasWeakFDerivOn_weakGrad

/-- Weak differentiability of the imaginary part of `u ∈ MemW12ZeroLoc μ Ω`. -/
theorem MemW12ZeroLoc.hasWeakFDerivOn_weakGradIm {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x ↦ (u x).im)
      (fun x ↦ innerSL ℝ (weakGradIm μ Ω u x)) :=
  hu.im.hasWeakFDerivOn_weakGrad

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma memLp_complex_of_re_im {ν : Measure E} {u : E → ℂ}
    (hre : MemLp (fun x ↦ (u x).re) 2 ν) (him : MemLp (fun x ↦ (u x).im) 2 ν) :
    MemLp u 2 ν := by
  have hsum : u = fun x ↦ ((u x).re : ℂ) + Complex.I * ((u x).im : ℂ) := by
    ext x; simp [mul_comm Complex.I]
  rw [hsum]
  exact (Complex.ofRealCLM.comp_memLp' hre).add
    ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)

/-- On every bounded open subset `W ≤ Ω`, `u`, `weakGradRe μ Ω u`, and `weakGradIm μ Ω u` lie in
`L²(W, μ)`. -/
theorem MemW12ZeroLoc.memLp_of_isBounded {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u)
    {W : Opens E} (hW : W ≤ Ω) (hbdd : Bornology.IsBounded (W : Set E)) :
    MemLp u 2 (μ.restrict W) ∧
      MemLp (weakGradRe μ Ω u) 2 (μ.restrict W) ∧
      MemLp (weakGradIm μ Ω u) 2 (μ.restrict W) := by
  obtain ⟨hre_u, hre_g⟩ := hu.re.memLp_of_isBounded hW hbdd
  obtain ⟨him_u, him_g⟩ := hu.im.memLp_of_isBounded hW hbdd
  exact ⟨memLp_complex_of_re_im hre_u him_u, hre_g, him_g⟩

/-- On every compact subset `K ⊆ Ω`, `u`, `weakGradRe μ Ω u`, and `weakGradIm μ Ω u` lie in
`L²(K, μ)`. -/
theorem MemW12ZeroLoc.memLp_of_isCompact {u : E → ℂ} (hu : MemW12ZeroLoc μ Ω u)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) :
    MemLp u 2 (μ.restrict K) ∧
      MemLp (weakGradRe μ Ω u) 2 (μ.restrict K) ∧
      MemLp (weakGradIm μ Ω u) 2 (μ.restrict K) := by
  obtain ⟨hre_u, hre_g⟩ := hu.re.memLp_of_isCompact hK hKΩ
  obtain ⟨him_u, him_g⟩ := hu.im.memLp_of_isCompact hK hKΩ
  exact ⟨memLp_complex_of_re_im hre_u him_u, hre_g, him_g⟩

/-- Classical boundary-zero criterion (real case): if `u ∈ C¹(Ω)` extends continuously to
`closure Ω`, vanishes on `frontier Ω`, and has locally `Lᵖ`-integrable derivative on bounded open
subsets of `Ω` (`1 ≤ p < ∞`), then `u ∈ MemW1p0Loc μ Ω p`. -/
theorem memW1p0Loc_of_contDiffOn_zero_frontier {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (huc : ContinuousOn u (closure (Ω : Set E)))
    (hu0 : ∀ x ∈ frontier (Ω : Set E), u x = 0)
    (hgrad : ∀ (W : Opens E), W ≤ Ω → Bornology.IsBounded (W : Set E) →
      MemLp (fderiv ℝ u) p (μ.restrict W)) :
    MemW1p0Loc μ Ω p u := by
  intro W hW hbddW
  obtain ⟨R₀, hR₀⟩ := hbddW.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hW_ball : (W : Set E) ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let χ : ContDiffBump (0 : E) :=
    ⟨R, R + 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), lt_add_one R⟩
  let O' : Opens E := Ω ⊓ ⟨Metric.ball 0 (R + 2), Metric.isOpen_ball⟩
  have hWO' : W ≤ O' := le_inf hW (hW_ball.trans (Metric.ball_subset_ball (by linarith)))
  have hO'Ω : O' ≤ Ω := inf_le_left
  have hbddO' : Bornology.IsBounded (O' : Set E) := Metric.isBounded_ball.subset inf_le_right
  let g : E → ℝ := fun x ↦ χ x • u x
  have hχ_cd1 : ContDiff ℝ 1 (χ : E → ℝ) := χ.contDiff
  have hg_cd : ContDiffOn ℝ 1 g O' := hχ_cd1.contDiffOn.smul (hu.mono hO'Ω)
  have hg_cont : ContinuousOn g (closure (O' : Set E)) :=
    hχ_cd1.continuous.continuousOn.smul (huc.mono (closure_mono hO'Ω))
  have hg_front : ∀ x ∈ frontier (O' : Set E), g x = 0 := fun x hx ↦ by
    have hx_cl : x ∈ closure (Ω : Set E) := closure_mono hO'Ω hx.1
    by_cases hxΩ : x ∈ (Ω : Set E)
    · have hx_not_O' : x ∉ (O' : Set E) := by simpa only [O'.isOpen.interior_eq] using hx.2
      have hx_not_supp : x ∉ Function.support (χ : E → ℝ) := by
        rw [χ.support_eq]
        exact fun hx1 ↦ hx_not_O' ⟨hxΩ, Metric.ball_subset_ball (by linarith) hx1⟩
      simp [g, Function.notMem_support.mp hx_not_supp]
    · simp [g, hu0 x ⟨hx_cl, by simpa [Ω.isOpen.interior_eq] using hxΩ⟩]
  have hg_lp : MemLp g p (μ.restrict O') :=
    hg_cont.memLp_restrict_of_subset_isCompact hbddO'.isCompact_closure
      O'.isOpen.measurableSet subset_closure p
  have hfg_lp : MemLp (fderiv ℝ g) p (μ.restrict O') := by
    have h1 : MemLp (fun x ↦ u x • fderiv ℝ (χ : E → ℝ) x) p (μ.restrict O') :=
      ((huc.mono (closure_mono hO'Ω)).smul
        (hχ_cd1.continuous_fderiv one_ne_zero).continuousOn).memLp_restrict_of_subset_isCompact
        hbddO'.isCompact_closure O'.isOpen.measurableSet subset_closure p
    have h2 : MemLp (fun x ↦ (χ x : ℝ) • fderiv ℝ u x) p (μ.restrict O') :=
      MemLp.of_le (hgrad O' hO'Ω hbddO').norm
        (hχ_cd1.continuous.aestronglyMeasurable.smul
          (hgrad O' hO'Ω hbddO').aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg,
            Real.norm_of_nonneg (norm_nonneg (fderiv ℝ u x))]
          exact mul_le_of_le_one_left (norm_nonneg (fderiv ℝ u x)) (χ.le_one (x := x)))
    refine (h1.add h2).ae_eq ?_
    filter_upwards [ae_restrict_mem O'.isOpen.measurableSet] with x hx
    have hdu := (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds (hO'Ω hx))
    have hdχ := (hχ_cd1.differentiable one_ne_zero) x
    rw [show g = fun y ↦ χ y • u y from rfl, fderiv_fun_smul hdχ hdu]
    ext v
    simp [mul_comm, add_comm]
  have hgradg_lp : MemLp (∇ g) p (μ.restrict O') :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hfg_lp).ae_eq (.of_forall fun _ ↦ rfl)
  obtain ⟨wO', hwO'_val, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hg_cd hg_lp hgradg_lp
  have hwO'_mem :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure hp hbddO' hg_cont hg_front hwO'_val
  refine ⟨TauCeti.W1p.restrictL hWO' wO', ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_restrictL_ae hWO' wO',
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWO') hwO'_val,
      ae_restrict_mem W.isOpen.measurableSet] with x h1 h2 hxW
    rw [h1, h2]
    simp [g, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hW_ball hxW))]
  · refine TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_closure.preimage (TauCeti.W1p.restrictL hWO').continuous) (fun ψ ↦ ?_) hwO'_mem
    let φ : 𝓓(Ω, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hO'Ω⟩
    refine Set.mem_preimage.mpr (subset_closure ⟨φ, ?_⟩)
    refine (TauCeti.W1p.ext_value (Lp.ext ?_)).symm
    exact (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae hWO' ψ).trans
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae hW φ).symm

/-- Classical boundary-zero criterion (complex case): if `u : E → ℂ` satisfies `ContDiffOn ℝ 1 u Ω`,
`ContinuousOn u (closure Ω)`, vanishes on `frontier Ω`, and has `fderiv ℝ u ∈ L²(W, μ)` on every
bounded open `W ≤ Ω`, then `MemW12ZeroLoc μ Ω u`. -/
theorem memW12ZeroLoc_of_contDiffOn_zero_frontier {u : E → ℂ}
    (hu : ContDiffOn ℝ 1 u Ω) (huc : ContinuousOn u (closure (Ω : Set E)))
    (hu0 : ∀ x ∈ frontier (Ω : Set E), u x = 0)
    (hgrad : ∀ (W : Opens E), W ≤ Ω → Bornology.IsBounded (W : Set E) →
      MemLp (fderiv ℝ u) 2 (μ.restrict W)) :
    MemW12ZeroLoc μ Ω u := by
  refine ⟨memW1p0Loc_of_contDiffOn_zero_frontier ENNReal.ofNat_ne_top
      (Complex.reCLM.contDiff.comp_contDiffOn hu) (Complex.continuous_re.comp_continuousOn huc)
      (fun x hx ↦ by simp [hu0 x hx]) (fun W hW hbdd ↦ ?_),
    memW1p0Loc_of_contDiffOn_zero_frontier ENNReal.ofNat_ne_top
      (Complex.imCLM.contDiff.comp_contDiffOn hu) (Complex.continuous_im.comp_continuousOn huc)
      (fun x hx ↦ by simp [hu0 x hx]) (fun W hW hbdd ↦ ?_)⟩
  · refine ((ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp_memLp'
      (hgrad W hW hbdd)).ae_eq ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    exact (Complex.reCLM.hasFDerivAt.comp x
      (((hu.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds (hW hx))).hasFDerivAt)).fderiv.symm
  · refine ((ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.imCLM).comp_memLp'
      (hgrad W hW hbdd)).ae_eq ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
    exact (Complex.imCLM.hasFDerivAt.comp x
      (((hu.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds (hW hx))).hasFDerivAt)).fderiv.symm

end ComplexZeroLoc

/-! ### 4. Bi-Lipschitz smooth diffeomorphism pullback and weak-gradient chain rule -/

section Diffeo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Opens E}

private def pullbackTestFunction {Φ Ψ : E → E}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContinuousOn Ψ V)
    (hmapsΨ : Set.MapsTo Ψ V U) (hleft : Set.LeftInvOn Ψ Φ U) (ψ : 𝓓(V, ℝ)) : 𝓓(U, ℝ) :=
  let K_U : Set E := Ψ '' tsupport ψ
  have hKU_cpt : IsCompact K_U :=
    ψ.hasCompactSupport.isCompact.image_of_continuousOn (hΨ.mono ψ.tsupport_subset)
  have hKU_sub : K_U ⊆ (U : Set E) := (hmapsΨ.mono_left ψ.tsupport_subset).image_subset
  let fn : E → ℝ := (U : Set E).indicator (fun x ↦ ψ (Φ x))
  have hsupp : Function.support fn ⊆ K_U := fun x hx ↦ by
    have hxU : x ∈ (U : Set E) := by
      by_contra hxU
      exact hx (Set.indicator_of_notMem hxU _)
    change (U : Set E).indicator (fun y ↦ ψ (Φ y)) x ≠ 0 at hx
    rw [Set.indicator_of_mem hxU] at hx
    exact ⟨Φ x, subset_tsupport _ hx, hleft hxU⟩
  have hts : tsupport fn ⊆ K_U := closure_minimal hsupp hKU_cpt.isClosed
  have hcd : ContDiff ℝ (⊤ : ℕ∞) fn := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxK : x ∈ K_U
    · refine ((ψ.contDiff.comp_contDiffOn hΦ).contDiffAt
        (U.isOpen.mem_nhds (hKU_sub hxK))).congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds (hKU_sub hxK)] with y hy
      exact Set.indicator_of_mem hy _
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKU_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact Function.notMem_support.mp fun hys ↦ hy (hsupp hys)
  ⟨fn, hcd, hKU_cpt.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKU_sub⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pullbackTestFunction_apply_of_mem {Φ Ψ : E → E}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContinuousOn Ψ V)
    (hmapsΨ : Set.MapsTo Ψ V U) (hleft : Set.LeftInvOn Ψ Φ U)
    (ψ : 𝓓(V, ℝ)) {x : E} (hx : x ∈ (U : Set E)) :
    pullbackTestFunction hΦ hΨ hmapsΨ hleft ψ x = ψ (Φ x) := by
  unfold pullbackTestFunction
  exact Set.indicator_of_mem hx (fun y ↦ ψ (Φ y))

/-- Pullback stability of `MemW1p0Loc` (`1 ≤ p < ∞`) under a smooth diffeomorphism `Φ : U → V`
with bounded derivative, Jacobian bounded away from zero, and boundedness-preserving image. -/
theorem MemW1p0Loc.comp_diffeo {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Φ Ψ : E → E} {L c : ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V)
    (hmapsΦ : Set.MapsTo Φ U V) (hmapsΨ : Set.MapsTo Ψ V U)
    (hleft : Set.LeftInvOn Ψ Φ U) (hright : Set.LeftInvOn Φ Ψ V)
    (hbddΦ : ∀ s ⊆ (U : Set E), Bornology.IsBounded s → Bornology.IsBounded (Φ '' s))
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    {u : E → ℝ} (hu : MemW1p0Loc μ V p u) :
    MemW1p0Loc μ U p (u ∘ Φ) := by
  intro W hWU hbddW
  have hΨcont : ContinuousOn Ψ V := hΨ.continuousOn
  let W' : Opens E :=
    ⟨(V : Set E) ∩ (Ψ ⁻¹' (W : Set E)), hΨcont.isOpen_inter_preimage V.isOpen W.isOpen⟩
  have hW'_eq : (W' : Set E) = Φ '' (W : Set E) := by
    ext y
    exact ⟨fun ⟨hyV, hyW⟩ ↦ ⟨Ψ y, hyW, hright hyV⟩,
      fun ⟨x, hxW, hxy⟩ ↦ hxy ▸ ⟨hmapsΦ (hWU hxW), by simpa [hleft (hWU hxW)] using hxW⟩⟩
  have hW'V : W' ≤ V := inter_subset_left
  obtain ⟨v', hv'_val, hv'_mem⟩ := hu W' hW'V (hW'_eq ▸ hbddΦ W hWU hbddW)
  have hΦW : DifferentiableOn ℝ Φ W := (hΦ.differentiableOn (by simp)).mono hWU
  have hinjW : Set.InjOn Φ W := hleft.injOn.mono hWU
  have hmapsW : Set.MapsTo Φ W W' := fun x hx ↦ by rw [hW'_eq]; exact ⟨x, hx, rfl⟩
  have hLW : ∀ x ∈ (W : Set E), ‖fderiv ℝ Φ x‖ ≤ L := fun x hx ↦ hL x (hWU hx)
  have hdetW : ∀ x ∈ (W : Set E), c ≤ |(fderiv ℝ Φ x).det| := fun x hx ↦ hdet x (hWU hx)
  let T : TauCeti.W1p μ W' p →L[ℝ] TauCeti.W1p μ W p :=
    TauCeti.W1p.compL Φ hp hΦW hinjW hmapsW hLW hc hdetW
  have hac : Measure.AbsolutelyContinuous ((μ.restrict W).map Φ) (μ.restrict W') :=
    Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn μ W.isOpen hΦW hinjW hmapsW hc hdetW)
  have hmΦ : AEMeasurable Φ (μ.restrict W) := hΦW.continuousOn.aemeasurable W.isOpen.measurableSet
  refine ⟨T v', ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_compL_ae Φ hp hΦW hinjW hmapsW hLW hc hdetW v',
      ae_comp_of_map_absolutelyContinuous hmΦ hac hv'_val] with x h1 h2
    rw [h1, h2, Function.comp_apply]
  · refine closure_minimal ?_ (isClosed_closure.preimage T.continuous) hv'_mem
    rintro _ ⟨ψ, rfl⟩
    let φ : 𝓓(U, ℝ) := pullbackTestFunction hΦ hΨcont hmapsΨ hleft ψ
    refine Set.mem_preimage.mpr (subset_closure ⟨φ, ?_⟩)
    refine (TauCeti.W1p.ext_value (Lp.ext ?_)).symm
    filter_upwards [TauCeti.W1p.value_compL_ae Φ hp hΦW hinjW hmapsW hLW hc hdetW
        (TauCeti.W1p.restrictL hW'V (TauCeti.W1p.ofTestFunctionₗ μ V p ψ)),
      ae_comp_of_map_absolutelyContinuous hmΦ hac
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hW'V ψ),
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hWU φ,
      ae_restrict_mem W.isOpen.measurableSet] with x h1 h2 h3 hxW
    rw [h1, h2, h3, pullbackTestFunction_apply_of_mem hΦ hΨcont hmapsΨ hleft ψ (hWU hxW)]

/-- Pullback stability of `MemW12ZeroLoc` under a smooth bi-Lipschitz diffeomorphism. -/
theorem MemW12ZeroLoc.comp_diffeo {Φ Ψ : E → E} {L c : ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V)
    (hmapsΦ : Set.MapsTo Φ U V) (hmapsΨ : Set.MapsTo Ψ V U)
    (hleft : Set.LeftInvOn Ψ Φ U) (hright : Set.LeftInvOn Φ Ψ V)
    (hbddΦ : ∀ s ⊆ (U : Set E), Bornology.IsBounded s → Bornology.IsBounded (Φ '' s))
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    {u : E → ℂ} (hu : MemW12ZeroLoc μ V u) :
    MemW12ZeroLoc μ U (u ∘ Φ) :=
  ⟨hu.re.comp_diffeo ENNReal.ofNat_ne_top hΦ hΨ hmapsΦ hmapsΨ hleft hright hbddΦ hL hc hdet,
    hu.im.comp_diffeo ENNReal.ofNat_ne_top hΦ hΨ hmapsΦ hmapsΨ hleft hright hbddΦ hL hc hdet⟩

/-- Symmetric two-sided invariance of `MemW1p0Loc` (`1 ≤ p < ∞`) under mutually inverse smooth
diffeomorphisms `(Φ, Ψ)` between `U` and `V`. -/
theorem memW1p0Loc_comp_diffeo_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Φ Ψ : E → E} {L c L' c' : ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V)
    (hmapsΦ : Set.MapsTo Φ U V) (hmapsΨ : Set.MapsTo Ψ V U)
    (hleft : Set.LeftInvOn Ψ Φ U) (hright : Set.LeftInvOn Φ Ψ V)
    (hbddΦ : ∀ s ⊆ (U : Set E), Bornology.IsBounded s → Bornology.IsBounded (Φ '' s))
    (hbddΨ : ∀ s ⊆ (V : Set E), Bornology.IsBounded s → Bornology.IsBounded (Ψ '' s))
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hL' : ∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L')
    (hc' : 0 < c') (hdet' : ∀ y ∈ (V : Set E), c' ≤ |(fderiv ℝ Ψ y).det|)
    {u : E → ℝ} :
    MemW1p0Loc μ U p (u ∘ Φ) ↔ MemW1p0Loc μ V p u := by
  refine ⟨fun hcomp ↦ ?_,
    fun hu ↦ hu.comp_diffeo hp hΦ hΨ hmapsΦ hmapsΨ hleft hright hbddΦ hL hc hdet⟩
  refine (hcomp.comp_diffeo hp hΨ hΦ hmapsΨ hmapsΦ hright hleft hbddΨ hL' hc' hdet').congr_ae ?_
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  simp [Function.comp_apply, hright hy]

/-- Symmetric two-sided invariance of `MemW12ZeroLoc` under mutually inverse smooth
diffeomorphisms `(Φ, Ψ)` between `U` and `V`. -/
theorem memW12ZeroLoc_comp_diffeo_iff {Φ Ψ : E → E} {L c L' c' : ℝ}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ V)
    (hmapsΦ : Set.MapsTo Φ U V) (hmapsΨ : Set.MapsTo Ψ V U)
    (hleft : Set.LeftInvOn Ψ Φ U) (hright : Set.LeftInvOn Φ Ψ V)
    (hbddΦ : ∀ s ⊆ (U : Set E), Bornology.IsBounded s → Bornology.IsBounded (Φ '' s))
    (hbddΨ : ∀ s ⊆ (V : Set E), Bornology.IsBounded s → Bornology.IsBounded (Ψ '' s))
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hL' : ∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L')
    (hc' : 0 < c') (hdet' : ∀ y ∈ (V : Set E), c' ≤ |(fderiv ℝ Ψ y).det|)
    {u : E → ℂ} :
    MemW12ZeroLoc μ U (u ∘ Φ) ↔ MemW12ZeroLoc μ V u := by
  simp only [memW12ZeroLoc_iff]
  exact and_congr
    (memW1p0Loc_comp_diffeo_iff (u := fun y ↦ (u y).re) ENNReal.ofNat_ne_top hΦ hΨ hmapsΦ hmapsΨ
      hleft hright hbddΦ hbddΨ hL hc hdet hL' hc' hdet')
    (memW1p0Loc_comp_diffeo_iff (u := fun y ↦ (u y).im) ENNReal.ofNat_ne_top hΦ hΨ hmapsΦ hmapsΨ
      hleft hright hbddΦ hbddΨ hL hc hdet hL' hc' hdet')

/-- Weak-gradient chain rule under a `C¹` map `Φ : U → V` with nonvanishing Jacobian
determinant. -/
theorem weakGrad_comp_diffeo_ae {Φ : E → E} {u : E → ℝ} {g : E → E}
    (hg : TauCeti.HasWeakFDerivOn μ V u (fun y ↦ innerSL ℝ (g y)))
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : Set.MapsTo Φ U V) :
    weakGrad μ U (u ∘ Φ) =ᵐ[μ.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (g (Φ x)) := by
  refine weakGrad_ae_eq_of_hasWeakFDerivOn
    ((hg.comp_contDiffOn_diffeo hΦ hdet hmaps).congr_ae_deriv (.of_forall fun x ↦ ?_))
  ext w; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Weak-gradient chain rule for `u ∈ MemW1p0Loc μ V p` pulled back along `Φ : U → V`. -/
theorem MemW1p0Loc.weakGrad_comp_diffeo_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E → E} {u : E → ℝ}
    (hu : MemW1p0Loc μ V p u) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : Set.MapsTo Φ U V) :
    weakGrad μ U (u ∘ Φ) =ᵐ[μ.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (weakGrad μ V u (Φ x)) :=
  MeasureTheory.weakGrad_comp_diffeo_ae hu.hasWeakFDerivOn_weakGrad hΦ hdet hmaps

/-- Real-part weak-gradient chain rule for `u ∈ MemW12ZeroLoc μ V` pulled back along `Φ : U → V`. -/
theorem MemW12ZeroLoc.weakGradRe_comp_diffeo_ae {Φ : E → E} {u : E → ℂ}
    (hu : MemW12ZeroLoc μ V u) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : Set.MapsTo Φ U V) :
    weakGradRe μ U (u ∘ Φ) =ᵐ[μ.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (weakGradRe μ V u (Φ x)) :=
  hu.re.weakGrad_comp_diffeo_ae hΦ hdet hmaps

/-- Imaginary-part weak-gradient chain rule for `u ∈ MemW12ZeroLoc μ V` pulled back along
`Φ : U → V`. -/
theorem MemW12ZeroLoc.weakGradIm_comp_diffeo_ae {Φ : E → E} {u : E → ℂ}
    (hu : MemW12ZeroLoc μ V u) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hdet : ∀ x ∈ (U : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : Set.MapsTo Φ U V) :
    weakGradIm μ U (u ∘ Φ) =ᵐ[μ.restrict U]
      fun x ↦ (fderiv ℝ Φ x).adjoint (weakGradIm μ V u (Φ x)) :=
  hu.im.weakGrad_comp_diffeo_ae hΦ hdet hmaps

end Diffeo

/-! ### 5. Linear isometry pullback and cylindrical product lift -/

section LinearIsometry

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {U : Opens E} {V : Opens E'}

/-- Pullback of `MemW1p0Loc` along a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem MemW1p0Loc.comp_linearIsometryEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') (hUV : (U : Set E) = e ⁻¹' (V : Set E'))
    {u : E' → ℝ} (hu : MemW1p0Loc volume V p u) :
    MemW1p0Loc volume U p (u ∘ e) := by
  intro W hWU hbddW
  let W' : Opens E' := ⟨e.symm ⁻¹' (W : Set E), W.isOpen.preimage e.symm.continuous⟩
  have hWW' : (W : Set E) = e ⁻¹' (W' : Set E') := by ext x; simp [W']
  have hW'_eq : (W' : Set E') = e '' (W : Set E) := by
    ext y; exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [W'] using hx⟩
  have hW'V : W' ≤ V := fun y hy ↦ by
    have hxU : e.symm y ∈ (U : Set E) := hWU hy
    rwa [hUV, Set.mem_preimage, e.apply_symm_apply] at hxU
  obtain ⟨v', hv'_val, hv'_mem⟩ :=
    hu W' hW'V (hW'_eq ▸ e.lipschitzWith.isBounded_image hbddW)
  let T := TauCeti.W1p.compAffineIsometryEquivL (p := p) e.toAffineIsometryEquiv hWW'
  have hmp : MeasurePreserving e (volume.restrict W) (volume.restrict W') :=
    hWW' ▸ e.measurePreserving.restrict_preimage W'.isOpen.measurableSet
  refine ⟨T v', ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae
        e.toAffineIsometryEquiv hWW' v', hmp.quasiMeasurePreserving.ae hv'_val] with x h1 h2
    rw [h1]
    exact h2
  · refine closure_minimal ?_ (isClosed_closure.preimage T.continuous) hv'_mem
    rintro _ ⟨ψ, rfl⟩
    have hK : IsCompact (e ⁻¹' tsupport ψ) :=
      e.toHomeomorph.isProperMap.isCompact_preimage ψ.hasCompactSupport
    have hsub : tsupport (ψ ∘ e) ⊆ e ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ e.continuous
    let φ : 𝓓(U, ℝ) := ⟨ψ ∘ e, ψ.contDiff.comp e.contDiff,
      hK.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (hUV ▸ preimage_mono ψ.tsupport_subset)⟩
    refine Set.mem_preimage.mpr (subset_closure ⟨φ, ?_⟩)
    refine (TauCeti.W1p.ext_value (Lp.ext ?_)).symm
    filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hWW'
        (TauCeti.W1p.restrictL hW'V (TauCeti.W1p.ofTestFunctionₗ volume V p ψ)),
      hmp.quasiMeasurePreserving.ae
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hW'V ψ),
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hWU φ] with x h1 h2 h3
    rw [h1, h3]
    exact h2

/-- Pullback of `MemW12ZeroLoc` along a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem MemW12ZeroLoc.comp_linearIsometryEquiv
    (e : E ≃ₗᵢ[ℝ] E') (hUV : (U : Set E) = e ⁻¹' (V : Set E'))
    {u : E' → ℂ} (hu : MemW12ZeroLoc volume V u) :
    MemW12ZeroLoc volume U (u ∘ e) :=
  ⟨hu.re.comp_linearIsometryEquiv e hUV, hu.im.comp_linearIsometryEquiv e hUV⟩

/-- Weak-gradient chain rule under a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem weakGrad_comp_linearIsometryEquiv_ae
    (e : E ≃ₗᵢ[ℝ] E') (hUV : (U : Set E) = e ⁻¹' (V : Set E'))
    {u : E' → ℝ} {g : E' → E'}
    (hg : TauCeti.HasWeakFDerivOn volume V u (fun y ↦ innerSL ℝ (g y))) :
    weakGrad volume U (u ∘ e) =ᵐ[volume.restrict U] fun x ↦ e.symm (g (e x)) := by
  have hcomp := hg.comp_measurePreserving e.measurePreserving
    e.lipschitzWith.locallyLipschitz.locallyLipschitzOn (mapsTo_iff_subset_preimage.mpr hUV.subset)
  refine weakGrad_ae_eq_of_hasWeakFDerivOn (hcomp.congr_ae_deriv (.of_forall fun x ↦ ?_))
  ext w
  have hfe : fderiv ℝ (e : E → E') x = e.toLinearIsometry.toContinuousLinearMap := by
    change fderiv ℝ (e.toLinearIsometry.toContinuousLinearMap : E → E') x = _
    exact ContinuousLinearMap.fderiv _
  rw [ContinuousLinearMap.comp_apply, hfe]
  change ⟪g (e x), e w⟫_ℝ = ⟪e.symm (g (e x)), w⟫_ℝ
  rw [← e.inner_map_map (e.symm (g (e x))) w, e.apply_symm_apply]

end LinearIsometry

section ProductLift

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

private lemma locallyIntegrableOn_prod_univ_fst {F : Type*} [NormedAddCommGroup F]
    {Ω₁ : Opens E₁} {f : E₁ → F} (hf : LocallyIntegrableOn f Ω₁ volume) :
    LocallyIntegrableOn (fun q : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp q).1)
      (WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ)) volume := by
  let Ω_prod : Opens (WithLp 2 (E₁ × E₂)) :=
    ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
  change LocallyIntegrableOn (fun q : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp q).1)
    (Ω_prod : Set (WithLp 2 (E₁ × E₂))) volume
  refine locallyIntegrableOn_iff_forall_isCompact_closure.mpr fun V hVc hVsub ↦ ?_
  let K : Set (WithLp 2 (E₁ × E₂)) := closure (V : Set (WithLp 2 (E₁ × E₂)))
  let K₁ : Set E₁ := (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) '' K
  let K₂ : Set E₂ := (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).2) '' K
  have hK₁_cpt : IsCompact K₁ := hVc.image (WithLp.prod_continuous_ofLp 2 E₁ E₂).fst
  have hK₂_cpt : IsCompact K₂ := hVc.image (WithLp.prod_continuous_ofLp 2 E₁ E₂).snd
  have hK₁_sub : K₁ ⊆ (Ω₁ : Set E₁) := by rintro _ ⟨q, hq, rfl⟩; exact (hVsub hq).1
  have hf_int : Integrable f (volume.restrict K₁) := hf.integrableOn_compact_subset hK₁_sub hK₁_cpt
  have : IsFiniteMeasure (volume.restrict K₂) :=
    isFiniteMeasure_restrict.mpr hK₂_cpt.measure_lt_top.ne
  have hprod_int : Integrable (fun z : E₁ × E₂ ↦ f z.1)
      ((volume : Measure (E₁ × E₂)).restrict (K₁ ×ˢ K₂)) := by
    change Integrable _ ((volume.prod volume).restrict (K₁ ×ˢ K₂))
    rw [← Measure.prod_restrict]
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf_int).comp_fst _)
  have hmp := (WithLp.volume_preserving_ofLp E₁ E₂).restrict_preimage_emb
    (WithLp.homeomorphProd 2 E₁ E₂).measurableEmbedding (K₁ ×ˢ K₂)
  have hpre_int : Integrable (fun q : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp q).1)
      (volume.restrict (WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂))) :=
    (hmp.integrable_comp_emb (WithLp.homeomorphProd 2 E₁ E₂).measurableEmbedding).mpr hprod_int
  have hsub_pre : (V : Set (WithLp 2 (E₁ × E₂))) ⊆ WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂) :=
    fun q hq ↦ ⟨⟨q, subset_closure hq, rfl⟩, ⟨q, subset_closure hq, rfl⟩⟩
  exact (IntegrableOn.mono_set hpre_int hsub_pre).locallyIntegrableOn

private lemma hasWeakFDerivOn_prod_univ_fst {Ω₁ : Opens E₁} {u : E₁ → ℝ} {g : E₁ → E₁}
    (hg : TauCeti.HasWeakFDerivOn volume Ω₁ u (fun x ↦ innerSL ℝ (g x))) :
    TauCeti.HasWeakFDerivOn
      (volume : Measure (WithLp 2 (E₁ × E₂)))
      ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
        (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
      (fun q ↦ u (WithLp.ofLp q).1)
      (fun q ↦ innerSL ℝ (WithLp.toLp 2 (g (WithLp.ofLp q).1, (0 : E₂)))) := by
  let Q := WithLp 2 (E₁ × E₂)
  let Ω_prod : Opens Q :=
    ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
  have hu_loc : LocallyIntegrableOn (fun q : Q ↦ u (WithLp.ofLp q).1) Ω_prod volume :=
    locallyIntegrableOn_prod_univ_fst hg.locallyIntegrableOn
  have hg_loc : LocallyIntegrableOn (fun q : Q ↦ g (WithLp.ofLp q).1) Ω_prod volume :=
    locallyIntegrableOn_prod_univ_fst hg.locallyIntegrableOn_gradient
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun d ↦ ?_
  let d₁ : E₁ := (WithLp.ofLp d).1
  let d₂ : E₂ := (WithLp.ofLp d).2
  have hd_loc : LocallyIntegrableOn
      (fun q : Q ↦ innerSL ℝ (WithLp.toLp 2 (g (WithLp.ofLp q).1, (0 : E₂))) d) Ω_prod volume :=
    ((innerSL ℝ d₁).locallyIntegrableOn_comp hg_loc).congr
      (.of_forall fun q ↦ by simp [d₁, WithLp.prod_inner_apply, real_inner_comm])
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc, hd_loc, fun Φ ↦ ?_⟩
  have hd_split : d = WithLp.toLp 2 (d₁, 0) + WithLp.toLp 2 (0, d₂) :=
    WithLp.ofLp_injective 2 (by ext <;> simp [d₁, d₂])
  have hmp := WithLp.volume_preserving_toLp E₁ E₂
  have hΦ_diff : Differentiable ℝ (Φ : Q → ℝ) := Φ.contDiff.differentiable (by simp)
  have hint_dir (v : Q) : Integrable
      (fun z : E₁ × E₂ ↦ fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 z) v * u z.1)
      (volume.prod volume) := by
    let ψ : 𝓓(Ω_prod, ℝ) := TestFunction.lineDerivCLM ℝ v Φ
    have hp_int := (hmp.integrable_comp_emb
      (WithLp.homeomorphProd 2 E₁ E₂).symm.measurableEmbedding).mpr (ψ.integrable_smul hu_loc)
    refine hp_int.congr (.of_forall fun z ↦ ?_)
    change (TestFunction.lineDerivCLM ℝ v Φ) (WithLp.toLp 2 z) • u z.1 = _
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      (hΦ_diff (WithLp.toLp 2 z)).lineDeriv_eq_fderiv, smul_eq_mul]
  have hint_lhs1 := hint_dir (WithLp.toLp 2 (d₁, 0))
  have hint_lhs2 := hint_dir (WithLp.toLp 2 (0, d₂))
  have hint_rhs : Integrable
      (fun z : E₁ × E₂ ↦ Φ (WithLp.toLp 2 z) * ⟪g z.1, d₁⟫_ℝ) (volume.prod volume) := by
    have hp_int := (hmp.integrable_comp_emb
      (WithLp.homeomorphProd 2 E₁ E₂).symm.measurableEmbedding).mpr (Φ.integrable_smul hd_loc)
    exact hp_int.congr (.of_forall fun z ↦ by simp [WithLp.prod_inner_apply, smul_eq_mul, d₁])
  have hlhs_eq :
      ∫ q : Q, lineDeriv ℝ (Φ : Q → ℝ) q d • u (WithLp.ofLp q).1 ∂volume =
        (∫ z : E₁ × E₂, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 z) (WithLp.toLp 2 (d₁, 0)) * u z.1
          ∂(volume.prod volume)) +
        (∫ z : E₁ × E₂, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, d₂)) * u z.1
          ∂(volume.prod volume)) := by
    rw [← hmp.integral_comp (WithLp.homeomorphProd 2 E₁ E₂).symm.measurableEmbedding,
      ← integral_add hint_lhs1 hint_lhs2]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only
      rw [(hΦ_diff (WithLp.toLp 2 z)).lineDeriv_eq_fderiv, hd_split, map_add, smul_eq_mul,
        add_mul])
  have hrhs_eq :
      ∫ q : Q, (Φ : Q → ℝ) q •
        innerSL ℝ (WithLp.toLp 2 (g (WithLp.ofLp q).1, (0 : E₂))) d ∂volume =
        ∫ z : E₁ × E₂, Φ (WithLp.toLp 2 z) * ⟪g z.1, d₁⟫_ℝ ∂(volume.prod volume) := by
    rw [← hmp.integral_comp (WithLp.homeomorphProd 2 E₁ E₂).symm.measurableEmbedding]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [WithLp.prod_inner_apply, smul_eq_mul, d₁])
  have hterm2 :
      ∫ z : E₁ × E₂, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 z) (WithLp.toLp 2 (0, d₂)) * u z.1
        ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hint_lhs2]
    refine (integral_congr_ae (.of_forall fun x₁ ↦ ?_)).trans (integral_zero _ _)
    dsimp only
    rw [integral_mul_const]
    have hslice_emb : IsClosedEmbedding (fun x₂ : E₂ ↦ WithLp.toLp 2 (x₁, x₂)) :=
      (WithLp.homeomorphProd 2 E₁ E₂).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight x₁) (isClosedMap_prodMk_left x₁))
    let ψ : 𝓓((⊤ : Opens E₂), ℝ) :=
      ⟨fun x₂ ↦ Φ (WithLp.toLp 2 (x₁, x₂)),
        Φ.contDiff.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff).comp
          (contDiff_const.prodMk contDiff_id)),
        Φ.hasCompactSupport.comp_isClosedEmbedding hslice_emb, by simp⟩
    have hzero := (TauCeti.hasWeakLineDerivOn_const (μ := (volume : Measure E₂))
      (Ω := (⊤ : Opens E₂)) (v := d₂) (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simp only [smul_eq_mul, mul_one, mul_zero, integral_zero, neg_zero] at hzero
    have heq_int : ∫ x₂ : E₂, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (0, d₂)) = ∫ x₂ : E₂, lineDeriv ℝ (ψ : E₂ → ℝ) x₂ d₂ :=
      integral_congr_ae (.of_forall fun x₂ ↦ by
        dsimp only
        rw [((ψ.contDiff.differentiable (by simp)) x₂).lineDeriv_eq_fderiv]
        exact (TauCeti.fderiv_comp_toLp_snd (hΦ_diff _) d₂).symm)
    rw [heq_int, hzero, zero_mul]
  have hterm1 :
      ∫ z : E₁ × E₂, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 z) (WithLp.toLp 2 (d₁, 0)) * u z.1
        ∂(volume.prod volume) =
      -∫ z : E₁ × E₂, Φ (WithLp.toLp 2 z) * ⟪g z.1, d₁⟫_ℝ ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hint_lhs1, integral_prod_symm _ hint_rhs, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
    dsimp only
    have hslice_emb : IsClosedEmbedding (fun x₁ : E₁ ↦ WithLp.toLp 2 (x₁, x₂)) :=
      (WithLp.homeomorphProd 2 E₁ E₂).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft x₂) (isClosedMap_prodMk_right x₂))
    let φ₁ : 𝓓(Ω₁, ℝ) :=
      ⟨fun x₁ ↦ Φ (WithLp.toLp 2 (x₁, x₂)),
        Φ.contDiff.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.contDiff).comp
          (contDiff_id.prodMk contDiff_const)),
        Φ.hasCompactSupport.comp_isClosedEmbedding hslice_emb,
        (tsupport_comp_subset_preimage (Φ : Q → ℝ) hslice_emb.continuous).trans
          fun x₁ hx₁ ↦ (Φ.tsupport_subset hx₁).1⟩
    have hl1 : ∫ x₁ : E₁, fderiv ℝ (Φ : Q → ℝ) (WithLp.toLp 2 (x₁, x₂))
        (WithLp.toLp 2 (d₁, 0)) * u x₁ =
        ∫ x₁ : E₁, lineDeriv ℝ (φ₁ : E₁ → ℝ) x₁ d₁ • u x₁ :=
      integral_congr_ae (.of_forall fun x₁ ↦ by
        dsimp only
        rw [((φ₁.contDiff.differentiable (by simp)) x₁).lineDeriv_eq_fderiv, smul_eq_mul]
        have hl : HasFDerivAt (fun y : E₁ ↦ WithLp.toLp 2 (y, x₂))
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) x₁ :=
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt).comp x₁
            ((hasFDerivAt_id x₁).prodMk (hasFDerivAt_const x₂ x₁))
        have hc := (hΦ_diff (WithLp.toLp 2 (x₁, x₂))).hasFDerivAt.comp x₁ hl
        change _ = fderiv ℝ ((Φ : Q → ℝ) ∘ fun y : E₁ ↦ WithLp.toLp 2 (y, x₂)) x₁ d₁ * u x₁
        rw [hc.fderiv]; simp)
    rw [hl1, (TauCeti.hasWeakFDerivOn_iff.mp hg d₁).integral_lineDeriv_smul_eq_neg_integral_smul
      φ₁]; rfl
  rw [hlhs_eq, hterm1, hterm2, add_zero, hrhs_eq]

/-- Weak gradient of a cylindrical lift `(x₁, x₂) ↦ W1p.value u x₁` on `Ω₁ × E₂`. -/
theorem weakGrad_prod_univ_w1p_value_ae {Ω₁ : Opens E₁} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p (volume : Measure E₁) Ω₁ p) :
    let Ω_prod : Opens (WithLp 2 (E₁ × E₂)) :=
      ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
        (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
    weakGrad (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod
      (fun q ↦ TauCeti.W1p.value u (WithLp.ofLp q).1)
      =ᵐ[volume.restrict Ω_prod]
      fun q ↦ WithLp.toLp 2 (TauCeti.W1p.gradient u (WithLp.ofLp q).1, 0) :=
  weakGrad_ae_eq_of_hasWeakFDerivOn (hasWeakFDerivOn_prod_univ_fst (TauCeti.W1p.hasWeakFDerivOn u))

private lemma map_restrict_fst_prod_le {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))}
    (hW : (W : Set (WithLp 2 (E₁ × E₂))) ⊆ WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ))
    {R : ℝ} (hWR : ∀ q ∈ (W : Set (WithLp 2 (E₁ × E₂))), (WithLp.ofLp q).2 ∈ Metric.ball 0 R) :
    ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      volume (Metric.ball (0 : E₂) R) • (volume : Measure E₁).restrict Ω₁ := by
  let S : Set (E₁ × E₂) := (Ω₁ : Set E₁) ×ˢ Metric.ball (0 : E₂) R
  have hWS : (W : Set (WithLp 2 (E₁ × E₂))) ⊆ WithLp.ofLp ⁻¹' S :=
    fun q hq ↦ ⟨(hW hq).1, hWR q hq⟩
  have hm_ofLp : Measurable (WithLp.ofLp : WithLp 2 (E₁ × E₂) → E₁ × E₂) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).measurable
  have hmp := (WithLp.volume_preserving_ofLp E₁ E₂).restrict_preimage_emb
    (WithLp.homeomorphProd 2 E₁ E₂).measurableEmbedding S
  have hprod_eq : (volume : Measure (E₁ × E₂)).restrict S =
      ((volume : Measure E₁).restrict Ω₁).prod
        ((volume : Measure E₂).restrict (Metric.ball 0 R)) := by
    change (volume.prod volume).restrict S = _
    rw [Measure.prod_restrict]
  have : IsFiniteMeasure ((volume : Measure E₂).restrict (Metric.ball 0 R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  calc ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
        (Prod.fst ∘ (WithLp.ofLp : WithLp 2 (E₁ × E₂) → E₁ × E₂))
      ≤ ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict (WithLp.ofLp ⁻¹' S)).map
          (Prod.fst ∘ (WithLp.ofLp : WithLp 2 (E₁ × E₂) → E₁ × E₂)) :=
        Measure.map_mono (Measure.restrict_mono hWS le_rfl) (measurable_fst.comp hm_ofLp)
    _ = (((volume : Measure (WithLp 2 (E₁ × E₂))).restrict (WithLp.ofLp ⁻¹' S)).map
          WithLp.ofLp).map Prod.fst := by rw [Measure.map_map measurable_fst hm_ofLp]
    _ = (((volume : Measure E₁).restrict Ω₁).prod
          ((volume : Measure E₂).restrict (Metric.ball 0 R))).map Prod.fst := by
        rw [hmp.map_eq, hprod_eq]
    _ = volume (Metric.ball (0 : E₂) R) • (volume : Measure E₁).restrict Ω₁ := by
        rw [Measure.map_fst_prod, Measure.restrict_apply_univ]

private lemma memLp_comp_fst_of_map_le {F : Type*} [NormedAddCommGroup F]
    {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmap : ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      C • (volume : Measure E₁).restrict Ω₁)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp F p ((volume : Measure E₁).restrict Ω₁)) :
    MemLp (fun q : WithLp 2 (E₁ × E₂) ↦ f (WithLp.ofLp q).1) p (volume.restrict W) := by
  have hm_fst : AEMeasurable (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1)
      (volume.restrict W) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).fst.measurable.aemeasurable
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).mpr <|
    (eLpNorm_comp_le_of_map_le_smul (g := f) hm_fst hmap p).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hC)
        (Lp.eLpNorm_lt_top f))

private def prodSliceLiftAux {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hW : W ≤ ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmap : ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      C • (volume : Measure E₁).restrict Ω₁)
    (w : TauCeti.W1p (volume : Measure E₁) Ω₁ p) :
    TauCeti.W1p (volume : Measure (WithLp 2 (E₁ × E₂))) W p :=
  let inlL : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E₁ E₂)
  let hv := memLp_comp_fst_of_map_le hC hmap p (TauCeti.W1p.value w)
  let hg := inlL.comp_memLp' (memLp_comp_fst_of_map_le hC hmap p (TauCeti.W1p.gradient w))
  TauCeti.W1p.mk (hv.toLp _) (hg.toLp _) <| by
    refine (((hasWeakFDerivOn_prod_univ_fst (TauCeti.W1p.hasWeakFDerivOn w)).mono hW).congr_ae
      hv.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with q hq
    rw [hq]; rfl

private lemma value_prodSliceLiftAux_ae {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hW : W ≤ ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmap : ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      C • (volume : Measure E₁).restrict Ω₁)
    (w : TauCeti.W1p (volume : Measure E₁) Ω₁ p) :
    TauCeti.W1p.value (prodSliceLiftAux hW hC hmap w) =ᵐ[volume.restrict W]
      fun q ↦ TauCeti.W1p.value w (WithLp.ofLp q).1 := by
  rw [prodSliceLiftAux, TauCeti.W1p.value_mk]
  exact (memLp_comp_fst_of_map_le hC hmap p (TauCeti.W1p.value w)).coeFn_toLp

private lemma norm_prodSliceLiftAux_le {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hW : W ≤ ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmap : ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      C • (volume : Measure E₁).restrict Ω₁)
    (w : TauCeti.W1p (volume : Measure E₁) Ω₁ p) :
    ‖prodSliceLiftAux hW hC hmap w‖ ≤ 2 * (C ^ (1 / p).toReal).toReal * ‖w‖ := by
  have hm_fst : AEMeasurable (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1)
      (volume.restrict W) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).fst.measurable.aemeasurable
  have hcr_ne : C ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  have hnv : ‖TauCeti.W1p.value (prodSliceLiftAux hW hC hmap w)‖ ≤
      (C ^ (1 / p).toReal).toReal * ‖TauCeti.W1p.value w‖ := by
    rw [prodSliceLiftAux, TauCeti.W1p.value_mk, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hcr_ne (Lp.eLpNorm_ne_top _))
      (eLpNorm_comp_le_of_map_le_smul (g := TauCeti.W1p.value w) hm_fst hmap p)
  let inlL : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E₁ E₂)
  have hng : ‖TauCeti.W1p.gradient (prodSliceLiftAux hW hC hmap w)‖ ≤
      (C ^ (1 / p).toReal).toReal * ‖TauCeti.W1p.gradient w‖ := by
    rw [prodSliceLiftAux, TauCeti.W1p.gradient_mk, Lp.norm_toLp, Lp.norm_def,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hcr_ne (Lp.eLpNorm_ne_top _)) ?_
    have hg1 := memLp_comp_fst_of_map_le hC hmap p (TauCeti.W1p.gradient w)
    have hle1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 1)
      (inlL.comp_memLp' hg1).aestronglyMeasurable
      (.of_forall fun q ↦ by
        change ‖WithLp.toLp 2 (TauCeti.W1p.gradient w (WithLp.ofLp q).1, (0 : E₂))‖ ≤
          1 * ‖TauCeti.W1p.gradient w (WithLp.ofLp q).1‖
        rw [one_mul, WithLp.norm_toLp_fst]) p
    rw [ENNReal.ofReal_one, one_mul] at hle1
    exact hle1.trans (eLpNorm_comp_le_of_map_le_smul (g := TauCeti.W1p.gradient w) hm_fst hmap p)
  have hsum := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (prodSliceLiftAux hW hC hmap w)
  have hv_le : ‖TauCeti.W1p.value w‖ ≤ ‖w‖ := by
    rw [TauCeti.W1p.value_coe]; exact TauCeti.Sobolev1JetLp.norm_value_le w.val
  have hg_le : ‖TauCeti.W1p.gradient w‖ ≤ ‖w‖ := by
    rw [TauCeti.W1p.gradient_coe]; exact TauCeti.Sobolev1JetLp.norm_gradient_le w.val
  have hcr_nn : 0 ≤ (C ^ (1 / p).toReal).toReal := ENNReal.toReal_nonneg
  nlinarith

private def prodSliceLiftL {Ω₁ : Opens E₁} {W : Opens (WithLp 2 (E₁ × E₂))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hW : W ≤ ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmap : ((volume : Measure (WithLp 2 (E₁ × E₂))).restrict W).map
      (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1) ≤
      C • (volume : Measure E₁).restrict Ω₁) :
    TauCeti.W1p (volume : Measure E₁) Ω₁ p →L[ℝ]
      TauCeti.W1p (volume : Measure (WithLp 2 (E₁ × E₂))) W p :=
  let hm_fst : AEMeasurable (fun q : WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp q).1)
      (volume.restrict W) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).fst.measurable.aemeasurable
  let hac := Measure.absolutelyContinuous_of_le_smul hmap
  LinearMap.mkContinuous
    { toFun := prodSliceLiftAux hW hC hmap
      map_add' w₁ w₂ := TauCeti.W1p.ext_value <| Lp.ext <| by
        rw [map_add]
        filter_upwards [value_prodSliceLiftAux_ae hW hC hmap (w₁ + w₂),
          Lp.coeFn_add (TauCeti.W1p.value (prodSliceLiftAux hW hC hmap w₁))
            (TauCeti.W1p.value (prodSliceLiftAux hW hC hmap w₂)),
          value_prodSliceLiftAux_ae hW hC hmap w₁,
          value_prodSliceLiftAux_ae hW hC hmap w₂,
          ae_comp_of_map_absolutelyContinuous hm_fst hac
            (Lp.coeFn_add (TauCeti.W1p.value w₁) (TauCeti.W1p.value w₂))]
          with q h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply]
      map_smul' a w := TauCeti.W1p.ext_value <| Lp.ext <| by
        rw [RingHom.id_apply, map_smul]
        filter_upwards [value_prodSliceLiftAux_ae hW hC hmap (a • w),
          Lp.coeFn_smul a (TauCeti.W1p.value (prodSliceLiftAux hW hC hmap w)),
          value_prodSliceLiftAux_ae hW hC hmap w,
          ae_comp_of_map_absolutelyContinuous hm_fst hac
            (Lp.coeFn_smul a (TauCeti.W1p.value w))] with q h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, map_smul, h4, Pi.smul_apply] }
    (2 * (C ^ (1 / p).toReal).toReal) (norm_prodSliceLiftAux_le hW hC hmap)

/-- Cylindrical product lift for `w1p0Submodule`: lifting `u ∈ w1p0Submodule volume Ω₁ p` along
the first projection `(x₁, x₂) ↦ x₁` produces an element of `MemW1p0Loc` on the product cylinder
`Ω₁ × E₂ ⊆ WithLp 2 (E₁ × E₂)` with weak gradient `(∇u(x₁), 0)`. -/
theorem memW1p0Loc_prod_univ_of_mem_w1p0Submodule {Ω₁ : Opens E₁} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.W1p (volume : Measure E₁) Ω₁ p}
    (hu : u ∈ TauCeti.w1p0Submodule volume Ω₁ p) :
    let Ω_prod : Opens (WithLp 2 (E₁ × E₂)) :=
      ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
        (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
    MemW1p0Loc (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod p
      (fun q ↦ TauCeti.W1p.value u (WithLp.ofLp q).1) ∧
    weakGrad (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod
      (fun q ↦ TauCeti.W1p.value u (WithLp.ofLp q).1)
      =ᵐ[volume.restrict Ω_prod]
      fun q ↦ WithLp.toLp 2 (TauCeti.W1p.gradient u (WithLp.ofLp q).1, 0) := by
  let Q := WithLp 2 (E₁ × E₂)
  let Ω_prod : Opens Q :=
    ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
  refine ⟨fun W hW hbddW ↦ ?_, weakGrad_prod_univ_w1p_value_ae u⟩
  obtain ⟨R₀, hR₀⟩ := ((WithLp.sndL 2 ℝ E₁ E₂).lipschitzWith.isBounded_image hbddW).subset_ball 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hWR : ∀ q ∈ (W : Set Q), (WithLp.ofLp q).2 ∈ Metric.ball (0 : E₂) R := fun q hq ↦
    Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ ⟨q, hq, rfl⟩)
  have hC_ne : volume (Metric.ball (0 : E₂) R) ≠ ⊤ := measure_ball_lt_top.ne
  have hmap := map_restrict_fst_prod_le hW hWR
  let L_W : TauCeti.W1p (volume : Measure E₁) Ω₁ p →L[ℝ]
      TauCeti.W1p (volume : Measure Q) W p := prodSliceLiftL hW hC_ne hmap
  refine ⟨L_W u, value_prodSliceLiftAux_ae hW hC_ne hmap u, ?_⟩
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    (isClosed_closure.preimage L_W.continuous) (fun φ₁ ↦ ?_) hu
  let χ : ContDiffBump (0 : E₂) := ⟨R, R + 1, hR_pos, lt_add_one R⟩
  let fn : Q → ℝ := fun q ↦ φ₁ (WithLp.ofLp q).1 * χ (WithLp.ofLp q).2
  let K_prod : Set Q :=
    WithLp.toLp 2 '' (tsupport (φ₁ : E₁ → ℝ) ×ˢ Metric.closedBall (0 : E₂) (R + 1))
  have hK_cpt : IsCompact K_prod :=
    (φ₁.hasCompactSupport.prod (isCompact_closedBall (0 : E₂) (R + 1))).image
      (WithLp.homeomorphProd 2 E₁ E₂).symm.continuous
  have hsupp_fn : Function.support fn ⊆ K_prod := fun q hq ↦ by
    have hmem : (WithLp.ofLp q).2 ∈ Function.support (χ : E₂ → ℝ) := right_ne_zero_of_mul hq
    rw [χ.support_eq] at hmem
    exact ⟨WithLp.ofLp q, ⟨subset_tsupport _ (left_ne_zero_of_mul hq),
      Metric.ball_subset_closedBall hmem⟩, rfl⟩
  have hts_fn : tsupport fn ⊆ K_prod := closure_minimal hsupp_fn hK_cpt.isClosed
  have hK_sub : K_prod ⊆ (Ω_prod : Set Q) := by
    rintro _ ⟨⟨x₁, _⟩, ⟨hx₁, _⟩, rfl⟩; exact ⟨φ₁.tsupport_subset hx₁, trivial⟩
  let Φ : 𝓓(Ω_prod, ℝ) :=
    ⟨fn, (φ₁.contDiff.comp (WithLp.fstL 2 ℝ E₁ E₂).contDiff).mul
        (χ.contDiff.comp (WithLp.sndL 2 ℝ E₁ E₂).contDiff),
      hK_cpt.of_isClosed_subset (isClosed_tsupport _) hts_fn, hts_fn.trans hK_sub⟩
  refine Set.mem_preimage.mpr (subset_closure ⟨Φ, ?_⟩)
  refine (TauCeti.W1p.ext_value (Lp.ext ?_)).symm
  have hm_fst : AEMeasurable (fun q : Q ↦ (WithLp.ofLp q).1) (volume.restrict W) :=
    (WithLp.prod_continuous_ofLp 2 E₁ E₂).fst.measurable.aemeasurable
  filter_upwards [value_prodSliceLiftAux_ae hW hC_ne hmap
      (TauCeti.W1p.ofTestFunctionₗ volume Ω₁ p φ₁),
    ae_comp_of_map_absolutelyContinuous hm_fst (Measure.absolutelyContinuous_of_le_smul hmap)
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ₁),
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hW Φ,
    ae_restrict_mem W.isOpen.measurableSet] with q h1 h2 h3 hqW
  change TauCeti.W1p.value (prodSliceLiftAux hW hC_ne hmap _) q = _
  rw [h1, h2, h3]
  change φ₁ (WithLp.ofLp q).1 = φ₁ (WithLp.ofLp q).1 * χ (WithLp.ofLp q).2
  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hWR q hqW)), mul_one]

/-- Complex cylindrical product lift: lifting `u ∈ w12ZeroSubmodule volume Ω₁` along the first
projection `(x₁, x₂) ↦ x₁` produces an element of `MemW12ZeroLoc` on
`Ω₁ × E₂ ⊆ WithLp 2 (E₁ × E₂)` with weak gradients `(gradRe u (x₁), 0)` and `(gradIm u (x₁), 0)`. -/
theorem memW12ZeroLoc_prod_univ_of_mem_w12ZeroSubmodule {Ω₁ : Opens E₁}
    {u : TauCeti.W12Complex (volume : Measure E₁) Ω₁}
    (hu : u ∈ TauCeti.w12ZeroSubmodule volume Ω₁) :
    let Ω_prod : Opens (WithLp 2 (E₁ × E₂)) :=
      ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
        (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
    MemW12ZeroLoc (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod
      (fun q ↦ TauCeti.W12Complex.value u (WithLp.ofLp q).1) ∧
    (weakGradRe (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod
      (fun q ↦ TauCeti.W12Complex.value u (WithLp.ofLp q).1)
      =ᵐ[volume.restrict Ω_prod]
      fun q ↦ WithLp.toLp 2 (TauCeti.W12Complex.gradRe u (WithLp.ofLp q).1, 0)) ∧
    (weakGradIm (volume : Measure (WithLp 2 (E₁ × E₂))) Ω_prod
      (fun q ↦ TauCeti.W12Complex.value u (WithLp.ofLp q).1)
      =ᵐ[volume.restrict Ω_prod]
      fun q ↦ WithLp.toLp 2 (TauCeti.W12Complex.gradIm u (WithLp.ofLp q).1, 0)) := by
  let Q := WithLp 2 (E₁ × E₂)
  let Ω_prod : Opens Q :=
    ⟨WithLp.ofLp ⁻¹' ((Ω₁ : Set E₁) ×ˢ Set.univ),
      (Ω₁.isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 E₁ E₂)⟩
  obtain ⟨huRe, huIm⟩ := (TauCeti.mem_w12ZeroSubmodule_iff u).mp hu
  obtain ⟨hmemRe, hgradRe⟩ := memW1p0Loc_prod_univ_of_mem_w1p0Submodule (E₂ := E₂) huRe
  obtain ⟨hmemIm, hgradIm⟩ := memW1p0Loc_prod_univ_of_mem_w1p0Submodule (E₂ := E₂) huIm
  have hpull_ae : ∀ {P : E₁ → Prop},
      (∀ᵐ x₁ ∂(volume : Measure E₁).restrict Ω₁, P x₁) →
      ∀ᵐ q ∂(volume : Measure Q).restrict Ω_prod, P (WithLp.ofLp q).1 := fun {P} hP ↦ by
    have hprod_ae : ∀ᵐ z : E₁ × E₂ ∂((volume : Measure E₁).restrict Ω₁).prod
        (volume : Measure E₂), P z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hP
    have hprod_res : ∀ᵐ z : E₁ × E₂ ∂(volume : Measure (E₁ × E₂)).restrict
        ((Ω₁ : Set E₁) ×ˢ Set.univ), P z.1 := by
      change ∀ᵐ z ∂(volume.prod volume).restrict ((Ω₁ : Set E₁) ×ˢ Set.univ), P z.1
      rwa [← Measure.restrict_prod_eq_prod_univ]
    have hmp := (WithLp.volume_preserving_ofLp E₁ E₂).restrict_preimage_emb
      (WithLp.homeomorphProd 2 E₁ E₂).measurableEmbedding ((Ω₁ : Set E₁) ×ˢ Set.univ)
    exact hmp.quasiMeasurePreserving.ae hprod_res
  have hre_ae : (fun q : Q ↦ TauCeti.W1p.value u.re (WithLp.ofLp q).1) =ᵐ[volume.restrict Ω_prod]
      fun q ↦ (TauCeti.W12Complex.value u (WithLp.ofLp q).1).re :=
    hpull_ae ((TauCeti.W12Complex.re_value_apply_ae u).mono fun _ hx ↦ hx.symm)
  have him_ae : (fun q : Q ↦ TauCeti.W1p.value u.im (WithLp.ofLp q).1) =ᵐ[volume.restrict Ω_prod]
      fun q ↦ (TauCeti.W12Complex.value u (WithLp.ofLp q).1).im :=
    hpull_ae ((TauCeti.W12Complex.im_value_apply_ae u).mono fun _ hx ↦ hx.symm)
  refine ⟨⟨hmemRe.congr_ae hre_ae, hmemIm.congr_ae him_ae⟩, ?_, ?_⟩
  · rw [weakGradRe_def, TauCeti.W12Complex.gradRe_def]
    exact (weakGrad_congr_ae hre_ae.symm).trans hgradRe
  · rw [weakGradIm_def, TauCeti.W12Complex.gradIm_def]
    exact (weakGrad_congr_ae him_ae.symm).trans hgradIm

end ProductLift

/-! ### 6. Non-vacuity and boundary-trace sharpness benchmarks -/

section Benchmarks

/-- Non-vacuity witness: `MemW12ZeroLoc volume ⊤` on `ℝ` contains a function not almost everywhere
equal to zero. -/
theorem exists_nonzero_memW12ZeroLoc :
    ∃ u : ℝ → ℂ, MemW12ZeroLoc volume (⊤ : Opens ℝ) u ∧ ¬ (u =ᵐ[volume] 0) := by
  obtain ⟨w, hw_mem, hw_ne⟩ := TauCeti.exists_nonzero_w12ZeroSubmodule_real
  refine ⟨TauCeti.W12Complex.value w, memW12ZeroLoc_of_mem_w12ZeroSubmodule hw_mem, fun hae ↦ ?_⟩
  apply hw_ne
  apply Lp.ext
  have h0 := Lp.coeFn_zero ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
  simp only [Opens.coe_top, Measure.restrict_univ] at h0 ⊢
  exact hae.trans h0.symm

/-- Boundary-trace sharpness witness: on the bounded open interval `(-1, 1) ⊆ ℝ`, the smooth
constant function `1` fails `MemW12ZeroLoc` because its endpoint boundary traces are nonzero. -/
theorem not_memW12ZeroLoc_const_one_Ioo :
    ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (1 : ℂ)) ∧
      ¬ MemW12ZeroLoc volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ (fun _ ↦ 1) := by
  refine ⟨contDiff_const, fun h ↦ ?_⟩
  let I : Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  have hfin : IsFiniteMeasure (volume.restrict (I : Set ℝ)) := ⟨by simp [I]⟩
  have hbdd : Bornology.IsBounded (I : Set ℝ) := by
    simpa [I] using Metric.isBounded_Ioo (-1 : ℝ) 1
  obtain ⟨w, hw_mem, hw_val⟩ := (memW1p0Loc_iff_exists_w1p0_of_isBounded hbdd).mp h.re
  have hw_eq : w = TauCeti.W1p.const (mu := volume) (Omega := I) (p := 2) 1 := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    rw [TauCeti.W1p.value_const]
    exact hw_val.trans (Lp.coeFn_const 2 (volume.restrict (I : Set ℝ)) (1 : ℝ)).symm
  have hab : (-1 : ℝ) < 1 := by norm_num
  have htr0 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hw_mem
  rw [hw_eq, TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalRepresentativeL_const] at htr0
  exact one_ne_zero (congrArg Prod.fst htr0)

end Benchmarks

end MeasureTheory

end
