/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Algebra.Group.DjokovicPolynomial
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Compact Elements, LCA Characteristic Functions, and Trigonometric-Series Measures

This module develops three reusable components in topological abelian harmonic analysis, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Compact elements and constancy of continuous group polynomials**
   (`TopologicalAddGroup.IsCompactElement`,
   `TopologicalAddGroup.eq_const_of_continuous_fwdDiff_iter_eq_zero`): an element `h` of an additive
   topological abelian group `Y` is *compact* (monothetic) if the closure of `ℤ • h` is compact.
   Every element of a compact group or of `ℚ_[p]` is compact, and any continuous map `Y → ℂ`
   annihilated by some iterated forward difference `Δ_[h]^[n + 1]` on a compact-element group is
   constant.
2. **Characteristic functions on locally compact abelian groups**
   (`MeasureTheory.lcaCharFun`, `MeasureTheory.ext_of_forall_lcaCharFun_eq`,
   `MeasureTheory.exists_map_add_eq_of_forall_lcaCharFun_eq_mul`): the Fourier–Stieltjes transform
   $\widehat{\mu}(\chi) = \int_X \chi(x)\,d\mu(x)$ for $\chi \in \widehat{X}$, uniqueness of
   finite Borel measures on Polish LCA groups via Stone–Weierstrass character separation, and
   character-ratio identification of translated measures via Pontryagin–van Kampen biduality.
3. **Trigonometric-series probability measures on compact abelian groups**
   (`MeasureTheory.haarAddProb`, `MeasureTheory.compactFourierDensity`,
   `MeasureTheory.compactFourierProbMeasure`, `MeasureTheory.lcaCharFun_compactFourierProbMeasure`,
   `MeasureTheory.not_exists_map_add_eq_of_sign_flip`): normalized additive Haar probability
   measure, strictly positive continuous densities from Hermitian $\ell^1$-small character series,
   prescribed-Fourier-coefficient probability measures, and non-translation-equivalence under
   nontrivial sign flips.

## Main definitions

* `TopologicalAddGroup.IsCompactElement`: compact (monothetic) elements of an additive topological
  abelian group.
* `MeasureTheory.lcaCharFun`: the characteristic function (Fourier–Stieltjes transform) of a measure
  on an additive topological abelian group.
* `MeasureTheory.haarAddProb`: normalized additive Haar probability measure on a compact additive
  topological group.
* `MeasureTheory.compactFourierDensity`, `MeasureTheory.compactFourierProbMeasure`: trigonometric
  series density and associated probability measure on a compact abelian group.

## Main results

* `TopologicalAddGroup.isCompactElement_of_compactSpace`,
  `TopologicalAddGroup.isCompactElement_padic`,
  `TopologicalAddGroup.eq_const_of_continuous_fwdDiff_iter_eq_zero`: compact elements in compact
  groups and `ℚ_[p]`, constancy of continuous group polynomials, and positive/negative witnesses on
  `AddCircle (1 : ℝ)` and `ℝ`.
* `MeasureTheory.lcaCharFun_zero`, `MeasureTheory.lcaCharFun_neg_eq_conj`,
  `MeasureTheory.lcaCharFun_map_add_const`, `MeasureTheory.norm_lcaCharFun_le_one`,
  `MeasureTheory.ext_of_forall_lcaCharFun_eq`,
  `MeasureTheory.exists_map_add_eq_of_forall_lcaCharFun_eq_mul`: basic properties, uniqueness,
  and translation-ratio characterization of characteristic functions on Polish LCA groups.
* `MeasureTheory.compactFourierSeries_eq_re`, `MeasureTheory.continuous_compactFourierDensity`,
  `MeasureTheory.compactFourierDensity_pos`,
  `MeasureTheory.isProbabilityMeasure_compactFourierProbMeasure`,
  `MeasureTheory.lcaCharFun_compactFourierProbMeasure`,
  `MeasureTheory.not_exists_map_add_eq_of_sign_flip`,
  `MeasureTheory.exists_compactFourierProbMeasure_sign_flip_not_map_add_unitAddCircle`:
  trigonometric-series probability measures, sign-flip non-translation theorem, and witness on
  `AddCircle (1 : ℝ)`.

## References

* [E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*][hewitt-ross-1963], Vol. I (1963),
  Springer, Grundlehren der mathematischen Wissenschaften, `doi:10.1007/978-3-662-40409-6`,
  ISBN 978-3-662-39358-1.
* [W. Rudin, *Fourier Analysis on Groups*][rudin-1990] (1990), Wiley,
  `doi:10.1002/9781118165621`.
* [C. Berg and G. Forst, *Potential Theory on Locally Compact Abelian Groups*][berg-forst-1975]
  (1975), Springer, `doi:10.1007/978-3-642-66128-0`.
* Gennadiy Feldman, *On the Li--Zheng theorem*, arXiv:2404.10916 (2024) (source licensed under
  CC0 1.0).

## Tags

compact element, monothetic group, group polynomial, forward difference, characteristic function,
Fourier-Stieltjes transform, Pontryagin duality, Haar measure
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal fwdDiff

/-! ### Section 1: Compact Elements in Topological Abelian Groups -/

namespace TopologicalAddGroup

/-- An element `h` of an additive topological abelian group `Y` is *compact* (or *monothetic*)
if the closure of its cyclic subgroup `ℤ • h` is compact. -/
@[expose]
def IsCompactElement {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] (h : Y) : Prop :=
  IsCompact (closure (Set.range (fun m : ℤ ↦ m • h)))

/-- Definitional characterization of `TopologicalAddGroup.IsCompactElement`. -/
theorem isCompactElement_def {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] (h : Y) :
    IsCompactElement h ↔ IsCompact (closure (Set.range (fun m : ℤ ↦ m • h))) := Iff.rfl

@[simp, grind =]
theorem isCompactElement_iff {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] (h : Y) :
    IsCompactElement h ↔ IsCompact (closure (Set.range (fun m : ℤ ↦ m • h))) := Iff.rfl

/-- Every element of a compact additive topological abelian group is compact. -/
theorem isCompactElement_of_compactSpace {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [CompactSpace Y] (h : Y) : IsCompactElement h :=
  isClosed_closure.isCompact

/-- Every element of the `p`-adic numbers `ℚ_[p]` is compact. -/
theorem isCompactElement_padic (p : ℕ) [Fact p.Prime] (h : ℚ_[p]) :
    IsCompactElement h := by
  rw [isCompactElement_iff]
  have hsub : Set.range (fun m : ℤ ↦ m • h) ⊆ Metric.closedBall (0 : ℚ_[p]) ‖h‖ := by
    rintro _ ⟨m, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, zsmul_eq_mul, norm_mul]
    have hm : ‖(m : ℚ_[p])‖ ≤ 1 := by
      rw [← PadicInt.coe_intCast (p := p) m]
      exact PadicInt.norm_le_one _
    simpa using mul_le_mul_of_nonneg_right hm (norm_nonneg h)
  exact (isCompact_closedBall (0 : ℚ_[p]) ‖h‖).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

/-- **Constancy of continuous group polynomials on compact-element groups**: if `Y` is an additive
topological abelian group in which every element is compact, then every continuous function
`f : Y → ℂ` annihilated by some iterated forward-difference operator `Δ_[h]^[n + 1]` is
constant. -/
theorem eq_const_of_continuous_fwdDiff_iter_eq_zero {Y : Type*} [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (hcomp : ∀ h : Y, IsCompactElement h) {f : Y → ℂ} (hf : Continuous f)
    (hpoly : ∃ n : ℕ, ∀ y h : Y, Δ_[h]^[n + 1] f y = 0) (y : Y) :
    f y = f 0 := by
  obtain ⟨n, hn⟩ := hpoly
  revert y
  induction n generalizing f with
  | zero =>
    intro y
    have h0 := hn 0 y
    rw [Function.iterate_one, fwdDiff_apply, zero_add] at h0
    exact sub_eq_zero.mp h0
  | succ n ih =>
    intro y
    -- Step 1: Reduce `Δ_[y] f` to a constant `c` via the induction hypothesis.
    have hg_cont : Continuous (Δ_[y] f) :=
      (hf.comp (continuous_id.add continuous_const)).sub hf
    have hgp : GroupPolynomial.IsGroupPolynomialOfDegLe (n + 1) f :=
      PaperLib.GroupPolynomial.isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero hn
    have hg_poly : ∀ z k : Y, Δ_[k]^[n + 1] (Δ_[y] f) z = 0 := fun z k ↦
      (hgp.fwdDiff_pred y).fwdDiff_iter_apply_eq_zero z k
    have hdiff : ∀ z : Y, f (z + y) - f z = f y - f 0 := fun z ↦ by
      have hconst := ih hg_cont hg_poly z
      simpa [fwdDiff_apply, zero_add] using hconst
    -- Step 2: Iterate `f (m • y) = f 0 + m * c` and bound on compact `closure (ℤ • y)`.
    set c : ℂ := f y - f 0
    have hstep : ∀ m : ℕ, f ((m : ℤ) • y) = f 0 + (m : ℂ) * c := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.cast_succ, add_zsmul, one_zsmul]
        have hadd : f ((m : ℤ) • y + y) = f ((m : ℤ) • y) + c := by
          rw [add_comm (f ((m : ℤ) • y)) c]
          exact sub_eq_iff_eq_add.mp (hdiff ((m : ℤ) • y))
        rw [hadd, ihm, Nat.cast_succ]
        ring
    let K : Set Y := closure (Set.range (fun m : ℤ ↦ m • y))
    have hK_ne : K.Nonempty := ⟨0, subset_closure ⟨0, zero_zsmul y⟩⟩
    obtain ⟨z₀, _, hz₀_max⟩ := (hcomp y).exists_isMaxOn hK_ne hf.norm.continuousOn
    set M : ℝ := ‖f z₀‖
    have hbound : ∀ m : ℕ, ‖f 0 + (m : ℂ) * c‖ ≤ M := fun m ↦ by
      rw [← hstep m]
      exact hz₀_max (subset_closure ⟨(m : ℤ), rfl⟩)
    have hc0 : c = 0 := by
      by_contra hc
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨m, hm⟩ := exists_nat_gt ((M + ‖f 0‖) / ‖c‖)
      have hm_lt : M + ‖f 0‖ < (m : ℝ) * ‖c‖ := (div_lt_iff₀ hc_pos).mp hm
      have hnorm_eq : (m : ℝ) * ‖c‖ = ‖(m : ℂ) * c‖ := by
        rw [norm_mul, Complex.norm_natCast]
      have htri : ‖(m : ℂ) * c‖ ≤ ‖f 0 + (m : ℂ) * c‖ + ‖f 0‖ := by
        calc ‖(m : ℂ) * c‖
            = ‖(f 0 + (m : ℂ) * c) - f 0‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖f 0 + (m : ℂ) * c‖ + ‖f 0‖ := norm_sub_le _ _
      linarith [hbound m]
    exact sub_eq_zero.mp hc0

/-- Positive witness: every element of `AddCircle (1 : ℝ)` is compact, so any continuous function
`f : AddCircle (1 : ℝ) → ℂ` annihilated by some iterated forward difference `Δ_[h]^[n + 1]` is
constant. -/
theorem eq_const_of_continuous_fwdDiff_iter_eq_zero_unitAddCircle
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Continuous f)
    (hpoly : ∃ n : ℕ, ∀ y h : AddCircle (1 : ℝ), Δ_[h]^[n + 1] f y = 0)
    (y : AddCircle (1 : ℝ)) : f y = f 0 :=
  eq_const_of_continuous_fwdDiff_iter_eq_zero
    (fun h ↦ isCompactElement_of_compactSpace h) hf hpoly y

/-- Negative sharpness witness: on `ℝ`, the continuous inclusion `y ↦ (y : ℂ)` satisfies
`Δ_[h]^[2] f y = 0` for all `y, h : ℝ`, yet is non-constant because `ℝ` has non-compact
elements. -/
theorem exists_continuous_fwdDiff_iter_eq_zero_not_const_real :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ y h : ℝ, Δ_[h]^[2] f y = 0) ∧ ¬ (∀ y : ℝ, f y = f 0) := by
  refine ⟨fun y : ℝ ↦ (y : ℂ), Complex.continuous_ofReal, fun y h ↦ ?_, fun hconst ↦ ?_⟩
  · simp [Function.iterate_succ_apply, fwdDiff_apply]
  · have h1 := hconst 1
    norm_num at h1

/-- Negative compactness witness: `1 : ℝ` is not a compact element of `ℝ`. -/
theorem not_isCompactElement_real_one : ¬ IsCompactElement (1 : ℝ) := by
  rw [isCompactElement_iff]
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hmem : ((m : ℤ) • (1 : ℝ)) ∈ Metric.closedBall (0 : ℝ) R :=
    hR (subset_closure ⟨(m : ℤ), rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right, zsmul_eq_mul, mul_one, Int.cast_natCast,
    Real.norm_natCast] at hmem
  linarith

end TopologicalAddGroup

/-! ### Section 2: Characteristic Functions on Locally Compact Abelian Groups -/

namespace MeasureTheory

/-- The characteristic function (Fourier–Stieltjes transform) of a measure `μ` on an additive
topological abelian group `X`, evaluated at a continuous character
`χ : PontryaginDual (Multiplicative X)`. -/
@[expose]
noncomputable def lcaCharFun {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (χ : PontryaginDual (Multiplicative X)) : ℂ :=
  ∫ x : X, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ

/-- Definitional characterization of `MeasureTheory.lcaCharFun`. -/
theorem lcaCharFun_def {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (χ : PontryaginDual (Multiplicative X)) :
    lcaCharFun μ χ = ∫ x : X, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := rfl

@[grind =]
theorem lcaCharFun_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (χ : PontryaginDual (Multiplicative X)) :
    lcaCharFun μ χ = ∫ x : X, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ := rfl

/-- At the trivial character `1`, the characteristic function of a probability measure equals `1`.
-/
@[simp]
theorem lcaCharFun_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    lcaCharFun μ 1 = 1 := by
  simp [lcaCharFun_def]

/-- Evaluating the characteristic function at the inverse character conjugates the integral. -/
theorem lcaCharFun_neg_eq_conj {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (χ : PontryaginDual (Multiplicative X)) :
    lcaCharFun μ χ⁻¹ = star (lcaCharFun μ χ) := by
  rw [lcaCharFun_def, lcaCharFun_def]
  have hfun : (fun x : X ↦ ((χ⁻¹ (Multiplicative.ofAdd x) : Circle) : ℂ)) =
      fun x : X ↦ starRingEnd ℂ (χ (Multiplicative.ofAdd x) : ℂ) := by
    ext x
    change (((χ (Multiplicative.ofAdd x))⁻¹ : Circle) : ℂ) =
      star (χ (Multiplicative.ofAdd x) : ℂ)
    exact Circle.coe_inv_eq_conj _
  rw [hfun]
  exact integral_conj

/-- Characteristic function of a translated measure `μ.map (· + x₀)`. -/
theorem lcaCharFun_map_add_const {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableAdd₂ X] (μ : Measure X)
    (χ : PontryaginDual (Multiplicative X)) (x₀ : X) :
    lcaCharFun (μ.map (· + x₀)) χ = (χ (Multiplicative.ofAdd x₀) : ℂ) * lcaCharFun μ χ := by
  rw [lcaCharFun_def, lcaCharFun_def]
  let g : X → ℂ := fun x ↦ (χ (Multiplicative.ofAdd x) : ℂ)
  change ∫ x : X, g x ∂(μ.map (· + x₀)) = (χ (Multiplicative.ofAdd x₀) : ℂ) * ∫ x : X, g x ∂μ
  have hshift : ∀ x : X, g (x + x₀) = (χ (Multiplicative.ofAdd x₀) : ℂ) * g x := fun x ↦ by
    simp [g, ofAdd_add, map_mul, Circle.coe_mul, mul_comm]
  by_cases hg : AEStronglyMeasurable g (μ.map (· + x₀))
  · calc ∫ x : X, g x ∂(μ.map (· + x₀))
        = ∫ x : X, g (x + x₀) ∂μ :=
          integral_map (measurable_id.add measurable_const).aemeasurable hg
      _ = ∫ x : X, (χ (Multiplicative.ofAdd x₀) : ℂ) * g x ∂μ := by
          simp_rw [hshift]
      _ = (χ (Multiplicative.ofAdd x₀) : ℂ) * ∫ x : X, g x ∂μ :=
          integral_const_mul _ _
  · have hgμ : ¬ AEStronglyMeasurable g μ := by
      intro hmeas
      apply hg
      have hqmp : QuasiMeasurePreserving (fun y : X ↦ y + (-x₀)) (μ.map (· + x₀)) μ := by
        have hm₁ : Measurable (fun y : X ↦ y + (-x₀)) := measurable_id.add measurable_const
        have hm₂ : Measurable (fun x : X ↦ x + x₀) := measurable_id.add measurable_const
        refine ⟨hm₁.aemeasurable, ?_⟩
        rw [Measure.map_map hm₁ hm₂]
        have hid : ((fun y : X ↦ y + (-x₀)) ∘ (fun x : X ↦ x + x₀)) = id := by
          ext y; simp
        rw [hid, Measure.map_id]
      have hcomp : AEStronglyMeasurable
          (fun y : X ↦ (χ (Multiplicative.ofAdd x₀) : ℂ) * g (y + (-x₀))) (μ.map (· + x₀)) :=
        (hmeas.comp_quasiMeasurePreserving hqmp).const_mul _
      have heq : (fun y : X ↦ (χ (Multiplicative.ofAdd x₀) : ℂ) * g (y + (-x₀))) = g := by
        ext y
        simpa [sub_eq_add_neg] using (hshift (y + (-x₀))).symm
      rwa [heq] at hcomp
    rw [integral_non_aestronglyMeasurable hg, integral_non_aestronglyMeasurable hgμ, mul_zero]

/-- The characteristic function of a probability measure has norm at most `1`. -/
theorem norm_lcaCharFun_le_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative X)) : ‖lcaCharFun μ χ‖ ≤ 1 := by
  rw [lcaCharFun_def]
  calc ‖∫ x : X, (χ (Multiplicative.ofAdd x) : ℂ) ∂μ‖
      ≤ ∫ x : X, ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _ : X, (1 : ℝ) ∂μ := by simp
    _ = 1 := by simp

/-- **Uniqueness of characteristic functions on Polish LCA groups**: two finite Borel measures
on a Polish locally compact Hausdorff abelian group with identical characteristic functions
coincide. -/
theorem ext_of_forall_lcaCharFun_eq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ χ : PontryaginDual (Multiplicative X), lcaCharFun μ χ = lcaCharFun ν χ) :
    μ = ν := by
  -- Step 1: Build the unital *-subalgebra of `C_b(X, ℂ)` spanned by continuous characters.
  let charBCF : PontryaginDual (Multiplicative X) → BoundedContinuousFunction X ℂ := fun χ ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : X ↦ (χ (Multiplicative.ofAdd x) : ℂ))
      (continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd))
      1 (fun x ↦ by simp)
  have hchar_one : charBCF 1 = 1 := by
    ext x
    simp [charBCF]
  have hchar_mul : ∀ χ ψ : PontryaginDual (Multiplicative X),
      charBCF (χ * ψ) = charBCF χ * charBCF ψ := fun χ ψ ↦ by
    ext x
    change ((χ (Multiplicative.ofAdd x) * ψ (Multiplicative.ofAdd x) : Circle) : ℂ) =
      (χ (Multiplicative.ofAdd x) : ℂ) * (ψ (Multiplicative.ofAdd x) : ℂ)
    exact Circle.coe_mul _ _
  have hchar_star : ∀ χ : PontryaginDual (Multiplicative X),
      star (charBCF χ) = charBCF χ⁻¹ := fun χ ↦ by
    ext x
    change star (χ (Multiplicative.ofAdd x) : ℂ) =
      (((χ (Multiplicative.ofAdd x))⁻¹ : Circle) : ℂ)
    exact (Circle.coe_inv_eq_conj _).symm
  let S : Set (BoundedContinuousFunction X ℂ) := Set.range charBCF
  let M : Submodule ℂ (BoundedContinuousFunction X ℂ) := Submodule.span ℂ S
  let A : StarSubalgebra ℂ (BoundedContinuousFunction X ℂ) :=
    { carrier := (M : Set (BoundedContinuousFunction X ℂ))
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change a ∈ M at ha
        change b ∈ M at hb
        induction ha using Submodule.span_induction with
        | mem u hu =>
          induction hb using Submodule.span_induction with
          | mem v hv =>
            obtain ⟨χ, rfl⟩ := hu
            obtain ⟨ψ, rfl⟩ := hv
            exact Submodule.subset_span ⟨χ * ψ, hchar_mul χ ψ⟩
          | zero => simp
          | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
          | smul c x _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact M.add_mem hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact M.smul_mem c hx
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← hchar_one]
        exact M.smul_mem c (Submodule.subset_span ⟨1, rfl⟩)
      star_mem' := fun {a} ha ↦ by
        change a ∈ M at ha
        induction ha using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨χ, rfl⟩ := hu
          rw [hchar_star χ]
          exact Submodule.subset_span ⟨χ⁻¹, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [star_add]; exact M.add_mem hx hy
        | smul c x _ hx => rw [star_smul]; exact M.smul_mem (star c) hx }
  -- Step 2: Verify point separation via Pontryagin-van Kampen character separation.
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    intro x₁ x₂ hne
    have hmul_ne : Multiplicative.ofAdd x₁ ≠ Multiplicative.ofAdd x₂ :=
      fun heq ↦ hne (Multiplicative.ofAdd.injective heq)
    have ht2 : T2Space (Multiplicative X) := ‹T2Space X›
    obtain ⟨χ, hχ⟩ := @PontryaginDual.exists_apply_ne_of_ne (Multiplicative X) _ _ _ _ ht2
      (Multiplicative.ofAdd x₁) (Multiplicative.ofAdd x₂) hmul_ne
    refine ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℂ) (charBCF χ),
      ⟨(BoundedContinuousFunction.toContinuousMapStarₐ ℂ) (charBCF χ),
        StarSubalgebra.mem_map.mpr ⟨charBCF χ, Submodule.subset_span ⟨χ, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    simpa [charBCF] using Subtype.coe_ne_coe.mpr hχ
  -- Step 3: Conclude `μ = ν` by Stone-Weierstrass measure uniqueness on Polish spaces.
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep
  intro g hg
  change g ∈ M at hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨χ, rfl⟩ := hu
    exact h χ
  | zero => simp
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [integral_add (f₁.integrable μ) (f₂.integrable μ),
      integral_add (f₁.integrable ν) (f₂.integrable ν), hf₁, hf₂]
  | smul c f₁ _ hf₁ =>
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      integral_const_mul, hf₁]

/-- **Character-ratio translation theorem on Polish LCA groups**: if two finite Borel measures `μ`
and `ν` on a Polish locally compact Hausdorff abelian group satisfy
`lcaCharFun ν χ = (u χ : ℂ) * lcaCharFun μ χ` for a bidual character
`u : PontryaginDual (PontryaginDual (Multiplicative X))`, then `ν = μ.map (· + x₀)` for some
`x₀ : X`. -/
theorem exists_map_add_eq_of_forall_lcaCharFun_eq_mul {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : PontryaginDual (PontryaginDual (Multiplicative X)))
    (h : ∀ χ : PontryaginDual (Multiplicative X),
      lcaCharFun ν χ = (u χ : ℂ) * lcaCharFun μ χ) :
    ∃ x₀ : X, ν = μ.map (· + x₀) := by
  let : T2Space (Multiplicative X) := ‹T2Space X›
  let x₀ : X := Multiplicative.toAdd ((PontryaginDual.evalEquiv (Multiplicative X)).symm u)
  refine ⟨x₀, ext_of_forall_lcaCharFun_eq fun χ ↦ ?_⟩
  rw [lcaCharFun_map_add_const, h χ]
  have hu : χ (Multiplicative.ofAdd x₀) = u χ :=
    PontryaginDual.apply_evalEquiv_symm u χ
  rw [hu]

end MeasureTheory

/-! ### Section 3: Trigonometric-Series Probability Measures on Compact Abelian Groups -/

namespace MeasureTheory

section CompactFourierMeasures

section BasicDefs

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Real-valued trigonometric series density on a compact abelian group `G` associated to a
coefficient family `α : PontryaginDual (Multiplicative G) → ℝ`. -/
@[expose]
noncomputable def compactFourierDensity (α : PontryaginDual (Multiplicative G) → ℝ)
    (g : G) : ℝ :=
  (∑' h : PontryaginDual (Multiplicative G),
    (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)).re

/-- Definitional characterization of `MeasureTheory.compactFourierDensity`. -/
theorem compactFourierDensity_def (α : PontryaginDual (Multiplicative G) → ℝ) (g : G) :
    compactFourierDensity α g =
      (∑' h : PontryaginDual (Multiplicative G),
        (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)).re := rfl

@[simp, grind =]
theorem compactFourierDensity_apply (α : PontryaginDual (Multiplicative G) → ℝ) (g : G) :
    compactFourierDensity α g =
      (∑' h : PontryaginDual (Multiplicative G),
        (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)).re := rfl

private lemma summable_compactFourierTerm (α : PontryaginDual (Multiplicative G) → ℝ)
    (hsum : Summable (fun h ↦ |α h|)) (g : G) :
    Summable (fun h : PontryaginDual (Multiplicative G) ↦
      (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)) := by
  refine Summable.of_norm_bounded hsum fun h ↦ ?_
  rw [norm_mul, norm_star, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma tsum_ite_ne_one_eq_subtype {α : Type*} [One α] [DecidableEq α] {β : Type*}
    [AddCommMonoid β] [TopologicalSpace β] (f : α → β) :
    (∑' h : α, if h = 1 then 0 else f h) = ∑' h : {h : α // h ≠ 1}, f h.val := by
  rw [← tsum_subtype_eq_of_support_subset (s := {h : α | h ≠ 1})]
  · exact tsum_congr fun h ↦ ite_eq_right h.property
  · intro h hh
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hh
    exact hh.1

private lemma tsum_eq_tsum_support_of_mul_left
    (α : PontryaginDual (Multiplicative G) → ℝ)
    (k : PontryaginDual (Multiplicative G) → ℂ) :
    (∑' h : PontryaginDual (Multiplicative G), (α h : ℂ) * k h) =
      ∑' h : Function.support α, (α h.val : ℂ) * k h.val := by
  refine (tsum_subtype_eq_of_support_subset ?_).symm
  intro h hh
  by_contra hnot
  have hα0 : α h = 0 := Function.notMem_support.mp hnot
  simp [hα0] at hh

private lemma sign_flip_props
    {α β : PontryaginDual (Multiplicative G) → ℝ}
    (hα1 : α 1 = 1) (hαneg : ∀ h, α h⁻¹ = α h)
    (hαsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2)
    (hβ1 : β 1 = 1) (hβflip : ∀ h, h ≠ 1 → β h = -α h) :
    (∀ h, β h⁻¹ = β h) ∧ (Summable (fun h ↦ |β h|) ∧ (∑' h, |β h|) < 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hh : h = 1
    · simp [hh, hβ1]
    · have hinv : h⁻¹ ≠ 1 := fun hi ↦ hh (inv_eq_one.mp hi)
      rw [hβflip h⁻¹ hinv, hβflip h hh, hαneg h]
  · have hβ_abs : (fun h ↦ |β h|) = fun h ↦ |α h| := by
      ext h
      by_cases hh : h = 1
      · simp [hh, hβ1, hα1]
      · rw [hβflip h hh, abs_neg]
    simpa [hβ_abs] using hαsum

/-- When `α` is inversion-invariant (`α h⁻¹ = α h`), the complex trigonometric series
`∑' h, α h * conj (h g)` is real-valued and equals `compactFourierDensity α g`. -/
theorem compactFourierSeries_eq_re (α : PontryaginDual (Multiplicative G) → ℝ)
    (hneg : ∀ h, α h⁻¹ = α h) (g : G) :
    (∑' h : PontryaginDual (Multiplicative G),
        (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)) =
      (compactFourierDensity α g : ℂ) := by
  let f : PontryaginDual (Multiplicative G) → ℂ := fun h ↦
    (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)
  have hconj : starRingEnd ℂ (∑' h, f h) = ∑' h, f h := by
    calc starRingEnd ℂ (∑' h, f h)
        = ∑' h, starRingEnd ℂ (f h) := Complex.conj_tsum f
      _ = ∑' h, f h⁻¹ := by
          refine tsum_congr fun h ↦ ?_
          change starRingEnd ℂ ((α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)) =
            (α h⁻¹ : ℂ) * star (h⁻¹ (Multiplicative.ofAdd g) : ℂ)
          rw [map_mul, Complex.conj_ofReal, hneg h]
          change (α h : ℂ) * starRingEnd ℂ (star (h (Multiplicative.ofAdd g) : ℂ)) =
            (α h : ℂ) * star (((h (Multiplicative.ofAdd g))⁻¹ : Circle) : ℂ)
          rw [Circle.coe_inv_eq_conj, ← RCLike.star_def]
      _ = ∑' h, f h := (Equiv.inv (PontryaginDual (Multiplicative G))).tsum_eq f
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Continuity of the trigonometric-series density `compactFourierDensity α` when
`∑' h, |α h| < ∞`. -/
theorem continuous_compactFourierDensity
    (α : PontryaginDual (Multiplicative G) → ℝ) (hsum : Summable (fun h ↦ |α h|)) :
    Continuous (compactFourierDensity α) := by
  refine Complex.continuous_re.comp (continuous_tsum (u := fun h ↦ |α h|) ?_ hsum ?_)
  · intro h
    exact continuous_const.mul
      (continuous_star.comp (continuous_subtypeVal.comp (h.continuous.comp continuous_ofAdd)))
  · intro h g
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Positivity of `compactFourierDensity α` when `α 1 = 1` and `∑' h, |α h| < 2`. -/
theorem compactFourierDensity_pos (α : PontryaginDual (Multiplicative G) → ℝ)
    (h1 : α 1 = 1) (hsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2) (g : G) :
    0 < compactFourierDensity α g := by
  classical
  let F : PontryaginDual (Multiplicative G) → ℂ := fun h ↦
    (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)
  have hF_sum : Summable F := summable_compactFourierTerm α hsum.1 g
  have hF_split : (∑' h, F h) = F 1 + ∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1},
      F h.val := by
    simpa [F] using (hF_sum.tsum_eq_add_tsum_ite 1).trans
      (congrArg (F 1 + ·) (tsum_ite_ne_one_eq_subtype F))
  have habs_split : (∑' h, |α h|) = |α 1| +
      ∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, |α h.val| :=
    (hsum.1.tsum_eq_add_tsum_ite 1).trans
      (congrArg (|α 1| + ·) (tsum_ite_ne_one_eq_subtype (fun h ↦ |α h|)))
  have hF1 : F 1 = 1 := by simp [F, h1]
  have htail_lt : (∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, |α h.val|) < 1 := by
    have h1abs : |α 1| = 1 := by simp [h1]
    linarith [hsum.2]
  have htail_sum : Summable (fun h : {h : PontryaginDual (Multiplicative G) // h ≠ 1} ↦
      F h.val) :=
    hF_sum.subtype _
  have hnorm_tail : ‖∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, F h.val‖ < 1 := by
    calc ‖∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, F h.val‖
        ≤ ∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, ‖F h.val‖ :=
          norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, |α h.val| := by
          refine tsum_congr fun h ↦ ?_
          simp [F]
      _ < 1 := htail_lt
  have hre_tail : -1 <
      (∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, F h.val).re := by
    have habs : |(∑' h : {h : PontryaginDual (Multiplicative G) // h ≠ 1}, F h.val).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt hnorm_tail
    exact (abs_lt.mp habs).1
  rw [compactFourierDensity_def, hF_split, hF1, Complex.add_re, Complex.one_re]
  linarith

end BasicDefs

section HaarAdd

variable (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G]

/-- Normalized additive Haar probability measure on a compact additive topological group `G`,
defined as the pushforward of `TauCeti.haarProb (Multiplicative G)` along `Multiplicative.toAdd`. -/
@[expose]
noncomputable def haarAddProb : Measure G :=
  let m : MeasurableSpace (Multiplicative G) := borel (Multiplicative G)
  let b : BorelSpace (Multiplicative G) := ⟨rfl⟩
  (@TauCeti.haarProb (Multiplicative G) _ _ _ _ m b).map Multiplicative.toAdd

/-- Definitional characterization of `MeasureTheory.haarAddProb`. -/
theorem haarAddProb_def :
    haarAddProb G =
      let m : MeasurableSpace (Multiplicative G) := borel (Multiplicative G)
      let b : BorelSpace (Multiplicative G) := ⟨rfl⟩
      (@TauCeti.haarProb (Multiplicative G) _ _ _ _ m b).map Multiplicative.toAdd := rfl

variable {G}

/-- Probability measure on a compact abelian group `G` with trigonometric-series density
`compactFourierDensity α` with respect to `haarAddProb G`. -/
@[expose]
noncomputable def compactFourierProbMeasure
    (α : PontryaginDual (Multiplicative G) → ℝ) : Measure G :=
  (haarAddProb G).withDensity (fun g ↦ ENNReal.ofReal (compactFourierDensity α g))

/-- Definitional characterization of `MeasureTheory.compactFourierProbMeasure`. -/
theorem compactFourierProbMeasure_def
    (α : PontryaginDual (Multiplicative G) → ℝ) :
    compactFourierProbMeasure α =
      (haarAddProb G).withDensity (fun g ↦ ENNReal.ofReal (compactFourierDensity α g)) := rfl

end HaarAdd

section CompactFourierTheory

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [AddCommGroup G] [IsTopologicalAddGroup G] [CompactSpace G] in
private lemma measurable_toAdd_borel :
    @Measurable (Multiplicative G) G (borel (Multiplicative G)) _ Multiplicative.toAdd := by
  let m : MeasurableSpace (Multiplicative G) := borel (Multiplicative G)
  let o : OpensMeasurableSpace (Multiplicative G) := @BorelSpace.opensMeasurable _ _ m ⟨rfl⟩
  exact @Continuous.measurable (Multiplicative G) G _ m o _ _ _ Multiplicative.toAdd
    continuous_toAdd

instance isProbabilityMeasure_haarAddProb : IsProbabilityMeasure (haarAddProb G) := by
  let m : MeasurableSpace (Multiplicative G) := borel (Multiplicative G)
  let b : BorelSpace (Multiplicative G) := ⟨rfl⟩
  refine ⟨?_⟩
  rw [haarAddProb_def, @Measure.map_apply (Multiplicative G) G m _
    (@TauCeti.haarProb (Multiplicative G) _ _ _ _ m b) Multiplicative.toAdd
    measurable_toAdd_borel Set.univ MeasurableSet.univ, Set.preimage_univ]
  exact @measure_univ (Multiplicative G) m
    (@TauCeti.haarProb (Multiplicative G) _ _ _ _ m b)
    (@TauCeti.isProbabilityMeasure_haarProb (Multiplicative G) _ _ _ _ m b)

/-- Orthogonality of continuous characters with respect to `MeasureTheory.haarAddProb G`. -/
theorem integral_haarAddProb_char_eq_ite (χ : PontryaginDual (Multiplicative G))
    [Decidable (χ = 1)] :
    ∫ g : G, (χ (Multiplicative.ofAdd g) : ℂ) ∂haarAddProb G = if χ = 1 then 1 else 0 := by
  let m : MeasurableSpace (Multiplicative G) := borel (Multiplicative G)
  let b : BorelSpace (Multiplicative G) := ⟨rfl⟩
  have hae : AEStronglyMeasurable (fun g : G ↦ (χ (Multiplicative.ofAdd g) : ℂ))
      (haarAddProb G) :=
    (continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
  have hint_map :
      (∫ g : G, (χ (Multiplicative.ofAdd g) : ℂ) ∂haarAddProb G) =
        ∫ x : Multiplicative G, (χ x : ℂ) ∂(@TauCeti.haarProb (Multiplicative G) _ _ _ _ m b) :=
    integral_map (μ := @TauCeti.haarProb (Multiplicative G) _ _ _ _ m b)
      measurable_toAdd_borel.aemeasurable hae
  exact hint_map.trans (@PontryaginDual.integral_eq_ite (Multiplicative G) _ _ _ _ m b χ _)

@[simp]
theorem lcaCharFun_haarAddProb (χ : PontryaginDual (Multiplicative G)) [Decidable (χ = 1)] :
    lcaCharFun (haarAddProb G) χ = if χ = 1 then 1 else 0 :=
  integral_haarAddProb_char_eq_ite χ

private lemma tsum_lintegral_compactFourier_ne_top
    (α : PontryaginDual (Multiplicative G) → ℝ)
    (hsum : Summable (fun h ↦ |α h|)) (ψ : G → ℂ) (hψ : ∀ g : G, ‖ψ g‖ = 1) :
    (∑' h : Function.support α,
      ∫⁻ g : G, ‖(α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) * ψ g‖₊
        ∂haarAddProb G) ≠ ⊤ := by
  have hterm_eq : ∀ h : Function.support α,
      (∫⁻ g : G, ‖(α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) * ψ g‖₊
        ∂haarAddProb G) = ENNReal.ofReal |α h.val| := fun h ↦ by
    have hnn : ∀ g : G,
        ‖(α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) * ψ g‖₊ =
          Real.toNNReal |α h.val| := fun g ↦ by
      ext
      simp [hψ g]
    simp_rw [hnn, lintegral_const, measure_univ, mul_one, ENNReal.ofReal]
  simp_rw [hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ : Function.support α ↦ abs_nonneg _)
    (hsum.subtype _)]
  exact ENNReal.ofReal_ne_top

/-- `compactFourierProbMeasure α` is a probability measure whenever `α 1 = 1`, `α h⁻¹ = α h`,
and `∑' h, |α h| < 2`. -/
theorem isProbabilityMeasure_compactFourierProbMeasure
    (α : PontryaginDual (Multiplicative G) → ℝ) (h1 : α 1 = 1)
    (hneg : ∀ h, α h⁻¹ = α h)
    (hsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2) :
    IsProbabilityMeasure (compactFourierProbMeasure α) := by
  classical
  have hcont : Continuous (compactFourierDensity α) :=
    continuous_compactFourierDensity α hsum.1
  have hint_real : Integrable (compactFourierDensity α) (haarAddProb G) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsupp_count : (Function.support α).Countable := hsum.1.of_abs.countable_support
  have : Countable (Function.support α) := hsupp_count.to_subtype
  have hint_one_c : (∫ g : G, (compactFourierDensity α g : ℂ) ∂haarAddProb G) = 1 := by
    have hseries : ∀ g : G, (compactFourierDensity α g : ℂ) =
        ∑' h : Function.support α,
          (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) := fun g ↦ by
      rw [← compactFourierSeries_eq_re α hneg g]
      exact tsum_eq_tsum_support_of_mul_left α (fun h ↦ star (h (Multiplicative.ofAdd g) : ℂ))
    simp_rw [hseries]
    have hmeas_term : ∀ h : Function.support α, AEStronglyMeasurable
        (fun g : G ↦ (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ))
        (haarAddProb G) := fun h ↦
      (continuous_const.mul (continuous_star.comp
        (continuous_subtypeVal.comp (h.val.continuous.comp continuous_ofAdd)))).aestronglyMeasurable
    have hlint_ne_top : (∑' h : Function.support α,
        ∫⁻ g : G, ‖(α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ)‖₊
          ∂haarAddProb G) ≠ ⊤ := by
      simpa using tsum_lintegral_compactFourier_ne_top α hsum.1 (fun _ ↦ (1 : ℂ))
        (fun _ ↦ norm_one)
    rw [integral_tsum hmeas_term hlint_ne_top]
    have hterm_int : ∀ h : Function.support α,
        (∫ g : G, (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) ∂haarAddProb G) =
          if h.val = 1 then 1 else 0 := fun h ↦ by
      rw [integral_const_mul]
      have hconj : (fun g : G ↦ star (h.val (Multiplicative.ofAdd g) : ℂ)) =
          fun g : G ↦ ((h.val⁻¹ (Multiplicative.ofAdd g) : Circle) : ℂ) := by
        ext g
        exact (Circle.coe_inv_eq_conj _).symm
      rw [hconj, integral_haarAddProb_char_eq_ite h.val⁻¹]
      by_cases hh1 : h.val = 1
      · simp [hh1, h1]
      · have hinv_ne : h.val⁻¹ ≠ 1 := fun hinv ↦ hh1 (inv_eq_one.mp hinv)
        simp [hh1, hinv_ne]
    simp_rw [hterm_int]
    have h1_mem : (1 : PontryaginDual (Multiplicative G)) ∈ Function.support α := by
      simp [h1]
    rw [tsum_eq_single ⟨1, h1_mem⟩]
    · simp
    · intro h hne
      have hne1 : h.val ≠ 1 := fun heq ↦ hne (Subtype.ext heq)
      simp [hne1]
  have h_eq : (∫ g : G, (compactFourierDensity α g : ℂ) ∂haarAddProb G) =
      ((∫ g : G, compactFourierDensity α g ∂haarAddProb G : ℝ) : ℂ) :=
    integral_ofReal
  have hint_one : ∫ g : G, compactFourierDensity α g ∂haarAddProb G = 1 :=
    Complex.ofReal_injective ((h_eq.symm.trans hint_one_c).trans Complex.ofReal_one.symm)
  refine ⟨?_⟩
  rw [compactFourierProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_real
      (Eventually.of_forall fun g ↦ (compactFourierDensity_pos α h1 hsum g).le),
    hint_one, ENNReal.ofReal_one]

/-- The characteristic function of `compactFourierProbMeasure α` equals `α`. -/
theorem lcaCharFun_compactFourierProbMeasure
    (α : PontryaginDual (Multiplicative G) → ℝ) (h1 : α 1 = 1)
    (hneg : ∀ h, α h⁻¹ = α h)
    (hsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2)
    (h₀ : PontryaginDual (Multiplicative G)) :
    lcaCharFun (compactFourierProbMeasure α) h₀ = (α h₀ : ℂ) := by
  classical
  have hcont : Continuous (compactFourierDensity α) :=
    continuous_compactFourierDensity α hsum.1
  have hmeas_w : Measurable (fun g : G ↦ ENNReal.ofReal (compactFourierDensity α g)) :=
    ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hlt : ∀ᵐ g ∂haarAddProb G, ENNReal.ofReal (compactFourierDensity α g) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hwd :
      (∫ g : G, (h₀ (Multiplicative.ofAdd g) : ℂ) ∂
        (haarAddProb G).withDensity (fun g ↦ ENNReal.ofReal (compactFourierDensity α g))) =
        ∫ g : G, (ENNReal.ofReal (compactFourierDensity α g)).toReal •
          (h₀ (Multiplicative.ofAdd g) : ℂ) ∂haarAddProb G :=
    integral_withDensity_eq_integral_toReal_smul hmeas_w hlt
      (fun g : G ↦ (h₀ (Multiplicative.ofAdd g) : ℂ))
  rw [lcaCharFun_def, compactFourierProbMeasure_def, hwd]
  have htoReal : ∀ g : G,
      (ENNReal.ofReal (compactFourierDensity α g)).toReal •
        (h₀ (Multiplicative.ofAdd g) : ℂ) =
      (compactFourierDensity α g : ℂ) * (h₀ (Multiplicative.ofAdd g) : ℂ) := fun g ↦ by
    rw [ENNReal.toReal_ofReal (compactFourierDensity_pos α h1 hsum g).le, Complex.real_smul]
  simp_rw [htoReal]
  have hsupp_count : (Function.support α).Countable := hsum.1.of_abs.countable_support
  have : Countable (Function.support α) := hsupp_count.to_subtype
  have hseries : ∀ g : G,
      (compactFourierDensity α g : ℂ) * (h₀ (Multiplicative.ofAdd g) : ℂ) =
        ∑' h : Function.support α,
          (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) *
            (h₀ (Multiplicative.ofAdd g) : ℂ) := fun g ↦ by
    calc (compactFourierDensity α g : ℂ) * (h₀ (Multiplicative.ofAdd g) : ℂ)
        = (∑' h : PontryaginDual (Multiplicative G),
            (α h : ℂ) * star (h (Multiplicative.ofAdd g) : ℂ)) *
            (h₀ (Multiplicative.ofAdd g) : ℂ) := by
          rw [← compactFourierSeries_eq_re α hneg g]
      _ = (∑' h : Function.support α,
            (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ)) *
            (h₀ (Multiplicative.ofAdd g) : ℂ) := by
          rw [tsum_eq_tsum_support_of_mul_left α
            (fun h ↦ star (h (Multiplicative.ofAdd g) : ℂ))]
      _ = ∑' h : Function.support α,
            (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) *
              (h₀ (Multiplicative.ofAdd g) : ℂ) :=
          (((summable_compactFourierTerm α hsum.1 g).subtype _).tsum_mul_right _).symm
  simp_rw [hseries]
  have hmeas_term : ∀ h : Function.support α, AEStronglyMeasurable
      (fun g : G ↦ (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) *
        (h₀ (Multiplicative.ofAdd g) : ℂ)) (haarAddProb G) := fun h ↦
    ((continuous_const.mul (continuous_star.comp
      (continuous_subtypeVal.comp (h.val.continuous.comp continuous_ofAdd)))).mul
      (continuous_subtypeVal.comp (h₀.continuous.comp continuous_ofAdd))).aestronglyMeasurable
  have hlint_ne_top : (∑' h : Function.support α,
      ∫⁻ g : G, ‖(α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) *
        (h₀ (Multiplicative.ofAdd g) : ℂ)‖₊ ∂haarAddProb G) ≠ ⊤ :=
    tsum_lintegral_compactFourier_ne_top α hsum.1
      (fun g ↦ (h₀ (Multiplicative.ofAdd g) : ℂ)) (fun _ ↦ Circle.norm_coe _)
  rw [integral_tsum hmeas_term hlint_ne_top]
  have hterm_int : ∀ h : Function.support α,
      (∫ g : G, (α h.val : ℂ) * star (h.val (Multiplicative.ofAdd g) : ℂ) *
        (h₀ (Multiplicative.ofAdd g) : ℂ) ∂haarAddProb G) =
        if h.val = h₀ then (α h.val : ℂ) else 0 := fun h ↦ by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hprod : (fun g : G ↦ star (h.val (Multiplicative.ofAdd g) : ℂ) *
        (h₀ (Multiplicative.ofAdd g) : ℂ)) =
        fun g : G ↦ (((h.val⁻¹ * h₀) (Multiplicative.ofAdd g) : Circle) : ℂ) := by
      ext g
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
        Circle.coe_inv_eq_conj]
      rfl
    rw [hprod, integral_haarAddProb_char_eq_ite (h.val⁻¹ * h₀)]
    by_cases hh0 : h.val = h₀
    · simp [hh0]
    · have hne1 : h.val⁻¹ * h₀ ≠ 1 := fun heq ↦ hh0 (inv_mul_eq_one.mp heq)
      simp [hh0, hne1]
  simp_rw [hterm_int]
  by_cases hh₀_mem : h₀ ∈ Function.support α
  · rw [tsum_eq_single ⟨h₀, hh₀_mem⟩]
    · simp
    · intro h hne
      have hne0 : h.val ≠ h₀ := fun heq ↦ hne (Subtype.ext heq)
      simp [hne0]
  · have hα0 : α h₀ = 0 := by simpa [Function.mem_support] using hh₀_mem
    have hzero : ∀ h : Function.support α, (if h.val = h₀ then (α h.val : ℂ) else 0) = 0 :=
      fun h ↦ ite_eq_right fun (heq : h.val = h₀) ↦ hh₀_mem (heq ▸ h.property)
    simp_rw [hzero, tsum_zero, hα0, Complex.ofReal_zero]

/-- **Sign-flip non-translation theorem**: if `α` has nowhere-vanishing coefficients, `β` flips the
signs of all nontrivial characters (`β 1 = 1` and `β h = -α h` for `h ≠ 1`), and there exists a
character `h₀` of order greater than `2` (`h₀ ≠ 1` and `h₀ ^ 2 ≠ 1`), then
`compactFourierProbMeasure β` is not a translate of `compactFourierProbMeasure α`. -/
theorem not_exists_map_add_eq_of_sign_flip
    (α β : PontryaginDual (Multiplicative G) → ℝ)
    (hα_ne : ∀ h, α h ≠ 0)
    (hα1 : α 1 = 1) (hαneg : ∀ h, α h⁻¹ = α h)
    (hαsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2)
    (hβ1 : β 1 = 1) (hβflip : ∀ h, h ≠ 1 → β h = -α h)
    (hord : ∃ h₀ : PontryaginDual (Multiplicative G), h₀ ≠ 1 ∧ h₀ ^ 2 ≠ 1) :
    ¬ ∃ g₀ : G, compactFourierProbMeasure β = (compactFourierProbMeasure α).map (· + g₀) := by
  rintro ⟨g₀, hg₀⟩
  obtain ⟨hβneg, hβsum⟩ := sign_flip_props hα1 hαneg hαsum hβ1 hβflip
  obtain ⟨h₀, hh₀_ne1, hh₀_sq⟩ := hord
  have hchar_eq : ∀ h : PontryaginDual (Multiplicative G),
      (β h : ℂ) = (h (Multiplicative.ofAdd g₀) : ℂ) * (α h : ℂ) := fun h ↦ by
    have hmeas : Measurable (fun g : G ↦ g + g₀) :=
      (continuous_id.add continuous_const).measurable
    have hae : AEStronglyMeasurable (fun g : G ↦ (h (Multiplicative.ofAdd g) : ℂ))
        ((compactFourierProbMeasure α).map (· + g₀)) :=
      (continuous_subtypeVal.comp (h.continuous.comp continuous_ofAdd)).aestronglyMeasurable
    have hshift : ∀ g : G, (h (Multiplicative.ofAdd (g + g₀)) : ℂ) =
        (h (Multiplicative.ofAdd g₀) : ℂ) * (h (Multiplicative.ofAdd g) : ℂ) := fun g ↦ by
      simp [ofAdd_add, map_mul, Circle.coe_mul, mul_comm]
    calc (β h : ℂ)
        = lcaCharFun (compactFourierProbMeasure β) h :=
          (lcaCharFun_compactFourierProbMeasure β hβ1 hβneg hβsum h).symm
      _ = lcaCharFun ((compactFourierProbMeasure α).map (· + g₀)) h := by rw [hg₀]
      _ = ∫ g : G, (h (Multiplicative.ofAdd (g + g₀)) : ℂ) ∂compactFourierProbMeasure α :=
          integral_map hmeas.aemeasurable hae
      _ = ∫ g : G, (h (Multiplicative.ofAdd g₀) : ℂ) * (h (Multiplicative.ofAdd g) : ℂ)
            ∂compactFourierProbMeasure α := by simp_rw [hshift]
      _ = (h (Multiplicative.ofAdd g₀) : ℂ) * lcaCharFun (compactFourierProbMeasure α) h :=
          integral_const_mul _ _
      _ = (h (Multiplicative.ofAdd g₀) : ℂ) * (α h : ℂ) := by
          rw [lcaCharFun_compactFourierProbMeasure α hα1 hαneg hαsum h]
  have hval₁ : (h₀ (Multiplicative.ofAdd g₀) : ℂ) = -1 := by
    have h1 := hchar_eq h₀
    rw [hβflip h₀ hh₀_ne1, Complex.ofReal_neg] at h1
    have hne : (α h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_ne h₀)
    exact mul_right_cancel₀ hne (by simpa [neg_one_mul] using h1.symm)
  have hval₂ : ((h₀ ^ 2) (Multiplicative.ofAdd g₀) : ℂ) = -1 := by
    have h2 := hchar_eq (h₀ ^ 2)
    rw [hβflip (h₀ ^ 2) hh₀_sq, Complex.ofReal_neg] at h2
    have hne : (α (h₀ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα_ne (h₀ ^ 2))
    exact mul_right_cancel₀ hne (by simpa [neg_one_mul] using h2.symm)
  have hpow : ((h₀ ^ 2) (Multiplicative.ofAdd g₀) : ℂ) =
      (h₀ (Multiplicative.ofAdd g₀) : ℂ) ^ 2 := by
    rw [PontryaginDual.pow_apply, Circle.coe_pow]
  rw [hpow, hval₁] at hval₂
  norm_num at hval₂

end CompactFourierTheory

private noncomputable def unitAddCircleDualEquiv :
    PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) ≃* Multiplicative ℤ :=
  let eCircle : Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* Circle :=
    { toFun := fun x ↦ AddCircle.toCircle (Multiplicative.toAdd x)
      invFun := fun z ↦ Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm z)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        apply AddCircle.injective_toCircle one_ne_zero
        dsimp only
        rw [toAdd_ofAdd, ← AddCircle.homeomorphCircle_apply one_ne_zero,
          Homeomorph.apply_symm_apply]
      right_inv := fun z ↦ by
        dsimp only
        rw [toAdd_ofAdd, ← AddCircle.homeomorphCircle_apply one_ne_zero,
          Homeomorph.apply_symm_apply]
      map_mul' := fun x y ↦ by
        simp [AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp continuous_toAdd
      continuous_invFun :=
        continuous_ofAdd.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous }
  let φ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) →* PontryaginDual Circle :=
    { toFun := fun χ ↦
        { toFun := fun z ↦ χ (eCircle.symm z)
          map_one' := by simp
          map_mul' := fun z₁ z₂ ↦ by simp
          continuous_toFun := χ.continuous.comp eCircle.symm.continuous }
      map_one' := by ext; rfl
      map_mul' := fun χ₁ χ₂ ↦ by ext; rfl }
  let ψ : PontryaginDual Circle →* PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
    { toFun := fun η ↦
        { toFun := fun x ↦ η (eCircle x)
          map_one' := by simp
          map_mul' := fun x₁ x₂ ↦ by simp
          continuous_toFun := η.continuous.comp eCircle.continuous }
      map_one' := by ext; rfl
      map_mul' := fun η₁ η₂ ↦ by ext; rfl }
  (MulEquiv.mk ⟨φ, ψ,
      fun χ ↦ by
        ext x
        change ((χ (eCircle.symm (eCircle x)) : Circle) : ℂ) = (χ x : ℂ)
        rw [eCircle.symm_apply_apply],
      fun η ↦ by
        ext z
        change ((η (eCircle (eCircle.symm z)) : Circle) : ℂ) = (η z : ℂ)
        rw [eCircle.apply_symm_apply]⟩
    φ.map_mul').trans PontryaginDual.zpowEquiv.symm.toMulEquiv

/-- Positive witness on `AddCircle (1 : ℝ)`: geometric-decay character coefficients
`α(χ_n) = 4^{-|n|}` and their sign-flipped counterparts `β(χ_0) = 1`, `β(χ_n) = -4^{-|n|}`
(`n ≠ 0`) satisfy all hypotheses of `not_exists_map_add_eq_of_sign_flip`, yielding two explicit
probability measures on `AddCircle (1 : ℝ)` that are not translates of each other. -/
theorem exists_compactFourierProbMeasure_sign_flip_not_map_add_unitAddCircle :
    ∃ α β : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) → ℝ,
      (∀ h, α h ≠ 0) ∧ α 1 = 1 ∧ (∀ h, α h⁻¹ = α h) ∧
      (Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2) ∧
      β 1 = 1 ∧ (∀ h, h ≠ 1 → β h = -α h) ∧ (∀ h, β h⁻¹ = β h) ∧
      (Summable (fun h ↦ |β h|) ∧ (∑' h, |β h|) < 2) ∧
      ¬ ∃ g₀ : AddCircle (1 : ℝ),
        compactFourierProbMeasure β = (compactFourierProbMeasure α).map (· + g₀) := by
  classical
  let equivZ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) ≃ ℤ :=
    unitAddCircleDualEquiv.toEquiv.trans Multiplicative.toAdd
  let α : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) → ℝ := fun h ↦
    (1 / 4 : ℝ) ^ (equivZ h).natAbs
  let β : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) → ℝ := fun h ↦
    if h = 1 then 1 else -α h
  have hα_pos : ∀ h, 0 < α h := fun h ↦ by positivity
  have hα_ne : ∀ h, α h ≠ 0 := fun h ↦ (hα_pos h).ne'
  have h1Z : equivZ 1 = 0 := by
    dsimp [equivZ]
    rw [map_one, toAdd_one]
  have hinvZ : ∀ h, equivZ h⁻¹ = -equivZ h := fun h ↦ by
    dsimp [equivZ]
    rw [map_inv, toAdd_inv]
  have hα1 : α 1 = 1 := by simp [α, h1Z]
  have hαneg : ∀ h, α h⁻¹ = α h := fun h ↦ by
    simp [α, hinvZ, Int.natAbs_neg]
  have hnat_succ : ∀ n : ℕ, (-(n + 1 : ℤ)).natAbs = n + 1 := fun n ↦ by
    have hcast : ((n : ℤ) + 1).natAbs = n + 1 := by
      exact_mod_cast Int.natAbs_natCast (n + 1)
    rw [Int.natAbs_neg, hcast]
  have hsum_nat : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hneg_pow : (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (-(n + 1 : ℤ)).natAbs) =
      fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    ext n
    rw [hnat_succ n, pow_succ']
  have hsum_neg : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (-(n + 1 : ℤ)).natAbs) := by
    rw [hneg_pow]
    exact hsum_nat.mul_left _
  have hsum_int : Summable (fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs) :=
    Summable.of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs)
      (by simpa using hsum_nat) hsum_neg
  have htsum_int : (∑' n : ℤ, (1 / 4 : ℝ) ^ n.natAbs) = 5 / 3 := by
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs)
      (by simpa using hsum_nat) hsum_neg]
    have h1_val : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n : ℤ).natAbs) = 4 / 3 := by
      simp only [Int.natAbs_natCast]
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    have h2_val : (∑' n : ℕ, (1 / 4 : ℝ) ^ (-(n + 1 : ℤ)).natAbs) = 1 / 3 := by
      rw [hneg_pow, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    rw [h1_val, h2_val]
    norm_num
  have hα_abs : (fun h ↦ |α h|) = (fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs) ∘ equivZ := by
    ext h
    exact abs_of_pos (hα_pos h)
  have hαsum : Summable (fun h ↦ |α h|) ∧ (∑' h, |α h|) < 2 := by
    refine ⟨?_, ?_⟩
    · rw [hα_abs]
      exact hsum_int.comp_injective equivZ.injective
    · rw [hα_abs]
      dsimp only [Function.comp_def]
      rw [equivZ.tsum_eq (fun n : ℤ ↦ (1 / 4 : ℝ) ^ n.natAbs), htsum_int]
      norm_num
  have hβ1 : β 1 = 1 := by simp [β]
  have hβflip : ∀ h, h ≠ 1 → β h = -α h := fun h hh ↦ ite_eq_right hh
  obtain ⟨hβneg, hβsum⟩ := sign_flip_props hα1 hαneg hαsum hβ1 hβflip
  have hord : ∃ h₀ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))),
      h₀ ≠ 1 ∧ h₀ ^ 2 ≠ 1 := by
    refine ⟨equivZ.symm 1, ?_, ?_⟩
    · intro heq
      have h10 := congrArg equivZ heq
      rw [equivZ.apply_symm_apply, h1Z] at h10
      norm_num at h10
    · intro heq
      have h20 : equivZ ((equivZ.symm 1) ^ 2) = equivZ 1 := congrArg equivZ heq
      have hsq : equivZ ((equivZ.symm 1) ^ 2) = 2 := by
        dsimp [equivZ]
        rw [map_pow, unitAddCircleDualEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd]
        norm_num
      rw [hsq, h1Z] at h20
      norm_num at h20
  exact ⟨α, β, hα_ne, hα1, hαneg, hαsum, hβ1, hβflip, hβneg, hβsum,
    not_exists_map_add_eq_of_sign_flip α β hα_ne hα1 hαneg hαsum hβ1 hβflip hord⟩

end CompactFourierMeasures

end MeasureTheory

end
