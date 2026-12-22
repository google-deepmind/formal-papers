/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Binary and Fibered Tensor Product Young Measures

This module develops binary and space-time fibered tensor products of parameterized probability
Young measures, their weak-* `C₀(E, ℝ)` measurability characterization, exchange symmetry and
marginal consistency, topological support factorization, spatial tensorized Young-measure
generation via `C₀(E, ℝ) ⊗ C₀(E, ℝ)` Stone–Weierstrass approximation, and separating witnesses.

## Main declarations

- `MeasureTheory.binaryTensorMeasure`, `MeasureTheory.fiberBinaryTensorMeasure`,
  `MeasureTheory.IsYoungMeasure.comp_measurable`,
  `MeasureTheory.IsYoungMeasure.binaryTensorMeasure`,
  `MeasureTheory.IsYoungMeasure.fiberBinaryTensorMeasure`,
  `MeasureTheory.binaryTensorMeasure_dirac`, `MeasureTheory.fiberBinaryTensorMeasure_dirac`
- `MeasureTheory.isYoungMeasure_iff_measurable_youngPairing_zeroAtInfty`
- `MeasureTheory.youngPairing_binaryTensorMeasure_swap`,
  `MeasureTheory.youngPairing_fiberBinaryTensorMeasure_swap`,
  `MeasureTheory.youngPairing_binaryTensorMeasure_fst`,
  `MeasureTheory.youngPairing_binaryTensorMeasure_snd`,
  `MeasureTheory.youngPairing_fiberBinaryTensorMeasure_fst`,
  `MeasureTheory.youngPairing_fiberBinaryTensorMeasure_snd`,
  `MeasureTheory.youngPairing_binaryTensorMeasure_mul`,
  `MeasureTheory.IsYoungMeasure.eq_of_binaryTensorMeasure_eq`
- `MeasureTheory.binaryTensorMeasure_compl_prod_eq_zero`,
  `MeasureTheory.fiberBinaryTensorMeasure_compl_prod_eq_zero`,
  `MeasureTheory.support_binaryTensorMeasure`, `MeasureTheory.support_binaryTensorMeasure_subset`,
  `MeasureTheory.support_fiberBinaryTensorMeasure_subset`
- `MeasureTheory.tendsto_integral_binaryTensorMeasure_mul`,
  `MeasureTheory.tendsto_integral_binaryTensorMeasure_zeroAtInfty`
- `MeasureTheory.symTwoPointMeasure_prod_symTwoPointMeasure`,
  `MeasureTheory.youngPairing_binaryTensorMeasure_symTwoPointMeasure_sub_sq`,
  `MeasureTheory.diagSymTwoPointMeasure`,
  `MeasureTheory.youngPairing_diagSymTwoPointMeasure_sub_sq`,
  `MeasureTheory.diagSymTwoPointMeasure_ne_prod_symTwoPointMeasure`

## References

* Abhishek Chaudhary, Ujjwal Koley, Emil Wiedemann, *Dissipative measure-valued solutions and
  weak-strong uniqueness for the Euler alignment system*, arXiv:2412.09590 (2024) (source
  licensed under CC0 1.0).
-/

open Filter Function Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Binary and Fibered Tensor Product Measure Families and Young-Measure Closure -/

public section

/-- The **binary tensor product measure family** associated to `ν : α → Measure E`, sending each
pair `p = (x, y) : α × α` to the product measure `(ν p.1).prod (ν p.2)` on `E × E`. -/
@[expose] noncomputable def binaryTensorMeasure {α E : Type*} [MeasurableSpace E]
    (ν : α → Measure E) (p : α × α) : Measure (E × E) :=
  (ν p.1).prod (ν p.2)

/-- Definitional formula for `binaryTensorMeasure`. -/
theorem binaryTensorMeasure_def {α E : Type*} [MeasurableSpace E]
    (ν : α → Measure E) : binaryTensorMeasure ν = fun p ↦ (ν p.1).prod (ν p.2) := rfl

@[simp, grind =]
theorem binaryTensorMeasure_apply {α E : Type*} [MeasurableSpace E]
    (ν : α → Measure E) (p : α × α) :
    binaryTensorMeasure ν p = (ν p.1).prod (ν p.2) := rfl

/-- The **fibered binary tensor product measure family** associated to `ν : β × α → Measure E`,
sending `q = (t, x, y) : β × α × α` to `(ν (q.1, q.2.1)).prod (ν (q.1, q.2.2))` on `E × E`. -/
@[expose] noncomputable def fiberBinaryTensorMeasure {β α E : Type*}
    [MeasurableSpace E] (ν : β × α → Measure E)
    (q : β × α × α) : Measure (E × E) :=
  (ν (q.1, q.2.1)).prod (ν (q.1, q.2.2))

/-- Definitional formula for `fiberBinaryTensorMeasure`. -/
theorem fiberBinaryTensorMeasure_def {β α E : Type*}
    [MeasurableSpace E] (ν : β × α → Measure E) :
    fiberBinaryTensorMeasure ν = fun q ↦ (ν (q.1, q.2.1)).prod (ν (q.1, q.2.2)) := rfl

@[simp, grind =]
theorem fiberBinaryTensorMeasure_apply {β α E : Type*}
    [MeasurableSpace E] (ν : β × α → Measure E) (q : β × α × α) :
    fiberBinaryTensorMeasure ν q = (ν (q.1, q.2.1)).prod (ν (q.1, q.2.2)) := rfl

/-- `fiberBinaryTensorMeasure ν` factors through `binaryTensorMeasure ν` along the diagonal-fiber
coupling `q ↦ ((q.1, q.2.1), (q.1, q.2.2))`. -/
theorem fiberBinaryTensorMeasure_eq_binaryTensorMeasure {β α E : Type*}
    [MeasurableSpace E] (ν : β × α → Measure E) (q : β × α × α) :
    fiberBinaryTensorMeasure ν q = binaryTensorMeasure ν ((q.1, q.2.1), (q.1, q.2.2)) := rfl

/-- Precomposing a Young measure `ν : α → Measure E` with a measurable map `g : α' → α` yields a
Young measure on `α'`. -/
theorem IsYoungMeasure.comp_measurable {α' α E : Type*} [MeasurableSpace α'] [MeasurableSpace α]
    [MeasurableSpace E] {ν : α → Measure E} (hν : IsYoungMeasure ν) {g : α' → α}
    (hg : Measurable g) : IsYoungMeasure (fun x' ↦ ν (g x')) :=
  ⟨fun x' ↦ hν.isProbabilityMeasure (g x'), fun _ hs ↦ (hν.measurable_apply hs).comp hg⟩

/-- If `ν : α → Measure E` is a Young measure, then `binaryTensorMeasure ν` is a Young measure on
`α × α` with target `E × E`. -/
theorem IsYoungMeasure.binaryTensorMeasure {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    IsYoungMeasure (MeasureTheory.binaryTensorMeasure ν) := by
  have hprob : ∀ p : α × α, IsProbabilityMeasure (MeasureTheory.binaryTensorMeasure ν p) :=
    fun p ↦ by
      have := hν.isProbabilityMeasure p.1; have := hν.isProbabilityMeasure p.2
      rw [binaryTensorMeasure_apply]; infer_instance
  refine ⟨hprob, fun s hs ↦ MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable (fun p : α × α ↦ MeasureTheory.binaryTensorMeasure ν p t))
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ s hs⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hrect : (fun p : α × α ↦ MeasureTheory.binaryTensorMeasure ν p (A ×ˢ B)) =
        fun p : α × α ↦ ν p.1 A * ν p.2 B := by
      ext p; have := hν.isProbabilityMeasure p.2; simp [Measure.prod_prod]
    rw [hrect]
    exact ((hν.measurable_apply hA).comp measurable_fst).mul
      ((hν.measurable_apply hB).comp measurable_snd)
  · intro t htm iht
    have hcompl : (fun p : α × α ↦ MeasureTheory.binaryTensorMeasure ν p tᶜ) =
        fun p : α × α ↦ 1 - MeasureTheory.binaryTensorMeasure ν p t := by
      ext p; have := hprob p; exact prob_compl_eq_one_sub htm
    rw [hcompl]; exact measurable_const.sub iht
  · intro f hdisj hfm ihf
    have hunion : (fun p : α × α ↦ MeasureTheory.binaryTensorMeasure ν p (⋃ i, f i)) =
        fun p : α × α ↦ ∑' i, MeasureTheory.binaryTensorMeasure ν p (f i) := by
      ext p; exact measure_iUnion hdisj hfm
    rw [hunion]; exact Measurable.tsum ihf

/-- If `ν : β × α → Measure E` is a Young measure, then `fiberBinaryTensorMeasure ν` is a Young
measure on `β × α × α` with target `E × E`. -/
theorem IsYoungMeasure.fiberBinaryTensorMeasure {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν) :
    IsYoungMeasure (MeasureTheory.fiberBinaryTensorMeasure ν) :=
  hν.binaryTensorMeasure.comp_measurable
    (g := fun q : β × α × α ↦ ((q.1, q.2.1), (q.1, q.2.2))) (by fun_prop)

/-- On a spatially constant measure family `fun _ ↦ μ₀`, `binaryTensorMeasure` is `μ₀.prod μ₀`. -/
theorem binaryTensorMeasure_const {α E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) (p : α × α) : binaryTensorMeasure (fun _ : α ↦ μ₀) p = μ₀.prod μ₀ := rfl

/-- On an elementary Dirac family `a ↦ Measure.dirac (u a)`, `binaryTensorMeasure` evaluates to
`Measure.dirac (u x, u y)`. -/
theorem binaryTensorMeasure_dirac {α E : Type*} [MeasurableSpace E]
    {u : α → E} (x y : α) :
    binaryTensorMeasure (fun a ↦ Measure.dirac (u a)) (x, y) = Measure.dirac (u x, u y) :=
  Measure.dirac_prod_dirac

/-- On a space-time Dirac family `p ↦ Measure.dirac (u p)`, `fiberBinaryTensorMeasure` evaluates to
`Measure.dirac (u (t, x), u (t, y))`. -/
theorem fiberBinaryTensorMeasure_dirac {β α E : Type*}
    [MeasurableSpace E] {u : β × α → E} (t : β) (x y : α) :
    fiberBinaryTensorMeasure (fun p ↦ Measure.dirac (u p)) (t, x, y) =
      Measure.dirac (u (t, x), u (t, y)) :=
  Measure.dirac_prod_dirac

end

/-! ### 2. Weak-* `C₀(E, ℝ)` Characterization of Young Measures -/

private noncomputable def c0OfCompactSupport {E : Type*} [TopologicalSpace E] (f : C(E, ℝ))
    (hf : IsCompact (tsupport f)) : C₀(E, ℝ) where
  toContinuousMap := f
  zero_at_infty' := Filter.hasBasis_cocompact.tendsto_left_iff.mpr fun _ hN ↦
    ⟨tsupport f, hf, fun x hx ↦ by
      simpa [image_eq_zero_of_notMem_tsupport hx] using mem_of_mem_nhds hN⟩

private noncomputable def c0Sup {E : Type*} [TopologicalSpace E] (f g : C₀(E, ℝ)) : C₀(E, ℝ) where
  toFun x := max (f x) (g x)
  continuous_toFun := f.continuous.max g.continuous
  zero_at_infty' := by
    simpa [max_self] using (ZeroAtInftyContinuousMapClass.zero_at_infty f).max
      (ZeroAtInftyContinuousMapClass.zero_at_infty g)

private lemma exists_c0_bump_of_isCompact_subset_isOpen {E : Type*} [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ g : C₀(E, ℝ), (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ (∀ z ∈ K, g z = 1) ∧ ∀ z ∉ U, g z = 0 := by
  obtain ⟨f, hfK, hfcomp, hfsupp, hfIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  exact ⟨c0OfCompactSupport f hfcomp, fun z ↦ hfIcc z, fun z hz ↦ hfK hz,
    fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hfsupp hmem)⟩

private lemma exists_c0_seq_tendsto_indicator_isOpen {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E] {U : Set E} (hU : IsOpen U) :
    ∃ φ : ℕ → C₀(E, ℝ), (∀ n z, ‖φ n z‖ ≤ 1) ∧
      ∀ z : E, Tendsto (fun n ↦ φ n z) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) z)) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  · have : Nonempty U := hUne.to_subtype
    choose K hKcomp hyK hKU using fun y : U ↦ exists_compact_subset hU y.property
    obtain ⟨idx, hidx⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
      (fun y : U ↦ interior (K y)) (fun _ ↦ isOpen_interior)
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hyK ⟨z, hz⟩⟩)
    choose g hg01 hgK hgU using fun n : ℕ ↦
      exists_c0_bump_of_isCompact_subset_isOpen (hKcomp (idx n)) hU (hKU (idx n))
    let φ : ℕ → C₀(E, ℝ) := Nat.rec (g 0) (fun n acc ↦ c0Sup acc (g (n + 1)))
    have hφ01 : ∀ n z, 0 ≤ φ n z ∧ φ n z ≤ 1 := by
      intro n; induction n with
      | zero => exact fun z ↦ hg01 0 z
      | succ n ih => exact fun z ↦
          ⟨le_max_of_le_left (ih z).1, max_le (ih z).2 (hg01 (n + 1) z).2⟩
    have hφ_ge : ∀ k n z, k ≤ n → g k z ≤ φ n z := by
      intro k n z hkn; induction hkn with
      | refl => cases k <;> [exact le_rfl; exact le_max_right _ _]
      | step _ ih => exact ih.trans (le_max_left _ _)
    have hφ_out : ∀ n z, z ∉ U → φ n z = 0 := by
      intro n; induction n with
      | zero => exact fun z hz ↦ hgU 0 z hz
      | succ n ih =>
        intro z hz
        change max (φ n z) (g (n + 1) z) = 0
        rw [ih z hz, hgU (n + 1) z hz, max_self]
    refine ⟨φ, fun n z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 n z).1]; exact (hφ01 n z).2,
      fun z ↦ ?_⟩
    by_cases hz : z ∈ U
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hidx hz)
      rw [indicator_of_mem hz]
      exact tendsto_atTop_of_eventually_const (i₀ := k) fun n hkn ↦
        le_antisymm (hφ01 n z).2 ((hgK k z (interior_subset hk)).symm.trans_le (hφ_ge k n z hkn))
    · rw [indicator_of_notMem hz]
      exact tendsto_const_nhds.congr fun n ↦ (hφ_out n z hz).symm

public section

/-- **Weak-* `C₀(E, ℝ)` characterization of Young measures**: on a locally compact second-countable
Hausdorff Borel space `E`, a family `ν : α → Measure E` is a Young measure if and only if every
fiber `ν x` is a probability measure and `x ↦ youngPairing (ν x) f` is measurable on `α` for every
`f : C₀(E, ℝ)`. -/
theorem isYoungMeasure_iff_measurable_youngPairing_zeroAtInfty {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {ν : α → Measure E} :
    IsYoungMeasure ν ↔
      (∀ x : α, IsProbabilityMeasure (ν x)) ∧
        ∀ f : C₀(E, ℝ), Measurable (fun x ↦ youngPairing (ν x) f) := by
  refine ⟨fun hν ↦ ⟨hν.isProbabilityMeasure,
      fun f ↦ hν.measurable_youngPairing f.continuous.stronglyMeasurable⟩, ?_⟩
  rintro ⟨hprob, hpair⟩
  refine ⟨hprob, fun s hs ↦ MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable (fun x : α ↦ ν x t))
    (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen (by simp) ?_ ?_ ?_ s hs⟩
  · intro U hU
    obtain ⟨φ, hφ_bound, hφ_tendsto⟩ := exists_c0_seq_tendsto_indicator_isOpen hU
    have hreal : Measurable (fun x : α ↦ (ν x).real U) := by
      refine measurable_of_tendsto_metrizable (fun n ↦ hpair (φ n)) (tendsto_pi_nhds.mpr fun x ↦ ?_)
      have := hprob x
      have hint : Tendsto (fun n ↦ ∫ z, φ n z ∂ν x) atTop
          (𝓝 (∫ z, U.indicator (fun _ ↦ (1 : ℝ)) z ∂ν x)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (φ n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
          (fun n ↦ .of_forall fun z ↦ hφ_bound n z) (.of_forall hφ_tendsto)
      simpa [youngPairing_apply, integral_indicator hU.measurableSet] using hint
    have heq : (fun x : α ↦ ν x U) = fun x : α ↦ ENNReal.ofReal ((ν x).real U) := by
      ext x; have := hprob x; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (ν x) U)]
    rw [heq]; exact ENNReal.measurable_ofReal.comp hreal
  · intro t htm iht
    have hcompl : (fun x : α ↦ ν x tᶜ) = fun x : α ↦ 1 - ν x t := by
      ext x; have := hprob x; exact prob_compl_eq_one_sub htm
    rw [hcompl]; exact measurable_const.sub iht
  · intro f hdisj hfm ihf
    have hunion : (fun x : α ↦ ν x (⋃ i, f i)) = fun x : α ↦ ∑' i, ν x (f i) := by
      ext x; exact measure_iUnion hdisj hfm
    rw [hunion]; exact Measurable.tsum ihf

/-! ### 3. Exchange Symmetry, Marginal Consistency, and Tensor Factorization -/

/-- **Coordinate-exchange symmetry** for `binaryTensorMeasure`, unconditionally in `f`
(using the Bochner-integral convention assigning `0` to non-integrable functions). -/
theorem youngPairing_binaryTensorMeasure_swap {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) (x y : α) (f : E × E → ℝ) :
    youngPairing (binaryTensorMeasure ν (x, y)) f =
      youngPairing (binaryTensorMeasure ν (y, x)) (fun z ↦ f z.swap) := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  simpa only [youngPairing_apply, binaryTensorMeasure_apply] using
    (integral_prod_swap (μ := ν x) (ν := ν y) f).symm

/-- **Coordinate-exchange symmetry** for `fiberBinaryTensorMeasure` at fixed `t : β`. -/
theorem youngPairing_fiberBinaryTensorMeasure_swap {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    (t : β) (x y : α) (f : E × E → ℝ) :
    youngPairing (fiberBinaryTensorMeasure ν (t, x, y)) f =
      youngPairing (fiberBinaryTensorMeasure ν (t, y, x)) (fun z ↦ f z.swap) :=
  youngPairing_binaryTensorMeasure_swap hν (t, x) (t, y) f

/-- **First-marginal consistency** for `binaryTensorMeasure`, unconditionally in `g`. -/
theorem youngPairing_binaryTensorMeasure_fst {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) (x y : α) (g : E → ℝ) :
    youngPairing (binaryTensorMeasure ν (x, y)) (fun z ↦ g z.1) = youngPairing (ν x) g := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  simp [youngPairing_apply, binaryTensorMeasure_apply, integral_fun_fst]

/-- **Second-marginal consistency** for `binaryTensorMeasure`, unconditionally in `g`. -/
theorem youngPairing_binaryTensorMeasure_snd {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) (x y : α) (g : E → ℝ) :
    youngPairing (binaryTensorMeasure ν (x, y)) (fun z ↦ g z.2) = youngPairing (ν y) g := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  simp [youngPairing_apply, binaryTensorMeasure_apply, integral_fun_snd]

/-- **First-marginal consistency** for `fiberBinaryTensorMeasure`, unconditionally in `g`. -/
theorem youngPairing_fiberBinaryTensorMeasure_fst {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    (t : β) (x y : α) (g : E → ℝ) :
    youngPairing (fiberBinaryTensorMeasure ν (t, x, y)) (fun z ↦ g z.1) =
      youngPairing (ν (t, x)) g :=
  youngPairing_binaryTensorMeasure_fst hν (t, x) (t, y) g

/-- **Second-marginal consistency** for `fiberBinaryTensorMeasure`, unconditionally in `g`. -/
theorem youngPairing_fiberBinaryTensorMeasure_snd {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    (t : β) (x y : α) (g : E → ℝ) :
    youngPairing (fiberBinaryTensorMeasure ν (t, x, y)) (fun z ↦ g z.2) =
      youngPairing (ν (t, y)) g :=
  youngPairing_binaryTensorMeasure_snd hν (t, x) (t, y) g

/-- **Multiplicative factorization** of `youngPairing` on `binaryTensorMeasure`, unconditionally
for all `f₁, f₂ : E → ℝ`. -/
theorem youngPairing_binaryTensorMeasure_mul {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {ν : α → Measure E} (hν : IsYoungMeasure ν) (x y : α) (f₁ f₂ : E → ℝ) :
    youngPairing (binaryTensorMeasure ν (x, y)) (fun z ↦ f₁ z.1 * f₂ z.2) =
      youngPairing (ν x) f₁ * youngPairing (ν y) f₂ := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  simpa only [youngPairing_apply, binaryTensorMeasure_apply] using
    integral_prod_mul (μ := ν x) (ν := ν y) f₁ f₂

/-- **Multiplicative factorization** for `fiberBinaryTensorMeasure`, unconditionally in `f₁, f₂`. -/
theorem youngPairing_fiberBinaryTensorMeasure_mul {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    (t : β) (x y : α) (f₁ f₂ : E → ℝ) :
    youngPairing (fiberBinaryTensorMeasure ν (t, x, y)) (fun z ↦ f₁ z.1 * f₂ z.2) =
      youngPairing (ν (t, x)) f₁ * youngPairing (ν (t, y)) f₂ :=
  youngPairing_binaryTensorMeasure_mul hν (t, x) (t, y) f₁ f₂

/-- **Unique marginal recovery**: two Young measures with equal binary tensor products are equal. -/
theorem IsYoungMeasure.eq_of_binaryTensorMeasure_eq {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] {ν₁ ν₂ : α → Measure E} (hν₁ : IsYoungMeasure ν₁) (hν₂ : IsYoungMeasure ν₂)
    (heq : MeasureTheory.binaryTensorMeasure ν₁ = MeasureTheory.binaryTensorMeasure ν₂) :
    ν₁ = ν₂ := by
  ext x s _
  have := hν₁.isProbabilityMeasure x; have := hν₂.isProbabilityMeasure x
  have hdiag : (ν₁ x).prod (ν₁ x) = (ν₂ x).prod (ν₂ x) := by
    simpa only [binaryTensorMeasure_apply] using congrFun heq (x, x)
  have hfst : ((ν₁ x).prod (ν₁ x)).fst = ((ν₂ x).prod (ν₂ x)).fst := congrArg Measure.fst hdiag
  rw [Measure.fst_prod, Measure.fst_prod] at hfst
  exact congrArg (· s) hfst

/-! ### 4. Topological Support Identity and Null-Complement Factorization -/

/-- **Null-complement factorization** for `binaryTensorMeasure`: if `ν x Aᶜ = 0` and `ν y Bᶜ = 0`,
then `binaryTensorMeasure ν (x, y) (A ×ˢ B)ᶜ = 0`. -/
theorem binaryTensorMeasure_compl_prod_eq_zero {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] {ν : α → Measure E} (hν : IsYoungMeasure ν) {x y : α} {A B : Set E}
    (hA : ν x Aᶜ = 0) (hB : ν y Bᶜ = 0) :
    binaryTensorMeasure ν (x, y) (A ×ˢ B)ᶜ = 0 := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  have hsub : (A ×ˢ B)ᶜ ⊆ (Aᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ) := fun ⟨_, _⟩ hz ↦ by
    rw [mem_compl_iff, mem_prod, not_and_or] at hz
    exact hz.imp (⟨·, trivial⟩) (⟨trivial, ·⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · simp [binaryTensorMeasure_apply, Measure.prod_prod, hA]
  · simp [binaryTensorMeasure_apply, Measure.prod_prod, hB]

/-- **Null-complement factorization** for `fiberBinaryTensorMeasure`. -/
theorem fiberBinaryTensorMeasure_compl_prod_eq_zero {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    {t : β} {x y : α} {A B : Set E} (hA : ν (t, x) Aᶜ = 0) (hB : ν (t, y) Bᶜ = 0) :
    fiberBinaryTensorMeasure ν (t, x, y) (A ×ˢ B)ᶜ = 0 :=
  binaryTensorMeasure_compl_prod_eq_zero hν hA hB

/-- **Exact support factorization** for `binaryTensorMeasure`: on any topological measurable space
`E`, `(binaryTensorMeasure ν (x, y)).support = (ν x).support ×ˢ (ν y).support`. -/
theorem support_binaryTensorMeasure {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [MeasurableSpace E] {ν : α → Measure E} (hν : IsYoungMeasure ν) (x y : α) :
    (binaryTensorMeasure ν (x, y)).support = (ν x).support ×ˢ (ν y).support := by
  have := hν.isProbabilityMeasure x; have := hν.isProbabilityMeasure y
  ext ⟨z₁, z₂⟩
  simp only [binaryTensorMeasure_apply, Measure.mem_support_iff_forall, mem_prod]
  refine ⟨fun hz ↦ ⟨fun U hU ↦ ?_, fun V hV ↦ ?_⟩, fun ⟨hz₁, hz₂⟩ W hW ↦ ?_⟩
  · simpa [Measure.prod_prod] using hz _ (prod_mem_nhds hU univ_mem)
  · simpa [Measure.prod_prod] using hz _ (prod_mem_nhds univ_mem hV)
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    refine (ENNReal.mul_pos (hz₁ U hU).ne' (hz₂ V hV).ne').trans_le ?_
    rw [← Measure.prod_prod]; exact measure_mono hUV

/-- **Support inclusion** for `binaryTensorMeasure`: if `(ν x).support ⊆ A` and
`(ν y).support ⊆ B`, then `(binaryTensorMeasure ν (x, y)).support ⊆ A ×ˢ B`. -/
theorem support_binaryTensorMeasure_subset {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [MeasurableSpace E] {ν : α → Measure E} (hν : IsYoungMeasure ν) {x y : α} {A B : Set E}
    (hA : (ν x).support ⊆ A) (hB : (ν y).support ⊆ B) :
    (binaryTensorMeasure ν (x, y)).support ⊆ A ×ˢ B :=
  (support_binaryTensorMeasure hν x y).trans_subset (prod_mono hA hB)

/-- **Exact support factorization** for `fiberBinaryTensorMeasure`. -/
theorem support_fiberBinaryTensorMeasure {β α E : Type*} [MeasurableSpace β] [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] {ν : β × α → Measure E} (hν : IsYoungMeasure ν)
    (t : β) (x y : α) :
    (fiberBinaryTensorMeasure ν (t, x, y)).support = (ν (t, x)).support ×ˢ (ν (t, y)).support :=
  support_binaryTensorMeasure hν (t, x) (t, y)

/-- **Support inclusion** for `fiberBinaryTensorMeasure`. -/
theorem support_fiberBinaryTensorMeasure_subset {β α E : Type*} [MeasurableSpace β]
    [MeasurableSpace α] [TopologicalSpace E] [MeasurableSpace E] {ν : β × α → Measure E}
    (hν : IsYoungMeasure ν) {t : β} {x y : α} {A B : Set E}
    (hA : (ν (t, x)).support ⊆ A) (hB : (ν (t, y)).support ⊆ B) :
    (fiberBinaryTensorMeasure ν (t, x, y)).support ⊆ A ×ˢ B :=
  support_binaryTensorMeasure_subset hν hA hB

end

/-! ### 5. Spatial Tensorized Young-Measure Generation (`C₀(E, ℝ) ⊗ C₀(E, ℝ)` Stone–Weierstrass) -/

private noncomputable def c0Tensor {E : Type*} [TopologicalSpace E] (f₁ f₂ : C₀(E, ℝ)) :
    C₀(E × E, ℝ) where
  toFun z := f₁ z.1 * f₂ z.2
  continuous_toFun := (f₁.continuous.comp continuous_fst).mul (f₂.continuous.comp continuous_snd)
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := max ‖f₁‖ ‖f₂‖ + 1
    have hM : 0 < M := by positivity
    have h2M : 0 < 2 * M := by positivity
    obtain ⟨K₁, hK₁, hK₁_sub⟩ := Filter.hasBasis_cocompact.tendsto_left_iff.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f₁) (Metric.ball 0 (ε / (2 * M)))
      (Metric.ball_mem_nhds 0 (div_pos hε h2M))
    obtain ⟨K₂, hK₂, hK₂_sub⟩ := Filter.hasBasis_cocompact.tendsto_left_iff.mp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f₂) (Metric.ball 0 (ε / (2 * M)))
      (Metric.ball_mem_nhds 0 (div_pos hε h2M))
    refine Filter.mem_cocompact.mpr ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, fun ⟨z₁, z₂⟩ hz ↦ ?_⟩
    rw [mem_compl_iff, mem_prod, not_and_or] at hz
    dsimp only [Set.mem_ofPred_eq]; rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
    rcases hz with hz₁ | hz₂
    · have hlt₁ : |f₁ z₁| ≤ ε / (2 * M) :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hK₁_sub hz₁ : |f₁ z₁| < _).le
      have hle₂ : |f₂ z₂| ≤ M := by
        have h : |f₂ z₂| ≤ ‖f₂‖ := by simpa using f₂.toBCF.norm_coe_le_norm z₂
        exact h.trans ((le_max_right ‖f₁‖ ‖f₂‖).trans (by linarith))
      calc |f₁ z₁| * |f₂ z₂| ≤ (ε / (2 * M)) * M :=
            mul_le_mul hlt₁ hle₂ (abs_nonneg _) (div_nonneg hε.le h2M.le)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    · have hlt₂ : |f₂ z₂| ≤ ε / (2 * M) :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hK₂_sub hz₂ : |f₂ z₂| < _).le
      have hle₁ : |f₁ z₁| ≤ M := by
        have h : |f₁ z₁| ≤ ‖f₁‖ := by simpa using f₁.toBCF.norm_coe_le_norm z₁
        exact h.trans ((le_max_left ‖f₁‖ ‖f₂‖).trans (by linarith))
      calc |f₁ z₁| * |f₂ z₂| ≤ M * (ε / (2 * M)) := mul_le_mul hle₁ hlt₂ (abs_nonneg _) hM.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

private noncomputable def c0TensorSpan (E : Type*) [TopologicalSpace E] :
    Submodule ℝ C₀(E × E, ℝ) :=
  Submodule.span ℝ {h : C₀(E × E, ℝ) | ∃ f₁ f₂ : C₀(E, ℝ), h = c0Tensor f₁ f₂}

private lemma mul_mem_c0TensorSpan {E : Type*} [TopologicalSpace E] {u v : C₀(E × E, ℝ)}
    (hu : u ∈ c0TensorSpan E) (hv : v ∈ c0TensorSpan E) : u * v ∈ c0TensorSpan E := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨f₁, f₂, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨g₁, g₂, rfl⟩
      refine Submodule.subset_span ⟨f₁ * g₁, f₂ * g₂, ?_⟩
      ext ⟨z₁, z₂⟩; change (f₁ z₁ * f₂ z₂) * (g₁ z₁ * g₂ z₂) = (f₁ z₁ * g₁ z₁) * (f₂ z₂ * g₂ z₂)
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private noncomputable def c0TensorOnePointSubalgebra (E : Type*) [TopologicalSpace E]
    [T2Space E] : Subalgebra ℝ C(OnePoint (E × E), ℝ) where
  carrier := {G : C(OnePoint (E × E), ℝ) | G.toZeroAtInfty ∈ c0TensorSpan E}
  mul_mem' {G₁ G₂} h₁ h₂ := by
    have hmul : (G₁ * G₂).toZeroAtInfty = G₁ OnePoint.infty • G₂.toZeroAtInfty +
        G₂ OnePoint.infty • G₁.toZeroAtInfty + G₁.toZeroAtInfty * G₂.toZeroAtInfty := by
      ext z; simp; ring
    rw [Set.mem_ofPred_eq, hmul]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁))
      (mul_mem_c0TensorSpan h₁ h₂)
  one_mem' := by
    change (1 : C(OnePoint (E × E), ℝ)).toZeroAtInfty ∈ c0TensorSpan E
    rw [show (1 : C(OnePoint (E × E), ℝ)).toZeroAtInfty = 0 by ext; simp]; exact zero_mem _
  add_mem' {G₁ G₂} h₁ h₂ := by
    change (G₁ + G₂).toZeroAtInfty ∈ c0TensorSpan E
    rw [ContinuousMap.toZeroAtInfty_add]; exact add_mem h₁ h₂
  zero_mem' := by
    change (0 : C(OnePoint (E × E), ℝ)).toZeroAtInfty ∈ c0TensorSpan E
    rw [ContinuousMap.toZeroAtInfty_zero]; exact zero_mem _
  algebraMap_mem' r := by
    change (algebraMap ℝ C(OnePoint (E × E), ℝ) r).toZeroAtInfty ∈ c0TensorSpan E
    rw [show (algebraMap ℝ C(OnePoint (E × E), ℝ) r).toZeroAtInfty = 0 by
      ext; simp [Algebra.algebraMap_eq_smul_one]]; exact zero_mem _

private lemma separatesPoints_c0TensorOnePointSubalgebra {E : Type*} [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] : (c0TensorOnePointSubalgebra E).SeparatesPoints := by
  have hto : ∀ f₁ f₂ : C₀(E, ℝ), (c0Tensor f₁ f₂).toOnePoint ∈ c0TensorOnePointSubalgebra E := by
    intro f₁ f₂; change (c0Tensor f₁ f₂).toOnePoint.toZeroAtInfty ∈ c0TensorSpan E
    rw [show (c0Tensor f₁ f₂).toOnePoint.toZeroAtInfty = c0Tensor f₁ f₂ by ext; simp]
    exact Submodule.subset_span ⟨f₁, f₂, rfl⟩
  have hpt : ∀ x : E, ∃ f : C₀(E, ℝ), f x = 1 := fun x ↦ by
    obtain ⟨f, -, hf1, -⟩ := exists_c0_bump_of_isCompact_subset_isOpen
      isCompact_singleton isOpen_univ (subset_univ ({x} : Set E))
    exact ⟨f, hf1 x (mem_singleton x)⟩
  have hsep_E : ∀ {x y : E}, x ≠ y → ∃ f : C₀(E, ℝ), f x = 1 ∧ f y = 0 := fun {x y} hxy ↦ by
    obtain ⟨f, -, hf1, hf0⟩ := exists_c0_bump_of_isCompact_subset_isOpen
      isCompact_singleton isClosed_singleton.isOpen_compl
      (singleton_subset_iff.mpr (mem_compl_singleton_iff.mpr hxy))
    exact ⟨f, hf1 x (mem_singleton x), hf0 y (notMem_compl_iff.mpr (mem_singleton y))⟩
  intro p q hpq
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact (hpq rfl).elim
    | coe q =>
      obtain ⟨f₁, hf₁⟩ := hpt q.1; obtain ⟨f₂, hf₂⟩ := hpt q.2
      refine ⟨(c0Tensor f₁ f₂).toOnePoint, ⟨_, hto f₁ f₂, rfl⟩, ?_⟩
      simp [c0Tensor, hf₁, hf₂]
  | coe p =>
    induction q using OnePoint.rec with
    | infty =>
      obtain ⟨f₁, hf₁⟩ := hpt p.1; obtain ⟨f₂, hf₂⟩ := hpt p.2
      refine ⟨(c0Tensor f₁ f₂).toOnePoint, ⟨_, hto f₁ f₂, rfl⟩, ?_⟩
      simp [c0Tensor, hf₁, hf₂]
    | coe q =>
      have hpq' : p ≠ q := fun h ↦ hpq (congrArg _ h)
      by_cases h1 : p.1 = q.1
      · obtain ⟨f₁, hf₁⟩ := hpt p.1
        obtain ⟨f₂, hf₂p, hf₂q⟩ := hsep_E (fun h ↦ hpq' (Prod.ext h1 h))
        refine ⟨(c0Tensor f₁ f₂).toOnePoint, ⟨_, hto f₁ f₂, rfl⟩, ?_⟩
        simp [c0Tensor, hf₁, hf₂p, hf₂q]
      · obtain ⟨f₁, hf₁p, hf₁q⟩ := hsep_E h1; obtain ⟨f₂, hf₂⟩ := hpt p.2
        refine ⟨(c0Tensor f₁ f₂).toOnePoint, ⟨_, hto f₁ f₂, rfl⟩, ?_⟩
        simp [c0Tensor, hf₁p, hf₁q, hf₂]

private lemma exists_mem_c0TensorSpan_near {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] (F : C₀(E × E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ c0TensorSpan E, ‖G - F‖ < ε := by
  obtain ⟨⟨H, hH⟩, hnorm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (c0TensorOnePointSubalgebra E) separatesPoints_c0TensorOnePointSubalgebra
      F.toOnePoint (ε / 3) (by positivity)
  refine ⟨H.toZeroAtInfty, hH, ?_⟩
  have hle : ‖H.toZeroAtInfty - F‖ ≤ 2 * ‖H - F.toOnePoint‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun z ↦ ?_
    have hz : H.toZeroAtInfty z - F z =
        (H z - F.toOnePoint z) - (H OnePoint.infty - F.toOnePoint OnePoint.infty) := by simp; ring
    change ‖H.toZeroAtInfty z - F z‖ ≤ 2 * ‖H - F.toOnePoint‖; rw [hz]
    exact (norm_sub_le _ _).trans ((add_le_add ((H - F.toOnePoint).norm_coe_le_norm z)
      ((H - F.toOnePoint).norm_coe_le_norm OnePoint.infty)).trans_eq (by ring))
  linarith

private lemma norm_integral_mul_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {H ψ₁ ψ₂ : Ω → ℝ} {B : ℝ} (hH : Integrable H μ₀)
    (h₁ : Integrable (fun ω ↦ H ω * ψ₁ ω) μ₀) (h₂ : Integrable (fun ω ↦ H ω * ψ₂ ω) μ₀)
    (hB : ∀ ω, ‖ψ₁ ω - ψ₂ ω‖ ≤ B) :
    ‖(∫ ω, H ω * ψ₁ ω ∂μ₀) - ∫ ω, H ω * ψ₂ ω ∂μ₀‖ ≤ B * ∫ ω, ‖H ω‖ ∂μ₀ := by
  rw [← integral_sub h₁ h₂, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (h₁.sub h₂).norm
    (hH.norm.const_mul B) fun ω ↦ ?_)
  dsimp only; rw [← mul_sub, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _)

public section

/-- **Separable tensor Young-measure generation**: if `u : ℕ → α → E` generates a Young measure
`ν` on an `SFinite` measure space `(α, μ)` against `L¹(μ)` weights and `C₀(E, ℝ)` observables, then
`(x, y) ↦ (u n x, u n y)` generates `binaryTensorMeasure ν` on `(α × α, μ × μ)` against all
separable spatial weights `h₁ x * h₂ y` and separable state observables `f₁ z₁ * f₂ z₂`. -/
theorem tendsto_integral_binaryTensorMeasure_mul {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] {μ : Measure α} [SFinite μ] {ν : α → Measure E}
    (hν : IsYoungMeasure ν) {u : ℕ → α → E}
    (hgen : ∀ (h : α → ℝ), Integrable h μ → ∀ (f : C₀(E, ℝ)),
      Tendsto (fun n ↦ ∫ x, h x * f (u n x) ∂μ) atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {h₁ h₂ : α → ℝ} (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (f₁ f₂ : C₀(E, ℝ)) :
    Tendsto (fun n ↦ ∫ p, (h₁ p.1 * h₂ p.2) * (f₁ (u n p.1) * f₂ (u n p.2)) ∂μ.prod μ) atTop
      (𝓝 (∫ p, (h₁ p.1 * h₂ p.2) *
        youngPairing (binaryTensorMeasure ν p) (fun z ↦ f₁ z.1 * f₂ z.2) ∂μ.prod μ)) := by
  have hlim := (hgen h₁ hh₁ f₁).mul (hgen h₂ hh₂ f₂)
  have hrhs : (∫ x, h₁ x * youngPairing (ν x) f₁ ∂μ) * (∫ y, h₂ y * youngPairing (ν y) f₂ ∂μ) =
      ∫ p, (h₁ p.1 * h₂ p.2) *
        youngPairing (binaryTensorMeasure ν p) (fun z ↦ f₁ z.1 * f₂ z.2) ∂μ.prod μ := by
    rw [← integral_prod_mul (μ := μ) (ν := μ)]
    exact integral_congr_ae (.of_forall fun p ↦ by
      dsimp only; rw [youngPairing_binaryTensorMeasure_mul hν p.1 p.2 f₁ f₂]; ring)
  rw [hrhs] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [← integral_prod_mul (μ := μ) (ν := μ)]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; ring)

/-- **Full `C₀(E × E, ℝ)` tensor Young-measure generation**: on a locally compact second-countable
Hausdorff Borel space `E`, if `u : ℕ → α → E` is `μ`-a.e. measurable and generates a Young measure
`ν` on `(α, μ)` (`SFinite μ`), then `(x, y) ↦ (u n x, u n y)` generates `binaryTensorMeasure ν`
against all tensor spatial weights `h₁ x * h₂ y` (`h₁, h₂ ∈ L¹(μ)`) and every `F : C₀(E × E, ℝ)`. -/
theorem tendsto_integral_binaryTensorMeasure_zeroAtInfty {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure α} [SFinite μ] {ν : α → Measure E}
    (hν : IsYoungMeasure ν) {u : ℕ → α → E} (hu : ∀ n, AEMeasurable (u n) μ)
    (hgen : ∀ (h : α → ℝ), Integrable h μ → ∀ (f : C₀(E, ℝ)),
      Tendsto (fun n ↦ ∫ x, h x * f (u n x) ∂μ) atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {h₁ h₂ : α → ℝ} (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (F : C₀(E × E, ℝ)) :
    Tendsto (fun n ↦ ∫ p, (h₁ p.1 * h₂ p.2) * F (u n p.1, u n p.2) ∂μ.prod μ) atTop
      (𝓝 (∫ p, (h₁ p.1 * h₂ p.2) * youngPairing (binaryTensorMeasure ν p) F ∂μ.prod μ)) := by
  let H : α × α → ℝ := fun p ↦ h₁ p.1 * h₂ p.2
  have hH : Integrable H (μ.prod μ) := hh₁.mul_prod hh₂
  have hint_seq : ∀ (Φ : C₀(E × E, ℝ)) (n : ℕ),
      Integrable (fun p : α × α ↦ H p * Φ (u n p.1, u n p.2)) (μ.prod μ) := fun Φ n ↦ by
    have hup : AEStronglyMeasurable (fun p : α × α ↦ (u n p.1, u n p.2)) (μ.prod μ) :=
      ((hu n).aestronglyMeasurable.comp_fst).prodMk ((hu n).aestronglyMeasurable.comp_snd)
    refine (hH.norm.const_mul ‖Φ‖).mono'
      (hH.aestronglyMeasurable.mul (Φ.continuous.comp_aestronglyMeasurable hup))
      (.of_forall fun p ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_coe_le_norm Φ.toBCF _) (norm_nonneg _)
  have hint_lim : ∀ Φ : C₀(E × E, ℝ),
      Integrable (fun p : α × α ↦ H p * youngPairing (binaryTensorMeasure ν p) Φ) (μ.prod μ) :=
    fun Φ ↦ by
      have hsm := hν.binaryTensorMeasure.stronglyMeasurable_youngPairing
        Φ.continuous.stronglyMeasurable
      refine (hH.norm.const_mul ‖Φ‖).mono'
        (hH.aestronglyMeasurable.mul hsm.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      have := hν.binaryTensorMeasure.isProbabilityMeasure p
      rw [norm_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_youngPairing_zeroAtInfty_le _ Φ) (norm_nonneg _)
  have hspan : ∀ G ∈ c0TensorSpan E,
      Tendsto (fun n ↦ ∫ p, H p * G (u n p.1, u n p.2) ∂μ.prod μ) atTop
        (𝓝 (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G ∂μ.prod μ)) := fun G hG ↦ by
    induction hG using Submodule.span_induction with
    | mem G hG =>
      rcases hG with ⟨f₁, f₂, rfl⟩
      exact tendsto_integral_binaryTensorMeasure_mul hν hgen hh₁ hh₂ f₁ f₂
    | zero => simp
    | add G₁ G₂ _ _ ih₁ ih₂ =>
      have hsum := ih₁.add ih₂
      have hrhs : (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G₁ ∂μ.prod μ) +
            (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G₂ ∂μ.prod μ) =
          ∫ p, H p * youngPairing (binaryTensorMeasure ν p) (G₁ + G₂) ∂μ.prod μ := by
        rw [← integral_add (hint_lim G₁) (hint_lim G₂)]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        have := hν.binaryTensorMeasure.isProbabilityMeasure p
        have hi₁ : Integrable (G₁ : E × E → ℝ) (binaryTensorMeasure ν p) := G₁.toBCF.integrable _
        have hi₂ : Integrable (G₂ : E × E → ℝ) (binaryTensorMeasure ν p) := G₂.toBCF.integrable _
        change H p * youngPairing (binaryTensorMeasure ν p) G₁ +
            H p * youngPairing (binaryTensorMeasure ν p) G₂ =
          H p * youngPairing (binaryTensorMeasure ν p) (fun z ↦ G₁ z + G₂ z)
        rw [youngPairing_add hi₁ hi₂]; ring
      rw [hrhs] at hsum
      refine hsum.congr fun n ↦ ?_
      rw [← integral_add (hint_seq G₁ n) (hint_seq G₂ n)]
      exact integral_congr_ae (.of_forall fun p ↦ by
        change H p * G₁ (u n p.1, u n p.2) + H p * G₂ (u n p.1, u n p.2) =
          H p * (G₁ (u n p.1, u n p.2) + G₂ (u n p.1, u n p.2)); ring)
    | smul c G _ ih =>
      have hsmul := ih.const_mul c
      have hrhs : c * (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G ∂μ.prod μ) =
          ∫ p, H p * youngPairing (binaryTensorMeasure ν p) (c • G) ∂μ.prod μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        change c * (H p * youngPairing (binaryTensorMeasure ν p) G) =
          H p * youngPairing (binaryTensorMeasure ν p) (fun z ↦ c * G z)
        rw [youngPairing_const_mul]; ring
      rw [hrhs] at hsmul
      refine hsmul.congr fun n ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun p ↦ by
        change c * (H p * G (u n p.1, u n p.2)) = H p * (c * G (u n p.1, u n p.2)); ring)
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := (∫ p, ‖H p‖ ∂μ.prod μ) + 1
  have hH_nonneg : 0 ≤ ∫ p, ‖H p‖ ∂μ.prod μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC : 0 < C := by positivity
  obtain ⟨G, hGmem, hGF⟩ := exists_mem_c0TensorSpan_near F (ε := ε / (3 * C)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan G hGmem) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hFG_norm : ‖F - G‖ < ε / (3 * C) := by rwa [norm_sub_rev]
  have hdiff_seq := norm_integral_mul_sub_le (B := ‖F - G‖) hH (hint_seq F n) (hint_seq G n)
    fun p ↦ BoundedContinuousFunction.norm_coe_le_norm (F - G).toBCF (u n p.1, u n p.2)
  have hdiff_lim := norm_integral_mul_sub_le (B := ‖F - G‖) hH (hint_lim G) (hint_lim F) fun p ↦ by
    have := hν.binaryTensorMeasure.isProbabilityMeasure p
    have hiG : Integrable (G : E × E → ℝ) (binaryTensorMeasure ν p) := G.toBCF.integrable _
    have hiF : Integrable (F : E × E → ℝ) (binaryTensorMeasure ν p) := F.toBCF.integrable _
    have hsub : youngPairing (binaryTensorMeasure ν p) G -
        youngPairing (binaryTensorMeasure ν p) F =
        youngPairing (binaryTensorMeasure ν p) (G - F) := (youngPairing_sub hiG hiF).symm
    rw [hsub, Real.norm_eq_abs, norm_sub_rev F G]
    exact abs_youngPairing_zeroAtInfty_le _ (G - F)
  have hbound : ‖F - G‖ * (∫ p, ‖H p‖ ∂μ.prod μ) < ε / 3 :=
    calc ‖F - G‖ * (∫ p, ‖H p‖ ∂μ.prod μ) ≤ ‖F - G‖ * C :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (3 * C)) * C := mul_lt_mul_of_pos_right hFG_norm hC
      _ = ε / 3 := by field_simp
  have hmid : ‖(∫ p, H p * G (u n p.1, u n p.2) ∂μ.prod μ) -
      (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G ∂μ.prod μ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  rw [dist_eq_norm]
  calc ‖(∫ p, H p * F (u n p.1, u n p.2) ∂μ.prod μ) -
          (∫ p, H p * youngPairing (binaryTensorMeasure ν p) F ∂μ.prod μ)‖
      = ‖((∫ p, H p * F (u n p.1, u n p.2) ∂μ.prod μ) -
            (∫ p, H p * G (u n p.1, u n p.2) ∂μ.prod μ)) +
          ((∫ p, H p * G (u n p.1, u n p.2) ∂μ.prod μ) -
            (∫ p, H p * youngPairing (binaryTensorMeasure ν p) G ∂μ.prod μ)) +
          ((∫ p, H p * youngPairing (binaryTensorMeasure ν p) G ∂μ.prod μ) -
            (∫ p, H p * youngPairing (binaryTensorMeasure ν p) F ∂μ.prod μ))‖ := by congr 1; ring
    _ ≤ _ + _ + _ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 6. Four-Point Symmetric Witness vs. Diagonal Correlation Witness -/

/-- The product `symTwoPointMeasure.prod symTwoPointMeasure` on `ℝ × ℝ` is the equal-weight
four-point probability measure on `{(-1, -1), (-1, 1), (1, -1), (1, 1)}`. -/
theorem symTwoPointMeasure_prod_symTwoPointMeasure :
    symTwoPointMeasure.prod symTwoPointMeasure =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (-1, -1) + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1, 1) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (1, -1) + (1 / 4 : ℝ≥0∞) • Measure.dirac (1, 1) := by
  have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by simpa using ENNReal.add_halves 1
  have hm : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
  have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by rw [← hm, ← mul_add, h2, mul_one]
  have h24 : (2⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ = 1 := by rw [add_assoc, h4, h2]
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
  simp only [symTwoPointMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ ht, Measure.dirac_apply' _ hst]
  by_cases hm1s : (-1 : ℝ) ∈ s <;> by_cases h1s : (1 : ℝ) ∈ s <;>
    by_cases hm1t : (-1 : ℝ) ∈ t <;> by_cases h1t : (1 : ℝ) ∈ t <;>
    simp [hm1s, h1s, hm1t, h1t, mem_prod, h2, hm, h4, h24]

/-- Pairing `binaryTensorMeasure (fun _ ↦ symTwoPointMeasure) p` against any `f : ℝ × ℝ → ℝ`
averages `f` over the four corners `(-1, -1), (-1, 1), (1, -1), (1, 1)`. -/
@[grind =]
theorem youngPairing_binaryTensorMeasure_symTwoPointMeasure {α : Type*}
    (p : α × α) (f : ℝ × ℝ → ℝ) :
    youngPairing (binaryTensorMeasure (fun _ : α ↦ symTwoPointMeasure) p) f =
      (f (-1, -1) + f (-1, 1) + f (1, -1) + f (1, 1)) / 4 := by
  have hq : (1 / 4 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hto : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by norm_num
  have hd : ∀ z : ℝ × ℝ, Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac z) :=
    fun _ ↦ (integrable_dirac (by simp)).smul_measure hq
  rw [binaryTensorMeasure_apply, symTwoPointMeasure_prod_symTwoPointMeasure,
    youngPairing_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    youngPairing_add_measure ((hd _).add_measure (hd _)) (hd _),
    youngPairing_add_measure (hd _) (hd _)]
  simp only [youngPairing_smul_measure, youngPairing_dirac, hto]; ring

/-- On the constant symmetric two-point Young measure, `binaryTensorMeasure` assigns expectation
`2` to the quadratic off-diagonal fluctuation `z ↦ (z.1 - z.2) ^ 2`. -/
@[grind =]
theorem youngPairing_binaryTensorMeasure_symTwoPointMeasure_sub_sq {α : Type*}
    (p : α × α) :
    youngPairing (binaryTensorMeasure (fun _ : α ↦ symTwoPointMeasure) p)
      (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) = 2 := by
  rw [youngPairing_binaryTensorMeasure_symTwoPointMeasure]; norm_num

/-- Strict positivity `0 < ⟨binaryTensorMeasure (fun _ ↦ symTwoPointMeasure) p, (z₁ - z₂)²⟩`. -/
theorem youngPairing_binaryTensorMeasure_symTwoPointMeasure_sub_sq_pos {α : Type*}
    (p : α × α) :
    0 < youngPairing (binaryTensorMeasure (fun _ : α ↦ symTwoPointMeasure) p)
      (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) := by
  rw [youngPairing_binaryTensorMeasure_symTwoPointMeasure_sub_sq]; norm_num

/-- The **diagonal symmetric two-point measure** `(1 / 2) • δ_{(-1, -1)} + (1 / 2) • δ_{(1, 1)}`
on `ℝ × ℝ`, sharing both single-point marginals with `symTwoPointMeasure.prod symTwoPointMeasure`
while concentrating on the diagonal `{z | z.1 = z.2}`. -/
@[expose] noncomputable def diagSymTwoPointMeasure : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1, -1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1)

/-- Definitional formula for `diagSymTwoPointMeasure`. -/
theorem diagSymTwoPointMeasure_def :
    diagSymTwoPointMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1, -1) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1) := rfl

/-- `diagSymTwoPointMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_diagSymTwoPointMeasure :
    IsProbabilityMeasure diagSymTwoPointMeasure :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (ENNReal.add_halves 1)
    (Measure.dirac (-1, -1)) (Measure.dirac (1, 1))

/-- Typeclass instance registering `IsProbabilityMeasure diagSymTwoPointMeasure`. -/
instance instIsProbabilityMeasureDiagSymTwoPointMeasure :
    IsProbabilityMeasure diagSymTwoPointMeasure :=
  isProbabilityMeasure_diagSymTwoPointMeasure

@[simp, grind =]
theorem youngPairing_diagSymTwoPointMeasure (f : ℝ × ℝ → ℝ) :
    youngPairing diagSymTwoPointMeasure f = (f (-1, -1) + f (1, 1)) / 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hto : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [diagSymTwoPointMeasure_def, youngPairing_smul_add_smul hhalf hhalf
    (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    youngPairing_dirac, youngPairing_dirac, hto]; ring

/-- First-coordinate marginal pairing of `diagSymTwoPointMeasure` matches `symTwoPointMeasure`. -/
theorem youngPairing_diagSymTwoPointMeasure_fst (g : ℝ → ℝ) :
    youngPairing diagSymTwoPointMeasure (fun z ↦ g z.1) = youngPairing symTwoPointMeasure g := by
  simp

/-- Second-coordinate marginal pairing of `diagSymTwoPointMeasure` matches `symTwoPointMeasure`. -/
theorem youngPairing_diagSymTwoPointMeasure_snd (g : ℝ → ℝ) :
    youngPairing diagSymTwoPointMeasure (fun z ↦ g z.2) = youngPairing symTwoPointMeasure g := by
  simp

/-- Despite having marginals identical to `symTwoPointMeasure`, `diagSymTwoPointMeasure` assigns
expectation `0` to `z ↦ (z.1 - z.2) ^ 2`. -/
@[grind =]
theorem youngPairing_diagSymTwoPointMeasure_sub_sq :
    youngPairing diagSymTwoPointMeasure (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) = 0 := by simp

/-- `diagSymTwoPointMeasure` is strictly distinct from `symTwoPointMeasure.prod
symTwoPointMeasure`, witnessing that joint measures are not determined by their marginals alone. -/
theorem diagSymTwoPointMeasure_ne_prod_symTwoPointMeasure :
    diagSymTwoPointMeasure ≠ symTwoPointMeasure.prod symTwoPointMeasure := by
  intro h
  have hval := congrArg (fun μ ↦ youngPairing μ (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)) h
  have hprod : youngPairing (symTwoPointMeasure.prod symTwoPointMeasure)
      (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) = 2 :=
    youngPairing_binaryTensorMeasure_symTwoPointMeasure_sub_sq ((0 : ℝ), (0 : ℝ))
  rw [youngPairing_diagSymTwoPointMeasure_sub_sq, hprod] at hval
  norm_num at hval

end

end MeasureTheory
