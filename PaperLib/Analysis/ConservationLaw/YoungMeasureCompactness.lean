/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Bounded Young Measures, Weak-Star Precompactness, and Tartar's Regularity Criterion

This module develops the theory of bounded measure-valued functions (`MV(Ω)`) and weak-$*$
sequential precompactness on arbitrary open domains `Ω` in finite-dimensional real normed spaces,
building directly on `MeasureTheory.IsYoungMeasure` and `MeasureTheory.youngPairing` from
`PaperLib.Analysis.CalculusOfVariations.YoungMeasure`:

1. **Bounded Young measures (`IsBoundedYoungMeasure`)**: defines
   `MeasureTheory.IsBoundedYoungMeasure μ ν R` as a Young measure `ν : α → Measure ℝ` with `0 ≤ R`
   and `ν x (Set.Icc (-R) R)ᶜ = 0` for `μ`-a.e. `x`. Proves monotonicity in `R`, closure under
   Dirac embeddings and continuous pushforwards, `L^∞(μ)` pairing bounds against continuous test
   functions (`IsBoundedYoungMeasure.ae_memLp_top_youngPairing`), and non-vacuity / non-tautology
   witnesses on `ℝ`.
2. **Weak-$*$ sequential precompactness (`exists_subseq_tendsto_youngMeasure_of_sigmaFinite`,
   `exists_subseq_tendsto_youngMeasure`)**: every uniformly bounded sequence of Young measures
   admits a strictly increasing subsequence converging weak-$*$ in `L^∞` against all continuous
   test functions `p : ℝ → ℝ` and all `L¹` spatial test functions `h` to a bounded Young measure
   with the same support radius `R`.
3. **Tartar's regularity characterization (`tendsto_l1loc_iff_isDirac_youngMeasure`,
   `exists_subseq_tendsto_youngMeasure_dirac`)**: a weak-$*$ Young-measure limit `ν₀` of a
   uniformly bounded sequence `u_k` is almost everywhere equal to the Dirac mass `δ_{u₀(x)}` if
   and only if `u_k → u₀` strongly in `L¹_loc(Ω)`.

## Main declarations

- `MeasureTheory.IsBoundedYoungMeasure`, `MeasureTheory.isBoundedYoungMeasure_iff`,
  `MeasureTheory.IsBoundedYoungMeasure.isYoungMeasure`,
  `MeasureTheory.IsBoundedYoungMeasure.nonneg`,
  `MeasureTheory.IsBoundedYoungMeasure.ae_measure_compl_Icc_eq_zero`,
  `MeasureTheory.IsBoundedYoungMeasure.mono`, `MeasureTheory.IsBoundedYoungMeasure.dirac`,
  `MeasureTheory.IsBoundedYoungMeasure.map`,
  `MeasureTheory.IsBoundedYoungMeasure.ae_memLp_top_youngPairing`,
  `MeasureTheory.exists_isBoundedYoungMeasure_real`,
  `MeasureTheory.exists_not_isBoundedYoungMeasure_real`
- `MeasureTheory.exists_subseq_tendsto_youngMeasure_of_sigmaFinite`,
  `MeasureTheory.exists_subseq_tendsto_youngMeasure`
- `MeasureTheory.tendsto_l1loc_iff_isDirac_youngMeasure`,
  `MeasureTheory.exists_subseq_tendsto_youngMeasure_dirac`

## References

* Evgeny Yu. Panov, *On entropy solutions of scalar conservation laws with discontinuous flux*,
  arXiv:2205.07971 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Polynomial Topology

namespace MeasureTheory

/-! ### 1. Bounded Young Measures -/

section BoundedYoungMeasure

variable {α : Type*} [MeasurableSpace α]

/-- A Young measure `ν : α → Measure ℝ` is **bounded with radius `R`** with respect to a reference
measure `μ` if `0 ≤ R` and `ν x` is supported in `[-R, R]` for `μ`-almost every `x`. -/
def IsBoundedYoungMeasure (μ : Measure α) (ν : α → Measure ℝ) (R : ℝ) : Prop :=
  IsYoungMeasure ν ∧ 0 ≤ R ∧ ∀ᵐ x ∂μ, ν x (Set.Icc (-R) R)ᶜ = 0

/-- Characterization of `IsBoundedYoungMeasure` by Young measurability, nonnegativity of the
radius, and almost-everywhere support in `[-R, R]`. -/
@[simp, grind =] theorem isBoundedYoungMeasure_iff {μ : Measure α} {ν : α → Measure ℝ} {R : ℝ} :
    IsBoundedYoungMeasure μ ν R ↔
      IsYoungMeasure ν ∧ 0 ≤ R ∧ ∀ᵐ x ∂μ, ν x (Set.Icc (-R) R)ᶜ = 0 := Iff.rfl

/-- Every bounded Young measure is a Young measure. -/
theorem IsBoundedYoungMeasure.isYoungMeasure {μ : Measure α} {ν : α → Measure ℝ} {R : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R) : IsYoungMeasure ν := hν.1

/-- The support radius of a bounded Young measure is nonnegative. -/
theorem IsBoundedYoungMeasure.nonneg {μ : Measure α} {ν : α → Measure ℝ} {R : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R) : 0 ≤ R := hν.2.1

/-- For `μ`-almost every `x`, a bounded Young measure assigns zero mass outside `[-R, R]`. -/
theorem IsBoundedYoungMeasure.ae_measure_compl_Icc_eq_zero {μ : Measure α} {ν : α → Measure ℝ}
    {R : ℝ} (hν : IsBoundedYoungMeasure μ ν R) :
    ∀ᵐ x ∂μ, ν x (Set.Icc (-R) R)ᶜ = 0 := hν.2.2

/-- For `μ`-almost every `x`, the state variable lies in `[-R, R]` `ν x`-almost everywhere. -/
theorem IsBoundedYoungMeasure.ae_mem_Icc {μ : Measure α} {ν : α → Measure ℝ} {R : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R) : ∀ᵐ x ∂μ, ∀ᵐ y ∂(ν x), y ∈ Set.Icc (-R) R :=
  hν.ae_measure_compl_Icc_eq_zero.mono fun _ hx ↦ by rwa [ae_iff]

/-- Increasing the support radius preserves `IsBoundedYoungMeasure`. -/
theorem IsBoundedYoungMeasure.mono {μ : Measure α} {ν : α → Measure ℝ} {R₁ R₂ : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R₁) (hR : R₁ ≤ R₂) : IsBoundedYoungMeasure μ ν R₂ :=
  ⟨hν.isYoungMeasure, hν.nonneg.trans hR, hν.ae_measure_compl_Icc_eq_zero.mono fun _ hx ↦
    measure_mono_null (compl_subset_compl.mpr (Set.Icc_subset_Icc (neg_le_neg hR) hR)) hx⟩

/-- Every measurable function `u : α → ℝ` bounded `μ`-almost everywhere by `R ≥ 0` induces a
bounded Dirac Young measure `x ↦ Measure.dirac (u x)`. -/
theorem IsBoundedYoungMeasure.dirac {μ : Measure α} {u : α → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : Measurable u) (hbound : ∀ᵐ x ∂μ, |u x| ≤ R) :
    IsBoundedYoungMeasure μ (fun x ↦ Measure.dirac (u x)) R :=
  ⟨isYoungMeasure_dirac hu, hR, hbound.mono fun _ hx ↦ by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact Set.indicator_of_notMem (notMem_compl_iff.mpr (abs_le.mp hx)) _⟩

/-- Pushing a bounded Young measure forward along a continuous map `b : ℝ → ℝ` bounded by `M` on
`[-R, R]` produces a bounded Young measure with radius `M`. -/
theorem IsBoundedYoungMeasure.map {μ : Measure α} {ν : α → Measure ℝ} {R M : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R) {b : ℝ → ℝ} (hb : Continuous b)
    (hbM : ∀ y ∈ Set.Icc (-R) R, |b y| ≤ M) :
    IsBoundedYoungMeasure μ (fun x ↦ (ν x).map b) M := by
  have hM : 0 ≤ M := (abs_nonneg (b 0)).trans (hbM 0 ⟨neg_nonpos.mpr hν.nonneg, hν.nonneg⟩)
  refine ⟨⟨fun x ↦ ?_, fun s hs ↦ ?_⟩, hM, ?_⟩
  · have := hν.isYoungMeasure.isProbabilityMeasure x
    exact ⟨by
      rw [Measure.map_apply hb.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  · simp_rw [Measure.map_apply hb.measurable hs]
    exact hν.isYoungMeasure.measurable_apply (hb.measurable hs)
  · filter_upwards [hν.ae_measure_compl_Icc_eq_zero] with x hx
    rw [Measure.map_apply hb.measurable measurableSet_Icc.compl]
    exact measure_mono_null (t := (Set.Icc (-R) R)ᶜ)
      (fun y hy hyIcc ↦ hy (abs_le.mp (hbM y hyIcc))) hx

/-- Change-of-variables formula for `youngPairing` under a measurable pushforward. -/
theorem youngPairing_map {σ : Measure ℝ} {b p : ℝ → ℝ} (hb : Measurable b) (hp : Continuous p) :
    youngPairing (σ.map b) p = youngPairing σ (p ∘ b) := by
  simpa only [youngPairing_apply, Function.comp_apply] using
    integral_map hb.aemeasurable hp.aestronglyMeasurable

/-- For `μ`-almost every `x`, every continuous function `p : ℝ → ℝ` is integrable against `ν x`. -/
theorem IsBoundedYoungMeasure.ae_integrable_of_continuous {μ : Measure α} {ν : α → Measure ℝ}
    {R : ℝ} (hν : IsBoundedYoungMeasure μ ν R) {p : ℝ → ℝ} (hp : Continuous p) :
    ∀ᵐ x ∂μ, Integrable p (ν x) := by
  have hbdd : BddAbove ((fun y ↦ |p y|) '' Set.Icc (-R) R) := (isCompact_Icc.image hp.abs).bddAbove
  filter_upwards [hν.ae_mem_Icc] with x hx
  have := hν.isYoungMeasure.isProbabilityMeasure x
  exact Integrable.of_bound hp.aestronglyMeasurable (sSup ((fun y ↦ |p y|) '' Set.Icc (-R) R))
    (hx.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using le_csSup hbdd ⟨y, hy, rfl⟩)

/-- If `|p y| ≤ M` for all `y ∈ [-R, R]`, then `|youngPairing (ν x) p| ≤ M` for `μ`-a.e. `x`. -/
theorem IsBoundedYoungMeasure.ae_abs_youngPairing_le {μ : Measure α} {ν : α → Measure ℝ} {R M : ℝ}
    (hν : IsBoundedYoungMeasure μ ν R) {p : ℝ → ℝ}
    (hpM : ∀ y ∈ Set.Icc (-R) R, |p y| ≤ M) :
    ∀ᵐ x ∂μ, |youngPairing (ν x) p| ≤ M := by
  filter_upwards [hν.ae_mem_Icc] with x hx
  have := hν.isYoungMeasure.isProbabilityMeasure x
  have hle := norm_integral_le_of_norm_le_const (C := M) (μ := ν x) (f := p)
    (hx.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hpM y hy)
  simpa only [youngPairing_apply, Real.norm_eq_abs, probReal_univ, mul_one] using hle

/-- For any bounded Young measure `ν` with radius `R` and any continuous test function `p : ℝ → ℝ`,
the pairing `x ↦ youngPairing (ν x) p` is strongly measurable and lies in `L^∞(μ)` with essential
supremum bounded by `sSup ((fun y ↦ |p y|) '' Set.Icc (-R) R)`. -/
theorem IsBoundedYoungMeasure.ae_memLp_top_youngPairing {μ : Measure α} {ν : α → Measure ℝ}
    {R : ℝ} (hν : IsBoundedYoungMeasure μ ν R) {p : ℝ → ℝ} (hp : Continuous p) :
    StronglyMeasurable (fun x ↦ youngPairing (ν x) p) ∧
      MemLp (fun x ↦ youngPairing (ν x) p) ⊤ μ ∧
      eLpNorm (fun x ↦ youngPairing (ν x) p) ⊤ μ ≤
        ENNReal.ofReal (sSup ((fun y ↦ |p y|) '' Set.Icc (-R) R)) := by
  have hsm := hν.isYoungMeasure.stronglyMeasurable_youngPairing hp.stronglyMeasurable
  have hbdd : BddAbove ((fun y ↦ |p y|) '' Set.Icc (-R) R) := (isCompact_Icc.image hp.abs).bddAbove
  have heLp : eLpNorm (fun x ↦ youngPairing (ν x) p) ⊤ μ ≤
      ENNReal.ofReal (sSup ((fun y ↦ |p y|) '' Set.Icc (-R) R)) := by
    rw [eLpNorm_exponent_top hsm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound ((hν.ae_abs_youngPairing_le
      (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)).mono fun _ hx ↦ by
        simpa only [Real.norm_eq_abs] using hx)
  exact ⟨hsm, memLp_top_of_bound hsm.aestronglyMeasurable
    (sSup ((fun y ↦ |p y|) '' Set.Icc (-R) R))
    ((hν.ae_abs_youngPairing_le (fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩)).mono fun _ hx ↦ by
      simpa only [Real.norm_eq_abs] using hx), heLp⟩

/-- Non-vacuity witness: `x ↦ δ_{sin x}` is a bounded Young measure on `ℝ` with radius `1`. -/
theorem exists_isBoundedYoungMeasure_real :
    ∃ ν : ℝ → Measure ℝ, IsBoundedYoungMeasure volume ν 1 :=
  ⟨fun x ↦ Measure.dirac (Real.sin x),
    IsBoundedYoungMeasure.dirac zero_le_one Real.continuous_sin.measurable
      (.of_forall Real.abs_sin_le_one)⟩

/-- Non-tautology witness: `x ↦ δ_2` is a Young measure on `ℝ` that is not bounded with radius
`1`. -/
theorem exists_not_isBoundedYoungMeasure_real :
    ∃ ν : ℝ → Measure ℝ, ¬ IsBoundedYoungMeasure volume ν 1 := by
  refine ⟨fun _ ↦ Measure.dirac (2 : ℝ), fun h ↦ ?_⟩
  have hnull := h.ae_measure_compl_Icc_eq_zero
  have hdirac : Measure.dirac (2 : ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact Set.indicator_of_mem (by norm_num) _
  have hzero : (volume : Measure ℝ) Set.univ = 0 := by
    rw [ae_iff] at hnull; convert hnull using 2; ext x; simp [hdirac]
  exact ENNReal.top_ne_zero (Real.volume_univ.symm.trans hzero)

end BoundedYoungMeasure

/-! ### 2. Internal Functional-Analytic and Approximation Helpers -/

section Helpers

private lemma integrableOn_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} {C : ℝ} (hfin : μ s < ∞) (hf : AEStronglyMeasurable f (μ.restrict s))
    (hbdd : ∀ᵐ x ∂μ.restrict s, |f x| ≤ C) : IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact Integrable.of_bound hf C (hbdd.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx)

/-- Extension by zero from `Lp ℝ 1 (μ.restrict s)` to `Lp ℝ 1 μ` as a linear isometry. -/
private noncomputable def extendByZeroToAmbient {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    Lp ℝ 1 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 1 μ where
  toLinearMap :=
    { toFun := fun f ↦
        ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
          (s.indicator (f : α → ℝ))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
          (Lp.coeFn_add f g)).trans (.of_eq (indicator_add' s _ _)))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
          (Lp.coeFn_smul c f)).trans (.of_eq (indicator_const_smul s c _))) }
  norm_map' := fun f ↦ by
    change ‖((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
      (s.indicator (f : α → ℝ))‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, ← Lp.norm_def]

private lemma coeFn_extendByZeroToAmbient {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (f : Lp ℝ 1 (μ.restrict s)) :
    (extendByZeroToAmbient μ hs f : α → ℝ) =ᵐ[μ] s.indicator (f : α → ℝ) :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f))

private lemma sum_indicator_disjoint {α : Type*} {A : ℕ → Set α} (hA : Pairwise (Disjoint on A))
    (N : ℕ) (g : α → ℝ) (x : α) :
    ∑ n ∈ Finset.range N, (A n).indicator g x = (⋃ n ∈ Finset.range N, A n).indicator g x := by
  by_cases hx : ∃ n ∈ Finset.range N, x ∈ A n
  · obtain ⟨n₀, hn₀_range, hn₀_mem⟩ := hx
    rw [Finset.sum_eq_single n₀]
    · rw [Set.indicator_of_mem hn₀_mem,
        Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨n₀, hn₀_range, hn₀_mem⟩)]
    · intro m _ hmne
      exact Set.indicator_of_notMem (fun hxm ↦ (hA hmne).le_bot ⟨hxm, hn₀_mem⟩) _
    · intro hnot; exact absurd hn₀_range hnot
  · push Not at hx
    rw [Finset.sum_eq_zero (fun n hn ↦ Set.indicator_of_notMem (hx n hn) _),
      Set.indicator_of_notMem]
    simp only [Set.mem_iUnion, not_exists]
    exact hx

private lemma coeFn_sum_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → Lp ℝ 1 μ) :
    (↑(∑ n ∈ s, f n) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ n ∈ s, (f n : α → ℝ) x := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    exact hx.trans (Pi.zero_apply x)
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ih] with x hx
    simp only [Pi.add_apply, hx, Finset.sum_cons]

private lemma tendsto_sum_extendByZero_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : ℕ → Set α} (hA_meas : ∀ n, MeasurableSet (A n)) (hA_disj : Pairwise (Disjoint on A))
    (hA_union : ⋃ n, A n = Set.univ) {h : α → ℝ} (hh : Integrable h μ) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        extendByZeroToAmbient μ (hA_meas n) ((memLp_one_iff_integrable.2 hh.restrict).toLp h))
      atTop (𝓝 ((memLp_one_iff_integrable.2 hh).toLp h)) := by
  let UN : ℕ → Set α := fun N ↦ ⋃ n ∈ Finset.range N, A n
  have hUN_meas : ∀ N, MeasurableSet (UN N) := fun N ↦
    Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hA_meas n
  have hhN_ae : ∀ N, (↑(∑ n ∈ Finset.range N,
        extendByZeroToAmbient μ (hA_meas n)
          ((memLp_one_iff_integrable.2 hh.restrict).toLp h)) : α → ℝ) =ᵐ[μ]
      (UN N).indicator h := fun N ↦ by
    have h2 : ∀ n ∈ Finset.range N,
        (extendByZeroToAmbient μ (hA_meas n)
          ((memLp_one_iff_integrable.2 hh.restrict).toLp h) : α → ℝ) =ᵐ[μ] (A n).indicator h :=
      fun n _ ↦ (coeFn_extendByZeroToAmbient μ (hA_meas n) _).trans
        ((ae_eq_restrict_iff_indicator_ae_eq (hA_meas n)).1
          (memLp_one_iff_integrable.2 hh.restrict).coeFn_toLp)
    filter_upwards [coeFn_sum_Lp (Finset.range N) _,
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).2 h2] with x hx1 hx3
    rw [hx1, Finset.sum_congr rfl fun n hn ↦ hx3 n hn, sum_indicator_disjoint hA_disj]
  have htend : Tendsto (fun N ↦ ∫ x, ‖(UN N).indicator h x - h x‖ ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * ‖h x‖)
      (fun N ↦ ((hh.indicator (hUN_meas N)).aestronglyMeasurable.sub hh.aestronglyMeasurable).norm)
      (hh.norm.const_mul 2)
      (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖(UN N).indicator h x - h x‖ ≤ ‖(UN N).indicator h x‖ + ‖h x‖ := norm_sub_le _ _
          _ ≤ ‖h x‖ + ‖h x‖ := by gcongr; exact norm_indicator_le_norm_self _ _
          _ = 2 * ‖h x‖ := by ring)
      (ae_of_all _ fun x ↦ by
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 (hA_union.symm ▸ Set.mem_univ x)
        refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
        have hxU : x ∈ UN N := Set.mem_iUnion₂.2
          ⟨n₀, Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hN), hn₀⟩
        simp [Set.indicator_of_mem hxU])
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN_eps⟩ := htend ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hae : (↑((∑ n ∈ Finset.range k,
        extendByZeroToAmbient μ (hA_meas n) ((memLp_one_iff_integrable.2 hh.restrict).toLp h)) -
      (memLp_one_iff_integrable.2 hh).toLp h) : α → ℝ) =ᵐ[μ]
      fun x ↦ (UN k).indicator h x - h x := by
    filter_upwards [Lp.coeFn_sub _ ((memLp_one_iff_integrable.2 hh).toLp h),
      hhN_ae k, (memLp_one_iff_integrable.2 hh).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hdist : dist (∑ n ∈ Finset.range k,
        extendByZeroToAmbient μ (hA_meas n) ((memLp_one_iff_integrable.2 hh.restrict).toLp h))
      ((memLp_one_iff_integrable.2 hh).toLp h) = ∫ x, ‖(UN k).indicator h x - h x‖ ∂μ := by
    have hsm : AEStronglyMeasurable (fun x ↦ (UN k).indicator h x - h x) μ :=
      (hh.indicator (hUN_meas k)).aestronglyMeasurable.sub hh.aestronglyMeasurable
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hsm,
      integral_norm_eq_lintegral_eNorm hsm]
  rw [hdist]
  have hk' := hN_eps k hk
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hk'

private lemma exists_stronglyMeasurable_of_strongDual_L1_disjoint {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : ℕ → Set α} (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_disj : Pairwise (Disjoint on A)) (hA_union : ⋃ n, A n = Set.univ)
    (hA_fin : ∀ n, IsFiniteMeasure (μ.restrict (A n))) (Λ : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃ w : α → ℝ, StronglyMeasurable w ∧ (∀ᵐ x ∂μ, |w x| ≤ ‖Λ‖) ∧
      ∀ (h : α → ℝ) (hh : Integrable h μ),
        Λ ((memLp_one_iff_integrable.2 hh).toLp h) = ∫ x, w x * h x ∂μ := by
  have hpiece : ∀ n, ∃ wn : α → ℝ, StronglyMeasurable wn ∧
      (∀ᵐ x ∂μ.restrict (A n), |wn x| ≤ ‖Λ‖) ∧
      ∀ (h : α → ℝ) (hh : Integrable h μ),
        Λ (extendByZeroToAmbient μ (hA_meas n) ((memLp_one_iff_integrable.2 hh.restrict).toLp h)) =
          ∫ x in A n, wn x * h x ∂μ := fun n ↦ by
    have : IsFiniteMeasure (μ.restrict (A n)) := hA_fin n
    let Λn := Λ.comp (extendByZeroToAmbient μ (hA_meas n)).toContinuousLinearMap
    have hΛn_norm : ‖Λn‖ ≤ ‖Λ‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left
          (extendByZeroToAmbient μ (hA_meas n)).norm_toContinuousLinearMap_le
          (norm_nonneg Λ)).trans_eq (mul_one _))
    let W := (MeasureTheory.Lp.dualEquiv ℝ (μ.restrict (A n)) ⊤ 1 ENNReal.one_ne_top).symm Λn
    let wn := (Lp.aestronglyMeasurable W).mk W
    have hwn_ae : wn =ᵐ[μ.restrict (A n)] (W : α → ℝ) := (Lp.aestronglyMeasurable W).ae_eq_mk.symm
    refine ⟨wn, (Lp.aestronglyMeasurable W).stronglyMeasurable_mk, ?_, fun h hh ↦ ?_⟩
    · have hW_eLp : eLpNorm (W : α → ℝ) ⊤ (μ.restrict (A n)) ≤ ENNReal.ofReal ‖Λ‖ := by
        rw [← MeasureTheory.Lp.eNorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (((MeasureTheory.Lp.dualEquiv ℝ (μ.restrict (A n)) ⊤ 1
            ENNReal.one_ne_top).symm.norm_map Λn).trans_le hΛn_norm)
      filter_upwards [hwn_ae, ae_le_eLpNormEssSup (f := (W : α → ℝ)) (μ := μ.restrict (A n))]
        with x hx hle
      rw [hx]
      have hle' : ‖(W : α → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖Λ‖ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable W)] at hle; exact hle.trans hW_eLp
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg Λ), Real.norm_eq_abs] at hle'
    · change Λn ((memLp_one_iff_integrable.2 hh.restrict).toLp h) = _
      rw [← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ⊤) ENNReal.one_ne_top Λn]
      refine integral_congr_ae ?_
      filter_upwards [hwn_ae, (memLp_one_iff_integrable.2 hh.restrict).coeFn_toLp] with x hxw hxh
      rw [← hxw, hxh]
  choose wn hwn_sm hwn_bdd hwn_int using hpiece
  classical
  have hmem : ∀ x : α, ∃ n, x ∈ A n := fun x ↦ Set.mem_iUnion.1 (hA_union.symm ▸ Set.mem_univ x)
  let w : α → ℝ := fun x ↦ wn (Nat.find (hmem x)) x
  have hw_eq_on : ∀ (n : ℕ) {x : α}, x ∈ A n → w x = wn n x := fun n x hx ↦ by
    have hfind : Nat.find (hmem x) = n := by
      by_contra hne
      exact (hA_disj hne).le_bot ⟨Nat.find_spec (hmem x), hx⟩
    simp only [w, hfind]
  have hw_sm : StronglyMeasurable w := by
    refine Measurable.stronglyMeasurable fun s hs ↦ ?_
    have hpre : w ⁻¹' s = ⋃ n, A n ∩ wn n ⁻¹' s := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn, hx⟩ ↦ by rwa [hw_eq_on n hn]⟩
      obtain ⟨n, hn⟩ := hmem x
      exact ⟨n, hn, by rwa [← hw_eq_on n hn]⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦ (hA_meas n).inter ((hwn_sm n).measurable hs)
  have hw_bdd : ∀ᵐ x ∂μ, |w x| ≤ ‖Λ‖ := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ n : ℕ, {x | x ∈ A n ∧ ¬|wn n x| ≤ ‖Λ‖}) (fun x hx ↦ ?_)
      (measure_iUnion_null fun n : ℕ ↦ ?_)
    · obtain ⟨n, hn⟩ := hmem x
      exact Set.mem_iUnion.2 ⟨n, hn, by simpa [hw_eq_on n hn] using hx⟩
    · have hnull := hwn_bdd n
      rw [ae_restrict_iff' (hA_meas n), ae_iff] at hnull
      convert hnull using 2; ext x; simp
  refine ⟨w, hw_sm, hw_bdd, fun h hh ↦ ?_⟩
  have hwh_int : Integrable (fun x ↦ w x * h x) μ := by
    refine (hh.norm.const_mul ‖Λ‖).mono' (hw_sm.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [hw_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hΛ_lim : Tendsto (fun N ↦ Λ (∑ n ∈ Finset.range N, extendByZeroToAmbient μ (hA_meas n)
        ((memLp_one_iff_integrable.2 hh.restrict).toLp h))) atTop
      (𝓝 (Λ ((memLp_one_iff_integrable.2 hh).toLp h))) :=
    (Λ.continuous.tendsto _).comp (tendsto_sum_extendByZero_L1 hA_meas hA_disj hA_union hh)
  have hΛ_eq : ∀ N, Λ (∑ n ∈ Finset.range N, extendByZeroToAmbient μ (hA_meas n)
        ((memLp_one_iff_integrable.2 hh.restrict).toLp h)) =
      ∫ x, (⋃ n ∈ Finset.range N, A n).indicator (fun y ↦ w y * h y) x ∂μ := fun N ↦ by
    rw [map_sum]
    have hsum : ∑ n ∈ Finset.range N, Λ (extendByZeroToAmbient μ (hA_meas n)
          ((memLp_one_iff_integrable.2 hh.restrict).toLp h)) =
        ∑ n ∈ Finset.range N, ∫ x, (A n).indicator (fun y ↦ w y * h y) x ∂μ :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [hwn_int n h hh, integral_indicator (hA_meas n)]
        exact integral_congr_ae ((ae_restrict_mem (hA_meas n)).mono fun x hx ↦ by
          dsimp only; rw [hw_eq_on n hx])
    rw [hsum, ← integral_finsetSum _ (fun n _ ↦ hwh_int.indicator (hA_meas n))]
    congr 1; ext x; exact sum_indicator_disjoint hA_disj N (fun y ↦ w y * h y) x
  have hint_lim : Tendsto (fun N ↦ ∫ x, (⋃ n ∈ Finset.range N, A n).indicator
      (fun y ↦ w y * h y) x ∂μ) atTop (𝓝 (∫ x, w x * h x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x * h x‖)
      (fun N ↦ hwh_int.aestronglyMeasurable.indicator
        (Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hA_meas n))
      hwh_int.norm (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun x ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := hmem x
    refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN ↦ ?_
    exact Set.indicator_of_mem (Set.mem_iUnion₂.2
      ⟨n₀, Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hN), hn₀⟩) _
  simp_rw [hΛ_eq] at hΛ_lim
  exact tendsto_nhds_unique hΛ_lim hint_lim

/-- On any `σ`-finite measure space `(α, μ)`, every continuous linear functional
`Λ : StrongDual ℝ (Lp ℝ 1 μ)` is represented by a strongly measurable function `w : α → ℝ` with
`∀ᵐ x ∂μ, |w x| ≤ ‖Λ‖` via `Λ (h.toLp) = ∫ x, w x * h x ∂μ` for all `h ∈ L¹(μ)`. -/
private lemma exists_stronglyMeasurable_of_strongDual_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] (Λ : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃ w : α → ℝ, StronglyMeasurable w ∧ (∀ᵐ x ∂μ, |w x| ≤ ‖Λ‖) ∧
      ∀ (h : α → ℝ) (hh : Integrable h μ),
        Λ ((memLp_one_iff_integrable.2 hh).toLp h) = ∫ x, w x * h x ∂μ :=
  exists_stronglyMeasurable_of_strongDual_L1_disjoint
    (MeasurableSet.disjointed μ.toFiniteSpanningSetsIn.set_mem)
    (disjoint_disjointed μ.toFiniteSpanningSetsIn.set)
    (by rw [iUnion_disjointed, μ.toFiniteSpanningSetsIn.spanning])
    (fun n ↦ ⟨by rw [Measure.restrict_apply_univ]
                 exact (measure_mono (disjointed_subset _ n)).trans_lt
                   (μ.toFiniteSpanningSetsIn.finite n)⟩)
    Λ

/-- On a `σ`-finite measure space, an essentially bounded strongly measurable function whose
set integrals over all finite-measure measurable sets are nonnegative is nonnegative a.e. -/
private lemma ae_nonneg_of_forall_setIntegral_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f : α → ℝ} {C : ℝ} (hf : StronglyMeasurable f)
    (hbdd : ∀ᵐ x ∂μ, |f x| ≤ C)
    (hnonneg : ∀ s : Set α, MeasurableSet s → μ s < ∞ → 0 ≤ ∫ x in s, f x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  let S := μ.toFiniteSpanningSetsIn
  have hnull : ∀ n, μ (S.set n ∩ {x | f x < 0}) = 0 := fun n ↦ by
    set A := S.set n ∩ {x | f x < 0}
    have hAm : MeasurableSet A :=
      (S.set_mem n).inter (measurableSet_lt hf.measurable measurable_const)
    have hAfin : μ A < ∞ := (measure_mono Set.inter_subset_left).trans_lt (S.finite n)
    have hhint : IntegrableOn f A μ :=
      integrableOn_of_ae_abs_le hAfin hf.aestronglyMeasurable (ae_restrict_of_ae hbdd)
    by_contra hne
    have hneg_pos : 0 < ∫ x in A, (-f x) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hAm).mono fun _ hx ↦ neg_nonneg.2 hx.2.le) hhint.neg).2 ?_
      have hsub : A ⊆ Function.support (fun x ↦ -f x) := fun _ hx ↦ by
        simp only [Function.mem_support, neg_ne_zero]; exact ne_of_lt hx.2
      exact (pos_iff_ne_zero.2 hne).trans_le
        (by rw [← Measure.restrict_apply_self]; exact measure_mono hsub)
    rw [integral_neg] at hneg_pos
    linarith [hnonneg A hAm hAfin]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull)
  simp only [Set.mem_ofPred_eq, not_le] at hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (S.spanning.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion.2 ⟨n, hn, hx⟩

/-- On a `σ`-finite measure space, two essentially bounded strongly measurable functions with equal
set integrals over all finite-measure measurable sets are equal `μ`-almost everywhere. -/
private lemma ae_eq_of_forall_setIntegral_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {f g : α → ℝ} {C : ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) (hf_bdd : ∀ᵐ x ∂μ, |f x| ≤ C) (hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ C)
    (heq : ∀ s : Set α, MeasurableSet s → μ s < ∞ → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    f =ᵐ[μ] g := by
  have hdiff : ∀ (u v : α → ℝ), StronglyMeasurable u → StronglyMeasurable v →
      (∀ᵐ x ∂μ, |u x| ≤ C) → (∀ᵐ x ∂μ, |v x| ≤ C) →
      (∀ s : Set α, MeasurableSet s → μ s < ∞ → ∫ x in s, u x ∂μ = ∫ x in s, v x ∂μ) →
      ∀ᵐ x ∂μ, 0 ≤ u x - v x := fun u v hu hv hub hvb huv ↦
    ae_nonneg_of_forall_setIntegral_nonneg (C := 2 * C) (hu.sub hv)
      (by filter_upwards [hub, hvb] with x h1 h2; linarith [abs_sub (u x) (v x)])
      fun s hs hfin ↦ by
        rw [integral_sub
          (integrableOn_of_ae_abs_le hfin hu.aestronglyMeasurable (ae_restrict_of_ae hub))
          (integrableOn_of_ae_abs_le hfin hv.aestronglyMeasurable (ae_restrict_of_ae hvb)),
          huv s hs hfin, sub_self]
  filter_upwards [hdiff f g hf hg hf_bdd hg_bdd heq,
    hdiff g f hg hf hg_bdd hf_bdd (fun s hs hfin ↦ (heq s hs hfin).symm)] with x h1 h2
  linarith

/-- Cantor diagonal extraction: given a countable family of sequences in topological spaces `X m`
such that every subsequence has a further convergent subsequence in coordinate `m`, there is a
single strictly increasing subsequence converging in all coordinates simultaneously. -/
private lemma exists_subseq_diagonal {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)]
    (f : ∀ m, ℕ → X m)
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (θ : ℕ → ℕ) (L : X m), StrictMono θ ∧ Tendsto (fun k ↦ f m (ψ (θ k))) atTop (𝓝 L)) :
    ∃ (φ : ℕ → ℕ) (L : ∀ m, X m), StrictMono φ ∧
      ∀ m, Tendsto (fun k ↦ f m (φ k)) atTop (𝓝 (L m)) := by
  let step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} := fun m prev ↦
    ⟨prev.val ∘ (hstep m prev.val prev.property).choose,
      prev.property.comp (hstep m prev.val prev.property).choose_spec.choose_spec.1⟩
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec ⟨id, strictMono_id⟩ step m
  have htower_step : ∀ m, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (tower (m + 1)).val = (tower m).val ∘ θ :=
    fun m ↦ ⟨(hstep m (tower m).val (tower m).property).choose,
      (hstep m (tower m).val (tower m).property).choose_spec.choose_spec.1, rfl⟩
  have htower_le : ∀ m n, m ≤ n → ∃ θ : ℕ →
      ℕ, StrictMono θ ∧ (tower n).val = (tower m).val ∘ θ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step _ ih =>
      obtain ⟨θ₁, hθ₁, heq₁⟩ := ih
      obtain ⟨θ₂, hθ₂, heq₂⟩ := htower_step _
      exact ⟨θ₁ ∘ θ₂, hθ₁.comp hθ₂, by rw [heq₂, heq₁]; rfl⟩
  let φ : ℕ → ℕ := fun k ↦ (tower k).val k
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨θ, hθ, heq⟩ := htower_step k
    change (tower k).val k < (tower (k + 1)).val (k + 1)
    rw [heq, Function.comp_apply]
    exact (tower k).property (lt_of_lt_of_le (Nat.lt_succ_self k) (hθ.id_le (k + 1)))
  let L : ∀ m, X m := fun m ↦ (hstep m (tower m).val (tower m).property).choose_spec.choose
  have hL : ∀ m, Tendsto (fun k ↦ f m ((tower (m + 1)).val k)) atTop (𝓝 (L m)) := fun m ↦
    (hstep m (tower m).val (tower m).property).choose_spec.choose_spec.2
  refine ⟨φ, L, hφ_strict, fun m ↦ ?_⟩
  rw [← tendsto_add_atTop_iff_nat (m + 1)]
  have hex : ∀ k, ∃ j, φ (k + (m + 1)) = (tower (m + 1)).val j := fun k ↦ by
    obtain ⟨θ, _, heq⟩ := htower_le (m + 1) (k + (m + 1)) (Nat.le_add_left _ _)
    exact ⟨θ (k + (m + 1)), by simp [φ, heq]⟩
  choose ρ hρ using hex
  have hρ_strict : StrictMono ρ := fun a b hab ↦
    (tower (m + 1)).property.lt_iff_lt.1
      (by rw [← hρ a, ← hρ b]; exact hφ_strict (Nat.add_lt_add_right hab (m + 1)))
  have heq : (fun k ↦ f m (φ (k + (m + 1)))) = fun k ↦ f m ((tower (m + 1)).val (ρ k)) :=
    funext fun k ↦ congrArg (f m) (hρ k)
  rw [heq]
  exact (hL m).comp hρ_strict.tendsto_atTop

/-- Evaluates a rational polynomial `Q : ℚ[X]` as a real function `ℝ → ℝ`. -/
private noncomputable def evalRatPoly (Q : ℚ[X]) (y : ℝ) : ℝ :=
  Polynomial.eval y (Q.map (Rat.castHom ℝ))

private lemma continuous_evalRatPoly (Q : ℚ[X]) : Continuous (evalRatPoly Q) :=
  (Q.map (Rat.castHom ℝ)).continuous

private lemma evalRatPoly_add (Q₁ Q₂ : ℚ[X]) (y : ℝ) :
    evalRatPoly (Q₁ + Q₂) y = evalRatPoly Q₁ y + evalRatPoly Q₂ y := by
  simp [evalRatPoly, Polynomial.map_add, Polynomial.eval_add]

private lemma evalRatPoly_sub (Q₁ Q₂ : ℚ[X]) (y : ℝ) :
    evalRatPoly (Q₁ - Q₂) y = evalRatPoly Q₁ y - evalRatPoly Q₂ y := by
  simp [evalRatPoly, Polynomial.map_sub, Polynomial.eval_sub]

private lemma evalRatPoly_smul (q : ℚ) (Q : ℚ[X]) (y : ℝ) :
    evalRatPoly (q • Q) y = (q : ℝ) * evalRatPoly Q y := by
  simp [evalRatPoly, Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]

private lemma evalRatPoly_one (y : ℝ) : evalRatPoly 1 y = 1 := by simp [evalRatPoly]

private lemma evalRatPoly_C (q : ℚ) (y : ℝ) : evalRatPoly (Polynomial.C q) y = (q : ℝ) := by
  simp [evalRatPoly]

private lemma countable_ratPoly : Countable ℚ[X] := by
  refine Function.Injective.countable (f := fun Q : ℚ[X] ↦
    Finsupp.mk Q.support Q.coeff fun _ ↦ Polynomial.mem_support_iff) ?_
  intro Q₁ Q₂ h
  ext n
  exact congrArg (fun f : ℕ →₀ ℚ ↦ f n) h

/-- Uniform Weierstrass approximation on `[-R, R]` by polynomials with rational coefficients. -/
private lemma exists_ratPoly_near_of_continuousOn (R : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-R) R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℚ[X], ∀ y ∈ Set.Icc (-R) R, |evalRatPoly Q y - f y| < ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf (ε / 2) (half_pos hε)
  set N := P.natDegree + 1
  set B : ℝ := max R 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hB_ge : 1 ≤ B := le_max_right R 1
  set δ : ℝ := ε / (2 * (N : ℝ) * B ^ N)
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _); positivity
  have hrat : ∀ i : Fin N, ∃ q : ℚ, |(q : ℝ) - P.coeff i| < δ := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (P.coeff i) hδ_pos)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let Q : ℚ[X] := ∑ i : Fin N, Polynomial.monomial (i : ℕ) (q i)
  refine ⟨Q, fun y hy ↦ ?_⟩
  have hy_abs : |y| ≤ B := (abs_le.2 hy).trans (le_max_left R 1)
  have hQ_eval : evalRatPoly Q y = ∑ i : Fin N, (q i : ℝ) * y ^ (i : ℕ) := by
    simp only [evalRatPoly, Q, Polynomial.map_sum, Polynomial.map_monomial]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.eval_monomial]
  have hP_eval : P.eval y = ∑ i : Fin N, P.coeff i * y ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i ↦ P.coeff i * y ^ i) N]
  have hdiff : |evalRatPoly Q y - P.eval y| < ε / 2 := by
    rw [hQ_eval, hP_eval, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin N, ((q i : ℝ) * y ^ (i : ℕ) - P.coeff i * y ^ (i : ℕ))|
        ≤ ∑ i : Fin N, |(q i : ℝ) * y ^ (i : ℕ) - P.coeff i * y ^ (i : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |(q i : ℝ) - P.coeff i| * |y| ^ (i : ℕ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, abs_mul, abs_pow]
      _ < ∑ _i : Fin N, δ * B ^ N := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          have hpow : |y| ^ (i : ℕ) ≤ B ^ N :=
            (pow_le_pow_left₀ (abs_nonneg y) hy_abs (i : ℕ)).trans
              (pow_le_pow_right₀ hB_ge i.isLt.le)
          exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_right (hq i) (pow_pos hB_pos N))
      _ = ε / 2 := by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
          have hBN_ne : B ^ N ≠ 0 := (pow_pos hB_pos N).ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          field_simp
  calc |evalRatPoly Q y - f y| = |(evalRatPoly Q y - P.eval y) + (P.eval y - f y)| := by ring_nf
    _ ≤ |evalRatPoly Q y - P.eval y| + |P.eval y - f y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff (hP y hy)
    _ = ε := add_halves ε

/-- Supremum of `|f|` on `[-R, R]`. -/
private noncomputable def supOnIcc (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun y ↦ |f y|) '' Set.Icc (-R) R)

private lemma supOnIcc_nonneg {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-R) R)) : 0 ≤ supOnIcc R f :=
  (abs_nonneg (f 0)).trans <| le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
    ⟨0, ⟨neg_nonpos.mpr hR, hR⟩, rfl⟩

private lemma supOnIcc_le {R M : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hfM : ∀ y ∈ Set.Icc (-R) R, |f y| ≤ M) : supOnIcc R f ≤ M :=
  csSup_le ⟨|f 0|, 0, ⟨neg_nonpos.mpr hR, hR⟩, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hfM y hy)

/-- Given a positive normalized `ℚ`-linear functional `ℓ : ℚ[X] → ℝ` bounded by the sup-norm on
`[-R, R]`, Riesz–Markov–Kakutani yields a probability measure `σ` on `ℝ` supported in `[-R, R]`
whose pairing against every rational polynomial `Q` equals `ℓ Q`. -/
private lemma exists_probMeasure_of_ratPoly_functional {R : ℝ} (hR : 0 ≤ R) (ℓ : ℚ[X] → ℝ)
    (hadd : ∀ Q₁ Q₂, ℓ (Q₁ + Q₂) = ℓ Q₁ + ℓ Q₂)
    (hsmul : ∀ (q : ℚ) (Q : ℚ[X]), ℓ (q • Q) = (q : ℝ) * ℓ Q)
    (hone : ℓ 1 = 1)
    (hpos : ∀ Q : ℚ[X], (∀ y ∈ Set.Icc (-R) R, 0 ≤ evalRatPoly Q y) → 0 ≤ ℓ Q)
    (hbdd : ∀ Q : ℚ[X], |ℓ Q| ≤ supOnIcc R (evalRatPoly Q)) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Set.Icc (-R) R)ᶜ = 0 ∧
      ∀ Q : ℚ[X], youngPairing σ (evalRatPoly Q) = ℓ Q := by
  let toC : ℚ[X] → C(Set.Icc (-R) R, ℝ) := fun Q ↦
    ⟨fun y ↦ evalRatPoly Q y.val, (continuous_evalRatPoly Q).comp continuous_subtypeVal⟩
  have htoC_add : ∀ Q₁ Q₂, toC (Q₁ + Q₂) = toC Q₁ + toC Q₂ := fun Q₁ Q₂ ↦ by
    ext y; exact evalRatPoly_add Q₁ Q₂ y.val
  have htoC_smul : ∀ (q : ℚ) (Q : ℚ[X]), toC (q • Q) = (q : ℝ) • toC Q := fun q Q ↦ by
    ext y; exact evalRatPoly_smul q Q y.val
  have hsub : ∀ Q₁ Q₂, ℓ (Q₁ - Q₂) = ℓ Q₁ - ℓ Q₂ := fun Q₁ Q₂ ↦ by
    have hneg : ℓ (-Q₂) = -ℓ Q₂ := by simpa using hsmul (-1) Q₂
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  have hlip : ∀ Q₁ Q₂, |ℓ Q₁ - ℓ Q₂| ≤ ‖toC Q₁ - toC Q₂‖ := fun Q₁ Q₂ ↦ by
    rw [← hsub]
    refine (hbdd (Q₁ - Q₂)).trans (supOnIcc_le hR fun y hy ↦ ?_)
    simpa only [toC, sub_apply, ContinuousMap.coe_mk, Real.norm_eq_abs,
      evalRatPoly_sub] using ContinuousMap.norm_coe_le_norm (toC Q₁ - toC Q₂) ⟨y, hy⟩
  have hseq_approx : ∀ f : C(Set.Icc (-R) R, ℝ),
      ∃ Qs : ℕ → ℚ[X], Tendsto (fun n ↦ toC (Qs n)) atTop (𝓝 f) := by
    intro f
    let fext : ℝ → ℝ := fun y ↦ f ⟨max (-R) (min R y),
      ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩⟩
    have hfext : ContinuousOn fext (Set.Icc (-R) R) :=
      (f.continuous.comp (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn
    have hstep : ∀ n : ℕ, ∃ Q : ℚ[X], ‖toC Q - f‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨Q, hQ⟩ := exists_ratPoly_near_of_continuousOn R hfext
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      refine ⟨Q, (ContinuousMap.norm_lt_iff _ (by positivity)).2 fun y ↦ ?_⟩
      have hclamp : fext y.val = f y := by
        simp only [fext]; congr 1
        exact Subtype.ext (by simp [min_eq_right y.property.2, max_eq_right y.property.1])
      simpa only [toC, sub_apply, ContinuousMap.coe_mk, Real.norm_eq_abs, hclamp]
        using hQ y.val y.property
    choose Qs hQs using hstep
    refine ⟨Qs, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hQs n).trans ?_
    rw [div_lt_iff₀ (by positivity)]
    have hlt : 1 / ε < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    linarith [(div_lt_iff₀ hε).1 hlt]
  have hex_lim : ∀ f : C(Set.Icc (-R) R, ℝ),
      ∃ L : ℝ, ∀ Qs : ℕ → ℚ[X], Tendsto (fun n ↦ toC (Qs n)) atTop (𝓝 f) →
        Tendsto (fun n ↦ ℓ (Qs n)) atTop (𝓝 L) := by
    intro f
    obtain ⟨Qs₀, hQs₀⟩ := hseq_approx f
    have hcauchy : CauchySeq (fun n ↦ ℓ (Qs₀ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hQs₀.cauchySeq ε hε
      exact ⟨N, fun m hm n hn ↦ (hlip _ _).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, fun Qs hQs ↦ ?_⟩
    have hsub0 : Tendsto (fun n ↦ ℓ (Qs n) - ℓ (Qs₀ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hlip (Qs n) (Qs₀ n)) ?_
      simpa only [sub_self, norm_zero] using (hQs.sub hQs₀).norm
    simpa only [sub_add_cancel, zero_add] using hsub0.add hL
  choose Lfun hLfun using hex_lim
  have hLfun_poly : ∀ Q : ℚ[X], Lfun (toC Q) = ℓ Q := fun Q ↦
    tendsto_nhds_unique (hLfun (toC Q) (fun _ ↦ Q) tendsto_const_nhds) tendsto_const_nhds
  have hLfun_add : ∀ f g : C(Set.Icc (-R) R, ℝ), Lfun (f + g) = Lfun f + Lfun g := fun f g ↦ by
    obtain ⟨Qf, hQf⟩ := hseq_approx f
    obtain ⟨Qg, hQg⟩ := hseq_approx g
    have hsum : Tendsto (fun n ↦ toC (Qf n + Qg n)) atTop (𝓝 (f + g)) := by
      simp_rw [htoC_add]; exact hQf.add hQg
    have h1 := hLfun (f + g) (fun n ↦ Qf n + Qg n) hsum
    simp_rw [hadd] at h1
    exact tendsto_nhds_unique h1 ((hLfun f Qf hQf).add (hLfun g Qg hQg))
  have hLfun_smul : ∀ (c : ℝ) (f : C(Set.Icc (-R) R, ℝ)), Lfun (c • f) = c * Lfun f := fun c f ↦ by
    obtain ⟨Qf, hQf⟩ := hseq_approx f
    have hqc : ∀ n : ℕ, ∃ q : ℚ, |(q : ℝ) - c| < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (sub_lt_self c (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose qc hqc using hqc
    have hqc_tend : Tendsto (fun n ↦ (qc n : ℝ)) atTop (𝓝 c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ (hqc n).trans ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / ε < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      linarith [(div_lt_iff₀ hε).1 hlt]
    have hsm : Tendsto (fun n ↦ toC (qc n • Qf n)) atTop (𝓝 (c • f)) := by
      simp_rw [htoC_smul]; exact hqc_tend.smul hQf
    have h1 := hLfun (c • f) (fun n ↦ qc n • Qf n) hsm
    simp_rw [hsmul] at h1
    exact tendsto_nhds_unique h1 (hqc_tend.mul (hLfun f Qf hQf))
  have hLfun_one : Lfun (1 : C(Set.Icc (-R) R, ℝ)) = 1 := by
    have heq : (1 : C(Set.Icc (-R) R, ℝ)) = toC 1 := by ext y; simp [toC, evalRatPoly_one]
    rw [heq, hLfun_poly 1, hone]
  have hLfun_pos : ∀ f : C(Set.Icc (-R) R, ℝ), 0 ≤ f → 0 ≤ Lfun f := fun f hf ↦ by
    obtain ⟨Qf, hQf⟩ := hseq_approx f
    have hge_neg : ∀ ε : ℚ, 0 < ε → -(ε : ℝ) ≤ Lfun f := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hQf (ε : ℝ) (Rat.cast_pos.2 hε)
      have hC_val : ℓ (Polynomial.C ε) = (ε : ℝ) := by
        rw [show Polynomial.C ε = ε • (1 : ℚ[X]) by simp [Polynomial.smul_eq_C_mul],
          hsmul, hone, mul_one]
      refine ge_of_tendsto (hLfun f Qf hQf) (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hnonneg : 0 ≤ ℓ (Qf n + Polynomial.C ε) := hpos _ fun y hy ↦ by
        rw [evalRatPoly_add, evalRatPoly_C]
        have hdist : |evalRatPoly (Qf n) y - f ⟨y, hy⟩| < (ε : ℝ) :=
          (ContinuousMap.norm_coe_le_norm (toC (Qf n) - f) ⟨y, hy⟩).trans_lt
            (by simpa [dist_eq_norm] using hN n hn)
        have h0 : 0 ≤ f ⟨y, hy⟩ := hf ⟨y, hy⟩
        linarith [(abs_lt.1 hdist).1]
      rw [hadd, hC_val] at hnonneg
      linarith
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (neg_pos.2 hlt)
    linarith [hge_neg ε (Rat.cast_pos.1 hε1)]
  let L : C(Set.Icc (-R) R, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Lfun, map_add' := hLfun_add, map_smul' := fun c f ↦ hLfun_smul c f }
  have hL1 : 0 < L 1 := by change 0 < Lfun 1; rw [hLfun_one]; exact zero_lt_one
  obtain ⟨σ₀, hσ₀_prob, -, hσ₀_eq⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L hL1 hLfun_pos
  have : IsProbabilityMeasure σ₀ := hσ₀_prob
  let σ : Measure ℝ := σ₀.map Subtype.val
  refine ⟨σ,
    ⟨by rw [Measure.map_apply continuous_subtypeVal.measurable MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩,
    ?_, fun Q ↦ ?_⟩
  · rw [Measure.map_apply continuous_subtypeVal.measurable measurableSet_Icc.compl]
    have hempty : ((Subtype.val : Set.Icc (-R) R → ℝ) ⁻¹' (Set.Icc (-R) R)ᶜ) = ∅ := by ext y; simp
    rw [hempty, measure_empty]
  · rw [youngPairing_apply,
      integral_map continuous_subtypeVal.measurable.aemeasurable
        (continuous_evalRatPoly Q).aestronglyMeasurable]
    have h1 := hσ₀_eq (toC Q)
    change ∫ y : Set.Icc (-R) R, toC Q y ∂σ₀ = Lfun (toC Q) / Lfun 1 at h1
    rw [hLfun_one, div_one, hLfun_poly Q] at h1
    exact h1

/-- If `ν : α → Measure ℝ` consists of probability measures such that `x ↦ youngPairing (ν x) p`
is measurable for every continuous `p : ℝ → ℝ`, then `ν` is a Young measure. -/
private lemma isYoungMeasure_of_measurable_youngPairing_continuous {α : Type*} [MeasurableSpace α]
    {ν : α → Measure ℝ} (hprob : ∀ x, IsProbabilityMeasure (ν x))
    (hpair : ∀ p : ℝ → ℝ, Continuous p → Measurable (fun x ↦ youngPairing (ν x) p)) :
    IsYoungMeasure ν := by
  refine ⟨hprob, fun s hs ↦ ?_⟩
  have hIic : ∀ a : ℝ, Measurable (fun x ↦ ν x (Set.Iic a)) := fun a ↦ by
    let fn : ℕ → ℝ → ℝ := fun n y ↦ max 0 (min 1 (1 - ((n : ℝ) + 1) * (y - a)))
    have hfn_cont : ∀ n, Continuous (fn n) := fun n ↦
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))))
    have hfn_lim : ∀ y : ℝ, Tendsto (fun n ↦ fn n y) atTop (𝓝 ((Set.Iic a).indicator 1 y)) := by
      intro y
      by_cases hy : y ≤ a
      · have hconst : ∀ n, fn n y = 1 := fun n ↦ by
          have : 1 ≤ 1 - ((n : ℝ) + 1) * (y - a) := by
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
              (sub_nonpos.2 hy)]
          simp [fn, min_eq_left this]
        simp_rw [hconst, Set.indicator_of_mem (Set.mem_Iic.2 hy), Pi.one_apply]
        exact tendsto_const_nhds
      · push Not at hy
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - a))
        rw [Set.indicator_of_notMem (notMem_Iic.2 hy)]
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hpos : 0 < y - a := sub_pos.2 hy
        have hlt : 1 / (y - a) < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        have hle0 : 1 - ((n : ℝ) + 1) * (y - a) ≤ 0 := by linarith [(div_lt_iff₀ hpos).1 hlt]
        exact max_eq_left ((min_le_right _ _).trans hle0)
    have hreal_lim : ∀ x : α, Tendsto (fun n ↦ youngPairing (ν x) (fn n)) atTop
        (𝓝 ((ν x (Set.Iic a)).toReal)) := fun x ↦ by
      have := hprob x
      rw [show (ν x (Set.Iic a)).toReal = ∫ y, (Set.Iic a).indicator (1 : ℝ → ℝ) y ∂(ν x) by
        rw [integral_indicator_one measurableSet_Iic, Measure.real]]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hfn_cont n).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
        (ae_of_all _ hfn_lim)
    have heq : (fun x ↦ ν x (Set.Iic a)) = fun x ↦ ENNReal.ofReal ((ν x (Set.Iic a)).toReal) := by
      ext x; have := hprob x; exact (ENNReal.ofReal_toReal (measure_ne_top (ν x) _)).symm
    rw [heq]
    exact (measurable_of_tendsto_metrizable (fun n ↦ hpair (fn n) (hfn_cont n))
      (tendsto_pi_nhds.2 hreal_lim)).ennreal_ofReal
  refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ Measurable (fun x ↦ ν x s))
    (s := {t : Set ℝ | ∃ a : ℝ, t = Set.Iic a}) ?_ ?_ ?_ ?_ ?_ ?_ s hs
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic]
    congr 1; ext t; simp [eq_comm]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨min a b, by rw [Set.Iic_inter_Iic]⟩
  · simp only [measure_empty]; exact measurable_const
  · rintro _ ⟨a, rfl⟩; exact hIic a
  · intro t ht htm
    have heq : (fun x ↦ ν x tᶜ) = fun x ↦ 1 - ν x t := by
      ext x; have := hprob x; exact prob_compl_eq_one_sub ht
    rw [heq]; exact measurable_const.sub htm
  · intro f hdisj hfm hmeas
    have heq : (fun x ↦ ν x (⋃ n, f n)) = fun x ↦ ∑' n, ν x (f n) := by
      ext x; exact measure_iUnion hdisj hfm
    rw [heq]; exact Measurable.tsum hmeas

end Helpers

/-! ### 3. Weak-Star Sequential Precompactness of Bounded Young Measures -/

section WeakStarCompactness

private lemma exists_subseq_ratPoly_weakStar_limits {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ] {R : ℝ}
    {ν : ℕ → α → Measure ℝ} (hν : ∀ k, IsBoundedYoungMeasure μ (ν k) R) :
    ∃ (φ : ℕ → ℕ) (w : ℚ[X] → α → ℝ),
      StrictMono φ ∧ (∀ Q, StronglyMeasurable (w Q)) ∧
      (∀ Q, ∀ᵐ x ∂μ, |w Q x| ≤ supOnIcc R (evalRatPoly Q)) ∧
      ∀ (Q : ℚ[X]) (h : α → ℝ), Integrable h μ →
        Tendsto (fun k ↦ ∫ x, youngPairing (ν (φ k) x) (evalRatPoly Q) * h x ∂μ)
          atTop (𝓝 (∫ x, w Q x * h x ∂μ)) := by
  have hR : 0 ≤ R := (hν 0).nonneg
  have : Countable ℚ[X] := countable_ratPoly
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨enumQ, henumQ⟩ := exists_surjective_nat (ℚ[X])
  have hmemLp : ∀ (m k : ℕ), MemLp (fun x ↦ youngPairing (ν k x) (evalRatPoly (enumQ m))) ⊤ μ :=
    fun m k ↦ ((hν k).ae_memLp_top_youngPairing (continuous_evalRatPoly (enumQ m))).2.1
  let M : ℕ → ℝ := fun m ↦ supOnIcc R (evalRatPoly (enumQ m))
  let Λseq : ℕ → ℕ → WeakDual ℝ (Lp ℝ 1 μ) := fun m k ↦
    StrongDual.toWeakDual (MeasureTheory.Lp.toDual ℝ μ ⊤ 1 ((hmemLp m k).toLp _))
  have hΛseq_ball : ∀ m k, Λseq m k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (M m) := by
    intro m k
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖MeasureTheory.Lp.toDual ℝ μ ⊤ 1 ((hmemLp m k).toLp _)‖ ≤ M m
    rw [(MeasureTheory.Lp.toDual ℝ μ ⊤ 1).norm_map, Lp.norm_toLp]
    have heLp := ((hν k).ae_memLp_top_youngPairing (continuous_evalRatPoly (enumQ m))).2.2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (supOnIcc_nonneg hR (continuous_evalRatPoly (enumQ m)).continuousOn))
  obtain ⟨φ, Λlim, hφ_strict, hΛlim⟩ := exists_subseq_diagonal Λseq fun m ψ _ ↦ by
    obtain ⟨L, -, θ, hθ, hlim⟩ :=
      (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ 1 μ) 0 (M m))
        (fun k ↦ hΛseq_ball m (ψ k))
    exact ⟨θ, L, hθ, hlim⟩
  choose wRaw hwRaw_sm hwRaw_bdd hwRaw_int using fun m ↦
    exists_stronglyMeasurable_of_strongDual_L1 (WeakDual.toStrongDual (Λlim m))
  let idx : ℚ[X] → ℕ := fun Q ↦ (henumQ Q).choose
  have hidx : ∀ Q, enumQ (idx Q) = Q := fun Q ↦ (henumQ Q).choose_spec
  refine ⟨φ, fun Q ↦ wRaw (idx Q), hφ_strict, fun Q ↦ hwRaw_sm (idx Q), fun Q ↦ ?_,
    fun Q h hh ↦ ?_⟩
  · let m := idx Q
    have hnorm : ‖WeakDual.toStrongDual (Λlim m)‖ ≤ M m := by
      have hmem := (WeakDual.isClosed_closedBall (𝕜 := ℝ) (E := Lp ℝ 1 μ) 0 (M m)).mem_of_tendsto
        (hΛlim m) (Eventually.of_forall fun k ↦ hΛseq_ball m (φ k))
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    exact (hwRaw_bdd m).mono fun _ hx ↦ hx.trans (hnorm.trans_eq (by dsimp [M, m]; rw [hidx Q]))
  · let m := idx Q
    let f : Lp ℝ 1 μ := (memLp_one_iff_integrable.2 hh).toLp h
    have heval := ((WeakDual.continuous_eval continuous_id f).tendsto (Λlim m)).comp (hΛlim m)
    have hlhs : ∀ k, (Λseq m (φ k)) f =
        ∫ x, youngPairing (ν (φ k) x) (evalRatPoly Q) * h x ∂μ := fun k ↦ by
      change (MeasureTheory.Lp.toDual ℝ μ ⊤ 1 ((hmemLp m (φ k)).toLp _)) f = _
      rw [MeasureTheory.Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hmemLp m (φ k)).coeFn_toLp,
        (memLp_one_iff_integrable.2 hh).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, hidx Q]
    have hrhs : (Λlim m) f = ∫ x, wRaw m x * h x ∂μ := hwRaw_int m h hh
    simpa only [Function.comp_def, id_eq, hlhs, hrhs] using heval

private lemma exists_youngMeasure_of_ratPoly_weakStar_limits {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {R : ℝ} {ν : ℕ → α → Measure ℝ}
    (hν : ∀ k, IsBoundedYoungMeasure μ (ν k) R) {w : ℚ[X] → α → ℝ}
    (hw_sm : ∀ Q, StronglyMeasurable (w Q))
    (hw_bdd : ∀ Q, ∀ᵐ x ∂μ, |w Q x| ≤ supOnIcc R (evalRatPoly Q))
    (hw_tendsto : ∀ (Q : ℚ[X]) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, youngPairing (ν k x) (evalRatPoly Q) * h x ∂μ)
        atTop (𝓝 (∫ x, w Q x * h x ∂μ))) :
    ∃ ν₀ : α → Measure ℝ, IsBoundedYoungMeasure μ ν₀ R ∧
      ∀ (Q : ℚ[X]), (fun x ↦ youngPairing (ν₀ x) (evalRatPoly Q)) =ᵐ[μ] w Q := by
  have hR : 0 ≤ R := (hν 0).nonneg
  have : Countable ℚ[X] := countable_ratPoly
  have hw_set : ∀ (Q : ℚ[X]) (s : Set α), MeasurableSet s → μ s < ∞ →
      Tendsto (fun k ↦ ∫ x in s, youngPairing (ν k x) (evalRatPoly Q) ∂μ)
        atTop (𝓝 (∫ x in s, w Q x ∂μ)) := fun Q s hs hfin ↦ by
    have h1 : Integrable (s.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hs).2 (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne))
    have ht := hw_tendsto Q (s.indicator (fun _ : α ↦ (1 : ℝ))) h1
    have hmul : ∀ g : α → ℝ,
        ∫ x, g x * s.indicator (fun _ : α ↦ (1 : ℝ)) x ∂μ = ∫ x in s, g x ∂μ := fun g ↦ by
      rw [← integral_indicator hs]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
    simpa only [hmul] using ht
  have hw_add : ∀ Q₁ Q₂ : ℚ[X], w (Q₁ + Q₂) =ᵐ[μ] fun x ↦ w Q₁ x + w Q₂ x := fun Q₁ Q₂ ↦ by
    set C := max (supOnIcc R (evalRatPoly (Q₁ + Q₂)))
      (supOnIcc R (evalRatPoly Q₁) + supOnIcc R (evalRatPoly Q₂))
    refine ae_eq_of_forall_setIntegral_eq (C := C) (hw_sm (Q₁ + Q₂))
      ((hw_sm Q₁).add (hw_sm Q₂))
      ((hw_bdd (Q₁ + Q₂)).mono fun _ hx ↦ hx.trans (le_max_left _ _))
      (by filter_upwards [hw_bdd Q₁, hw_bdd Q₂] with x h1 h2
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_max_right _ _)))
      fun s hs hfin ↦ ?_
    have hseq : ∀ k, ∫ x in s, youngPairing (ν k x) (evalRatPoly (Q₁ + Q₂)) ∂μ =
        (∫ x in s, youngPairing (ν k x) (evalRatPoly Q₁) ∂μ) +
          ∫ x in s, youngPairing (ν k x) (evalRatPoly Q₂) ∂μ := fun k ↦ by
      have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      have hi : ∀ Q : ℚ[X], IntegrableOn (fun x ↦ youngPairing (ν k x) (evalRatPoly Q)) s μ :=
        fun Q ↦ (((hν k).ae_memLp_top_youngPairing (continuous_evalRatPoly Q)).2.1.restrict
          s).integrable le_top
      rw [← integral_add (hi Q₁) (hi Q₂)]
      refine integral_congr_ae ?_
      filter_upwards [
        ae_restrict_of_ae ((hν k).ae_integrable_of_continuous (continuous_evalRatPoly Q₁)),
        ae_restrict_of_ae ((hν k).ae_integrable_of_continuous (continuous_evalRatPoly Q₂))]
        with x hx1 hx2
      rw [show evalRatPoly (Q₁ + Q₂) = fun y ↦ evalRatPoly Q₁ y + evalRatPoly Q₂ y from
        funext (evalRatPoly_add Q₁ Q₂), youngPairing_add hx1 hx2]
    have h1 := hw_set (Q₁ + Q₂) s hs hfin
    simp_rw [hseq] at h1
    have hwi : ∀ Q : ℚ[X], IntegrableOn (w Q) s μ := fun Q ↦
      integrableOn_of_ae_abs_le hfin (hw_sm Q).aestronglyMeasurable (ae_restrict_of_ae (hw_bdd Q))
    rw [integral_add (hwi Q₁) (hwi Q₂)]
    exact tendsto_nhds_unique h1 ((hw_set Q₁ s hs hfin).add (hw_set Q₂ s hs hfin))
  have hw_smul : ∀ (q : ℚ) (Q : ℚ[X]), w (q • Q) =ᵐ[μ] fun x ↦ (q : ℝ) * w Q x := fun q Q ↦ by
    set C := max (supOnIcc R (evalRatPoly (q • Q))) (|(q : ℝ)| * supOnIcc R (evalRatPoly Q))
    refine ae_eq_of_forall_setIntegral_eq (C := C) (hw_sm (q • Q))
      (stronglyMeasurable_const.mul (hw_sm Q))
      ((hw_bdd (q • Q)).mono fun _ hx ↦ hx.trans (le_max_left _ _))
      ((hw_bdd Q).mono fun _ hx ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (le_max_right _ _))
      fun s hs hfin ↦ ?_
    have hseq : ∀ k, ∫ x in s, youngPairing (ν k x) (evalRatPoly (q • Q)) ∂μ =
        (q : ℝ) * ∫ x in s, youngPairing (ν k x) (evalRatPoly Q) ∂μ := fun k ↦ by
      rw [← integral_const_mul]; congr 1; ext x
      rw [show evalRatPoly (q • Q) = fun y ↦ (q : ℝ) * evalRatPoly Q y from
        funext (evalRatPoly_smul q Q), youngPairing_const_mul]
    have h1 := hw_set (q • Q) s hs hfin
    simp_rw [hseq] at h1
    rw [integral_const_mul]
    exact tendsto_nhds_unique h1 ((hw_set Q s hs hfin).const_mul (q : ℝ))
  have hw_one : w 1 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine ae_eq_of_forall_setIntegral_eq (C := max (supOnIcc R (evalRatPoly 1)) 1)
      (hw_sm 1) stronglyMeasurable_const
      ((hw_bdd 1).mono fun _ hx ↦ hx.trans (le_max_left _ _))
      (.of_forall fun _ ↦ by simp) fun s hs hfin ↦ ?_
    have hseq : ∀ k, ∫ x in s, youngPairing (ν k x) (evalRatPoly 1) ∂μ =
        ∫ _ in s, (1 : ℝ) ∂μ := fun k ↦ by
      congr 1; ext x; have := (hν k).isYoungMeasure.isProbabilityMeasure x
      rw [show evalRatPoly 1 = fun _ ↦ (1 : ℝ) from funext evalRatPoly_one, youngPairing_const]
    have h1 := hw_set 1 s hs hfin
    simp_rw [hseq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hw_pos : ∀ Q : ℚ[X], (∀ y ∈ Set.Icc (-R) R, 0 ≤ evalRatPoly Q y) →
      ∀ᵐ x ∂μ, 0 ≤ w Q x := fun Q hQpos ↦
    ae_nonneg_of_forall_setIntegral_nonneg (hw_sm Q) (hw_bdd Q) fun s hs hfin ↦
      ge_of_tendsto (hw_set Q s hs hfin) <| Eventually.of_forall fun k ↦
        integral_nonneg_of_ae <| (ae_restrict_of_ae (hν k).ae_mem_Icc).mono fun _ hx ↦
          integral_nonneg_of_ae (hx.mono fun y hy ↦ hQpos y hy)
  let G : Set α :=
    (⋂ (Q₁ : ℚ[X]) (Q₂ : ℚ[X]), {x | w (Q₁ + Q₂) x = w Q₁ x + w Q₂ x}) ∩
    (⋂ (q : ℚ) (Q : ℚ[X]), {x | w (q • Q) x = (q : ℝ) * w Q x}) ∩
    {x | w 1 x = 1} ∩
    (⋂ Q : {Q : ℚ[X] // ∀ y ∈ Set.Icc (-R) R, 0 ≤ evalRatPoly Q y}, {x | 0 ≤ w Q.val x}) ∩
    (⋂ Q : ℚ[X], {x | |w Q x| ≤ supOnIcc R (evalRatPoly Q)})
  have hG_meas : MeasurableSet G :=
    ((((MeasurableSet.iInter fun Q₁ ↦ MeasurableSet.iInter fun Q₂ ↦
        measurableSet_eq_fun (hw_sm (Q₁ + Q₂)).measurable
          ((hw_sm Q₁).measurable.add (hw_sm Q₂).measurable)).inter
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun Q ↦
        measurableSet_eq_fun (hw_sm (q • Q)).measurable
          (measurable_const.mul (hw_sm Q).measurable))).inter
      (measurableSet_eq_fun (hw_sm 1).measurable measurable_const)).inter
      (MeasurableSet.iInter fun Q : {Q : ℚ[X] // ∀ y ∈ Set.Icc (-R) R, 0 ≤ evalRatPoly Q y} ↦
        measurableSet_le measurable_const (hw_sm Q.val).measurable)).inter
      (MeasurableSet.iInter fun Q ↦
        measurableSet_le (continuous_abs.measurable.comp (hw_sm Q).measurable) measurable_const)
  have hG_ae : ∀ᵐ x ∂μ, x ∈ G := by
    filter_upwards [ae_all_iff.2 fun Q₁ ↦ ae_all_iff.2 fun Q₂ ↦ hw_add Q₁ Q₂,
      ae_all_iff.2 fun q ↦ ae_all_iff.2 fun Q ↦ hw_smul q Q,
      hw_one,
      ae_all_iff.2 fun Q : {Q : ℚ[X] // ∀ y ∈ Set.Icc (-R) R, 0 ≤
          evalRatPoly Q y} ↦ hw_pos Q.val Q.property,
      ae_all_iff.2 hw_bdd] with x hx1 hx2 hx3 hx4 hx5
    exact ⟨⟨⟨⟨Set.mem_iInter.2 fun Q₁ ↦ Set.mem_iInter.2 fun Q₂ ↦ hx1 Q₁ Q₂,
      Set.mem_iInter.2 fun q ↦ Set.mem_iInter.2 fun Q ↦ hx2 q Q⟩, hx3⟩,
      Set.mem_iInter.2 fun Q ↦ hx4 Q⟩, Set.mem_iInter.2 fun Q ↦ hx5 Q⟩
  have hσ : ∀ x ∈ G, ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ σ (Set.Icc (-R) R)ᶜ = 0 ∧
      ∀ Q : ℚ[X], youngPairing σ (evalRatPoly Q) = w Q x := fun x hx ↦
    exists_probMeasure_of_ratPoly_functional hR (fun Q ↦ w Q x)
      (fun Q₁ Q₂ ↦ Set.mem_iInter.1 (Set.mem_iInter.1 hx.1.1.1.1 Q₁) Q₂)
      (fun q Q ↦ Set.mem_iInter.1 (Set.mem_iInter.1 hx.1.1.1.2 q) Q)
      hx.1.1.2 (fun Q hQ ↦ Set.mem_iInter.1 hx.1.2 ⟨Q, hQ⟩) (fun Q ↦ Set.mem_iInter.1 hx.2 Q)
  classical
  let ν₀ : α → Measure ℝ := fun x ↦ if hx : x ∈ G then (hσ x hx).choose else Measure.dirac 0
  have hν₀_prob : ∀ x, IsProbabilityMeasure (ν₀ x) := fun x ↦ by
    dsimp only [ν₀]; split_ifs with hx
    · exact (hσ x hx).choose_spec.1
    · infer_instance
  have hν₀_supp : ∀ x, ν₀ x (Set.Icc (-R) R)ᶜ = 0 := fun x ↦ by
    dsimp only [ν₀]; split_ifs with hx
    · exact (hσ x hx).choose_spec.2.1
    · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      have h0mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨neg_nonpos.mpr hR, hR⟩
      exact Set.indicator_of_notMem (notMem_compl_iff.mpr h0mem) _
  have hν₀_poly : ∀ x ∈ G, ∀ Q : ℚ[X], youngPairing (ν₀ x) (evalRatPoly Q) = w Q x :=
    fun x hx Q ↦ by simp only [ν₀, hx, ↓reduceDIte]; exact (hσ x hx).choose_spec.2.2 Q
  have hν₀_pair_meas : ∀ p : ℝ → ℝ, Continuous p → Measurable (fun x ↦ youngPairing (ν₀ x) p) := by
    intro p hp
    choose Qs hQs using fun n : ℕ ↦
      exists_ratPoly_near_of_continuousOn R hp.continuousOn
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    refine measurable_of_tendsto_metrizable
      (f := fun n x ↦ youngPairing (ν₀ x) (evalRatPoly (Qs n)))
      (fun n ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ ?_)
    · have heq : (fun x ↦ youngPairing (ν₀ x) (evalRatPoly (Qs n))) =
          fun x ↦ if x ∈ G then w (Qs n) x else evalRatPoly (Qs n) 0 := by
        ext x; by_cases hx : x ∈ G
        · simp only [hx, ↓reduceIte, hν₀_poly x hx]
        · simp only [hx, ↓reduceIte, ν₀, ↓reduceDIte, youngPairing_dirac]
      rw [heq]; exact Measurable.ite hG_meas (hw_sm (Qs n)).measurable measurable_const
    · have := hν₀_prob x
      have hmem : ∀ᵐ y ∂(ν₀ x), y ∈ Set.Icc (-R) R := by rw [ae_iff]; exact hν₀_supp x
      have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f (ν₀ x) := fun f hf ↦
        Integrable.of_bound hf.aestronglyMeasurable (supOnIcc R f) (hmem.mono fun y hy ↦ by
          simpa only [Real.norm_eq_abs, supOnIcc] using
            le_csSup (isCompact_Icc.image hf.abs).bddAbove ⟨y, hy, rfl⟩)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, ← youngPairing_sub (hint _ (continuous_evalRatPoly (Qs n))) (hint p hp),
        youngPairing_apply, ← Real.norm_eq_abs]
      have hle := norm_integral_le_of_norm_le_const (C := 1 / ((n : ℝ) + 1)) (μ := ν₀ x)
        (f := fun y ↦ evalRatPoly (Qs n) y - p y)
        (hmem.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using (hQs n y hy).le)
      rw [probReal_univ, mul_one] at hle
      refine hle.trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / ε < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      linarith [(div_lt_iff₀ hε).1 hlt]
  exact ⟨ν₀, ⟨isYoungMeasure_of_measurable_youngPairing_continuous hν₀_prob hν₀_pair_meas, hR,
    .of_forall hν₀_supp⟩, fun Q ↦ hG_ae.mono fun x hx ↦ hν₀_poly x hx Q⟩

/-- **Weak-$*$ sequential precompactness of bounded Young measures on any countably generated
`σ`-finite measure space**: every sequence of bounded Young measures with uniform support radius
`R` admits a strictly increasing subsequence converging weak-$*$ in `L^∞(μ)` against all
continuous test functions `p : ℝ → ℝ` and all `L¹(μ)` functions `h` to a bounded Young measure
with the same radius `R`. -/
theorem exists_subseq_tendsto_youngMeasure_of_sigmaFinite {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ] {R : ℝ}
    {ν : ℕ → α → Measure ℝ} (hν : ∀ k, IsBoundedYoungMeasure μ (ν k) R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : α → Measure ℝ),
      StrictMono φ ∧ IsBoundedYoungMeasure μ ν₀ R ∧
      ∀ (p : ℝ → ℝ), Continuous p → ∀ h : α → ℝ, Integrable h μ →
        Tendsto (fun k ↦ ∫ x, youngPairing (ν (φ k) x) p * h x ∂μ)
          atTop (𝓝 (∫ x, youngPairing (ν₀ x) p * h x ∂μ)) := by
  obtain ⟨φ, w, hφ_strict, hw_sm, hw_bdd, hw_tendsto⟩ :=
    exists_subseq_ratPoly_weakStar_limits hν
  obtain ⟨ν₀, hν₀_bdd, hν₀_poly⟩ := exists_youngMeasure_of_ratPoly_weakStar_limits
    (fun k ↦ hν (φ k)) hw_sm hw_bdd hw_tendsto
  refine ⟨φ, ν₀, hφ_strict, hν₀_bdd, fun p hp h hh ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set I : ℝ := ∫ x, |h x| ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  set δ : ℝ := ε / (3 * (I + 1))
  obtain ⟨Q, hQ⟩ := exists_ratPoly_near_of_continuousOn R hp.continuousOn (by positivity : 0 < δ)
  have hdiff_bound : ∀ {ν' : α → Measure ℝ} (hν' : IsBoundedYoungMeasure μ ν' R),
      |∫ x, youngPairing (ν' x) p * h x ∂μ -
        ∫ x, youngPairing (ν' x) (evalRatPoly Q) * h x ∂μ| ≤ δ * I := fun {ν'} hν' ↦ by
    have hip : Integrable (fun x ↦ youngPairing (ν' x) p * h x) μ :=
      (hν'.ae_memLp_top_youngPairing hp).2.1.integrable_mul (memLp_one_iff_integrable.2 hh)
    have hiQ : Integrable (fun x ↦ youngPairing (ν' x) (evalRatPoly Q) * h x) μ :=
      (hν'.ae_memLp_top_youngPairing (continuous_evalRatPoly Q)).2.1.integrable_mul
        (memLp_one_iff_integrable.2 hh)
    rw [← integral_sub hip hiQ, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hip.sub hiQ).norm
      (hh.abs.const_mul δ) ?_).trans_eq (integral_const_mul δ _))
    filter_upwards [hν'.ae_integrable_of_continuous hp,
      hν'.ae_integrable_of_continuous (continuous_evalRatPoly Q),
      hν'.ae_abs_youngPairing_le (p := fun y ↦ p y - evalRatPoly Q y)
        (fun y hy ↦ by rw [abs_sub_comm]; exact (hQ y hy).le)] with x hxp hxQ hdiff
    rw [Pi.sub_apply, ← sub_mul, Real.norm_eq_abs, abs_mul, ← youngPairing_sub hxp hxQ]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  have hδI : δ * I < ε / 3 := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hQ_eq : ∫ x, youngPairing (ν₀ x) (evalRatPoly Q) * h x ∂μ = ∫ x, w Q x * h x ∂μ :=
    integral_congr_ae ((hν₀_poly Q).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hw_tendsto Q h hh) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := (hdiff_bound (hν (φ k))).trans_lt hδI
  have h2 : |∫ x, youngPairing (ν (φ k) x) (evalRatPoly Q) * h x ∂μ -
      ∫ x, youngPairing (ν₀ x) (evalRatPoly Q) * h x ∂μ| < ε / 3 := by
    rw [hQ_eq]; simpa only [Real.dist_eq] using hN k hk
  have h3 := (hdiff_bound hν₀_bdd).trans_lt hδI
  rw [abs_sub_comm] at h3
  linarith [abs_sub_le (∫ x, youngPairing (ν (φ k) x) p * h x ∂μ)
      (∫ x, youngPairing (ν (φ k) x) (evalRatPoly Q) * h x ∂μ)
      (∫ x, youngPairing (ν₀ x) p * h x ∂μ),
    abs_sub_le (∫ x, youngPairing (ν (φ k) x) (evalRatPoly Q) * h x ∂μ)
      (∫ x, youngPairing (ν₀ x) (evalRatPoly Q) * h x ∂μ)
      (∫ x, youngPairing (ν₀ x) p * h x ∂μ)]

/-- **Weak-$*$ sequential precompactness of bounded Young measures on open domains** (Panov):
for any open set `Ω` in a finite-dimensional real normed space `E` with a `σ`-finite measure
`volume`, every sequence `ν k` of bounded Young measures on `Ω` with uniform support radius `R`
admits a strictly increasing subsequence converging weak-$*$ in `L^∞(Ω)` against all continuous
test functions `p : ℝ → ℝ` and all `h ∈ L¹(Ω)` to a bounded Young measure `ν₀` with radius `R`. -/
theorem exists_subseq_tendsto_youngMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)]
    (Ω : TopologicalSpace.Opens E) {R : ℝ} {ν : ℕ → E → Measure ℝ}
    (hν : ∀ k, IsBoundedYoungMeasure (volume.restrict (Ω : Set E)) (ν k) R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : E → Measure ℝ),
      StrictMono φ ∧ IsBoundedYoungMeasure (volume.restrict (Ω : Set E)) ν₀ R ∧
      ∀ (p : ℝ → ℝ), Continuous p → ∀ h : E → ℝ, IntegrableOn h (Ω : Set E) volume →
        Tendsto (fun k ↦ ∫ x in (Ω : Set E), youngPairing (ν (φ k) x) p * h x)
          atTop (𝓝 (∫ x in (Ω : Set E), youngPairing (ν₀ x) p * h x)) :=
  exists_subseq_tendsto_youngMeasure_of_sigmaFinite hν

end WeakStarCompactness

/-! ### 4. Tartar's Regularity Characterization -/

section TartarRegularity

private lemma setIntegral_mul_indicator_of_subset {E : Type*} [MeasureSpace E]
    {K Ω : Set E} (hKm : MeasurableSet K) (hΩm : MeasurableSet Ω) (hKΩ : K ⊆ Ω) (f g : E → ℝ) :
    ∫ x in Ω, f x * K.indicator g x = ∫ x in K, f x * g x := by
  have heq : ∫ x in Ω, f x * K.indicator g x = ∫ x in Ω, K.indicator (fun y ↦ f y * g y) x :=
    setIntegral_congr_fun hΩm fun x _ ↦ by by_cases hx : x ∈ K <;> simp [hx]
  rw [heq, setIntegral_indicator hKm, Set.inter_eq_self_of_subset_right hKΩ]

private lemma tendsto_setIntegral_sq_sub_of_youngLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    (Ω : TopologicalSpace.Opens E) {R : ℝ} {u : ℕ → E → ℝ}
    (hu : ∀ k, Measurable (u k))
    (hu_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u k x| ≤ R)
    {ν₀ : E → Measure ℝ}
    (hν₀ : IsBoundedYoungMeasure (volume.restrict (Ω : Set E)) ν₀ R)
    (hconv : ∀ (p : ℝ → ℝ), Continuous p → ∀ h : E → ℝ, IntegrableOn h (Ω : Set E) volume →
      Tendsto (fun k ↦ ∫ x in (Ω : Set E), p (u k x) * h x)
        atTop (𝓝 (∫ x in (Ω : Set E), youngPairing (ν₀ x) p * h x)))
    {u₀ : E → ℝ} (hu₀ : Measurable u₀)
    (hu₀_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ R)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set E)) :
    Tendsto (fun k ↦ ∫ x in K, (u k x - u₀ x) ^ 2) atTop
      (𝓝 (∫ x in K, (youngPairing (ν₀ x) (fun y ↦ y ^ 2) -
        2 * u₀ x * youngPairing (ν₀ x) id + u₀ x ^ 2))) := by
  have hR : 0 ≤ R := hν₀.nonneg
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKfin : (volume : Measure E) K < ∞ := hK.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure E).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hu₀_K_bdd := ae_restrict_of_ae_restrict_of_subset hKΩ hu₀_bdd
  have hu₀_intK : IntegrableOn u₀ K volume :=
    integrableOn_of_ae_abs_le hKfin hu₀.aestronglyMeasurable hu₀_K_bdd
  have hterm1 : Tendsto (fun k ↦ ∫ x in K, u k x ^ 2) atTop
      (𝓝 (∫ x in K, youngPairing (ν₀ x) (fun y ↦ y ^ 2))) := by
    have h1 : IntegrableOn (K.indicator (fun _ : E ↦ (1 : ℝ))) (Ω : Set E) volume :=
      ((integrable_indicator_iff hKm).2
        (integrableOn_const (C := (1 : ℝ)) (hs := hKfin.ne))).integrableOn
    have ht := hconv (fun y ↦ y ^ 2) (continuous_id.pow 2) (K.indicator (fun _ ↦ (1 : ℝ))) h1
    simpa only [setIntegral_mul_indicator_of_subset hKm Ω.isOpen.measurableSet hKΩ,
      mul_one] using ht
  have hterm2 : Tendsto (fun k ↦ ∫ x in K, u k x * u₀ x) atTop
      (𝓝 (∫ x in K, youngPairing (ν₀ x) id * u₀ x)) := by
    have h2 : IntegrableOn (K.indicator u₀) (Ω : Set E) volume :=
      ((integrable_indicator_iff hKm).2 hu₀_intK).integrableOn
    have ht := hconv id continuous_id (K.indicator u₀) h2
    simpa only [setIntegral_mul_indicator_of_subset hKm Ω.isOpen.measurableSet hKΩ, id_eq] using ht
  have hu_sq_int : ∀ k, IntegrableOn (fun x ↦ u k x ^ 2) K volume := fun k ↦
    integrableOn_of_ae_abs_le (C := R ^ 2) hKfin ((hu k).pow_const 2).aestronglyMeasurable
      ((ae_restrict_of_ae_restrict_of_subset hKΩ (hu_bdd k)).mono fun _ hx ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hu_mul_int : ∀ k, IntegrableOn (fun x ↦ 2 * (u k x * u₀ x)) K volume := fun k ↦
    integrableOn_of_ae_abs_le (C := 2 * (R * R)) hKfin
      (measurable_const.mul ((hu k).mul hu₀)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ (hu_bdd k), hu₀_K_bdd]
            with x h1 h2
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hR) (by norm_num))
  have hu₀_sq_int : IntegrableOn (fun x ↦ u₀ x ^ 2) K volume :=
    integrableOn_of_ae_abs_le (C := R ^ 2) hKfin (hu₀.pow_const 2).aestronglyMeasurable
      (hu₀_K_bdd.mono fun _ hx ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hν2_int : IntegrableOn (fun x ↦ youngPairing (ν₀ x) (fun y ↦ y ^ 2)) K volume :=
    ((hν₀.ae_memLp_top_youngPairing (show Continuous (fun y : ℝ ↦ y ^ 2) from
      continuous_id.pow 2)).2.1.mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable le_top
  have hν1_int : IntegrableOn (fun x ↦ 2 * u₀ x * youngPairing (ν₀ x) id) K volume :=
    ((((hν₀.ae_memLp_top_youngPairing continuous_id).2.1.mono_measure
      (Measure.restrict_mono hKΩ le_rfl)).integrable_mul
        (memLp_one_iff_integrable.2 (hu₀_intK.const_mul 2))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
  have hlhs : ∀ k, (∫ x in K, u k x ^ 2) - 2 * (∫ x in K, u k x * u₀ x) +
      (∫ x in K, u₀ x ^ 2) = ∫ x in K, (u k x - u₀ x) ^ 2 := fun k ↦ by
    have hsub : IntegrableOn (fun x ↦ u k x ^ 2 - 2 * (u k x * u₀ x)) K volume :=
      (hu_sq_int k).sub (hu_mul_int k)
    rw [← integral_const_mul, ← integral_sub (hu_sq_int k) (hu_mul_int k),
      ← integral_add hsub hu₀_sq_int]
    congr 1; ext x; ring
  have hrhs : (∫ x in K, youngPairing (ν₀ x) (fun y ↦ y ^ 2)) -
      2 * (∫ x in K, youngPairing (ν₀ x) id * u₀ x) + (∫ x in K, u₀ x ^ 2) =
      ∫ x in K, (youngPairing (ν₀ x) (fun y ↦ y ^ 2) -
        2 * u₀ x * youngPairing (ν₀ x) id + u₀ x ^ 2) := by
    have h2eq : 2 * (∫ x in K, youngPairing (ν₀ x) id * u₀ x) =
        ∫ x in K, 2 * u₀ x * youngPairing (ν₀ x) id := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    have hsub : IntegrableOn (fun x ↦ youngPairing (ν₀ x) (fun y ↦ y ^ 2) -
        2 * u₀ x * youngPairing (ν₀ x) id) K volume := hν2_int.sub hν1_int
    rw [h2eq, ← integral_sub hν2_int hν1_int, ← integral_add hsub hu₀_sq_int]
  have hcomb :=
    (hterm1.sub (hterm2.const_mul 2)).add (tendsto_const_nhds (x := ∫ x in K, u₀ x ^ 2))
  simp_rw [hlhs] at hcomb
  rwa [hrhs] at hcomb

/-- **Tartar's regularity characterization of Young-measure limits**: if a uniformly bounded
sequence of measurable functions `u k` on an open set `Ω` in a finite-dimensional real normed
space `E` converges weak-$*$ to a bounded Young measure `ν₀`, then `ν₀ x = Measure.dirac (u₀ x)`
for almost every `x ∈ Ω` if and only if `u k → u₀` strongly in `L¹_loc(Ω)`. -/
theorem tendsto_l1loc_iff_isDirac_youngMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    (Ω : TopologicalSpace.Opens E) {R : ℝ} {u : ℕ → E → ℝ}
    (hu : ∀ k, Measurable (u k))
    (hu_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u k x| ≤ R)
    {ν₀ : E → Measure ℝ}
    (hν₀ : IsBoundedYoungMeasure (volume.restrict (Ω : Set E)) ν₀ R)
    (hconv : ∀ (p : ℝ → ℝ), Continuous p → ∀ h : E → ℝ, IntegrableOn h (Ω : Set E) volume →
      Tendsto (fun k ↦ ∫ x in (Ω : Set E), p (u k x) * h x)
        atTop (𝓝 (∫ x in (Ω : Set E), youngPairing (ν₀ x) p * h x)))
    {u₀ : E → ℝ} (hu₀ : Measurable u₀)
    (hu₀_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ R) :
    (∀ᵐ x ∂volume.restrict (Ω : Set E), ν₀ x = Measure.dirac (u₀ x)) ↔
      ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
        Tendsto (fun k ↦ ∫ x in K, |u k x - u₀ x|) atTop (𝓝 0) := by
  let F : E → ℝ := fun x ↦
    youngPairing (ν₀ x) (fun y ↦ y ^ 2) - 2 * u₀ x * youngPairing (ν₀ x) id + u₀ x ^ 2
  have hF_eq_sq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      F x = youngPairing (ν₀ x) (fun y ↦ (y - u₀ x) ^ 2) := by
    filter_upwards [hν₀.ae_integrable_of_continuous (show Continuous (fun y : ℝ ↦ y ^ 2) from
        continuous_id.pow 2),
      hν₀.ae_integrable_of_continuous continuous_id] with x hx2 hx1
    have := hν₀.isYoungMeasure.isProbabilityMeasure x
    have hmid : Integrable (fun y : ℝ ↦ (2 * u₀ x) * y) (ν₀ x) := hx1.const_mul (2 * u₀ x)
    have hsub : Integrable (fun y : ℝ ↦ y ^ 2 - (2 * u₀ x) * y) (ν₀ x) := hx2.sub hmid
    have hexp : (fun y : ℝ ↦ (y - u₀ x) ^ 2) = fun y ↦ (y ^ 2 - (2 * u₀ x) * y) + u₀ x ^ 2 := by
      ext y; ring
    rw [hexp, youngPairing_add hsub (integrable_const _), youngPairing_sub hx2 hmid,
      youngPairing_const_mul, youngPairing_const]
    rfl
  have hF_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ F x :=
    hF_eq_sq.mono fun _ hx ↦ by
      rw [hx, youngPairing_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have habs_int : ∀ {K : Set E}, IsCompact K → K ⊆ (Ω : Set E) → ∀ k,
      IntegrableOn (fun x ↦ |u k x - u₀ x|) K volume := fun hK hKΩ k ↦
    integrableOn_of_ae_abs_le (C := 2 * R) hK.measure_lt_top
      (continuous_abs.measurable.comp ((hu k).sub hu₀)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ (hu_bdd k),
            ae_restrict_of_ae_restrict_of_subset hKΩ hu₀_bdd] with x h1 h2
          rw [abs_abs]; linarith [abs_sub (u k x) (u₀ x)])
  have hsq_int : ∀ {K : Set E}, IsCompact K → K ⊆ (Ω : Set E) → ∀ k,
      IntegrableOn (fun x ↦ (u k x - u₀ x) ^ 2) K volume := fun hK hKΩ k ↦
    integrableOn_of_ae_abs_le (C := (2 * R) ^ 2) hK.measure_lt_top
      (((hu k).sub hu₀).pow_const 2).aestronglyMeasurable
      (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ (hu_bdd k),
            ae_restrict_of_ae_restrict_of_subset hKΩ hu₀_bdd] with x h1 h2
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub (u k x) (u₀ x)]) 2)
  constructor
  · intro hdirac K hK hKΩ
    have hF0 : ∀ᵐ x ∂volume.restrict K, F x = 0 :=
      (ae_restrict_of_ae_restrict_of_subset hKΩ hdirac).mono fun _ hx ↦ by simp [F, hx]; ring
    have hsq0 : Tendsto (fun k ↦ ∫ x in K, (u k x - u₀ x) ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun k ↦ ∫ x in K, (u k x - u₀ x) ^ 2) atTop (𝓝 (∫ x in K, F x)) :=
        tendsto_setIntegral_sq_sub_of_youngLimit Ω hu hu_bdd hν₀ hconv hu₀ hu₀_bdd hK hKΩ
      simpa only [integral_congr_ae hF0, integral_zero] using ht
    have hKfin : (volume : Measure E) K < ∞ := hK.measure_lt_top
    have : IsFiniteMeasure ((volume : Measure E).restrict K) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set V := (volume : Measure E).real K
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    set δ := ε / (2 * (V + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsq0 (δ * (ε / 2)) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hpoint : ∀ x, |u k x - u₀ x| ≤ δ + (u k x - u₀ x) ^ 2 / δ := fun x ↦ by
      rw [← mul_le_mul_iff_right₀ hδ_pos, mul_add, mul_div_cancel₀ _ hδ_pos.ne']
      have : |u k x - u₀ x| ^ 2 = (u k x - u₀ x) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (δ - |u k x - u₀ x|)]
    have hle_int : ∫ x in K, |u k x - u₀ x| ≤ δ * V + (∫ x in K, (u k x - u₀ x) ^ 2) / δ := by
      calc ∫ x in K, |u k x - u₀ x|
          ≤ ∫ x in K, (δ + (u k x - u₀ x) ^ 2 / δ) :=
            integral_mono (habs_int hK hKΩ k)
              ((integrable_const δ).add ((hsq_int hK hKΩ k).div_const δ)) hpoint
        _ = (∫ _ in K, δ) + ∫ x in K, (u k x - u₀ x) ^ 2 / δ :=
            integral_add (integrable_const δ) ((hsq_int hK hKΩ k).div_const δ)
        _ = δ * V + (∫ x in K, (u k x - u₀ x) ^ 2) / δ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, integral_div]
    have h1 : δ * V < ε / 2 := by
      simp only [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have h2 : (∫ x in K, (u k x - u₀ x) ^ 2) / δ < ε / 2 := by
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hk'
      exact (div_lt_iff₀ hδ_pos).2 (by linarith)
    linarith
  · intro hl1
    have hF_zero_on : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
        ∀ᵐ x ∂volume.restrict K, F x = 0 := fun K hK hKΩ ↦ by
      have hKfin : (volume : Measure E) K < ∞ := hK.measure_lt_top
      have : IsFiniteMeasure ((volume : Measure E).restrict K) :=
        ⟨by rwa [Measure.restrict_apply_univ]⟩
      have hsq_lim_zero : Tendsto (fun k ↦ ∫ x in K, (u k x - u₀ x) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa only [mul_zero] using (hl1 K hK hKΩ).const_mul (2 * R))
        rw [← integral_const_mul]
        refine integral_mono_ae (hsq_int hK hKΩ k) ((habs_int hK hKΩ k).const_mul (2 * R)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ (hu_bdd k),
          ae_restrict_of_ae_restrict_of_subset hKΩ hu₀_bdd] with x h1 h2
        calc (u k x - u₀ x) ^ 2 = |u k x - u₀ x| * |u k x - u₀ x| := by rw [← sq, sq_abs]
          _ ≤ (2 * R) * |u k x - u₀ x| :=
              mul_le_mul_of_nonneg_right (by linarith [abs_sub (u k x) (u₀ x)]) (abs_nonneg _)
      have hF_intK : IntegrableOn F K volume := by
        have hu₀_K_bdd := ae_restrict_of_ae_restrict_of_subset hKΩ hu₀_bdd
        have hu₀_intK := integrableOn_of_ae_abs_le hKfin hu₀.aestronglyMeasurable hu₀_K_bdd
        have hν2_int := ((hν₀.ae_memLp_top_youngPairing (show Continuous (fun y : ℝ ↦ y ^ 2) from
          continuous_id.pow 2)).2.1.mono_measure
          (Measure.restrict_mono hKΩ le_rfl)).integrable le_top
        have hν1_int : IntegrableOn (fun x ↦ 2 * u₀ x * youngPairing (ν₀ x) id) K volume :=
          ((((hν₀.ae_memLp_top_youngPairing continuous_id).2.1.mono_measure
            (Measure.restrict_mono hKΩ le_rfl)).integrable_mul
              (memLp_one_iff_integrable.2 (hu₀_intK.const_mul 2))).congr
            (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
        have hu₀_sq_int := integrableOn_of_ae_abs_le (C := R ^ 2) hKfin
          (hu₀.pow_const 2).aestronglyMeasurable
          (hu₀_K_bdd.mono fun _ hx ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
        exact (hν2_int.sub hν1_int).add hu₀_sq_int
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae_restrict_of_subset hKΩ hF_nonneg) hF_intK).1
        (tendsto_nhds_unique
          (tendsto_setIntegral_sq_sub_of_youngLimit Ω hu hu_bdd hν₀ hconv hu₀ hu₀_bdd hK hKΩ)
          hsq_lim_zero)
    have : LocallyCompactSpace (Ω : Set E) := Ω.isOpen.locallyCompactSpace
    obtain ⟨Ksub, hKsub_comp, hKsub_union⟩ :=
      SigmaCompactSpace.exists_compact_covering (X := (Ω : Set E))
    let Kn : ℕ → Set E := fun n ↦ Subtype.val '' Ksub n
    have hKn_comp : ∀ n, IsCompact (Kn n) := fun n ↦ (hKsub_comp n).image continuous_subtypeVal
    have hKn_sub : ∀ n, Kn n ⊆ (Ω : Set E) := by rintro n _ ⟨x, -, rfl⟩; exact x.property
    have hF_zero_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set E), F x = 0 := by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
      refine measure_mono_null (t := ⋃ n : ℕ, {x | ¬(x ∈ Kn n → F x = 0)}) (fun x hx ↦ ?_)
        (measure_iUnion_null fun n : ℕ ↦ ?_)
      · simp only [Set.mem_ofPred_eq, not_imp] at hx
        obtain ⟨n, hn⟩ :=
          Set.mem_iUnion.1 (hKsub_union.symm ▸ Set.mem_univ (⟨x, hx.1⟩ : (Ω : Set E)))
        exact Set.mem_iUnion.2 ⟨n, not_imp.2 ⟨⟨⟨x, hx.1⟩, hn, rfl⟩, hx.2⟩⟩
      · have h0 := hF_zero_on (Kn n) (hKn_comp n) (hKn_sub n)
        rwa [ae_restrict_iff' (hKn_comp n).isClosed.measurableSet, ae_iff] at h0
    filter_upwards [hF_zero_Ω, hF_eq_sq, hν₀.ae_mem_Icc] with x hx0 hxsq hxIcc
    have := hν₀.isYoungMeasure.isProbabilityMeasure x
    have hsq_int_ν : Integrable (fun y : ℝ ↦ (y - u₀ x) ^ 2) (ν₀ x) :=
      Integrable.of_bound ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
        ((R + |u₀ x|) ^ 2)
        (hxIcc.mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub y (u₀ x)).trans (add_le_add (abs_le.2 hy) le_rfl)) 2)
    have hnorm_int_ν : Integrable (fun y : ℝ ↦ ‖y - u₀ x‖) (ν₀ x) :=
      Integrable.of_bound (continuous_id.sub continuous_const).norm.aestronglyMeasurable
        (R + |u₀ x|)
        (hxIcc.mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
          exact (abs_sub y (u₀ x)).trans (add_le_add (abs_le.2 hy) le_rfl))
    have hae_y : ∀ᵐ y ∂(ν₀ x), y = u₀ x := by
      have hsq_zero : ∫ y, (y - u₀ x) ^ 2 ∂(ν₀ x) = 0 := by rw [← youngPairing_apply, ← hxsq, hx0]
      exact ((integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (y - u₀ x)) hsq_int_ν).1
        hsq_zero).mono fun _ hy ↦ sub_eq_zero.1 (sq_eq_zero_iff.1 hy)
    refine (eq_dirac_iff_youngPairing_norm_sub_eq_zero hnorm_int_ν).2 ?_
    rw [youngPairing_apply]
    calc ∫ y, ‖y - u₀ x‖ ∂(ν₀ x)
        = ∫ _ : ℝ, (0 : ℝ) ∂(ν₀ x) := integral_congr_ae (hae_y.mono fun _ hy ↦ by simp [hy])
      _ = 0 := integral_zero _ _

/-- **Tartar's theorem for uniformly bounded sequences**: every uniformly bounded sequence of
measurable functions `u k` on an open set `Ω` in a finite-dimensional real normed space `E` admits
a strictly increasing subsequence `u (φ k)` and a bounded Young measure `ν₀` on `Ω` such that
`p ∘ u (φ k) → ⟨ν₀, p⟩` weak-$*$ in `L^∞(Ω)` for every continuous `p : ℝ → ℝ`; moreover, `ν₀` is
almost everywhere equal to `δ_{u₀}` if and only if `u (φ k) → u₀` strongly in `L¹_loc(Ω)`. -/
theorem exists_subseq_tendsto_youngMeasure_dirac
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    (Ω : TopologicalSpace.Opens E) {R : ℝ} (hR : 0 ≤ R) {u : ℕ → E → ℝ}
    (hu : ∀ k, Measurable (u k))
    (hu_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u k x| ≤ R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : E → Measure ℝ),
      StrictMono φ ∧ IsBoundedYoungMeasure (volume.restrict (Ω : Set E)) ν₀ R ∧
      (∀ (p : ℝ → ℝ), Continuous p → ∀ h : E → ℝ, IntegrableOn h (Ω : Set E) volume →
        Tendsto (fun k ↦ ∫ x in (Ω : Set E), p (u (φ k) x) * h x)
          atTop (𝓝 (∫ x in (Ω : Set E), youngPairing (ν₀ x) p * h x))) ∧
      (∀ u₀ : E → ℝ, Measurable u₀ → (∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ R) →
        ((∀ᵐ x ∂volume.restrict (Ω : Set E), ν₀ x = Measure.dirac (u₀ x)) ↔
          ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
            Tendsto (fun k ↦ ∫ x in K, |u (φ k) x - u₀ x|) atTop (𝓝 0))) := by
  obtain ⟨φ, ν₀, hφ, hν₀, hlim⟩ := exists_subseq_tendsto_youngMeasure Ω
    (fun k ↦ IsBoundedYoungMeasure.dirac hR (hu k) (hu_bdd k))
  have hconv : ∀ (p : ℝ → ℝ), Continuous p → ∀ h : E → ℝ, IntegrableOn h (Ω : Set E) volume →
      Tendsto (fun k ↦ ∫ x in (Ω : Set E), p (u (φ k) x) * h x)
        atTop (𝓝 (∫ x in (Ω : Set E), youngPairing (ν₀ x) p * h x)) :=
    fun p hp h hh ↦ by simpa only [youngPairing_dirac] using hlim p hp h hh
  exact ⟨φ, ν₀, hφ, hν₀, hconv, fun u₀ hu₀ hu₀_bdd ↦
    tendsto_l1loc_iff_isDirac_youngMeasure Ω (fun k ↦ hu (φ k)) (fun k ↦ hu_bdd (φ k))
      hν₀ hconv hu₀ hu₀_bdd⟩

end TartarRegularity

end MeasureTheory
