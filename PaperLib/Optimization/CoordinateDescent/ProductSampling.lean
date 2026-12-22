/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Coordinate Product Sampling and Finite-Prefix Conditional Expectations

This module constructs the canonical infinite-product probability space `Ω := ℕ → Fin M`
equipped with `MeasureTheory.Measure.infinitePi` for independent coordinate-block sampling
(`Optimization.coordSampleMeasure`, `Optimization.iidSampleMeasure`,
`Optimization.uniformIidMeasure`), proves measurability and Bochner integrability of arbitrary
finite-prefix random functionals, and establishes exact finite-sum, one-step, and multi-step epoch
conditional-expectation tower identities without ambient filtration boilerplate.

## Main declarations

- `Optimization.uniformFinPMF`, `Optimization.coordSampleMeasure`, `Optimization.iidSampleMeasure`,
  `Optimization.uniformIidMeasure`: uniform PMF on `Fin M` and infinite-product, i.i.d., and
  uniform coordinate sampling measures on `ℕ → Fin M`, with `IsProbabilityMeasure` instances.
- `Optimization.prefixView`, `Optimization.blockView`, `Optimization.measurable_prefixView`,
  `Optimization.measurable_blockView`: finite-prefix and shifted-block coordinate projections.
- `Optimization.integrable_comp_prefixView`, `Optimization.integral_comp_prefixView`,
  `Optimization.integral_prefix_step_eq`, `Optimization.integral_prefix_step_iid_eq`,
  `Optimization.integral_prefix_step_uniform_eq`, `Optimization.integral_prefix_block_eq`,
  `Optimization.integral_prefix_block_iid_eq`: finite-sum integration and exact conditional
  expectation identities for one-step and multi-step randomized algorithms.
- `Optimization.exists_nontrivial_coordSampleMeasure_witness`,
  `Optimization.exists_nonuniform_not_uniformIidMeasure_integral`: positive and negative
  separation witnesses on `Fin 2`.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Optimization

section SampleMeasures

/-- Uniform probability mass function on `Fin M` (`[NeZero M]`). -/
noncomputable def uniformFinPMF (M : ℕ) [NeZero M] : PMF (Fin M) :=
  PMF.ofFintype (fun _ : Fin M ↦ (M : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M))

/-- Evaluation of `uniformFinPMF M` at any index `i : Fin M`. -/
@[simp, grind =]
theorem uniformFinPMF_apply (M : ℕ) [NeZero M] (i : Fin M) :
    uniformFinPMF M i = (M : ℝ≥0∞)⁻¹ :=
  rfl

/-- Canonical infinite-product probability measure on `ℕ → Fin M` with coordinate distributions
`p : ℕ → PMF (Fin M)`. -/
noncomputable def coordSampleMeasure {M : ℕ} (p : ℕ → PMF (Fin M)) : Measure (ℕ → Fin M) :=
  Measure.infinitePi (fun n ↦ (p n).toMeasure)

/-- Defining formula for `Optimization.coordSampleMeasure`. -/
theorem coordSampleMeasure_def {M : ℕ} (p : ℕ → PMF (Fin M)) :
    coordSampleMeasure p = Measure.infinitePi (fun n ↦ (p n).toMeasure) :=
  rfl

instance instIsProbabilityMeasureCoordSampleMeasure {M : ℕ} (p : ℕ → PMF (Fin M)) :
    IsProbabilityMeasure (coordSampleMeasure p) := by
  rw [coordSampleMeasure_def]
  infer_instance

/-- Canonical i.i.d. coordinate-sampling probability measure on `ℕ → Fin M` with marginal `p`. -/
noncomputable def iidSampleMeasure {M : ℕ} (p : PMF (Fin M)) : Measure (ℕ → Fin M) :=
  coordSampleMeasure (fun _ ↦ p)

/-- Defining formula for `Optimization.iidSampleMeasure`. -/
theorem iidSampleMeasure_def {M : ℕ} (p : PMF (Fin M)) :
    iidSampleMeasure p = coordSampleMeasure (fun _ ↦ p) :=
  rfl

instance instIsProbabilityMeasureIidSampleMeasure {M : ℕ} (p : PMF (Fin M)) :
    IsProbabilityMeasure (iidSampleMeasure p) :=
  instIsProbabilityMeasureCoordSampleMeasure (fun _ ↦ p)

/-- Uniform i.i.d. coordinate-sampling probability measure on `ℕ → Fin M`. -/
noncomputable def uniformIidMeasure (M : ℕ) [NeZero M] : Measure (ℕ → Fin M) :=
  iidSampleMeasure (uniformFinPMF M)

/-- Defining formula for `Optimization.uniformIidMeasure`. -/
theorem uniformIidMeasure_def (M : ℕ) [NeZero M] :
    uniformIidMeasure M = iidSampleMeasure (uniformFinPMF M) :=
  rfl

instance instIsProbabilityMeasureUniformIidMeasure (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformIidMeasure M) :=
  instIsProbabilityMeasureIidSampleMeasure _

end SampleMeasures

section FinitePrefixViews

/-- Finite-prefix projection `(ω 0, ..., ω (k - 1)) : Fin k → Fin M`. -/
def prefixView {M : ℕ} (k : ℕ) (ω : ℕ → Fin M) : Fin k → Fin M :=
  fun j ↦ ω j.val

/-- Defining formula for `Optimization.prefixView`. -/
theorem prefixView_def {M : ℕ} (k : ℕ) (ω : ℕ → Fin M) :
    prefixView k ω = fun j ↦ ω j.val :=
  rfl

@[simp, grind =]
theorem prefixView_apply {M : ℕ} (k : ℕ) (ω : ℕ → Fin M) (j : Fin k) :
    prefixView k ω j = ω j.val :=
  rfl

/-- Shifted block projection `(ω k₀, ..., ω (k₀ + K - 1)) : Fin K → Fin M`. -/
def blockView {M : ℕ} (k₀ K : ℕ) (ω : ℕ → Fin M) : Fin K → Fin M :=
  fun j ↦ ω (k₀ + j.val)

/-- Defining formula for `Optimization.blockView`. -/
theorem blockView_def {M : ℕ} (k₀ K : ℕ) (ω : ℕ → Fin M) :
    blockView k₀ K ω = fun j ↦ ω (k₀ + j.val) :=
  rfl

@[simp, grind =]
theorem blockView_apply {M : ℕ} (k₀ K : ℕ) (ω : ℕ → Fin M) (j : Fin K) :
    blockView k₀ K ω j = ω (k₀ + j.val) :=
  rfl

/-- `blockView 0 K ω` coincides with `prefixView K ω`. -/
@[simp]
theorem blockView_zero {M : ℕ} (K : ℕ) (ω : ℕ → Fin M) :
    blockView 0 K ω = prefixView K ω := by
  ext j; simp

/-- Measurability of `prefixView k`. -/
@[fun_prop]
theorem measurable_prefixView {M : ℕ} (k : ℕ) : Measurable (prefixView (M := M) k) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply j.val

/-- Measurability of `blockView k₀ K`. -/
@[fun_prop]
theorem measurable_blockView {M : ℕ} (k₀ K : ℕ) : Measurable (blockView (M := M) k₀ K) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply (k₀ + j.val)

/-- Measurability of any function factoring through `prefixView k`. -/
theorem measurable_comp_prefixView {M : ℕ} {α : Type*} [MeasurableSpace α]
    (k : ℕ) (f : (Fin k → Fin M) → α) :
    Measurable (fun ω ↦ f (prefixView k ω)) :=
  (measurable_of_countable f).comp (measurable_prefixView k)

end FinitePrefixViews

section Expectations

variable {M : ℕ}

private def rangeEquivFin (k : ℕ) : Fin k ≃ (Finset.range k) where
  toFun j := ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  invFun i := ⟨i.val, Finset.mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact finite-sum Bochner integral formula for any function factoring through `prefixView k`. -/
theorem integral_comp_prefixView {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ → PMF (Fin M)) (k : ℕ) (f : (Fin k → Fin M) → E) :
    ∫ ω, f (prefixView k ω) ∂coordSampleMeasure p =
      ∑ u : Fin k → Fin M, (∏ j : Fin k, (p j.val (u j)).toReal) • f u := by
  let g : (Π i : Finset.range k, Fin M) → E := fun y ↦ f (fun j : Fin k ↦ y (rangeEquivFin k j))
  have hcomp : (fun ω ↦ f (prefixView k ω)) = fun ω ↦ g ((Finset.range k).restrict ω) := by
    ext ω; rfl
  rw [hcomp, coordSampleMeasure_def]
  have hfin : Integrable g (Measure.pi fun i : Finset.range k ↦ (p i.val).toMeasure) :=
    Integrable.of_finite
  have hint := MeasureTheory.integral_restrict_infinitePi
    (μ := fun n ↦ (p n).toMeasure) (s := Finset.range k) (f := g) hfin.aestronglyMeasurable
  rw [hint, integral_fintype hfin]
  let eqv : (Fin k → Fin M) ≃ (Π i : Finset.range k, Fin M) :=
    Equiv.piCongrLeft (fun _ ↦ Fin M) (rangeEquivFin k)
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hgu : g (eqv u) = f u := by
    dsimp [g, eqv, Equiv.piCongrLeft, rangeEquivFin]
    congr 1
  have hmeas : (Measure.pi fun i : Finset.range k ↦ (p i.val).toMeasure).real {eqv u} =
      ∏ j : Fin k, (p j.val (u j)).toReal := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rw [← Equiv.prod_comp (rangeEquivFin k)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [eqv, Equiv.piCongrLeft, rangeEquivFin]
  rw [hgu, hmeas]

/-- Any function into a seminormed additive group factoring through `prefixView k` is integrable
under `coordSampleMeasure p`. -/
theorem integrable_comp_prefixView {E : Type*} [NormedAddCommGroup E]
    (p : ℕ → PMF (Fin M)) (k : ℕ) (f : (Fin k → Fin M) → E) :
    Integrable (fun ω ↦ f (prefixView k ω)) (coordSampleMeasure p) := by
  let g : (Π i : Finset.range k, Fin M) → E := fun y ↦ f (fun j : Fin k ↦ y (rangeEquivFin k j))
  have hcomp : (fun ω ↦ f (prefixView k ω)) = fun ω ↦ g ((Finset.range k).restrict ω) := by
    ext ω; rfl
  rw [hcomp, coordSampleMeasure_def]
  have hm : Measurable ((Finset.range k).restrict : (ℕ → Fin M) → _) :=
    Finset.measurable_restrict (Finset.range k)
  have hmp : MeasurePreserving (Finset.range k).restrict
      (Measure.infinitePi fun n ↦ (p n).toMeasure)
      (Measure.pi fun i : Finset.range k ↦ (p i.val).toMeasure) :=
    ⟨hm, Measure.infinitePi_map_restrict (fun n ↦ (p n).toMeasure)⟩
  exact hmp.integrable_comp_of_integrable (Integrable.of_finite : Integrable g _)

/-- One-step conditional expectation tower identity:
`𝔼[f (prefixView k ω) (ω k)] = 𝔼[∑ i, p k i • f (prefixView k ω) i]`. -/
theorem integral_prefix_step_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ → PMF (Fin M)) (k : ℕ) (f : (Fin k → Fin M) → Fin M → E) :
    ∫ ω, f (prefixView k ω) (ω k) ∂coordSampleMeasure p =
      ∫ ω, (∑ i : Fin M, (p k i).toReal • f (prefixView k ω) i) ∂coordSampleMeasure p := by
  let fNext : (Fin (k + 1) → Fin M) → E := fun u ↦ f (Fin.init u) (u (Fin.last k))
  have hlhs : (fun ω ↦ f (prefixView k ω) (ω k)) = fun ω ↦ fNext (prefixView (k + 1) ω) := by
    ext ω
    have hinit : Fin.init (prefixView (k + 1) ω) = prefixView k ω := by
      ext j; simp [Fin.init_def]
    simp [fNext, hinit, Fin.last]
  let fPrev : (Fin k → Fin M) → E := fun u ↦ ∑ i : Fin M, (p k i).toReal • f u i
  have hrhs : (fun ω ↦ ∑ i : Fin M, (p k i).toReal • f (prefixView k ω) i) =
      fun ω ↦ fPrev (prefixView k ω) := by
    ext ω; rfl
  rw [hlhs, hrhs, integral_comp_prefixView, integral_comp_prefixView]
  let splitEquiv : (Fin k → Fin M) × Fin M ≃ (Fin (k + 1) → Fin M) :=
    { toFun := fun ⟨u, i⟩ ↦ Fin.snoc (α := fun _ ↦ Fin M) u i
      invFun := fun v ↦ (Fin.init v, v (Fin.last k))
      left_inv := fun ⟨u, i⟩ ↦ by ext j <;> simp
      right_inv := fun v ↦ Fin.snoc_init_self v }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfnext : fNext (splitEquiv (u, i)) = f u i := by simp [splitEquiv, fNext]
  have hprod : ∏ j : Fin (k + 1), (p j.val (splitEquiv (u, i) j)).toReal =
      (∏ j : Fin k, (p j.val (u j)).toReal) * (p k i).toReal := by
    change ∏ j : Fin (k + 1), (p j.val (Fin.snoc (α := fun _ ↦ Fin M) u i j)).toReal =
      (∏ j : Fin k, (p j.val (u j)).toReal) * (p k i).toReal
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hfnext, hprod, smul_smul]

/-- Scalar `ℝ` specialization of `integral_prefix_step_eq`. -/
theorem integral_prefix_step_real_eq (p : ℕ → PMF (Fin M)) (k : ℕ)
    (f : (Fin k → Fin M) → Fin M → ℝ) :
    ∫ ω, f (prefixView k ω) (ω k) ∂coordSampleMeasure p =
      ∫ ω, (∑ i : Fin M, (p k i).toReal * f (prefixView k ω) i) ∂coordSampleMeasure p :=
  integral_prefix_step_eq p k f

/-- I.i.d. specialization of `integral_prefix_step_eq`. -/
theorem integral_prefix_step_iid_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF (Fin M)) (k : ℕ) (f : (Fin k → Fin M) → Fin M → E) :
    ∫ ω, f (prefixView k ω) (ω k) ∂iidSampleMeasure p =
      ∫ ω, (∑ i : Fin M, (p i).toReal • f (prefixView k ω) i) ∂iidSampleMeasure p :=
  integral_prefix_step_eq (fun _ ↦ p) k f

/-- Uniform specialization of `integral_prefix_step_eq`:
`𝔼[f (prefixView k ω) (ω k)] = 𝔼[(M : ℝ)⁻¹ • ∑ i, f (prefixView k ω) i]`. -/
theorem integral_prefix_step_uniform_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NeZero M] (k : ℕ) (f : (Fin k → Fin M) → Fin M → E) :
    ∫ ω, f (prefixView k ω) (ω k) ∂uniformIidMeasure M =
      ∫ ω, ((M : ℝ)⁻¹ • ∑ i : Fin M, f (prefixView k ω) i) ∂uniformIidMeasure M := by
  rw [uniformIidMeasure_def, integral_prefix_step_iid_eq]
  congr 1; ext ω
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [uniformFinPMF_apply]

/-- Multi-step block expectation tower identity: for `k₀ K : ℕ`, averaging over `blockView k₀ K ω`
factors inside the integral over `prefixView k₀ ω`. -/
theorem integral_prefix_block_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ → PMF (Fin M)) (k₀ K : ℕ)
    (f : (Fin k₀ → Fin M) → (Fin K → Fin M) → E) :
    ∫ ω, f (prefixView k₀ ω) (blockView k₀ K ω) ∂coordSampleMeasure p =
      ∫ ω, (∑ v : Fin K → Fin M,
        (∏ j : Fin K, (p (k₀ + j.val) (v j)).toReal) • f (prefixView k₀ ω) v)
        ∂coordSampleMeasure p := by
  let fTot : (Fin (k₀ + K) → Fin M) → E := fun w ↦
    f (fun j : Fin k₀ ↦ w (Fin.castAdd K j)) (fun j : Fin K ↦ w (Fin.natAdd k₀ j))
  have hlhs : (fun ω ↦ f (prefixView k₀ ω) (blockView k₀ K ω)) =
      fun ω ↦ fTot (prefixView (k₀ + K) ω) := by
    ext ω; rfl
  let fPrev : (Fin k₀ → Fin M) → E := fun u ↦
    ∑ v : Fin K → Fin M, (∏ j : Fin K, (p (k₀ + j.val) (v j)).toReal) • f u v
  have hrhs : (fun ω ↦ ∑ v : Fin K → Fin M,
      (∏ j : Fin K, (p (k₀ + j.val) (v j)).toReal) • f (prefixView k₀ ω) v) =
      fun ω ↦ fPrev (prefixView k₀ ω) := by
    ext ω; rfl
  rw [hlhs, hrhs, integral_comp_prefixView, integral_comp_prefixView]
  let splitEquiv : (Fin k₀ → Fin M) × (Fin K → Fin M) ≃ (Fin (k₀ + K) → Fin M) :=
    { toFun := fun ⟨u, v⟩ ↦ Fin.append u v
      invFun := fun w ↦ (fun j ↦ w (Fin.castAdd K j), fun j ↦ w (Fin.natAdd k₀ j))
      left_inv := fun ⟨u, v⟩ ↦ by
        ext j
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun w ↦ by
        funext j
        dsimp only
        by_cases hj : j.val < k₀
        · have hcast : Fin.castAdd K ⟨j.val, hj⟩ = j := Fin.ext rfl
          rw [← hcast, Fin.append_left]
        · have hk : j.val - k₀ < K := by omega
          have hnat : Fin.natAdd k₀ ⟨j.val - k₀, hk⟩ = j := by
            ext; dsimp; omega
          rw [← hnat, Fin.append_right] }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfv : fTot (splitEquiv (u, v)) = f u v := by
    dsimp [fTot, splitEquiv]
    congr 1 <;> ext j <;> simp [Fin.append_left, Fin.append_right]
  have hprod : ∏ j : Fin (k₀ + K), (p j.val (splitEquiv (u, v) j)).toReal =
      (∏ j : Fin k₀, (p j.val (u j)).toReal) * (∏ j : Fin K, (p (k₀ + j.val) (v j)).toReal) := by
    change ∏ j : Fin (k₀ + K), (p j.val (Fin.append u v j)).toReal =
      (∏ j : Fin k₀, (p j.val (u j)).toReal) * (∏ j : Fin K, (p (k₀ + j.val) (v j)).toReal)
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]
  rw [hfv, hprod, smul_smul]

/-- I.i.d. epoch tower identity: integrating `f (prefixView k₀ ω) (blockView k₀ K ω)` equals
iterated expectation over independent fresh draws `η : ℕ → Fin M`. -/
theorem integral_prefix_block_iid_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF (Fin M)) (k₀ K : ℕ)
    (f : (Fin k₀ → Fin M) → (Fin K → Fin M) → E) :
    ∫ ω, f (prefixView k₀ ω) (blockView k₀ K ω) ∂iidSampleMeasure p =
      ∫ ω, (∫ η, f (prefixView k₀ ω) (prefixView K η) ∂iidSampleMeasure p)
        ∂iidSampleMeasure p := by
  rw [iidSampleMeasure_def, integral_prefix_block_eq]
  congr 1; ext ω
  exact (integral_comp_prefixView (fun _ ↦ p) K (f (prefixView k₀ ω))).symm

/-- Scalar nonnegativity preservation for prefix expectations. -/
theorem integral_comp_prefixView_nonneg (p : ℕ → PMF (Fin M)) (k : ℕ)
    {f : (Fin k → Fin M) → ℝ} (hf : ∀ u, 0 ≤ f u) :
    0 ≤ ∫ ω, f (prefixView k ω) ∂coordSampleMeasure p :=
  integral_nonneg fun ω ↦ hf (prefixView k ω)

/-- Scalar monotonicity for prefix expectations. -/
theorem integral_comp_prefixView_mono (p : ℕ → PMF (Fin M)) (k : ℕ)
    {f g : (Fin k → Fin M) → ℝ} (hfg : ∀ u, f u ≤ g u) :
    ∫ ω, f (prefixView k ω) ∂coordSampleMeasure p ≤
      ∫ ω, g (prefixView k ω) ∂coordSampleMeasure p :=
  integral_mono (integrable_comp_prefixView p k f) (integrable_comp_prefixView p k g)
    fun ω ↦ hfg (prefixView k ω)

end Expectations

section Witnesses

private lemma sum_fin_one_fun {α : Type*} [AddCommMonoid α] (F : (Fin 1 → Fin 2) → α) :
    ∑ u : Fin 1 → Fin 2, F u = F (fun _ ↦ 0) + F (fun _ ↦ 1) := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun a _ ↦ a
      invFun := fun u ↦ u 0
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  rfl

private lemma sum_fin_two_fun {α : Type*} [AddCommMonoid α] (F : (Fin 2 → Fin 2) → α) :
    ∑ u : Fin 2 → Fin 2, F u =
      F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk]
  abel

/-- Positive witness: on `Fin 2` with biased distribution `(1/3, 2/3)`, the expected value of
`ω 0 + 2 * ω 1` under `iidSampleMeasure p` equals `2`. -/
theorem exists_nontrivial_coordSampleMeasure_witness :
    ∃ (p : PMF (Fin 2)),
      (p 0).toReal = 1 / 3 ∧ (p 1).toReal = 2 / 3 ∧
      ∫ ω, (if ω 0 = 0 then (0 : ℝ) else 1) + 2 * (if ω 1 = 0 then (0 : ℝ) else 1)
        ∂iidSampleMeasure p = 2 := by
  let p : PMF (Fin 2) := PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3)
    (by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, one_ne_zero, Fin.isValue]
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_self] <;> norm_num)
  have hp0 : (p 0).toReal = 1 / 3 := by simp [p]
  have hp1 : (p 1).toReal = 2 / 3 := by simp [p, ENNReal.toReal_div]
  let f : (Fin 2 → Fin 2) → ℝ := fun u ↦
    (if u 0 = 0 then (0 : ℝ) else 1) + 2 * (if u 1 = 0 then (0 : ℝ) else 1)
  have hf_eq : (fun ω ↦ (if ω 0 = 0 then (0 : ℝ) else 1) +
      2 * (if ω 1 = 0 then (0 : ℝ) else 1)) = fun ω ↦ f (prefixView 2 ω) := by
    ext ω; rfl
  refine ⟨p, hp0, hp1, ?_⟩
  rw [hf_eq, iidSampleMeasure_def, integral_comp_prefixView]
  simp only [Fin.prod_univ_two, Fin.isValue]
  rw [sum_fin_two_fun]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f, smul_eq_mul,
    Fin.isValue]
  rw [hp0, hp1]
  norm_num

/-- Negative separation witness: biased `(1/3, 2/3)` coordinate sampling produces expectation `2/3`
for the indicator `1_{ω 0 = 1}`, strictly different from the uniform coordinate measure value
`1/2`. -/
theorem exists_nonuniform_not_uniformIidMeasure_integral :
    ∃ (p : PMF (Fin 2)),
      ∫ ω, (if ω 0 = 1 then (1 : ℝ) else 0) ∂iidSampleMeasure p ≠
        ∫ ω, (if ω 0 = 1 then (1 : ℝ) else 0) ∂uniformIidMeasure 2 := by
  let p : PMF (Fin 2) := PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ≥0∞) else 2 / 3)
    (by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, one_ne_zero, Fin.isValue]
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_self] <;> norm_num)
  have h1 : ∫ ω, (if ω 0 = 1 then (1 : ℝ) else 0) ∂iidSampleMeasure p = 2 / 3 := by
    let f : (Fin 1 → Fin 2) → ℝ := fun u ↦ if u 0 = 1 then (1 : ℝ) else 0
    have hcomp : (fun ω : ℕ → Fin 2 ↦ if ω 0 = 1 then (1 : ℝ) else 0) =
        fun ω ↦ f (prefixView 1 ω) := by ext ω; rfl
    rw [hcomp, iidSampleMeasure_def, integral_comp_prefixView, sum_fin_one_fun]
    simp [f, p, ENNReal.toReal_div]
  have h2 : ∫ ω, (if ω 0 = 1 then (1 : ℝ) else 0) ∂uniformIidMeasure 2 = 1 / 2 := by
    let f : (Fin 1 → Fin 2) → ℝ := fun u ↦ if u 0 = 1 then (1 : ℝ) else 0
    have hcomp : (fun ω : ℕ → Fin 2 ↦ if ω 0 = 1 then (1 : ℝ) else 0) =
        fun ω ↦ f (prefixView 1 ω) := by ext ω; rfl
    rw [hcomp, uniformIidMeasure_def, iidSampleMeasure_def, integral_comp_prefixView,
      sum_fin_one_fun]
    simp [f]
  refine ⟨p, ?_⟩
  rw [h1, h2]
  norm_num

end Witnesses

end Optimization
