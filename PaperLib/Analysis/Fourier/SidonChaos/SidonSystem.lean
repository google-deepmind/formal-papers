module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# General $\ell_q$-Sidon Systems

This module develops the general measure-theoretic framework of $\ell_q$-Sidon systems on an
arbitrary measure space $(\Omega, \mu)$:

1. Extended-nonnegative (`ℝ≥0∞`) definitions of `(q, C)`-Sidon systems
   (`MeasureTheory.IsQSidonSystemWith`), $\ell_q$-Sidon systems (`MeasureTheory.IsQSidonSystem`),
   and $1$-Sidon systems (`MeasureTheory.IsSidonSystem`), avoiding `ENNReal.toReal ⊤ = 0` pitfalls,
   together with real-valued characterizations under finite essential suprema
   (`MeasureTheory.isQSidonSystemWith_iff_toReal`, `MeasureTheory.eLpNormEssSup_sum_mul_ne_top`)
   and the `q = 1` specialization (`MeasureTheory.isQSidonSystemWith_one_iff`).
2. Structural permanence properties: finite-sequence $\ell_q$ monotonicity
   (`MeasureTheory.rpow_sum_rpow_le_of_le`), exponent monotonicity
   (`MeasureTheory.IsQSidonSystemWith.mono_exponent`, `MeasureTheory.IsQSidonSystem.mono_exponent`),
   subset and embedding inheritance (`MeasureTheory.IsQSidonSystemWith.comp_embedding`,
   `MeasureTheory.IsQSidonSystem.comp_embedding`), measure-preserving pullback
   (`MeasureTheory.IsQSidonSystemWith.comp_measurePreserving`,
   `MeasureTheory.IsQSidonSystem.comp_measurePreserving`), unimodular scaling
   (`MeasureTheory.IsQSidonSystemWith.mul_unimodular`,
   `MeasureTheory.IsQSidonSystem.mul_unimodular`), a.e. congruence
   (`MeasureTheory.IsQSidonSystemWith.congr_ae`), and bounded-combination criteria
   (`MeasureTheory.IsQSidonSystemWith.of_sup_le`,
   `MeasureTheory.IsQSidonSystemWith.of_sup_le_of_nonneg`).
3. Non-vacuity and sharpness witnesses: the single Rademacher sign on `ℤˣ` is `(1, 1)`-Sidon
   (`MeasureTheory.rademacherUnit_isQSidonSystemWith`,
   `MeasureTheory.rademacherUnit_isSidonSystem`), whereas the linearly dependent constant pair on
   `Bool` is not $\ell_q$-Sidon for any `q > 0` (`MeasureTheory.not_isQSidonSystem_const_bool`).

## Main declarations

* `MeasureTheory.IsQSidonSystemWith`, `MeasureTheory.IsQSidonSystem`,
  `MeasureTheory.IsSidonSystem`: `(q, C)`-Sidon, $\ell_q$-Sidon, and Sidon system predicates.
* `MeasureTheory.isQSidonSystemWith_def`, `MeasureTheory.isQSidonSystem_def`,
  `MeasureTheory.isSidonSystem_def`, `MeasureTheory.eLpNormEssSup_sum_mul_ne_top`,
  `MeasureTheory.isQSidonSystemWith_iff_toReal`, `MeasureTheory.isQSidonSystemWith_one_iff`:
  definitional and `ℝ`-valued characterizations.
* `MeasureTheory.rpow_sum_rpow_le_of_le`, `MeasureTheory.IsQSidonSystemWith.mono_exponent`,
  `MeasureTheory.IsQSidonSystem.mono_exponent`, `MeasureTheory.IsQSidonSystemWith.comp_embedding`,
  `MeasureTheory.IsQSidonSystem.comp_embedding`,
  `MeasureTheory.IsQSidonSystemWith.comp_measurePreserving`,
  `MeasureTheory.IsQSidonSystem.comp_measurePreserving`,
  `MeasureTheory.IsQSidonSystemWith.mul_unimodular`,
  `MeasureTheory.IsQSidonSystem.mul_unimodular`, `MeasureTheory.IsQSidonSystemWith.congr_ae`,
  `MeasureTheory.IsQSidonSystemWith.of_sup_le`,
  `MeasureTheory.IsQSidonSystemWith.of_sup_le_of_nonneg`: structural calculus.
* `MeasureTheory.rademacherUnit_isQSidonSystemWith`, `MeasureTheory.rademacherUnit_isSidonSystem`,
  `MeasureTheory.not_isQSidonSystem_const_bool`: positive and negative witnesses.

## References

* Anna Kazakova, *Sidon-type inequalities for $p$-adic analogues of Rademacher chaos*,
  arXiv:2604.27181 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### Definitions and Core Characterizations -/

section Definitions

/-- A family `γ : ι → Ω → ℂ` on a measure space `(Ω, μ)` is a `(q, C)`-Sidon system with
respect to `μ` if for every finite subset `s : Finset ι` and every scalar family `a : ι → ℂ`,
`ENNReal.ofReal ((∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)) ≤`
`ENNReal.ofReal C * eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ`.
Using `ℝ≥0∞` ensures that an infinite essential supremum on the right-hand side satisfies the
inequality whenever `C > 0` without collapsing `ENNReal.toReal ⊤` to `0`. -/
@[expose] def IsQSidonSystemWith {ι Ω : Type*} [MeasurableSpace Ω] (q C : ℝ)
    (γ : ι → Ω → ℂ) (μ : Measure Ω) : Prop :=
  ∀ (s : Finset ι) (a : ι → ℂ),
    ENNReal.ofReal ((∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)) ≤
      ENNReal.ofReal C * eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ

/-- Definitional expansion of `MeasureTheory.IsQSidonSystemWith`. -/
theorem isQSidonSystemWith_def {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} :
    IsQSidonSystemWith q C γ μ ↔
      ∀ (s : Finset ι) (a : ι → ℂ),
        ENNReal.ofReal ((∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)) ≤
          ENNReal.ofReal C * eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ :=
  Iff.rfl

/-- A family `γ : ι → Ω → ℂ` on `(Ω, μ)` is an `ℓ_q`-Sidon system if there exists `C > 0` such
that `γ` is a `(q, C)`-Sidon system with respect to `μ`. -/
@[expose] def IsQSidonSystem {ι Ω : Type*} [MeasurableSpace Ω] (q : ℝ)
    (γ : ι → Ω → ℂ) (μ : Measure Ω) : Prop :=
  ∃ C > 0, IsQSidonSystemWith q C γ μ

/-- Definitional expansion of `MeasureTheory.IsQSidonSystem`. -/
theorem isQSidonSystem_def {ι Ω : Type*} [MeasurableSpace Ω] {q : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} :
    IsQSidonSystem q γ μ ↔ ∃ C > 0, IsQSidonSystemWith q C γ μ :=
  Iff.rfl

/-- A family `γ : ι → Ω → ℂ` on `(Ω, μ)` is a Sidon system if it is a `1`-Sidon system. -/
@[expose] def IsSidonSystem {ι Ω : Type*} [MeasurableSpace Ω]
    (γ : ι → Ω → ℂ) (μ : Measure Ω) : Prop :=
  IsQSidonSystem 1 γ μ

/-- Definitional expansion of `MeasureTheory.IsSidonSystem`. -/
theorem isSidonSystem_def {ι Ω : Type*} [MeasurableSpace Ω]
    {γ : ι → Ω → ℂ} {μ : Measure Ω} :
    IsSidonSystem γ μ ↔ IsQSidonSystem 1 γ μ :=
  Iff.rfl

/-- If every `γ i` has finite essential supremum on `(Ω, μ)`, then every finite linear
combination `ω ↦ ∑ i ∈ s, a i * γ i ω` has finite essential supremum. -/
theorem eLpNormEssSup_sum_mul_ne_top {ι Ω : Type*} [MeasurableSpace Ω]
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (hγ : ∀ i, eLpNormEssSup (γ i) μ ≠ ⊤)
    (s : Finset ι) (a : ι → ℂ) :
    eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ ≠ ⊤ := by
  have h_ae : ∀ᵐ ω ∂μ, ∀ i ∈ s, ‖γ i ω‖ₑ ≤ eLpNormEssSup (γ i) μ :=
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ae_le_eLpNormEssSup
  have h_bound : ∀ᵐ ω ∂μ,
      ‖∑ i ∈ s, a i * γ i ω‖ₑ ≤ ∑ i ∈ s, ‖a i‖ₑ * eLpNormEssSup (γ i) μ := by
    filter_upwards [h_ae] with ω hω
    calc
      ‖∑ i ∈ s, a i * γ i ω‖ₑ
          ≤ ∑ i ∈ s, ‖a i * γ i ω‖ₑ := eNorm_sum_le _ _
      _ = ∑ i ∈ s, ‖a i‖ₑ * ‖γ i ω‖ₑ := by simp_rw [eNorm_mul]
      _ ≤ ∑ i ∈ s, ‖a i‖ₑ * eLpNormEssSup (γ i) μ :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (hω i hi) _
  have hle := eLpNormEssSup_le_of_ae_eNorm_bound h_bound
  have hfin_sum : (∑ i ∈ s, ‖a i‖ₑ * eLpNormEssSup (γ i) μ) < ⊤ := by
    rw [ENNReal.sum_lt_top]
    intro i _
    exact ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.mpr (hγ i))
  exact (hle.trans_lt hfin_sum).ne

/-- Under `0 ≤ C` and finiteness of essential suprema for all finite linear combinations,
`IsQSidonSystemWith q C γ μ` is equivalent to the real-valued inequality
`(∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤ C * (eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ).toReal`. -/
theorem isQSidonSystemWith_iff_toReal {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (hC : 0 ≤ C)
    (hfin : ∀ (s : Finset ι) (a : ι → ℂ),
      eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ ≠ ⊤) :
    IsQSidonSystemWith q C γ μ ↔
      ∀ (s : Finset ι) (a : ι → ℂ),
        (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤
          C * (eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ).toReal := by
  rw [isQSidonSystemWith_def]
  refine forall₂_congr fun s a ↦ ?_
  have hrhs_nonneg : 0 ≤ C * (eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ).toReal :=
    mul_nonneg hC ENNReal.toReal_nonneg
  nth_rw 1 [← ENNReal.ofReal_toReal (hfin s a)]
  rw [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff hrhs_nonneg]

/-- Specialization of `MeasureTheory.IsQSidonSystemWith` to exponent `q = 1`. -/
theorem isQSidonSystemWith_one_iff {ι Ω : Type*} [MeasurableSpace Ω] {C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} :
    IsQSidonSystemWith 1 C γ μ ↔
      ∀ (s : Finset ι) (a : ι → ℂ),
        ENNReal.ofReal (∑ i ∈ s, ‖a i‖) ≤
          ENNReal.ofReal C * eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ := by
  simp [isQSidonSystemWith_def]

@[simp]
theorem isQSidonSystemWith_of_isEmpty {ι Ω : Type*} [IsEmpty ι] [MeasurableSpace Ω]
    {q C : ℝ} {γ : ι → Ω → ℂ} {μ : Measure Ω} (hq : q ≠ 0) :
    IsQSidonSystemWith q C γ μ := by
  intro s a
  have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
  simp [hs, hq]

@[simp]
theorem isQSidonSystem_of_isEmpty {ι Ω : Type*} [IsEmpty ι] [MeasurableSpace Ω]
    {q : ℝ} {γ : ι → Ω → ℂ} {μ : Measure Ω} (hq : q ≠ 0) :
    IsQSidonSystem q γ μ :=
  ⟨1, zero_lt_one, isQSidonSystemWith_of_isEmpty hq⟩

@[simp]
theorem isSidonSystem_of_isEmpty {ι Ω : Type*} [IsEmpty ι] [MeasurableSpace Ω]
    {γ : ι → Ω → ℂ} {μ : Measure Ω} :
    IsSidonSystem γ μ :=
  isQSidonSystem_of_isEmpty one_ne_zero

/-- A `(q, C)`-Sidon system with `0 < C` is an `ℓ_q`-Sidon system. -/
theorem IsQSidonSystemWith.isQSidonSystem {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q C γ μ) (hC : 0 < C) :
    IsQSidonSystem q γ μ :=
  ⟨C, hC, h⟩

/-- Increasing the Sidon constant preserves the `(q, C)`-Sidon property. -/
theorem IsQSidonSystemWith.mono_const {ι Ω : Type*} [MeasurableSpace Ω] {q C₁ C₂ : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q C₁ γ μ) (hC : C₁ ≤ C₂) :
    IsQSidonSystemWith q C₂ γ μ := fun s a ↦
  (h s a).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

end Definitions

/-! ### Structural Properties -/

section Structural

/-- Finite-sequence monotonicity (`ℓ_{q₂} ≤ ℓ_{q₁}`): for any finite set `s`, nonnegative
scalars `f` on `s`, and exponents `0 < q₁ ≤ q₂`,
`(∑ i ∈ s, f i ^ q₂) ^ (1 / q₂) ≤ (∑ i ∈ s, f i ^ q₁) ^ (1 / q₁)`. -/
theorem rpow_sum_rpow_le_of_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    (∑ i ∈ s, f i ^ q₂) ^ (1 / q₂) ≤ (∑ i ∈ s, f i ^ q₁) ^ (1 / q₁) := by
  classical
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  induction s using Finset.induction with
  | empty => simp [hq₁.ne', hq₂.ne']
  | @insert a s ha ih =>
      have hf_a : 0 ≤ f a := hf a (mem_insert_self a s)
      have hf_s : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
      have hih : (∑ i ∈ s, f i ^ q₂) ^ (1 / q₂) ≤ (∑ i ∈ s, f i ^ q₁) ^ (1 / q₁) := ih hf_s
      set S₁ : ℝ := (∑ i ∈ s, f i ^ q₁) ^ (1 / q₁)
      have hS₁_nonneg : 0 ≤ S₁ :=
        Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf_s i hi) _) _
      have hS₂_nonneg : 0 ≤ ∑ i ∈ s, f i ^ q₂ :=
        Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf_s i hi) _
      have hS₂_le : ∑ i ∈ s, f i ^ q₂ ≤ S₁ ^ q₂ := by
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg hS₂_nonneg _) hih hq₂.le
        rwa [← Real.rpow_mul hS₂_nonneg, one_div_mul_cancel hq₂.ne', Real.rpow_one] at hpow
      have hS₁_eq : S₁ ^ q₁ = ∑ i ∈ s, f i ^ q₁ := by
        have hsum₁_nonneg : 0 ≤ ∑ i ∈ s, f i ^ q₁ :=
          Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf_s i hi) _
        dsimp [S₁]
        rw [← Real.rpow_mul hsum₁_nonneg, one_div_mul_cancel hq₁.ne', Real.rpow_one]
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc
        (f a ^ q₂ + ∑ i ∈ s, f i ^ q₂) ^ (1 / q₂)
            ≤ (f a ^ q₂ + S₁ ^ q₂) ^ (1 / q₂) := by
                gcongr
        _ ≤ (f a ^ q₁ + S₁ ^ q₁) ^ (1 / q₁) :=
            Real.rpow_add_rpow_le hf_a hS₁_nonneg hq₁ hq
        _ = (f a ^ q₁ + ∑ i ∈ s, f i ^ q₁) ^ (1 / q₁) := by rw [hS₁_eq]

/-- Exponent monotonicity for `(q, C)`-Sidon systems: if `0 < q₁ ≤ q₂` and `γ` is `(q₁, C)`-Sidon,
then `γ` is `(q₂, C)`-Sidon. -/
theorem IsQSidonSystemWith.mono_exponent {ι Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q₁ C γ μ)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    IsQSidonSystemWith q₂ C γ μ := fun s a ↦
  (ENNReal.ofReal_le_ofReal
    (rpow_sum_rpow_le_of_le s (fun _ _ ↦ norm_nonneg _) hq₁ hq)).trans (h s a)

/-- Exponent monotonicity for `ℓ_q`-Sidon systems: if `0 < q₁ ≤ q₂` and `γ` is `ℓ_{q₁}`-Sidon,
then `γ` is `ℓ_{q₂}`-Sidon. -/
theorem IsQSidonSystem.mono_exponent {ι Ω : Type*} [MeasurableSpace Ω] {q₁ q₂ : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystem q₁ γ μ)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    IsQSidonSystem q₂ γ μ :=
  let ⟨C, hC, hq₁C⟩ := h
  ⟨C, hC, hq₁C.mono_exponent hq₁ hq⟩

/-- Any Sidon system (`q = 1`) is an `ℓ_q`-Sidon system for every `q ≥ 1`. -/
theorem IsSidonSystem.isQSidonSystem_of_one_le {ι Ω : Type*} [MeasurableSpace Ω] {q : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsSidonSystem γ μ) (hq : 1 ≤ q) :
    IsQSidonSystem q γ μ :=
  (isSidonSystem_def.mp h).mono_exponent one_pos hq

/-- Reindexing and subset inheritance: precomposing a `(q, C)`-Sidon system by an embedding
`e : ι' ↪ ι` yields a `(q, C)`-Sidon system. -/
theorem IsQSidonSystemWith.comp_embedding {ι ι' Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q C γ μ) (e : ι' ↪ ι) :
    IsQSidonSystemWith q C (fun j ω ↦ γ (e j) ω) μ := by
  classical
  intro s a
  let b : ι → ℂ := Function.extend e a 0
  have hb : ∀ j, b (e j) = a j := fun j ↦ e.injective.extend_apply a 0 j
  have hsum_norm : ∑ i ∈ s.map e, ‖b i‖ ^ q = ∑ j ∈ s, ‖a j‖ ^ q := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hb j]
  have hsum_fn : (fun ω ↦ ∑ i ∈ s.map e, b i * γ i ω) =
      fun ω ↦ ∑ j ∈ s, a j * γ (e j) ω := by
    ext ω
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hb j]
  have hs := h (s.map e) b
  rwa [hsum_norm, hsum_fn] at hs

/-- Reindexing and subset inheritance for `ℓ_q`-Sidon systems. -/
theorem IsQSidonSystem.comp_embedding {ι ι' Ω : Type*} [MeasurableSpace Ω] {q : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystem q γ μ) (e : ι' ↪ ι) :
    IsQSidonSystem q (fun j ω ↦ γ (e j) ω) μ :=
  let ⟨C, hC, hqC⟩ := h
  ⟨C, hC, hqC.comp_embedding e⟩

/-- Measure-preserving pullback: if `Φ : Ω' → Ω` is measure-preserving from `μ'` to `μ` and each
`γ i` is `AEStronglyMeasurable` w.r.t. `μ`, then `(γ i ∘ Φ)` is `(q, C)`-Sidon w.r.t. `μ'`. -/
theorem IsQSidonSystemWith.comp_measurePreserving {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {q C : ℝ} {γ : ι → Ω → ℂ} {μ : Measure Ω} {μ' : Measure Ω'}
    {Φ : Ω' → Ω} (h : IsQSidonSystemWith q C γ μ) (hΦ : MeasurePreserving Φ μ' μ)
    (hγ : ∀ i, AEStronglyMeasurable (γ i) μ) :
    IsQSidonSystemWith q C (fun i ↦ γ i ∘ Φ) μ' := by
  intro s a
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ (hγ i).const_mul (a i)
  have hess : eLpNormEssSup (fun ω' ↦ ∑ i ∈ s, a i * (γ i ∘ Φ) ω') μ' =
      eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ := by
    have hmap := eLpNormEssSup_map_measure (f := Φ) (μ := μ')
      (g := fun ω ↦ ∑ i ∈ s, a i * γ i ω) (hΦ.map_eq.symm ▸ hmeas) hΦ.aemeasurable
    rw [hΦ.map_eq] at hmap
    exact hmap.symm
  rw [hess]
  exact h s a

/-- Measure-preserving pullback for `ℓ_q`-Sidon systems. -/
theorem IsQSidonSystem.comp_measurePreserving {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {q : ℝ} {γ : ι → Ω → ℂ} {μ : Measure Ω} {μ' : Measure Ω'}
    {Φ : Ω' → Ω} (h : IsQSidonSystem q γ μ) (hΦ : MeasurePreserving Φ μ' μ)
    (hγ : ∀ i, AEStronglyMeasurable (γ i) μ) :
    IsQSidonSystem q (fun i ↦ γ i ∘ Φ) μ' :=
  let ⟨C, hC, hqC⟩ := h
  ⟨C, hC, hqC.comp_measurePreserving hΦ hγ⟩

/-- Unimodular coefficient scaling: multiplying each `γ i` by a unit-modulus scalar `u i`
(`‖u i‖ = 1`) preserves the `(q, C)`-Sidon property. -/
theorem IsQSidonSystemWith.mul_unimodular {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q C γ μ)
    {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    IsQSidonSystemWith q C (fun i ω ↦ u i * γ i ω) μ := by
  intro s a
  let a' : ι → ℂ := fun i ↦ a i * u i
  have hsum_norm : ∑ i ∈ s, ‖a' i‖ ^ q = ∑ i ∈ s, ‖a i‖ ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a', hu i]
  have hsum_fn : (fun ω ↦ ∑ i ∈ s, a' i * γ i ω) =
      fun ω ↦ ∑ i ∈ s, a i * (u i * γ i ω) := by
    ext ω
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a', mul_assoc]
  have hs := h s a'
  rwa [hsum_norm, hsum_fn] at hs

/-- Unimodular coefficient scaling for `ℓ_q`-Sidon systems. -/
theorem IsQSidonSystem.mul_unimodular {ι Ω : Type*} [MeasurableSpace Ω] {q : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystem q γ μ)
    {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    IsQSidonSystem q (fun i ω ↦ u i * γ i ω) μ :=
  let ⟨C, hC, hqC⟩ := h
  ⟨C, hC, hqC.mul_unimodular hu⟩

/-- Almost-everywhere congruence: modifying each `γ i` on a `μ`-null set preserves the
`(q, C)`-Sidon property. -/
theorem IsQSidonSystemWith.congr_ae {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ γ' : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystemWith q C γ μ)
    (hγ : ∀ i, γ i =ᵐ[μ] γ' i) :
    IsQSidonSystemWith q C γ' μ := by
  intro s a
  have h_ae : ∀ᵐ ω ∂μ, ∀ i ∈ s, γ i ω = γ' i ω :=
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ hγ i
  have h_eq : (fun ω ↦ ∑ i ∈ s, a i * γ i ω) =ᵐ[μ] (fun ω ↦ ∑ i ∈ s, a i * γ' i ω) := by
    filter_upwards [h_ae] with ω hω
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (a i * ·) (hω i hi)
  rw [← eLpNormEssSup_congr_ae h_eq]
  exact h s a

/-- Almost-everywhere congruence for `ℓ_q`-Sidon systems. -/
theorem IsQSidonSystem.congr_ae {ι Ω : Type*} [MeasurableSpace Ω] {q : ℝ}
    {γ γ' : ι → Ω → ℂ} {μ : Measure Ω} (h : IsQSidonSystem q γ μ)
    (hγ : ∀ i, γ i =ᵐ[μ] γ' i) :
    IsQSidonSystem q γ' μ :=
  let ⟨C, hC, hqC⟩ := h
  ⟨C, hC, hqC.congr_ae hγ⟩

/-- Helper criterion for `IsQSidonSystemWith` when `0 < C`: it suffices to verify the real
inequality `(∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤ C * M` for every `M ≥ 0` bounding
`‖∑ i ∈ s, a i * γ i ω‖` `μ`-almost everywhere. Strict positivity `0 < C` ensures that any
combination with infinite essential supremum holds automatically (`ENNReal.ofReal C * ⊤ = ⊤`). -/
theorem IsQSidonSystemWith.of_sup_le {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (hC : 0 < C)
    (h : ∀ (s : Finset ι) (a : ι → ℂ) (M : ℝ), 0 ≤ M →
      (∀ᵐ ω ∂μ, ‖∑ i ∈ s, a i * γ i ω‖ ≤ M) →
      (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤ C * M) :
    IsQSidonSystemWith q C γ μ := by
  intro s a
  by_cases htop : eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ = ⊤
  · have hC_ne : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hC
    rw [htop, ENNReal.mul_top hC_ne]
    exact le_top
  · set E := eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ
    have hE_ne : eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ ≠ ⊤ := htop
    have h_ae : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, a i * γ i ω‖ ≤ E.toReal := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ] with ω hω
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hE_ne] at hω
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hω
    have hreal := h s a E.toReal ENNReal.toReal_nonneg h_ae
    calc
      ENNReal.ofReal ((∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q))
          ≤ ENNReal.ofReal (C * E.toReal) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C * ENNReal.ofReal E.toReal := ENNReal.ofReal_mul hC.le
      _ = ENNReal.ofReal C * E := by rw [ENNReal.ofReal_toReal hE_ne]

/-- Variant of `MeasureTheory.IsQSidonSystemWith.of_sup_le` allowing `0 ≤ C` under the explicit
assumption that all finite linear combinations have finite essential supremum. -/
theorem IsQSidonSystemWith.of_sup_le_of_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {q C : ℝ}
    {γ : ι → Ω → ℂ} {μ : Measure Ω} (hC : 0 ≤ C)
    (hfin : ∀ (s : Finset ι) (a : ι → ℂ),
      eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ ≠ ⊤)
    (h : ∀ (s : Finset ι) (a : ι → ℂ) (M : ℝ), 0 ≤ M →
      (∀ᵐ ω ∂μ, ‖∑ i ∈ s, a i * γ i ω‖ ≤ M) →
      (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤ C * M) :
    IsQSidonSystemWith q C γ μ := by
  rw [isQSidonSystemWith_iff_toReal hC hfin]
  intro s a
  refine h s a _ ENNReal.toReal_nonneg ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun ω ↦ ∑ i ∈ s, a i * γ i ω) μ] with ω hω
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (hfin s a)] at hω
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hω

end Structural

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the single Rademacher sign `u ↦ ((u : ℤ) : ℂ)` on `ℤˣ` with respect to
the uniform probability measure `(2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))` is a
`(1, 1)`-Sidon system. -/
theorem rademacherUnit_isQSidonSystemWith :
    IsQSidonSystemWith 1 1 (fun (_ : Unit) (u : ℤˣ) ↦ ((u : ℤ) : ℂ))
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ))) := by
  set μ : Measure ℤˣ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ))
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have huniv : μ Set.univ = 0 := by simp [h0]
    have hcalc : μ Set.univ = 1 := by
      simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        smul_eq_mul, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [hcalc] at huniv
    exact one_ne_zero huniv
  intro s a
  by_cases hs : () ∈ s
  · have hs_eq : s = {()} := by
      ext ⟨⟩
      simp [hs]
    have hnorm : ∀ u : ℤˣ, ‖a () * ((u : ℤ) : ℂ)‖ₑ = ‖a ()‖ₑ := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have hess : eLpNormEssSup (fun u : ℤˣ ↦ a () * ((u : ℤ) : ℂ)) μ = ‖a ()‖ₑ := by
      simp only [eLpNormEssSup_eq_essSup_eNorm, hnorm]
      exact essSup_const _ hμ_ne
    simp [hs_eq, hess]
  · have hs_eq : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ h ↦ hs h
    simp [hs_eq]

/-- Positive witness: the single Rademacher sign on `ℤˣ` with respect to the uniform Rademacher
probability measure is a Sidon system. -/
theorem rademacherUnit_isSidonSystem :
    IsSidonSystem (fun (_ : Unit) (u : ℤˣ) ↦ ((u : ℤ) : ℂ))
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℤˣ) + Measure.dirac (-1 : ℤˣ))) :=
  ⟨1, zero_lt_one, rademacherUnit_isQSidonSystemWith⟩

/-- Negative witness: for any `q > 0`, the linearly dependent constant pair
`fun (_ : Bool) (_ : Unit) ↦ (1 : ℂ)` is not an `ℓ_q`-Sidon system with respect to
`Measure.dirac ()`. -/
theorem not_isQSidonSystem_const_bool {q : ℝ} (hq : 0 < q) :
    ¬ IsQSidonSystem q (fun (_ : Bool) (_ : Unit) ↦ (1 : ℂ)) (Measure.dirac ()) := by
  rintro ⟨C, _, h⟩
  let a : Bool → ℂ := fun b ↦ if b then 1 else -1
  have hsum_zero : (fun (_ : Unit) ↦ ∑ b ∈ (Finset.univ : Finset Bool), a b * (1 : ℂ)) = 0 := by
    ext ⟨⟩
    simp [a]
  have hlhs_gt : (1 : ℝ) < (∑ b ∈ (Finset.univ : Finset Bool), ‖a b‖ ^ q) ^ (1 / q) := by
    have hsum : ∑ b ∈ (Finset.univ : Finset Bool), ‖a b‖ ^ q = 2 := by
      simp [a, one_add_one_eq_two]
    rw [hsum]
    exact Real.one_lt_rpow one_lt_two (one_div_pos.mpr hq)
  have hbound := h (Finset.univ : Finset Bool) a
  rw [hsum_zero, eLpNormEssSup_zero, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hbound
  linarith

end Witnesses

end MeasureTheory
