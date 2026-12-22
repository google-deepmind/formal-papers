module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.InformationTheory.Hamming

import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Types, Strong Typicality, Type-Class Bounds, and Hamming Volume Asymptotics

Empirical types, Csiszár–Körner strongly typical sets, Chebyshev concentration, Sanov
method-of-types upper/lower bounds (including conditional fiber quantization), KL continuity,
and Hamming volume asymptotics.

## Main declarations

- `InformationTheory.empiricalTypePMF`, `InformationTheory.empiricalTypeClass`,
  `InformationTheory.condEmpiricalTypeClass`, `InformationTheory.strongTypicalFinset`.
- `InformationTheory.sum_notMem_strongTypicalFinset_le`, `InformationTheory.sum_mem_filter_pi_le`,
  `InformationTheory.exists_typeClass_strongTypical_pi_ge`,
  `InformationTheory.exists_condTypeClass_strongTypical_pi_ge`.
- `InformationTheory.continuousOn_discreteKLDiv_left`,
  `InformationTheory.tendsto_sInf_discreteKLDiv_closed`, `InformationTheory.card_hammingNorm_le`,
  `InformationTheory.tendsto_log_card_hammingNorm_div`.

## References

* Abdelaziz Bounhar, Mireille Sarkiss, Michèle Wigger, *Distributed Detection under Stringent
  Resource Constraints*, arXiv:2601.07989 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### 1. Empirical type distributions and Sanov divergence bridge -/

section EmpiricalType

private lemma sum_filter_eq_card {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ∑ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card = n := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp

private lemma sum_pmf_eq_one {α : Type*} [Fintype α] (P : PMF α) : ∑ a : α, P a = 1 :=
  (show (∑ a : α, P a) = ∑' a : α, P a from (tsum_fintype _).symm).trans P.tsum_coe

/-- Empirical type distribution $\widehat{P}_x \in \mathrm{PMF}(\alpha)$ of `x : Fin n → α`
for `1 ≤ n`. -/
def empiricalTypePMF {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → α) : PMF α :=
  PMF.ofFintype (fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ≥0∞) / n)
    (by
      rw [← ENNReal.sum_div, ← Nat.cast_sum, sum_filter_eq_card x]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n))

/-- Definitional unfolding of `empiricalTypePMF` as a function `α → ℝ≥0∞`. -/
theorem empiricalTypePMF_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → α) :
    (empiricalTypePMF hn x : α → ℝ≥0∞) =
      fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ≥0∞) / n := by rfl

/-- Pointwise evaluation of `empiricalTypePMF hn x` at `a : α`. -/
@[simp, grind =]
theorem empiricalTypePMF_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → α) (a : α) :
    empiricalTypePMF hn x a =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ≥0∞) / n := by rfl

/-- Real-valued pointwise evaluation of `empiricalTypePMF hn x` at `a : α`. -/
theorem toReal_empiricalTypePMF_apply {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → α) (a : α) :
    (empiricalTypePMF hn x a).toReal =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n := by
  rw [empiricalTypePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Support membership characterization for `empiricalTypePMF hn x`. -/
theorem mem_support_empiricalTypePMF_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → α) (a : α) :
    a ∈ (empiricalTypePMF hn x).support ↔ ∃ i : Fin n, x i = a := by
  rw [PMF.mem_support_iff, empiricalTypePMF_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or]
  simp [ENNReal.natCast_ne_top n, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Pushing forward an empirical type along `f : α → β` yields `empiricalTypePMF hn (f ∘ x)`. -/
@[simp]
theorem empiricalTypePMF_map {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) (f : α → β) :
    (empiricalTypePMF hn x).map f = empiricalTypePMF hn (f ∘ x) := by
  ext b; rw [PMF.map_apply, tsum_fintype, empiricalTypePMF_apply]
  have hcard : (∑ a : α, if b = f a then
        (Finset.univ.filter fun i : Fin n ↦ x i = a).card else 0) =
      (Finset.univ.filter fun i : Fin n ↦ (f ∘ x) i = b).card := by
    simp_rw [fun a : α ↦ show (if b = f a then
          (Finset.univ.filter fun i : Fin n ↦ x i = a).card else 0) =
        ∑ i : Fin n, if b = f a ∧ x i = a then 1 else 0 by
      rw [Finset.card_filter]; by_cases h : b = f a <;> simp [h]]
    rw [Finset.sum_comm, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (x i) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
    dsimp only [Function.comp_apply]; by_cases h : f (x i) = b <;> [simp [h]; simp [h, Ne.symm h]]
  rw [← hcard, Nat.cast_sum, ENNReal.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases h : b = f a <;> simp [h, empiricalTypePMF_apply]

/-- First marginal of a joint empirical type on `Fin n → U × V`. -/
theorem empiricalTypePMF_map_fst {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (u : Fin n → U) (v : Fin n → V) :
    (empiricalTypePMF hn (fun i ↦ (u i, v i))).map Prod.fst = empiricalTypePMF hn u :=
  empiricalTypePMF_map hn (fun i ↦ (u i, v i)) Prod.fst

/-- Second marginal of a joint empirical type on `Fin n → U × V`. -/
theorem empiricalTypePMF_map_snd {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (u : Fin n → U) (v : Fin n → V) :
    (empiricalTypePMF hn (fun i ↦ (u i, v i))).map Prod.snd = empiricalTypePMF hn v :=
  empiricalTypePMF_map hn (fun i ↦ (u i, v i)) Prod.snd

/-- `(empiricalTypePMF (Nat.succ_pos m) x).toMeasure` equals
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (m : ℕ)
    (x : Fin (m + 1) → α) :
    (empiricalTypePMF (Nat.succ_pos m) x).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [(empiricalTypePMF (Nat.succ_pos m) x).toMeasure_apply_singleton a
      (measurableSet_singleton a), empiricalTypePMF_apply,
    TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin, ENNReal.div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]

private lemma pmf_ac_iff_support_subset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q P : PMF α) :
    Q.toMeasure ≪ P.toMeasure ↔ Q.support ⊆ P.support := by
  classical
  refine ⟨fun hac a ha ↦ ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s _ hPs ↦ ?_⟩
  · rw [PMF.mem_support_iff] at ha ⊢; intro hPa; apply ha
    have hQ0 := hac (by rw [P.toMeasure_apply_singleton a (measurableSet_singleton a), hPa])
    rwa [Q.toMeasure_apply_singleton a (measurableSet_singleton a)] at hQ0
  · rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hP0 := measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hPs
    rw [P.toMeasure_apply_singleton a (measurableSet_singleton a)] at hP0
    have hQ0 : Q a = 0 := by by_contra hne; exact hsub ((Q.mem_support_iff a).mpr hne) hP0
    rw [Q.toMeasure_apply_singleton a (measurableSet_singleton a), hQ0]

private lemma discreteKLDiv_nonneg_of_pmf_support {α : Type*} [Fintype α] {Q P : PMF α}
    (hsupp : Q.support ⊆ P.support) :
    0 ≤ discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    Q.sum_toReal_eq_one P.sum_toReal_eq_one fun a hPa ↦ by
      have hPa0 : P a = 0 :=
        ((ENNReal.toReal_eq_zero_iff (P a)).mp hPa).resolve_right (P.apply_ne_top a)
      have hQa0 : Q a = 0 := by by_contra hne; exact hsupp ((Q.mem_support_iff a).mpr hne) hPa0
      simp [hQa0]

/-- When `Q.support ⊆ P.support`, `klDiv Q.toMeasure P.toMeasure` equals
`ENNReal.ofReal (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))`. -/
theorem klDiv_toMeasure_eq_ofReal_discreteKLDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q P : PMF α} (hsupp : Q.support ⊆ P.support) :
    klDiv Q.toMeasure P.toMeasure =
      ENNReal.ofReal (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  have hac : Q.toMeasure ≪ P.toMeasure := (pmf_ac_iff_support_subset Q P).mpr hsupp
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr Q.toMeasure P.toMeasure) (μ := Q.toMeasure) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]; congr 1; rw [discreteKLDiv_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul, Measure.real,
    Q.toMeasure_apply_singleton a (measurableSet_singleton a)]
  by_cases hQa : (Q a).toReal = 0
  · simp [hQa]
  · have hPm : P.toMeasure {a} ≠ 0 := by
      rw [P.toMeasure_apply_singleton a (measurableSet_singleton a)]
      exact hsupp ((Q.mem_support_iff a).mpr fun h ↦ hQa (by simp [h]))
    simp only [hQa, ↓reduceIte]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ a hPm (measure_ne_top _ _),
      Measure.real, Measure.real, Q.toMeasure_apply_singleton a (measurableSet_singleton a),
      P.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Under `(empiricalTypePMF (Nat.succ_pos m) x).support ⊆ P.support`,
`ENNReal.ofReal (discreteKLDiv ...)` coincides with `TauCeti.Probability.sanovRate`. -/
theorem discreteKLDiv_empiricalTypePMF_eq_sanovRate {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {m : ℕ} (P : PMF α) {x : Fin (m + 1) → α}
    (hsupp : (empiricalTypePMF (Nat.succ_pos m) x).support ⊆ P.support) :
    ENNReal.ofReal (discreteKLDiv (fun a ↦ (empiricalTypePMF (Nat.succ_pos m) x a).toReal)
        (fun a ↦ (P a).toReal)) =
      TauCeti.Probability.sanovRate P.toMeasure.toProbabilityMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype x) := by
  rw [TauCeti.Probability.sanovRate_def,
    show (P.toMeasure.toProbabilityMeasure : Measure α) = P.toMeasure from rfl,
    ← empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype m x,
    klDiv_toMeasure_eq_ofReal_discreteKLDiv hsupp]

/-- Real-valued equality between `TauCeti.Probability.sanovRate` and `discreteKLDiv`. -/
theorem toReal_sanovRate_empiricalMeasureOfFintype {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {m : ℕ} (P : PMF α) {x : Fin (m + 1) → α}
    (hsupp : (empiricalTypePMF (Nat.succ_pos m) x).support ⊆ P.support) :
    (TauCeti.Probability.sanovRate P.toMeasure.toProbabilityMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype x)).toReal =
      discreteKLDiv (fun a ↦ (empiricalTypePMF (Nat.succ_pos m) x a).toReal)
        (fun a ↦ (P a).toReal) := by
  rw [← discreteKLDiv_empiricalTypePMF_eq_sanovRate P hsupp,
    ENNReal.toReal_ofReal (discreteKLDiv_nonneg_of_pmf_support hsupp)]

/-- The finite type class $\{x \in \alpha^n \mid \widehat{P}_x = Q\}$ for `1 ≤ n`. -/
def empiricalTypeClass {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (Q : PMF α) : Finset (Fin n → α) := by
  classical exact Finset.univ.filter fun x ↦ empiricalTypePMF hn x = Q

/-- Definitional unfolding of `empiricalTypeClass`. -/
theorem empiricalTypeClass_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (Q : PMF α) : empiricalTypeClass hn Q =
      by classical exact Finset.univ.filter fun x ↦ empiricalTypePMF hn x = Q := by rfl

/-- Membership characterization for `empiricalTypeClass`. -/
@[simp, grind =]
theorem mem_empiricalTypeClass_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {Q : PMF α} {x : Fin n → α} : x ∈ empiricalTypeClass hn Q ↔ empiricalTypePMF hn x = Q := by
  classical simp [empiricalTypeClass_def]

/-- The conditional fiber type class $\{v \in V^n \mid \widehat{P}_{u, v} = \nu\}$. -/
def condEmpiricalTypeClass {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 1 ≤ n) (u : Fin n → U) (ν : PMF (U × V)) : Finset (Fin n → V) := by
  classical exact Finset.univ.filter fun v ↦ empiricalTypePMF hn (fun i ↦ (u i, v i)) = ν

/-- Definitional unfolding of `condEmpiricalTypeClass`. -/
theorem condEmpiricalTypeClass_def {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (u : Fin n → U) (ν : PMF (U × V)) :
    condEmpiricalTypeClass hn u ν = by
      classical
      exact Finset.univ.filter fun v ↦ empiricalTypePMF hn (fun i ↦ (u i, v i)) = ν := by rfl

/-- Membership characterization for `condEmpiricalTypeClass`. -/
@[simp, grind =]
theorem mem_condEmpiricalTypeClass_iff {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) {u : Fin n → U} {ν : PMF (U × V)} {v : Fin n → V} :
    v ∈ condEmpiricalTypeClass hn u ν ↔ empiricalTypePMF hn (fun i ↦ (u i, v i)) = ν := by
  classical simp [condEmpiricalTypeClass_def]

end EmpiricalType

/-! ### 2. Strongly typical sets and marginal preservation -/

section StrongTypicalSet

/-- The $\mu$-strongly typical set $T_\mu^n(P) \subseteq \alpha^n$ (Csiszár–Körner): `Finset.univ`
for `n = 0`, and for `n ≥ 1` sequences with zero counts outside `P.support` and empirical
frequencies within `μ` of `(P a).toReal` on `P.support`. -/
def strongTypicalFinset {α : Type*} [Fintype α] (n : ℕ) (P : PMF α) (μ : ℝ) :
    Finset (Fin n → α) := by
  classical
  exact if n = 0 then Finset.univ else Finset.univ.filter fun x ↦
    (∀ a : α, P a = 0 → (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 0) ∧
      (∀ a : α, P a ≠ 0 →
        |((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n - (P a).toReal| ≤ μ)

/-- Definitional unfolding of `strongTypicalFinset`. -/
theorem strongTypicalFinset_def {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : PMF α)
    (μ : ℝ) :
    strongTypicalFinset n P μ =
      if n = 0 then Finset.univ
      else Finset.univ.filter fun x ↦
        (∀ a : α, P a = 0 → (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 0) ∧
          (∀ a : α, P a ≠ 0 →
            |((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n -
              (P a).toReal| ≤ μ) := by
  classical
  dsimp only [strongTypicalFinset]; split_ifs with hn
  · rfl
  · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by convert Iff.rfl)
      (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by convert Iff.rfl)

/-- At block length `0`, `strongTypicalFinset 0 P μ` equals `Finset.univ`. -/
@[simp]
theorem strongTypicalFinset_zero {α : Type*} [Fintype α] (P : PMF α) (μ : ℝ) :
    strongTypicalFinset 0 P μ = Finset.univ := by
  classical rw [strongTypicalFinset_def, ite_eq_left rfl]

/-- Membership characterization of `strongTypicalFinset n P μ` for `1 ≤ n`. -/
@[simp, grind =]
theorem mem_strongTypicalFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    {P : PMF α} {μ : ℝ} {x : Fin n → α} :
    x ∈ strongTypicalFinset n P μ ↔
      (∀ a : α, P a = 0 → (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 0) ∧
        (∀ a : α, P a ≠ 0 →
          |((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n - (P a).toReal| ≤ μ) := by
  rw [strongTypicalFinset_def, ite_eq_right (by omega : n ≠ 0), Finset.mem_filter]; simp

/-- Equivalence characterizing `x ∈ strongTypicalFinset n P μ` via `empiricalTypePMF hn x`. -/
theorem mem_strongTypicalFinset_iff_empiricalTypePMF {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) {P : PMF α} {μ : ℝ} {x : Fin n → α} :
    x ∈ strongTypicalFinset n P μ ↔ (empiricalTypePMF hn x).support ⊆ P.support ∧
      ∀ a : α, P a ≠ 0 → |(empiricalTypePMF hn x a).toReal - (P a).toReal| ≤ μ := by
  rw [mem_strongTypicalFinset_iff hn]
  refine and_congr ⟨fun h a ha ↦ ?_, fun h a hPa ↦ ?_⟩
    (forall_congr' fun a ↦ imp_congr_right fun _ ↦ by rw [toReal_empiricalTypePMF_apply])
  · rw [PMF.mem_support_iff] at ha ⊢; intro hPa; apply ha
    rw [empiricalTypePMF_apply, h a hPa, Nat.cast_zero, ENNReal.zero_div]
  · by_contra hne
    exact (P.mem_support_iff a).mp (h ((PMF.mem_support_iff _ a).mpr (by
      rw [empiricalTypePMF_apply, ne_eq, ENNReal.div_eq_zero_iff, not_or]
      exact ⟨Nat.cast_ne_zero.mpr hne, ENNReal.natCast_ne_top n⟩))) hPa

/-- For `x ∈ strongTypicalFinset n P μ` (`1 ≤ n`),
`|(empiricalTypePMF hn x a).toReal - (P a).toReal| ≤ μ`. -/
theorem abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset {α : Type*} [Fintype α]
    [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) {P : PMF α} {μ : ℝ} {x : Fin n → α}
    (hx : x ∈ strongTypicalFinset n P μ) (a : α) :
    |(empiricalTypePMF hn x a).toReal - (P a).toReal| ≤ μ := by
  obtain ⟨a₀, ha₀⟩ := P.support_nonempty
  have hmem := (mem_strongTypicalFinset_iff_empiricalTypePMF hn).mp hx
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hmem.2 a₀ ((P.mem_support_iff a₀).mp ha₀))
  by_cases hPa : P a = 0
  · have hQa : empiricalTypePMF hn x a = 0 := by
      by_contra hne
      exact (P.mem_support_iff a).mp
        (hmem.1 ((empiricalTypePMF hn x).mem_support_iff a |>.mpr hne)) hPa
    simpa [hPa, hQa] using hμ0
  · exact hmem.2 a hPa

/-- Monotonicity of `strongTypicalFinset n P μ` in the tolerance `μ`. -/
theorem strongTypicalFinset_mono {α : Type*} [Fintype α] (n : ℕ) (P : PMF α) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) : strongTypicalFinset n P μ₁ ⊆ strongTypicalFinset n P μ₂ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · intro x hx; rw [mem_strongTypicalFinset_iff hn] at hx ⊢
    exact ⟨hx.1, fun a hPa ↦ (hx.2 a hPa).trans hμ⟩

private lemma mem_strongTypicalFinset_map_of_mem {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {n : ℕ} {P : PMF α} {μ : ℝ} {z : Fin n → α}
    (hz : z ∈ strongTypicalFinset n P μ) (f : α → β) {k : ℕ}
    (hk : ∀ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card ≤ k) :
    (fun i ↦ f (z i)) ∈ strongTypicalFinset n (P.map f) ((k : ℝ) * μ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [strongTypicalFinset_zero]; exact Finset.mem_univ _
  · obtain ⟨z₀, hz₀⟩ := P.support_nonempty
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans
      (((mem_strongTypicalFinset_iff_empiricalTypePMF hn).mp hz).2 z₀
        ((P.mem_support_iff z₀).mp hz₀))
    have hpt := abs_toReal_empiricalTypePMF_sub_le_of_mem_strongTypicalFinset hn hz
    rw [mem_strongTypicalFinset_iff_empiricalTypePMF hn] at hz ⊢
    rw [show empiricalTypePMF hn (fun i ↦ f (z i)) = (empiricalTypePMF hn z).map f from
      (empiricalTypePMF_map hn z f).symm]
    refine ⟨fun b hb ↦ ?_, fun b _ ↦ ?_⟩
    · rw [PMF.support_map] at hb ⊢; obtain ⟨a, ha, rfl⟩ := hb; exact ⟨a, hz.1 ha, rfl⟩
    · have hmap : ∀ Q : PMF α, ((Q.map f) b).toReal =
          ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (Q a).toReal := fun Q ↦ by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> [exact Q.apply_ne_top a; simp],
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ ↦ by
          by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
      rw [hmap, hmap, ← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ hpt a)).trans
        ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk b)) hμ0

/-- First-coordinate projection of `z ∈ T_μ^n(P)` is `(|V| * μ)`-strongly typical. -/
theorem mem_strongTypicalFinset_fst_of_mem_prod {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    {P : PMF (U × V)} {μ : ℝ} {z : Fin n → U × V} (hz : z ∈ strongTypicalFinset n P μ) :
    (fun i ↦ (z i).1) ∈ strongTypicalFinset n (P.map Prod.fst) ((Fintype.card V : ℝ) * μ) := by
  classical
  refine mem_strongTypicalFinset_map_of_mem hz Prod.fst fun a ↦
    (Finset.card_le_card (t := Finset.univ.image (a, ·)) fun ⟨a', b'⟩ h ↦ by
      obtain rfl : a' = a := (Finset.mem_filter.mp h).2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b')).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)

/-- Second-coordinate projection of `z ∈ T_μ^n(P)` is `(|U| * μ)`-strongly typical. -/
theorem mem_strongTypicalFinset_snd_of_mem_prod {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    {P : PMF (U × V)} {μ : ℝ} {z : Fin n → U × V} (hz : z ∈ strongTypicalFinset n P μ) :
    (fun i ↦ (z i).2) ∈ strongTypicalFinset n (P.map Prod.snd) ((Fintype.card U : ℝ) * μ) := by
  classical
  refine mem_strongTypicalFinset_map_of_mem hz Prod.snd fun b ↦
    (Finset.card_le_card (t := Finset.univ.image (·, b)) fun ⟨a', b'⟩ h ↦ by
      obtain rfl : b' = b := (Finset.mem_filter.mp h).2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a')).trans
      (Finset.card_image_le.trans_eq Finset.card_univ)

end StrongTypicalSet

/-! ### 3. Chebyshev concentration and product marginal helpers -/

section ChebyshevBounds

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (P : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ P) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (P a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ P) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, rest) i = a by simp [eqv], ← Finset.prod_coe_sort (Finset.univ.erase i)]
  congr 1
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    ⟨fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩,
      fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦
          rfl⟩
  rw [← esub.symm.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by
    change (P (eqv (a, rest) k.val)).toReal = (P (rest k)).toReal; simp [eqv, k.property]

private lemma sum_pi_eval_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : PMF α) (g : α → ℝ) (i : ι) :
    (∑ x : ι → α, (PMF.pi (fun _ : ι ↦ P) x).toReal * g (x i)) =
      ∑ a : α, (P a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  simp_rw [fun (a : α) (r : {k : ι // k ≠ i} → α) ↦ show
      (PMF.pi (fun _ : ι ↦ P) (eqv (a, r))).toReal * g (eqv (a, r) i) =
        ((P a).toReal * g a) * (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ P) r).toReal by
    rw [show eqv (a, r) i = a by simp [eqv], piSplit_toReal]; ring,
    ← Finset.mul_sum, (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ P)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {n : ℕ} (P : PMF α) {m m' : Fin n}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (P a).toReal * (P b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin n ↦ α)).symm
  let j₀ : {j : Fin n // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  simp_rw [fun (a : α) (r : {j : Fin n // j ≠ m} → α) ↦ show
      (PMF.pi (fun _ : Fin n ↦ P) (eqv1 (a, r))).toReal * G (eqv1 (a, r) m) (eqv1 (a, r) m') =
        (P a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ P) r).toReal * G a (r j₀)) by
    rw [show eqv1 (a, r) m = a by simp [eqv1],
      show eqv1 (a, r) m' = r j₀ by simp [eqv1, j₀, hne], piSplit_toReal]; ring,
    ← Finset.mul_sum, sum_pi_eval_mul P _ j₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (P : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (P a).toReal * g a = 0) :
    (∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (∑ i : Fin n, g (x i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (P a).toReal * (g a) ^ 2 := by
  simp_rw [fun x : Fin n → α ↦ show (PMF.pi (fun _ : Fin n ↦ P) x).toReal *
      (∑ i : Fin n, g (x i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (g (x i) * g (x j)) by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n, (∑ x : Fin n → α, ∑ j : Fin n,
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (g (x i) * g (x j))) =
      ∑ a : α, (P a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    simp_rw [fun j : Fin n ↦ show (∑ x : Fin n → α,
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (g (x i) * g (x j))) =
        if j = i then ∑ a : α, (P a).toReal * (g a) ^ 2 else 0 by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul P (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul P hji (fun a b ↦ g a * g b)]
        simp_rw [fun a : α ↦ show (∑ b : α, (P a).toReal * (P b).toReal * (g a * g b)) =
            ((P a).toReal * g a) * ∑ b : α, (P b).toReal * g b by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
          ← Finset.sum_mul, hmean, zero_mul]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Chebyshev weak-law concentration bound: `P^n((T_μ^n(P))^c) ≤ |α| / (4 μ^2 n)`. -/
theorem sum_notMem_strongTypicalFinset_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (P : PMF α) {μ : ℝ} (hμ : 0 < μ) :
    (∑ x : Fin n → α,
      if x ∉ strongTypicalFinset n P μ then (PMF.pi (fun _ : Fin n ↦ P) x).toReal else 0) ≤
      (Fintype.card α : ℝ) / (4 * μ ^ 2 * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < 4 * μ ^ 2 * (n : ℝ) := by positivity
  let Bad : α → Finset (Fin n → α) := fun a ↦ Finset.univ.filter fun x ↦
    μ < |((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n - (P a).toReal|
  have hsingle : ∀ a : α,
      (∑ x ∈ Bad a, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤ 1 / (4 * μ ^ 2 * n) := fun a ↦ by
    let p : ℝ := (P a).toReal; let g : α → ℝ := fun b ↦ (if b = a then 1 else 0) - p
    have hg_mean : ∑ b : α, (P b).toReal * g b = 0 := by
      simp [g, p, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one]
    have hg_var : ∑ b : α, (P b).toReal * (g b) ^ 2 ≤ 1 / 4 := by
      have hexp : ∀ b : α, (P b).toReal * (g b) ^ 2 =
          (if b = a then p * (1 - 2 * p) else 0) + (P b).toReal * p ^ 2 := fun b ↦ by
        dsimp only [p, g]; by_cases hb : b = a <;> simp [hb]; ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith [sq_nonneg (p - 1 / 2)]
    have hterm : ∀ x ∈ Bad a, ((n : ℝ) * μ) ^ 2 * (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (∑ i : Fin n, g (x i)) ^ 2 := fun x hx ↦ by
      have hsum_g : (∑ i : Fin n, g (x i)) =
          ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) - (n : ℝ) * p := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.card_filter, Nat.cast_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]
      have hlt : (n : ℝ) * μ < |∑ i : Fin n, g (x i)| := by
        have hmul := mul_lt_mul_of_pos_left (Finset.mem_filter.mp hx).2 hn_pos
        rw [← abs_of_pos hn_pos, ← abs_mul, abs_of_pos hn_pos] at hmul
        rwa [show (n : ℝ) * (((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n - p) =
          ∑ i : Fin n, g (x i) by rw [hsum_g]; field_simp [hn_pos.ne']] at hmul
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left
        (sq_abs (∑ i : Fin n, g (x i)) ▸ pow_le_pow_left₀ (by positivity) hlt.le 2)
        ENNReal.toReal_nonneg
    have hsum_le : ((n : ℝ) * μ) ^ 2 * ∑ x ∈ Bad a, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
        (n : ℝ) * (1 / 4) := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (sq_nonneg _)).trans ((sum_pi_centered_sq n P hg_mean).symm ▸
            mul_le_mul_of_nonneg_left hg_var hn_pos.le))
    rw [le_div_iff₀ hden_pos]; nlinarith
  let S_nt := Finset.univ.filter fun x : Fin n → α ↦
    x ∉ strongTypicalFinset n P μ ∧ (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≠ 0
  have hS_cover : ∀ x ∈ S_nt, ∃ a : α, x ∈ Bad a := fun x hx ↦ by
    obtain ⟨hx_nt, hx_nz⟩ := (Finset.mem_filter.mp hx).2
    have hpi0 : PMF.pi (fun _ : Fin n ↦ P) x ≠ 0 := fun h ↦ hx_nz (by simp [h])
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff] at hpi0
    rw [mem_strongTypicalFinset_iff hn, not_and] at hx_nt
    have hnot := hx_nt fun a hPa ↦ Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun i _ hxia ↦ hpi0 i (Finset.mem_univ i) (hxia.symm ▸ hPa))
    push Not at hnot; obtain ⟨a, _, ha⟩ := hnot
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩⟩
  rw [show (∑ x : Fin n → α, if x ∉ strongTypicalFinset n P μ then
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal else 0) =
      ∑ x ∈ S_nt, (PMF.pi (fun _ : Fin n ↦ P) x).toReal by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp_all]
  calc ∑ x ∈ S_nt, (PMF.pi (fun _ : Fin n ↦ P) x).toReal
      ≤ ∑ x ∈ S_nt, ∑ a : α,
          if x ∈ Bad a then (PMF.pi (fun _ : Fin n ↦ P) x).toReal else 0 :=
        Finset.sum_le_sum fun x hx ↦ by
          obtain ⟨a, ha⟩ := hS_cover x hx
          simpa [ha] using Finset.single_le_sum (f := fun a : α ↦
            if x ∈ Bad a then (PMF.pi (fun _ : Fin n ↦ P) x).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ a)
    _ = ∑ a : α, ∑ x ∈ S_nt, if x ∈ Bad a then (PMF.pi (fun _ : Fin n ↦ P) x).toReal else 0 :=
        Finset.sum_comm
    _ ≤ ∑ a : α, ∑ x ∈ Bad a, (PMF.pi (fun _ : Fin n ↦ P) x).toReal :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [← Finset.sum_filter]; exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ (Finset.mem_filter.mp hx).2) fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ ∑ _a : α, 1 / (4 * μ ^ 2 * n) := Finset.sum_le_sum fun a _ ↦ hsingle a
    _ = (Fintype.card α : ℝ) / (4 * μ ^ 2 * n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Lower bound on the probability mass of `strongTypicalFinset n P μ`. -/
theorem sum_mem_strongTypicalFinset_ge {α : Type*} [Fintype α] {n : ℕ}
    (hn : 1 ≤ n) (P : PMF α) {μ : ℝ} (hμ : 0 < μ) :
    1 - (Fintype.card α : ℝ) / (4 * μ ^ 2 * n) ≤
      ∑ x ∈ strongTypicalFinset n P μ, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  classical
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
    (· ∈ strongTypicalFinset n P μ) fun x ↦ (PMF.pi (fun _ : Fin n ↦ P) x).toReal
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_filter,
    (PMF.pi (fun _ : Fin n ↦ P)).sum_toReal_eq_one] at htot
  linarith [sum_notMem_strongTypicalFinset_le hn P hμ]

/-- Marginalization of product expectations over `Fin n → U × V` onto the first coordinate. -/
theorem sum_ite_fst_pi_toReal {U V : Type*} [Fintype U] [Fintype V] (n : ℕ) (P : PMF (U × V))
    (Q : (Fin n → U) → Prop) [DecidablePred Q] :
    (∑ w : Fin n → U × V,
      if Q (fun i ↦ (w i).1) then (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) =
      ∑ u : Fin n → U, if Q u then (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u).toReal else 0 := by
  let eqv : (Fin n → U × V) ≃ (Fin n → U) × (Fin n → V) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i), left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hQu : Q u
  · simp only [eqv, Equiv.coe_fn_symm_mk, hQu, ↓reduceIte]
    simp_rw [fun v : Fin n → V ↦ show (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (u i, v i))).toReal =
        ∏ i : Fin n, (P (u i, v i)).toReal by rw [PMF.pi_apply, ENNReal.toReal_prod]]
    rw [← Fintype.prod_sum fun i : Fin n ↦ fun v_i : V ↦ (P (u i, v_i)).toReal,
      PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _]
  · simp [eqv, hQu]

/-- Marginalization of product expectations over `Fin n → U × V` onto the second coordinate. -/
theorem sum_ite_snd_pi_toReal {U V : Type*} [Fintype U] [Fintype V] (n : ℕ) (P : PMF (U × V))
    (Q : (Fin n → V) → Prop) [DecidablePred Q] :
    (∑ w : Fin n → U × V,
      if Q (fun i ↦ (w i).2) then (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) =
      ∑ v : Fin n → V, if Q v then (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) v).toReal else 0 := by
  let sw : (Fin n → U × V) ≃ (Fin n → V × U) := Equiv.piCongrRight fun _ ↦ Equiv.prodComm U V
  have hP : ∀ z : V × U, P.map Prod.swap z = P z.swap := fun z ↦ by
    rw [PMF.map_apply, tsum_eq_single z.swap]
    · simp [Prod.swap]
    · intro x hx; simp [show z ≠ x.swap from fun h ↦ hx (by rw [h, Prod.swap_swap])]
  have hpi : ∀ w : Fin n → U × V, (PMF.pi (fun _ : Fin n ↦ P) w).toReal =
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.swap) (sw w)).toReal := fun w ↦ by
    rw [PMF.pi_apply, PMF.pi_apply]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (hP (sw w i)).symm
  rw [show (∑ w : Fin n → U × V, if Q (fun i ↦ (w i).2) then
        (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) =
      ∑ w : Fin n → U × V, if Q (fun i ↦ (sw w i).1) then
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.swap) (sw w)).toReal else 0 from
      Finset.sum_congr rfl fun w _ ↦ by
        have hfst : (fun i ↦ (sw w i).1) = fun i ↦ (w i).2 := rfl; rw [hfst, hpi w],
    Equiv.sum_comp sw (fun w' ↦ if Q (fun i ↦ (w' i).1) then
      (PMF.pi (fun _ : Fin n ↦ P.map Prod.swap) w').toReal else 0),
    sum_ite_fst_pi_toReal, show (P.map Prod.swap).map Prod.fst = P.map Prod.snd by
      rw [PMF.map_comp]; rfl]

/-- Chebyshev bound for the first-coordinate marginal `Prod.fst ∘ w` not being strongly typical.
-/
theorem sum_notMem_strongTypicalFinset_fst_le {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] {n : ℕ} (hn : 1 ≤ n) (P : PMF (U × V)) {μ : ℝ} (hμ : 0 < μ) :
    (∑ w : Fin n → U × V,
      if (fun i ↦ (w i).1) ∉ strongTypicalFinset n (P.map Prod.fst) μ then
        (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) ≤
      (Fintype.card U : ℝ) / (4 * μ ^ 2 * n) := by
  rw [sum_ite_fst_pi_toReal n P (fun u ↦ u ∉ strongTypicalFinset n (P.map Prod.fst) μ)]
  exact sum_notMem_strongTypicalFinset_le hn (P.map Prod.fst) hμ

/-- Chebyshev bound for the second-coordinate marginal `Prod.snd ∘ w` not being strongly typical.
-/
theorem sum_notMem_strongTypicalFinset_snd_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (P : PMF (U × V)) {μ : ℝ} (hμ : 0 < μ) :
    (∑ w : Fin n → U × V,
      if (fun i ↦ (w i).2) ∉ strongTypicalFinset n (P.map Prod.snd) μ then
        (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) ≤
      (Fintype.card V : ℝ) / (4 * μ ^ 2 * n) := by
  rw [sum_ite_snd_pi_toReal n P (fun v ↦ v ∉ strongTypicalFinset n (P.map Prod.snd) μ)]
  exact sum_notMem_strongTypicalFinset_le hn (P.map Prod.snd) hμ

/-- Combined joint and first-marginal Chebyshev bound on `Fin n → U × V`. -/
theorem sum_notMem_strongTypicalFinset_prod_and_fst_le {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (P : PMF (U × V)) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    (∑ w : Fin n → U × V,
      if w ∉ strongTypicalFinset n P μ₁ ∨
          (fun i ↦ (w i).1) ∉ strongTypicalFinset n (P.map Prod.fst) μ₂ then
        (PMF.pi (fun _ : Fin n ↦ P) w).toReal else 0) ≤
      (Fintype.card (U × V) : ℝ) / (4 * μ₁ ^ 2 * n) +
        (Fintype.card U : ℝ) / (4 * μ₂ ^ 2 * n) := by
  refine (Finset.sum_le_sum fun w _ ↦ ?_).trans ((Finset.sum_add_distrib).trans_le
    (add_le_add (sum_notMem_strongTypicalFinset_le hn P hμ₁)
      (sum_notMem_strongTypicalFinset_fst_le hn P hμ₂)))
  by_cases h1 : w ∈ strongTypicalFinset n P μ₁ <;>
    by_cases h2 : (fun i ↦ (w i).1) ∈ strongTypicalFinset n (P.map Prod.fst) μ₂
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, not_false_eq_true, or_self, ↓reduceIte]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg

end ChebyshevBounds

/-! ### 4. Type-class bounds, method of types, and conditional fiber quantization -/

section TypeClassAndMethodOfTypes

private lemma pmf_pi_eq_measure_pi_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (P : PMF α) (x : Fin n → α) :
    PMF.pi (fun _ : Fin n ↦ P) x = Measure.pi (fun _ : Fin n ↦ P.toMeasure) {x} := by
  have := Fintype.ofFinite α; rw [PMF.pi_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    (P.toMeasure_apply_singleton (x i) (measurableSet_singleton _)).symm

private lemma empiricalTypePMF_comp_cast {α : Type*} [Fintype α] [DecidableEq α] {m n : ℕ}
    (hmn : m + 1 = n) (x : Fin n → α) :
    empiricalTypePMF (Nat.succ_pos m) (x ∘ Fin.cast hmn) =
      empiricalTypePMF (by omega : 1 ≤ n) x := by
  ext a; rw [empiricalTypePMF_apply, empiricalTypePMF_apply,
    show ((Nat.succ m : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) by exact_mod_cast hmn]
  congr 2; exact Finset.card_bij (fun i _ ↦ Fin.cast hmn i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.cast_injective hmn h)
    (fun j hj ↦ ⟨Fin.cast hmn.symm j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
      by ext; simp⟩)

private lemma sum_typeClass_pi_toReal_eq {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (hn : 1 ≤ n) (P Q : PMF α) :
    (∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) =
      (Measure.pi (fun _ : Fin (n - 1 + 1) ↦ P.toMeasure)
        (TauCeti.Probability.typeClass (n - 1) Q.toMeasure.toProbabilityMeasure)).toReal := by
  have hmn : n - 1 + 1 = n := Nat.sub_add_cancel hn
  let e : Fin (n - 1 + 1) ≃ Fin n := (Fin.castOrderIso hmn).toEquiv
  have hfin :=
    Set.toFinite (TauCeti.Probability.typeClass (n - 1) Q.toMeasure.toProbabilityMeasure)
  have hmeas : Measure.pi (fun _ : Fin (n - 1 + 1) ↦ P.toMeasure)
        (TauCeti.Probability.typeClass (n - 1) Q.toMeasure.toProbabilityMeasure) =
      ∑ y ∈ hfin.toFinset, PMF.pi (fun _ : Fin (n - 1 + 1) ↦ P) y := by
    conv_lhs => rw [← hfin.coe_toFinset]
    rw [← sum_measure_singleton]
    exact Finset.sum_congr rfl fun y _ ↦ (pmf_pi_eq_measure_pi_singleton P y).symm
  rw [hmeas, ENNReal.toReal_sum fun y _ ↦ (PMF.pi _).apply_ne_top y]
  refine Finset.sum_bij (fun x _ ↦ x ∘ Fin.cast hmn) ?_ ?_ ?_ ?_
  · intro x hx; rw [hfin.mem_toFinset, TauCeti.Probability.mem_typeClass_iff]
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [← empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype (n - 1) (x ∘ Fin.cast hmn),
      empiricalTypePMF_comp_cast hmn x, (mem_empiricalTypeClass_iff hn).mp hx]; rfl
  · intro _ _ _ _ h; ext i; simpa using congrFun h (Fin.cast hmn.symm i)
  · intro y hy
    refine ⟨y ∘ Fin.cast hmn.symm, (mem_empiricalTypeClass_iff hn).mpr ?_, by ext j; simp⟩
    rw [hfin.mem_toFinset, TauCeti.Probability.mem_typeClass_iff] at hy
    refine PMF.toMeasure_injective ?_
    rw [← empiricalTypePMF_comp_cast hmn (y ∘ Fin.cast hmn.symm),
      show ((y ∘ Fin.cast hmn.symm) ∘ Fin.cast hmn) = y by ext j; simp,
      empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype (n - 1) y, hy]; rfl
  · intro x _; congr 1; rw [PMF.pi_apply, PMF.pi_apply]
    exact (e.prod_comp fun i ↦ P (x i)).symm

private lemma sanovRate_pmf_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : Q.support ⊆ P.support) :
    TauCeti.Probability.sanovRate
        P.toMeasure.toProbabilityMeasure Q.toMeasure.toProbabilityMeasure =
      ENNReal.ofReal (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  rw [TauCeti.Probability.sanovRate_def]; exact klDiv_toMeasure_eq_ofReal_discreteKLDiv hsupp

/-- If `¬ (Q.support ⊆ P.support)`, every sequence of type `Q` has zero probability under `P^n`.
-/
theorem sum_eq_empiricalTypePMF_pi_eq_zero {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (P Q : PMF α) (hsupp : ¬ Q.support ⊆ P.support) :
    (∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨a, haQ, haP⟩ := Set.not_subset.mp hsupp
  rw [← (mem_empiricalTypeClass_iff hn).mp hx, mem_support_empiricalTypePMF_iff] at haQ
  obtain ⟨i, rfl⟩ := haQ
  simp [show PMF.pi (fun _ : Fin n ↦ P) x = 0 from by
    rw [PMF.pi_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((P.apply_eq_zero_iff _).mpr haP)]

/-- Single-type-class upper bound for `1 ≤ n`: under `Q.support ⊆ P.support`,
`P^n(empiricalTypeClass hn Q) ≤ exp(-n * discreteKLDiv Q P)`. -/
theorem sum_eq_empiricalTypePMF_pi_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (P Q : PMF α) (hsupp : Q.support ⊆ P.support) :
    (∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤
      Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [sum_typeClass_pi_toReal_eq hn P Q]
  have hsan := TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate
    P.toMeasure.toProbabilityMeasure Q.toMeasure.toProbabilityMeasure (n - 1)
  rw [sanovRate_pmf_eq P Q hsupp, EReal.coe_ennreal_ofReal,
    max_eq_left (discreteKLDiv_nonneg_of_pmf_support hsupp),
    show ((n - 1 : ℕ) + 1 : ℝ) = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn,
    ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe] at hsan
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsan
  rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal

/-- Single-type-class lower bound for `1 ≤ n`: when `Q` is an empirical type of length `n` with
`Q.support ⊆ P.support`, `P^n(empiricalTypeClass hn Q) ≥ (n + 1)^(-|α|) * exp(-n * D(Q ‖ P))`.
-/
theorem sum_eq_empiricalTypePMF_pi_ge {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (P Q : PMF α) (hx : ∃ x : Fin n → α, empiricalTypePMF hn x = Q)
    (hsupp : Q.support ⊆ P.support) :
    ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ *
        Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) ≤
      ∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty α := Q.support_nonempty.nonempty
  obtain ⟨x₀, rfl⟩ := hx; set Q₀ := empiricalTypePMF hn x₀
  rw [sum_typeClass_pi_toReal_eq hn P Q₀]
  have hmn : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hmem : Q₀.toMeasure.toProbabilityMeasure ∈ TauCeti.Probability.empiricalTypes α (n - 1) :=
    ⟨x₀ ∘ Fin.cast hmn, ProbabilityMeasure.toMeasure_injective (by
      rw [← empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype (n - 1) (x₀ ∘ Fin.cast hmn),
        empiricalTypePMF_comp_cast hmn x₀]; rfl)⟩
  have hsan := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass
    P.toMeasure.toProbabilityMeasure hmem
  rw [sanovRate_pmf_eq P Q₀ hsupp, EReal.coe_ennreal_ofReal,
    max_eq_left (discreteKLDiv_nonneg_of_pmf_support hsupp),
    show ((n - 1 : ℕ) + 1 : ℝ) = (n : ℝ) by exact_mod_cast hmn, ← EReal.coe_neg,
    ← EReal.coe_mul, EReal.exp_coe,
    show ((n - 1 : ℕ) + 2 : ℝ≥0∞) = (n + 1 : ℝ≥0∞) by
      exact_mod_cast (by omega : n - 1 + 2 = n + 1)] at hsan
  have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one) hsan
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),
    show ((n + 1 : ℝ≥0∞)).toReal = (n + 1 : ℝ) by
      rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]]
    at hreal

/-- Method-of-types upper bound: if `D ≤ D(P̂_x ‖ P)` for all `x ∈ S` with
`support(P̂_x) ⊆ P.support`, then `P^n(S) ≤ (n + 1)^|α| * exp(-n * D)`. -/
theorem sum_mem_filter_pi_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (P : PMF α) (S : Finset (Fin n → α)) {D : ℝ}
    (hD : ∀ x ∈ S, (empiricalTypePMF hn x).support ⊆ P.support →
      D ≤ discreteKLDiv (fun a ↦ (empiricalTypePMF hn x a).toReal) (fun a ↦ (P a).toReal)) :
    (∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * Real.exp (-(n : ℝ) * D) := by
  classical
  have _ : Nonempty α := P.support_nonempty.nonempty
  let T_S : Finset (PMF α) := S.image (empiricalTypePMF hn)
  have hpart : S ⊆ T_S.biUnion (empiricalTypeClass hn) := fun x hx ↦ Finset.mem_biUnion.mpr
    ⟨empiricalTypePMF hn x, Finset.mem_image_of_mem _ hx, (mem_empiricalTypeClass_iff hn).mpr rfl⟩
  have hdisj : (T_S : Set (PMF α)).PairwiseDisjoint (empiricalTypeClass hn) := fun _ _ _ _ h ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      h (((mem_empiricalTypeClass_iff hn).mp h1).symm.trans
        ((mem_empiricalTypeClass_iff hn).mp h2))
  have hterm : ∀ Q ∈ T_S,
      (∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤
        Real.exp (-(n : ℝ) * D) := fun Q hQ ↦ by
    obtain ⟨x₀, hx₀S, rfl⟩ := Finset.mem_image.mp hQ
    by_cases hsupp : (empiricalTypePMF hn x₀).support ⊆ P.support
    · refine (sum_eq_empiricalTypePMF_pi_le hn P _ hsupp).trans (Real.exp_le_exp.mpr ?_)
      have hD_le := hD x₀ hx₀S hsupp; nlinarith [show (0 : ℝ) ≤ n by positivity]
    · rw [sum_eq_empiricalTypePMF_pi_eq_zero hn P _ hsupp]; exact Real.exp_nonneg _
  have hT_le : (T_S.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    have hmn : n - 1 + 1 = n := Nat.sub_add_cancel hn
    let Φ : T_S → TauCeti.Probability.empiricalTypes α (n - 1) := fun Q ↦
      ⟨Q.val.toMeasure.toProbabilityMeasure, by
        obtain ⟨x₀, _, hx₀Q⟩ := Finset.mem_image.mp Q.property
        refine ⟨x₀ ∘ Fin.cast hmn, ProbabilityMeasure.toMeasure_injective ?_⟩
        rw [← empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype (n - 1)
            (x₀ ∘ Fin.cast hmn),
          empiricalTypePMF_comp_cast hmn x₀, hx₀Q]; rfl⟩
    have hfin := TauCeti.Probability.finite_empiricalTypes (α := α) (n - 1)
    let instFin : Fintype (TauCeti.Probability.empiricalTypes α (n - 1)) := hfin.fintype
    have hle1 : T_S.card ≤ hfin.toFinset.card := by
      simpa [Set.Finite.coe_toFinset] using @Fintype.card_le_of_injective _ _ _ instFin Φ
        fun _ _ h ↦ Subtype.ext (PMF.toMeasure_injective
          (congrArg (fun z ↦ (z.val : Measure α)) h))
    have hle2 := (TauCeti.Probability.ncard_empiricalTypes_bounds (α := α) (n - 1)).2
    rw [Set.ncard_eq_toFinset_card _ hfin, show n - 1 + 2 = n + 1 by omega] at hle2
    exact_mod_cast hle1.trans hle2
  calc ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ P) x).toReal
      ≤ ∑ Q ∈ T_S, ∑ x ∈ empiricalTypeClass hn Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq
          (Finset.sum_biUnion hdisj)
    _ ≤ ∑ _Q ∈ T_S, Real.exp (-(n : ℝ) * D) := Finset.sum_le_sum hterm
    _ = (T_S.card : ℝ) * Real.exp (-(n : ℝ) * D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ Fintype.card α) * Real.exp (-(n : ℝ) * D) :=
        mul_le_mul_of_nonneg_right hT_le (Real.exp_nonneg _)

/-- Strong-typicality upper bound corollary: if `D ≤ discreteKLDiv Q P` for every `Q` matching
the support and `μ`-frequency constraints of `F`, then
`P^n(T_μ^n(F)) ≤ (n + 1)^|α| * exp(-n * D)`. -/
theorem sum_strongTypicalFinset_pi_le {α : Type*} [Fintype α] {n : ℕ}
    (hn : 1 ≤ n) (F P : PMF α) (μ : ℝ) {D : ℝ}
    (hD : ∀ Q : PMF α, Q.support ⊆ F.support →
      (∀ a : α, F a ≠ 0 → |(Q a).toReal - (F a).toReal| ≤ μ) → Q.support ⊆ P.support →
      D ≤ discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) :
    (∑ x ∈ strongTypicalFinset n F μ, (PMF.pi (fun _ : Fin n ↦ P) x).toReal) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * Real.exp (-(n : ℝ) * D) := by
  classical
  refine sum_mem_filter_pi_le hn P (strongTypicalFinset n F μ) fun x hx hP ↦ ?_
  have hmem := (mem_strongTypicalFinset_iff_empiricalTypePMF hn).mp hx
  exact hD (empiricalTypePMF hn x) hmem.1 hmem.2 hP

private lemma exists_quantized_empiricalType {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (F : PMF α) :
    ∃ (ν : PMF α) (x : Fin n → α), empiricalTypePMF hn x = ν ∧ ν.support ⊆ F.support ∧
      ∑ a : α, |(ν a).toReal - (F a).toReal| ≤ (Fintype.card α : ℝ) / n := by
  let _ : MeasurableSpace α := ⊤; have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty α := F.support_nonempty.nonempty
  have hmn : n - 1 + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨νm, ⟨y, hy⟩, hac, hl1⟩ :=
    TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le
      F.toMeasure.toProbabilityMeasure (n - 1)
  let x : Fin n → α := y ∘ Fin.cast hmn.symm; let ν : PMF α := empiricalTypePMF hn x
  have hν_meas : ν.toMeasure = (νm : Measure α) := by
    rw [show ν = empiricalTypePMF hn x from rfl, ← empiricalTypePMF_comp_cast hmn x,
      show x ∘ Fin.cast hmn = y by ext j; simp [x],
      empiricalTypePMF_toMeasure_eq_empiricalMeasureOfFintype (n - 1) y, hy]
  rw [show ((n - 1 : ℕ) + 1 : ℝ) = (n : ℝ) by exact_mod_cast hmn] at hl1
  refine ⟨ν, x, rfl, (pmf_ac_iff_support_subset ν F).mp ?_, ?_⟩
  · simpa [hν_meas, F.toMeasure.toPMF_toMeasure] using hac
  · simpa [← hν_meas, Measure.real, ν.toMeasure_apply_singleton _ (measurableSet_singleton _),
      F.toMeasure_apply_singleton _ (measurableSet_singleton _)] using hl1

/-- Type-class strong-typicality lower bound for `F.support ⊆ P.support` and `|α| / n ≤ μ`. -/
theorem exists_typeClass_strongTypical_pi_ge {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (F P : PMF α) {μ : ℝ} (hμ : (Fintype.card α : ℝ) / n ≤ μ)
    (hsupp : F.support ⊆ P.support) :
    ∃ ν : PMF α, (∃ x : Fin n → α, empiricalTypePMF hn x = ν) ∧ ν.support ⊆ F.support ∧
      empiricalTypeClass hn ν ⊆ strongTypicalFinset n F μ ∧
      (∑ a : α, |(ν a).toReal - (F a).toReal| ≤ (Fintype.card α : ℝ) / n) ∧
      ((n + 1 : ℝ) ^ Fintype.card α)⁻¹ *
        Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (ν a).toReal) (fun a ↦ (P a).toReal)) ≤
        ∑ x ∈ empiricalTypeClass hn ν, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  obtain ⟨ν, x₀, hx₀, hνF, hl1⟩ := exists_quantized_empiricalType hn F
  refine ⟨ν, ⟨x₀, hx₀⟩, hνF, fun x hx ↦ ?_, hl1,
    sum_eq_empiricalTypePMF_pi_ge hn P ν ⟨x₀, hx₀⟩ (hνF.trans hsupp)⟩
  rw [mem_strongTypicalFinset_iff_empiricalTypePMF hn, (mem_empiricalTypeClass_iff hn).mp hx]
  exact ⟨hνF, fun a _ ↦
    ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans hl1).trans hμ⟩

/-- Chain-rule identity relating `D(ν ‖ ν_U ⊗ W) + D(ν_U ‖ Q_U)` to `D(ν ‖ Q_U ⊗ W)`. -/
theorem discreteKLDiv_prod_channel_eq {U V : Type*} [Fintype U] [Fintype V] (ν : PMF (U × V))
    (Q_U : PMF U) (W : U → PMF V)
    (hsuppQ : ∀ a b, ν (a, b) ≠ 0 → Q_U a ≠ 0) (hsuppW : ∀ a b, ν (a, b) ≠ 0 → W a b ≠ 0) :
    discreteKLDiv (fun z ↦ (ν z).toReal)
        (fun z ↦ (ν.map Prod.fst z.1).toReal * (W z.1 z.2).toReal) +
      discreteKLDiv (fun a ↦ (ν.map Prod.fst a).toReal) (fun a ↦ (Q_U a).toReal) =
      discreteKLDiv (fun z ↦ (ν z).toReal)
        (fun z ↦ (Q_U z.1).toReal * (W z.1 z.2).toReal) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmarg : (ν.map Prod.fst a).toReal = ∑ b : V, (ν (a, b)).toReal := by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ ν.apply_ne_top _]
  rw [hmarg, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hν : ν (a, b) = 0
  · simp [hν]
  · have hν_pos : (ν (a, b)).toReal ≠ 0 := (ENNReal.toReal_pos hν (ν.apply_ne_top (a, b))).ne'
    have hνU_pos : (ν.map Prod.fst a).toReal ≠ 0 :=
      (ENNReal.toReal_pos ((ν.map Prod.fst).mem_support_iff a |>.mp
        (PMF.support_map Prod.fst ν ▸ ⟨(a, b), (ν.mem_support_iff _).mpr hν, rfl⟩))
        ((ν.map Prod.fst).apply_ne_top a)).ne'
    have hQU_pos : (Q_U a).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hsuppQ a b hν) (Q_U.apply_ne_top a)).ne'
    have hW_pos : (W a b).toReal ≠ 0 :=
      (ENNReal.toReal_pos (hsuppW a b hν) ((W a).apply_ne_top b)).ne'
    rw [← hmarg, Real.log_div hν_pos (mul_ne_zero hνU_pos hW_pos), Real.log_mul hνU_pos hW_pos,
      Real.log_div hνU_pos hQU_pos, Real.log_div hν_pos (mul_ne_zero hQU_pos hW_pos),
      Real.log_mul hQU_pos hW_pos]; ring

private def fiberIdxEquiv {U : Type*} [DecidableEq U] {n : ℕ} (u : Fin n → U)
    (a : U) : ↥(Finset.univ.filter fun i : Fin n ↦ u i = a) ≃
      Fin (Finset.univ.filter fun i : Fin n ↦ u i = a).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

private def fiberSplitEquiv {U V : Type*} [DecidableEq U] {n : ℕ} (u : Fin n → U) :
    (Fin n → V) ≃ ∀ a : U, Fin (Finset.univ.filter fun i : Fin n ↦ u i = a).card → V where
  toFun v a j := v ((fiberIdxEquiv u a).symm j).val
  invFun g i :=
    g (u i) (fiberIdxEquiv u (u i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  left_inv v := by ext i; simp only [Equiv.symm_apply_apply]
  right_inv g := by
    ext a j
    have hua : u ((fiberIdxEquiv u a).symm j).val = a :=
      (Finset.mem_filter.mp ((fiberIdxEquiv u a).symm j).property).2
    have hidx : ∀ a' : U, (hua' : a' = a) →
        g a' (fiberIdxEquiv u a' ⟨((fiberIdxEquiv u a).symm j).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua' ▸ hua⟩⟩) = g a j := by
      rintro a' rfl; simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    exact hidx _ hua

private lemma fiberSplitEquiv_count_eq {U V : Type*} [DecidableEq U] [DecidableEq V]
    {n : ℕ} (u : Fin n → U) (v : Fin n → V) (a : U) (b : V) :
    (Finset.univ.filter fun i : Fin n ↦ (u i, v i) = (a, b)).card =
      (Finset.univ.filter fun j : Fin (Finset.univ.filter fun i : Fin n ↦ u i = a).card ↦
        fiberSplitEquiv u v a j = b).card :=
  Finset.card_bij
    (fun i hi ↦ fiberIdxEquiv u a ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (Prod.mk.inj (Finset.mem_filter.mp hi).2).1⟩⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change v ((fiberIdxEquiv u a).symm (fiberIdxEquiv u a _)).val = b
      rw [Equiv.symm_apply_apply]; exact (Prod.mk.inj (Finset.mem_filter.mp hi).2).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((fiberIdxEquiv u a).injective h))
    (fun j hj ↦ ⟨((fiberIdxEquiv u a).symm j).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Prod.ext (Finset.mem_filter.mp ((fiberIdxEquiv u a).symm j).property).2
        (Finset.mem_filter.mp hj).2⟩, by ext; simp⟩)

private lemma pi_fiberSplitEquiv_toReal {U V : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
    (u : Fin n → U) (W : U → PMF V) (v : Fin n → V) :
    (PMF.pi (fun i ↦ W (u i)) v).toReal = ∏ a : U,
      (PMF.pi (fun _ : Fin (Finset.univ.filter fun i : Fin n ↦ u i = a).card ↦ W a)
        (fiberSplitEquiv u v a)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  let I : U → Finset (Fin n) := fun a ↦ Finset.univ.filter fun i : Fin n ↦ u i = a
  have hpart : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion I := by ext i; simp [I]
  have hdisj : ((Finset.univ : Finset U) : Set U).PairwiseDisjoint I := fun _ _ _ _ h ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      h ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_coe_sort (I a),
    ← (fiberIdxEquiv u a).symm.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hua := (Finset.mem_filter.mp ((fiberIdxEquiv u a).symm j).property).2
  change (W (u ((fiberIdxEquiv u a).symm j).val) (v ((fiberIdxEquiv u a).symm j).val)).toReal =
    (W a (fiberSplitEquiv u v a j)).toReal; rw [hua]; rfl

private lemma snd_fiberCond_apply {U V : Type*} (F : PMF (U × V)) (a : U)
    (ha : F.map Prod.fst a ≠ 0) (b : V) :
    ((F.fiberCond Prod.fst a ha).map Prod.snd) b = F (a, b) * (F.map Prod.fst a)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp [PMF.fiberCond_apply, Set.indicator]
  · rintro ⟨a', b'⟩ hne; by_cases hb : b = b'
    · have ha' : a' ≠ a := fun h ↦ hne (Prod.ext h hb.symm)
      simp [PMF.fiberCond_apply, Set.indicator, hb, ha']
    · simp [hb]

/-- Conditional strong-typicality lower bound on `Fin n → U × V`: given
`u ∈ strongTypicalFinset n (F.map Prod.fst) (μ / 2)` and `|V| / n ≤ μ / 2`, fiber quantization
produces `ν : PMF (U × V)` matching `empiricalTypePMF hn u` on `U`, within `μ` of `F` everywhere,
whose conditional type class under `W(· | u)` lies in `T_μ^n(F)` with mass at least
`(n + 1)^(-|U| |V|) * exp(-n * discreteKLDiv ν ((empiricalTypePMF hn u) ⊗ W))`. -/
theorem exists_condTypeClass_strongTypical_pi_ge {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (F : PMF (U × V)) (W : U → PMF V)
    {μ : ℝ} (hμ : (Fintype.card V : ℝ) / n ≤ μ / 2)
    (hsupp : ∀ a b, F (a, b) ≠ 0 → W a b ≠ 0)
    {u : Fin n → U} (hu : u ∈ strongTypicalFinset n (F.map Prod.fst) (μ / 2)) :
    ∃ ν : PMF (U × V), ν.map Prod.fst = empiricalTypePMF hn u ∧ ν.support ⊆ F.support ∧
      (∀ z : U × V, |(ν z).toReal - (F z).toReal| ≤ μ) ∧
      (∀ v ∈ condEmpiricalTypeClass hn u ν, (fun i ↦ (u i, v i)) ∈ strongTypicalFinset n F μ) ∧
      (condEmpiricalTypeClass hn u ν).Nonempty ∧
      ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card V))⁻¹ *
        Real.exp (-(n : ℝ) * discreteKLDiv (fun z ↦ (ν z).toReal)
          (fun z ↦ (empiricalTypePMF hn u z.1).toReal * (W z.1 z.2).toReal)) ≤
        ∑ v ∈ condEmpiricalTypeClass hn u ν, (PMF.pi (fun i ↦ W (u i)) v).toReal := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμ0 : 0 ≤ μ := by linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) / n by positivity]
  have hV_ne : Nonempty V := ⟨F.support_nonempty.some.2⟩
  let k : U → ℕ := fun a ↦ (Finset.univ.filter fun i : Fin n ↦ u i = a).card
  have hk_sum : ∑ a : U, k a = n := sum_filter_eq_card u
  have hk_le : ∀ a : U, k a ≤ n := fun a ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hFu_nz : ∀ a : U, 1 ≤ k a → F.map Prod.fst a ≠ 0 := fun a hk h0 ↦ by
    have := ((mem_strongTypicalFinset_iff hn).mp hu).1 a h0; dsimp only [k] at hk; omega
  let F_cond : ∀ a : U, 1 ≤ k a → PMF V :=
    fun a hk ↦ (F.fiberCond Prod.fst a (hFu_nz a hk)).map Prod.snd
  have hfib_quant := fun a (hk : 1 ≤ k a) ↦ exists_quantized_empiricalType hk (F_cond a hk)
  let ν_fib : U → PMF V :=
    fun a ↦ if hk : 1 ≤ k a then (hfib_quant a hk).choose else PMF.pure hV_ne.some
  let y_fib : ∀ a : U, 1 ≤ k a → Fin (k a) → V := fun a hk ↦ (hfib_quant a hk).choose_spec.choose
  have hν_fib_spec : ∀ a (hk : 1 ≤ k a), empiricalTypePMF hk (y_fib a hk) = ν_fib a ∧
      (ν_fib a).support ⊆ (F_cond a hk).support ∧
      ∑ b : V, |(ν_fib a b).toReal - (F_cond a hk b).toReal| ≤ (Fintype.card V : ℝ) / k a :=
    fun a hk ↦ by
      simp only [ν_fib, hk, ↓reduceDIte]; exact (hfib_quant a hk).choose_spec.choose_spec
  let ν_w : U × V → ℝ≥0∞ := fun z ↦ ((k z.1 : ℝ≥0∞) / n) * ν_fib z.1 z.2
  have hν_sum : ∑ z : U × V, ν_w z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [fun a ↦ show (∑ b : V, ν_w (a, b)) = (k a : ℝ≥0∞) / n by
      simp only [ν_w, ← Finset.mul_sum, sum_pmf_eq_one, mul_one],
      ← ENNReal.sum_div, ← Nat.cast_sum, hk_sum]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)
  let ν : PMF (U × V) := PMF.ofFintype ν_w hν_sum
  have hν_r : ∀ a b, (ν (a, b)).toReal = ((k a : ℝ) / n) * (ν_fib a b).toReal := fun a b ↦ by
    change (((k a : ℝ≥0∞) / n) * ν_fib a b).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hν_fst : ν.map Prod.fst = empiricalTypePMF hn u := by
    ext a; rw [PMF.map_fst_apply_fintype, empiricalTypePMF_apply]
    change (∑ b : V, ν_w (a, b)) = (k a : ℝ≥0∞) / n
    simp only [ν_w, ← Finset.mul_sum, sum_pmf_eq_one, mul_one]
  have hν_supp : ν.support ⊆ F.support := by
    rintro ⟨a, b⟩ hab; rw [PMF.mem_support_iff] at hab ⊢
    obtain ⟨hk_nz, hfib_nz⟩ := mul_ne_zero_iff.mp hab
    have hk : 1 ≤ k a := Nat.pos_of_ne_zero fun h0 ↦ hk_nz (by simp [h0])
    have hFc := (F_cond a hk).mem_support_iff b |>.mp
      ((hν_fib_spec a hk).2.1 ((ν_fib a).mem_support_iff b |>.mpr hfib_nz))
    rw [snd_fiberCond_apply F a (hFu_nz a hk) b] at hFc; exact (mul_ne_zero_iff.mp hFc).1
  have hν_close : ∀ z : U × V, |(ν z).toReal - (F z).toReal| ≤ μ := by
    rintro ⟨a, b⟩; by_cases hk : 1 ≤ k a
    · have hF_r : (F (a, b)).toReal = (F.map Prod.fst a).toReal * (F_cond a hk b).toReal := by
        rw [snd_fiberCond_apply F a (hFu_nz a hk) b, ENNReal.toReal_mul, ENNReal.toReal_inv,
          mul_comm, mul_assoc, inv_mul_cancel₀
            (ENNReal.toReal_pos (hFu_nz a hk) ((F.map Prod.fst).apply_ne_top a)).ne', mul_one]
      have herr1 : |(ν_fib a b).toReal - (F_cond a hk b).toReal| ≤ (Fintype.card V : ℝ) / k a :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)).trans
          (hν_fib_spec a hk).2.2
      have hka0 : (0 : ℝ) < k a := Nat.cast_pos.mpr hk
      calc |(ν (a, b)).toReal - (F (a, b)).toReal|
          = |((k a : ℝ) / n) * ((ν_fib a b).toReal - (F_cond a hk b).toReal) +
              ((k a : ℝ) / n - (F.map Prod.fst a).toReal) * (F_cond a hk b).toReal| := by
            rw [hν_r a b, hF_r]; congr 1; ring
        _ ≤ ((k a : ℝ) / n) * |(ν_fib a b).toReal - (F_cond a hk b).toReal| +
              |(k a : ℝ) / n - (F.map Prod.fst a).toReal| * (F_cond a hk b).toReal := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ((k a : ℝ) / n) * ((Fintype.card V : ℝ) / k a) + (μ / 2) * 1 := add_le_add
            (mul_le_mul_of_nonneg_left herr1 (by positivity))
            (mul_le_mul (((mem_strongTypicalFinset_iff hn).mp hu).2 a (hFu_nz a hk))
              (ENNReal.toReal_mono ENNReal.one_ne_top ((F_cond a hk).coe_le_one b))
              ENNReal.toReal_nonneg (by linarith))
        _ = (Fintype.card V : ℝ) / n + μ / 2 := by field_simp [hka0.ne']
        _ ≤ μ := by linarith
    · have hk0 : k a = 0 := by omega
      have hFab_le : (F (a, b)).toReal ≤ μ / 2 := by
        by_cases hFu : F.map Prod.fst a = 0
        · have hFab0 : F (a, b) = 0 := by
            by_contra hne; exact (F.map Prod.fst).mem_support_iff a |>.mp
              (PMF.support_map Prod.fst F ▸ ⟨(a, b), (F.mem_support_iff _).mpr hne, rfl⟩) hFu
          simpa [hFab0] using (by linarith : 0 ≤ μ / 2)
        · have hle := ((mem_strongTypicalFinset_iff hn).mp hu).2 a hFu
          rw [show (k a : ℝ) = 0 by simp [hk0], zero_div, zero_sub, abs_neg,
            abs_of_nonneg ENNReal.toReal_nonneg] at hle
          refine le_trans ?_ hle
          rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ F.apply_ne_top _]
          exact Finset.single_le_sum (f := fun b' : V ↦ (F (a, b')).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ b)
      rw [show ν (a, b) = 0 by change ((k a : ℝ≥0∞) / n) * ν_fib a b = 0; simp [hk0],
        ENNReal.toReal_zero, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]; linarith
  let S_fib : ∀ a : U, Finset (Fin (k a) → V) :=
    fun a ↦ if hk : 1 ≤ k a then empiricalTypeClass hk (ν_fib a) else Finset.univ
  have hscale : ∀ (v : Fin n → V) (a : U) (hk : 1 ≤ k a) (b : V),
      ((k a : ℝ≥0∞) / n) * empiricalTypePMF hk (fiberSplitEquiv u v a) b =
        empiricalTypePMF hn (fun i ↦ (u i, v i)) (a, b) := fun v a hk b ↦ by
    rw [empiricalTypePMF_apply, empiricalTypePMF_apply, ← fiberSplitEquiv_count_eq,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc ((n : ℝ≥0∞)⁻¹),
      ← mul_assoc (k a : ℝ≥0∞), ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top (k a)), one_mul, ← ENNReal.div_eq_inv_mul]
  have hfib_eq : ∀ v : Fin n → V, (empiricalTypePMF hn (fun i ↦ (u i, v i)) = ν ↔
      ∀ a : U, fiberSplitEquiv u v a ∈ S_fib a) := fun v ↦ ⟨fun heq a ↦ by
    dsimp only [S_fib]; split_ifs with hk
    · rw [mem_empiricalTypeClass_iff]; ext b
      have h1 := (hscale v a hk b).trans (congrArg (· (a, b)) heq)
      change ((k a : ℝ≥0∞) / n) * _ = ((k a : ℝ≥0∞) / n) * ν_fib a b at h1
      rw [mul_comm, mul_comm ((k a : ℝ≥0∞) / n)] at h1
      exact (ENNReal.mul_left_inj (ENNReal.div_ne_zero.mpr
          ⟨Nat.cast_ne_zero.mpr (by omega : k a ≠ 0), ENNReal.natCast_ne_top n⟩)
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top (k a))
          (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))).mp h1
    · exact Finset.mem_univ _, fun hall ↦ by
    ext ⟨a, b⟩; by_cases hk : 1 ≤ k a
    · have ha := hall a; dsimp only [S_fib] at ha; simp only [hk, ↓reduceDIte] at ha
      rw [← hscale v a hk b, (mem_empiricalTypeClass_iff hk).mp ha]; rfl
    · have hk0 : k a = 0 := by omega
      have hia : ∀ i : Fin n, u i ≠ a := fun i ↦
        Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hk0) (Finset.mem_univ i)
      change empiricalTypePMF hn (fun i ↦ (u i, v i)) (a, b) = ((k a : ℝ≥0∞) / n) * ν_fib a b
      rw [empiricalTypePMF_apply,
        Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hia i (Prod.mk.inj h).1]; simp [hk0]⟩
  have hv_ex : (condEmpiricalTypeClass hn u ν).Nonempty := by
    have hfib_ne : ∀ a : U, (S_fib a).Nonempty := fun a ↦ by
      dsimp only [S_fib]; split_ifs with hk
      · exact ⟨y_fib a hk, (mem_empiricalTypeClass_iff hk).mpr (hν_fib_spec a hk).1⟩
      · exact Finset.univ_nonempty
    choose g hg using hfib_ne
    exact ⟨(fiberSplitEquiv u).symm g, (mem_condEmpiricalTypeClass_iff hn).mpr
      ((hfib_eq _).mpr fun a ↦ by simp [(fiberSplitEquiv u).apply_symm_apply, hg a])⟩
  refine ⟨ν, hν_fst, hν_supp, hν_close, fun v hv ↦ ?_, hv_ex, ?_⟩
  · rw [mem_strongTypicalFinset_iff_empiricalTypePMF hn,
      (mem_condEmpiricalTypeClass_iff hn).mp hv]
    exact ⟨hν_supp, fun z _ ↦ hν_close z⟩
  have hsum_eq : (∑ v ∈ condEmpiricalTypeClass hn u ν, (PMF.pi (fun i ↦ W (u i)) v).toReal) =
      ∏ a : U, ∑ y ∈ S_fib a, (PMF.pi (fun _ : Fin (k a) ↦ W a) y).toReal := by
    rw [show condEmpiricalTypeClass hn u ν = Finset.univ.filter fun v : Fin n → V ↦
        ∀ a : U, fiberSplitEquiv u v a ∈ S_fib a by
      ext v; rw [mem_condEmpiricalTypeClass_iff, Finset.mem_filter,
        and_iff_right (Finset.mem_univ v), hfib_eq v]]
    have hprod : (∏ a : U, ∑ y ∈ S_fib a, (PMF.pi (fun _ : Fin (k a) ↦ W a) y).toReal) =
        ∑ g : (a : U) → ↥(S_fib a),
          ∏ a : U, (PMF.pi (fun _ : Fin (k a) ↦ W a) (g a).val).toReal := by
      rw [← Fintype.prod_sum fun a : U ↦ fun y : ↥(S_fib a) ↦
        (PMF.pi (fun _ : Fin (k a) ↦ W a) y.val).toReal]
      exact Finset.prod_congr rfl fun a _ ↦ (Finset.sum_coe_sort (S_fib a) _).symm
    rw [hprod]
    exact Finset.sum_bij (fun v hv a ↦ ⟨fiberSplitEquiv u v a, (Finset.mem_filter.mp hv).2 a⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ (fiberSplitEquiv u).injective
        (funext fun a ↦ congrArg Subtype.val (congrFun h a)))
      (fun g _ ↦ ⟨(fiberSplitEquiv u).symm fun a ↦ (g a).val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun a ↦ by simp [(fiberSplitEquiv u).apply_symm_apply, (g a).property]⟩,
        by ext a; simp [(fiberSplitEquiv u).apply_symm_apply]⟩)
      fun v _ ↦ pi_fiberSplitEquiv_toReal u W v
  have hkl_sum : (n : ℝ) * discreteKLDiv (fun z ↦ (ν z).toReal)
        (fun z ↦ (empiricalTypePMF hn u z.1).toReal * (W z.1 z.2).toReal) =
      ∑ a : U, if 1 ≤ k a then (k a : ℝ) *
        discreteKLDiv (fun b ↦ (ν_fib a b).toReal) (fun b ↦ (W a b).toReal) else 0 := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hk : 1 ≤ k a
    · simp only [hk, ↓reduceIte]; rw [discreteKLDiv_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hkn_ne : (k a : ℝ) / n ≠ 0 := (div_pos (Nat.cast_pos.mpr hk) hn_pos).ne'
      rw [hν_r a b, toReal_empiricalTypePMF_apply hn u a,
        show ((k a : ℝ) / n * (ν_fib a b).toReal) / ((k a : ℝ) / n * (W a b).toReal) =
          (ν_fib a b).toReal / (W a b).toReal by rw [mul_div_mul_left _ _ hkn_ne],
        ← mul_assoc, ← mul_assoc,
        show (n : ℝ) * ((k a : ℝ) / n) = k a by field_simp [hn_pos.ne']]; ring
    · have hk0 : k a = 0 := by omega
      simp only [hk, ↓reduceIte]; rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hν_r a b, hk0]
  have hfib_lb : ∀ a : U, ((n + 1 : ℝ) ^ Fintype.card V)⁻¹ *
        Real.exp (-(if 1 ≤ k a then (k a : ℝ) *
          discreteKLDiv (fun b ↦ (ν_fib a b).toReal) (fun b ↦ (W a b).toReal) else 0)) ≤
        ∑ y ∈ S_fib a, (PMF.pi (fun _ : Fin (k a) ↦ W a) y).toReal := fun a ↦ by
    by_cases hk : 1 ≤ k a
    · simp only [S_fib, hk, ↓reduceDIte, ↓reduceIte]
      have hWsupp : (ν_fib a).support ⊆ (W a).support := fun b hb ↦ by
        have hFc := (F_cond a hk).mem_support_iff b |>.mp ((hν_fib_spec a hk).2.1 hb)
        rw [snd_fiberCond_apply F a (hFu_nz a hk) b] at hFc
        exact ((W a).mem_support_iff b).mpr (hsupp a b (mul_ne_zero_iff.mp hFc).1)
      have hge := sum_eq_empiricalTypePMF_pi_ge hk (W a) (ν_fib a)
        ⟨y_fib a hk, (hν_fib_spec a hk).1⟩ hWsupp
      have hka0 : (0 : ℝ) < (k a : ℝ) + 1 := by exact_mod_cast Nat.succ_pos (k a)
      have hinv_le : ((n + 1 : ℝ) ^ Fintype.card V)⁻¹ ≤ ((k a + 1 : ℝ) ^ Fintype.card V)⁻¹ :=
        (inv_le_inv₀ (pow_pos (by linarith) _) (pow_pos hka0 _)).mpr
          (pow_le_pow_left₀ hka0.le (by exact_mod_cast Nat.add_le_add_right (hk_le a) 1) _)
      rw [← neg_mul]; exact (mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)).trans hge
    · simp only [S_fib, hk, ↓reduceDIte, ↓reduceIte, neg_zero, Real.exp_zero, mul_one,
        (PMF.pi (fun _ : Fin (k a) ↦ W a)).sum_toReal_eq_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  rw [hsum_eq, show ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card V))⁻¹ =
        ∏ _a : U, ((n + 1 : ℝ) ^ Fintype.card V)⁻¹ by
      rw [Finset.prod_const, Finset.card_univ, inv_pow, ← pow_mul, mul_comm (Fintype.card V)],
    show Real.exp (-(n : ℝ) * discreteKLDiv (fun z ↦ (ν z).toReal)
          (fun z ↦ (empiricalTypePMF hn u z.1).toReal * (W z.1 z.2).toReal)) =
        ∏ a : U, Real.exp (-(if 1 ≤ k a then (k a : ℝ) *
          discreteKLDiv (fun b ↦ (ν_fib a b).toReal) (fun b ↦ (W a b).toReal) else 0)) by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← hkl_sum, neg_mul],
    ← Finset.prod_mul_distrib (f := fun _ : U ↦ ((n + 1 : ℝ) ^ Fintype.card V)⁻¹)]
  exact Finset.prod_le_prod₀ (fun a _ ↦ by positivity) fun a _ ↦ hfib_lb a

/-- Strong-typicality conditional lower bound: conditional `W(· | u)`-mass of
`{v | (u, v) ∈ strongTypicalFinset n F μ}` is at least
`(n + 1)^(-|U| |V|) * exp(-n * discreteKLDiv ν ((empiricalTypePMF hn u) ⊗ W))`. -/
theorem sum_strongTypicalFinset_condPi_ge {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n) (F : PMF (U × V)) (W : U → PMF V)
    {μ : ℝ} (hμ : (Fintype.card V : ℝ) / n ≤ μ / 2)
    (hsupp : ∀ a b, F (a, b) ≠ 0 → W a b ≠ 0)
    {u : Fin n → U} (hu : u ∈ strongTypicalFinset n (F.map Prod.fst) (μ / 2)) :
    ∃ ν : PMF (U × V), ν.map Prod.fst = empiricalTypePMF hn u ∧ ν.support ⊆ F.support ∧
      (∀ z : U × V, |(ν z).toReal - (F z).toReal| ≤ μ) ∧
      ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card V))⁻¹ *
        Real.exp (-(n : ℝ) * discreteKLDiv (fun z ↦ (ν z).toReal)
          (fun z ↦ (empiricalTypePMF hn u z.1).toReal * (W z.1 z.2).toReal)) ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin n → V ↦
            (fun i ↦ (u i, v i)) ∈ strongTypicalFinset n F μ),
          (PMF.pi (fun i ↦ W (u i)) v).toReal := by
  obtain ⟨ν, hfst, hνF, hclose, himpl, _, hge⟩ :=
    exists_condTypeClass_strongTypical_pi_ge hn F W hμ hsupp hu
  exact ⟨ν, hfst, hνF, hclose, hge.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, himpl v hv⟩)
    fun _ _ _ ↦ ENNReal.toReal_nonneg)⟩

end TypeClassAndMethodOfTypes

/-! ### 5. KL continuity and closed-slice variational convergence -/

section KLContinuityAndVariational

/-- For fixed `q : α → ℝ`, `p ↦ discreteKLDiv p q` is continuous on
`{p | ∀ a, q a = 0 → p a = 0}`. -/
theorem continuousOn_discreteKLDiv_left {α : Type*} [Fintype α] (q : α → ℝ) :
    ContinuousOn (fun p : α → ℝ ↦ discreteKLDiv p q) {p | ∀ a, q a = 0 → p a = 0} := by
  classical
  have hg : Continuous fun p : α → ℝ ↦
      ∑ a : α, if q a = 0 then 0 else p a * Real.log (p a) - p a * Real.log (q a) :=
    continuous_finsetSum Finset.univ fun a _ ↦ by
      by_cases hqa : q a = 0
      · simp only [hqa, ↓reduceIte]; exact continuous_const
      · simp only [hqa, ↓reduceIte]
        exact (Real.continuous_mul_log.comp (continuous_apply a)).sub
          ((continuous_apply a).mul continuous_const)
  refine hg.continuousOn.congr fun p hp ↦ ?_
  rw [discreteKLDiv_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hqa : q a = 0
  · simp [hqa, hp a hqa]
  · by_cases hpa : p a = 0
    · simp [hqa, hpa]
    · simp only [hqa, hpa, ↓reduceIte, Real.log_div hpa hqa]; ring

/-- The real probability simplex `{p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}` is compact. -/
theorem isCompact_probDistSet (α : Type*) [Fintype α] :
    IsCompact {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1} :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : α ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (IsClosed.inter
      ((show {p : α → ℝ | ∀ a, 0 ≤ p a} = ⋂ a : α, {p : α → ℝ | 0 ≤ p a} by ext; simp) ▸
        isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a))
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)
        continuous_const))
    fun p ⟨hp0, hp1⟩ a _ ↦
      ⟨hp0 a, hp1 ▸ Finset.single_le_sum (fun b _ ↦ hp0 b) (Finset.mem_univ a)⟩

private lemma tendsto_sInf_continuousOn_compact_thickening {α : Type*} [Finite α]
    {f : (α → ℝ) → ℝ} {C K : Set (α → ℝ)} (hf : ContinuousOn f C) (hC : IsCompact C)
    (hK : IsClosed K) (hne : (K ∩ C).Nonempty) :
    Tendsto (fun δ : ℝ ↦ sInf (f '' {p ∈ C | ∃ r ∈ K, ∀ a, |p a - r a| ≤ δ}))
      (𝓝[>] 0) (𝓝 (sInf (f '' (K ∩ C)))) := by
  have := Fintype.ofFinite α; let m := sInf (f '' (K ∩ C))
  let N : ℝ → Set (α → ℝ) := fun δ ↦ {p ∈ C | ∃ r ∈ K, ∀ a, |p a - r a| ≤ δ}
  have hN_ne : ∀ {δ : ℝ}, 0 ≤ δ → (N δ).Nonempty := fun hδ ↦
    let ⟨p₀, hpK, hpC⟩ := hne; ⟨p₀, hpC, p₀, hpK, fun a ↦ by simpa using hδ⟩
  have hC_bdd : BddBelow (f '' C) := (hC.image_of_continuousOn hf).bddBelow
  have hle_m : ∀ {δ : ℝ}, 0 ≤ δ → sInf (f '' N δ) ≤ m := fun hδ ↦
    csInf_le_csInf (hC_bdd.mono (Set.image_mono fun _ hp ↦ hp.1)) (hne.image f)
      (Set.image_mono fun p ⟨hpK, hpC⟩ ↦ ⟨hpC, p, hpK, fun a ↦ by simpa using hδ⟩)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let B : Set (α → ℝ) := {p ∈ C | f p ≤ m - ε / 2}
  have hB_cmp : IsCompact B := hC.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic) fun _ hp ↦ hp.1
  have hge : ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, m - ε / 2 ≤ sInf (f '' N δ) := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · refine ⟨1, zero_lt_one, fun δ hδ ↦ le_csInf ((hN_ne hδ.1.le).image f) ?_⟩
      rintro _ ⟨p, hpN, rfl⟩; by_contra hlt
      have hpB : p ∈ B := ⟨hpN.1, (not_le.mp hlt).le⟩; rw [hBe] at hpB; exact hpB
    · obtain ⟨p₀, hp₀B, hmin⟩ :=
        hB_cmp.exists_isMinOn hBne (Metric.continuous_infDist_pt K).continuousOn
      have hδ₀ : 0 < Metric.infDist p₀ K :=
        (hK.notMem_iff_infDist_pos ⟨hne.some, hne.some_mem.1⟩).mp fun hp₀K ↦ by
          have := csInf_le (hC_bdd.mono (Set.image_mono Set.inter_subset_right))
            ⟨p₀, ⟨hp₀K, hp₀B.1⟩, rfl⟩
          linarith [hp₀B.2]
      refine ⟨Metric.infDist p₀ K, hδ₀, fun δ hδ ↦ le_csInf ((hN_ne hδ.1.le).image f) ?_⟩
      rintro _ ⟨p, ⟨hpC, r, hrK, hpr⟩, rfl⟩; by_contra hlt
      have hdist_le : dist p r ≤ δ :=
        (dist_pi_le_iff hδ.1.le).mpr fun a ↦ by simpa [Real.dist_eq] using hpr a
      linarith [(Metric.infDist_le_dist_of_mem hrK).trans hdist_le,
        show Metric.infDist p₀ K ≤ Metric.infDist p K from hmin ⟨hpC, (not_le.mp hlt).le⟩, hδ.2]
  obtain ⟨δ₀, hδ₀, hge⟩ := hge; refine ⟨δ₀, hδ₀, fun {δ} hδ_pos hδ_dist ↦ ?_⟩
  have hδ_lt : δ < δ₀ := by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_dist
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hge δ ⟨hδ_pos, hδ_lt⟩, hle_m hδ_pos.le]

/-- Variational convergence of infimum KL on closed `δ`-thickenings with support constraint
`{p | ∀ a, q a = 0 → p a = 0}`. -/
theorem tendsto_sInf_discreteKLDiv_closed_support {α : Type*} [Fintype α] (q : α → ℝ)
    {K : Set (α → ℝ)} (hK : IsClosed K)
    (hne : (K ∩ {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, q a = 0 → p a = 0}).Nonempty) :
    Tendsto (fun δ : ℝ ↦ sInf ((fun p ↦ discreteKLDiv p q) ''
        {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
          (∀ a, q a = 0 → p a = 0) ∧ ∃ r ∈ K, ∀ a, |p a - r a| ≤ δ}))
      (𝓝[>] 0) (𝓝 (sInf ((fun p ↦ discreteKLDiv p q) ''
        (K ∩ {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, q a = 0 → p a = 0})))) := by
  let C : Set (α → ℝ) := {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, q a = 0 → p a = 0}
  have hC_closed : IsClosed C :=
    (show C = {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1} ∩
        ⋂ (a : α) (_ : q a = 0), {p : α → ℝ | p a = 0} by
      ext p; simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto) ▸
      (isCompact_probDistSet α).isClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply a) continuous_const)
  simpa only [C, Set.mem_ofPred_eq, and_assoc] using
    tendsto_sInf_continuousOn_compact_thickening (C := C)
      ((continuousOn_discreteKLDiv_left q).mono fun _ hp ↦ hp.2.2)
      ((isCompact_probDistSet α).of_isClosed_subset hC_closed fun _ hp ↦ ⟨hp.1, hp.2.1⟩) hK hne

/-- Variational convergence of infimum KL on closed `δ`-thickenings of `K` for nonzero `q`. -/
theorem tendsto_sInf_discreteKLDiv_closed {α : Type*} [Fintype α] {q : α → ℝ}
    (hq : ∀ a, q a ≠ 0) {K : Set (α → ℝ)} (hK : IsClosed K)
    (hK_sub : K ⊆ {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}) (hK_ne : K.Nonempty) :
    Tendsto (fun δ : ℝ ↦ sInf ((fun p ↦ discreteKLDiv p q) ''
        {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∃ r ∈ K, ∀ a, |p a - r a| ≤ δ}))
      (𝓝[>] 0) (𝓝 (sInf ((fun p ↦ discreteKLDiv p q) '' K))) := by
  have hKS : K ∩ {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∀ a, q a = 0 → p a = 0} = K :=
    Set.inter_eq_left.mpr fun p hp ↦ ⟨(hK_sub hp).1, (hK_sub hp).2, fun a ha ↦ (hq a ha).elim⟩
  have hres := tendsto_sInf_discreteKLDiv_closed_support q hK (hKS.symm ▸ hK_ne)
  rw [hKS] at hres; exact hres.congr fun δ ↦ by congr 2; ext p; simp [hq]

/-- Variational convergence of supremum KL on closed `δ`-thickenings of `K` for nonzero `q`. -/
theorem tendsto_sSup_discreteKLDiv_closed {α : Type*} [Fintype α] {q : α → ℝ}
    (hq : ∀ a, q a ≠ 0) {K : Set (α → ℝ)} (hK : IsClosed K)
    (hK_sub : K ⊆ {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}) (hK_ne : K.Nonempty) :
    Tendsto (fun δ : ℝ ↦ sSup ((fun p ↦ discreteKLDiv p q) ''
        {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧ ∃ r ∈ K, ∀ a, |p a - r a| ≤ δ}))
      (𝓝[>] 0) (𝓝 (sSup ((fun p ↦ discreteKLDiv p q) '' K))) := by
  let C : Set (α → ℝ) := {p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
  have hf : ContinuousOn (fun p ↦ -discreteKLDiv p q) C :=
    ((continuousOn_discreteKLDiv_left q).mono fun p _ a ha ↦ (hq a ha).elim).neg
  have hKC : K ∩ C = K := Set.inter_eq_left.mpr hK_sub
  have hlim := tendsto_sInf_continuousOn_compact_thickening hf (isCompact_probDistSet α) hK
    (hKC.symm ▸ hK_ne)
  rw [hKC] at hlim
  open scoped Pointwise in
  have hsSup_eq : ∀ S : Set (α → ℝ),
      sSup ((fun p ↦ discreteKLDiv p q) '' S) = -sInf ((fun p ↦ -discreteKLDiv p q) '' S) :=
    fun S ↦ by
      rw [show (fun p ↦ -discreteKLDiv p q) '' S = -((fun p ↦ discreteKLDiv p q) '' S) by
        ext y; simp only [Set.mem_image, Set.mem_neg]
        exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by linarith⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, by linarith⟩⟩,
        Real.sInf_neg, neg_neg]
  simpa only [← hsSup_eq, C, Set.mem_ofPred_eq, and_assoc] using hlim.neg

end KLContinuityAndVariational

/-! ### 6. Hamming-norm balls and asymptotic log-cardinality -/

section HammingNormBalls

/-- Exact cardinality of a Hamming-norm ball around `0` in `Fin n → α`. -/
theorem card_hammingNorm_eq (α : Type*) [Fintype α] [DecidableEq α] [Zero α] (n r : ℕ) :
    (Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ r).card =
      TauCeti.hammingBallVolume (Fintype.card α) n r := by
  rw [show (Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ r) =
      TauCeti.hammingBall (0 : Fin n → α) r by
    ext x; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x), TauCeti.mem_hammingBall,
      hammingDist_zero_left], TauCeti.card_hammingBall, Fintype.card_fin]

/-- Global power bound `#{x : Fin n → α | hammingNorm x ≤ r} ≤ |α|^n`. -/
theorem card_hammingNorm_le_pow (α : Type*) [Fintype α] [DecidableEq α] [Zero α] [Nonempty α]
    (n r : ℕ) :
    (Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ r).card ≤ Fintype.card α ^ n :=
  (card_hammingNorm_eq α n r).trans_le (TauCeti.hammingBallVolume_le_pow Fintype.card_pos n r)

/-- $q$-ary entropy upper bound on Hamming-norm ball cardinality. -/
theorem card_hammingNorm_le (α : Type*) [Fintype α] [DecidableEq α] [Zero α]
    (hα : 2 ≤ Fintype.card α) {n r : ℕ} (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    ((Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ r).card : ℝ) ≤
      (Fintype.card α : ℝ) ^
        ((n : ℝ) * Real.qaryEntropyBase (Fintype.card α) ((r : ℝ) / n)) := by
  rw [card_hammingNorm_eq]; exact TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase hα hn hr

/-- Natural-exponential $q$-ary entropy upper bound on Hamming-norm ball cardinality. -/
theorem card_hammingNorm_le_exp_qaryEntropy (α : Type*) [Fintype α] [DecidableEq α] [Zero α]
    (hα : 2 ≤ Fintype.card α) {n r : ℕ} (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    ((Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ r).card : ℝ) ≤
      Real.exp ((n : ℝ) * Real.qaryEntropy (Fintype.card α) ((r : ℝ) / n)) := by
  refine (card_hammingNorm_le α hα hn hr).trans_eq ?_
  have hlogq : Real.log (Fintype.card α : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α))).ne'
  rw [Real.rpow_def_of_pos (by positivity), Real.qaryEntropyBase_def]; congr 1; field_simp [hlogq]

/-- Asymptotic normalized log-cardinality of Hamming-norm ball for `ρ ∈ [0, 1 - 1/|α|]`. -/
theorem tendsto_log_card_hammingNorm_div (α : Type*) [Fintype α] [DecidableEq α] [Zero α]
    (hα : 2 ≤ Fintype.card α) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card α : ℝ))) :
    Tendsto (fun n : ℕ ↦
        Real.log ((Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ ⌊ρ * n⌋₊).card) / n)
      atTop (nhds (Real.qaryEntropy (Fintype.card α) ρ)) := by
  have hlogq : Real.log (Fintype.card α : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α))).ne'
  have hbase :=
    (TauCeti.tendsto_logb_hammingBallVolume_div hα hρ).mul_const (Real.log (Fintype.card α : ℝ))
  rw [show Real.qaryEntropyBase (Fintype.card α) ρ * Real.log (Fintype.card α : ℝ) =
      Real.qaryEntropy (Fintype.card α) ρ by
    rw [Real.qaryEntropyBase_def, div_mul_cancel₀ _ hlogq]] at hbase
  exact hbase.congr fun n ↦ by
    rw [card_hammingNorm_eq, Real.logb, div_right_comm, div_mul_cancel₀ _ hlogq]

/-- Asymptotic normalized log-cardinality of Hamming-norm ball for `1 - 1/|α| ≤ ρ`. -/
theorem tendsto_log_card_hammingNorm_div_of_ge (α : Type*) [Fintype α] [DecidableEq α] [Zero α]
    (hα : 2 ≤ Fintype.card α) {ρ : ℝ} (hρ : 1 - 1 / (Fintype.card α : ℝ) ≤ ρ) :
    Tendsto (fun n : ℕ ↦
        Real.log ((Finset.univ.filter fun x : Fin n → α ↦ hammingNorm x ≤ ⌊ρ * n⌋₊).card) / n)
      atTop (nhds (Real.log (Fintype.card α))) := by
  have hlogq : Real.log (Fintype.card α : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card α))).ne'
  have hbase := (TauCeti.tendsto_logb_hammingBallVolume_div_of_ge hα hρ).mul_const
    (Real.log (Fintype.card α : ℝ))
  rw [one_mul] at hbase
  exact hbase.congr fun n ↦ by
    rw [card_hammingNorm_eq, Real.logb, div_right_comm, div_mul_cancel₀ _ hlogq]

end HammingNormBalls

/-! ### 7. Non-vacuity witnesses on `Bool` and `ZMod 2` -/

section Witnesses

/-- Non-vacuity witness on `[Nontrivial Bool]` at `n = 4`, `μ = 1 / 2`. -/
theorem exists_bool_strongTypical_witness :
    ∃ (P : PMF Bool) (x : Fin 4 → Bool),
      x ∈ strongTypicalFinset 4 P (1 / 2 : ℝ) ∧
      (∑ y : Fin 4 → Bool,
        if y ∉ strongTypicalFinset 4 P (1 / 2 : ℝ) then
          (PMF.pi (fun _ : Fin 4 ↦ P) y).toReal
        else 0) ≤ (1 / 2 : ℝ) := by
  let P : PMF Bool := PMF.uniformFintype Bool; let x : Fin 4 → Bool := ![true, false, true, false]
  refine ⟨P, x, ?_, ?_⟩
  · rw [mem_strongTypicalFinset_iff (by decide : 1 ≤ 4)]
    refine ⟨fun a hPa ↦ by simp [P] at hPa, fun a _ ↦ ?_⟩
    have hc : (Finset.univ.filter fun i : Fin 4 ↦ x i = a).card = 2 := by cases a <;> decide
    have hPa : (P a).toReal = (1 / 2 : ℝ) := by simp [P, Fintype.card_bool]
    rw [hc, hPa]; norm_num
  · refine (sum_notMem_strongTypicalFinset_le (by decide : 1 ≤ 4) P (μ := (1 / 2 : ℝ))
      (by norm_num)).trans_eq ?_
    rw [Fintype.card_bool]; norm_num

/-- Concrete Hamming-norm ball witness on `ZMod 2` of radius `1` in dimension `3`. -/
theorem card_hammingNorm_zmod_two_three_one :
    (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ hammingNorm x ≤ 1).card = 4 := by
  rw [card_hammingNorm_eq, ZMod.card, TauCeti.hammingBallVolume_def]; decide

end Witnesses

end InformationTheory
end
