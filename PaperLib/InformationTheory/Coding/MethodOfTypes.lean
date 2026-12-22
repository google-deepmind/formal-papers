module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.SourceCoding
import PaperLib.Probability.LargeDeviations.Sanov
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Alphabet Method of Types and Type Covering Lemma

Empirical types, type classes, conditional type classes, non-asymptotic type-class probability and
cardinality bounds, and the Csiszár–Körner type covering lemma on finite alphabets.

## Main declarations

- `InformationTheory.IsEmpiricalType`, `InformationTheory.typeClassFinset`,
  `InformationTheory.condTypeClassFinset`.
- `InformationTheory.exists_empiricalType_l1_le`,
  `InformationTheory.pi_typeClassFinset_le_exp_neg_klDiv`,
  `InformationTheory.inv_pow_mul_exp_neg_klDiv_le_pi_typeClassFinset`,
  `InformationTheory.card_typeClassFinset_bounds`,
  `InformationTheory.card_condTypeClassFinset_bounds`.
- `InformationTheory.exists_typeCoveringCodebook`.

## Source correspondence

- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge University Press, 2011, Chapter 2 (Lemmas 2.2, 2.5, 2.6) and
  Chapter 9 (Type Covering Lemma, Lemma 9.1).

## References

* Daisuke Takeuchi, Shun Watanabe, *Tight Exponential Strong Converse for Source Coding Problem
  With Encoded Side Information*, arXiv:2209.10275 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Empirical types and type classes on finite alphabets -/

section Definitions

/-- A probability mass function `P : PMF α` on a finite alphabet `α` is an empirical `n`-type
if `P(a) = N(a \mid x) / n` for some sequence `x : Fin n → α`. -/
def IsEmpiricalType {α : Type*} [DecidableEq α] (n : ℕ) (P : PMF α) : Prop :=
  ∃ x : Fin n → α, ∀ a : α,
    (P a).toReal = ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `IsEmpiricalType`. -/
lemma isEmpiricalType_def {α : Type*} [DecidableEq α] (n : ℕ) (P : PMF α) :
    IsEmpiricalType n P = ∃ x : Fin n → α, ∀ a : α,
      (P a).toReal = ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ) := rfl

/-- The type class $\mathcal{T}_P^n \subseteq \alpha^n$ of sequences `x : Fin n → α` whose
empirical counts match `n * P(a)` for every `a : α`. -/
def typeClassFinset {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : PMF α) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x : Fin n → α ↦
    ∀ a : α, ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) = (n : ℝ) * (P a).toReal

/-- Definitional unfolding of `typeClassFinset`. -/
lemma typeClassFinset_def {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : PMF α) :
    typeClassFinset n P = Finset.univ.filter fun x : Fin n → α ↦
      ∀ a : α, ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
        (n : ℝ) * (P a).toReal := rfl

/-- Membership characterization of `typeClassFinset`. -/
@[simp, grind =] lemma mem_typeClassFinset_iff {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {P : PMF α} {x : Fin n → α} :
    x ∈ typeClassFinset n P ↔
      ∀ a : α, ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
        (n : ℝ) * (P a).toReal := by
  simp [typeClassFinset]

/-- The type class `typeClassFinset n P` is nonempty if and only if `IsEmpiricalType n P`
(for `1 ≤ n`). -/
theorem typeClassFinset_nonempty_iff {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) (P : PMF α) :
    (typeClassFinset n P).Nonempty ↔ IsEmpiricalType n P := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.Nonempty, mem_typeClassFinset_iff, IsEmpiricalType]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun a ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun a ↦ ?_⟩⟩
  · rw [hx a]; field_simp
  · rw [hx a]; field_simp

/-- The conditional type class $\mathcal{T}_{U \mid Y}^n(y) \subseteq U^n$ of sequences `u` such
that `(u, y)` lies in the joint type class `typeClassFinset n PUY`. -/
def condTypeClassFinset {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] [DecidableEq Y]
    (n : ℕ) (PUY : PMF (U × Y)) (y : Fin n → Y) : Finset (Fin n → U) :=
  Finset.univ.filter fun u : Fin n → U ↦ (fun i ↦ (u i, y i)) ∈ typeClassFinset n PUY

/-- Definitional unfolding of `condTypeClassFinset`. -/
lemma condTypeClassFinset_def {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] [DecidableEq Y]
    (n : ℕ) (PUY : PMF (U × Y)) (y : Fin n → Y) :
    condTypeClassFinset n PUY y =
      Finset.univ.filter fun u : Fin n → U ↦ (fun i ↦ (u i, y i)) ∈ typeClassFinset n PUY := rfl

/-- Membership characterization of `condTypeClassFinset`. -/
@[simp, grind =] lemma mem_condTypeClassFinset_iff {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} {PUY : PMF (U × Y)} {y : Fin n → Y}
    {u : Fin n → U} :
    u ∈ condTypeClassFinset n PUY y ↔ (fun i ↦ (u i, y i)) ∈ typeClassFinset n PUY := by
  simp [condTypeClassFinset]

end Definitions

/-! ### Bridge to `TauCeti.Probability` empirical measures and Sanov bounds -/

section SanovBridge

private def pmfToProbMeasure {α : Type*} [MeasurableSpace α]
    (P : PMF α) : ProbabilityMeasure α :=
  ⟨P.toMeasure, inferInstance⟩

private lemma pmfToProbMeasure_apply_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (a : α) :
    (pmfToProbMeasure P : Measure α) {a} = P a :=
  PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)

private lemma pmfToProbMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (a : α) :
    (pmfToProbMeasure P : Measure α).real {a} = (P a).toReal := by
  rw [Measure.real, pmfToProbMeasure_apply_singleton]

private def probMeasureToPMF {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) : PMF α :=
  ⟨fun a ↦ (ν : Measure α) {a}, by
    convert hasSum_fintype (fun a ↦ (ν : Measure α) {a})
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]⟩

private lemma probMeasureToPMF_apply_toReal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : ProbabilityMeasure α) (a : α) :
    (probMeasureToPMF ν a).toReal = (ν : Measure α).real {a} := rfl

private lemma klDiv_nonneg_of_supp {α : Type*} [Fintype α] (P Q : PMF α)
    (hsupp : ∀ a : α, Q a ≠ 0 → P a ≠ 0) :
    0 ≤ discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    Q.sum_toReal_eq_one P.sum_toReal_eq_one fun a hpa0 ↦ by
      by_contra hqa0
      have hqa : Q a ≠ 0 := fun h ↦ hqa0 (by simp [h])
      have hpa : P a = 0 := by
        rw [ENNReal.toReal_eq_zero_iff] at hpa0
        exact hpa0.resolve_right (PMF.apply_ne_top P a)
      exact hsupp a hqa hpa

private lemma empiricalMeasureOfFintype_real_singleton' {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] {m : ℕ}
    (x : Fin (m + 1) → α) (a : α) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} =
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ x i = a).card : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.card_filter, Nat.cast_sum]
  simp_rw [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
  have hsum : (∑ i : Fin (m + 1), (if x i = a then (1 : ℝ≥0∞) else 0).toReal) =
      ∑ i : Fin (m + 1), ((if x i = a then 1 else 0 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum, div_eq_inv_mul]

private lemma mem_typeClassFinset_succ_iff {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {m : ℕ} (Q : PMF α) (x : Fin (m + 1) → α) :
    x ∈ typeClassFinset (m + 1) Q ↔
      x ∈ TauCeti.Probability.typeClass m (pmfToProbMeasure Q) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [mem_typeClassFinset_iff, TauCeti.Probability.mem_typeClass_iff]
  refine ⟨fun hx ↦ ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_singleton fun a ↦ ?_,
    fun hx a ↦ ?_⟩
  · refine ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp ?_
    change (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} =
      (pmfToProbMeasure Q : Measure α).real {a}
    rw [empiricalMeasureOfFintype_real_singleton', pmfToProbMeasure_real_singleton, hx a,
      mul_div_cancel_left₀ _ hm_pos.ne']
  · have h1 : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} =
        (pmfToProbMeasure Q : Measure α).real {a} := by rw [hx]
    rw [empiricalMeasureOfFintype_real_singleton', pmfToProbMeasure_real_singleton] at h1
    rw [← h1, mul_comm, div_mul_cancel₀ _ hm_pos.ne']

private lemma finiteShannonEntropy_pmfToProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : PMF α) :
    TauCeti.Probability.finiteShannonEntropy (pmfToProbMeasure Q) = pmfShannonEntropyReal Q := by
  rw [TauCeti.Probability.finiteShannonEntropy_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pmfToProbMeasure_real_singleton]

private lemma sanovRate_pmfToProbMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α)
    (hsupp : ∀ a : α, Q a ≠ 0 → P a ≠ 0) :
    TauCeti.Probability.sanovRate (pmfToProbMeasure P) (pmfToProbMeasure Q) =
      ENNReal.ofReal (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  let _ : MeasurableSpace α := ‹MeasurableSpace α›
  have hac : ((pmfToProbMeasure Q : ProbabilityMeasure α) : Measure α) ≪
      ((pmfToProbMeasure P : ProbabilityMeasure α) : Measure α) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton] at hs ⊢
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hpa : (pmfToProbMeasure P : Measure α) {a} = 0 :=
      (Finset.sum_eq_zero_iff.mp hs) a ha
    rw [pmfToProbMeasure_apply_singleton] at hpa ⊢
    by_contra hqa
    exact hsupp a hqa hpa
  rw [TauCeti.Probability.sanovRate_def,
    klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  have hsum : (∑ a : α, (pmfToProbMeasure Q : Measure α).real {a} *
      llr (pmfToProbMeasure Q : Measure α) (pmfToProbMeasure P : Measure α) a) =
      discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) := by
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pmfToProbMeasure_real_singleton]
    by_cases hqa : Q a = 0
    · simp [hqa]
    · have hqa_meas : (pmfToProbMeasure Q : Measure α) {a} ≠ 0 := by
        rwa [pmfToProbMeasure_apply_singleton]
      rw [Measure.llr_eq_log_real_div_real_singleton _ _ a
        (fun h0 ↦ hqa_meas (hac h0)) (measure_ne_top _ _),
        pmfToProbMeasure_real_singleton, pmfToProbMeasure_real_singleton]
  simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul, hsum]

private lemma pmfPi_toReal_eq_measurePi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) {m : ℕ} (x : Fin (m + 1) → α) :
    (PMF.pi (fun _ : Fin (m + 1) ↦ P) x).toReal =
      (Measure.pi (fun _ : Fin (m + 1) ↦ (pmfToProbMeasure P : Measure α)) {x}).toReal := by
  rw [PMF.pi_apply, Measure.pi_singleton]
  simp only [pmfToProbMeasure_apply_singleton, ENNReal.toReal_prod]

/-- Empirical-type quantization bound: for any `P : PMF α` on a nonempty finite alphabet and any
`n ≥ 1`, there exists an empirical `n`-type `Q : PMF α` supported on `P.support` such that
`pmfL1Dist Q P ≤ |α| / n`. -/
theorem exists_empiricalType_l1_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (P : PMF α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : PMF α, IsEmpiricalType n Q ∧ (∀ a : α, Q a ≠ 0 → P a ≠ 0) ∧
      pmfL1Dist Q P ≤ (Fintype.card α : ℝ) / (n : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  obtain ⟨ν, ⟨x, rfl⟩, hac, hl1⟩ :=
    TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le
      (pmfToProbMeasure P) m
  let Q := probMeasureToPMF (TauCeti.Probability.empiricalMeasureOfFintype x)
  refine ⟨Q, ⟨x, fun a ↦ ?_⟩, fun a hqa hpa ↦ hqa ?_, ?_⟩
  · rw [probMeasureToPMF_apply_toReal, empiricalMeasureOfFintype_real_singleton']
  · change (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) {a} = 0
    refine hac ?_
    rwa [pmfToProbMeasure_apply_singleton]
  · rw [pmfL1Dist_def]
    have h1 : (∑ a : α, |(Q a).toReal - (P a).toReal|) =
        ∑ a : α, |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).real {a} -
          (pmfToProbMeasure P : Measure α).real {a}| :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [probMeasureToPMF_apply_toReal, pmfToProbMeasure_real_singleton]
    rw [h1]
    exact hl1.trans_eq (by push_cast; rfl)

/-- Exact singleton product probability on a type class `typeClassFinset n Q`:
$P^{\otimes n}(x) = \exp(-n(H(Q) + D(Q \Vert P)))$ whenever $Q \ll P$. -/
theorem pi_singleton_eq_exp_neg_klDiv {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : PMF α) {n : ℕ} (hn : 1 ≤ n) (hsupp : ∀ a : α, Q a ≠ 0 → P a ≠ 0)
    {x : Fin n → α} (hx : x ∈ typeClassFinset n Q) :
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      Real.exp (-(n : ℝ) * (pmfShannonEntropyReal Q +
        discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hx' : TauCeti.Probability.empiricalMeasureOfFintype x = pmfToProbMeasure Q :=
    TauCeti.Probability.mem_typeClass_iff.mp ((mem_typeClassFinset_succ_iff Q x).mp hx)
  have hac : ((pmfToProbMeasure Q : ProbabilityMeasure α) : Measure α) ≪
      ((pmfToProbMeasure P : ProbabilityMeasure α) : Measure α) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton] at hs ⊢
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hpa : (pmfToProbMeasure P : Measure α) {a} = 0 := (Finset.sum_eq_zero_iff.mp hs) a ha
    rw [pmfToProbMeasure_apply_singleton] at hpa ⊢
    by_contra hqa
    exact hsupp a hqa hpa
  have hpi := (TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate
    (pmfToProbMeasure P) (hx'.symm ▸ hac)).2
  rw [pmfPi_toReal_eq_measurePi P x, hpi, hx', finiteShannonEntropy_pmfToProbMeasure,
    sanovRate_pmfToProbMeasure P Q hsupp, EReal.coe_ennreal_ofReal,
    max_eq_left (klDiv_nonneg_of_supp P Q hsupp)]
  have hexp : EReal.exp (-((m + 1 : ℝ) : EReal) *
      ((pmfShannonEntropyReal Q : EReal) +
        (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) : EReal))) =
      ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) * (pmfShannonEntropyReal Q +
        discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)))) := by
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul, EReal.exp_coe]
    push_cast; rfl
  rw [hexp, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Upper bound on the product probability of a type class:
$P^{\otimes n}(\mathcal{T}_Q^n) \le \exp(-n D(Q \Vert P))$ whenever $Q \ll P$. -/
theorem pi_typeClassFinset_le_exp_neg_klDiv {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : PMF α) {n : ℕ} (hn : 1 ≤ n) (hsupp : ∀ a : α, Q a ≠ 0 → P a ≠ 0) :
    ∑ x ∈ typeClassFinset n Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hle := TauCeti.Probability.pi_typeClass_le_exp_neg_mul_sanovRate
    (pmfToProbMeasure P) (pmfToProbMeasure Q) m
  have hset : (typeClassFinset (m + 1) Q : Set (Fin (m + 1) → α)) =
      TauCeti.Probability.typeClass m (pmfToProbMeasure Q) := by
    ext x; exact mem_typeClassFinset_succ_iff Q x
  have hsum_eq : (∑ x ∈ typeClassFinset (m + 1) Q, (PMF.pi (fun _ : Fin (m + 1) ↦ P) x).toReal) =
      (Measure.pi (fun _ : Fin (m + 1) ↦ (pmfToProbMeasure P : Measure α))
        (TauCeti.Probability.typeClass m (pmfToProbMeasure Q))).toReal := by
    rw [← hset, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun x _ ↦ pmfPi_toReal_eq_measurePi P x
  rw [sanovRate_pmfToProbMeasure P Q hsupp, EReal.coe_ennreal_ofReal,
    max_eq_left (klDiv_nonneg_of_supp P Q hsupp)] at hle
  have hexp : EReal.exp (-((m + 1 : ℝ) : EReal) *
      (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) : EReal)) =
      ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) *
        discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))) := by
    rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
    push_cast; rfl
  rw [hexp] at hle
  rw [hsum_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_nonneg _))

/-- Lower bound on the product probability of an empirical type class:
$(n + 1)^{-|\alpha|} \exp(-n D(Q \Vert P)) \le P^{\otimes n}(\mathcal{T}_Q^n)$. -/
theorem inv_pow_mul_exp_neg_klDiv_le_pi_typeClassFinset {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (P Q : PMF α) {n : ℕ} (hn : 1 ≤ n) (hQ : IsEmpiricalType n Q)
    (hsupp : ∀ a : α, Q a ≠ 0 → P a ≠ 0) :
    (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) *
      Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) ≤
      ∑ x ∈ typeClassFinset n Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₀, hx₀⟩ := (typeClassFinset_nonempty_iff hn Q).mpr hQ
  have hmem : pmfToProbMeasure Q ∈ TauCeti.Probability.empiricalTypes α m :=
    ⟨x₀, TauCeti.Probability.mem_typeClass_iff.mp ((mem_typeClassFinset_succ_iff Q x₀).mp hx₀)⟩
  have hge := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass
    (pmfToProbMeasure P) hmem
  have hset : (typeClassFinset (m + 1) Q : Set (Fin (m + 1) → α)) =
      TauCeti.Probability.typeClass m (pmfToProbMeasure Q) := by
    ext x; exact mem_typeClassFinset_succ_iff Q x
  have hsum_eq : (∑ x ∈ typeClassFinset (m + 1) Q, (PMF.pi (fun _ : Fin (m + 1) ↦ P) x).toReal) =
      (Measure.pi (fun _ : Fin (m + 1) ↦ (pmfToProbMeasure P : Measure α))
        (TauCeti.Probability.typeClass m (pmfToProbMeasure Q))).toReal := by
    rw [← hset, ← sum_measure_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun x _ ↦ pmfPi_toReal_eq_measurePi P x
  rw [sanovRate_pmfToProbMeasure P Q hsupp, EReal.coe_ennreal_ofReal,
    max_eq_left (klDiv_nonneg_of_supp P Q hsupp)] at hge
  have hexp : EReal.exp (-((m + 1 : ℝ) : EReal) *
      (discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal) : EReal)) =
      ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) *
        discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))) := by
    rw [← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
    push_cast; rfl
  rw [hexp] at hge
  have hfin_rhs : Measure.pi (fun _ : Fin (m + 1) ↦ (pmfToProbMeasure P : Measure α))
      (TauCeti.Probability.typeClass m (pmfToProbMeasure Q)) ≠ ⊤ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hfin_rhs hge
  rw [← hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  have hbase : ((m + 2 : ℝ≥0∞)).toReal = ((m + 1 : ℕ) : ℝ) + 1 := by
    rw [show (m + 2 : ℝ≥0∞) = ((m + 2 : ℕ) : ℝ≥0∞) by push_cast; rfl, ENNReal.toReal_natCast]
    push_cast; ring
  rwa [hbase] at hreal

/-- Type-class cardinality bounds (Csiszár–Körner Lemma 2.2): for an empirical `n`-type `Q`
with `n ≥ 1`,
$(n + 1)^{-|\alpha|} \exp(n H(Q)) \le |\mathcal{T}_Q^n| \le \exp(n H(Q))$. -/
theorem card_typeClassFinset_bounds {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (Q : PMF α) {n : ℕ} (hn : 1 ≤ n) (hQ : IsEmpiricalType n Q) :
    (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) * Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) ≤
      ((typeClassFinset n Q).card : ℝ) ∧
      ((typeClassFinset n Q).card : ℝ) ≤ Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) := by
  have hkl0 : discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (Q a).toReal) = 0 := by
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q a)) with h0 | hpos
    · simp [← h0]
    · rw [div_self hpos.ne', Real.log_one, mul_zero]
  have hsum : (∑ x ∈ typeClassFinset n Q, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal) =
      ((typeClassFinset n Q).card : ℝ) * Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) := by
    have hterm : ∀ x ∈ typeClassFinset n Q,
        (PMF.pi (fun _ : Fin n ↦ Q) x).toReal = Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) :=
      fun x hx ↦ by
        rw [pi_singleton_eq_exp_neg_klDiv Q Q hn (fun _ h ↦ h) hx, hkl0, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hlow := inv_pow_mul_exp_neg_klDiv_le_pi_typeClassFinset Q Q hn hQ (fun _ h ↦ h)
  have hup := pi_typeClassFinset_le_exp_neg_klDiv Q Q hn (fun _ h ↦ h)
  rw [hkl0, mul_zero, Real.exp_zero, mul_one, hsum] at hlow
  rw [hkl0, mul_zero, Real.exp_zero, hsum] at hup
  have hexp_pos : 0 < Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have hmul :=
      mul_le_mul_of_nonneg_right hlow (Real.exp_pos ((n : ℝ) * pmfShannonEntropyReal Q)).le
    have hmul' : (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) *
        Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) ≤
        ((typeClassFinset n Q).card : ℝ) *
          (Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal Q)) := by
      linarith [show ((typeClassFinset n Q).card : ℝ) *
          Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) =
        ((typeClassFinset n Q).card : ℝ) *
          (Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal Q)) by ring]
    rw [← Real.exp_add, show -(n : ℝ) * pmfShannonEntropyReal Q +
      (n : ℝ) * pmfShannonEntropyReal Q = 0 by ring, Real.exp_zero, mul_one] at hmul'
    exact hmul'
  · have hmul :=
      mul_le_mul_of_nonneg_right hup (Real.exp_pos ((n : ℝ) * pmfShannonEntropyReal Q)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show -(n : ℝ) * pmfShannonEntropyReal Q +
      (n : ℝ) * pmfShannonEntropyReal Q = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul

end SanovBridge

/-! ### Conditional type classes and the Type Covering Lemma -/

section ConditionalTypesAndCovering

/-- Marginalizing an empirical `n`-type yields an empirical `n`-type. -/
theorem isEmpiricalType_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {n : ℕ} {P : PMF α} (hP : IsEmpiricalType n P) (f : α → β) : IsEmpiricalType n (P.map f) := by
  obtain ⟨x, hx⟩ := hP
  refine ⟨fun i ↦ f (x i), fun b ↦ ?_⟩
  let supp : Finset α := Finset.univ.image x
  have hP_zero : ∀ a ∉ supp, P a = 0 := by
    intro a ha
    have htr : (P a).toReal = 0 := by
      rw [hx a]
      have hemp : (Finset.univ.filter fun i : Fin n ↦ x i = a) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
      simp [hemp]
    exact ((ENNReal.toReal_eq_zero_iff (P a)).mp htr).resolve_right (P.apply_ne_top a)
  rw [PMF.map_apply, tsum_eq_sum (s := supp) (fun a ha ↦ by simp [hP_zero a ha]),
    ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top])]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  trans (∑ a ∈ supp.filter (fun a : α ↦ f a = b), (P a).toReal)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h1 <;> simp_all [eq_comm]
  simp_rw [hx, ← Finset.sum_div]
  have hpart : (Finset.univ.filter fun i : Fin n ↦ f (x i) = b) =
      (supp.filter fun a : α ↦ f a = b).biUnion
        (fun a ↦ Finset.univ.filter fun i : Fin n ↦ x i = a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, supp,
      Finset.mem_image]
    exact ⟨fun h ↦ ⟨x i, ⟨⟨i, rfl⟩, h⟩, rfl⟩, fun ⟨a, ⟨_, ha⟩, hxa⟩ ↦ hxa ▸ ha⟩
  have hcard_eq : ((Finset.univ.filter fun i : Fin n ↦ f (x i) = b).card : ℝ) =
      ∑ a ∈ supp.filter (fun a : α ↦ f a = b),
        ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) := by
    exact_mod_cast (by
      rw [hpart, Finset.card_biUnion]
      intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  rw [hcard_eq]

private lemma exists_perm_comp_eq_of_mem_typeClassFinset {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n : ℕ} {PY : PMF Y} {y₁ y₂ : Fin n → Y}
    (hy₁ : y₁ ∈ typeClassFinset n PY) (hy₂ : y₂ ∈ typeClassFinset n PY) :
    ∃ σ : Equiv.Perm (Fin n), y₂ = y₁ ∘ σ := by
  have hcard : ∀ y : Y,
      (Finset.univ.filter fun i : Fin n ↦ y₂ i = y).card =
        (Finset.univ.filter fun i : Fin n ↦ y₁ i = y).card := fun y ↦ by
    exact_mod_cast (mem_typeClassFinset_iff.mp hy₂ y).trans (mem_typeClassFinset_iff.mp hy₁ y).symm
  let e := fun y : Y ↦ Finset.equivOfCardEq (hcard y)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ (e (y₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).val
      invFun := fun j ↦ ((e (y₁ j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).val
      left_inv := fun i ↦ by
        let z := e (y₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hy_eq : y₁ z.val = y₂ i := (Finset.mem_filter.mp z.property).2
        have happ : ∀ (y₁' y₂' : Y) (hy : y₁' = y₂')
            (hj : z.val ∈ Finset.univ.filter fun j : Fin n ↦ y₁ j = y₁')
            (a : ↥(Finset.univ.filter fun i : Fin n ↦ y₂ i = y₂')),
            (⟨z.val, by simpa [hy] using hj⟩ :
              ↥(Finset.univ.filter fun j : Fin n ↦ y₁ j = y₂')) = e y₂' a →
            ((e y₁').symm ⟨z.val, hj⟩).val = a.val := by
          rintro y₁' _ rfl hj a h
          rw [h, Equiv.symm_apply_apply]
        exact happ _ (y₂ i) hy_eq
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z.val, rfl⟩)
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          (Subtype.ext rfl)
      right_inv := fun j ↦ by
        let z := (e (y₁ j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have hy_eq : y₂ z.val = y₁ j := (Finset.mem_filter.mp z.property).2
        have happ : ∀ (y₁' y₂' : Y) (hy : y₁' = y₂')
            (hi : z.val ∈ Finset.univ.filter fun i : Fin n ↦ y₂ i = y₂')
            (w : ↥(Finset.univ.filter fun j : Fin n ↦ y₁ j = y₁')),
            (⟨z.val, by simpa [hy] using hi⟩ :
              ↥(Finset.univ.filter fun i : Fin n ↦ y₂ i = y₁')) = (e y₁').symm w →
            (e y₂' ⟨z.val, hi⟩).val = w.val := by
          rintro y₁' _ rfl hi w h
          rw [h, Equiv.apply_symm_apply]
        exact happ (y₁ j) _ hy_eq.symm
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z.val, rfl⟩)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          (Subtype.ext rfl) }
  refine ⟨σ, funext fun i ↦ ?_⟩
  let z := e (y₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact (Finset.mem_filter.mp z.property).2.symm

/-- Conditional type class cardinality is invariant across all sequences `y` in the marginal
type class `typeClassFinset n (PUY.map Prod.snd)`. -/
theorem card_condTypeClassFinset_eq_of_mem {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} (PUY : PMF (U × Y)) {y₁ y₂ : Fin n → Y}
    (hy₁ : y₁ ∈ typeClassFinset n (PUY.map Prod.snd))
    (hy₂ : y₂ ∈ typeClassFinset n (PUY.map Prod.snd)) :
    (condTypeClassFinset n PUY y₁).card = (condTypeClassFinset n PUY y₂).card := by
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_mem_typeClassFinset hy₁ hy₂
  refine Finset.card_bij (fun u _ ↦ u ∘ σ) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · rw [mem_condTypeClassFinset_iff, mem_typeClassFinset_iff] at hu ⊢
    intro p
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ((u ∘ σ) i, (y₁ ∘ σ) i) = p).card =
        (Finset.univ.filter fun i : Fin n ↦ (u i, y₁ i) = p).card :=
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.apply_symm_apply j⟩)
    rw [hcard, hu p]
  · ext i; simpa using congrFun h (σ.symm i)
  · refine ⟨v ∘ σ.symm, ?_, by ext i; simp⟩
    rw [mem_condTypeClassFinset_iff, mem_typeClassFinset_iff] at hv ⊢
    intro p
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ((v ∘ σ.symm) i, y₁ i) = p).card =
        (Finset.univ.filter fun i : Fin n ↦ (v i, (y₁ ∘ σ) i) = p).card :=
      Finset.card_bij (fun i _ ↦ σ.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          σ.symm_apply_apply j⟩)
    rw [hcard, hv p]

private lemma snd_mem_typeClassFinset_of_mem {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} {PUY : PMF (U × Y)} {w : Fin n → U × Y}
    (hw : w ∈ typeClassFinset n PUY) :
    (fun i ↦ (w i).2) ∈ typeClassFinset n (PUY.map Prod.snd) := by
  rw [mem_typeClassFinset_iff] at hw ⊢
  intro y
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun p _ ↦ by
      split_ifs <;> [exact PUY.apply_ne_top p; exact ENNReal.zero_ne_top])]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  trans ((n : ℝ) * ∑ u : U, (PUY (u, y)).toReal)
  swap
  · congr 1
    symm
    trans (∑ a ∈ Finset.univ.filter (fun a : U × Y ↦ a.2 = y), (PUY a).toReal)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h1 <;> simp_all [eq_comm]
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ y) h
  rw [Finset.mul_sum]
  simp_rw [← hw]
  norm_cast
  have hpart : (Finset.univ.filter fun i : Fin n ↦ (w i).2 = y) =
      Finset.univ.biUnion (fun u : U ↦ Finset.univ.filter fun i : Fin n ↦ w i = (u, y)) := by
    ext i; simp [Prod.ext_iff, eq_comm]
  rw [hpart, Finset.card_biUnion]
  intro u₁ _ u₂ _ hne
  exact Finset.disjoint_left.mpr fun i h1 h2 ↦
    hne (congrArg Prod.fst ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-- Exact fiber product identity:
$|\mathcal{T}_{UY}^n| = |\mathcal{T}_Y^n| \cdot |\mathcal{T}_{U \mid Y}^n(y)|$ for any
$y \in \mathcal{T}_Y^n$. -/
theorem card_typeClassFinset_eq_mul_cond {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} (PUY : PMF (U × Y)) {y : Fin n → Y}
    (hy : y ∈ typeClassFinset n (PUY.map Prod.snd)) :
    (typeClassFinset n PUY).card =
      (typeClassFinset n (PUY.map Prod.snd)).card * (condTypeClassFinset n PUY y).card := by
  let TY := typeClassFinset n (PUY.map Prod.snd)
  have hpart : typeClassFinset n PUY =
      TY.biUnion fun y' ↦ (condTypeClassFinset n PUY y').image fun u i ↦ (u i, y' i) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_condTypeClassFinset_iff]
    refine ⟨fun hw ↦ ⟨fun i ↦ (w i).2, snd_mem_typeClassFinset_of_mem hw,
      fun i ↦ (w i).1, by simpa using hw, by ext i <;> rfl⟩, ?_⟩
    rintro ⟨y', _, u, hu, rfl⟩
    exact hu
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ y' ∈ TY,
        ((condTypeClassFinset n PUY y').image fun u i ↦ (u i, y' i)).card =
          (condTypeClassFinset n PUY y).card := fun y' hy' ↦ by
      rw [Finset.card_image_of_injective _
        fun u₁ u₂ h ↦ funext fun i ↦ congrArg Prod.fst (congrFun h i)]
      exact card_condTypeClassFinset_eq_of_mem PUY hy' hy
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun w h1 h2 ↦ hne ?_
    rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, _, h2'⟩
    ext i; exact (congrArg Prod.snd (congrFun h2' i)).symm

/-- Cardinality bounds for conditional type classes: for `n ≥ 1`, an empirical `n`-type `PUY`,
and $y \in \mathcal{T}_Y^n$,
$(n + 1)^{-|U||Y|} \exp(n H(U \mid Y)) \le |\mathcal{T}_{U \mid Y}^n(y)| \le
(n + 1)^{|Y|} \exp(n H(U \mid Y))$. -/
theorem card_condTypeClassFinset_bounds {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) (PUY : PMF (U × Y))
    (hPUY : IsEmpiricalType n PUY) {y : Fin n → Y}
    (hy : y ∈ typeClassFinset n (PUY.map Prod.snd)) :
    (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
        Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY -
          pmfShannonEntropyReal (PUY.map Prod.snd))) ≤
      ((condTypeClassFinset n PUY y).card : ℝ) ∧
      ((condTypeClassFinset n PUY y).card : ℝ) ≤
        ((n + 1 : ℝ) ^ Fintype.card Y) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY -
            pmfShannonEntropyReal (PUY.map Prod.snd))) := by
  let idx0 : Fin n := ⟨0, hn⟩
  have hU_ne : Nonempty U := ⟨(Classical.choose hPUY idx0).1⟩
  have hY_ne : Nonempty Y := ⟨y idx0⟩
  have hPY : IsEmpiricalType n (PUY.map Prod.snd) := isEmpiricalType_map hPUY Prod.snd
  obtain ⟨hUY_low, hUY_up⟩ := card_typeClassFinset_bounds PUY hn hPUY
  obtain ⟨hY_low, hY_up⟩ := card_typeClassFinset_bounds (PUY.map Prod.snd) hn hPY
  have hprod : ((typeClassFinset n PUY).card : ℝ) =
      ((typeClassFinset n (PUY.map Prod.snd)).card : ℝ) *
        ((condTypeClassFinset n PUY y).card : ℝ) := by
    exact_mod_cast card_typeClassFinset_eq_mul_cond PUY hy
  have hY_card_pos : (0 : ℝ) < ((typeClassFinset n (PUY.map Prod.snd)).card : ℝ) := by
    have hpos : 0 < (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
        Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) :=
      mul_pos (inv_pos.mpr (pow_pos (by positivity) _)) (Real.exp_pos _)
    linarith
  have hpow_uy : Fintype.card (U × Y) = Fintype.card U * Fintype.card Y := Fintype.card_prod U Y
  rw [hpow_uy] at hUY_low
  refine ⟨?_, ?_⟩
  · have h1 : (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
        Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY) ≤
        Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
          ((condTypeClassFinset n PUY y).card : ℝ) := by
      calc
        (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY)
          ≤ ((typeClassFinset n PUY).card : ℝ) := hUY_low
        _ = ((typeClassFinset n (PUY.map Prod.snd)).card : ℝ) *
              ((condTypeClassFinset n PUY y).card : ℝ) := hprod
        _ ≤ Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
              ((condTypeClassFinset n PUY y).card : ℝ) :=
            mul_le_mul_of_nonneg_right hY_up (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.exp_pos (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd))).le
    have hrew : Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
        ((((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY)) =
        (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY -
            pmfShannonEntropyReal (PUY.map Prod.snd))) := by
      rw [show (n : ℝ) * (pmfShannonEntropyReal PUY -
            pmfShannonEntropyReal (PUY.map Prod.snd)) =
          -(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd) +
            (n : ℝ) * pmfShannonEntropyReal PUY by ring, Real.exp_add]
      ring
    have hrew2 : Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
        (Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
          ((condTypeClassFinset n PUY y).card : ℝ)) =
        ((condTypeClassFinset n PUY y).card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  · have h1 : (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
        Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
          ((condTypeClassFinset n PUY y).card : ℝ) ≤
        Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY) := by
      calc
        (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
            Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
              ((condTypeClassFinset n PUY y).card : ℝ)
          ≤ ((typeClassFinset n (PUY.map Prod.snd)).card : ℝ) *
              ((condTypeClassFinset n PUY y).card : ℝ) :=
            mul_le_mul_of_nonneg_right hY_low (Nat.cast_nonneg _)
        _ = ((typeClassFinset n PUY).card : ℝ) := hprod.symm
        _ ≤ Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY) := hUY_up
    have hfac_pos : 0 < ((n + 1 : ℝ) ^ Fintype.card Y) *
        Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) :=
      mul_pos (pow_pos (by positivity) _) (Real.exp_pos _)
    have h2 := mul_le_mul_of_nonneg_left h1 hfac_pos.le
    have hpow_ne : ((n + 1 : ℝ) ^ Fintype.card Y) ≠ 0 := pow_ne_zero _ (by positivity)
    have hrew : ((n + 1 : ℝ) ^ Fintype.card Y) *
        Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
        ((((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
            ((condTypeClassFinset n PUY y).card : ℝ)) =
        ((condTypeClassFinset n PUY y).card : ℝ) := by
      have hexp1 : Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc
        ((n + 1 : ℝ) ^ Fintype.card Y) *
            Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
            ((((n + 1 : ℝ) ^ Fintype.card Y)⁻¹) *
              Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
                ((condTypeClassFinset n PUY y).card : ℝ))
          = (((n + 1 : ℝ) ^ Fintype.card Y) * (((n + 1 : ℝ) ^ Fintype.card Y)⁻¹)) *
              (Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
                Real.exp ((n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd))) *
              ((condTypeClassFinset n PUY y).card : ℝ) := by ring
        _ = 1 * 1 * ((condTypeClassFinset n PUY y).card : ℝ) := by
            rw [mul_inv_cancel₀ hpow_ne, hexp1]
        _ = ((condTypeClassFinset n PUY y).card : ℝ) := by ring
    have hrew2 : ((n + 1 : ℝ) ^ Fintype.card Y) *
        Real.exp (-(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd)) *
        Real.exp ((n : ℝ) * pmfShannonEntropyReal PUY) =
        ((n + 1 : ℝ) ^ Fintype.card Y) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY -
            pmfShannonEntropyReal (PUY.map Prod.snd))) := by
      rw [show (n : ℝ) * (pmfShannonEntropyReal PUY -
            pmfShannonEntropyReal (PUY.map Prod.snd)) =
          -(n : ℝ) * pmfShannonEntropyReal (PUY.map Prod.snd) +
            (n : ℝ) * pmfShannonEntropyReal PUY by ring, Real.exp_add]
      ring
    linarith

private lemma pmfShannonEntropyReal_le_log_of_isEmpiricalType {Y : Type*} [Fintype Y]
    [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) {PY : PMF Y} (hPY : IsEmpiricalType n PY) :
    pmfShannonEntropyReal PY ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hPY
  let suppFin : Finset Y := Finset.univ.image y₀
  have hsupp_card : suppFin.card ≤ n :=
    (Finset.card_image_le).trans (by simp)
  have hzero : ∀ y : Y, y ∉ suppFin → (PY y).toReal = 0 := by
    intro y hy
    rw [hy₀ y]
    have hempty : (Finset.univ.filter fun i : Fin n ↦ y₀ i = y) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    rw [hempty]; simp
  rw [pmfShannonEntropyReal_def]
  have hsum_supp : (∑ y : Y, Real.negMulLog (PY y).toReal) =
      ∑ y ∈ suppFin, Real.negMulLog (PY y).toReal := by
    symm
    refine Finset.sum_subset (Finset.subset_univ suppFin) fun y _ hy ↦ ?_
    rw [hzero y hy, Real.negMulLog_zero]
  rw [hsum_supp]
  rcases suppFin.eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, Finset.sum_empty]
    exact Real.log_nonneg (by norm_cast; omega)
  · have hpos_card : (0 : ℝ) < (suppFin.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsum_one : ∑ y ∈ suppFin, (PY y).toReal = 1 := by
      have hall := PY.sum_toReal_eq_one
      rw [← Finset.sum_subset (Finset.subset_univ suppFin) fun y _ hy ↦ hzero y hy] at hall
      exact hall
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := suppFin) (w := fun _ ↦ (suppFin.card : ℝ)⁻¹)
      (p := fun y ↦ (PY y).toReal)
      (fun _ _ ↦ inv_nonneg.mpr hpos_card.le)
      (by simp [hne.card_pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr ENNReal.toReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_one, mul_one, Real.negMulLog,
      Real.log_inv, mul_neg, neg_mul, neg_neg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hpos_card.le
    rw [mul_inv_cancel_left₀ hpos_card.ne', Finset.mul_sum] at hmul
    simp only [mul_neg, mul_inv_cancel_left₀ hpos_card.ne'] at hmul
    simp only [Real.negMulLog, neg_mul]
    exact hmul.trans (Real.log_le_log hpos_card
      (Nat.cast_le.mpr (hsupp_card.trans (Nat.le_add_right n 1))))

/-- Type Covering Lemma (Csiszár–Körner Lemma 9.1): for any empirical joint `n`-type `PUY`
with `n ≥ 1`, there exists a codebook $\mathcal{C} = \{u_1^n, \dots, u_L^n\} \subseteq
\mathcal{T}_U^n$ of size
$1 \le L \le \exp(n I(U \land Y) + (|U||Y| + 4)\log(n + 1))$
covering every $y^n \in \mathcal{T}_Y^n$ in the sense that $(u_i^n, y^n) \in \mathcal{T}_{UY}^n$
for some $i \in \{1, \dots, L\}$. -/
theorem exists_typeCoveringCodebook {U Y : Type*} [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq Y] {n : ℕ} (hn : 1 ≤ n) (PUY : PMF (U × Y))
    (hPUY : IsEmpiricalType n PUY) :
    ∃ (L : ℕ) (codebook : Fin L → (Fin n → U)),
      1 ≤ L ∧
      (L : ℝ) ≤ Real.exp ((n : ℝ) *
        (pmfShannonEntropyReal (PUY.map Prod.fst) +
          pmfShannonEntropyReal (PUY.map Prod.snd) -
          pmfShannonEntropyReal PUY) +
        ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log (n + 1)) ∧
      (∀ i : Fin L, codebook i ∈ typeClassFinset n (PUY.map Prod.fst)) ∧
      (∀ y ∈ typeClassFinset n (PUY.map Prod.snd),
        ∃ i : Fin L, (fun j ↦ (codebook i j, y j)) ∈ typeClassFinset n PUY) := by
  let idx0 : Fin n := ⟨0, hn⟩
  let PU := PUY.map Prod.fst
  let PY := PUY.map Prod.snd
  let TU := typeClassFinset n PU
  let TY := typeClassFinset n PY
  let PUY_swap := PUY.map Prod.swap
  have hPU : IsEmpiricalType n PU := isEmpiricalType_map hPUY Prod.fst
  have hPY : IsEmpiricalType n PY := isEmpiricalType_map hPUY Prod.snd
  have hPUY_swap : IsEmpiricalType n PUY_swap := isEmpiricalType_map hPUY Prod.swap
  obtain ⟨u₀, hu₀⟩ := (typeClassFinset_nonempty_iff hn PU).mpr hPU
  obtain ⟨y₀, hy₀⟩ := (typeClassFinset_nonempty_iff hn PY).mpr hPY
  have hU_ne : Nonempty U := ⟨u₀ idx0⟩
  have hY_ne : Nonempty Y := ⟨y₀ idx0⟩
  have hTU_ne : TU.Nonempty := ⟨u₀, hu₀⟩
  have hTY_ne : TY.Nonempty := ⟨y₀, hy₀⟩
  let N : (Fin n → U) → Finset (Fin n → Y) := fun u ↦
    TY.filter fun y ↦ (fun j ↦ (u j, y j)) ∈ typeClassFinset n PUY
  have hN_eq_cond : ∀ u ∈ TU, N u = condTypeClassFinset n PUY_swap u := by
    intro u _
    ext y
    simp only [N, TY, Finset.mem_filter, mem_condTypeClassFinset_iff, mem_typeClassFinset_iff]
    refine ⟨fun ⟨_, h⟩ p ↦ ?_, fun h ↦ ?_⟩
    · have hp := h p.swap
      have hcnt : (Finset.univ.filter fun i : Fin n ↦ (y i, u i) = p) =
          Finset.univ.filter fun i : Fin n ↦ (u i, y i) = p.swap := by
        ext i; simp [Prod.ext_iff, and_comm]
      have hpmf : (PUY_swap p).toReal = (PUY p.swap).toReal := by
        rw [PMF.map_apply, tsum_eq_single p.swap]
        · simp
        · intro q hq; simp [show p ≠ q.swap by intro h; exact hq (by subst h; simp)]
      rw [hcnt, hpmf]; exact hp
    · have huy : ∀ p : U × Y, ((Finset.univ.filter fun i : Fin n ↦ (u i, y i) = p).card : ℝ) =
          (n : ℝ) * (PUY p).toReal := fun p ↦ by
        have hp := h p.swap
        have hcnt : (Finset.univ.filter fun i : Fin n ↦ (u i, y i) = p) =
            Finset.univ.filter fun i : Fin n ↦ (y i, u i) = p.swap := by
          ext i; simp [Prod.ext_iff, and_comm]
        have hpmf : (PUY p).toReal = (PUY_swap p.swap).toReal := by
          rw [PMF.map_apply, tsum_eq_single p]
          · simp
          · intro q hq
            simp [show p.swap ≠ q.swap by intro h; exact hq (Prod.swap_injective h).symm]
        rw [hcnt, hpmf]; exact hp
      exact ⟨mem_typeClassFinset_iff.mp
        (snd_mem_typeClassFinset_of_mem (mem_typeClassFinset_iff.mpr huy)), huy⟩
  let Ku : ℕ := (condTypeClassFinset n PUY_swap u₀).card
  let My : ℕ := (condTypeClassFinset n PUY y₀).card
  have hKu_const : ∀ u ∈ TU, (N u).card = Ku := fun u hu ↦ by
    rw [hN_eq_cond u hu]
    exact card_condTypeClassFinset_eq_of_mem PUY_swap
      (by rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl])
      (by rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl])
  have hMy_const : ∀ y ∈ TY, (condTypeClassFinset n PUY y).card = My := fun y hy ↦
    card_condTypeClassFinset_eq_of_mem PUY hy hy₀
  have hswap_card : (typeClassFinset n PUY_swap).card = (typeClassFinset n PUY).card := by
    refine Finset.card_bij (fun w _ i ↦ (w i).swap)
      (fun w hw ↦ mem_typeClassFinset_iff.mpr fun p ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun i ↦ Prod.swap_injective (congrFun h i))
      (fun w hw ↦ ⟨fun i ↦ (w i).swap, mem_typeClassFinset_iff.mpr fun p ↦ ?_,
        funext fun i ↦ Prod.swap_swap (w i)⟩)
    · have hp := mem_typeClassFinset_iff.mp hw p.swap
      have hcnt : (Finset.univ.filter fun i : Fin n ↦ (w i).swap = p) =
          Finset.univ.filter fun i : Fin n ↦ w i = p.swap := by
        ext i; simp [Prod.ext_iff, and_comm]
      have hpmf : (PUY p).toReal = (PUY_swap p.swap).toReal := by
        rw [PMF.map_apply, tsum_eq_single p]
        · simp
        · intro q hq; simp [show p.swap ≠ q.swap by intro h; exact hq (Prod.swap_injective h).symm]
      rw [hcnt, hpmf]; exact hp
    · have hp := mem_typeClassFinset_iff.mp hw p.swap
      have hcnt : (Finset.univ.filter fun i : Fin n ↦ (w i).swap = p) =
          Finset.univ.filter fun i : Fin n ↦ w i = p.swap := by
        ext i; simp [Prod.ext_iff, and_comm]
      have hpmf : (PUY_swap p).toReal = (PUY p.swap).toReal := by
        rw [PMF.map_apply, tsum_eq_single p.swap]
        · simp
        · intro q hq; simp [show p ≠ q.swap by intro h; exact hq (by subst h; simp)]
      rw [hcnt, hpmf]; exact hp
  have hbal : TU.card * Ku = TY.card * My := by
    have h1 := card_typeClassFinset_eq_mul_cond PUY_swap
      (by rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl])
    have h2 := card_typeClassFinset_eq_mul_cond PUY hy₀
    rw [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl, hswap_card] at h1
    calc
      TU.card * Ku = (typeClassFinset n PUY).card := h1.symm
      _ = TY.card * My := h2
  have hKu_pos : 1 ≤ Ku := by
    have hlow := (card_condTypeClassFinset_bounds hn PUY_swap hPUY_swap
      (by rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl])).1
    have hpos : (0 : ℝ) < (Ku : ℝ) := lt_of_lt_of_le
      (mul_pos (inv_pos.mpr (pow_pos (by positivity) _)) (Real.exp_pos _)) hlow
    exact Nat.pos_of_ne_zero (by exact_mod_cast hpos.ne')
  have hMy_pos : 1 ≤ My := by
    have hlow := (card_condTypeClassFinset_bounds hn PUY hPUY hy₀).1
    have hpos : (0 : ℝ) < (My : ℝ) := lt_of_lt_of_le
      (mul_pos (inv_pos.mpr (pow_pos (by positivity) _)) (Real.exp_pos _)) hlow
    exact Nat.pos_of_ne_zero (by exact_mod_cast hpos.ne')
  have hgreedy : ∀ (k : ℕ) (S : Finset (Fin n → Y)), S.card = k → S ⊆ TY → S.Nonempty →
      ∃ l : List (Fin n → U),
        (∀ u ∈ l, u ∈ TU) ∧
        (∀ y ∈ S, ∃ u ∈ l, y ∈ N u) ∧
        ((l.length : ℝ) ≤ ((TY.card : ℝ) / (Ku : ℝ)) * Real.log (S.card : ℝ) + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk_card hS_sub hS_ne
      have hdouble : ∑ u ∈ TU, (N u ∩ S).card = S.card * My := by
        have hstep1 : ∀ u ∈ TU, (N u ∩ S).card =
            ∑ y ∈ S, if y ∈ N u then 1 else 0 := fun u _ ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        have hstep2 : ∀ y ∈ S, (∑ u ∈ TU, if y ∈ N u then 1 else 0) = My := fun y hy ↦ by
          have hyTY : y ∈ TY := hS_sub hy
          have hfilt : (TU.filter fun u ↦ y ∈ N u) = condTypeClassFinset n PUY y := by
            ext u
            simp only [TU, N, TY, Finset.mem_filter, mem_condTypeClassFinset_iff]
            refine ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ?_⟩
            refine ⟨?_, hyTY, h⟩
            have h1 : (fun i ↦ (u i, y i)) ∈ typeClassFinset n PUY := h
            have h2 : (fun i ↦ (y i, u i)) ∈ typeClassFinset n PUY_swap := by
              rw [mem_typeClassFinset_iff] at h1 ⊢
              intro p
              have hp := h1 p.swap
              have hcnt : (Finset.univ.filter fun i : Fin n ↦ (y i, u i) = p) =
                  Finset.univ.filter fun i : Fin n ↦ (u i, y i) = p.swap := by
                ext i; simp [Prod.ext_iff, and_comm]
              have hpmf : (PUY_swap p).toReal = (PUY p.swap).toReal := by
                rw [PMF.map_apply, tsum_eq_single p.swap]
                · simp
                · intro q hq; simp [show p ≠ q.swap by intro h; exact hq (by subst h; simp)]
              rw [hcnt, hpmf]; exact hp
            have h3 := snd_mem_typeClassFinset_of_mem h2
            rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl] at h3
          rw [← Finset.card_filter, hfilt, hMy_const y hyTY]
        rw [Finset.sum_congr rfl hstep2, Finset.sum_const, smul_eq_mul]
      obtain ⟨u_best, hu_best_mem, hu_best_max⟩ :=
        Finset.exists_max_image TU (fun u ↦ (N u ∩ S).card) hTU_ne
      have hmax_le : ∑ u ∈ TU, (N u ∩ S).card ≤ TU.card * (N u_best ∩ S).card :=
        (Finset.sum_le_sum fun u hu ↦ hu_best_max u hu).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
      have hcov_nat : S.card * Ku ≤ TY.card * (N u_best ∩ S).card := by
        have h1 : S.card * My ≤ TU.card * (N u_best ∩ S).card := by omega
        have h2 : (S.card * My) * Ku ≤ (TU.card * (N u_best ∩ S).card) * Ku :=
          Nat.mul_le_mul_right Ku h1
        have h3 : (S.card * Ku) * My ≤ (TY.card * (N u_best ∩ S).card) * My := by
          calc
            (S.card * Ku) * My = (S.card * My) * Ku := by ring
            _ ≤ (TU.card * (N u_best ∩ S).card) * Ku := h2
            _ = (TU.card * Ku) * (N u_best ∩ S).card := by ring
            _ = (TY.card * My) * (N u_best ∩ S).card := by rw [hbal]
            _ = (TY.card * (N u_best ∩ S).card) * My := by ring
        exact Nat.le_of_mul_le_mul_right h3 hMy_pos
      let c := (N u_best ∩ S).card
      have hc_pos : 1 ≤ c := by
        have hpos : 0 < TY.card * c := Nat.lt_of_lt_of_le
          (Nat.mul_pos hS_ne.card_pos hKu_pos) hcov_nat
        exact Nat.pos_of_mul_pos_left hpos
      have hc_le_S : c ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      let S' := S \ N u_best
      have hS'_card : S'.card = S.card - c :=
        Finset.card_sdiff
      rcases S'.eq_empty_or_nonempty with hemp | hS'_ne
      · refine ⟨[u_best], by simp [hu_best_mem], fun y hy ↦ ⟨u_best, by simp, ?_⟩, ?_⟩
        · by_contra hyN
          have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hy, hyN⟩
          simp [hemp] at hyS'
        · simp only [List.length_singleton, Nat.cast_one, le_add_iff_nonneg_left]
          refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
          exact Real.log_nonneg (by exact_mod_cast hS_ne.card_pos)
      · have hlt_k : S'.card < k := by omega
        obtain ⟨l', hl'_TU, hl'_cov, hl'_len⟩ :=
          ih S'.card hlt_k S' rfl (Finset.sdiff_subset.trans hS_sub) hS'_ne
        refine ⟨u_best :: l', ?_, fun y hy ↦ ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hu_best_mem
          · exact hl'_TU u hu'
        · by_cases hyN : y ∈ N u_best
          · exact ⟨u_best, List.mem_cons_self, hyN⟩
          · obtain ⟨u', hu', hyu'⟩ := hl'_cov y (Finset.mem_sdiff.mpr ⟨hy, hyN⟩)
            exact ⟨u', List.mem_cons_of_mem _ hu', hyu'⟩
        · have hTY_pos : (0 : ℝ) < (TY.card : ℝ) := Nat.cast_pos.mpr hTY_ne.card_pos
          have hKu_rpos : (0 : ℝ) < (Ku : ℝ) := Nat.cast_pos.mpr hKu_pos
          have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
          have hS'_pos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr hS'_ne.card_pos
          have hcov_real : (S.card : ℝ) * (Ku : ℝ) ≤ (TY.card : ℝ) * (c : ℝ) := by
            exact_mod_cast hcov_nat
          have hc_real : (S.card : ℝ) * ((Ku : ℝ) / (TY.card : ℝ)) ≤ (c : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hTY_pos]
            linarith
          have hsub_le : (S'.card : ℝ) ≤ (S.card : ℝ) * Real.exp (-((Ku : ℝ) / (TY.card : ℝ))) := by
            rw [hS'_card, Nat.cast_sub hc_le_S]
            have hexp := Real.add_one_le_exp (-((Ku : ℝ) / (TY.card : ℝ)))
            nlinarith
          have hlog_le : Real.log (S'.card : ℝ) ≤
              Real.log (S.card : ℝ) - (Ku : ℝ) / (TY.card : ℝ) := by
            have h1 := Real.log_le_log hS'_pos hsub_le
            rw [Real.log_mul hS_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
            linarith
          have hmul_log : ((TY.card : ℝ) / (Ku : ℝ)) * Real.log (S'.card : ℝ) ≤
              ((TY.card : ℝ) / (Ku : ℝ)) * Real.log (S.card : ℝ) - 1 := by
            have h1 := mul_le_mul_of_nonneg_left hlog_le
              (div_nonneg hTY_pos.le hKu_rpos.le)
            have hcancel : ((TY.card : ℝ) / (Ku : ℝ)) * ((Ku : ℝ) / (TY.card : ℝ)) = 1 := by
              field_simp
            linarith [show ((TY.card : ℝ) / (Ku : ℝ)) *
                (Real.log (S.card : ℝ) - (Ku : ℝ) / (TY.card : ℝ)) =
              ((TY.card : ℝ) / (Ku : ℝ)) * Real.log (S.card : ℝ) -
                ((TY.card : ℝ) / (Ku : ℝ)) * ((Ku : ℝ) / (TY.card : ℝ)) by ring]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
  obtain ⟨l, hl_TU, hl_cov, hl_len⟩ :=
    hgreedy TY.card TY rfl (Finset.Subset.refl TY) hTY_ne
  have hl_ne : l ≠ [] := by
    rintro rfl
    obtain ⟨u, hu, _⟩ := hl_cov y₀ hy₀
    simp at hu
  let L := l.length
  have hL_pos : 1 ≤ L := List.length_pos_of_ne_nil hl_ne
  refine ⟨L, fun i ↦ l.get i, hL_pos, ?_, fun i ↦ hl_TU _ (List.get_mem l i), fun y hy ↦ ?_⟩
  · have hTY_up := (card_typeClassFinset_bounds PY hn hPY).2
    have hTY_pos : (0 : ℝ) < (TY.card : ℝ) := Nat.cast_pos.mpr hTY_ne.card_pos
    have hlog_TY : Real.log (TY.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : Real.log (TY.card : ℝ) ≤ (n : ℝ) * pmfShannonEntropyReal PY := by
        have h2 := Real.log_le_log hTY_pos hTY_up
        rwa [Real.log_exp] at h2
      have h2 := pmfShannonEntropyReal_le_log_of_isEmpiricalType hn hPY
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hH_nonneg : 0 ≤ pmfShannonEntropyReal PY := pmfShannonEntropyReal_nonneg PY
      nlinarith
    have hKu_low := (card_condTypeClassFinset_bounds hn PUY_swap hPUY_swap
      (by rwa [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl])).1
    have hswap_ent : pmfShannonEntropyReal PUY_swap = pmfShannonEntropyReal PUY := by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      refine ((Equiv.prodComm U Y).sum_comp fun p ↦
        Real.negMulLog (PUY_swap p).toReal).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2
      rw [PMF.map_apply, tsum_eq_single p]
      · simp
      · intro q hq; simp [show p.swap ≠ q.swap by intro h; exact hq (Prod.swap_injective h).symm]
    rw [show PUY_swap.map Prod.snd = PU by rw [PMF.map_comp]; rfl, hswap_ent,
      mul_comm (Fintype.card Y) (Fintype.card U)] at hKu_low
    have hKu_rpos : (0 : ℝ) < (Ku : ℝ) := Nat.cast_pos.mpr hKu_pos
    have hpow_pos : (0 : ℝ) < ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) :=
      pow_pos (by positivity) _
    have hratio : (TY.card : ℝ) / (Ku : ℝ) ≤
        ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
            pmfShannonEntropyReal PUY)) := by
      rw [div_le_iff₀ hKu_rpos]
      have hmul := mul_le_mul_of_nonneg_left hKu_low
        (mul_nonneg hpow_pos.le (Real.exp_pos ((n : ℝ) *
          (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
            pmfShannonEntropyReal PUY))).le)
      have hpow_ne : ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) ≠ 0 := hpow_pos.ne'
      have hlhs : ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
          Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
            pmfShannonEntropyReal PUY)) *
          ((((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY - pmfShannonEntropyReal PU))) =
          Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) := by
        have hexp : Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
              pmfShannonEntropyReal PUY)) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY - pmfShannonEntropyReal PU)) =
            Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) := by
          rw [← Real.exp_add]
          congr 1; ring
        calc
          ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
              Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
                pmfShannonEntropyReal PUY)) *
              ((((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹) *
                Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY - pmfShannonEntropyReal PU)))
            = (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
                (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y))⁻¹)) *
              (Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
                  pmfShannonEntropyReal PUY)) *
                Real.exp ((n : ℝ) * (pmfShannonEntropyReal PUY - pmfShannonEntropyReal PU))) := by
              ring
          _ = 1 * Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) := by
              rw [mul_inv_cancel₀ hpow_ne, hexp]
          _ = Real.exp ((n : ℝ) * pmfShannonEntropyReal PY) := one_mul _
      linarith
    have hmi_nonneg : 0 ≤ pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
        pmfShannonEntropyReal PUY := by
      let _ : MeasurableSpace U := ⊤
      let _ : MeasurableSpace Y := ⊤
      have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
      have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
      have hmi : 0 ≤ (mutualInfo PUY.toMeasure).toReal := ENNReal.toReal_nonneg
      have hfst : PUY.toMeasure.fst = PU.toMeasure := by
        rw [Measure.fst, PUY.toMeasure_map Prod.fst measurable_fst]
      have hsnd : PUY.toMeasure.snd = PY.toMeasure := by
        rw [Measure.snd, PUY.toMeasure_map Prod.snd measurable_snd]
      have htot := toReal_mutualInfo_eq PUY.toMeasure
      rw [hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
        shannonEntropyReal_toMeasure] at htot
      linarith
    have hexp_ge_one : 1 ≤ Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU +
        pmfShannonEntropyReal PY - pmfShannonEntropyReal PUY)) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hmi_nonneg)
    have hn1_ge_two : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpoly : ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
        ((n + 1 : ℝ) ^ 2) + 1 ≤
        (n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y + 4) := by
      have hpow1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y) :=
        one_le_pow₀ (by linarith)
      have hsq1 : (4 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
      have hsq : ((n + 1 : ℝ) ^ 2) + 1 ≤ (n + 1 : ℝ) ^ 4 := by
        have h4 : (n + 1 : ℝ) ^ 4 = ((n + 1 : ℝ) ^ 2) * ((n + 1 : ℝ) ^ 2) := by ring
        nlinarith
      calc
        ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * ((n + 1 : ℝ) ^ 2) + 1
          ≤ ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * ((n + 1 : ℝ) ^ 2) +
              ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * 1 := by linarith
        _ = ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * (((n + 1 : ℝ) ^ 2) + 1) := by
            ring
        _ ≤ ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * ((n + 1 : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y + 4) := by rw [← pow_add]
    have hlog_nonneg : 0 ≤ Real.log (TY.card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hTY_ne.card_pos)
    have hlog_TY' : Real.log (TY.card : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hlog_TY
    calc
      (L : ℝ) ≤ ((TY.card : ℝ) / (Ku : ℝ)) * Real.log (TY.card : ℝ) + 1 := hl_len
      _ ≤ (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
              pmfShannonEntropyReal PUY))) * ((n + 1 : ℝ) ^ 2) + 1 := by
          gcongr
      _ = (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * ((n + 1 : ℝ) ^ 2)) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
              pmfShannonEntropyReal PUY)) + 1 := by ring
      _ ≤ (((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y)) * ((n + 1 : ℝ) ^ 2) + 1) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
              pmfShannonEntropyReal PUY)) := by linarith
      _ ≤ ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y + 4)) *
            Real.exp ((n : ℝ) * (pmfShannonEntropyReal PU + pmfShannonEntropyReal PY -
              pmfShannonEntropyReal PUY)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) *
            (pmfShannonEntropyReal (PUY.map Prod.fst) +
              pmfShannonEntropyReal (PUY.map Prod.snd) -
              pmfShannonEntropyReal PUY) +
            ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log (n + 1)) := by
          rw [Real.exp_add,
            show ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log (n + 1) =
              Real.log ((n + 1 : ℝ) ^ (Fintype.card U * Fintype.card Y + 4)) by rw [Real.log_pow],
            Real.exp_log (by positivity), mul_comm]
  · obtain ⟨u, hu_mem, hyN⟩ := hl_cov y hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu_mem
    exact ⟨i, (Finset.mem_filter.mp hyN).2⟩

end ConditionalTypesAndCovering

end InformationTheory
