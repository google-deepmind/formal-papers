module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Spectrum Limits in Probability and Spectral Inf-Mutual Information

Foundational information-spectrum primitives (Han 2003): limit inferior and limit superior in
probability (`ProbabilityTheory.probLiminf`, `ProbabilityTheory.probLimsup`) along sequences of
probability spaces, monotonicity, convergence-in-probability and almost-sure collapse to
constants, normalized multi-letter channel information density
(`InformationTheory.generalInfoDensity`), spectral inf-mutual information rate
(`InformationTheory.spectralInfMutualInfo`), non-asymptotic threshold change-of-measure bounds,
nonnegativity, and finite-alphabet cardinality upper bounds.

## Main declarations

- `ProbabilityTheory.probLiminf`, `ProbabilityTheory.probLimsup`: limit inferior and limit
  superior in probability for sequences of real-valued random variables.
- `ProbabilityTheory.probLiminf_eq_of_tendsto_prob`,
  `ProbabilityTheory.probLiminf_const_space_eq_of_ae_tendsto`,
  `ProbabilityTheory.probLimsup_eq_of_tendsto_prob`,
  `ProbabilityTheory.probLiminf_le_probLimsup`: convergence-to-constant and ordering properties.
- `InformationTheory.generalInfoDensity`, `InformationTheory.spectralInfMutualInfo`:
  normalized natural-logarithm information density and spectral inf-mutual information rate for
  general multi-letter discrete channels.
- `InformationTheory.prob_generalInfoDensity_lt_neg_le`,
  `InformationTheory.prob_generalInfoDensity_ge_log_card_left_add_le`,
  `InformationTheory.prob_generalInfoDensity_ge_log_card_right_add_le`,
  `InformationTheory.spectralInfMutualInfo_nonneg`,
  `InformationTheory.spectralInfMutualInfo_le_log_card_left`,
  `InformationTheory.spectralInfMutualInfo_le_log_card_right`: Feinstein/Verdú–Han threshold
  bounds, nonnegativity, and alphabet cardinality upper bounds.

## References

* Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, Baoming Bai, *An information spectrum approach
  to the capacity region of GIFC*, arXiv:1310.1536 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace ProbabilityTheory

section ProbLiminfLimsup

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The limit inferior in probability $p\text{-}\liminf_{n \to \infty} Z_n$ of a sequence of
real-valued random variables $Z_n : \Omega_n \to \mathbb{R}$ with respect to measures $\mu_n$,
defined as $\sup\{\beta \in \mathbb{R} \mid \lim_{n \to \infty} \mu_n(\{Z_n < \beta\}) = 0\}$. -/
def probLiminf (μ : ∀ n : ℕ, Measure (Ω n)) (Z : ∀ n : ℕ, Ω n → ℝ) : ℝ :=
  sSup {β : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0)}

/-- Definitional unfolding of `ProbabilityTheory.probLiminf`. -/
lemma probLiminf_def (μ : ∀ n : ℕ, Measure (Ω n)) (Z : ∀ n : ℕ, Ω n → ℝ) :
    probLiminf μ Z =
      sSup {β : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0)} := by rfl

/-- The limit superior in probability $p\text{-}\limsup_{n \to \infty} Z_n$ of a sequence of
real-valued random variables $Z_n : \Omega_n \to \mathbb{R}$ with respect to measures $\mu_n$,
defined as $\inf\{\alpha \in \mathbb{R} \mid \lim_{n \to \infty} \mu_n(\{Z_n > \alpha\}) = 0\}$. -/
def probLimsup (μ : ∀ n : ℕ, Measure (Ω n)) (Z : ∀ n : ℕ, Ω n → ℝ) : ℝ :=
  sInf {α : ℝ | Tendsto (fun n ↦ (μ n).real {ω | α < Z n ω}) atTop (𝓝 0)}

/-- Definitional unfolding of `ProbabilityTheory.probLimsup`. -/
lemma probLimsup_def (μ : ∀ n : ℕ, Measure (Ω n)) (Z : ∀ n : ℕ, Ω n → ℝ) :
    probLimsup μ Z =
      sInf {α : ℝ | Tendsto (fun n ↦ (μ n).real {ω | α < Z n ω}) atTop (𝓝 0)} := by rfl

private lemma tendsto_prob_lt_anti {μ : ∀ n : ℕ, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {Z : ∀ n : ℕ, Ω n → ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (ht : Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β₂}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β₁}) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω hβ) ht

/-- If `β < probLiminf μ Z` and the lower-tail set `{b | Tendsto ... 0}` is nonempty, then
`(μ n).real {ω | Z n ω < β} → 0` as `n → ∞`. -/
theorem tendsto_lt_of_lt_probLiminf {μ : ∀ n : ℕ, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {Z : ∀ n : ℕ, Ω n → ℝ}
    (hNe : {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)}.Nonempty)
    {β : ℝ} (hβ : β < probLiminf μ Z) :
    Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0) := by
  obtain ⟨b, hb, hβb⟩ := exists_lt_of_lt_csSup hNe hβ
  exact tendsto_prob_lt_anti hβb.le hb

/-- If `β < probLiminf μ Z` and the lower-tail set `{b | Tendsto ... 0}` is nonempty, then
`(μ n).real {ω | Z n ω ≤ β} → 0` as `n → ∞`. -/
theorem tendsto_le_of_lt_probLiminf {μ : ∀ n : ℕ, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {Z : ∀ n : ℕ, Ω n → ℝ}
    (hNe : {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)}.Nonempty)
    {β : ℝ} (hβ : β < probLiminf μ Z) :
    Tendsto (fun n ↦ (μ n).real {ω | Z n ω ≤ β}) atTop (𝓝 0) := by
  let β' : ℝ := (β + probLiminf μ Z) / 2
  have hβ₁ : β < β' := by dsimp [β']; linarith
  have hβ₂ : β' < probLiminf μ Z := by dsimp [β']; linarith
  have hlt := tendsto_lt_of_lt_probLiminf hNe hβ₂
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hω hβ₁) hlt

/-- If `(μ n).real {ω | Z n ω < β} → 0` and the lower-tail set is bounded above, then
`β ≤ probLiminf μ Z`. -/
theorem le_probLiminf_of_tendsto {μ : ∀ n : ℕ, Measure (Ω n)} {Z : ∀ n : ℕ, Ω n → ℝ}
    (hBdd : BddAbove {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)})
    {β : ℝ} (hβ : Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0)) :
    β ≤ probLiminf μ Z :=
  le_csSup hBdd hβ

/-- If `(μ n).real {ω | Z n ω ≤ β} → 0` and the lower-tail set is bounded above, then
`β ≤ probLiminf μ Z`. -/
theorem le_probLiminf_of_tendsto_le {μ : ∀ n : ℕ, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {Z : ∀ n : ℕ, Ω n → ℝ}
    (hBdd : BddAbove {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)})
    {β : ℝ} (hβ : Tendsto (fun n ↦ (μ n).real {ω | Z n ω ≤ β}) atTop (𝓝 0)) :
    β ≤ probLiminf μ Z := by
  refine le_probLiminf_of_tendsto hBdd ?_
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono (s₁ := {ω | Z n ω < β}) (s₂ := {ω | Z n ω ≤ β})
      (fun _ hω ↦ le_of_lt (mem_ofPred_eq.mp hω)) (measure_ne_top (μ n) _)) hβ

/-- If `(μ n).real {ω | Z n ω < β}` does not tend to `0` and the lower-tail set is nonempty,
then `probLiminf μ Z ≤ β`. -/
theorem probLiminf_le_of_not_tendsto {μ : ∀ n : ℕ, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {Z : ∀ n : ℕ, Ω n → ℝ}
    (hNe : {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)}.Nonempty)
    {β : ℝ} (hnot : ¬ Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0)) :
    probLiminf μ Z ≤ β := by
  refine csSup_le hNe fun b hb ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hnot (tendsto_prob_lt_anti hlt.le hb)

/-- Ordering between `probLiminf` and `probLimsup` when both threshold sets are nonempty. -/
theorem probLiminf_le_probLimsup {μ : ∀ n : ℕ, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n : ℕ, Ω n → ℝ}
    (hNeL : {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)}.Nonempty)
    (hNeU : {a : ℝ | Tendsto (fun n ↦ (μ n).real {ω | a < Z n ω}) atTop (𝓝 0)}.Nonempty) :
    probLiminf μ Z ≤ probLimsup μ Z := by
  refine csSup_le hNeL fun b hb ↦ le_csInf hNeU fun a ha ↦ ?_
  by_contra hab
  push Not at hab
  have hsum_ge : ∀ n : ℕ,
      1 ≤ (μ n).real {ω | Z n ω < b} + (μ n).real {ω | a < Z n ω} := fun n ↦ by
    have huniv : (Set.univ : Set (Ω n)) = {ω | Z n ω < b} ∪ {ω | a < Z n ω} := by
      ext ω
      simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      rcases lt_or_ge (Z n ω) b with h | h
      · exact Or.inl h
      · exact Or.inr (hab.trans_le h)
    calc (1 : ℝ) = (μ n).real Set.univ := probReal_univ.symm
      _ = (μ n).real ({ω | Z n ω < b} ∪ {ω | a < Z n ω}) := by rw [huniv]
      _ ≤ (μ n).real {ω | Z n ω < b} + (μ n).real {ω | a < Z n ω} := measureReal_union_le _ _
  have ht := hb.add ha
  rw [add_zero] at ht
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hsum_ge
  norm_num at h10

/-- If `Z n` converges in probability to a constant `L` (in the two-sided tail sense), then
`probLiminf μ Z = L`. -/
theorem probLiminf_eq_of_tendsto_prob {μ : ∀ n : ℕ, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n : ℕ, Ω n → ℝ} {L : ℝ}
    (hlow : ∀ β < L, Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0))
    (hhigh : ∀ α, L < α → Tendsto (fun n ↦ (μ n).real {ω | α < Z n ω}) atTop (𝓝 0)) :
    probLiminf μ Z = L := by
  have hNe : {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)}.Nonempty :=
    ⟨L - 1, hlow (L - 1) (by linarith)⟩
  have hnot : ∀ b, L < b → ¬ Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0) := by
    intro b hLb htb
    let m : ℝ := (L + b) / 2
    have hm1 : L < m := by dsimp [m]; linarith
    have hm2 : m < b := by dsimp [m]; linarith
    have hta : Tendsto (fun n ↦ (μ n).real {ω | m < Z n ω}) atTop (𝓝 0) := hhigh m hm1
    have hsum : ∀ n : ℕ,
        1 ≤ (μ n).real {ω | Z n ω < b} + (μ n).real {ω | m < Z n ω} := fun n ↦ by
      have huniv : (Set.univ : Set (Ω n)) = {ω | Z n ω < b} ∪ {ω | m < Z n ω} := by
        ext ω
        simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
        rcases lt_or_ge (Z n ω) b with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le hm2 h)
      calc (1 : ℝ) = (μ n).real Set.univ := probReal_univ.symm
        _ = (μ n).real ({ω | Z n ω < b} ∪ {ω | m < Z n ω}) := by rw [huniv]
        _ ≤ (μ n).real {ω | Z n ω < b} + (μ n).real {ω | m < Z n ω} :=
          measureReal_union_le _ _
    have h10 : (1 : ℝ) ≤ 0 := by
      have ht := htb.add hta
      rw [add_zero] at ht
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hsum
    norm_num at h10
  have hBdd : BddAbove {b : ℝ | Tendsto (fun n ↦ (μ n).real {ω | Z n ω < b}) atTop (𝓝 0)} :=
    ⟨L, fun b hb ↦ by
      by_contra hLb
      push Not at hLb
      exact hnot b hLb hb⟩
  refine le_antisymm (csSup_le hNe fun b hb ↦ by
    by_contra hLb; push Not at hLb; exact hnot b hLb hb) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 : L - ε ≤ probLiminf μ Z :=
    le_probLiminf_of_tendsto hBdd (hlow (L - ε) (by linarith))
  linarith

/-- If `Z n` converges in probability to a constant `L` (in the two-sided tail sense), then
`probLimsup μ Z = L`. -/
theorem probLimsup_eq_of_tendsto_prob {μ : ∀ n : ℕ, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n : ℕ, Ω n → ℝ} {L : ℝ}
    (hlow : ∀ β < L, Tendsto (fun n ↦ (μ n).real {ω | Z n ω < β}) atTop (𝓝 0))
    (hhigh : ∀ α, L < α → Tendsto (fun n ↦ (μ n).real {ω | α < Z n ω}) atTop (𝓝 0)) :
    probLimsup μ Z = L := by
  have hNe : {a : ℝ | Tendsto (fun n ↦ (μ n).real {ω | a < Z n ω}) atTop (𝓝 0)}.Nonempty :=
    ⟨L + 1, hhigh (L + 1) (by linarith)⟩
  have hnot : ∀ a < L, ¬ Tendsto (fun n ↦ (μ n).real {ω | a < Z n ω}) atTop (𝓝 0) := by
    intro a haL hta
    let m : ℝ := (a + L) / 2
    have hm1 : a < m := by dsimp [m]; linarith
    have hm2 : m < L := by dsimp [m]; linarith
    have htb : Tendsto (fun n ↦ (μ n).real {ω | Z n ω < m}) atTop (𝓝 0) := hlow m hm2
    have hsum : ∀ n : ℕ,
        1 ≤ (μ n).real {ω | Z n ω < m} + (μ n).real {ω | a < Z n ω} := fun n ↦ by
      have huniv : (Set.univ : Set (Ω n)) = {ω | Z n ω < m} ∪ {ω | a < Z n ω} := by
        ext ω
        simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
        rcases lt_or_ge (Z n ω) m with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le hm1 h)
      calc (1 : ℝ) = (μ n).real Set.univ := probReal_univ.symm
        _ = (μ n).real ({ω | Z n ω < m} ∪ {ω | a < Z n ω}) := by rw [huniv]
        _ ≤ (μ n).real {ω | Z n ω < m} + (μ n).real {ω | a < Z n ω} :=
          measureReal_union_le _ _
    have h10 : (1 : ℝ) ≤ 0 := by
      have ht := htb.add hta
      rw [add_zero] at ht
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hsum
    norm_num at h10
  have hBdd : BddBelow {a : ℝ | Tendsto (fun n ↦ (μ n).real {ω | a < Z n ω}) atTop (𝓝 0)} :=
    ⟨L, fun a ha ↦ by
      by_contra haL
      push Not at haL
      exact hnot a haL ha⟩
  refine le_antisymm ?_ (le_csInf hNe fun a ha ↦ by
    by_contra haL; push Not at haL; exact hnot a haL ha)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 : probLimsup μ Z ≤ L + ε := csInf_le hBdd (hhigh (L + ε) (by linarith))
  linarith

private lemma tendsto_prob_tails_of_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] (Z : ℕ → Ω₀ → ℝ) (hZm : ∀ n, AEMeasurable (Z n) μ₀) {L : ℝ}
    (hae : ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ Z n ω) atTop (𝓝 L)) :
    (∀ β < L, Tendsto (fun n ↦ μ₀.real {ω | Z n ω < β}) atTop (𝓝 0)) ∧
    (∀ α, L < α → Tendsto (fun n ↦ μ₀.real {ω | α < Z n ω}) atTop (𝓝 0)) := by
  have hprob : TendstoInMeasure μ₀ Z atTop (fun _ ↦ L) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hZm n).aestronglyMeasurable) hae
  refine ⟨fun β hβ ↦ ?_, fun α hα ↦ ?_⟩
  · have ht := hprob (ENNReal.ofReal (L - β)) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ))
    have hsub : ∀ n : ℕ, μ₀.real {ω | Z n ω < β} ≤
        (μ₀ {ω | ENNReal.ofReal (L - β) ≤ edist (Z n ω) L}).toReal := fun n ↦ by
      rw [measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono fun ω hω ↦ ?_)
      rw [mem_ofPred_eq, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith [mem_ofPred_eq.mp hω])
    have ht_real : Tendsto
        (fun n ↦ (μ₀ {ω | ENNReal.ofReal (L - β) ≤ edist (Z n ω) L}).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      rw [ENNReal.toReal_zero] at hc
      exact hc
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hsub ht_real
  · have ht := hprob (ENNReal.ofReal (α - L)) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα))
    have hsub : ∀ n : ℕ, μ₀.real {ω | α < Z n ω} ≤
        (μ₀ {ω | ENNReal.ofReal (α - L) ≤ edist (Z n ω) L}).toReal := fun n ↦ by
      rw [measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono fun ω hω ↦ ?_)
      rw [mem_ofPred_eq, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq]
      exact (le_abs_self _).trans' (by linarith [mem_ofPred_eq.mp hω])
    have ht_real : Tendsto
        (fun n ↦ (μ₀ {ω | ENNReal.ofReal (α - L) ≤ edist (Z n ω) L}).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      rw [ENNReal.toReal_zero] at hc
      exact hc
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hsub ht_real

/-- On a fixed probability space `(Ω₀, μ₀)`, if `Z n → L` `μ₀`-almost surely, then
`probLiminf (fun _ ↦ μ₀) Z = L`. -/
theorem probLiminf_const_space_eq_of_ae_tendsto {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (Z : ℕ → Ω₀ → ℝ)
    (hZm : ∀ n, AEMeasurable (Z n) μ₀) {L : ℝ}
    (hae : ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ Z n ω) atTop (𝓝 L)) :
    probLiminf (fun _ ↦ μ₀) Z = L := by
  have ht := tendsto_prob_tails_of_ae μ₀ Z hZm hae
  exact probLiminf_eq_of_tendsto_prob ht.1 ht.2

/-- On a fixed probability space `(Ω₀, μ₀)`, if `Z n → L` `μ₀`-almost surely, then
`probLimsup (fun _ ↦ μ₀) Z = L`. -/
theorem probLimsup_const_space_eq_of_ae_tendsto {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (Z : ℕ → Ω₀ → ℝ)
    (hZm : ∀ n, AEMeasurable (Z n) μ₀) {L : ℝ}
    (hae : ∀ᵐ ω ∂μ₀, Tendsto (fun n ↦ Z n ω) atTop (𝓝 L)) :
    probLimsup (fun _ ↦ μ₀) Z = L := by
  have ht := tendsto_prob_tails_of_ae μ₀ Z hZm hae
  exact probLimsup_eq_of_tendsto_prob ht.1 ht.2

/-- Constant sequences converge in probability to the constant value, so
`probLiminf μ (fun _ _ ↦ c) = c`. -/
@[simp] theorem probLiminf_const (μ : ∀ n : ℕ, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (c : ℝ) : probLiminf μ (fun _ _ ↦ c) = c := by
  refine probLiminf_eq_of_tendsto_prob (fun β hβ ↦ ?_) (fun α hα ↦ ?_)
  · have hemp : ∀ n, {ω : Ω n | c < β} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hβ.not_gt h
    simp [hemp]
  · have hemp : ∀ n, {ω : Ω n | α < c} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hα.not_gt h
    simp [hemp]

/-- Constant sequences converge in probability to the constant value, so
`probLimsup μ (fun _ _ ↦ c) = c`. -/
@[simp] theorem probLimsup_const (μ : ∀ n : ℕ, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (c : ℝ) : probLimsup μ (fun _ _ ↦ c) = c := by
  refine probLimsup_eq_of_tendsto_prob (fun β hβ ↦ ?_) (fun α hα ↦ ?_)
  · have hemp : ∀ n, {ω : Ω n | c < β} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hβ.not_gt h
    simp [hemp]
  · have hemp : ∀ n, {ω : Ω n | α < c} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hα.not_gt h
    simp [hemp]

end ProbLiminfLimsup

end ProbabilityTheory

namespace InformationTheory

section SpectralInfMutualInfo

variable {X Y : Type*}

/-- Normalized natural-logarithm information density
$\frac{1}{n} \log \frac{W_n(y \mid x)}{(p_n W_n)(y)}$ for a general sequence of block channels
`W : ∀ n, DiscreteChannel (Fin n → X) (Fin n → Y)` and input distributions `p`. -/
def generalInfoDensity (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) : ℝ :=
  (1 / (n : ℝ)) * Real.log ((W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal)

/-- Definitional unfolding of `InformationTheory.generalInfoDensity`. -/
lemma generalInfoDensity_def (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    generalInfoDensity W p n z =
      (1 / (n : ℝ)) *
        Real.log ((W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal) := by rfl

/-- At block length `0`, `generalInfoDensity` vanishes identically. -/
@[simp] theorem generalInfoDensity_zero (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) (z : (Fin 0 → X) × (Fin 0 → Y)) :
    generalInfoDensity W p 0 z = 0 := by
  simp [generalInfoDensity_def]

/-- When the input alphabet `X` has at most one element, `generalInfoDensity` vanishes. -/
@[simp] theorem generalInfoDensity_eq_zero_of_subsingleton_left [Subsingleton X]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    generalInfoDensity W p n z = 0 := by
  obtain ⟨x₀, _⟩ := (p n).support_nonempty
  have hp : p n = PMF.pure x₀ := by
    ext x
    rw [Subsingleton.elim x x₀, PMF.pure_apply_self]
    have h1 := (p n).tsum_coe
    rwa [tsum_eq_single x₀ fun x' hx' ↦ absurd (Subsingleton.elim x' x₀) hx'] at h1
  rw [generalInfoDensity_def, hp, channelOutputPMF_pure, Subsingleton.elim z.1 x₀]
  by_cases hw : (W n x₀ z.2).toReal = 0 <;> simp [hw]

/-- When the output alphabet `Y` has at most one element, `generalInfoDensity` vanishes. -/
@[simp] theorem generalInfoDensity_eq_zero_of_subsingleton_right [Subsingleton Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    generalInfoDensity W p n z = 0 := by
  obtain ⟨y₀, _⟩ := (W n z.1).support_nonempty
  have hq_pure : ∀ q : PMF (Fin n → Y), q = PMF.pure y₀ := fun q ↦ by
    ext y
    rw [Subsingleton.elim y y₀, PMF.pure_apply_self]
    have h1 := q.tsum_coe
    rwa [tsum_eq_single y₀ fun y' hy' ↦ absurd (Subsingleton.elim y' y₀) hy'] at h1
  rw [generalInfoDensity_def, hq_pure (W n z.1), hq_pure (channelOutputPMF (p n) (W n)),
    Subsingleton.elim z.2 y₀, PMF.pure_apply_self, ENNReal.toReal_one, div_one, Real.log_one,
    mul_zero]

/-- Spectral inf-mutual information rate
$\underline{I}(\mathbf{X}; \mathbf{Y}) = p\text{-}\liminf_{n \to \infty}
\frac{1}{n} \log \frac{W_n(Y_n \mid X_n)}{(p_n W_n)(Y_n)}$ (in nats per channel use). -/
def spectralInfMutualInfo (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) : ℝ :=
  let _ : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
  ProbabilityTheory.probLiminf (fun n ↦ (channelJointPMF (p n) (W n)).toMeasure)
    (generalInfoDensity W p)

/-- Definitional unfolding of `InformationTheory.spectralInfMutualInfo`. -/
lemma spectralInfMutualInfo_def (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p =
      let _ : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
      ProbabilityTheory.probLiminf (fun n ↦ (channelJointPMF (p n) (W n)).toMeasure)
        (generalInfoDensity W p) := by rfl

/-- When the input alphabet `X` has at most one element, `spectralInfMutualInfo W p = 0`. -/
@[simp] theorem spectralInfMutualInfo_eq_zero_of_subsingleton_left [Subsingleton X]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p = 0 := by
  let m : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
  rw [spectralInfMutualInfo_def]
  change @ProbabilityTheory.probLiminf _ m _ (generalInfoDensity W p) = 0
  have hgen : generalInfoDensity W p = fun _ _ ↦ 0 := by
    funext n z; exact generalInfoDensity_eq_zero_of_subsingleton_left W p n z
  rw [hgen]
  exact @ProbabilityTheory.probLiminf_const _ m _
    (fun n ↦ @PMF.toMeasure.isProbabilityMeasure _ (m n) _) 0

/-- When the output alphabet `Y` has at most one element, `spectralInfMutualInfo W p = 0`. -/
@[simp] theorem spectralInfMutualInfo_eq_zero_of_subsingleton_right [Subsingleton Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p = 0 := by
  let m : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
  rw [spectralInfMutualInfo_def]
  change @ProbabilityTheory.probLiminf _ m _ (generalInfoDensity W p) = 0
  have hgen : generalInfoDensity W p = fun _ _ ↦ 0 := by
    funext n z; exact generalInfoDensity_eq_zero_of_subsingleton_right W p n z
  rw [hgen]
  exact @ProbabilityTheory.probLiminf_const _ m _
    (fun n ↦ @PMF.toMeasure.isProbabilityMeasure _ (m n) _) 0

/-- Universal change-of-measure inequality for any discrete channel `W : DiscreteChannel A B` and
input law `p : PMF A`: on `{z | exp t * (pW)(z.2) < W(z.1)(z.2)}`, the product measure mass
`p(z.1) * (pW)(z.2)` sums to at most `exp (-t)`. -/
theorem changeOfMeasure_threshold_le {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF A) (W : DiscreteChannel A B) (t : ℝ) :
    (∑ z : A × B,
      if Real.exp t * (channelOutputPMF p W z.2).toReal < (W z.1 z.2).toReal
      then (p z.1).toReal * (channelOutputPMF p W z.2).toReal else 0) ≤ Real.exp (-t) := by
  classical
  calc
    (∑ z : A × B,
        if Real.exp t * (channelOutputPMF p W z.2).toReal < (W z.1 z.2).toReal
        then (p z.1).toReal * (channelOutputPMF p W z.2).toReal else 0)
        ≤ ∑ z : A × B, Real.exp (-t) * (channelJointPMF p W z).toReal := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          split_ifs with hz
          · have hexp : 0 < Real.exp t := Real.exp_pos t
            have hq :
                (channelOutputPMF p W z.2).toReal ≤ Real.exp (-t) * (W z.1 z.2).toReal := by
              rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' hexp]
              exact hz.le
            rw [channelJointPMF_apply_prod, ENNReal.toReal_mul]
            calc (p z.1).toReal * (channelOutputPMF p W z.2).toReal
                ≤ (p z.1).toReal * (Real.exp (-t) * (W z.1 z.2).toReal) :=
                  mul_le_mul_of_nonneg_left hq ENNReal.toReal_nonneg
              _ = Real.exp (-t) * ((p z.1).toReal * (W z.1 z.2).toReal) := by ring
          · exact mul_nonneg (Real.exp_pos (-t)).le ENNReal.toReal_nonneg
    _ = Real.exp (-t) * ∑ z : A × B, (channelJointPMF p W z).toReal := by rw [← Finset.mul_sum]
    _ = Real.exp (-t) := by rw [(channelJointPMF p W).sum_toReal_eq_one, mul_one]

/-- Non-asymptotic lower-tail exponential bound for `generalInfoDensity`: for `n ≥ 1` and
`δ : ℝ`, the joint probability that `generalInfoDensity W p n z < -δ` is at most
`Real.exp (-n * δ)`. -/
theorem prob_generalInfoDensity_lt_neg_le [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} :
    (∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < -δ
      then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
        Real.exp (-(n : ℝ) * δ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ z : (Fin n → X) × (Fin n → Y),
      (if generalInfoDensity W p n z < -δ
        then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
      Real.exp (-(n : ℝ) * δ) *
        ((p n z.1).toReal * (channelOutputPMF (p n) (W n) z.2).toReal) := by
    intro z
    split_ifs with hz
    · rw [channelJointPMF_apply_prod, ENNReal.toReal_mul]
      by_cases hq0 : (channelOutputPMF (p n) (W n) z.2).toReal = 0
      · have hw0 : (p n z.1).toReal * (W n z.1 z.2).toReal = 0 := by
          have hle : (p n z.1).toReal * (W n z.1 z.2).toReal ≤
              (channelOutputPMF (p n) (W n) z.2).toReal := by
            rw [toReal_channelOutputPMF_apply]
            exact Finset.single_le_sum
              (f := fun x ↦ (p n x).toReal * (W n x z.2).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ _)
          exact le_antisymm (hle.trans_eq hq0)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        rw [hw0, hq0]
        simp
      · have hq_pos : 0 < (channelOutputPMF (p n) (W n) z.2).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
        by_cases hw0 : (W n z.1 z.2).toReal = 0
        · rw [hw0, mul_zero]
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        · have hw_pos : 0 < (W n z.1 z.2).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw0)
          have hlog :
              Real.log ((W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal) <
                -(n : ℝ) * δ := by
            rw [generalInfoDensity_def, one_div, inv_mul_lt_iff₀ hn_pos] at hz
            linarith
          have hdiv :
              (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal <
                Real.exp (-(n : ℝ) * δ) :=
            (Real.log_lt_iff_lt_exp (div_pos hw_pos hq_pos)).mp hlog
          have hle : (W n z.1 z.2).toReal ≤
              Real.exp (-(n : ℝ) * δ) * (channelOutputPMF (p n) (W n) z.2).toReal :=
            ((div_lt_iff₀ hq_pos).mp hdiv).le
          calc (p n z.1).toReal * (W n z.1 z.2).toReal
              ≤ (p n z.1).toReal * (Real.exp (-(n : ℝ) * δ) *
                  (channelOutputPMF (p n) (W n) z.2).toReal) :=
                mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
            _ = Real.exp (-(n : ℝ) * δ) *
                  ((p n z.1).toReal * (channelOutputPMF (p n) (W n) z.2).toReal) := by ring
    · exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  calc
    (∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < -δ
        then (channelJointPMF (p n) (W n) z).toReal else 0)
        ≤ ∑ z : (Fin n → X) × (Fin n → Y),
            Real.exp (-(n : ℝ) * δ) *
              ((p n z.1).toReal * (channelOutputPMF (p n) (W n) z.2).toReal) :=
          Finset.sum_le_sum fun z _ ↦ hterm z
    _ = Real.exp (-(n : ℝ) * δ) *
          ∑ z : (Fin n → X) × (Fin n → Y),
            (p n z.1).toReal * (channelOutputPMF (p n) (W n) z.2).toReal := by
          rw [← Finset.mul_sum]
    _ = Real.exp (-(n : ℝ) * δ) := by
          rw [Fintype.sum_prod_type]
          have hsum : (∑ x : Fin n → X, ∑ y : Fin n → Y,
              (p n x).toReal * (channelOutputPMF (p n) (W n) y).toReal) = 1 := by
            simp_rw [← Finset.mul_sum, (channelOutputPMF (p n) (W n)).sum_toReal_eq_one,
              mul_one, (p n).sum_toReal_eq_one]
          rw [hsum, mul_one]

/-- Non-asymptotic upper-tail exponential bound in terms of the input alphabet cardinality:
for `n ≥ 1` and `δ > 0`, the joint probability that
`Real.log |X| + δ ≤ generalInfoDensity W p n z` is at most `Real.exp (-n * δ)`. -/
theorem prob_generalInfoDensity_ge_log_card_left_add_le [Fintype X] [Nonempty X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
      then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
        Real.exp (-(n : ℝ) * δ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pos : 0 < (n : ℝ) * (Real.log (Fintype.card X) + δ) := by
    have h0 : 0 ≤ Real.log (Fintype.card X) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    positivity
  have hterm : ∀ z : (Fin n → X) × (Fin n → Y),
      (if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
      Real.exp (-(n : ℝ) * (Real.log (Fintype.card X) + δ)) * (W n z.1 z.2).toReal := by
    intro z
    split_ifs with hz
    · rw [channelJointPMF_apply_prod, ENNReal.toReal_mul]
      by_cases hp0 : (p n z.1).toReal = 0
      · rw [hp0, zero_mul]
        exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      · have hlog_le : (n : ℝ) * (Real.log (Fintype.card X) + δ) ≤
            Real.log ((W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal) := by
          rw [generalInfoDensity_def, one_div, le_inv_mul_iff₀ hn_pos] at hz
          linarith
        have hlog_pos' : 0 < Real.log ((W n z.1 z.2).toReal /
            (channelOutputPMF (p n) (W n) z.2).toReal) := hlog_pos.trans_le hlog_le
        have hdiv_gt_one :
            1 < (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal := by
          by_contra hle
          push Not at hle
          have hlog_nonpos : Real.log ((W n z.1 z.2).toReal /
              (channelOutputPMF (p n) (W n) z.2).toReal) ≤ 0 := by
            rcases le_or_gt ((W n z.1 z.2).toReal /
                (channelOutputPMF (p n) (W n) z.2).toReal) 0 with h0 | h0
            · have hq0 :
                  (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal = 0 :=
                le_antisymm h0 (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              rw [hq0, Real.log_zero]
            · exact Real.log_nonpos h0.le hle
          linarith
        have hw_pos : 0 < (W n z.1 z.2).toReal := by
          by_contra hw0
          have hwz : (W n z.1 z.2).toReal = 0 :=
            le_antisymm (not_lt.mp hw0) ENNReal.toReal_nonneg
          rw [hwz, zero_div] at hdiv_gt_one
          norm_num at hdiv_gt_one
        have hq_pos : 0 < (channelOutputPMF (p n) (W n) z.2).toReal := by
          by_contra hq0
          have hqz : (channelOutputPMF (p n) (W n) z.2).toReal = 0 :=
            le_antisymm (not_lt.mp hq0) ENNReal.toReal_nonneg
          rw [hqz, div_zero] at hdiv_gt_one
          norm_num at hdiv_gt_one
        have hexp_le : Real.exp ((n : ℝ) * (Real.log (Fintype.card X) + δ)) ≤
            (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal :=
          (Real.le_log_iff_exp_le (div_pos hw_pos hq_pos)).mp hlog_le
        have hpx_le_q : (p n z.1).toReal * (W n z.1 z.2).toReal ≤
            (channelOutputPMF (p n) (W n) z.2).toReal := by
          rw [toReal_channelOutputPMF_apply]
          exact Finset.single_le_sum
            (f := fun x ↦ (p n x).toReal * (W n x z.2).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ _)
        have hq_div_le : (p n z.1).toReal ≤
            (channelOutputPMF (p n) (W n) z.2).toReal / (W n z.1 z.2).toReal :=
          (le_div_iff₀ hw_pos).mpr hpx_le_q
        have hinv_le : (channelOutputPMF (p n) (W n) z.2).toReal / (W n z.1 z.2).toReal ≤
            Real.exp (-(n : ℝ) * (Real.log (Fintype.card X) + δ)) := by
          rw [show -(n : ℝ) * (Real.log (Fintype.card X) + δ) =
              -((n : ℝ) * (Real.log (Fintype.card X) + δ)) by ring, Real.exp_neg,
            ← inv_div ((W n z.1 z.2).toReal) ((channelOutputPMF (p n) (W n) z.2).toReal)]
          exact inv_anti₀ (Real.exp_pos _) hexp_le
        exact mul_le_mul_of_nonneg_right (hq_div_le.trans hinv_le) hw_pos.le
    · exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  calc
    (∑ z : (Fin n → X) × (Fin n → Y),
        if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0)
        ≤ ∑ z : (Fin n → X) × (Fin n → Y),
            Real.exp (-(n : ℝ) * (Real.log (Fintype.card X) + δ)) * (W n z.1 z.2).toReal :=
          Finset.sum_le_sum fun z _ ↦ hterm z
    _ = Real.exp (-(n : ℝ) * (Real.log (Fintype.card X) + δ)) *
          ∑ x : Fin n → X, ∑ y : Fin n → Y, (W n x y).toReal := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ = Real.exp (-(n : ℝ) * (Real.log (Fintype.card X) + δ)) *
          ((Fintype.card X : ℝ) ^ n) := by
          simp_rw [(W n _).sum_toReal_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    _ = Real.exp (-(n : ℝ) * δ) := by
          rw [show -(n : ℝ) * (Real.log (Fintype.card X) + δ) =
              -((n : ℝ) * Real.log (Fintype.card X)) + -(n : ℝ) * δ by ring,
            Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hcard_pos]
          field_simp [pow_ne_zero n hcard_pos.ne']

/-- Non-asymptotic upper-tail exponential bound in terms of the output alphabet cardinality:
for `n ≥ 1` and `δ > 0`, the joint probability that
`Real.log |Y| + δ ≤ generalInfoDensity W p n z` is at most `Real.exp (-n * δ)`. -/
theorem prob_generalInfoDensity_ge_log_card_right_add_le [Fintype X] [Fintype Y] [Nonempty Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      if Real.log (Fintype.card Y) + δ ≤ generalInfoDensity W p n z
      then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
        Real.exp (-(n : ℝ) * δ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pos : 0 < (n : ℝ) * (Real.log (Fintype.card Y) + δ) := by
    have h0 : 0 ≤ Real.log (Fintype.card Y) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    positivity
  let badY : Set (Fin n → Y) :=
    {y | (channelOutputPMF (p n) (W n) y).toReal ≤
      Real.exp (-(n : ℝ) * (Real.log (Fintype.card Y) + δ))}
  have hsub : ∀ z : (Fin n → X) × (Fin n → Y),
      (if Real.log (Fintype.card Y) + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0) ≤
      (if z.2 ∈ badY then (channelJointPMF (p n) (W n) z).toReal else 0) := by
    intro z
    split_ifs with hz hy hy
    · exact le_rfl
    · exfalso
      apply hy
      have hlog_le : (n : ℝ) * (Real.log (Fintype.card Y) + δ) ≤
          Real.log ((W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal) := by
        rw [generalInfoDensity_def, one_div, le_inv_mul_iff₀ hn_pos] at hz
        linarith
      have hlog_pos' : 0 < Real.log ((W n z.1 z.2).toReal /
          (channelOutputPMF (p n) (W n) z.2).toReal) := hlog_pos.trans_le hlog_le
      have hdiv_gt_one :
          1 < (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal := by
        by_contra hle
        push Not at hle
        have hlog_nonpos : Real.log ((W n z.1 z.2).toReal /
            (channelOutputPMF (p n) (W n) z.2).toReal) ≤ 0 := by
          rcases le_or_gt ((W n z.1 z.2).toReal /
              (channelOutputPMF (p n) (W n) z.2).toReal) 0 with h0 | h0
          · have hq0 :
                (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal = 0 :=
              le_antisymm h0 (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            rw [hq0, Real.log_zero]
          · exact Real.log_nonpos h0.le hle
        linarith
      have hw_pos : 0 < (W n z.1 z.2).toReal := by
        by_contra hw0
        have hwz : (W n z.1 z.2).toReal = 0 :=
          le_antisymm (not_lt.mp hw0) ENNReal.toReal_nonneg
        rw [hwz, zero_div] at hdiv_gt_one
        norm_num at hdiv_gt_one
      have hq_pos : 0 < (channelOutputPMF (p n) (W n) z.2).toReal := by
        by_contra hq0
        have hqz : (channelOutputPMF (p n) (W n) z.2).toReal = 0 :=
          le_antisymm (not_lt.mp hq0) ENNReal.toReal_nonneg
        rw [hqz, div_zero] at hdiv_gt_one
        norm_num at hdiv_gt_one
      have hexp_le : Real.exp ((n : ℝ) * (Real.log (Fintype.card Y) + δ)) ≤
          (W n z.1 z.2).toReal / (channelOutputPMF (p n) (W n) z.2).toReal :=
        (Real.le_log_iff_exp_le (div_pos hw_pos hq_pos)).mp hlog_le
      have hw_le_one : (W n z.1 z.2).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((W n z.1).coe_le_one z.2)
      have h1 : Real.exp ((n : ℝ) * (Real.log (Fintype.card Y) + δ)) *
          (channelOutputPMF (p n) (W n) z.2).toReal ≤ 1 :=
        ((le_div_iff₀ hq_pos).mp hexp_le).trans hw_le_one
      have hle_exp : (channelOutputPMF (p n) (W n) z.2).toReal ≤
          Real.exp (-((n : ℝ) * (Real.log (Fintype.card Y) + δ))) := by
        rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]
        exact h1
      simpa [badY, neg_mul] using hle_exp
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  calc
    (∑ z : (Fin n → X) × (Fin n → Y),
        if Real.log (Fintype.card Y) + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0)
        ≤ ∑ z : (Fin n → X) × (Fin n → Y),
            if z.2 ∈ badY then (channelJointPMF (p n) (W n) z).toReal else 0 :=
          Finset.sum_le_sum fun z _ ↦ hsub z
    _ = ∑ y : Fin n → Y, if y ∈ badY then (channelOutputPMF (p n) (W n) y).toReal else 0 := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs
          · simp_rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_channelOutputPMF_apply]
          · simp
    _ ≤ ∑ _y : Fin n → Y, Real.exp (-(n : ℝ) * (Real.log (Fintype.card Y) + δ)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs with hy
          · exact hy
          · exact (Real.exp_pos _).le
    _ = (Fintype.card Y : ℝ) ^ n *
          Real.exp (-(n : ℝ) * (Real.log (Fintype.card Y) + δ)) := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.exp (-(n : ℝ) * δ) := by
          rw [show -(n : ℝ) * (Real.log (Fintype.card Y) + δ) =
              -((n : ℝ) * Real.log (Fintype.card Y)) + -(n : ℝ) * δ by ring,
            Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hcard_pos]
          field_simp [pow_ne_zero n hcard_pos.ne']

/-- Pointwise evaluation of `(channelJointPMF p W).toMeasure.real s` as a finite sum. -/
theorem measureReal_channelJointPMF_eq_sum {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace (A × B)] [MeasurableSingletonClass (A × B)]
    (p : PMF A) (W : DiscreteChannel A B) (s : Set (A × B)) :
    (channelJointPMF p W).toMeasure.real s =
      ∑ z : A × B, s.indicator (fun z ↦ (channelJointPMF p W z).toReal) z := by
  classical
  rw [Measure.real, (channelJointPMF p W).toMeasure_apply_fintype s,
    ENNReal.toReal_sum fun z _ ↦ by
      by_cases hz : z ∈ s <;> simp [hz, (channelJointPMF p W).apply_ne_top z]]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ s <;> simp [hz]

/-- Explicit finite-sum characterization of `spectralInfMutualInfo` on finite alphabets. -/
theorem spectralInfMutualInfo_eq_sSup_sum [Fintype X] [Fintype Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p = sSup {β : ℝ | Tendsto (fun n ↦
      ∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < β
        then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)} := by
  let m : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
  rw [spectralInfMutualInfo_def]
  change @ProbabilityTheory.probLiminf _ m _ (generalInfoDensity W p) = _
  rw [@ProbabilityTheory.probLiminf_def _ m]
  congr 1; ext β
  have hsum : ∀ n : ℕ,
      (@PMF.toMeasure _ (m n) (channelJointPMF (p n) (W n))).real
        {z | generalInfoDensity W p n z < β} =
      ∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < β
        then (channelJointPMF (p n) (W n) z).toReal else 0 := fun n ↦ by
    let _ := m n
    have _ : MeasurableSingletonClass ((Fin n → X) × (Fin n → Y)) := ⟨fun _ ↦ trivial⟩
    rw [measureReal_channelJointPMF_eq_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : generalInfoDensity W p n z < β <;> simp [hz]
  have hfn : (fun n : ℕ ↦
      (@PMF.toMeasure _ (m n) (channelJointPMF (p n) (W n))).real
        {z | generalInfoDensity W p n z < β}) =
      (fun n : ℕ ↦ ∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < β
        then (channelJointPMF (p n) (W n) z).toReal else 0) := funext hsum
  simp only [mem_ofPred_eq]
  rw [hfn]

private lemma bddAbove_spectralInfMutualInfoSum_of_bound [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {K : ℝ}
    (hK : ∀ δ > 0, ∀ n : ℕ, 1 ≤ n →
      (∑ z : (Fin n → X) × (Fin n → Y),
        if K + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0) ≤ Real.exp (-(n : ℝ) * δ)) :
    K ∈ upperBounds {β : ℝ | Tendsto (fun n ↦
      ∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < β
        then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)} := by
  classical
  intro β hβ
  by_contra hKβ
  push Not at hKβ
  let δ : ℝ := β - K
  have hδ : 0 < δ := sub_pos.mpr hKβ
  have htail : Tendsto (fun n : ℕ ↦
      ∑ z : (Fin n → X) × (Fin n → Y),
        if K + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      ((eventually_ge_atTop 1).mono fun n hn ↦ hK δ hδ n hn) ?_
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
          tendsto_natCast_atTop_atTop)
    exact hexp.congr fun n ↦ by ring_nf
  have hsum_one : ∀ n : ℕ,
      (∑ z : (Fin n → X) × (Fin n → Y),
        if generalInfoDensity W p n z < β
        then (channelJointPMF (p n) (W n) z).toReal else 0) +
      (∑ z : (Fin n → X) × (Fin n → Y),
        if K + δ ≤ generalInfoDensity W p n z
        then (channelJointPMF (p n) (W n) z).toReal else 0) = 1 := fun n ↦ by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ z : (Fin n → X) × (Fin n → Y),
        (if generalInfoDensity W p n z < β
          then (channelJointPMF (p n) (W n) z).toReal else 0) +
        (if K + δ ≤ generalInfoDensity W p n z
          then (channelJointPMF (p n) (W n) z).toReal else 0) =
        (channelJointPMF (p n) (W n) z).toReal := fun z ↦ by
      have hKδ : K + δ = β := by dsimp [δ]; ring
      rw [hKδ]
      by_cases hlt : generalInfoDensity W p n z < β
      · simp [hlt, not_le.mpr hlt]
      · simp [hlt, not_lt.mp hlt]
    simp_rw [hsplit, (channelJointPMF (p n) (W n)).sum_toReal_eq_one]
  have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have hadd := hβ.add htail
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ hsum_one n
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h0)

private lemma nonempty_spectralInfMutualInfoSumSet [Fintype X] [Fintype Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    {β : ℝ | Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)}.Nonempty := by
  refine ⟨-1, squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    ((eventually_ge_atTop 1).mono fun n hn ↦ prob_generalInfoDensity_lt_neg_le hn) ?_⟩
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((-1 : ℝ) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop)
  exact hexp.congr fun n ↦ by ring_nf

private lemma bddAbove_spectralInfMutualInfoSumSet [Fintype X] [Nonempty X] [Fintype Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    BddAbove {β : ℝ | Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)} :=
  ⟨Real.log (Fintype.card X), bddAbove_spectralInfMutualInfoSum_of_bound
    (fun _ hδ _ hn ↦ prob_generalInfoDensity_ge_log_card_left_add_le hn hδ)⟩

private lemma sum_prob_generalInfoDensity_anti [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (ht : Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β₂
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β₁
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (fun n ↦ ?_) ht
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hβ) h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- If `β < spectralInfMutualInfo W p`, then the probability that
`generalInfoDensity W p n z < β` tends to `0` as `n → ∞`. -/
theorem tendsto_lt_of_lt_spectralInfMutualInfo [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {β : ℝ} (hβ : β < spectralInfMutualInfo W p) :
    Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
  rw [spectralInfMutualInfo_eq_sSup_sum] at hβ
  obtain ⟨b, hb, hβb⟩ := exists_lt_of_lt_csSup (nonempty_spectralInfMutualInfoSumSet W p) hβ
  exact sum_prob_generalInfoDensity_anti hβb.le hb

/-- If `β < spectralInfMutualInfo W p`, then the probability that
`generalInfoDensity W p n z ≤ β` tends to `0` as `n → ∞`. -/
theorem tendsto_le_of_lt_spectralInfMutualInfo [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {β : ℝ} (hβ : β < spectralInfMutualInfo W p) :
    Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z ≤ β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
  let β' : ℝ := (β + spectralInfMutualInfo W p) / 2
  have hβ₁ : β < β' := by dsimp [β']; linarith
  have hβ₂ : β' < spectralInfMutualInfo W p := by dsimp [β']; linarith
  have hlt := tendsto_lt_of_lt_spectralInfMutualInfo hβ₂
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (fun n ↦ ?_) hlt
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt h1 hβ₁) h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- If `∑ z, if generalInfoDensity W p n z < β then P(z) else 0 → 0` as `n → ∞`, then
`β ≤ spectralInfMutualInfo W p`. -/
theorem le_spectralInfMutualInfo_of_tendsto [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {β : ℝ}
    (hβ : Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)) :
    β ≤ spectralInfMutualInfo W p := by
  have hX : Nonempty X := ⟨(p 1).support_nonempty.choose 0⟩
  rw [spectralInfMutualInfo_eq_sSup_sum]
  exact le_csSup (bddAbove_spectralInfMutualInfoSumSet W p) hβ

/-- If `∑ z, if generalInfoDensity W p n z ≤ β then P(z) else 0 → 0` as `n → ∞`, then
`β ≤ spectralInfMutualInfo W p`. -/
theorem le_spectralInfMutualInfo_of_tendsto_le [Fintype X] [Fintype Y]
    {W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y)}
    {p : ∀ n : ℕ, PMF (Fin n → X)} {β : ℝ}
    (hβ : Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z ≤ β
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0)) :
    β ≤ spectralInfMutualInfo W p := by
  refine le_spectralInfMutualInfo_of_tendsto ?_
  refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (fun n ↦ ?_) hβ
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.le h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Nonnegativity of `spectralInfMutualInfo` on finite alphabets. -/
theorem spectralInfMutualInfo_nonneg [Finite X] [Finite Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    0 ≤ spectralInfMutualInfo W p := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : Tendsto (fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
      if generalInfoDensity W p n z < -ε
      then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      ((eventually_ge_atTop 1).mono fun n hn ↦ prob_generalInfoDensity_lt_neg_le hn) ?_
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-ε * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)
          tendsto_natCast_atTop_atTop)
    exact hexp.congr fun n ↦ by ring_nf
  have hle : -ε ≤ spectralInfMutualInfo W p := le_spectralInfMutualInfo_of_tendsto hmem
  linarith

/-- Input-alphabet cardinality upper bound `spectralInfMutualInfo W p ≤ Real.log |X|`. -/
theorem spectralInfMutualInfo_le_log_card_left [Fintype X] [Nonempty X] [Finite Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p ≤ Real.log (Fintype.card X) := by
  let _ := Fintype.ofFinite Y
  rw [spectralInfMutualInfo_eq_sSup_sum]
  exact csSup_le (nonempty_spectralInfMutualInfoSumSet W p)
    (bddAbove_spectralInfMutualInfoSum_of_bound
      (fun _ hδ _ hn ↦ prob_generalInfoDensity_ge_log_card_left_add_le hn hδ))

/-- Output-alphabet cardinality upper bound `spectralInfMutualInfo W p ≤ Real.log |Y|`. -/
theorem spectralInfMutualInfo_le_log_card_right [Finite X] [Fintype Y] [Nonempty Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    spectralInfMutualInfo W p ≤ Real.log (Fintype.card Y) := by
  let _ := Fintype.ofFinite X
  rw [spectralInfMutualInfo_eq_sSup_sum]
  exact csSup_le (nonempty_spectralInfMutualInfoSumSet W p)
    (bddAbove_spectralInfMutualInfoSum_of_bound
      (fun _ hδ _ hn ↦ prob_generalInfoDensity_ge_log_card_right_add_le hn hδ))

end SpectralInfMutualInfo

end InformationTheory
