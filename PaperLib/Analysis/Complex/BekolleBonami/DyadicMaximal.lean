module

public import PaperLib.Analysis.Complex.BekolleBonami.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint

/-!
# Dyadic Békollé–Bonami Maximal Bounds and Weak/Strong-Type Characterizations

This module establishes the maximal-operator characterizations of restricted and unit-disc dyadic
Békollé–Bonami weight classes $B_{p,\mathcal{D}(\alpha),\Omega}$ ($1 < p < \infty$): the
weak-type $(p, p)$ characterization and measure-comparison estimate on general measurable subsets
$\Omega \subseteq \mathbb{D}$, the weighted dyadic maximal operator $M_{\mathcal{D}(\alpha), w}$
with its weak-type $(1, 1)$ and $L^q(w\,dA)$ bounds, and Lerner's quantitative strong-type $(p, p)$
equivalence on $\mathbb{D}$.

## Main declarations

* `Complex.measurable_dyadicBekolleBonamiMaximal`: measurability of
  $M_{\mathcal{D}(\alpha), \Omega}$.
* `Complex.IsDyadicBekolleBonamiBp.lintegral_dyadicBekolleBonamiMaximal_superlevel_le`,
  `Complex.lintegral_dyadicSquare_le_of_weakType`,
  `Complex.isDyadicBekolleBonamiBp_and_char_le_of_weakType`,
  `Complex.isDyadicBekolleBonamiBp_iff_weakType`: weak-type $(p, p)$ characterization of
  $B_{p,\mathcal{D}(\alpha),\Omega}$ and the auxiliary measure-comparison inequality.
* `Complex.weightedDyadicMaximal`, `Complex.mul_withDensity_weightedDyadicMaximal_lt_le`,
  `Complex.lintegral_weightedDyadicMaximal_rpow_le`,
  `Complex.dyadicBekolleBonamiMaximal_le_weightedDyadicMaximal`,
  `Complex.IsDyadicBekolleBonamiBp.lintegral_dyadicBekolleBonamiMaximal_rpow_le`,
  `Complex.isDyadicBekolleBonamiBp_ball_iff_strongType`: weighted dyadic maximal bounds and
  Lerner's strong-type $(p, p)$ characterization on $\mathbb{D}$.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Foundational dyadic square nesting and maximal covering helpers -/

lemma measurableSet_dyadicSquare {α : ℝ} {n k : ℕ} : MeasurableSet (dyadicSquare α n k) :=
  dyadicSquare_def α n k ▸ measurableSet_carlesonSquare

lemma dyadicSquare_subset_ball {α : ℝ} {n k : ℕ} : dyadicSquare α n k ⊆ ball (0 : ℂ) 1 :=
  dyadicSquare_def α n k ▸ carlesonSquare_subset_ball

lemma dyadicSquare_zero_zero (α : ℝ) : dyadicSquare α 0 0 = ball (0 : ℂ) 1 := by
  rw [dyadicSquare_def]; simp [carlesonSquare_len_one]

lemma diskArea_ball : diskArea (ball (0 : ℂ) 1) = 1 := by
  rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num

lemma diskArea_restrict_ball : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]

lemma diskArea_dyadicSquare_pos (α : ℝ) (n k : ℕ) : 0 < diskArea (dyadicSquare α n k) :=
  dyadicSquare_def α n k ▸
    diskArea_carlesonSquare_pos (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

lemma diskArea_dyadicSquare_ne_top (α : ℝ) (n k : ℕ) : diskArea (dyadicSquare α n k) ≠ ∞ :=
  measure_ne_top diskArea _

lemma ae_mem_ball_diskArea_restrict (Ω : Set ℂ) :
    ∀ᵐ u ∂diskArea.restrict Ω, u ∈ ball (0 : ℂ) 1 :=
  ae_mono Measure.restrict_le_self
    (by rw [← diskArea_restrict_ball]; exact ae_restrict_mem isOpen_ball.measurableSet)

lemma dyadicSquare_subset_ancestor (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ k : ℕ, dyadicSquare α n k ⊆ dyadicSquare α m (k / 2 ^ (n - m)) := by
  induction n, hmn using Nat.le_induction with
  | base => intro k; simp
  | succ n _ ih =>
    intro k
    have hdiv : k / 2 / 2 ^ (n - m) = k / 2 ^ (n + 1 - m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - m = n - m + 1 by omega]
    exact (dyadicSquare_subset_parent α n k).trans (by simpa [hdiv] using ih (k / 2))

lemma dyadicSquare_subset_or_disjoint (α : ℝ) {m₁ k₁ m₂ k₂ : ℕ}
    (hk₁ : k₁ < 2 ^ m₁) (hk₂ : k₂ < 2 ^ m₂) (hm : m₁ ≤ m₂) :
    (k₁ = k₂ / 2 ^ (m₂ - m₁) ∧
        dyadicSquare α m₂ k₂ ⊆ dyadicSquare α m₁ k₁) ∨
      Disjoint (dyadicSquare α m₁ k₁) (dyadicSquare α m₂ k₂) := by
  by_cases heq : k₁ = k₂ / 2 ^ (m₂ - m₁)
  · exact Or.inl ⟨heq, heq ▸ dyadicSquare_subset_ancestor α hm k₂⟩
  · refine Or.inr (Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_)
    have hk₂' : k₂ / 2 ^ (m₂ - m₁) < 2 ^ m₁ := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hm]; exact hk₂
    rw [dyadicSquare_def, mem_carlesonSquare_iff] at hz₁ hz₂
    exact Set.disjoint_left.mp (disjoint_dyadicArc α hk₁ hk₂' heq)
      hz₁.2.1 (dyadicArc_subset_ancestor α hm k₂ hz₂.2.1)

private def maxDyadicIndices (P : ℕ → ℕ → Prop) : Set (ℕ × ℕ) :=
  {p | p.2 < 2 ^ p.1 ∧ P p.1 p.2 ∧ ∀ m < p.1, ¬ P m (p.2 / 2 ^ (p.1 - m))}

private lemma pairwiseDisjoint_maxDyadicIndices (α : ℝ) (P : ℕ → ℕ → Prop) :
    (maxDyadicIndices P).PairwiseDisjoint (fun p ↦ dyadicSquare α p.1 p.2) := by
  have haux : ∀ {p q : ℕ × ℕ}, p ∈ maxDyadicIndices P → q ∈ maxDyadicIndices P →
      p ≠ q → p.1 ≤ q.1 → Disjoint (dyadicSquare α p.1 p.2) (dyadicSquare α q.1 q.2) := by
    intro p q hp hq hpq hle
    rcases dyadicSquare_subset_or_disjoint α hp.1 hq.1 hle with ⟨hk_eq, _⟩ | hdisj
    · rcases eq_or_lt_of_le hle with hm_eq | hm_lt
      · exact (hpq (Prod.ext hm_eq (by simpa [hm_eq] using hk_eq))).elim
      · exact (hq.2.2 p.1 hm_lt (hk_eq ▸ hp.2.1)).elim
    · exact hdisj
  intro p hp q hq hpq
  rcases le_total p.1 q.1 with hle | hle
  · exact haux hp hq hpq hle
  · exact (haux hq hp hpq.symm hle).symm

private lemma biUnion_maxDyadicIndices_eq (α : ℝ) (P : ℕ → ℕ → Prop) :
    (⋃ p ∈ maxDyadicIndices P, dyadicSquare α p.1 p.2) =
      ⋃ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : P n k), dyadicSquare α n k := by
  ext z; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨n, k⟩, ⟨hk, hP, _⟩, hz⟩ ↦ ⟨n, k, hk, hP, hz⟩, ?_⟩
  rintro ⟨n, k, hk, hP, hz⟩
  classical
  have hex : ∃ m : ℕ, m ≤ n ∧ P m (k / 2 ^ (n - m)) := ⟨n, le_rfl, by simpa using hP⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_le, hm₀_P⟩ := Nat.find_spec hex
  have hk₀ : k / 2 ^ (n - m₀) < 2 ^ m₀ := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hm₀_le]; exact hk
  refine ⟨(m₀, k / 2 ^ (n - m₀)),
    ⟨hk₀, hm₀_P, fun m hm hmP ↦ Nat.find_min hex hm ⟨hm.le.trans hm₀_le, ?_⟩⟩,
    dyadicSquare_subset_ancestor α hm₀_le k hz⟩
  rwa [Nat.div_div_eq_div_mul, ← pow_add, show n - m₀ + (m₀ - m) = n - m by omega] at hmP

/-- Measurability of `dyadicBekolleBonamiMaximal α Ω f` whenever `Ω` is measurable. -/
theorem measurable_dyadicBekolleBonamiMaximal (α : ℝ) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (f : ℂ → ℝ≥0∞) : Measurable (dyadicBekolleBonamiMaximal α Ω f) := by
  have heq : dyadicBekolleBonamiMaximal α Ω f = fun z ↦
      ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n), (dyadicSquare α n k ∩ Ω).indicator
        (fun _ ↦ (diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea) z := by
    ext z; rw [dyadicBekolleBonamiMaximal_def]
    refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
    by_cases hz : z ∈ dyadicSquare α n k ∩ Ω <;> simp [hz]
  rw [heq]
  exact .iSup fun _ ↦ .iSup fun _ ↦ .iSup fun _ ↦
    measurable_const.indicator (measurableSet_dyadicSquare.inter hΩ)

/-! ### 1. Weak-type $(p, p)$ characterization of $B_{p, \mathcal{D}(\alpha), \Omega}$ -/

/-- Forward weak-type $(p, p)$ inequality: if
`IsDyadicBekolleBonamiBp α Ω p w`, then `dyadicBekolleBonamiMaximal α Ω` is of weak-type
$(p, p)$ with respect to `w dA` on `Ω` with constant `dyadicBekolleBonamiChar α Ω p w`. -/
theorem IsDyadicBekolleBonamiBp.lintegral_dyadicBekolleBonamiMaximal_superlevel_le
    {α : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α Ω p w) (hw_meas : Measurable w)
    {t : ℝ} (ht : 0 < t) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in {z ∈ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω f z},
        w z ∂diskArea ≤
      dyadicBekolleBonamiChar α Ω p w * (ENNReal.ofReal t) ^ (-p) *
        ∫⁻ z in Ω, f z ^ p * w z ∂diskArea := by
  obtain ⟨hp, hw_ae, _, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set a : ℝ≥0∞ := ENNReal.ofReal t
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  let P : ℕ → ℕ → Prop := fun n k ↦ a <
    (diskArea (dyadicSquare α n k))⁻¹ * ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea
  have hsup_eq : {z ∈ Ω | a < dyadicBekolleBonamiMaximal α Ω f z} =
      ⋃ q ∈ maxDyadicIndices P, (dyadicSquare α q.1 q.2 ∩ Ω) := by
    ext z; simp only [mem_ofPred_eq, dyadicBekolleBonamiMaximal_def, lt_iSup_iff, mem_iUnion,
      exists_prop]
    have hcov := Set.ext_iff.mp (biUnion_maxDyadicIndices_eq α P) z
    simp only [mem_iUnion, exists_prop] at hcov
    exact ⟨fun ⟨hzΩ, n, k, hk, hzk, ha_lt⟩ ↦
        let ⟨q, hq, hzq⟩ := hcov.mpr ⟨n, k, hk, ha_lt, hzk.1⟩; ⟨q, hq, hzq, hzΩ⟩,
      fun ⟨q, hq, hzq, hzΩ⟩ ↦ ⟨hzΩ, q.1, q.2, hq.1, ⟨hzq, hzΩ⟩, hq.2.1⟩⟩
  have hdisj :
      (maxDyadicIndices P).PairwiseDisjoint (fun q ↦ dyadicSquare α q.1 q.2 ∩ Ω) :=
    fun _ h₁ _ h₂ hne ↦ (pairwiseDisjoint_maxDyadicIndices α P h₁ h₂ hne).mono
      inter_subset_left inter_subset_left
  have hmeas_sq : ∀ q ∈ maxDyadicIndices P, MeasurableSet (dyadicSquare α q.1 q.2 ∩ Ω) :=
    fun _ _ ↦ measurableSet_dyadicSquare.inter hΩ
  have hcell : ∀ q ∈ maxDyadicIndices P,
      ∫⁻ z in dyadicSquare α q.1 q.2 ∩ Ω, w z ∂diskArea ≤
        dyadicBekolleBonamiChar α Ω p w * a ^ (-p) *
          ∫⁻ z in dyadicSquare α q.1 q.2 ∩ Ω, f z ^ p * w z ∂diskArea := by
    rintro ⟨n, k⟩ ⟨hk, ha_lt, _⟩; set S := dyadicSquare α n k; set E := S ∩ Ω
    have hAS0 : diskArea S ≠ 0 := (diskArea_dyadicSquare_pos α n k).ne'
    have hAStop : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
    have haAS_le : a * diskArea S ≤ ∫⁻ u in E, f u ∂diskArea := by
      calc a * diskArea S ≤ ((diskArea S)⁻¹ * ∫⁻ u in E, f u ∂diskArea) * diskArea S := by
            have := ha_lt.le; gcongr
        _ = ∫⁻ u in E, f u ∂diskArea := by
            rw [mul_right_comm, ENNReal.inv_mul_cancel hAS0 hAStop, one_mul]
    set q' : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    have hf_split : ∫⁻ u in E, f u ∂diskArea =
        ∫⁻ u in E, (f u * w u ^ (1 / p)) * w u ^ (-1 / p) ∂diskArea := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hw_ae] with u hu
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hu.1.ne' hu.2.ne,
        show (1 : ℝ) / p + -1 / p = 0 by ring, ENNReal.rpow_zero, mul_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict E) hpq
      (f := fun u ↦ f u * w u ^ (1 / p)) (g := fun u ↦ w u ^ (-1 / p))
      (hf.mul (hw_meas.pow_const (1 / p))).aemeasurable (hw_meas.pow_const (-1 / p)).aemeasurable
    have hrpow := ENNReal.rpow_le_rpow (haAS_le.trans (hf_split.trans_le hhold)) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      one_div_mul_eq_div, hpq.div_conj_eq_sub_one] at hrpow
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      show (-1 / p) * q' = -1 / (p - 1) by dsimp [q']; field_simp] at hrpow
    have hchar_le : ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
        ((diskArea S)⁻¹ * ∫⁻ u in E, w u ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        dyadicBekolleBonamiChar α Ω p w := by
      rw [dyadicBekolleBonamiChar_def]; exact le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)
    have hcancel : (a ^ p * (diskArea S) ^ p) *
        (a ^ (-p) * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1))) = 1 := by
      rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ ha0 ENNReal.ofReal_ne_top, add_neg_cancel,
        ENNReal.rpow_zero, one_mul, ← ENNReal.rpow_neg_one (diskArea S), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ hAS0 hAStop, ← ENNReal.rpow_add _ _ hAS0 hAStop,
        show p + (-1 + -1 * (p - 1)) = 0 by ring, ENNReal.rpow_zero]
    calc ∫⁻ z in E, w z ∂diskArea
        = (a ^ p * (diskArea S) ^ p) * (a ^ (-p) * ((diskArea S)⁻¹ *
            ((diskArea S)⁻¹) ^ (p - 1)) * ∫⁻ z in E, w z ∂diskArea) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) * ((diskArea S)⁻¹ *
            ∫⁻ u in E, w u ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) *
            a ^ (-p) * ∫⁻ u in E, f u ^ p * w u ∂diskArea := by
          have hmul : (a ^ p * (diskArea S) ^ p) * (a ^ (-p) * ((diskArea S)⁻¹ *
              ((diskArea S)⁻¹) ^ (p - 1)) * ∫⁻ z in E, w z ∂diskArea) ≤
              ((∫⁻ u in E, f u ^ p * w u ∂diskArea) *
                (∫⁻ u in E, w u ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)) *
                (a ^ (-p) * ((diskArea S)⁻¹ * ((diskArea S)⁻¹) ^ (p - 1)) *
                  ∫⁻ z in E, w z ∂diskArea) := by gcongr
          refine hmul.trans_eq ?_; rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]; ring
      _ ≤ _ := by gcongr
  rw [hsup_eq, lintegral_biUnion (Set.to_countable _) hmeas_sq hdisj]
  calc ∑' q : maxDyadicIndices P, ∫⁻ z in dyadicSquare α q.val.1 q.val.2 ∩ Ω, w z ∂diskArea
      ≤ ∑' q : maxDyadicIndices P, dyadicBekolleBonamiChar α Ω p w * a ^ (-p) *
          ∫⁻ z in dyadicSquare α q.val.1 q.val.2 ∩ Ω, f z ^ p * w z ∂diskArea :=
        tsum_le_tsum fun q ↦ hcell q.val q.property
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ← lintegral_biUnion (Set.to_countable _) hmeas_sq hdisj]
        gcongr; exact iUnion₂_subset fun _ _ ↦ inter_subset_right

private lemma lintegral_dyadicSquare_le_of_weakType_avg {α : ℝ} {Ω : Set ℂ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hweak : ∀ (t : ℝ), 0 < t → ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∫⁻ z in {z ∈ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω f z},
          w z ∂diskArea ≤
        C * (ENNReal.ofReal t) ^ (-p) * ∫⁻ z in Ω, f z ^ p * w z ∂diskArea)
    {n k : ℕ} (hk : k < 2 ^ n) {f : ℂ → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_pos : 0 < ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea)
    (hf_top : ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea ≠ ∞) :
    ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea ≤
      C * ((diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea) ^ (-p) *
        ∫⁻ z in Ω, f z ^ p * w z ∂diskArea := by
  set S := dyadicSquare α n k
  set avg : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in S ∩ Ω, f u ∂diskArea
  have havg0 : avg ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr (diskArea_dyadicSquare_ne_top α n k)) hf_pos.ne'
  have havg_top : avg ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (diskArea_dyadicSquare_pos α n k).ne') hf_top
  let lam : ℝ := avg.toReal
  have hlam_pos : 0 < lam := ENNReal.toReal_pos havg0 havg_top
  have hofReal_lam : ENNReal.ofReal lam = avg := ENNReal.ofReal_toReal havg_top
  have hr : ∀ j : ℕ, 0 < 1 - ((j : ℝ) + 2)⁻¹ := fun j ↦
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hstep : ∀ j : ℕ, ∫⁻ z in S ∩ Ω, w z ∂diskArea ≤
      C * (ENNReal.ofReal ((1 - ((j : ℝ) + 2)⁻¹) * lam)) ^ (-p) *
        ∫⁻ z in Ω, f z ^ p * w z ∂diskArea := fun j ↦ by
    have hsub : S ∩ Ω ⊆ {z ∈ Ω | ENNReal.ofReal ((1 - ((j : ℝ) + 2)⁻¹) * lam) <
        dyadicBekolleBonamiMaximal α Ω f z} := fun z hz ↦ ⟨hz.2,
      ((ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr
        (mul_lt_of_lt_one_left hlam_pos (sub_lt_self 1 (by positivity)))).trans_le <| by
          rw [hofReal_lam, dyadicBekolleBonamiMaximal_def]
          exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz le_rfl)⟩
    exact (lintegral_mono_set hsub).trans (hweak _ (mul_pos (hr j) hlam_pos) f hf_meas)
  rcases eq_or_ne C 0 with rfl | hC0; · simpa using hstep 0
  rcases eq_or_ne (∫⁻ z in Ω, f z ^ p * w z ∂diskArea) 0 with hI0 | hI0; · simpa [hI0] using hstep 0
  rcases eq_or_ne C ∞ with rfl | hCtop
  · simp [ENNReal.top_mul (ENNReal.rpow_pos havg0.bot_lt havg_top).ne', ENNReal.top_mul hI0]
  rcases eq_or_ne (∫⁻ z in Ω, f z ^ p * w z ∂diskArea) ∞ with hItop | hItop
  · simp [hItop, ENNReal.mul_top (mul_ne_zero hC0 (ENNReal.rpow_pos havg0.bot_lt havg_top).ne')]
  have htend_r : Tendsto (fun j : ℕ ↦ (1 - ((j : ℝ) + 2)⁻¹) * lam) atTop (𝓝 lam) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))).mul_const lam
  have htend_pow :
      Tendsto (fun j : ℕ ↦ (ENNReal.ofReal ((1 - ((j : ℝ) + 2)⁻¹) * lam)) ^ (-p))
        atTop (𝓝 (avg ^ (-p))) := by
    have heq : ∀ j : ℕ, (ENNReal.ofReal ((1 - ((j : ℝ) + 2)⁻¹) * lam)) ^ (-p) =
        ENNReal.ofReal (((1 - ((j : ℝ) + 2)⁻¹) * lam) ^ (-p)) := fun j ↦
      ENNReal.ofReal_rpow_of_pos (mul_pos (hr j) hlam_pos)
    simp_rw [heq]; rw [← hofReal_lam, ENNReal.ofReal_rpow_of_pos hlam_pos]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_rpow_const _ _ (.inl hlam_pos.ne')).tendsto.comp htend_r)
  exact ge_of_tendsto (ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul htend_pow (.inr hCtop)) (.inr hItop)) (.of_forall hstep)

/-- Auxiliary measure-comparison inequality:
if `dyadicBekolleBonamiMaximal α Ω` satisfies weak-type $(p, p)$ boundedness with constant `C`,
then for every `n, k` (`k < 2 ^ n`) and measurable `K ⊆ dyadicSquare α n k ∩ Ω` with
`0 < diskArea K`, `∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea` is bounded by
`C * (diskArea (dyadicSquare α n k) / diskArea K) ^ p * ∫⁻ z in K, w z ∂diskArea`. -/
theorem lintegral_dyadicSquare_le_of_weakType {α : ℝ} {Ω : Set ℂ} {p : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hweak : ∀ (t : ℝ), 0 < t → ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∫⁻ z in {z ∈ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω f z},
          w z ∂diskArea ≤
        C * (ENNReal.ofReal t) ^ (-p) * ∫⁻ z in Ω, f z ^ p * w z ∂diskArea)
    {n k : ℕ} (hk : k < 2 ^ n) {K : Set ℂ} (hK_meas : MeasurableSet K)
    (hK_sub : K ⊆ dyadicSquare α n k ∩ Ω) (hK_pos : 0 < diskArea K) :
    ∫⁻ z in dyadicSquare α n k ∩ Ω, w z ∂diskArea ≤
      C * (diskArea (dyadicSquare α n k) / diskArea K) ^ p * ∫⁻ z in K, w z ∂diskArea := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let indK : ℂ → ℝ≥0∞ := K.indicator (fun _ ↦ 1)
  have hf_eq : ∫⁻ u in dyadicSquare α n k ∩ Ω, indK u ∂diskArea = diskArea K := by
    dsimp [indK]; rw [lintegral_indicator hK_meas, Measure.restrict_restrict hK_meas,
      Set.inter_eq_left.mpr hK_sub, setLIntegral_one]
  have hf_int :
      ∫⁻ z in Ω, (indK z) ^ p * w z ∂diskArea = ∫⁻ z in K, w z ∂diskArea := by
    simp_rw [fun z ↦ show (indK z) ^ p * w z = K.indicator w z by
      by_cases hz : z ∈ K <;> simp [indK, hz, ENNReal.zero_rpow_of_pos hp0]]
    rw [lintegral_indicator hK_meas, Measure.restrict_restrict hK_meas,
      Set.inter_eq_left.mpr (hK_sub.trans inter_subset_right)]
  have hbd := lintegral_dyadicSquare_le_of_weakType_avg hweak hk
    (measurable_const.indicator hK_meas) (hf_eq ▸ hK_pos) (hf_eq ▸ measure_ne_top diskArea K)
  have hpow_eq : ((diskArea (dyadicSquare α n k))⁻¹ * diskArea K) ^ (-p) =
      (diskArea (dyadicSquare α n k) / diskArea K) ^ p := by
    rw [← show (diskArea (dyadicSquare α n k) / diskArea K)⁻¹ =
        (diskArea (dyadicSquare α n k))⁻¹ * diskArea K by
      rw [div_eq_mul_inv, ENNReal.mul_inv (.inl (diskArea_dyadicSquare_pos α n k).ne')
        (.inl (diskArea_dyadicSquare_ne_top α n k)), inv_inv],
      ← ENNReal.rpow_neg_one (_ / _), ← ENNReal.rpow_mul, neg_one_mul, neg_neg]
  rwa [hf_eq, hf_int, hpow_eq] at hbd

/-- Converse of the weak-type $(p, p)$ characterization:
if `dyadicBekolleBonamiMaximal α Ω` is of weak-type $(p, p)$ on `(Ω, w dA)` with constant
`C < ∞`, then `IsDyadicBekolleBonamiBp α Ω p w` holds with
`dyadicBekolleBonamiChar α Ω p w ≤ C`. -/
theorem isDyadicBekolleBonamiBp_and_char_le_of_weakType {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) {p : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_pos : 0 < ∫⁻ z in Ω, w z ∂diskArea) (hw_int : ∫⁻ z in Ω, w z ∂diskArea < ∞)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hweak : ∀ (t : ℝ), 0 < t → ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∫⁻ z in {z ∈ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω f z},
          w z ∂diskArea ≤
        C * (ENNReal.ofReal t) ^ (-p) * ∫⁻ z in Ω, f z ^ p * w z ∂diskArea) :
    IsDyadicBekolleBonamiBp α Ω p w ∧ dyadicBekolleBonamiChar α Ω p w ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_ae_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z := by
    rw [ae_iff]; simp only [not_lt, nonpos_iff_eq_zero, Measure.restrict_apply' hΩ_meas]
    by_contra hne
    let K := {z : ℂ | w z = 0} ∩ Ω
    have hK_meas : MeasurableSet K := (hw_meas (measurableSet_singleton 0)).inter hΩ_meas
    have hle0 := lintegral_dyadicSquare_le_of_weakType hp hweak (n := 0) (k := 0) (by norm_num)
      hK_meas (by rw [dyadicSquare_zero_zero]; exact fun _ hz ↦ ⟨hΩ_sub hz.2, hz.2⟩)
      (pos_iff_ne_zero.mpr hne)
    rw [dyadicSquare_zero_zero, Set.inter_eq_right.mpr hΩ_sub,
      (lintegral_eq_zero_iff hw_meas).mpr ((ae_restrict_mem hK_meas).mono fun _ hz ↦ hz.1),
      mul_zero] at hle0
    exact hw_pos.not_ge hle0
  have hw_ae : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞ :=
    hw_ae_pos.and (ae_lt_top hw_meas hw_int.ne)
  have hchar_le : dyadicBekolleBonamiChar α Ω p w ≤ C := by
    rw [dyadicBekolleBonamiChar_def]
    refine iSup₂_le fun m₂ k₂ ↦ iSup_le fun hm₂ ↦ ?_
    set S := dyadicSquare α m₂ k₂; set E := S ∩ Ω
    have hE_meas : MeasurableSet E := measurableSet_dyadicSquare.inter hΩ_meas
    have hS_pos : 0 < diskArea S := diskArea_dyadicSquare_pos α m₂ k₂
    have hS_top : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α m₂ k₂
    let σ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-1 / (p - 1))
    let E_m : ℕ → Set ℂ := fun m ↦ {z ∈ E | σ z ≤ (m + 1 : ℝ≥0∞)}
    let f_m : ℕ → ℂ → ℝ≥0∞ := fun m ↦ (E_m m).indicator σ
    have hEm_meas : ∀ m, MeasurableSet (E_m m) := fun m ↦
      hE_meas.inter (measurableSet_le (hw_meas.pow_const _) measurable_const)
    have hfm_meas : ∀ m, Measurable (f_m m) :=
      fun m ↦ (hw_meas.pow_const _).indicator (hEm_meas m)
    have hfm_mono : Monotone f_m := fun _ _ hm ↦ Set.indicator_le_indicator_of_subset
      (fun _ hz ↦ ⟨hz.1, hz.2.trans (add_le_add_left (Nat.cast_le.mpr hm) 1)⟩) (fun _ ↦ zero_le)
    have hl_sup : (⨆ m : ℕ, ∫⁻ z in E, f_m m z ∂diskArea) = ∫⁻ z in E, σ z ∂diskArea := by
      rw [← lintegral_iSup hfm_meas hfm_mono]; refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hw_ae,
        ae_restrict_mem hE_meas] with z hz hzE
      refine le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ z) ?_
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.rpow_ne_top_of_ne_zero hz.1.ne' hz.2.ne)
      exact (Set.indicator_of_mem (s := E_m m)
        ⟨hzE, hm.le.trans (le_add_of_nonneg_right zero_le_one)⟩ σ).symm.trans_le
        (le_iSup (fun m ↦ f_m m z) m)
    have hbound_m : ∀ m : ℕ, ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
        ((diskArea S)⁻¹ * ∫⁻ z in E, f_m m z ∂diskArea) ^ (p - 1) ≤ C := fun m ↦ by
      set Im := ∫⁻ z in E, f_m m z ∂diskArea
      rcases eq_or_ne Im 0 with hIm0 | hIm0; · simp [hIm0, ENNReal.zero_rpow_of_pos hp1]
      have hIm_top : Im ≠ ∞ := by
        classical
        refine ((setLIntegral_mono' (g := fun _ ↦ (m + 1 : ℝ≥0∞)) hE_meas fun z _ ↦ by
          by_cases hz : z ∈ E_m m
          · simpa [f_m, hz] using hz.2
          · simp [f_m, hz]).trans_lt ?_).ne
        rw [lintegral_const]; exact ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩)
          (measure_lt_top _ _)
      have hfm_int : ∫⁻ z in Ω, (f_m m z) ^ p * w z ∂diskArea = Im := by
        have hpt : ∀ᵐ z ∂diskArea.restrict Ω, (f_m m z) ^ p * w z = f_m m z := by
          filter_upwards [hw_ae] with z hz
          by_cases hzm : z ∈ E_m m
          · simp only [f_m, Set.indicator_of_mem hzm, σ]; nth_rw 2 [← ENNReal.rpow_one (w z)]
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
              show -1 / (p - 1) * p + 1 = -1 / (p - 1) by field_simp; ring]
          · simp [f_m, hzm, ENNReal.zero_rpow_of_pos hp0]
        rw [lintegral_congr_ae hpt]; dsimp [Im, f_m]
        rw [lintegral_indicator (hEm_meas m), lintegral_indicator (hEm_meas m),
          Measure.restrict_restrict (hEm_meas m), Measure.restrict_restrict (hEm_meas m),
          Set.inter_eq_left.mpr (show E_m m ⊆ Ω from fun _ hz ↦ hz.1.2),
          Set.inter_eq_left.mpr (show E_m m ⊆ E from fun _ hz ↦ hz.1)]
      have hwE := lintegral_dyadicSquare_le_of_weakType_avg hweak hm₂ (hfm_meas m)
        (pos_iff_ne_zero.mpr hIm0) hIm_top
      rw [hfm_int] at hwE; set avg := (diskArea S)⁻¹ * Im
      have havg0 : avg ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hS_top) hIm0
      have havg_top : avg ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hS_pos.ne') hIm_top
      calc ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) * avg ^ (p - 1)
          ≤ ((diskArea S)⁻¹ * (C * avg ^ (-p) * Im)) * avg ^ (p - 1) := by gcongr
        _ = C * (avg ^ (-p) * avg * avg ^ (p - 1)) := by dsimp [avg]; ring
        _ = C := by
            nth_rw 2 [← ENNReal.rpow_one avg]
            rw [← ENNReal.rpow_add _ _ havg0 havg_top, ← ENNReal.rpow_add _ _ havg0 havg_top,
              show -p + 1 + (p - 1) = 0 by ring, ENNReal.rpow_zero, mul_one]
    set W := (diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea
    rcases eq_or_ne W 0 with hW0 | hW0; · simp [hW0]
    have hW_top : W ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hS_pos.ne')
      ((lintegral_mono_set inter_subset_right).trans_lt hw_int).ne
    rw [← hl_sup, ENNReal.mul_iSup]
    suffices hsu : (⨆ m, (diskArea S)⁻¹ * ∫⁻ z in E, f_m m z ∂diskArea) ≤
        (W⁻¹ * C) ^ (1 / (p - 1)) by
      have h1 := ENNReal.rpow_le_rpow hsu hp1.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one] at h1
      exact (mul_le_mul_right h1 W).trans_eq
        (by rw [← mul_assoc, ENNReal.mul_inv_cancel hW0 hW_top, one_mul])
    refine iSup_le fun m ↦ ?_
    rw [← ENNReal.rpow_le_rpow_iff hp1, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
      ENNReal.rpow_one]
    exact (le_of_eq (by rw [← mul_assoc, ENNReal.inv_mul_cancel hW0 hW_top, one_mul])).trans
      (mul_le_mul_right (hbound_m m) W⁻¹)
  exact ⟨isDyadicBekolleBonamiBp_iff.mpr ⟨hp, hw_ae, hw_int, hchar_le.trans_lt hC⟩, hchar_le⟩

/-- Full weak-type $(p, p)$ equivalence for restricted dyadic Békollé–Bonami weights
: for `1 < p`, measurable `Ω ⊆ ball 0 1`, and
measurable `w` with `0 < ∫⁻ z in Ω, w z ∂diskArea < ∞`, `IsDyadicBekolleBonamiBp α Ω p w`
holds if and only if `dyadicBekolleBonamiMaximal α Ω` satisfies weak-type $(p, p)$ boundedness
on `(Ω, w dA)` with some finite constant `C`. -/
theorem isDyadicBekolleBonamiBp_iff_weakType {α : ℝ} {Ω : Set ℂ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_pos : 0 < ∫⁻ z in Ω, w z ∂diskArea)
    (hw_int : ∫⁻ z in Ω, w z ∂diskArea < ∞) :
    IsDyadicBekolleBonamiBp α Ω p w ↔ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (t : ℝ), 0 < t →
        ∀ (f : ℂ → ℝ≥0∞), Measurable f →
          ∫⁻ z in {z ∈ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω f z}, w z ∂diskArea ≤
            C * (ENNReal.ofReal t) ^ (-p) * ∫⁻ z in Ω, f z ^ p * w z ∂diskArea :=
  ⟨fun hw ↦ ⟨dyadicBekolleBonamiChar α Ω p w, (isDyadicBekolleBonamiBp_iff.mp hw).2.2.2,
      fun _ ht _ hf ↦
        hw.lintegral_dyadicBekolleBonamiMaximal_superlevel_le hΩ_meas hw_meas ht hf⟩,
    fun ⟨_, hC, hweak⟩ ↦
      (isDyadicBekolleBonamiBp_and_char_le_of_weakType hΩ_meas hΩ_sub hp hw_meas hw_pos hw_int
        hC hweak).1⟩

/-! ### 2. Weighted dyadic maximal operator and Lerner's strong-type $(p, p)$ equivalence -/

/-- The weighted dyadic maximal operator $M_{\mathcal{D}(\alpha), w} f(z)$ on `ball 0 1`. -/
noncomputable def weightedDyadicMaximal (α : ℝ) (w f : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : z ∈ dyadicSquare α n k)
    (_ : 0 < ∫⁻ u in dyadicSquare α n k, w u ∂diskArea),
    (∫⁻ u in dyadicSquare α n k, w u ∂diskArea)⁻¹ *
      ∫⁻ u in dyadicSquare α n k, f u * w u ∂diskArea

lemma weightedDyadicMaximal_def (α : ℝ) (w f : ℂ → ℝ≥0∞) (z : ℂ) :
    weightedDyadicMaximal α w f z = ⨆ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : z ∈ dyadicSquare α n k)
      (_ : 0 < ∫⁻ u in dyadicSquare α n k, w u ∂diskArea),
      (∫⁻ u in dyadicSquare α n k, w u ∂diskArea)⁻¹ *
        ∫⁻ u in dyadicSquare α n k, f u * w u ∂diskArea := rfl

@[simp, grind =]
lemma weightedDyadicMaximal_zero (α : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    weightedDyadicMaximal α w 0 z = 0 := by simp [weightedDyadicMaximal_def]

/-- Measurability of `weightedDyadicMaximal α w f`. -/
theorem measurable_weightedDyadicMaximal (α : ℝ) (w f : ℂ → ℝ≥0∞) :
    Measurable (weightedDyadicMaximal α w f) := by
  have heq : weightedDyadicMaximal α w f = fun z ↦ ⨆ n, ⨆ k, ⨆ _ : k < 2 ^ n,
      ⨆ _ : 0 < ∫⁻ u in dyadicSquare α n k, w u ∂diskArea, (dyadicSquare α n k).indicator
        (fun _ ↦ (∫⁻ u in dyadicSquare α n k, w u ∂diskArea)⁻¹ *
          ∫⁻ u in dyadicSquare α n k, f u * w u ∂diskArea) z := by
    ext z; rw [weightedDyadicMaximal_def]
    refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
    rw [iSup_comm]; refine iSup_congr fun _ ↦ ?_
    by_cases hz : z ∈ dyadicSquare α n k <;> simp [hz]
  rw [heq]
  exact .iSup fun _ ↦ .iSup fun _ ↦ .iSup fun _ ↦ .iSup fun _ ↦
    measurable_const.indicator measurableSet_dyadicSquare

private lemma lintegral_withDensity_ball {w g : ℂ → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    ∫⁻ z, g z ∂((diskArea.restrict (ball (0 : ℂ) 1)).withDensity w) =
      ∫⁻ z in ball (0 : ℂ) 1, g z * w z ∂diskArea :=
  (lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hg.aemeasurable).trans
    (lintegral_congr fun _ ↦ mul_comm _ _)

private lemma weightedDyadicMaximal_mono {α : ℝ} {w f g : ℂ → ℝ≥0∞}
    (hfg : ∀ u, f u ≤ g u) (z : ℂ) :
    weightedDyadicMaximal α w f z ≤ weightedDyadicMaximal α w g z := by
  rw [weightedDyadicMaximal_def, weightedDyadicMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ iSup_le fun hW ↦
    le_iSup₂_of_le n k (le_iSup₂_of_le hk hz (le_iSup_of_le hW ?_))
  gcongr with u; exact hfg u

private lemma weightedDyadicMaximal_le_of_le {α : ℝ} {w f : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    {c : ℝ≥0∞} (hf : ∀ u, f u ≤ c) (z : ℂ) : weightedDyadicMaximal α w f z ≤ c := by
  rw [weightedDyadicMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun _ _ ↦ iSup_le fun hW_pos ↦ ?_
  set S := dyadicSquare α n k
  have hW_top : ∫⁻ u in S, w u ∂diskArea ≠ ∞ :=
    ((lintegral_mono_set dyadicSquare_subset_ball).trans_lt hw_int).ne
  calc (∫⁻ u in S, w u ∂diskArea)⁻¹ * ∫⁻ u in S, f u * w u ∂diskArea
      ≤ (∫⁻ u in S, w u ∂diskArea)⁻¹ * ∫⁻ u in S, c * w u ∂diskArea := by
        gcongr with u; exact hf u
    _ = c * ((∫⁻ u in S, w u ∂diskArea)⁻¹ * ∫⁻ u in S, w u ∂diskArea) := by
        rw [lintegral_const_mul c hw_meas, mul_left_comm]
    _ = c := by rw [ENNReal.inv_mul_cancel hW_pos.ne' hW_top, mul_one]

private lemma mul_withDensity_weightedDyadicMaximal_lt_le_setLIntegral {α : ℝ}
    {w f : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞) (hf_meas : Measurable f) (s : ℝ≥0∞) :
    let μ_w := (diskArea.restrict (ball (0 : ℂ) 1)).withDensity w
    s * μ_w {z | s < weightedDyadicMaximal α w f z} ≤
      ∫⁻ u in {z | s < weightedDyadicMaximal α w f z}, f u ∂μ_w := by
  intro μ_w
  have hμw_eq : μ_w = diskArea.withDensity w := by dsimp [μ_w]; rw [diskArea_restrict_ball]
  let P : ℕ → ℕ → Prop := fun n k ↦ 0 < ∫⁻ u in dyadicSquare α n k, w u ∂diskArea ∧
    s < (∫⁻ u in dyadicSquare α n k, w u ∂diskArea)⁻¹ *
      ∫⁻ u in dyadicSquare α n k, f u * w u ∂diskArea
  have hsup_eq : {z | s < weightedDyadicMaximal α w f z} =
      ⋃ q ∈ maxDyadicIndices P, dyadicSquare α q.1 q.2 := by
    ext z; simp only [mem_ofPred_eq, weightedDyadicMaximal_def, lt_iSup_iff, mem_iUnion,
      exists_prop]
    have hcov := Set.ext_iff.mp (biUnion_maxDyadicIndices_eq α P) z
    simp only [mem_iUnion, exists_prop] at hcov
    exact ⟨fun ⟨n, k, hk, hzk, hW, hs⟩ ↦ hcov.mpr ⟨n, k, hk, ⟨hW, hs⟩, hzk⟩,
      fun ⟨q, hq, hzq⟩ ↦ ⟨q.1, q.2, hq.1, hzq, hq.2.1.1, hq.2.1.2⟩⟩
  have hdisj := pairwiseDisjoint_maxDyadicIndices α P
  have hmeas_sq : ∀ q ∈ maxDyadicIndices P, MeasurableSet (dyadicSquare α q.1 q.2) :=
    fun _ _ ↦ measurableSet_dyadicSquare
  rw [hsup_eq, hμw_eq, measure_biUnion (Set.to_countable _) hdisj hmeas_sq,
    ← ENNReal.tsum_mul_left, lintegral_biUnion (Set.to_countable _) hmeas_sq hdisj]
  refine tsum_le_tsum fun q ↦ ?_
  obtain ⟨_, ⟨hW_pos, hs_lt⟩, _⟩ := q.property; set S := dyadicSquare α q.val.1 q.val.2
  have hW_top : ∫⁻ u in S, w u ∂diskArea ≠ ∞ :=
    ((lintegral_mono_set dyadicSquare_subset_ball).trans_lt hw_int).ne
  rw [withDensity_apply _ measurableSet_dyadicSquare,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas hf_meas measurableSet_dyadicSquare]
  calc s * ∫⁻ u in S, w u ∂diskArea
      ≤ ((∫⁻ u in S, w u ∂diskArea)⁻¹ * ∫⁻ u in S, f u * w u ∂diskArea) *
          ∫⁻ u in S, w u ∂diskArea := by gcongr
    _ = ∫⁻ u in S, w u * f u ∂diskArea := by
        simp_rw [mul_comm (w _)]
        rw [mul_right_comm, ENNReal.inv_mul_cancel hW_pos.ne' hW_top, one_mul]

/-- Weak-type $(1, 1)$ inequality for `weightedDyadicMaximal α w` with respect to
`μ_w = (diskArea.restrict (ball 0 1)).withDensity w`. -/
theorem mul_withDensity_weightedDyadicMaximal_lt_le {α : ℝ} {w f : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hf_meas : Measurable f) (s : ℝ≥0∞) :
    let μ_w := (diskArea.restrict (ball (0 : ℂ) 1)).withDensity w
    s * μ_w {z | s < weightedDyadicMaximal α w f z} ≤
      ∫⁻ z in ball (0 : ℂ) 1, f z * w z ∂diskArea :=
  (mul_withDensity_weightedDyadicMaximal_lt_le_setLIntegral hw_meas hw_int hf_meas s).trans
    ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_withDensity_ball hw_meas hf_meas))

private lemma lintegral_weightedDyadicMaximal_rpow_le_doob_bdd {α : ℝ} {w g : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hg : Measurable g) {m : ℕ} (hgm : ∀ u, g u ≤ m) {q : ℝ} (hq : 1 < q) :
    let μ_w := (diskArea.restrict (ball (0 : ℂ) 1)).withDensity w
    ∫⁻ z, (weightedDyadicMaximal α w g z) ^ q ∂μ_w ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ z, g z ^ q ∂μ_w := by
  intro μ_w; have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hfin : IsFiniteMeasure μ_w := ⟨by
    dsimp [μ_w]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hw_int⟩
  set u := weightedDyadicMaximal α w g
  have hu : Measurable u := measurable_weightedDyadicMaximal α w g
  set I := ∫⁻ z, u z ^ q ∂μ_w; rcases eq_or_ne I 0 with hI0 | hI0; · simp [I, hI0]
  have hI_top : I ≠ ∞ := ((lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
    (weightedDyadicMaximal_le_of_le hw_meas hw_int hgm z) hq0.le).trans_lt (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top m))
        (measure_lt_top _ _))).ne
  let S : Set (ℝ × ℂ) := {p | ENNReal.ofReal p.1 < u p.2}
  let G : ℝ × ℂ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (p.1 ^ (q - 2)) * g p.2
  have hG_meas : Measurable G := (((measurable_fst.pow measurable_const).ennreal_ofReal).mul
    (hg.comp measurable_snd)).indicator
    (measurableSet_lt measurable_fst.ennreal_ofReal (hu.comp measurable_snd))
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      μ_w {z | ENNReal.ofReal t < u z} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ∫⁻ x, G (t, x) ∂μ_w := fun t (ht : 0 < t) ↦ by
    have hweak := mul_withDensity_weightedDyadicMaximal_lt_le_setLIntegral (α := α) hw_meas
      hw_int hg (ENNReal.ofReal t)
    have hSt : MeasurableSet {x | ENNReal.ofReal t < u x} := measurableSet_lt measurable_const hu
    have hG_t : ∫⁻ x, G (t, x) ∂μ_w = ENNReal.ofReal (t ^ (q - 2)) *
        ∫⁻ x in {x | ENNReal.ofReal t < u x}, g x ∂μ_w := by
      rw [← lintegral_indicator hSt, ← lintegral_const_mul _ (hg.indicator hSt)]
      exact lintegral_congr fun x ↦ by by_cases hx : ENNReal.ofReal t < u x <;> simp [G, S, hx]
    have hpow : t ^ (q - 1) = t * t ^ (q - 2) := by
      rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add ht, Real.rpow_one]
    calc μ_w {z | ENNReal.ofReal t < u z} * ENNReal.ofReal (t ^ (q - 1))
        = (ENNReal.ofReal t * μ_w {z | ENNReal.ofReal t < u z}) * ENNReal.ofReal (t ^ (q - 2)) := by
          rw [hpow, ENNReal.ofReal_mul ht.le]; ring
      _ ≤ (∫⁻ x in {x | ENNReal.ofReal t < u x}, g x ∂μ_w) * ENNReal.ofReal (t ^ (q - 2)) := by
          gcongr
      _ = ∫⁻ x, G (t, x) ∂μ_w := by rw [hG_t, mul_comm]
  have hinner : ∀ x, ∫⁻ t in Ioi (0 : ℝ), G (t, x) =
      ENNReal.ofReal (1 / (q - 1)) * u x ^ (q - 1) * g x := fun x ↦ by
    let cut : ℝ → ℝ≥0∞ := {t : ℝ | ENNReal.ofReal (1 * t) < u x}.indicator
      (fun t ↦ ENNReal.ofReal (t ^ (q - 2)))
    have hcut_m : Measurable cut := ((measurable_id.pow measurable_const).ennreal_ofReal).indicator
      (measurableSet_lt ((measurable_id.const_mul 1).ennreal_ofReal) measurable_const)
    simp_rw [fun t ↦ show G (t, x) = cut t * g x by
      by_cases ht : ENNReal.ofReal t < u x <;> simp [G, S, cut, ht]]
    rw [lintegral_mul_const _ hcut_m,
      TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by linarith) one_pos (u x)]
    simp [show q - 2 + 1 = q - 1 by ring]
  have hcake : I ≤ ENNReal.ofReal (q / (q - 1)) * ∫⁻ x, g x * u x ^ (q - 1) ∂μ_w := by
    calc I = ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
          μ_w {z | ENNReal.ofReal t < u z} * ENNReal.ofReal (t ^ (q - 1)) :=
        TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ_w hu.aemeasurable hq0
      _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, G (t, x) ∂μ_w :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hslice) _
      _ = ENNReal.ofReal (q / (q - 1)) * ∫⁻ x, g x * u x ^ (q - 1) ∂μ_w := by
        rw [lintegral_lintegral_swap (f := fun t x ↦ G (t, x)) hG_meas.aemeasurable]
        simp_rw [hinner, mul_assoc, mul_comm (u _ ^ (q - 1))]
        rw [lintegral_const_mul _ (f := fun x ↦ g x * u x ^ (q - 1))
            (hg.mul (hu.pow_const (q - 1))),
          ← mul_assoc, ← ENNReal.ofReal_mul hq0.le, show q * (1 / (q - 1)) = q / (q - 1) by ring]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ_w
    ((Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl) hg.aemeasurable
    (hu.pow_const (q - 1)).aemeasurable
  simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq1.ne'] at hhold
  have hIq : I ^ q = I * I ^ (q - 1) := by
    conv_lhs => rw [← add_sub_cancel 1 q]
    rw [ENNReal.rpow_add _ _ hI0 hI_top, ENNReal.rpow_one]
  have hrpow := ENNReal.rpow_le_rpow (hcake.trans (mul_le_mul_right hhold _)) hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    show 1 / (q / (q - 1)) * q = q - 1 by field_simp, hIq] at hrpow
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos hI0.bot_lt hI_top).ne'
    (ENNReal.rpow_ne_top_of_nonneg hq1.le hI_top)).mp
    (by simpa [mul_assoc, mul_comm (I ^ (q - 1))] using hrpow)

private lemma lintegral_weightedDyadicMaximal_rpow_le_doob {α : ℝ} {w f : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hf_meas : Measurable f) {q : ℝ} (hq : 1 < q) :
    ∫⁻ z in ball (0 : ℂ) 1, (weightedDyadicMaximal α w f z) ^ q * w z ∂diskArea ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) *
        ∫⁻ z in ball (0 : ℂ) 1, f z ^ q * w z ∂diskArea := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let μ_w := (diskArea.restrict (ball (0 : ℂ) 1)).withDensity w
  let f_m : ℕ → ℂ → ℝ≥0∞ := fun m u ↦ min (f u) m
  have hfm_meas : ∀ m, Measurable (f_m m) := fun m ↦ hf_meas.min measurable_const
  have hfm_mono : Monotone f_m := fun _ _ hm _ ↦ min_le_min_left _ (Nat.cast_le.mpr hm)
  have hfm_sup : ∀ u, (⨆ m : ℕ, f_m m u) = f u := fun u ↦ by
    rcases eq_or_ne (f u) ∞ with hu | hu
    · rw [hu]; exact iSup_eq_top.mpr fun b hb ↦
        let ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne; ⟨n, by simp [f_m, hu, hn]⟩
    · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hu
      exact le_antisymm (iSup_le fun _ ↦ min_le_left _ _)
        ((min_eq_left hm.le).symm.trans_le (le_iSup (fun m ↦ f_m m u) m))
  have hM_sup : ∀ z, (⨆ m : ℕ, (weightedDyadicMaximal α w (f_m m) z) ^ q) =
      (weightedDyadicMaximal α w f z) ^ q := fun z ↦ by
    refine le_antisymm (iSup_le fun m ↦
      ENNReal.rpow_le_rpow (weightedDyadicMaximal_mono (fun _ ↦ min_le_left _ _) z) hq0.le) ?_
    rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hq0), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one, weightedDyadicMaximal_def]
    refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ iSup_le fun hW ↦ ?_
    have hint_sup : ∫⁻ u in dyadicSquare α n k, f u * w u ∂diskArea =
        ⨆ m, ∫⁻ u in dyadicSquare α n k, f_m m u * w u ∂diskArea := by
      rw [← lintegral_iSup (f := fun m u ↦ f_m m u * w u) (fun m ↦ (hfm_meas m).mul hw_meas)
        (fun _ _ hm u ↦ mul_le_mul_left (hfm_mono hm u) _)]
      congr 1; ext u; rw [← ENNReal.iSup_mul, hfm_sup]
    rw [hint_sup, ENNReal.mul_iSup]; refine iSup_le fun m ↦ ?_
    rw [← ENNReal.rpow_le_rpow_iff hq0, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne',
      ENNReal.rpow_one]
    have hle_m : (∫⁻ u in dyadicSquare α n k, w u ∂diskArea)⁻¹ *
        ∫⁻ u in dyadicSquare α n k, f_m m u * w u ∂diskArea ≤
        weightedDyadicMaximal α w (f_m m) z := by
      rw [weightedDyadicMaximal_def]
      exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz (le_iSup_of_le hW le_rfl))
    exact (ENNReal.rpow_le_rpow hle_m hq0.le).trans
      (le_iSup (fun m ↦ (weightedDyadicMaximal α w (f_m m) z) ^ q) m)
  rw [← lintegral_withDensity_ball hw_meas ((measurable_weightedDyadicMaximal α w f).pow_const q),
    ← lintegral_withDensity_ball hw_meas (hf_meas.pow_const q)]
  calc ∫⁻ z, (weightedDyadicMaximal α w f z) ^ q ∂μ_w
      = ⨆ m : ℕ, ∫⁻ z, (weightedDyadicMaximal α w (f_m m) z) ^ q ∂μ_w := by
        rw [← lintegral_iSup (fun m ↦ (measurable_weightedDyadicMaximal α w (f_m m)).pow_const q)
          (fun _ _ hm z ↦ ENNReal.rpow_le_rpow (weightedDyadicMaximal_mono (hfm_mono hm) z)
            hq0.le)]
        exact lintegral_congr fun z ↦ (hM_sup z).symm
    _ ≤ ⨆ m : ℕ, ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ z, (f_m m z) ^ q ∂μ_w :=
        iSup_mono fun m ↦ lintegral_weightedDyadicMaximal_rpow_le_doob_bdd hw_meas hw_int
          (hfm_meas m) (fun _ ↦ min_le_right _ _) hq
    _ ≤ ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ z, f z ^ q ∂μ_w :=
        iSup_le fun m ↦ mul_le_mul_right
          (lintegral_mono fun _ ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hq0.le) _

/-- Quantitative strong-type $L^q(w\,dA)$ bound for `weightedDyadicMaximal α w` (`1 < q`,
 ). -/
theorem lintegral_weightedDyadicMaximal_rpow_le {α : ℝ} {w f : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞)
    (hf_meas : Measurable f) {q : ℝ} (hq : 1 < q) :
    ∫⁻ z in ball (0 : ℂ) 1, (weightedDyadicMaximal α w f z) ^ q * w z ∂diskArea ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (q / (q - 1))) *
        ∫⁻ z in ball (0 : ℂ) 1, f z ^ q * w z ∂diskArea := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hconst : (q / (q - 1)) ^ q ≤ (2 : ℝ) ^ q * (q / (q - 1)) := by
    rw [show (q / (q - 1)) ^ q = (q / (q - 1)) ^ (q - 1) * (q / (q - 1)) by
      rw [← Real.rpow_add_one (div_pos hq0 hq1).ne', sub_add_cancel]]
    refine mul_le_mul_of_nonneg_right ?_ (div_pos hq0 hq1).le
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow (div_pos hq0 hq1), Real.log_rpow zero_lt_two]
    rcases le_or_gt q 2 with hq2 | hq2
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hq0 (mul_pos zero_lt_two hq1))
      rw [Real.log_div hq0.ne' (mul_ne_zero two_ne_zero hq1.ne'),
        Real.log_mul two_ne_zero hq1.ne', Real.log_div hq0.ne' hq1.ne'] at *
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        Real.log q - Real.log (q - 1) ≤ Real.log 2 + q / (2 * (q - 1)) - 1) hq1.le
      rw [mul_sub, mul_sub, mul_add, mul_one,
        show (q - 1) * (q / (2 * (q - 1))) = q / 2 by field_simp] at hmul
      linarith [Real.log_two_gt_d9]
    · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hq1)) hq1.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hq1.ne'] at hmul; nlinarith [Real.log_two_gt_d9]
  exact (lintegral_weightedDyadicMaximal_rpow_le_doob hw_meas hw_int hf_meas hq).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _)

private lemma doob_const_le_lerner_const {p : ℝ} (hp : 1 < p) :
    p ^ (p / (p - 1)) * (p / (p - 1)) ^ p ≤ (4 : ℝ) ^ p * (p ^ 2 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hp0, Real.log_rpow (div_pos hp0 hp1), Real.log_div hp0.ne' hp1.ne',
    Real.log_rpow (by norm_num), Real.log_div (by positivity) hp1.ne', Real.log_pow, Nat.cast_two]
  have h1 : (1 / (p - 1)) * Real.log p ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hp1]; exact Real.log_le_sub_one_of_pos hp0
  have hid : p / (p - 1) * Real.log p + p * (Real.log p - Real.log (p - 1)) =
      (2 * Real.log p - Real.log (p - 1)) +
        ((1 / (p - 1)) * Real.log p + (p - 1) * (Real.log p - Real.log (p - 1))) := by
    field_simp; ring
  have hl4 : 1.38 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  rcases le_or_gt p 2 with hp2 | hp2
  · have h2 : (p - 1) * Real.log p ≤ p - 1 := by nlinarith [Real.log_le_sub_one_of_pos hp0]
    have h3 : -(p - 1) * Real.log (p - 1) ≤ (Real.exp 1)⁻¹ := by
      have hlog := Real.log_le_sub_one_of_pos (x := (Real.exp 1 * (p - 1))⁻¹) (by positivity)
      rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hp1.ne', Real.log_exp, mul_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        -Real.log (p - 1) ≤ (Real.exp 1)⁻¹ * (p - 1)⁻¹) hp1.le
      rwa [mul_neg, ← neg_mul, ← mul_assoc, mul_comm (p - 1), mul_assoc,
        mul_inv_cancel₀ hp1.ne', mul_one] at hmul
    have he : (Real.exp 1)⁻¹ < 0.37 := (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
      ((by norm_num : (0.37 : ℝ)⁻¹ < 2.7182818283).trans Real.exp_one_gt_d9)
    nlinarith
  · have h2 : (p - 1) * (Real.log p - Real.log (p - 1)) ≤ 1 := by
      rw [← Real.log_div hp0.ne' hp1.ne']
      exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (div_pos hp0 hp1)).trans_eq
        (by field_simp; ring)) hp1.le).trans_eq (mul_inv_cancel₀ hp1.ne')
    nlinarith

private lemma setLIntegral_pos_of_ae_pos {E : Set ℂ} (hE : 0 < diskArea E)
    {g : ℂ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ u ∂diskArea.restrict E, 0 < g u) :
    0 < ∫⁻ u in E, g u ∂diskArea := by
  by_contra! hle
  have h0 := (lintegral_eq_zero_iff hg_meas).mp (nonpos_iff_eq_zero.mp hle)
  have hf : ∀ᵐ _ ∂diskArea.restrict E, False := by
    filter_upwards [hg_pos, h0] with u hu hu0; simp [hu0] at hu
  exact hE.ne' (by simpa using ae_iff.mp hf)

private lemma lintegral_dyadicSquare_pos_and_lt_top_and_dual {α : ℝ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hw_meas : Measurable w) {n k : ℕ} (hk : k < 2 ^ n) :
    let S := dyadicSquare α n k; let σ := fun u ↦ w u ^ (-1 / (p - 1))
    (0 < ∫⁻ u in S, w u ∂diskArea ∧ ∫⁻ u in S, w u ∂diskArea < ∞) ∧
      (0 < ∫⁻ u in S, σ u ∂diskArea ∧ ∫⁻ u in S, σ u ∂diskArea < ∞) := by
  intro S σ; obtain ⟨hp, hw_ae, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := dyadicSquare_subset_ball
  have hS_pos : 0 < diskArea S := diskArea_dyadicSquare_pos α n k
  have hS_top : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
  have hw_S : ∀ᵐ u ∂diskArea.restrict S, 0 < w u ∧ w u < ∞ :=
    ae_mono (Measure.restrict_mono hS_sub le_rfl) hw_ae
  have hW_pos : 0 < ∫⁻ u in S, w u ∂diskArea :=
    setLIntegral_pos_of_ae_pos hS_pos hw_meas (hw_S.mono fun _ h ↦ h.1)
  have hσ_pos : 0 < ∫⁻ u in S, σ u ∂diskArea := setLIntegral_pos_of_ae_pos hS_pos
    (hw_meas.pow_const _) (hw_S.mono fun _ hu ↦ ENNReal.rpow_pos hu.1 hu.2.ne)
  have hprod_lt : ((diskArea S)⁻¹ * ∫⁻ u in S, w u ∂diskArea) *
      ((diskArea S)⁻¹ * ∫⁻ u in S, σ u ∂diskArea) ^ (p - 1) < ∞ := by
    refine lt_of_le_of_lt ?_ hchar; rw [dyadicBekolleBonamiChar_def]
    exact le_iSup₂_of_le n k (le_iSup_of_le hk (by simp [Set.inter_eq_left.mpr hS_sub, S, σ]))
  have hσ_lt : ∫⁻ u in S, σ u ∂diskArea < ∞ := by
    by_contra htop; push Not at htop
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hS_top),
      ENNReal.top_rpow_of_pos hp1,
      ENNReal.mul_top (mul_ne_zero (ENNReal.inv_ne_zero.mpr hS_top) hW_pos.ne')] at hprod_lt
    exact lt_irrefl _ hprod_lt
  exact ⟨⟨hW_pos, (lintegral_mono_set hS_sub).trans_lt hw_int⟩, ⟨hσ_pos, hσ_lt⟩⟩

/-- Lerner's pointwise domination of `dyadicBekolleBonamiMaximal α (ball 0 1)` by a composition of
two weighted dyadic maximal operators. -/
theorem dyadicBekolleBonamiMaximal_le_weightedDyadicMaximal {α : ℝ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hw_meas : Measurable w) (f : ℂ → ℝ≥0∞) (z : ℂ) :
    let σ := fun u ↦ w u ^ (-1 / (p - 1))
    dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z ≤
      (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w) ^ (1 / (p - 1)) *
        (weightedDyadicMaximal α w (fun u ↦
          (weightedDyadicMaximal α σ (fun v ↦ f v * (σ v)⁻¹) u) ^ (p - 1) * (w u)⁻¹) z) ^
            (1 / (p - 1)) := by
  intro σ; obtain ⟨hp, hw_ae, _, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hinv_pos : 0 < 1 / (p - 1) := div_pos one_pos hp1
  let g : ℂ → ℝ≥0∞ := weightedDyadicMaximal α σ (fun v ↦ f v * (σ v)⁻¹)
  let M₂ : ℝ≥0∞ := weightedDyadicMaximal α w (fun u ↦ (g u) ^ (p - 1) * (w u)⁻¹) z
  set B := dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w
  rw [dyadicBekolleBonamiMaximal_def]; refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ ?_
  set S := dyadicSquare α n k
  have hS_eq : S ∩ ball (0 : ℂ) 1 = S := Set.inter_eq_left.mpr dyadicSquare_subset_ball
  rw [hS_eq]
  obtain ⟨⟨hW_pos, hW_lt⟩, ⟨hσ_pos, hσ_lt⟩⟩ :=
    lintegral_dyadicSquare_pos_and_lt_top_and_dual hw hw_meas hk
  have hA0 : diskArea S ≠ 0 := (diskArea_dyadicSquare_pos α n k).ne'
  have hAtop : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top α n k
  have hw_S : ∀ᵐ u ∂diskArea.restrict S, 0 < w u ∧ w u < ∞ :=
    ae_mono (Measure.restrict_mono dyadicSquare_subset_ball le_rfl) hw_ae
  have hf_eq : ∫⁻ v in S, f v ∂diskArea =
      ∫⁻ v in S, (f v * (σ v)⁻¹) * σ v ∂diskArea := by
    refine lintegral_congr_ae (hw_S.mono fun v hv ↦ ?_); dsimp only
    rw [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.rpow_pos hv.1 hv.2.ne).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hv.1.ne' hv.2.ne), mul_one]
  have hg_ge : ∀ u ∈ S,
      (∫⁻ v in S, σ v ∂diskArea)⁻¹ * ∫⁻ v in S, f v ∂diskArea ≤ g u := fun u hu ↦ by
    rw [hf_eq]; dsimp [g]; rw [weightedDyadicMaximal_def]
    exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hu (le_iSup_of_le hσ_pos le_rfl))
  set W := ∫⁻ u in S, w u ∂diskArea
  set P := ((diskArea S)⁻¹ * ∫⁻ v in S, σ v ∂diskArea) ^ (p - 1)
  set Q := ((∫⁻ v in S, σ v ∂diskArea)⁻¹ * ∫⁻ v in S, f v ∂diskArea) ^ (p - 1)
  have hM₂_ge : diskArea S * Q ≤ W * M₂ := by
    have h1 : diskArea S * Q ≤ ∫⁻ u in S, (g u) ^ (p - 1) ∂diskArea := by
      rw [mul_comm, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_dyadicSquare fun u hu ↦
        ENNReal.rpow_le_rpow (hg_ge u hu) hp1.le
    have h2 : ∫⁻ u in S, (g u) ^ (p - 1) ∂diskArea =
        ∫⁻ u in S, ((g u) ^ (p - 1) * (w u)⁻¹) * w u ∂diskArea :=
      lintegral_congr_ae (hw_S.mono fun u hu ↦ by
        dsimp only; rw [mul_assoc, ENNReal.inv_mul_cancel hu.1.ne' hu.2.ne, mul_one])
    have h3 : W⁻¹ * ∫⁻ u in S, ((g u) ^ (p - 1) * (w u)⁻¹) * w u ∂diskArea ≤ M₂ := by
      dsimp [M₂, W]; rw [weightedDyadicMaximal_def]
      exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz.1 (le_iSup_of_le hW_pos le_rfl))
    calc diskArea S * Q ≤ (W * W⁻¹) * ∫⁻ u in S, ((g u) ^ (p - 1) * (w u)⁻¹) * w u ∂diskArea := by
          rw [ENNReal.mul_inv_cancel hW_pos.ne' hW_lt.ne, one_mul, ← h2]; exact h1
      _ ≤ W * M₂ := by rw [mul_assoc]; exact mul_le_mul_right h3 W
  have hB_ge : ((diskArea S)⁻¹ * W) * P ≤ B := by
    dsimp [B, W, P]; rw [dyadicBekolleBonamiChar_def]
    exact le_iSup₂_of_le n k (le_iSup_of_le hk (by simp [hS_eq, S, σ]))
  have hpow_le : ((diskArea S)⁻¹ * ∫⁻ v in S, f v ∂diskArea) ^ (p - 1) ≤ B * M₂ := by
    calc ((diskArea S)⁻¹ * ∫⁻ v in S, f v ∂diskArea) ^ (p - 1)
        = (((diskArea S)⁻¹ * ∫⁻ v in S, σ v ∂diskArea) *
            ((∫⁻ v in S, σ v ∂diskArea)⁻¹ * ∫⁻ v in S, f v ∂diskArea)) ^ (p - 1) := by
          congr 1; rw [mul_assoc, ← mul_assoc (∫⁻ v in S, σ v ∂diskArea),
            ENNReal.mul_inv_cancel hσ_pos.ne' hσ_lt.ne, one_mul]
      _ = (((diskArea S)⁻¹ * W) * P) * (W⁻¹ * (diskArea S * Q)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, show P * Q = ((diskArea S)⁻¹ * diskArea S) *
            (W * W⁻¹) * P * Q by rw [ENNReal.inv_mul_cancel hA0 hAtop,
              ENNReal.mul_inv_cancel hW_pos.ne' hW_lt.ne, one_mul, one_mul]]; ring
      _ ≤ B * (W⁻¹ * (W * M₂)) := by gcongr
      _ = B * M₂ := by rw [← mul_assoc W⁻¹, ENNReal.inv_mul_cancel hW_pos.ne' hW_lt.ne, one_mul]
  have hr := ENNReal.rpow_le_rpow hpow_le hinv_pos.le
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le] at hr

/-- Quantitative strong-type $(p, p)$ bound for `dyadicBekolleBonamiMaximal α (ball 0 1)` on
`L^p(ball 0 1, w dA)`. -/
theorem IsDyadicBekolleBonamiBp.lintegral_dyadicBekolleBonamiMaximal_rpow_le
    {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) (hw_meas : Measurable w)
    {f : ℂ → ℝ≥0∞} (hf_meas : Measurable f) :
    ∫⁻ z in ball (0 : ℂ) 1,
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z) ^ p * w z ∂diskArea ≤
      ENNReal.ofReal ((4 : ℝ) ^ p * (p ^ 2 / (p - 1))) *
        (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w) ^ (p / (p - 1)) *
          ∫⁻ z in ball (0 : ℂ) 1, f z ^ p * w z ∂diskArea := by
  obtain ⟨hp, hw_ae, hw_int, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1); have hq : 1 < q := (one_lt_div hp1).mpr (by linarith)
  let σ : ℂ → ℝ≥0∞ := fun u ↦ w u ^ (-1 / (p - 1))
  have hσ_meas : Measurable σ := hw_meas.pow_const _
  have hσ_int : ∫⁻ z in ball (0 : ℂ) 1, σ z ∂diskArea < ∞ :=
    (dyadicSquare_zero_zero α ▸ (lintegral_dyadicSquare_pos_and_lt_top_and_dual hw hw_meas
      (n := 0) (k := 0) one_pos).2.2)
  let g : ℂ → ℝ≥0∞ := weightedDyadicMaximal α σ (fun v ↦ f v * (σ v)⁻¹)
  let h : ℂ → ℝ≥0∞ := fun u ↦ (g u) ^ (p - 1) * (w u)⁻¹
  have hh_meas : Measurable h :=
    ((measurable_weightedDyadicMaximal α σ _).pow_const _).mul hw_meas.inv
  set B := dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w
  have hdom : ∀ z, (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z) ^ p * w z ≤
      B ^ q * ((weightedDyadicMaximal α w h z) ^ q * w z) := fun z ↦ by
    have hd := ENNReal.rpow_le_rpow
      (dyadicBekolleBonamiMaximal_le_weightedDyadicMaximal hw hw_meas f z) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div] at hd; rw [← mul_assoc]; gcongr
  have hdoob₁ := lintegral_weightedDyadicMaximal_rpow_le_doob (α := α) hw_meas hw_int hh_meas hq
  rw [show q / (q - 1) = p by dsimp [q]; field_simp; ring] at hdoob₁
  have hh_ae : (fun z ↦ h z ^ q * w z) =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)]
      fun z ↦ g z ^ p * σ z := by
    filter_upwards [hw_ae] with z hz; dsimp [h, σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (p - 1) * q = p by dsimp [q]; field_simp, ← ENNReal.rpow_neg_one (w z),
      ← ENNReal.rpow_mul, mul_assoc]
    congr 1; nth_rw 2 [← ENNReal.rpow_one (w z)]
    rw [← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne]; congr 1; dsimp [q]; field_simp; ring
  have hdoob₂ := lintegral_weightedDyadicMaximal_rpow_le_doob (α := α)
    (f := fun v ↦ f v * (σ v)⁻¹) hσ_meas hσ_int (hf_meas.mul hσ_meas.inv) hp
  have hf_ae : (fun z ↦ (f z * (σ z)⁻¹) ^ p * σ z) =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)]
      fun z ↦ f z ^ p * w z := by
    filter_upwards [hw_ae] with z hz; dsimp [σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_neg_one (w z ^ _),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
      show -1 / (p - 1) * (-1 * p) + -1 / (p - 1) = 1 by field_simp; ring, ENNReal.rpow_one]
  have hle_c : ENNReal.ofReal (p ^ q) * ENNReal.ofReal (q ^ p) ≤
      ENNReal.ofReal ((4 : ℝ) ^ p * (p ^ 2 / (p - 1))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (doob_const_le_lerner_const hp)
  calc ∫⁻ z in ball (0 : ℂ) 1,
          (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z) ^ p * w z ∂diskArea
      ≤ B ^ q * ∫⁻ z in ball (0 : ℂ) 1, (weightedDyadicMaximal α w h z) ^ q * w z ∂diskArea := by
        rw [← lintegral_const_mul _ (f := fun z ↦ (weightedDyadicMaximal α w h z) ^ q * w z)
          (((measurable_weightedDyadicMaximal α w h).pow_const q).mul hw_meas)]
        exact lintegral_mono hdom
    _ ≤ (ENNReal.ofReal (p ^ q) * ENNReal.ofReal (q ^ p)) * B ^ q *
          ∫⁻ z in ball (0 : ℂ) 1, f z ^ p * w z ∂diskArea := by
        rw [lintegral_congr_ae hh_ae] at hdoob₁
        rw [← lintegral_congr_ae hf_ae]
        exact (mul_le_mul_right (hdoob₁.trans (mul_le_mul_right hdoob₂ _)) _).trans_eq (by ring)
    _ ≤ _ := by gcongr

/-- Lerner's strong-type $(p, p)$ equivalence on the unit disc
: for `1 < p` and measurable `w` with
`0 < ∫⁻ z in ball 0 1, w z ∂diskArea < ∞`, `IsDyadicBekolleBonamiBp α (ball 0 1) p w`
holds if and only if `dyadicBekolleBonamiMaximal α (ball 0 1)` is bounded on
`L^p(ball 0 1, w dA)`. -/
theorem isDyadicBekolleBonamiBp_ball_iff_strongType {α : ℝ} {p : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_pos : 0 < ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea)
    (hw_int : ∫⁻ z in ball (0 : ℂ) 1, w z ∂diskArea < ∞) :
    IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w ↔
      ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (f : ℂ → ℝ≥0∞), Measurable f →
        ∫⁻ z in ball (0 : ℂ) 1,
          (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z) ^ p * w z ∂diskArea ≤
            K * ∫⁻ z in ball (0 : ℂ) 1, f z ^ p * w z ∂diskArea := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun hw ↦ ⟨ENNReal.ofReal ((4 : ℝ) ^ p * (p ^ 2 / (p - 1))) *
      (dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w) ^ (p / (p - 1)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (isDyadicBekolleBonamiBp_iff.mp hw).2.2.2.ne),
    fun _ hf ↦ hw.lintegral_dyadicBekolleBonamiMaximal_rpow_le hw_meas hf⟩, ?_⟩
  rintro ⟨K, hK, hstrong⟩
  rw [isDyadicBekolleBonamiBp_iff_weakType isOpen_ball.measurableSet Subset.rfl hp hw_meas
    hw_pos hw_int]
  refine ⟨K, hK, fun t ht f hf ↦ ?_⟩
  set a := ENNReal.ofReal t; have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  let Et := {z ∈ ball (0 : ℂ) 1 | a < dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z}
  have hEt_meas : MeasurableSet Et := isOpen_ball.measurableSet.inter
    (measurableSet_lt measurable_const
      (measurable_dyadicBekolleBonamiMaximal α isOpen_ball.measurableSet f))
  have hcheb : a ^ p * ∫⁻ z in Et, w z ∂diskArea ≤
      K * ∫⁻ z in ball (0 : ℂ) 1, f z ^ p * w z ∂diskArea :=
    ((lintegral_const_mul _ hw_meas).symm.trans_le ((setLIntegral_mono' hEt_meas fun _ hz ↦
      by have := ENNReal.rpow_le_rpow hz.2.le hp0.le; gcongr).trans
        (lintegral_mono_set fun _ hz ↦ hz.1))).trans (hstrong f hf)
  exact (le_of_eq (by
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ ha0 ENNReal.ofReal_ne_top, neg_add_cancel,
      ENNReal.rpow_zero, one_mul])).trans ((mul_le_mul_right hcheb _).trans_eq (by ring))

end Complex
