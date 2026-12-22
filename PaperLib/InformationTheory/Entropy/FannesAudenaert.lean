module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fannes–Audenaert Inequality and KL Continuity of Shannon and Conditional Entropy

This module establishes the sharp Fannes–Audenaert continuity bound for discrete Shannon entropy
and conditional Shannon entropy on finite alphabets, together with explicit continuity moduli in
terms of Kullback–Leibler divergence:

1. **Discrete total variation distance on finite alphabets (`InformationTheory.pmfTVDist`)**:
   the normalized total variation distance
   $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_{x \in X} |p(x) - q(x)| \in [0, 1]$,
   its metric properties, and its exact bridge `tvDist μ ν = 2 * pmfTVDist μ.toPMF ν.toPMF` to
   Mathlib's signed-measure variation distance `MeasureTheory.tvDist`.
2. **Fannes–Audenaert inequality (Audenaert 2007)**:
   for any two probability distributions $p, q$ on a finite alphabet $X$,
   $$|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le T \log(|X| - 1) + h_2(T),$$
   where $T = d_{\mathrm{TV}}(p, q)$ and $h_2$ is the binary Shannon entropy, together with the
   corresponding probability-measure version for `shannonEntropyReal`.
3. **Continuity under Kullback–Leibler divergence**:
   explicit continuous moduli `shannonEntropyKLModulus` and `condEntropyKLModulus` vanishing at
   $0$, proving quantitative uniform continuity of `shannonEntropyReal` and `condEntropyReal` on
   finite alphabets with respect to `InformationTheory.klDiv`.
4. **Sharpness and continuity witnesses**:
   exact equality in the Fannes–Audenaert bound on `Bool` at total variation $1/4$, and a concrete
   pair of `Bool` probability measures realizing a strictly positive entropy gap under finite
   Kullback–Leibler divergence.

## Main declarations

- `InformationTheory.pmfTVDist`, `InformationTheory.pmfTVDist_def`,
  `InformationTheory.pmfTVDist_self`, `InformationTheory.pmfTVDist_comm`,
  `InformationTheory.pmfTVDist_nonneg`, `InformationTheory.pmfTVDist_le_one`,
  `InformationTheory.pmfTVDist_eq_zero_iff`, `InformationTheory.pmfTVDist_triangle`,
  `InformationTheory.tvDist_eq_sum_abs`,
  `InformationTheory.tvDist_toMeasure_eq_two_mul_pmfTVDist`,
  `InformationTheory.pmfTVDist_toPMF_eq_half_tvDist`.
- `InformationTheory.abs_pmfShannonEntropyReal_sub_le_fannesAudenaert`,
  `InformationTheory.abs_shannonEntropyReal_sub_le_fannesAudenaert`.
- `InformationTheory.shannonEntropyKLModulus`, `InformationTheory.shannonEntropyKLModulus_def`,
  `InformationTheory.shannonEntropyKLModulus_of_lt_two`,
  `InformationTheory.shannonEntropyKLModulus_nonpos`,
  `InformationTheory.shannonEntropyKLModulus_zero`,
  `InformationTheory.shannonEntropyKLModulus_nonneg`,
  `InformationTheory.continuous_shannonEntropyKLModulus`,
  `InformationTheory.tendsto_shannonEntropyKLModulus_zero`,
  `InformationTheory.abs_shannonEntropyReal_sub_le_of_klDiv_le`,
  `InformationTheory.exists_klDiv_le_abs_shannonEntropyReal_sub_le`.
- `InformationTheory.condEntropyKLModulus`, `InformationTheory.condEntropyKLModulus_def`,
  `InformationTheory.condEntropyKLModulus_nonneg`,
  `InformationTheory.continuous_condEntropyKLModulus`,
  `InformationTheory.tendsto_condEntropyKLModulus_zero`,
  `InformationTheory.abs_condEntropyReal_sub_le_of_klDiv_le`,
  `InformationTheory.exists_klDiv_le_abs_condEntropyReal_sub_le`.
- `InformationTheory.exists_pmf_bool_fannesAudenaert_eq`,
  `InformationTheory.exists_measure_bool_klDiv_entropy_gap`.

## References

* Mar Gonzàlez I CatalÃ, Haitz Sáez de Ocáriz Borde, George D. Montañez, Pietro Liò, *The
  Stepwise Informativeness Assumption: When Do Entropy Dynamics Track Reasoning Correctness in
  LLMs?*, arXiv:2604.06192 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Discrete total variation distance on finite alphabets -/

section DiscreteTV

variable {X : Type*}

/-- Normalized discrete total variation distance
$d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_{x \in X} |p(x) - q(x)|$ between probability mass
functions on a finite alphabet `X`. -/
def pmfTVDist [Fintype X] (p q : PMF X) : ℝ :=
  1 / 2 * ∑ x : X, |(p x).toReal - (q x).toReal|

/-- Definitional unfolding of `InformationTheory.pmfTVDist`. -/
lemma pmfTVDist_def [Fintype X] (p q : PMF X) :
    pmfTVDist p q = 1 / 2 * ∑ x : X, |(p x).toReal - (q x).toReal| := rfl

/-- Total variation distance from a distribution to itself vanishes. -/
@[simp, grind =]
theorem pmfTVDist_self [Fintype X] (p : PMF X) : pmfTVDist p p = 0 := by
  simp [pmfTVDist_def]

/-- Discrete total variation distance is symmetric. -/
theorem pmfTVDist_comm [Fintype X] (p q : PMF X) : pmfTVDist p q = pmfTVDist q p := by
  rw [pmfTVDist_def, pmfTVDist_def]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _

/-- Discrete total variation distance is nonnegative. -/
theorem pmfTVDist_nonneg [Fintype X] (p q : PMF X) : 0 ≤ pmfTVDist p q := by
  rw [pmfTVDist_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Normalized discrete total variation distance between probability distributions is at most
`1`. -/
theorem pmfTVDist_le_one [Fintype X] (p q : PMF X) : pmfTVDist p q ≤ 1 := by
  rw [pmfTVDist_def]
  have hsum : ∑ x : X, |(p x).toReal - (q x).toReal| ≤ 2 := by
    calc ∑ x : X, |(p x).toReal - (q x).toReal|
        ≤ ∑ x : X, ((p x).toReal + (q x).toReal) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          calc |(p x).toReal - (q x).toReal|
              ≤ |(p x).toReal| + |(q x).toReal| := abs_sub _ _
            _ = (p x).toReal + (q x).toReal := by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = (∑ x : X, (p x).toReal) + ∑ x : X, (q x).toReal := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [PMF.sum_toReal_eq_one p, PMF.sum_toReal_eq_one q]
      _ = 2 := by norm_num
  linarith

/-- Discrete total variation distance vanishes if and only if the two distributions coincide. -/
@[simp, grind =]
theorem pmfTVDist_eq_zero_iff [Fintype X] (p q : PMF X) : pmfTVDist p q = 0 ↔ p = q := by
  rw [pmfTVDist_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ PMF.ext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  have hx : (p x).toReal = (q x).toReal := sub_eq_zero.mp (abs_eq_zero.mp (h x (Finset.mem_univ x)))
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp hx

/-- Triangle inequality for discrete total variation distance. -/
theorem pmfTVDist_triangle [Fintype X] (p q r : PMF X) :
    pmfTVDist p r ≤ pmfTVDist p q + pmfTVDist q r := by
  rw [pmfTVDist_def, pmfTVDist_def, pmfTVDist_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  exact abs_sub_le _ _ _

private lemma tvDist_restrict_singleton [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : X) :
    tvDist (μ.restrict {x}) (ν.restrict {x}) = |μ.real {x} - ν.real {x}| := by
  rcases le_total (μ {x}) (ν {x}) with hle | hge
  · have hmeas_le : μ.restrict {x} ≤ ν.restrict {x} :=
      Measure.le_intro fun s hs _ ↦ by
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
        by_cases hx : x ∈ s
        · have hsx : s ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
          rw [hsx]; exact hle
        · have hsx : s ∩ {x} = ∅ := Set.inter_singleton_eq_empty.mpr hx
          simp [hsx]
    rw [tvDist_of_le hmeas_le, Measure.real, Measure.real, Measure.real, Measure.real,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      abs_of_nonpos (sub_nonpos.mpr
        ((ENNReal.toReal_le_toReal (measure_ne_top μ {x}) (measure_ne_top ν {x})).mpr hle))]
    ring
  · have hmeas_ge : ν.restrict {x} ≤ μ.restrict {x} :=
      Measure.le_intro fun s hs _ ↦ by
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
        by_cases hx : x ∈ s
        · have hsx : s ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx)
          rw [hsx]; exact hge
        · have hsx : s ∩ {x} = ∅ := Set.inter_singleton_eq_empty.mpr hx
          simp [hsx]
    rw [tvDist_of_ge hmeas_ge, Measure.real, Measure.real, Measure.real, Measure.real,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      abs_of_nonneg (sub_nonneg.mpr
        ((ENNReal.toReal_le_toReal (measure_ne_top ν {x}) (measure_ne_top μ {x})).mpr hge))]

private lemma tvDist_restrict_finset [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Finset X) :
    tvDist (μ.restrict (s : Set X)) (ν.restrict (s : Set X)) =
      ∑ x ∈ s, |μ.real {x} - ν.real {x}| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Finset.sum_insert hx,
      ← tvDist_restrict_add_compl (measurableSet_singleton x),
      Measure.restrict_restrict (measurableSet_singleton x),
      Measure.restrict_restrict (measurableSet_singleton x),
      Measure.restrict_restrict (measurableSet_singleton x).compl,
      Measure.restrict_restrict (measurableSet_singleton x).compl]
    have h1 : ({x} : Set X) ∩ insert x (s : Set X) = {x} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Set.mem_insert x _))
    have h2 : ({x}ᶜ : Set X) ∩ insert x (s : Set X) = (s : Set X) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Finset.mem_coe]
      refine ⟨?_, fun hys ↦ ⟨fun h ↦ hx (h ▸ hys), Or.inr hys⟩⟩
      rintro ⟨hyx, rfl | hys⟩
      · exact absurd rfl hyx
      · exact hys
    rw [h1, h2, tvDist_restrict_singleton, ih]

/-- On a finite measurable singleton space, Mathlib's total variation distance `tvDist μ ν` equals
the $\ell^1$ sum $\sum_{x \in X} |\mu(\{x\}) - \nu(\{x\})|$. -/
theorem tvDist_eq_sum_abs [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∑ x : X, |μ.real {x} - ν.real {x}| := by
  have h := tvDist_restrict_finset μ ν Finset.univ
  simpa using h

/-- Mathlib's `tvDist` between `p.toMeasure` and `q.toMeasure` equals twice `pmfTVDist p q`. -/
theorem tvDist_toMeasure_eq_two_mul_pmfTVDist [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    tvDist p.toMeasure q.toMeasure = 2 * pmfTVDist p q := by
  rw [tvDist_eq_sum_abs, pmfTVDist_def]
  have hterm : ∀ x : X, |p.toMeasure.real {x} - q.toMeasure.real {x}| =
      |(p x).toReal - (q x).toReal| := fun x ↦ by
    rw [Measure.real, Measure.real,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]
  simp_rw [hterm]
  ring

/-- Normalized total variation distance between `μ.toPMF` and `ν.toPMF` equals `tvDist μ ν / 2`. -/
theorem pmfTVDist_toPMF_eq_half_tvDist [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    pmfTVDist μ.toPMF ν.toPMF = tvDist μ ν / 2 := by
  have h := tvDist_toMeasure_eq_two_mul_pmfTVDist μ.toPMF ν.toPMF
  rw [μ.toPMF_toMeasure, ν.toPMF_toMeasure] at h
  linarith

end DiscreteTV

/-! ### Fannes–Audenaert inequality -/

section FannesAudenaertInequality

variable {X : Type*}

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  rcases hb.eq_or_lt with rfl | hb0
  · simp
  have hab : 0 < a + b := add_pos ha0 hb0
  have h1 : a / (a + b) * Real.negMulLog (a + b) ≤ Real.negMulLog a := by
    have hc := Real.concaveOn_negMulLog.2 (show a + b ∈ Set.Ici (0 : ℝ) from hab.le)
      (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
      (div_nonneg ha0.le hab.le) (div_nonneg hb0.le hab.le)
      (by rw [← add_div, div_self hab.ne'])
    have hpt : (a / (a + b)) • (a + b) + (b / (a + b)) • (0 : ℝ) = a := by
      simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hab.ne']
    rw [hpt] at hc
    simpa [smul_eq_mul] using hc
  have h2 : b / (a + b) * Real.negMulLog (a + b) ≤ Real.negMulLog b := by
    have hc := Real.concaveOn_negMulLog.2 (show a + b ∈ Set.Ici (0 : ℝ) from hab.le)
      (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
      (div_nonneg hb0.le hab.le) (div_nonneg ha0.le hab.le)
      (by rw [← add_div, add_comm, div_self hab.ne'])
    have hpt : (b / (a + b)) • (a + b) + (a / (a + b)) • (0 : ℝ) = b := by
      simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hab.ne']
    rw [hpt] at hc
    simpa [smul_eq_mul] using hc
  have hsum : (a / (a + b) + b / (a + b)) * Real.negMulLog (a + b) = Real.negMulLog (a + b) := by
    rw [← add_div, div_self hab.ne', one_mul]
  linarith

private lemma negMulLog_mul_eq {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) :
    Real.negMulLog (ε * u) = ε * Real.negMulLog u + u * Real.negMulLog ε := by
  rcases hε.eq_or_lt with rfl | hε0
  · simp
  rcases hu.eq_or_lt with rfl | hu0
  · simp
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_mul hε0.ne' hu0.ne']
  ring

private lemma negMulLog_increment_anti {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 ≤ δ) :
    Real.negMulLog (b + δ) - Real.negMulLog b ≤ Real.negMulLog (a + δ) - Real.negMulLog a := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hδ.eq_or_lt with rfl | hδ0
  · simp
  have hden : 0 < b + δ - a := by linarith
  set t : ℝ := (b - a) / (b + δ - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlt.le) hden.le
  have h1t : 1 - t = δ / (b + δ - a) := by
    dsimp [t]
    rw [one_sub_div hden.ne']
    congr 1
    ring
  have ht1 : 0 ≤ 1 - t := h1t ▸ div_nonneg hδ0.le hden.le
  have hc1 := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ a from ha)
    (show (0 : ℝ) ≤ b + δ by linarith) ht1 ht0 (sub_add_cancel 1 t)
  have hpt1 : (1 - t) • a + t • (b + δ) = b := by
    simp only [smul_eq_mul]
    rw [h1t]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']
    ring
  rw [hpt1] at hc1
  have hc2 := Real.concaveOn_negMulLog.2 (show (0 : ℝ) ≤ a from ha)
    (show (0 : ℝ) ≤ b + δ by linarith) ht0 ht1 (add_sub_cancel t 1)
  have hpt2 : t • a + (1 - t) • (b + δ) = a + δ := by
    simp only [smul_eq_mul]
    rw [h1t]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']
    ring
  rw [hpt2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  linarith

private lemma negMulLog_sum_increment_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Real.negMulLog ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) - Real.negMulLog (∑ i ∈ s, a i) ≤
      ∑ i ∈ s, (Real.negMulLog (a i + b i) - Real.negMulLog (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha_x : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hb_x : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have ha_s : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : 0 ≤ ∑ i ∈ s, b i :=
      Finset.sum_nonneg fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    have hstep1 := negMulLog_increment_anti ha_x (le_add_of_nonneg_right ha_s) hb_x
    have hstep2 := negMulLog_increment_anti ha_s (le_add_of_nonneg_left (add_nonneg ha_x hb_x)) hb_s
    have htele : Real.negMulLog (a x + ∑ i ∈ s, a i + (b x + ∑ i ∈ s, b i)) -
        Real.negMulLog (a x + ∑ i ∈ s, a i) =
        (Real.negMulLog (a x + ∑ i ∈ s, a i + b x) - Real.negMulLog (a x + ∑ i ∈ s, a i)) +
        (Real.negMulLog (a x + b x + ∑ i ∈ s, a i + ∑ i ∈ s, b i) -
          Real.negMulLog (a x + b x + ∑ i ∈ s, a i)) := by
      ring_nf
    linarith

private lemma sum_negMulLog_le_log_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∑ i ∈ s, u i = 1) :
    ∑ i ∈ s, Real.negMulLog (u i) ≤ Real.log s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hc := Real.concaveOn_negMulLog.le_map_sum
    (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := u)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun i hi ↦ hu0 i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum, hu1, mul_one] at hc
  rw [Real.negMulLog, Real.log_inv] at hc
  have hle := mul_le_mul_of_nonneg_left hc hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hle
  have h1 : (s.card : ℝ) * -((s.card : ℝ)⁻¹ * -Real.log s.card) = Real.log s.card := by
    simp only [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  linarith

private lemma pmfShannonEntropyReal_sub_le_fannesAudenaert_aux [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (p q : PMF X) :
    pmfShannonEntropyReal p - pmfShannonEntropyReal q ≤
      pmfTVDist p q * Real.log ((Fintype.card X : ℝ) - 1) +
        Real.binEntropy (pmfTVDist p q) := by
  classical
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  set ε : ℝ := pmfTVDist p q
  rcases (pmfTVDist_nonneg p q).eq_or_lt with hε0 | hε_pos
  · have hpq : p = q := (pmfTVDist_eq_zero_iff p q).mp hε0.symm
    subst hpq
    simp [ε]
  · let p' : X → ℝ := fun x ↦ (p x).toReal
    let q' : X → ℝ := fun x ↦ (q x).toReal
    let m : X → ℝ := fun x ↦ min (p' x) (q' x)
    let S : Finset X := Finset.univ.filter fun x : X ↦ q' x < p' x
    have hp'_nn : ∀ x, 0 ≤ p' x := fun _ ↦ ENNReal.toReal_nonneg
    have hq'_nn : ∀ x, 0 ≤ q' x := fun _ ↦ ENNReal.toReal_nonneg
    have hm_nn : ∀ x, 0 ≤ m x := fun x ↦ le_min (hp'_nn x) (hq'_nn x)
    have hsplit_abs : ∀ x, |p' x - q' x| = (p' x - m x) + (q' x - m x) := fun x ↦ by
      dsimp [m]
      rcases le_total (p' x) (q' x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    have hsum_diff : ∑ x : X, (p' x - m x) = ∑ x : X, (q' x - m x) := by
      have hp1 : ∑ x : X, p' x = 1 := PMF.sum_toReal_eq_one p
      have hq1 : ∑ x : X, q' x = 1 := PMF.sum_toReal_eq_one q
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
    have hsum_pm : ∑ x : X, (p' x - m x) = ε := by
      have h2ε : 2 * ε = ∑ x : X, |p' x - q' x| := by
        dsimp [ε]; rw [pmfTVDist_def]; ring
      simp_rw [hsplit_abs, Finset.sum_add_distrib] at h2ε
      linarith
    have hsum_qm : ∑ x : X, (q' x - m x) = ε := hsum_diff.symm.trans hsum_pm
    have hsum_m : ∑ x : X, m x = 1 - ε := by
      have hp1 : ∑ x : X, p' x = 1 := PMF.sum_toReal_eq_one p
      rw [Finset.sum_sub_distrib] at hsum_pm; linarith
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hle : ∀ x, p' x ≤ q' x := fun x ↦ by
        by_contra hlt
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_le.mp hlt⟩
        rw [hS_empty] at hxS; exact Finset.notMem_empty x hxS
      have hpm0 : ∀ x, p' x - m x = 0 := fun x ↦ by dsimp [m]; rw [min_eq_left (hle x)]; ring
      have : ε = 0 := by rw [← hsum_pm]; exact Finset.sum_eq_zero fun x _ ↦ hpm0 x
      linarith
    have hS_lt_card : S.card < Fintype.card X := by
      rw [← Finset.card_univ]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, ?_⟩)
      intro hSuniv
      have hlt : ∀ x, q' x < p' x := fun x ↦ by
        have hx : x ∈ S := hSuniv ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      have hsum_lt : ∑ x : X, q' x < ∑ x : X, p' x :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
      have hp1 : ∑ x : X, p' x = 1 := PMF.sum_toReal_eq_one p
      have hq1 : ∑ x : X, q' x = 1 := PMF.sum_toReal_eq_one q
      linarith
    let u : X → ℝ := fun x ↦ (p' x - m x) / ε
    have hu_nn : ∀ x, 0 ≤ u x := fun x ↦ div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hε_pos.le
    have hu_sum_S : ∑ x ∈ S, u x = 1 := by
      have houtside : ∀ x ∉ S, u x = 0 := fun x hx ↦ by
        have hle : p' x ≤ q' x := not_lt.mp fun hlt ↦
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
        dsimp [u, m]; rw [min_eq_left hle]; simp
      have hfull : ∑ x : X, u x = 1 := by
        dsimp [u]; rw [← Finset.sum_div, hsum_pm, div_self hε_pos.ne']
      rw [← hfull]
      exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ houtside x hx
    have hS_bound : ∑ x ∈ S, (Real.negMulLog (p' x) - Real.negMulLog (q' x)) ≤
        ε * Real.log ((Fintype.card X : ℝ) - 1) + Real.negMulLog ε := by
      have hterm : ∀ x ∈ S, Real.negMulLog (p' x) - Real.negMulLog (q' x) ≤
          ε * Real.negMulLog (u x) + u x * Real.negMulLog ε := fun x hx ↦ by
        have hlt : q' x < p' x := (Finset.mem_filter.mp hx).2
        have hm_eq : m x = q' x := min_eq_right hlt.le
        have hp_eq : p' x = m x + ε * u x := by
          dsimp [u]; rw [mul_div_cancel₀ _ hε_pos.ne']; ring
        rw [hp_eq, ← hm_eq, ← negMulLog_mul_eq hε_pos.le (hu_nn x)]
        linarith [negMulLog_add_le (hm_nn x) (mul_nonneg hε_pos.le (hu_nn x))]
      have hcard_le : (S.card : ℝ) ≤ (Fintype.card X : ℝ) - 1 := by
        have hle : S.card ≤ Fintype.card X - 1 := Nat.le_sub_one_of_lt hS_lt_card
        have hle_r : (S.card : ℝ) ≤ ((Fintype.card X - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hle_r
      calc ∑ x ∈ S, (Real.negMulLog (p' x) - Real.negMulLog (q' x))
          ≤ ∑ x ∈ S, (ε * Real.negMulLog (u x) + u x * Real.negMulLog ε) :=
            Finset.sum_le_sum hterm
        _ = ε * (∑ x ∈ S, Real.negMulLog (u x)) + (∑ x ∈ S, u x) * Real.negMulLog ε := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ ε * Real.log S.card + 1 * Real.negMulLog ε := by
            rw [hu_sum_S]
            gcongr
            exact sum_negMulLog_le_log_card S hS_ne u (fun x _ ↦ hu_nn x) hu_sum_S
        _ ≤ ε * Real.log ((Fintype.card X : ℝ) - 1) + Real.negMulLog ε := by
            rw [one_mul]
            gcongr
    let v : X → ℝ := fun x ↦ (q' x - m x) / ε
    have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hε_pos.le
    have hv_sum_Sc : ∑ x ∈ Sᶜ, v x = 1 := by
      have hinside : ∀ x ∈ S, v x = 0 := fun x hx ↦ by
        have hlt : q' x < p' x := (Finset.mem_filter.mp hx).2
        dsimp [v, m]; rw [min_eq_right hlt.le]; simp
      have hfull : ∑ x : X, v x = 1 := by
        dsimp [v]; rw [← Finset.sum_div, hsum_qm, div_self hε_pos.ne']
      rw [← hfull]
      exact Finset.sum_subset (Finset.subset_univ Sᶜ) fun x _ hx ↦
        hinside x (Finset.notMem_compl.mp hx)
    have hSc_bound : ∑ x ∈ Sᶜ, (Real.negMulLog (p' x) - Real.negMulLog (q' x)) ≤
        Real.negMulLog (1 - ε) := by
      have hM_le : ∑ x ∈ Sᶜ, m x ≤ 1 - ε := by
        rw [← hsum_m]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun x _ _ ↦ hm_nn x
      have hM_nn : 0 ≤ ∑ x ∈ Sᶜ, m x := Finset.sum_nonneg fun x _ ↦ hm_nn x
      have hv_sum_eps : ∑ x ∈ Sᶜ, ε * v x = ε := by
        rw [← Finset.mul_sum, hv_sum_Sc, mul_one]
      have hinc1 := negMulLog_sum_increment_le Sᶜ m (fun x ↦ ε * v x)
        (fun x _ ↦ hm_nn x) (fun x _ ↦ mul_nonneg hε_pos.le (hv_nn x))
      rw [hv_sum_eps] at hinc1
      have hinc2 := negMulLog_increment_anti hM_nn hM_le hε_pos.le
      have h1_sub : 1 - ε + ε = 1 := by ring
      rw [h1_sub, Real.negMulLog_one] at hinc2
      have hterm_Sc : ∀ x ∈ Sᶜ, Real.negMulLog (p' x) - Real.negMulLog (q' x) =
          -(Real.negMulLog (m x + ε * v x) - Real.negMulLog (m x)) := fun x hx ↦ by
        have hle : p' x ≤ q' x := not_lt.mp fun hlt ↦
          Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
        have hm_eq : m x = p' x := min_eq_left hle
        have hq_eq : q' x = m x + ε * v x := by
          dsimp [v]; rw [mul_div_cancel₀ _ hε_pos.ne']; ring
        rw [hq_eq, ← hm_eq]; ring
      calc ∑ x ∈ Sᶜ, (Real.negMulLog (p' x) - Real.negMulLog (q' x))
          = ∑ x ∈ Sᶜ, -(Real.negMulLog (m x + ε * v x) - Real.negMulLog (m x)) :=
            Finset.sum_congr rfl hterm_Sc
        _ = -(∑ x ∈ Sᶜ, (Real.negMulLog (m x + ε * v x) - Real.negMulLog (m x))) :=
            Finset.sum_neg_distrib
              (f := fun x ↦ Real.negMulLog (m x + ε * v x) - Real.negMulLog (m x))
        _ ≤ Real.negMulLog (1 - ε) := by linarith
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_sum_compl S, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    dsimp [p', q'] at hS_bound hSc_bound
    linarith

/-- **Fannes–Audenaert inequality (PMF form, Audenaert 2007)**: on any finite alphabet `X`,
$|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le d_{\mathrm{TV}}(p, q) \log(|X| - 1) +
h_2(d_{\mathrm{TV}}(p, q))$. -/
theorem abs_pmfShannonEntropyReal_sub_le_fannesAudenaert [Fintype X] (p q : PMF X) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfTVDist p q * Real.log ((Fintype.card X : ℝ) - 1) +
        Real.binEntropy (pmfTVDist p q) := by
  by_cases hcard : Fintype.card X ≤ 1
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hne : Nonempty X := p.support_nonempty.nonempty
    rcases hne with ⟨x₀⟩
    have hpq : p = q := PMF.ext fun x ↦ by
      rw [Subsingleton.elim x x₀]
      have hp1 : ∑ y : X, (p y).toReal = 1 := PMF.sum_toReal_eq_one p
      have hq1 : ∑ y : X, (q y).toReal = 1 := PMF.sum_toReal_eq_one q
      rw [Fintype.sum_subsingleton _ x₀] at hp1 hq1
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x₀) (q.apply_ne_top x₀)).mp
        (hp1.trans hq1.symm)
    subst hpq
    simp
  · push Not at hcard
    rw [abs_sub_le_iff]
    refine ⟨pmfShannonEntropyReal_sub_le_fannesAudenaert_aux hcard p q, ?_⟩
    rw [pmfTVDist_comm p q]
    exact pmfShannonEntropyReal_sub_le_fannesAudenaert_aux hcard q p

/-- **Fannes–Audenaert inequality (measure form)**: for any two probability measures $\mu, \nu$ on
a finite measurable singleton space $X$,
$|H_{\mathbb{R}}(\mu) - H_{\mathbb{R}}(\nu)| \le \frac{1}{2} d_{\mathrm{TV}}(\mu, \nu)
\log(|X| - 1) + h_2(\frac{1}{2} d_{\mathrm{TV}}(\mu, \nu))$. -/
theorem abs_shannonEntropyReal_sub_le_fannesAudenaert [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    |shannonEntropyReal μ - shannonEntropyReal ν| ≤
      tvDist μ ν / 2 * Real.log ((Fintype.card X : ℝ) - 1) +
        Real.binEntropy (tvDist μ ν / 2) := by
  rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, tvDist_toMeasure_eq_two_mul_pmfTVDist]
  have h2 : 2 * pmfTVDist μ.toPMF ν.toPMF / 2 = pmfTVDist μ.toPMF ν.toPMF := by ring
  rw [h2]
  exact abs_pmfShannonEntropyReal_sub_le_fannesAudenaert μ.toPMF ν.toPMF

end FannesAudenaertInequality

/-! ### Continuity of Shannon and conditional entropy under Kullback–Leibler divergence -/

section KLContinuity

variable {X Y : Type*}

private def fannesAudenaertCurve (d : ℕ) (ε : ℝ) : ℝ :=
  ε * Real.log ((d : ℝ) - 1) + Real.binEntropy ε

private lemma continuous_fannesAudenaertCurve (d : ℕ) : Continuous (fannesAudenaertCurve d) := by
  unfold fannesAudenaertCurve
  exact (continuous_id.mul continuous_const).add Real.binEntropy_continuous

private lemma fannesAudenaertCurve_nonneg {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : 0 ≤ fannesAudenaertCurve d ε := by
  dsimp [fannesAudenaertCurve]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  exact add_nonneg (mul_nonneg hε0 (Real.log_nonneg hd1)) (Real.binEntropy_nonneg hε0 hε1)

private lemma fannesAudenaertCurve_at_one_sub_inv {d : ℕ} (hd : 2 ≤ d) :
    fannesAudenaertCurve d (1 - 1 / (d : ℝ)) = Real.log d := by
  dsimp [fannesAudenaertCurve]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have h1 : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by field_simp [hd_pos.ne']
  rw [h1, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h2 : 1 - ((d : ℝ) - 1) / d = 1 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
  rw [h2, Real.log_div hd1_pos.ne' hd_pos.ne', Real.log_div one_ne_zero hd_pos.ne', Real.log_one]
  field_simp [hd_pos.ne']
  ring

private lemma monotoneOn_fannesAudenaertCurve {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (fannesAudenaertCurve d) (Set.Icc 0 (1 - 1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have h1d_lt1 : 1 - 1 / (d : ℝ) < 1 := by
    have : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 - 1 / (d : ℝ)))
    (continuous_fannesAudenaertCurve d).continuousOn ?_ ?_
  · intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    have hε0 : ε ≠ 0 := hε.1.ne'
    have hε1 : ε ≠ 1 := (hε.2.trans h1d_lt1).ne
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * Real.log ((d : ℝ) - 1))
        (1 * Real.log ((d : ℝ) - 1)) ε := (hasDerivAt_id ε).mul_const _
    exact (hd_lin.add (Real.hasDerivAt_binEntropy hε0 hε1)).differentiableAt.differentiableWithinAt
  · intro ε hε
    rw [interior_Icc, Set.mem_Ioo] at hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans h1d_lt1
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x * Real.log ((d : ℝ) - 1))
        (1 * Real.log ((d : ℝ) - 1)) ε := (hasDerivAt_id ε).mul_const _
    have hsum_deriv : HasDerivAt (fannesAudenaertCurve d)
        (1 * Real.log ((d : ℝ) - 1) + (Real.log (1 - ε) - Real.log ε)) ε :=
      hd_lin.add (Real.hasDerivAt_binEntropy hε0.ne' hε1.ne)
    rw [hsum_deriv.deriv, one_mul]
    have hratio : 1 / ((d : ℝ) - 1) ≤ (1 - ε) / ε := by
      rw [div_le_div_iff₀ hd1_pos hε0]
      have hε_le : ε ≤ 1 - 1 / (d : ℝ) := hε.2.le
      have hmul : ε * d ≤ d - 1 := by
        have := mul_le_mul_of_nonneg_right hε_le hd_pos.le
        have hr : (1 - 1 / (d : ℝ)) * d = d - 1 := by field_simp [hd_pos.ne']
        linarith
      linarith
    have hlog := Real.log_le_log (one_div_pos.mpr hd1_pos) hratio
    rw [Real.log_div one_ne_zero hd1_pos.ne', Real.log_one,
      Real.log_div (sub_pos.mpr hε1).ne' hε0.ne'] at hlog
    linarith

/-- Explicit uniform continuity modulus of Shannon entropy on an alphabet of size `d` with
respect to Kullback–Leibler divergence `klDiv μ ν ≤ ENNReal.ofReal δ`. -/
def shannonEntropyKLModulus (d : ℕ) (δ : ℝ) : ℝ :=
  if d < 2 then 0
  else
    let ε := min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ))
    ε * Real.log ((d : ℝ) - 1) + Real.binEntropy ε

/-- Definitional unfolding of `InformationTheory.shannonEntropyKLModulus`. -/
lemma shannonEntropyKLModulus_def (d : ℕ) (δ : ℝ) :
    shannonEntropyKLModulus d δ =
      if d < 2 then 0
      else
        let ε := min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ))
        ε * Real.log ((d : ℝ) - 1) + Real.binEntropy ε := rfl

/-- On alphabets of size `< 2`, `shannonEntropyKLModulus` vanishes identically. -/
@[simp, grind =]
theorem shannonEntropyKLModulus_of_lt_two {d : ℕ} (hd : d < 2) (δ : ℝ) :
    shannonEntropyKLModulus d δ = 0 := by
  simp [shannonEntropyKLModulus_def, hd]

/-- For `δ ≤ 0`, `shannonEntropyKLModulus d δ` vanishes. -/
theorem shannonEntropyKLModulus_nonpos (d : ℕ) {δ : ℝ} (hδ : δ ≤ 0) :
    shannonEntropyKLModulus d δ = 0 := by
  rw [shannonEntropyKLModulus_def]
  split_ifs with hd
  · rfl
  · push Not at hd
    have hmax : max δ 0 = 0 := max_eq_right hδ
    have hd1 : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
      have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith
    have hmin : min (0 : ℝ) (1 - (d : ℝ)⁻¹) = 0 := min_eq_left (by simpa [one_div] using hd1)
    simp [hmax, hmin]

/-- At `δ = 0`, `shannonEntropyKLModulus d 0` vanishes. -/
@[simp, grind =]
theorem shannonEntropyKLModulus_zero (d : ℕ) : shannonEntropyKLModulus d 0 = 0 :=
  shannonEntropyKLModulus_nonpos d le_rfl

/-- `shannonEntropyKLModulus d δ` is everywhere nonnegative. -/
theorem shannonEntropyKLModulus_nonneg (d : ℕ) (δ : ℝ) : 0 ≤ shannonEntropyKLModulus d δ := by
  rw [shannonEntropyKLModulus_def]
  split_ifs with hd
  · exact le_rfl
  · push Not at hd
    have hd1 : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
      have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith
    have hε0 : 0 ≤ min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ)) :=
      le_min (Real.sqrt_nonneg _) hd1
    have hε1 : min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ)) ≤ 1 :=
      (min_le_right _ _).trans (by linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) d)])
    exact fannesAudenaertCurve_nonneg hd hε0 hε1

/-- `shannonEntropyKLModulus d` is continuous on `ℝ`. -/
theorem continuous_shannonEntropyKLModulus (d : ℕ) : Continuous (shannonEntropyKLModulus d) := by
  have heq : shannonEntropyKLModulus d = fun δ ↦
      if d < 2 then 0
      else fannesAudenaertCurve d (min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ))) := by
    ext δ; rfl
  rw [heq]
  by_cases hd : d < 2
  · simp [hd, continuous_const]
  · simp only [hd, ↓reduceIte]
    refine (continuous_fannesAudenaertCurve d).comp ?_
    exact ((Real.continuous_sqrt.comp ((continuous_id.max continuous_const).div_const 2)).min
      continuous_const)

/-- `shannonEntropyKLModulus d δ → 0` as `δ → 0`. -/
theorem tendsto_shannonEntropyKLModulus_zero (d : ℕ) :
    Tendsto (shannonEntropyKLModulus d) (nhds 0) (nhds 0) := by
  simpa [shannonEntropyKLModulus_zero] using (continuous_shannonEntropyKLModulus d).tendsto 0

/-- **KL continuity of discrete Shannon entropy**: if `klDiv μ ν ≤ ENNReal.ofReal δ` with
`0 ≤ δ`, then
$|H_{\mathbb{R}}(\mu) - H_{\mathbb{R}}(\nu)| \le \mathrm{shannonEntropyKLModulus}(|X|, \delta)$.
-/
theorem abs_shannonEntropyReal_sub_le_of_klDiv_le [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ) (hkl : klDiv μ ν ≤ ENNReal.ofReal δ) :
    |shannonEntropyReal μ - shannonEntropyReal ν| ≤ shannonEntropyKLModulus (Fintype.card X) δ := by
  set d := Fintype.card X
  by_cases hd : d < 2
  · have hne : Nonempty X := nonempty_of_isProbabilityMeasure μ
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases hne with ⟨x₀⟩
    have hμν : μ = ν := by
      rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure]
      congr 1
      refine PMF.ext fun x ↦ ?_
      rw [Subsingleton.elim x x₀]
      have hp1 : ∑ y : X, (μ.toPMF y).toReal = 1 := PMF.sum_toReal_eq_one μ.toPMF
      have hq1 : ∑ y : X, (ν.toPMF y).toReal = 1 := PMF.sum_toReal_eq_one ν.toPMF
      rw [Fintype.sum_subsingleton _ x₀] at hp1 hq1
      exact (ENNReal.toReal_eq_toReal_iff' (μ.toPMF.apply_ne_top x₀) (ν.toPMF.apply_ne_top x₀)).mp
        (hp1.trans hq1.symm)
    subst hμν
    simp [shannonEntropyKLModulus_of_lt_two hd]
  · push Not at hd
    have hfin : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
    have hpinsker := fedotovPinsker_tvDist_le_toReal_klDiv hfin
    have hkl_le : (klDiv μ ν).toReal ≤ δ := by
      have h := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hkl
      rwa [ENNReal.toReal_ofReal hδ] at h
    have htv_sq : (tvDist μ ν / 2) ^ 2 ≤ δ / 2 := by
      have h4 : 0 ≤ 1 / 36 * tvDist μ ν ^ 4 := by positivity
      have h6 : 0 ≤ 1 / 270 * tvDist μ ν ^ 6 := by positivity
      have h8 : 0 ≤ 221 / 340200 * tvDist μ ν ^ 8 := by positivity
      nlinarith
    have htv_sqrt : tvDist μ ν / 2 ≤ Real.sqrt (max δ 0 / 2) := by
      rw [max_eq_left hδ]
      calc tvDist μ ν / 2
          = Real.sqrt ((tvDist μ ν / 2) ^ 2) :=
            (Real.sqrt_sq (div_nonneg tvDist_nonneg (by norm_num))).symm
        _ ≤ Real.sqrt (δ / 2) := Real.sqrt_le_sqrt htv_sq
    have hmod_eq : shannonEntropyKLModulus d δ =
        fannesAudenaertCurve d (min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ))) := by
      rw [shannonEntropyKLModulus_def, ite_eq_right_iff.mpr fun h ↦ by omega]; rfl
    rw [hmod_eq]
    by_cases hbranch : tvDist μ ν / 2 ≤ 1 - 1 / (d : ℝ)
    · have hle_min : tvDist μ ν / 2 ≤ min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ)) :=
        le_min htv_sqrt hbranch
      have hfa : |shannonEntropyReal μ - shannonEntropyReal ν| ≤
          fannesAudenaertCurve d (tvDist μ ν / 2) :=
        abs_shannonEntropyReal_sub_le_fannesAudenaert μ ν
      have h0_le_d : 0 ≤ 1 - 1 / (d : ℝ) :=
        (div_nonneg tvDist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).trans hbranch
      exact hfa.trans ((monotoneOn_fannesAudenaertCurve hd)
        ⟨div_nonneg tvDist_nonneg (by norm_num), hbranch⟩
        ⟨le_min (Real.sqrt_nonneg _) h0_le_d, min_le_right _ _⟩
        hle_min)
    · push Not at hbranch
      have hmin : min (Real.sqrt (max δ 0 / 2)) (1 - 1 / (d : ℝ)) = 1 - 1 / (d : ℝ) :=
        min_eq_right (hbranch.le.trans htv_sqrt)
      rw [hmin, fannesAudenaertCurve_at_one_sub_inv hd]
      have hμ0 := shannonEntropyReal_nonneg μ
      have hν0 := shannonEntropyReal_nonneg ν
      have hμ1 := shannonEntropyReal_le_log_card μ
      have hν1 := shannonEntropyReal_le_log_card ν
      rw [abs_sub_le_iff]
      constructor <;> linarith

/-- **Uniform KL continuity of discrete Shannon entropy ($\varepsilon$–$\delta$ form)**: for every
$\varepsilon > 0$ on a finite measurable singleton space $X$, there exists $\delta > 0$ such that
$D(\mu \Vert \nu) \le \delta$ implies $|H_{\mathbb{R}}(\mu) - H_{\mathbb{R}}(\nu)| \le \varepsilon$.
-/
theorem exists_klDiv_le_abs_shannonEntropyReal_sub_le (X : Type*) [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      klDiv μ ν ≤ ENNReal.ofReal δ → |shannonEntropyReal μ - shannonEntropyReal ν| ≤ ε := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.1
    (tendsto_shannonEntropyKLModulus_zero (Fintype.card X)) ε hε
  refine ⟨r / 2, half_pos hr_pos, fun μ ν _ _ hkl ↦ ?_⟩
  have hmod := hr (x := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
  rw [Real.dist_eq, sub_zero] at hmod
  exact (abs_shannonEntropyReal_sub_le_of_klDiv_le (half_pos hr_pos).le hkl).trans
    ((le_abs_self _).trans hmod.le)

/-- Explicit uniform continuity modulus of conditional Shannon entropy on `X × Y` with
respect to joint Kullback–Leibler divergence `klDiv ρ σ ≤ ENNReal.ofReal δ`. -/
def condEntropyKLModulus (dX dY : ℕ) (δ : ℝ) : ℝ :=
  shannonEntropyKLModulus (dX * dY) δ + shannonEntropyKLModulus dY δ

/-- Definitional unfolding of `InformationTheory.condEntropyKLModulus`. -/
lemma condEntropyKLModulus_def (dX dY : ℕ) (δ : ℝ) :
    condEntropyKLModulus dX dY δ =
      shannonEntropyKLModulus (dX * dY) δ + shannonEntropyKLModulus dY δ := rfl

/-- `condEntropyKLModulus dX dY δ` is everywhere nonnegative. -/
theorem condEntropyKLModulus_nonneg (dX dY : ℕ) (δ : ℝ) : 0 ≤ condEntropyKLModulus dX dY δ :=
  add_nonneg (shannonEntropyKLModulus_nonneg (dX * dY) δ) (shannonEntropyKLModulus_nonneg dY δ)

/-- `condEntropyKLModulus dX dY` is continuous on `ℝ`. -/
theorem continuous_condEntropyKLModulus (dX dY : ℕ) : Continuous (condEntropyKLModulus dX dY) :=
  (continuous_shannonEntropyKLModulus (dX * dY)).add (continuous_shannonEntropyKLModulus dY)

/-- `condEntropyKLModulus dX dY δ → 0` as `δ → 0`. -/
theorem tendsto_condEntropyKLModulus_zero (dX dY : ℕ) :
    Tendsto (condEntropyKLModulus dX dY) (nhds 0) (nhds 0) := by
  have heq : condEntropyKLModulus dX dY = fun δ ↦
      shannonEntropyKLModulus (dX * dY) δ + shannonEntropyKLModulus dY δ := rfl
  rw [heq]
  simpa using
    (tendsto_shannonEntropyKLModulus_zero (dX * dY)).add (tendsto_shannonEntropyKLModulus_zero dY)

/-- **KL continuity of conditional Shannon entropy**: if `klDiv ρ σ ≤ ENNReal.ofReal δ` with
`0 ≤ δ`, then
$|H_{\mathrm{cond}}(\rho) - H_{\mathrm{cond}}(\sigma)| \le \mathrm{condEntropyKLModulus}(|X|, |Y|,
\delta)$. -/
theorem abs_condEntropyReal_sub_le_of_klDiv_le [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Measure (X × Y)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] {δ : ℝ}
    (hδ : 0 ≤ δ) (hkl : klDiv ρ σ ≤ ENNReal.ofReal δ) :
    |condEntropyReal ρ - condEntropyReal σ| ≤
      condEntropyKLModulus (Fintype.card X) (Fintype.card Y) δ := by
  have hρ := shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  have hσ := shannonEntropyReal_eq_snd_add_condEntropyReal σ
  have hdiff : condEntropyReal ρ - condEntropyReal σ =
      (shannonEntropyReal ρ - shannonEntropyReal σ) -
        (shannonEntropyReal ρ.snd - shannonEntropyReal σ.snd) := by linarith
  have hjoint := abs_shannonEntropyReal_sub_le_of_klDiv_le hδ hkl
  rw [Fintype.card_prod] at hjoint
  have hsnd_kl : klDiv ρ.snd σ.snd ≤ ENNReal.ofReal δ :=
    (klDiv_map_le (μ := ρ) (ν := σ) measurable_snd).trans hkl
  have hsnd := abs_shannonEntropyReal_sub_le_of_klDiv_le hδ hsnd_kl
  rw [hdiff, condEntropyKLModulus_def]
  exact (abs_sub _ _).trans (add_le_add hjoint hsnd)

/-- **Uniform KL continuity of conditional Shannon entropy ($\varepsilon$–$\delta$ form)**: for
every $\varepsilon > 0$ on finite measurable singleton spaces $X, Y$, there exists $\delta > 0$ such
that $D(\rho \Vert \sigma) \le \delta$ implies
$|H_{\mathrm{cond}}(\rho) - H_{\mathrm{cond}}(\sigma)| \le \varepsilon$. -/
theorem exists_klDiv_le_abs_condEntropyReal_sub_le (X Y : Type*) [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ρ σ : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ],
      klDiv ρ σ ≤ ENNReal.ofReal δ → |condEntropyReal ρ - condEntropyReal σ| ≤ ε := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.1
    (tendsto_condEntropyKLModulus_zero (Fintype.card X) (Fintype.card Y)) ε hε
  refine ⟨r / 2, half_pos hr_pos, fun ρ σ _ _ hkl ↦ ?_⟩
  have hmod := hr (x := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith)
  rw [Real.dist_eq, sub_zero] at hmod
  exact (abs_condEntropyReal_sub_le_of_klDiv_le (half_pos hr_pos).le hkl).trans
    ((le_abs_self _).trans hmod.le)

end KLContinuity

/-! ### Sharpness and continuity witnesses on `Bool` -/

section Witnesses

private def boolBiasedPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦
      if b then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add,
      ENNReal.coe_eq_one]
    norm_num)

private lemma boolBiasedPMF_true : boolBiasedPMF true = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp [boolBiasedPMF]

private lemma boolBiasedPMF_false : boolBiasedPMF false = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp [boolBiasedPMF]

private lemma pmfTVDist_pure_boolBiased : pmfTVDist (PMF.pure true) boolBiasedPMF = 1 / 4 := by
  rw [pmfTVDist_def, Fintype.sum_bool, boolBiasedPMF_true, boolBiasedPMF_false]
  simp only [PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_one,
    ENNReal.toReal_zero, ENNReal.coe_toReal]
  norm_num

private lemma pmfShannonEntropyReal_boolBiased :
    pmfShannonEntropyReal boolBiasedPMF = Real.binEntropy (1 / 4) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, boolBiasedPMF_true, boolBiasedPMF_false,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [ENNReal.coe_toReal]
  norm_num [add_comm]

private lemma klDiv_pure_boolBiased_le_one :
    klDiv (PMF.pure true).toMeasure boolBiasedPMF.toMeasure ≤ ENNReal.ofReal 1 := by
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv (PMF.pure true) boolBiasedPMF
  rw [pmfCrossEntropy_pure_left, boolBiasedPMF_true, pmfShannonEntropy_pure, zero_add] at hce
  rw [← hce]
  have h34_ne : (((3 / 4 : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by simp
  have h34_top : (((3 / 4 : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := ENNReal.coe_ne_top
  rw [ENNReal.log_pos_real h34_ne h34_top, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle : Real.exp (-1) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      _ ≤ 3 / 4 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos (-1)) hle
  rw [Real.log_exp] at hlog
  simp only [ENNReal.coe_toReal]
  norm_num at hlog ⊢
  linarith

/-- **Sharpness witness for the Fannes–Audenaert inequality**: on `Bool`, `PMF.pure true` and
the biased Bernoulli distribution $(3/4, 1/4)$ have normalized total variation $1/4$ and achieve
exact equality in `abs_pmfShannonEntropyReal_sub_le_fannesAudenaert`. -/
theorem exists_pmf_bool_fannesAudenaert_eq :
    ∃ p q : PMF Bool,
      pmfTVDist p q = 1 / 4 ∧
      |pmfShannonEntropyReal p - pmfShannonEntropyReal q| =
        pmfTVDist p q * Real.log ((Fintype.card Bool : ℝ) - 1) +
          Real.binEntropy (pmfTVDist p q) := by
  refine ⟨PMF.pure true, boolBiasedPMF, pmfTVDist_pure_boolBiased, ?_⟩
  rw [pmfTVDist_pure_boolBiased, pmfShannonEntropyReal_pure, pmfShannonEntropyReal_boolBiased,
    Fintype.card_bool]
  have hnn : 0 ≤ Real.binEntropy (1 / 4) := Real.binEntropy_nonneg (by norm_num) (by norm_num)
  norm_num [abs_of_nonneg hnn]

/-- **Non-trivial KL continuity witness**: on `Bool`, `Measure.dirac true` and the $(3/4, 1/4)$
Bernoulli measure have positive total variation, finite Kullback–Leibler divergence bounded by `1`,
and strictly positive Shannon entropy difference bounded by `shannonEntropyKLModulus 2 1`. -/
theorem exists_measure_bool_klDiv_entropy_gap :
    ∃ (μ ν : Measure Bool) (δ : ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < δ ∧ 0 < tvDist μ ν ∧
      klDiv μ ν ≤ ENNReal.ofReal δ ∧
      0 < |shannonEntropyReal μ - shannonEntropyReal ν| ∧
      |shannonEntropyReal μ - shannonEntropyReal ν| ≤
        shannonEntropyKLModulus (Fintype.card Bool) δ := by
  refine ⟨(PMF.pure true).toMeasure, boolBiasedPMF.toMeasure, 1,
    inferInstance, inferInstance, zero_lt_one, ?_, klDiv_pure_boolBiased_le_one, ?_,
    abs_shannonEntropyReal_sub_le_of_klDiv_le zero_le_one klDiv_pure_boolBiased_le_one⟩
  · rw [tvDist_toMeasure_eq_two_mul_pmfTVDist, pmfTVDist_pure_boolBiased]
    norm_num
  · rw [shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_pure,
      pmfShannonEntropyReal_boolBiased, zero_sub, abs_neg]
    have hpos : 0 < Real.binEntropy (1 / 4) := Real.binEntropy_pos (by norm_num) (by norm_num)
    rwa [abs_of_pos hpos]

end Witnesses

end InformationTheory
