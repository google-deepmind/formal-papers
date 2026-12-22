module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Moments.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Maximal Exponential Markov, Bennett, and Bernstein Inequalities

This module develops maximal concentration inequalities for partial sums of mutually independent
centered real random variables, following the classical first-exceedance decomposition of
Einmahl and Mason (1996, *Ann. Probab.* 24(3), 1388–1407, Lemma 2.2):

- **Maximal exponential Markov inequality**: for mutually independent centered integrable random
  variables `(X i)_{i < n}` with finite exponential moments at `lam ≥ 0` and any threshold `t : ℝ`,
  `μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
    Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam`,
  together with the strict-threshold counterpart (`t < ∑ i ∈ Finset.range k, X i ω`).
- **One-sided maximal Bennett and Bernstein inequalities**: combining the maximal exponential
  Markov inequality with `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_bennettPhi` and
  `ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein` yields maximal Bennett bounds for
  positive total variance `v = ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ > 0`, zero-variance
  vanishing when `v = 0` and `0 < t`, and one-sided maximal Bernstein bounds uniformly covering
  both `v > 0` and `v = 0` as well as relaxed variance upper bounds `v ≤ V`.
- **Two-sided maximal Bernstein inequality (Einmahl–Mason Lemma 2.2)**: for mutually independent
  centered a.e.-measurable variables with `|X i| ≤ M` a.e. (`0 < M`) and `0 < t`,
  `μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
    2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t))`,
  together with relaxed-variance, `ENNReal`-valued (`μ`), and `Finset.sup'` (`1 ≤ n`)
  reformulations, and a nontrivial infinite i.i.d. Rademacher witness.

All results are proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_ge_le_exp_mul_mgf`,
  `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_gt_le_exp_mul_mgf`: maximal exponential
  Markov inequalities for partial sums of independent centered random variables.
- `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_ge_le_exp_bennettRate`,
  `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_gt_le_exp_bennettRate`: one-sided
  maximal Bennett concentration inequalities.
- `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_gt_eq_zero_of_sum_integral_sq_eq_zero`,
  `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_gt_le_exp_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_max_partialSum_gt_le_exp_bernstein_of_le`: one-sided
  maximal Bernstein inequalities and zero-variance companion.
- `ProbabilityTheory.iIndepFun.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le`,
  `ProbabilityTheory.iIndepFun.measure_max_abs_partialSum_gt_le_ofReal`,
  `ProbabilityTheory.iIndepFun.measure_max_abs_partialSum_gt_le_ofReal_of_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sup'_abs_partialSum_gt_le_two_mul_exp_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_sup'_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le`:
  two-sided maximal Bernstein inequalities (Einmahl–Mason Lemma 2.2) in `μ.real`, `μ`, and
  `Finset.sup'` forms.
- `ProbabilityTheory.exists_nontrivial_maximalBernstein_witness`: non-vacuity witness on an
  infinite product of Rademacher laws.

## References

* Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star
  Discrepancy of Double-Infinite Matrices*, arXiv:2305.04686 (2023) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

namespace iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### Private helpers for the first-exceedance decomposition -/

private lemma sum_filter_lt_eq_sum_range (f : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f i.val = ∑ i ∈ Finset.range k, f i := by
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    exact ⟨⟨j, hjk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
  · intro _ _
    rfl

private lemma sum_subtype_ite_lt_eq_sum_range (f : ℕ → ℝ) {n k j : ℕ}
    (hjk : j ≤ k) (hk : k ≤ n) :
    ∑ i : {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k)},
      (if i.val.val < j then f i.val.val else 0) = ∑ i ∈ Finset.range j, f i := by
  have h1 :
      (∑ i : {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k)},
        if i.val.val < j then f i.val.val else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        if i.val < j then f i.val else 0 := by
    exact Finset.sum_coe_sort (Finset.univ.filter (fun i : Fin n ↦ i.val < k))
      (fun i : Fin n ↦ if i.val < j then f i.val else 0)
  rw [h1, ← Finset.sum_filter, Finset.filter_filter]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ i.val < j) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h ↦ lt_of_lt_of_le h hjk
  rw [hfilt]
  exact sum_filter_lt_eq_sum_range f (hjk.trans hk)

private lemma set_exists_partialSum_ge_eq_biUnion (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} =
      ⋃ k ∈ Finset.Icc 1 n,
        {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
          t ≤ ∑ i ∈ Finset.range k, X i ω} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, htk⟩
    let s : Finset ℕ := (Finset.Icc 1 n).filter (fun m ↦ t ≤ ∑ i ∈ Finset.range m, X i ω)
    have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, htk⟩⟩
    let k₀ : ℕ := s.min' hs
    have hk₀_mem : k₀ ∈ s := Finset.min'_mem s hs
    have hk₀_Icc : k₀ ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_ge : t ≤ ∑ i ∈ Finset.range k₀, X i ω := (Finset.mem_filter.mp hk₀_mem).2
    refine ⟨k₀, hk₀_Icc, ⟨fun j hj ↦ ?_, hk₀_ge⟩⟩
    by_contra hnot
    push Not at hnot
    have hj_Icc : j ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      have h1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have h2 : j < k₀ := (Finset.mem_Ico.mp hj).2
      have h3 : k₀ ≤ n := (Finset.mem_Icc.mp hk₀_Icc).2
      exact ⟨h1, h2.le.trans h3⟩
    have hj_s : j ∈ s := Finset.mem_filter.mpr ⟨hj_Icc, hnot⟩
    exact not_le.mpr (Finset.mem_Ico.mp hj).2 (Finset.min'_le s j hj_s)
  · rintro ⟨k, hk, ⟨_, htk⟩⟩
    exact ⟨k, hk, htk⟩

private lemma pairwiseDisjoint_firstExceedance_ge (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint (fun k ↦
      {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
        t ≤ ∑ i ∈ Finset.range k, X i ω}) := by
  intro k₁ hk₁ k₂ hk₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω hω₁ hω₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : k₁ ∈ Finset.Ico 1 k₂ :=
      Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₁).1, hlt⟩
    exact not_lt.mpr hω₁.2 (hω₂.1 k₁ hmem)
  · have hmem : k₂ ∈ Finset.Ico 1 k₁ :=
      Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk₂).1, hgt⟩
    exact not_lt.mpr hω₂.2 (hω₁.1 k₂ hmem)

private lemma sum_indicator_le_of_pairwiseDisjoint {ι : Type*} (s : Finset ι)
    (A : ι → Set Ω) (hdisj : (s : Set ι).PairwiseDisjoint A) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (ω : Ω) :
    ∑ k ∈ s, (A k).indicator f ω ≤ f ω := by
  classical
  by_cases hex : ∃ k ∈ s, ω ∈ A k
  · rcases hex with ⟨k₀, hk₀, hωk₀⟩
    have hsum : ∑ k ∈ s, (A k).indicator f ω = (A k₀).indicator f ω := by
      refine Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) (fun h ↦ absurd hk₀ h)
      have hnot : ω ∉ A k := fun hωk ↦
        Set.disjoint_left.mp (hdisj hk₀ hk hne.symm) hωk₀ hωk
      exact Set.indicator_of_notMem hnot f
    rw [hsum, Set.indicator_of_mem hωk₀]
  · push Not at hex
    have hsum : ∑ k ∈ s, (A k).indicator f ω = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) f
    rw [hsum]
    exact hf ω

private lemma firstExceedance_exp_bound
    (h_indep : iIndepFun X μ) {n k : ℕ} {lam t : ℝ} (hkn : k ≤ n)
    (hmeas : ∀ i < n, Measurable (X i))
    (hX : ∀ i < n, Integrable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hlam : 0 ≤ lam)
    (h_exp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ)
    (hAk_meas : MeasurableSet {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
      t ≤ ∑ i ∈ Finset.range k, X i ω}) :
    Real.exp (lam * t) * μ.real {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
        t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      ∫ ω, ({ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
        t ≤ ∑ i ∈ Finset.range k, X i ω}).indicator
          (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω ∂μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun i ↦ X i.val
  have hY_indep : iIndepFun Y μ := h_indep.precomp Fin.val_injective
  have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i ↦ hmeas i.val i.isLt
  have hY_int : ∀ i : Fin n, Integrable (Y i) μ := fun i ↦ hX i.val i.isLt
  have hY_mean : ∀ i : Fin n, μ[Y i] = 0 := fun i ↦ hmean i.val i.isLt
  have hY_exp : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (lam * Y i ω)) μ :=
    fun i ↦ h_exp i.val i.isLt
  set Ak : Set Ω :=
    {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
      t ≤ ∑ i ∈ Finset.range k, X i ω}
  let Sk : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  let Tk : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k)
  let prefixSum : ℕ → (Sk → ℝ) → ℝ := fun j u ↦
    ∑ i : Sk, if i.val.val < j then u i else 0
  have hprefix_meas : ∀ j : ℕ, Measurable (prefixSum j) := fun j ↦ by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    by_cases h : i.val.val < j
    · simpa [h] using measurable_pi_apply i
    · simp [h]
  let Bk : Set (Sk → ℝ) :=
    (⋂ j ∈ Finset.Ico 1 k, (prefixSum j) ⁻¹' Set.Iio t) ∩ (prefixSum k) ⁻¹' Set.Ici t
  have hBk_meas : MeasurableSet Bk :=
    (Finset.measurableSet_biInter (Finset.Ico 1 k) fun j _ ↦
      (hprefix_meas j) measurableSet_Iio).inter ((hprefix_meas k) measurableSet_Ici)
  let φ : (Sk → ℝ) → ℝ := Bk.indicator (fun u ↦ Real.exp (lam * prefixSum k u))
  let ψ : (Tk → ℝ) → ℝ := fun v ↦ Real.exp (lam * ∑ i : Tk, v i)
  have hφ_meas : Measurable φ :=
    ((hprefix_meas k).const_mul lam).exp.indicator hBk_meas
  have hψ_meas : Measurable ψ :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul lam).exp
  let U : Ω → (Sk → ℝ) := fun ω i ↦ Y i.val ω
  let V : Ω → (Tk → ℝ) := fun ω i ↦ Y i.val ω
  have hU_meas : Measurable U := Measurable.of_eval fun i ↦ hY_meas i.val
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hY_meas i.val
  have hUV : U ⟂ᵢ[μ] V :=
    hY_indep.indepFun_finset Sk Tk (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1) hY_meas
  have hφψ_indep : (φ ∘ U) ⟂ᵢ[μ] (ψ ∘ V) := hUV.comp hφ_meas hψ_meas
  have hprefix_U : ∀ j ≤ k, ∀ ω, prefixSum j (U ω) = ∑ i ∈ Finset.range j, X i ω :=
    fun j hjk ω ↦ sum_subtype_ite_lt_eq_sum_range (fun i ↦ X i ω) hjk hkn
  have hU_pre : ∀ ω, U ω ∈ Bk ↔ ω ∈ Ak := by
    intro ω
    simp only [Bk, Ak, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Iio, Set.mem_Ici, Set.mem_ofPred_eq]
    refine and_congr ?_ (by rw [hprefix_U k le_rfl ω])
    refine forall₂_congr fun j hj ↦ ?_
    rw [hprefix_U j (Finset.mem_Ico.mp hj).2.le ω]
  have hφU : ∀ ω, (φ ∘ U) ω =
      Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω := by
    intro ω
    by_cases hω : ω ∈ Ak
    · have hUω : U ω ∈ Bk := (hU_pre ω).mpr hω
      simp [Function.comp_apply, φ, hUω, hω, hprefix_U k le_rfl ω]
    · have hUω : U ω ∉ Bk := mt (hU_pre ω).mp hω
      simp [Function.comp_apply, φ, hUω, hω]
  have hψV : ∀ ω, (ψ ∘ V) ω = Real.exp (lam * ∑ i ∈ Tk, Y i ω) := by
    intro ω
    simp only [Function.comp_apply, ψ, V]
    congr 2
    exact Finset.sum_coe_sort Tk (fun i ↦ Y i ω)
  have hprod_eq : ∀ ω, (φ ∘ U) ω * (ψ ∘ V) ω =
      Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω := by
    intro ω
    rw [hφU ω, hψV ω]
    by_cases hω : ω ∈ Ak
    · simp only [Set.indicator_of_mem hω, ← Real.exp_add, ← mul_add]
      congr 2
      have hSk : ∑ i ∈ Finset.range k, X i ω = ∑ i ∈ Sk, Y i ω :=
        (sum_filter_lt_eq_sum_range (fun i ↦ X i ω) hkn).symm
      rw [hSk, Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n
    · simp [Set.indicator_of_notMem hω]
  have hfactor :
      ∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω ∂μ =
        (∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ) *
          (∫ ω, Real.exp (lam * ∑ i ∈ Tk, Y i ω) ∂μ) := by
    calc
      ∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω ∂μ
        = ∫ ω, (φ ∘ U) ω * (ψ ∘ V) ω ∂μ := by simp_rw [← hprod_eq]
      _ = (∫ ω, (φ ∘ U) ω ∂μ) * (∫ ω, (ψ ∘ V) ω ∂μ) :=
          hφψ_indep.integral_fun_mul_eq_mul_integral
            (hφ_meas.comp hU_meas).aestronglyMeasurable
            (hψ_meas.comp hV_meas).aestronglyMeasurable
      _ = (∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ) *
            (∫ ω, Real.exp (lam * ∑ i ∈ Tk, Y i ω) ∂μ) := by
          simp_rw [hφU, hψV]
  have hRk_int : Integrable (fun ω ↦ ∑ i ∈ Tk, Y i ω) μ :=
    integrable_finsetSum Tk fun i _ ↦ hY_int i
  have hRk_exp_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ Tk, Y i ω)) μ := by
    have h := hY_indep.integrable_exp_mul_sum hY_meas (s := Tk) (t := lam) fun i _ ↦ hY_exp i
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  have hRk_ge_one : 1 ≤ ∫ ω, Real.exp (lam * ∑ i ∈ Tk, Y i ω) ∂μ := by
    have hlin_int : Integrable (fun ω ↦ 1 + lam * ∑ i ∈ Tk, Y i ω) μ :=
      (integrable_const (1 : ℝ)).add (hRk_int.const_mul lam)
    have hle : ∫ ω, (1 + lam * ∑ i ∈ Tk, Y i ω) ∂μ ≤
        ∫ ω, Real.exp (lam * ∑ i ∈ Tk, Y i ω) ∂μ :=
      integral_mono hlin_int hRk_exp_int fun ω ↦ by
        linarith [Real.add_one_le_exp (lam * ∑ i ∈ Tk, Y i ω)]
    have hval : ∫ ω, (1 + lam * ∑ i ∈ Tk, Y i ω) ∂μ = 1 := by
      rw [integral_add (integrable_const 1) (hRk_int.const_mul lam), integral_const_mul,
        integral_finsetSum Tk fun i _ ↦ hY_int i]
      simp [hY_mean]
    linarith
  have hSk_exp_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) μ := by
    have h := hY_indep.integrable_exp_mul_sum hY_meas (s := Sk) (t := lam) fun i _ ↦ hY_exp i
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_apply]
    rw [sum_filter_lt_eq_sum_range (fun i ↦ X i ω) hkn]
  have hfirst_ge : Real.exp (lam * t) * μ.real Ak ≤
      ∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ := by
    have hconst : Real.exp (lam * t) * μ.real Ak =
        ∫ ω, Ak.indicator (fun _ ↦ Real.exp (lam * t)) ω ∂μ := by
      rw [integral_indicator_const _ hAk_meas, smul_eq_mul, mul_comm]
    rw [hconst]
    refine integral_mono ((integrable_const _).indicator hAk_meas)
      (hSk_exp_int.indicator hAk_meas) fun ω ↦ ?_
    by_cases hω : ω ∈ Ak
    · simp only [Set.indicator_of_mem hω]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 hlam)
    · simp [Set.indicator_of_notMem hω]
  have hfirst_nonneg :
      0 ≤ ∫ ω, Ak.indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
  rw [hfactor]
  calc
    Real.exp (lam * t) * μ.real Ak
      ≤ (∫ ω, Ak.indicator
          (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ) * 1 := by
        linarith
    _ ≤ (∫ ω, Ak.indicator
          (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range k, X i ω)) ω ∂μ) *
          (∫ ω, Real.exp (lam * ∑ i ∈ Tk, Y i ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hRk_ge_one hfirst_nonneg

private theorem measureReal_max_partialSum_ge_le_exp_mul_mgf_of_measurable
    (h_indep : iIndepFun X μ) {n : ℕ} {lam t : ℝ}
    (hmeas : ∀ i < n, Measurable (X i))
    (hX : ∀ i < n, Integrable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hlam : 0 ≤ lam)
    (h_exp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : Fin n → Ω → ℝ := fun i ↦ X i.val
  have hY_indep : iIndepFun Y μ := h_indep.precomp Fin.val_injective
  have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i ↦ hmeas i.val i.isLt
  have hY_exp : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (lam * Y i ω)) μ :=
    fun i ↦ h_exp i.val i.isLt
  let A : ℕ → Set Ω := fun k ↦
    {ω | (∀ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range j, X i ω < t) ∧
      t ≤ ∑ i ∈ Finset.range k, X i ω}
  have hS_meas : ∀ k ≤ n, Measurable (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) := fun k hk ↦
    Finset.measurable_sum (Finset.range k) fun i hi ↦
      hmeas i ((Finset.mem_range.mp hi).trans_le hk)
  have hA_meas : ∀ k ∈ Finset.Icc 1 n, MeasurableSet (A k) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hA_eq : A k =
        (⋂ j ∈ Finset.Ico 1 k, (fun ω ↦ ∑ i ∈ Finset.range j, X i ω) ⁻¹' Set.Iio t) ∩
          (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) ⁻¹' Set.Ici t := by
      ext ω
      simp [A]
    rw [hA_eq]
    refine (Finset.measurableSet_biInter (Finset.Ico 1 k) fun j hj ↦ ?_).inter
      ((hS_meas k hkn) measurableSet_Ici)
    exact (hS_meas j ((Finset.mem_Ico.mp hj).2.le.trans hkn)) measurableSet_Iio
  have hSn_exp_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) μ := by
    have h := hY_indep.integrable_exp_mul_sum hY_meas (s := Finset.univ)
      (t := lam) fun i _ ↦ hY_exp i
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_apply, Y]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
  have hdisj := pairwiseDisjoint_firstExceedance_ge X n t
  have hmul_le :
      Real.exp (lam * t) * μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
        mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam := by
    rw [set_exists_partialSum_ge_eq_biUnion X n t,
      measureReal_biUnion_finset hdisj hA_meas, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc 1 n, Real.exp (lam * t) * μ.real (A k)
        ≤ ∑ k ∈ Finset.Icc 1 n,
            ∫ ω, (A k).indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω ∂μ :=
          Finset.sum_le_sum fun k hk ↦
            firstExceedance_exp_bound h_indep (Finset.mem_Icc.mp hk).2 hmeas hX hmean hlam h_exp
              (hA_meas k hk)
      _ = ∫ ω, ∑ k ∈ Finset.Icc 1 n,
            (A k).indicator (fun ω ↦ Real.exp (lam * ∑ i ∈ Finset.range n, X i ω)) ω ∂μ :=
          (integral_finsetSum (Finset.Icc 1 n) fun k hk ↦
            hSn_exp_int.indicator (hA_meas k hk)).symm
      _ ≤ ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range n, X i ω) ∂μ :=
          integral_mono (integrable_finsetSum _ fun k hk ↦ hSn_exp_int.indicator (hA_meas k hk))
            hSn_exp_int fun ω ↦
              sum_indicator_le_of_pairwiseDisjoint (Finset.Icc 1 n) A hdisj
                (fun _ ↦ (Real.exp_pos _).le) ω
      _ = mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam := rfl
  have hpos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hcancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω}
      = Real.exp (-lam * t) *
          (Real.exp (lam * t) *
            μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω}) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam :=
        mul_le_mul_of_nonneg_left hmul_le hpos.le

private lemma exp_neg_bernstein_le_of_le {M v V t : ℝ} (hM : 0 < M) (hv : 0 ≤ v) (hvV : v ≤ V)
    (ht : 0 < t) :
    Real.exp (-t ^ 2 / (2 * v + (2 / 3 : ℝ) * M * t)) ≤
      Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t)) := by
  have hden_v : 0 < 2 * v + (2 / 3 : ℝ) * M * t := by positivity
  have hden_le : 2 * v + (2 / 3 : ℝ) * M * t ≤ 2 * V + (2 / 3 : ℝ) * M * t := by linarith
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) hden_v hden_le)

/-! ### Maximal exponential Markov inequalities -/

/-- **Maximal exponential Markov inequality (non-strict threshold)**: for mutually independent
centered integrable real random variables `(X i)_{i < n}` with finite exponential moments at
`lam ≥ 0` and any threshold `t : ℝ`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam`. -/
theorem measureReal_max_partialSum_ge_le_exp_mul_mgf
    (h_indep : iIndepFun X μ) {n : ℕ} {lam t : ℝ}
    (hX : ∀ i < n, Integrable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hlam : 0 ≤ lam)
    (h_exp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam := by
  let Z : ℕ → Ω → ℝ := fun i ↦ if hi : i < n then (hX i hi).aemeasurable.mk (X i) else X i
  have hXZ : ∀ i, X i =ᵐ[μ] Z i := by
    intro i
    by_cases hi : i < n
    · simpa [Z, hi] using (hX i hi).aemeasurable.ae_eq_mk
    · simp [Z, hi]
  have hZ_indep : iIndepFun Z μ :=
    Kernel.iIndepFun.congr' h_indep fun i ↦ by simpa using hXZ i
  have hZ_meas : ∀ i < n, Measurable (Z i) := fun i hi ↦ by
    simpa [Z, hi] using (hX i hi).aemeasurable.measurable_mk
  have hZ_int : ∀ i < n, Integrable (Z i) μ := fun i hi ↦ (hX i hi).congr (hXZ i)
  have hZ_mean : ∀ i < n, μ[Z i] = 0 := fun i hi ↦ by
    rw [← integral_congr_ae (hXZ i), hmean i hi]
  have hZ_exp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * Z i ω)) μ := fun i hi ↦ by
    refine (h_exp i hi).congr ?_
    filter_upwards [hXZ i] with ω hω
    simp [hω]
  have hall_ae : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, X i ω = Z i ω :=
    (Filter.eventually_all_finset (Finset.range n)).mpr fun i _ ↦ hXZ i
  have hset_ae :
      ({ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} : Set Ω) =ᵐ[μ]
        {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, Z i ω} := by
    filter_upwards [hall_ae] with ω hω
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsum_eq : ∑ i ∈ Finset.range k, X i ω = ∑ i ∈ Finset.range k, Z i ω :=
      Finset.sum_congr rfl fun i hi ↦
        hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hkn))
    rw [hsum_eq]
  have hmgf_eq : mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam =
      mgf (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) μ lam := by
    refine integral_congr_ae ?_
    filter_upwards [hall_ae] with ω hω
    rw [Finset.sum_congr rfl fun i hi ↦ hω i hi]
  rw [measureReal_congr hset_ae, hmgf_eq]
  exact measureReal_max_partialSum_ge_le_exp_mul_mgf_of_measurable
    hZ_indep hZ_meas hZ_int hZ_mean hlam hZ_exp

/-- **Maximal exponential Markov inequality (strict threshold)**: for mutually independent
centered integrable real random variables `(X i)_{i < n}` with finite exponential moments at
`lam ≥ 0` and any threshold `t : ℝ`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam`. -/
theorem measureReal_max_partialSum_gt_le_exp_mul_mgf
    (h_indep : iIndepFun X μ) {n : ℕ} {lam t : ℝ}
    (hX : ∀ i < n, Integrable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hlam : 0 ≤ lam)
    (h_exp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (h_indep.measureReal_max_partialSum_ge_le_exp_mul_mgf hX hmean hlam h_exp)
  rintro ω ⟨k, hk, hlt⟩
  exact ⟨k, hk, hlt.le⟩

/-! ### One-sided maximal Bennett and Bernstein inequalities -/

/-- **One-sided maximal Bennett inequality (non-strict threshold)**: for mutually independent
centered `L²(μ)` random variables `(X i)_{i < n}` with `X i ≤ M` a.e. (`0 < M`), positive total
variance `v = ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ > 0`, and `0 ≤ t`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-(v / M ^ 2) * bennettRate (M * t / v))`. -/
theorem measureReal_max_partialSum_ge_le_exp_bennettRate
    (h_indep : iIndepFun X μ) {n : ℕ} {M t : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ M)
    (hM_pos : 0 < M)
    (hv : 0 < ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)
    (ht : 0 ≤ t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) / M ^ 2) *
        bennettRate (M * t / ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v : ℝ := ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ
  set u : ℝ := M * t / v
  have hu : 0 ≤ u := by positivity
  set lam : ℝ := Real.log (1 + u) / M
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg (by linarith)) hM_pos.le
  have hInt : ∀ i < n, Integrable (X i) μ := fun i hi ↦ (hX i hi).integrable one_le_two
  have hExp : ∀ i < n, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ := fun i hi ↦
    integrable_exp_mul_of_le lam M hlam (hX i hi).aestronglyMeasurable.aemeasurable (hM i hi)
  calc
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ Real.exp (-lam * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ lam :=
        h_indep.measureReal_max_partialSum_ge_le_exp_mul_mgf hInt hmean hlam hExp
    _ ≤ Real.exp (-lam * t) * Real.exp ((v / M ^ 2) * bennettPhi (lam * M)) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_bennettPhi
          (fun i hi ↦ hX i (Finset.mem_range.mp hi))
          (fun i hi ↦ hmean i (Finset.mem_range.mp hi))
          (fun i hi ↦ hM i (Finset.mem_range.mp hi)) hM_pos hlam
    _ = Real.exp (-(v / M ^ 2) * bennettRate u) := by
        rw [← Real.exp_add]
        congr 1
        have hlamM : lam * M = Real.log (1 + u) := div_mul_cancel₀ _ hM_pos.ne'
        have hlamt : lam * t = (v / M ^ 2) * (Real.log (1 + u) * u) := by
          dsimp only [lam, u]
          field_simp [hM_pos.ne', hv.ne']
        have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [hlamM, neg_mul, hlamt, ← hdual]
        ring

/-- **One-sided maximal Bennett inequality (strict threshold)**: for mutually independent centered
`L²(μ)` random variables `(X i)_{i < n}` with `X i ≤ M` a.e. (`0 < M`), positive total variance
`v = ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ > 0`, and `0 ≤ t`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-(v / M ^ 2) * bennettRate (M * t / v))`. -/
theorem measureReal_max_partialSum_gt_le_exp_bennettRate
    (h_indep : iIndepFun X μ) {n : ℕ} {M t : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ M)
    (hM_pos : 0 < M)
    (hv : 0 < ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)
    (ht : 0 ≤ t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) / M ^ 2) *
        bennettRate (M * t / ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (h_indep.measureReal_max_partialSum_ge_le_exp_bennettRate hX hmean hM hM_pos hv ht)
  rintro ω ⟨k, hk, hlt⟩
  exact ⟨k, hk, hlt.le⟩

/-- **Zero-variance vanishing for maximal partial sums**: if `(X i)_{i < n}` are `L²(μ)` variables
with vanishing total second moment `∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = 0` and `0 < t`,
then the maximal exceedance event `{ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω}`
has probability `0`. -/
theorem measureReal_max_partialSum_gt_eq_zero_of_sum_integral_sq_eq_zero
    (h_indep : iIndepFun X μ) {n : ℕ} {t : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ)
    (hv : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = 0)
    (ht : 0 < t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} = 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hzero : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, X i ω = 0 :=
    (TauCeti.sum_integral_sq_eq_zero_iff fun i hi ↦
      (hX i (Finset.mem_range.mp hi)).integrable_sq).mp hv
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range k, X i ω = 0 :=
    hzero.mono fun ω hω k hk ↦ Finset.sum_eq_zero fun i hi ↦
      hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Finset.mem_Icc.mp hk).2))
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hall)
  simp only [Set.mem_ofPred_eq, not_forall]
  rcases hω with ⟨k, hk, hlt⟩
  exact ⟨k, hk, fun h0 ↦ by linarith⟩

/-- **One-sided maximal Bernstein inequality**: for mutually independent centered `L²(μ)` random
variables `(X i)_{i < n}` with `X i ≤ M` a.e. (`0 < M`) and any `0 < t`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t))`.
Handles both positive and vanishing total variance uniformly. -/
theorem measureReal_max_partialSum_gt_le_exp_bernstein
    (h_indep : iIndepFun X μ) {n : ℕ} {M t : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ M)
    (hM_pos : 0 < M) (ht : 0 < t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) +
        (2 / 3 : ℝ) * M * t)) := by
  set v : ℝ := ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · rw [h_indep.measureReal_max_partialSum_gt_eq_zero_of_sum_integral_sq_eq_zero hX hv0.symm ht]
    exact (Real.exp_pos _).le
  · calc
      μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω}
        ≤ Real.exp (-(v / M ^ 2) * bennettRate (M * t / v)) :=
          h_indep.measureReal_max_partialSum_gt_le_exp_bennettRate hX hmean hM hM_pos hv_pos ht.le
      _ ≤ Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) :=
          exp_neg_bennettRate_le_exp_neg_bernstein hM_pos hv_pos ht.le
      _ = Real.exp (-t ^ 2 / (2 * v + (2 / 3 : ℝ) * M * t)) := by
          congr 2
          ring

/-- **One-sided maximal Bernstein inequality with relaxed variance bound**: if
`∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V`, then
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
  Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t))`. -/
theorem measureReal_max_partialSum_gt_le_exp_bernstein_of_le
    (h_indep : iIndepFun X μ) {n : ℕ} {M V t : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ M)
    (hM_pos : 0 < M)
    (hV : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V)
    (ht : 0 < t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t)) :=
  (h_indep.measureReal_max_partialSum_gt_le_exp_bernstein hX hmean hM hM_pos ht).trans
    (exp_neg_bernstein_le_of_le hM_pos
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hV ht)

/-! ### Two-sided maximal Bernstein inequality (Einmahl–Mason Lemma 2.2) -/

/-- **Two-sided maximal Bernstein inequality (Einmahl–Mason, 1996)**: for mutually independent
centered a.e.-measurable real random variables `(X i)_{i < n}` satisfying `|X i| ≤ M` a.e.
(`0 < M`) and any `0 < t`,
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
  2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t))`.
-/
theorem measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein
    (h_indep : iIndepFun X μ) {n : ℕ} {M t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M) (ht : 0 < t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) +
        (2 / 3 : ℝ) * M * t)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i < n, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable M (by simpa using hM i hi)
  have hup : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ M := fun i hi ↦ by
    filter_upwards [hM i hi] with ω hω using (le_abs_self _).trans hω
  have hlow : ∀ i < n, ∀ᵐ ω ∂μ, -X i ω ≤ M := fun i hi ↦ by
    filter_upwards [hM i hi] with ω hω using (neg_le_abs _).trans hω
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hupper := h_indep.measureReal_max_partialSum_gt_le_exp_bernstein hL2 hmean hup hM_pos ht
  have hlower := hneg_indep.measureReal_max_partialSum_gt_le_exp_bernstein
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    hlow hM_pos ht
  simp only [neg_sq, Finset.sum_neg_distrib] at hlower
  have hsub :
      {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ⊆
        {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ∪
          {ω | ∃ k ∈ Finset.Icc 1 n, t < -∑ i ∈ Finset.range k, X i ω} := by
    rintro ω ⟨k, hk, hlt⟩
    rcases lt_abs.mp hlt with hpos | hneg
    · exact Or.inl ⟨k, hk, hpos⟩
    · exact Or.inr ⟨k, hk, hneg⟩
  calc
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|}
      ≤ μ.real ({ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} ∪
          {ω | ∃ k ∈ Finset.Icc 1 n, t < -∑ i ∈ Finset.range k, X i ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < ∑ i ∈ Finset.range k, X i ω} +
          μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < -∑ i ∈ Finset.range k, X i ω} :=
        measureReal_union_le _ _
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

/-- **Two-sided maximal Bernstein inequality with relaxed variance bound**: if
`∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V`, then
`μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
  2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t))`. -/
theorem measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le
    (h_indep : iIndepFun X μ) {n : ℕ} {M V t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M)
    (hV : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V)
    (ht : 0 < t) :
    μ.real {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t)) := by
  refine (h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein
    hX hmean hM hM_pos ht).trans ?_
  exact mul_le_mul_of_nonneg_left
    (exp_neg_bernstein_le_of_le hM_pos
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hV ht)
    (by norm_num)

/-- **`ENNReal`-valued two-sided maximal Bernstein inequality**: for mutually independent centered
a.e.-measurable variables `(X i)_{i < n}` with `|X i| ≤ M` a.e. (`0 < M`) and `0 < t`,
`μ {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
  ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
    (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t)))`. -/
theorem measure_max_abs_partialSum_gt_le_ofReal
    (h_indep : iIndepFun X μ) {n : ℕ} {M t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M) (ht : 0 < t) :
    μ {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
        (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal
    (h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein hX hmean hM hM_pos ht)

/-- **`ENNReal`-valued two-sided maximal Bernstein inequality with relaxed variance bound**: if
`∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V`, then
`μ {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
  ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t)))`. -/
theorem measure_max_abs_partialSum_gt_le_ofReal_of_le
    (h_indep : iIndepFun X μ) {n : ℕ} {M V t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M)
    (hV : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V)
    (ht : 0 < t) :
    μ {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal
    (h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le
      hX hmean hM hM_pos hV ht)

/-- **`Finset.sup'` formulation of the two-sided maximal Bernstein inequality**: for `1 ≤ n`,
`μ.real {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
    (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} ≤
  2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * M * t))`.
-/
theorem measureReal_sup'_abs_partialSum_gt_le_two_mul_exp_bernstein
    (h_indep : iIndepFun X μ) {n : ℕ} (hn : 1 ≤ n) {M t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M) (ht : 0 < t) :
    μ.real {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) +
        (2 / 3 : ℝ) * M * t)) := by
  have hset :
      {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} =
        {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} := by
    ext ω
    simp [Finset.lt_sup'_iff]
  rw [hset]
  exact h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein hX hmean hM hM_pos ht

/-- **`Finset.sup'` formulation of the two-sided maximal Bernstein inequality with relaxed variance
bound**: for `1 ≤ n` and `∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V`,
`μ.real {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
    (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} ≤
  2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t))`. -/
theorem measureReal_sup'_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le
    (h_indep : iIndepFun X μ) {n : ℕ} (hn : 1 ≤ n) {M V t : ℝ}
    (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0)
    (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M)
    (hV : ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ ≤ V)
    (ht : 0 < t) :
    μ.real {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} ≤
      2 * Real.exp (-t ^ 2 / (2 * V + (2 / 3 : ℝ) * M * t)) := by
  have hset :
      {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
          (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} =
        {ω | ∃ k ∈ Finset.Icc 1 n, t < |∑ i ∈ Finset.range k, X i ω|} := by
    ext ω
    simp [Finset.lt_sup'_iff]
  rw [hset]
  exact h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le
    hX hmean hM hM_pos hV ht

end iIndepFun

/-! ### Non-vacuity witness -/

/-- **Non-vacuity witness for the maximal Bernstein inequality**: on the canonical infinite product
of Rademacher laws `μ = Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)` on
`ℕ → ℝ`, the coordinate projections `X i ω = ω i` form a mutually independent centered sequence
with `|X i| ≤ 1` a.e., total variance `∑ i ∈ Finset.range 2, ∫ ω, X i ω ^ 2 ∂μ = 2`, strictly
positive maximal exceedance probability at threshold `t = 1`, and satisfy the two-sided maximal
Bernstein inequality. -/
theorem exists_nontrivial_maximalBernstein_witness :
    ∃ (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, μ[X i] = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ)) ∧
        ∑ i ∈ Finset.range 2, ∫ ω, X i ω ^ 2 ∂μ = 2 ∧
        0 < μ.real {ω | ∃ k ∈ Finset.Icc 1 2, (1 : ℝ) < |∑ i ∈ Finset.range k, X i ω|} ∧
        μ.real {ω | ∃ k ∈ Finset.Icc 1 2, (1 : ℝ) < |∑ i ∈ Finset.range k, X i ω|} ≤
          2 * Real.exp (-(1 : ℝ) ^ 2 /
            (2 * (∑ i ∈ Finset.range 2, ∫ ω, X i ω ^ 2 ∂μ) + (2 / 3 : ℝ) * 1 * 1)) := by
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have h_indep : iIndepFun X μ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hmeas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hmp : ∀ i, MeasurePreserving (X i) μ ν := fun i ↦
    measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) i
  have hmean : ∀ i, μ[X i] = 0 := by
    intro i
    have hcomp : ∫ ω, X i ω ∂μ = ∫ x, x ∂(μ.map (X i)) :=
      (integral_map (hmeas i).aemeasurable aestronglyMeasurable_id).symm
    rw [hcomp, (hmp i).map_eq]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ) := by
    intro i
    have hrad : ∀ᵐ x ∂ν, x = 1 ∨ x = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := ν) (ε := id) Measure.map_id
    filter_upwards [(hmp i).quasiMeasurePreserving.ae hrad] with ω hω
    rcases hω with h1 | hm1
    · simp [X, h1]
    · simp [X, hm1]
  have hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1 := by
    intro i
    have hcomp : ∫ ω, X i ω ^ 2 ∂μ = ∫ x, x ^ 2 ∂(μ.map (X i)) :=
      (integral_map (hmeas i).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hcomp, (hmp i).map_eq, TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hvar : ∑ i ∈ Finset.range 2, ∫ ω, X i ω ^ 2 ∂μ = 2 := by
    simp [hsq]
  have hpos_prob :
      0 < μ.real {ω | ∃ k ∈ Finset.Icc 1 2, (1 : ℝ) < |∑ i ∈ Finset.range k, X i ω|} := by
    let cyl : Set (ℕ → ℝ) := Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ ({(1 : ℝ)} : Set ℝ))
    have hcyl_sub :
        cyl ⊆ {ω | ∃ k ∈ Finset.Icc 1 2, (1 : ℝ) < |∑ i ∈ Finset.range k, X i ω|} := by
      intro ω hω
      have h0 : ω 0 = 1 := Set.mem_singleton_iff.mp (hω 0 (by simp))
      have h1 : ω 1 = 1 := Set.mem_singleton_iff.mp (hω 1 (by simp))
      refine ⟨2, by simp, ?_⟩
      simp [Finset.sum_range_succ, X, h0, h1]
      norm_num
    have hcyl_meas : μ cyl = (1 / 4 : ℝ≥0∞) := by
      have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ν)
        (s := ({0, 1} : Finset ℕ)) (t := fun _ ↦ ({(1 : ℝ)} : Set ℝ))
        (fun _ _ ↦ measurableSet_singleton 1)
      have hsing : ν {1} = (1 / 2 : ℝ≥0∞) := by
        simp [ν, TauCeti.Probability.rademacherMeasure_singleton]
      rw [show cyl = Set.pi (↑({0, 1} : Finset ℕ)) (fun _ ↦ ({(1 : ℝ)} : Set ℝ)) from rfl, hpi]
      simp only [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), hsing, one_div]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hcyl_real : μ.real cyl = 1 / 4 := by
      rw [measureReal_def, hcyl_meas]
      norm_num
    have hmono : μ.real cyl ≤
        μ.real {ω | ∃ k ∈ Finset.Icc 1 2, (1 : ℝ) < |∑ i ∈ Finset.range k, X i ω|} :=
      measureReal_mono hcyl_sub
    linarith
  have hbern := h_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein
    (n := 2) (M := 1) (t := 1) (fun i _ ↦ (hmeas i).aemeasurable)
    (fun i _ ↦ hmean i) (fun i _ ↦ hbound i) zero_lt_one zero_lt_one
  exact ⟨μ, X, inferInstance, inferInstance, h_indep, hmeas, hmean, hbound, hvar, hpos_prob, hbern⟩

end ProbabilityTheory
