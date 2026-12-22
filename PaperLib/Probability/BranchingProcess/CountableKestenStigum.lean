module

public import PaperLib.Probability.BranchingProcess.CountableTruncation

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Countable-Offspring Multitype `L log L` Kesten–Stigum Non-Degeneracy and Type Proportions

Establishes `L log L` non-degeneracy, survival positivity, and asymptotic empirical type proportions
for multitype stochastic substitution processes with countable choice spaces
`[∀ i, Countable (κ i)]`: strict sub-extinction `q*_i < 1`, positivity of the normalized martingale
limit on survival, population divergence, and convergence of empirical type proportions to the
normalized left Perron eigenvector `w`.

## Main declarations

* `ProbabilityTheory.canonicalZeroLimitProb_lt_one_of_llogL`: `L log L` strict sub-extinction.
* `ProbabilityTheory.ae_substLimit_pos_of_llogL`: almost sure positivity on survival.
* `ProbabilityTheory.ae_tendsto_sum_atTop_and_ratio_of_llogL`: survival growth and empirical type
  proportion convergence.

## References

* Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu, *Projected Spread Models*,
  arXiv:2501.01091 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. `L log L` non-degeneracy and survival proportion convergence -/

section LLogLNonDegeneracy

private lemma integrable_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))

private lemma integrable_sq_of_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ :=
  integrable_of_bdd (hf.pow_const 2) (C := C ^ 2) fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2

private lemma summable_pmf_mul_of_le {α : Type*} (q : PMF α) {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hle : ∀ a, f a ≤ g a) (hs : Summable fun a ↦ (q a).toReal * g a) :
    Summable fun a ↦ (q a).toReal * f a :=
  .of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a))
    (fun a ↦ mul_le_mul_of_nonneg_left (hle a) ENNReal.toReal_nonneg) hs

private lemma summable_pmf_mul_indicator {α : Type*} (q : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable fun a ↦ (q a).toReal * f a) (U : Set α) :
    Summable fun a ↦ (q a).toReal * U.indicator f a :=
  summable_pmf_mul_of_le q (fun a ↦ Set.indicator_nonneg (fun _ _ ↦ hf _) a)
    (fun a ↦ Set.indicator_le_self' (fun _ _ ↦ hf _) a) hs

private lemma measurable_comp_countable {Ω α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m1 m2 m : MeasurableSpace Ω} {mβ : MeasurableSpace β}
    (hm1 : m1 ≤ m) (hm2 : m2 ≤ m) {γ : Ω → α} (hγ : Measurable[m1] γ)
    {f : α → Ω → β} (hf : ∀ a, Measurable[m2] (f a)) : Measurable[m] (fun ω ↦ f (γ ω) ω) :=
  fun s hs ↦ by
    rw [show (fun ω ↦ f (γ ω) ω) ⁻¹' s = ⋃ a : α, (γ ⁻¹' {a} ∩ f a ⁻¹' s) by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, ha, h⟩ ↦ ha ▸ h⟩]
    exact .iUnion fun a ↦ (hm1 _ (hγ (measurableSet_singleton a))).inter (hm2 _ (hf a hs))

private lemma nat_sum_mul_log_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℕ) :
    (∑ l : ι, (x l : ℝ)) * Real.log (∑ l : ι, (x l : ℝ)) ≤
      (∑ l : ι, (x l : ℝ) * Real.log (x l : ℝ)) +
        (Real.log (Fintype.card ι) + 1) * ∑ l : ι, (x l : ℝ) := by
  let S : ℝ := ∑ l : ι, (x l : ℝ); let d : ℝ := Fintype.card ι
  rcases Nat.eq_zero_or_pos (∑ l : ι, x l) with h0 | hpos
  · have hxl (l : ι) : x l = 0 := by simpa using Finset.sum_eq_zero_iff.mp h0 l (Finset.mem_univ l)
    change S * Real.log S ≤ _; simp [S, hxl]
  have hS0 : 0 < S := by rw [show S = ((∑ l, x l : ℕ) : ℝ) by simp [S]]; positivity
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (l : ι) : (x l : ℝ) * Real.log S ≤
      (x l : ℝ) * Real.log (x l : ℝ) + Real.log d * (x l : ℝ) + S / d := by
    by_cases hxl : x l = 0; · simp only [hxl, Nat.cast_zero, zero_mul]; positivity
    have hx0 : 0 < (x l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxl)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hS0 (mul_pos hd0 hx0))
    rw [Real.log_div hS0.ne' (mul_pos hd0 hx0).ne', Real.log_mul hd0.ne' hx0.ne'] at hlog
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : Real.log S - (Real.log d + Real.log (x l : ℝ)) ≤ S / (d * (x l : ℝ))) hx0.le
    rw [show (x l : ℝ) * (S / (d * (x l : ℝ))) = S / d by field_simp [hd0.ne', hx0.ne']] at h1
    linarith
  rw [Finset.sum_mul]; refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; change _ + Real.log d * S + d * (S / d) = _; field_simp [hd0.ne']; ring

private lemma sum_range_indicator_mul_pow_lt_le {c ρ S : ℝ} (hc : 1 ≤ c) (hρ : 1 < ρ) (T : ℕ) :
    (∑ t ∈ Finset.range T, {t : ℕ | c * ρ ^ t < S}.indicator (fun _ ↦ S) t) ≤
      {x : ℝ | c < x}.indicator (fun x ↦ x * Real.log x / Real.log ρ + x) S := by
  classical
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  by_cases hcS : c < S
  · have hS0 : 0 ≤ S := zero_le_one.trans (hc.trans_lt hcS).le
    have hsub : (Finset.range T).filter (fun t ↦ c * ρ ^ t < S) ⊆
        Finset.range (⌊Real.log S / Real.log ρ⌋₊ + 1) := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by
        rw [le_div_iff₀ hlogρ, ← Real.log_pow]
        exact (Real.log_lt_log (pow_pos hρ0 t) ((le_mul_of_one_le_left (pow_nonneg hρ0.le t)
          hc).trans_lt (Finset.mem_filter.mp ht).2)).le)))
    rw [show (∑ t ∈ Finset.range T, {t : ℕ | c * ρ ^ t < S}.indicator (fun _ ↦ S) t) =
        ∑ _t ∈ (Finset.range T).filter (fun t ↦ c * ρ ^ t < S), S by
          rw [Finset.sum_filter]; simp [Set.indicator_apply], Set.indicator_of_mem hcS]
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hS0).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])).trans ?_
    exact (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le
      (div_nonneg (Real.log_nonneg (hc.trans_lt hcS).le) hlogρ.le)) 1) hS0).trans_eq (by ring)
  · rw [Finset.sum_eq_zero fun t _ ↦ Set.indicator_of_notMem (by
      simp [not_lt.mpr ((not_lt.mp hcS).trans (le_mul_of_one_le_right (zero_le_one.trans hc)
        (one_le_pow₀ hρ.le)))]) _, Set.indicator_of_notMem hcS]

private lemma exists_trunc_cutoff_of_llogL {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    {ρ δ : ℝ} (hρ : 1 < ρ) (hδ : 0 < δ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ T : ℕ, (∑ t ∈ Finset.range T, ∑ a : ι, ∑' k : κ a, (p a k).toReal *
      {k' : κ a | c * ρ ^ t < ∑ l : ι, (offspring a k' l : ℝ)}.indicator
        (fun k' ↦ ∑ l : ι, (offspring a k' l : ℝ)) k) ≤ δ := by
  have hsumm (i j : ι) := summable_mul_cast_of_summable_mul_log (p i) _ (hllog i j)
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  let S (a : ι) (k : κ a) : ℝ := ∑ l : ι, (offspring a k l : ℝ)
  let g (x : ℝ) : ℝ := x * Real.log x / Real.log ρ + x
  have hg_pos {y : ℝ} (hy : 1 ≤ y) : 0 ≤ g y := by have := Real.log_nonneg hy; positivity
  have hg_nn (a : ι) (k : κ a) : 0 ≤ g (S a k) := by
    rw [show S a k = ((∑ l, offspring a k l : ℕ) : ℝ) by simp [S]]
    rcases Nat.eq_zero_or_pos (∑ l, offspring a k l) with hz | hp
    · simp [g, hz]
    · exact hg_pos (by exact_mod_cast hp)
  have hs_sum (a : ι) : Summable fun k : κ a ↦ (p a k).toReal * S a k :=
    (summable_sum fun l _ ↦ hsumm a l).congr fun _ ↦ (Finset.mul_sum _ _ _).symm
  have hs_log (a : ι) : Summable fun k : κ a ↦ (p a k).toReal *
      ((∑ l, (offspring a k l : ℝ) * Real.log (offspring a k l : ℝ)) +
        (Real.log (Fintype.card ι) + 1) * S a k) / Real.log ρ :=
    ((((summable_sum fun l _ ↦ hllog a l).congr fun _ ↦ (Finset.mul_sum _ _ _).symm).add
      ((hs_sum a).mul_left (Real.log (Fintype.card ι) + 1))).div_const (Real.log ρ)).congr
      fun _ ↦ by dsimp only [S]; ring
  have hdom (a : ι) : Summable fun k : κ a ↦ (p a k).toReal * g (S a k) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn a k)) (fun k ↦ by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (nat_sum_mul_log_le (offspring a k)) (inv_nonneg.mpr hlogρ.le))
        (ENNReal.toReal_nonneg (a := p a k))
      dsimp only [g, S] at *; rw [mul_add, div_eq_mul_inv, div_eq_mul_inv]; linarith)
      ((hs_log a).add (hs_sum a))
  have hlim : Tendsto (fun m : ℕ ↦ ∑ a : ι, ∑' k : κ a,
      (p a k).toReal * {x : ℝ | (m : ℝ) + 1 < x}.indicator g (S a k)) atTop (𝓝 0) :=
    (show (0 : ℝ) = ∑ _a : ι, 0 by simp) ▸ tendsto_finsetSum Finset.univ fun a _ ↦
      tsum_zero (α := ℝ) ▸ tendsto_tsum_of_dominated_convergence (hdom a) (fun k ↦
        tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈S a k⌉₊).mono fun m hm ↦ by
          have hle : S a k ≤ (m : ℝ) + 1 := (Nat.le_ceil _).trans
            ((by exact_mod_cast hm : (⌈S a k⌉₊ : ℝ) ≤ m).trans (lt_add_one _).le)
          simp [not_lt.mpr hle]) (.of_forall fun m k ↦ by
          have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg
            (fun y (hy : (m : ℝ) + 1 < y) ↦ hg_pos (h1m.trans hy.le)) _))]
          exact mul_le_mul_of_nonneg_left (Set.indicator_le_self' (fun _ _ ↦ hg_nn a k) _)
            ENNReal.toReal_nonneg)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists; let c : ℝ := (m : ℝ) + 1
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨c, hc1, fun T ↦ le_trans ?_ hm.le⟩; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Summable.tsum_finsetSum fun t _ ↦ summable_pmf_mul_indicator (p a)
    (fun _ ↦ by positivity) (hs_sum a) _]
  have hpt (k : κ a) : (∑ t ∈ Finset.range T, (p a k).toReal *
      {k' : κ a | c * ρ ^ t < S a k'}.indicator (S a) k) ≤
      (p a k).toReal * {x : ℝ | c < x}.indicator g (S a k) := by
    rw [show (∑ t ∈ Finset.range T, (p a k).toReal *
        {k' : κ a | c * ρ ^ t < S a k'}.indicator (S a) k) = (p a k).toReal *
        ∑ t ∈ Finset.range T, {t : ℕ | c * ρ ^ t < S a k}.indicator (fun _ ↦ S a k) t from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases h : c * ρ ^ t < S a k <;> simp [h]]
    exact mul_le_mul_of_nonneg_left (sum_range_indicator_mul_pow_lt_le hc1 hρ T (S := S a k))
      ENNReal.toReal_nonneg
  have hs_rhs := summable_pmf_mul_of_le (p a) (f := fun k ↦ {x : ℝ | c < x}.indicator g (S a k))
    (fun k ↦ Set.indicator_nonneg (fun y hy ↦ hg_pos (hc1.trans (show c < y from hy).le)) (S a k))
    (fun k ↦ Set.indicator_le_self' (fun _ _ ↦ hg_nn a k) _) (hdom a)
  exact (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
    hpt hs_rhs).tsum_le_tsum hpt hs_rhs

private def truncSubstProcess {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (c ρ : ℝ) (n : ι → ℕ) :
    ℕ → CanonicalSubstSample ι κ → (ι → ℕ)
  | 0, _ => n
  | t + 1, ω => canonicalSubstStep (truncOffspring offspring (c * ρ ^ t)) t
      (truncSubstProcess offspring c ρ n t ω) ω

private lemma truncSubstProcess_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (c ρ : ℝ) (n : ι → ℕ) (t : ℕ)
    (ω : CanonicalSubstSample ι κ) (j : ι) :
    truncSubstProcess offspring c ρ n t ω j ≤ canonicalSubstProcess offspring n t ω j := by
  induction t generalizing j with
  | zero => simp [truncSubstProcess, canonicalSubstProcess_zero]
  | succ t ih =>
    simp only [truncSubstProcess, canonicalSubstProcess_succ, canonicalSubstStep_apply]
    exact Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (ih i)) fun _ _ _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ truncOffspring_le offspring _ i _ j)

private lemma measurable_truncSubstProcess {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (offspring : ∀ i, κ i → (ι → ℕ)) (c ρ : ℝ) (n : ι → ℕ) (t : ℕ) :
    Measurable[canonicalSubstFiltration κ t] (truncSubstProcess offspring c ρ n t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact measurable_comp_countable ((canonicalSubstFiltration κ).mono t.le_succ)
      (canonicalGenSigma_le_succ κ t) ih (measurable_canonicalSubstStep_gen _ t)

private lemma exists_sum_truncSubstProcess_le {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (n : ι → ℕ) (t : ℕ) :
    ∃ B_pop ≥ 0, ∀ ω, ∑ j : ι, (truncSubstProcess offspring c ρ n t ω j : ℝ) ≤ B_pop := by
  induction t with
  | zero => exact ⟨∑ j, (n j : ℝ), by positivity, fun _ ↦ by simp [truncSubstProcess]⟩
  | succ t ih =>
    rcases ih with ⟨Bt, _, hBt⟩; have hct : 0 ≤ c * ρ ^ t := by positivity
    refine ⟨Bt * (c * ρ ^ t), by positivity, fun ω ↦ ?_⟩
    simp only [truncSubstProcess, canonicalSubstStep_apply, Nat.cast_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ (Finset.sum_comm.trans_le (Finset.sum_le_sum fun q _ ↦
      sum_truncOffspring_le offspring hct i (ω (t, i, q) i)))).trans ?_
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hBt ω) hct

private lemma truncMean_diff_mulVec_le {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (B : ℝ) (i : ι) :
    ((countableOffspringMeanMatrix p offspring -
      countableOffspringMeanMatrix p (truncOffspring offspring B)) *ᵥ r) i ≤
      (Finset.univ.sup' Finset.univ_nonempty r) * ∑ a : ι, ∑' k : κ a, (p a k).toReal *
        {k' : κ a | B < ∑ l : ι, (offspring a k' l : ℝ)}.indicator
          (fun k' ↦ ∑ l : ι, (offspring a k' l : ℝ)) k := by
  let M := countableOffspringMeanMatrix p offspring
  let M' := countableOffspringMeanMatrix p (truncOffspring offspring B)
  let rmax := Finset.univ.sup' Finset.univ_nonempty r
  let tail (a : ι) : ℝ := ∑' k : κ a, (p a k).toReal *
    {k' : κ a | B < ∑ l : ι, (offspring a k' l : ℝ)}.indicator
      (fun k' ↦ ∑ l : ι, (offspring a k' l : ℝ)) k
  have hdiff_i : ((M - M') *ᵥ r) i ≤ rmax * tail i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' r
      (Finset.mem_univ j)) (sub_nonneg.mpr (countableOffspringMeanMatrix_truncOffspring_le p
        offspring hsumm B i j).2.1)).trans_eq ?_
    change (∑ j : ι, (M i j - M' i j) * rmax) = _; rw [← Finset.sum_mul, mul_comm]; congr 1
    dsimp only [M, M', tail]
    simp_rw [(countableOffspringMeanMatrix_truncOffspring_le p offspring hsumm B i _).2.2]
    rw [← Summable.tsum_finsetSum (s := Finset.univ) fun j _ ↦
      summable_pmf_mul_indicator (p i) (fun _ ↦ Nat.cast_nonneg _) (hsumm i j) _]
    exact tsum_congr fun k ↦ by
      rw [← Finset.mul_sum]; by_cases hk : B < ∑ l : ι, (offspring i k l : ℝ) <;>
        simp [Set.indicator, hk]
  exact hdiff_i.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := tail) (fun _ _ ↦
    tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦
      by positivity) _)) (Finset.mem_univ i)) ((hr i).trans (Finset.le_sup' r (Finset.mem_univ i))))

private def truncDrift {ι : Type*} [Fintype ι] {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (c ρ : ℝ) (n₀ : ι → ℕ) (r : ι → ℝ) (t : ℕ)
    (ω : CanonicalSubstSample ι κ) : ℝ :=
  (∑ i : ι, (truncSubstProcess offspring c ρ n₀ t ω i : ℝ) * ((countableOffspringMeanMatrix p
    offspring - countableOffspringMeanMatrix p (truncOffspring offspring (c * ρ ^ t))) *ᵥ r) i) /
    ρ ^ (t + 1)

private def truncNoise {ι : Type*} [Fintype ι] {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (c ρ : ℝ) (n₀ : ι → ℕ) (r : ι → ℝ) (t : ℕ)
    (ω : CanonicalSubstSample ι κ) : ℝ :=
  ((∑ j : ι, (canonicalSubstStep (truncOffspring offspring (c * ρ ^ t)) t
      (truncSubstProcess offspring c ρ n₀ t ω) ω j : ℝ) * r j) - ∑ i : ι, (truncSubstProcess
    offspring c ρ n₀ t ω i : ℝ) * (countableOffspringMeanMatrix p
    (truncOffspring offspring (c * ρ ^ t)) *ᵥ r) i) / ρ ^ (t + 1)

private lemma truncSubstProcess_step_props {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (n₀ : ι → ℕ) {c : ℝ}
    (hc : 1 ≤ c) (t : ℕ) :
    let ν := canonicalSubstMeasure p
    let W_tr := substMartingale (truncSubstProcess offspring c ρ n₀) r ρ
    let R := truncDrift p offspring c ρ n₀ r; let Δ := truncNoise p offspring c ρ n₀ r
    (∀ ω, W_tr (t + 1) ω = W_tr t ω - R t ω + Δ t ω) ∧ (∀ ω, 0 ≤ R t ω) ∧
      Integrable (W_tr t) ν ∧ Integrable (R t) ν ∧ Integrable (Δ t) ν ∧
      Integrable (fun ω ↦ (W_tr t ω) ^ 2) ν ∧ Integrable (fun ω ↦ (Δ t ω) ^ 2) ν ∧
      Integrable (fun ω ↦ 2 * (W_tr t ω * Δ t ω)) ν ∧
      ∫ ω, Δ t ω ∂ν = 0 ∧ ∫ ω, W_tr t ω * Δ t ω ∂ν = 0 := by
  intro ν W_tr R Δ; let ℱ := canonicalSubstFiltration κ; let γ := truncSubstProcess offspring c ρ n₀
  let off_t := truncOffspring offspring (c * ρ ^ t)
  let M := countableOffspringMeanMatrix p offspring; let M_t := countableOffspringMeanMatrix p off_t
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨i₀⟩ := ‹Nonempty ι›; set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax : 0 ≤ rmax := (hr i₀).le.trans (Finset.le_sup' r (Finset.mem_univ i₀))
  have hdiff_nn (i : ι) : 0 ≤ ((M - M_t) *ᵥ r) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (sub_nonneg.mpr (countableOffspringMeanMatrix_truncOffspring_le p offspring hsumm _ i j).2.1)
    (hr j).le
  have hstep_W (ω) : W_tr (t + 1) ω = W_tr t ω - R t ω + Δ t ω := by
    have hsub (i : ι) : ((M - M_t) *ᵥ r) i = ρ * r i - (M_t *ᵥ r) i := by
      simpa [Matrix.sub_mulVec, smul_eq_mul] using congrArg (· - (M_t *ᵥ r) i) (congrFun hMr i)
    have hmul : (∑ i : ι, (γ t ω i : ℝ) * (ρ * r i)) / ρ ^ (t + 1) =
        (∑ i : ι, (γ t ω i : ℝ) * r i) / ρ ^ t := by
      simp_rw [mul_left_comm _ ρ, ← Finset.mul_sum, pow_succ', mul_div_mul_left _ _ hρ0.ne']
    change (∑ j, (canonicalSubstStep off_t t (γ t ω) ω j : ℝ) * r j) / ρ ^ (t + 1) =
      (∑ i, (γ t ω i : ℝ) * r i) / ρ ^ t - (∑ i, (γ t ω i : ℝ) * ((M - M_t) *ᵥ r) i) /
        ρ ^ (t + 1) + ((∑ j, (canonicalSubstStep off_t t (γ t ω) ω j : ℝ) * r j) -
        ∑ i, (γ t ω i : ℝ) * (M_t *ᵥ r) i) / ρ ^ (t + 1)
    simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, sub_div, hmul]; ring
  have hR_nn (ω) : 0 ≤ R t ω := div_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hdiff_nn i)) (pow_nonneg hρ0.le _)
  have hγ_adapt := measurable_truncSubstProcess offspring c ρ n₀
  have hm_lin (s : ℕ) (w : ι → ℝ) (d : ℝ) : Measurable[ℱ s]
      (fun ω ↦ (∑ i : ι, (γ s ω i : ℝ) * w i) / d) := (Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp ((measurable_pi_apply i).comp (hγ_adapt s))).mul_const _).div_const _
  have hm_Δ : Measurable[ℱ (t + 1)] (Δ t) := (show Δ t = fun ω ↦ W_tr (t + 1) ω - W_tr t ω +
    R t ω from funext fun ω ↦ by linarith [hstep_W ω]) ▸ (((hm_lin (t + 1) r (ρ ^ (t + 1))).sub
      ((hm_lin t r (ρ ^ t)).mono (ℱ.mono t.le_succ) le_rfl)).add
      ((hm_lin t ((M - M_t) *ᵥ r) (ρ ^ (t + 1))).mono (ℱ.mono t.le_succ) le_rfl))
  have hW_bdd (s : ℕ) : ∃ CW ≥ 0, ∀ ω, |W_tr s ω| ≤ CW := by
    obtain ⟨Bs, _, hBs⟩ := exists_sum_truncSubstProcess_le offspring hc0.le hρ0.le n₀ s
    refine ⟨Bs * rmax / ρ ^ s, by positivity, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (substMartingale_nonneg γ (fun i ↦ (hr i).le) hρ0.le s ω)]
    exact div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' r (Finset.mem_univ i)) (Nat.cast_nonneg _)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hBs ω) hrmax)))
      (pow_nonneg hρ0.le s)
  obtain ⟨Bt, _, hBt⟩ := exists_sum_truncSubstProcess_le offspring hc0.le hρ0.le n₀ t
  let CR : ℝ := Bt * (∑ i : ι, ((M - M_t) *ᵥ r) i) / ρ ^ (t + 1)
  have hb3 (ω) : |R t ω| ≤ CR := (abs_of_nonneg (hR_nn ω)).symm ▸ div_le_div_of_nonneg_right
    ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)).trans (hBt ω)) (hdiff_nn i)).trans_eq
      (Finset.mul_sum _ _ _).symm) (pow_nonneg hρ0.le _)
  obtain ⟨C1, _, hb1⟩ := hW_bdd (t + 1); obtain ⟨C2, hC2, hb2⟩ := hW_bdd t
  have hΔ_bdd (ω) : |Δ t ω| ≤ C1 + C2 + CR := (show Δ t ω = (W_tr (t + 1) ω - W_tr t ω) + R t ω by
    linarith [hstep_W ω]) ▸ (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb1 ω) (hb2 ω))) (hb3 ω))
  have hint_Δ := integrable_of_bdd (μ := ν) (hm_Δ.mono (ℱ.le (t + 1)) le_rfl) hΔ_bdd
  have hint_mul := integrable_of_bdd (μ := ν) (((hm_lin t r (ρ ^ t)).mono (ℱ.le t) le_rfl).mul
    (hm_Δ.mono (ℱ.le (t + 1)) le_rfl)) (C := C2 * (C1 + C2 + CR)) fun ω ↦
      (abs_mul _ _).trans_le (mul_le_mul (hb2 ω) (hΔ_bdd ω) (abs_nonneg _) hC2)
  have hmul_zero {H : CanonicalSubstSample ι κ → ℝ} (hHm : Measurable[ℱ t] H)
      (hintH : Integrable (fun ω ↦ H ω * Δ t ω) ν) : ∫ ω, H ω * Δ t ω ∂ν = 0 :=
    integral_mul_trunc_noise_eq_zero p offspring (mul_nonneg hc0.le (pow_nonneg hρ0.le t)) t
      (γ t) (hγ_adapt t) r (ρ ^ (t + 1)) hHm hintH
  refine ⟨hstep_W, hR_nn, integrable_of_bdd ((hm_lin t r (ρ ^ t)).mono (ℱ.le t) le_rfl) hb2,
    integrable_of_bdd ((hm_lin t ((M - M_t) *ᵥ r) (ρ ^ (t + 1))).mono (ℱ.le t) le_rfl) hb3,
    hint_Δ, integrable_sq_of_bdd ((hm_lin t r (ρ ^ t)).mono (ℱ.le t) le_rfl) hb2,
    integrable_sq_of_bdd (hm_Δ.mono (ℱ.le (t + 1)) le_rfl) hΔ_bdd, hint_mul.const_mul 2, ?_,
    hmul_zero (hm_lin t r (ρ ^ t)) hint_mul⟩
  simpa only [one_mul] using
    hmul_zero (H := fun _ ↦ (1 : ℝ)) measurable_const (by simpa only [one_mul] using hint_Δ)

private lemma truncSubstProcess_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ)) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (i₀ : ι) {c : ℝ} (hc : 1 ≤ c)
    (hcut : ∀ T : ℕ, (∑ t ∈ Finset.range T, ∑ a : ι, ∑' k : κ a, (p a k).toReal *
      {k' : κ a | c * ρ ^ t < ∑ l : ι, (offspring a k' l : ℝ)}.indicator
        (fun k' ↦ ∑ l : ι, (offspring a k' l : ℝ)) k) ≤ (Finset.univ.inf' Finset.univ_nonempty r) /
        (2 * (Finset.univ.sup' Finset.univ_nonempty r * ρ⁻¹))) :
    let γ := truncSubstProcess offspring c ρ (Pi.single i₀ 1)
    let W_tr := substMartingale γ r ρ
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, Integrable (W_tr T) (canonicalSubstMeasure p) ∧
      Integrable (fun ω ↦ (W_tr T ω) ^ 2) (canonicalSubstMeasure p) ∧
      r i₀ / 2 ≤ ∫ ω, W_tr T ω ∂(canonicalSubstMeasure p) ∧
      ∫ ω, (W_tr T ω) ^ 2 ∂(canonicalSubstMeasure p) ≤ K := by
  intro γ W_tr; let ν := canonicalSubstMeasure p; let ℱ := canonicalSubstFiltration κ
  let n₀ : ι → ℕ := Pi.single i₀ 1; let β := canonicalSubstProcess offspring n₀
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n₀
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hc0 : 0 < c := zero_lt_one.trans_le hc
  set rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  set rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax : 0 < rmax := (hr i₀).trans_le (Finset.le_sup' r (Finset.mem_univ i₀))
  let R := truncDrift p offspring c ρ n₀ r; let Δ := truncNoise p offspring c ρ n₀ r
  have hstep := truncSubstProcess_step_props p offspring hsumm hr hρ hMr n₀ hc
  obtain ⟨hCpop_nn, hβ_int, hβ_bd⟩ := canonical_pop_integral_bound p offspring hsumm hr hρ0 hMr n₀
  have hW0_int : ∫ ω, substMartingale β r ρ 0 ω ∂ν = r i₀ := by
    simp [β, n₀, canonicalSubstProcess_zero, substMartingale_zero, Pi.single_apply]
  let S (a : ι) (k : κ a) : ℝ := ∑ l : ι, (offspring a k l : ℝ)
  let η (t : ℕ) : ℝ := rmax * ρ⁻¹ * ∑ a : ι, ∑' k : κ a,
    (p a k).toReal * {k' : κ a | c * ρ ^ t < S a k'}.indicator (S a) k
  have hR_int_le (t : ℕ) : ∫ ω, R t ω ∂ν ≤ (rmin⁻¹ * r i₀) * η t := by
    have hη_nn : 0 ≤ η t := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg
      fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
    have hη_eq : rmax * ∑ a : ι, ∑' k : κ a, (p a k).toReal *
        {k' : κ a | c * ρ ^ t < S a k'}.indicator (S a) k = ρ * η t := by
      dsimp only [η]; field_simp [hρ0.ne']
    exact (integral_mono (hstep t).2.2.2.1 (((substMartingale_martingale_countable hsumm hcan hρ0
      hMr (hβ_int 0)).integrable t).const_mul (η t * rmin⁻¹)) fun ω ↦ (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul (Nat.cast_le.mpr (truncSubstProcess_le _ c ρ n₀ t
          ω i)) ((truncMean_diff_mulVec_le p offspring hsumm (fun j ↦ (hr j).le) _ i).trans_eq
          hη_eq) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr
          (countableOffspringMeanMatrix_truncOffspring_le p offspring hsumm _ i j).2.1)
          (hr j).le) (Nat.cast_nonneg _)) (pow_nonneg hρ0.le _)).trans <| by
      rw [← Finset.sum_mul, pow_succ', show (∑ i, (β t ω i : ℝ)) * (ρ * η t) / (ρ * ρ ^ t) =
        η t * ((∑ i, (β t ω i : ℝ)) / ρ ^ t) by field_simp [hρ0.ne']]
      exact (mul_le_mul_of_nonneg_left (substMartingale_def β r ρ t ω ▸
        sum_div_pow_le_substMartingale (β t ω) hr hρ0.le t) hη_nn).trans_eq (by ring)).trans_eq <|
      by rw [integral_const_mul, integral_substMartingale_eq_countable hsumm hcan hρ0 hMr (hβ_int 0)
        t, hW0_int]; ring
  have hWT_lo (T : ℕ) : r i₀ / 2 ≤ ∫ ω, W_tr T ω ∂ν := by
    have htele : (∫ ω, W_tr 0 ω ∂ν) - ∫ ω, W_tr T ω ∂ν = ∑ t ∈ Finset.range T, ∫ ω, R t ω ∂ν :=
      Nat.rec (by simp) (fun t ih ↦ by
        obtain ⟨hw, _, hW, hR, hΔ, _, _, _, hΔ0, _⟩ := hstep t
        have hWR : Integrable (fun ω ↦ W_tr t ω - R t ω) ν := hW.sub hR
        rw [Finset.sum_range_succ, integral_congr_ae (.of_forall hw), integral_add hWR hΔ,
          integral_sub hW hR, hΔ0, add_zero]; linarith) T
    have hWtr0 : ∫ ω, W_tr 0 ω ∂ν = r i₀ := by
      simp [W_tr, γ, truncSubstProcess, substMartingale_zero, Pi.single_apply]
    have hsum_R : ∑ t ∈ Finset.range T, ∫ ω, R t ω ∂ν ≤ r i₀ / 2 :=
      ((Finset.sum_le_sum fun t _ ↦ hR_int_le t).trans <| by
        simp only [η, ← Finset.mul_sum, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcut T) (mul_nonneg (mul_nonneg (mul_nonneg
          (inv_nonneg.mpr hrmin.le) (hr i₀).le) hrmax.le) (inv_nonneg.mpr hρ0.le))).trans_eq
        (by field_simp [hrmin.ne', hrmax.ne', hρ0.ne'])
    linarith
  have hγ_int (t : ℕ) : Integrable (fun ω ↦ ∑ j : ι, (γ t ω j : ℝ)) ν := (hβ_int t).mono'
    (Finset.measurable_sum _ fun j _ ↦ measurable_from_top.comp ((measurable_pi_apply j).comp
      ((measurable_truncSubstProcess _ c ρ n₀ t).mono (ℱ.le t) le_rfl))).aestronglyMeasurable
    (.of_forall fun ω ↦ (Real.norm_of_nonneg (by positivity)).trans_le (Finset.sum_le_sum fun j _ ↦
      Nat.cast_le.mpr (truncSubstProcess_le _ _ _ _ t ω j)))
  have hnoise_bd := tsum_lintegral_trunc_noise_sq_le p offspring hsumm hc0 hρ hCpop_nn
    (measurable_truncSubstProcess offspring c ρ n₀) hγ_int (fun t ↦
      (integral_mono (hγ_int t) (hβ_int t) fun ω ↦ Finset.sum_le_sum fun j _ ↦
        Nat.cast_le.mpr (truncSubstProcess_le _ _ _ _ t ω j)).trans (hβ_bd t)) r
  set K_noise : ℝ := (∑ j : ι, |r j|) ^ 2 * (rmin⁻¹ * r i₀) * ρ⁻¹ ^ 2 * c * (ρ / (ρ - 1)) *
    ∑ i : ι, ∑' k : κ i, (p i k).toReal * ∑ l : ι, (offspring i k l : ℝ)
  have hKn_nn : 0 ≤ K_noise := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hrmin.le) (hr i₀).le)) (sq_nonneg _)) hc0.le)
    (div_nonneg hρ0.le (sub_pos.mpr hρ).le)) (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by positivity))
  refine ⟨(r i₀) ^ 2 + K_noise, add_pos_of_pos_of_nonneg (sq_pos_of_pos (hr i₀)) hKn_nn, fun T ↦
    ⟨(hstep T).2.2.1, (hstep T).2.2.2.2.2.1, hWT_lo T, ?_⟩⟩
  have hind : ∫ ω, (W_tr T ω) ^ 2 ∂ν ≤ (r i₀) ^ 2 + ∑ t ∈ Finset.range T, ∫ ω, (Δ t ω) ^ 2 ∂ν :=
    Nat.rec (by simp [W_tr, γ, truncSubstProcess, substMartingale_zero, Pi.single_apply,
      integral_const, probReal_univ]) (fun t ih ↦ by
      obtain ⟨hw, hR, _, _, _, hW2, hΔ2, h2m, _, hWΔ0⟩ := hstep t
      have h2mΔ : Integrable (fun ω ↦ 2 * (W_tr t ω * Δ t ω) + (Δ t ω) ^ 2) ν := h2m.add hΔ2
      have hrhs : Integrable (fun ω ↦ (W_tr t ω) ^ 2 + (2 * (W_tr t ω * Δ t ω) + (Δ t ω) ^ 2)) ν :=
        hW2.add h2mΔ
      have hle : ∫ ω, (W_tr (t + 1) ω) ^ 2 ∂ν ≤ (∫ ω, (W_tr t ω) ^ 2 ∂ν) + ∫ ω, (Δ t ω) ^ 2 ∂ν :=
        (integral_mono (hstep (t + 1)).2.2.2.2.2.1 hrhs fun ω ↦ by
          have hnn := substMartingale_nonneg γ (fun i ↦ (hr i).le) hρ0.le (t + 1) ω
          have h1 : W_tr (t + 1) ω ≤ W_tr t ω + Δ t ω := by linarith [hw ω, hR ω]
          nlinarith).trans_eq <| by
            rw [integral_add hW2 h2mΔ, integral_add h2m hΔ2, integral_const_mul, hWΔ0, mul_zero,
              zero_add]
      rw [Finset.sum_range_succ]; linarith) T
  have hsum_Δ2 : ∑ t ∈ Finset.range T, ∫ ω, (Δ t ω) ^ 2 ∂ν ≤ K_noise := by
    rw [← ENNReal.ofReal_le_ofReal_iff hKn_nn, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _]
    simp_rw [show ∀ t, ENNReal.ofReal (∫ ω, (Δ t ω) ^ 2 ∂ν) =
        ∫⁻ ω, ENNReal.ofReal ((Δ t ω) ^ 2) ∂ν from
      fun t ↦ ofReal_integral_eq_lintegral_ofReal (hstep t).2.2.2.2.2.2.1
        (.of_forall fun _ ↦ sq_nonneg _)]
    exact ((CompleteLattice.summable.sum_le_tsum (Finset.range T) fun _ _ ↦ zero_le).trans
      hnoise_bd.2).trans_eq (by rw [hW0_int])
  linarith

/-- **`L log L` strict sub-extinction**: for a countable-offspring multitype branching mechanism
with primitive mean matrix `M`, strictly positive right Perron eigenvector `r` (`M *ᵥ r = ρ • r`),
supercritical Perron root `1 < ρ`, and summable `L log L` moments
`∑' k, (p i k).toReal * (offspring i k j * log (offspring i k j)) < ∞`, every single-ancestor
zero-limit probability satisfies `canonicalZeroLimitProb p offspring r ρ i < 1`. -/
theorem canonicalZeroLimitProb_lt_one_of_llogL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) :
    ∀ i, canonicalZeroLimitProb p offspring r ρ i < 1 := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩; · exact fun i ↦ h.elim i
  let _ : ∀ i, MeasurableSpace (κ i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (κ i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hsumm (i j : ι) := summable_mul_cast_of_summable_mul_log (p i) _ (hllog i j)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have : Nonempty ι := ⟨i₀⟩
  refine canonicalZeroLimitProb_lt_one_forall_of_isPrimitive p offspring hsumm hprim
    (fun i ↦ (hr i).le) hρ0 hMr ⟨i₀, ?_⟩
  by_contra hge
  have hq1 := le_antisymm (canonicalZeroLimitProb_le_one p offspring r ρ i₀) (not_lt.mp hge)
  let ν := canonicalSubstMeasure p; let ℱ := canonicalSubstFiltration κ
  let n₀ : ι → ℕ := Pi.single i₀ 1; let β := canonicalSubstProcess offspring n₀
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring n₀
  have hW_ae0 : ∀ᵐ ω ∂ν, substLimit β r ρ ω = 0 :=
    (prob_compl_eq_zero_iff ((measurable_substLimit (fun s ↦
      (hcan.adapted s).mono (ℱ.le s) le_rfl) r ρ) (measurableSet_singleton 0))).mpr <| by
      rw [canonicalZeroLimitProb_eq_measureReal, Measure.real] at hq1
      have := congrArg ENNReal.ofReal hq1
      rwa [ENNReal.ofReal_toReal (measure_ne_top ν _), ENNReal.ofReal_one] at this
  have hrmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  have hrmax := (hr i₀).trans_le (Finset.le_sup' r (Finset.mem_univ i₀))
  obtain ⟨c, hc1, hcut⟩ := exists_trunc_cutoff_of_llogL p offspring hllog hρ
    (δ := Finset.univ.inf' Finset.univ_nonempty r /
      (2 * (Finset.univ.sup' Finset.univ_nonempty r * ρ⁻¹))) (by positivity)
  let γ := truncSubstProcess offspring c ρ n₀; let W_tr := substMartingale γ r ρ
  obtain ⟨K, hK_pos, hbd⟩ := truncSubstProcess_bounds p offspring hsumm hr hρ hMr i₀ hc1 hcut
  have hWtr_lim0 : ∀ᵐ ω ∂ν, Tendsto (fun T ↦ W_tr T ω) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_substLimit_countable hsumm hcan (fun i ↦ (hr i).le) hρ0 hMr,
      hW_ae0] with ω hc h0
    exact squeeze_zero (fun T ↦ substMartingale_nonneg γ (fun i ↦ (hr i).le) hρ0.le T ω)
      (fun T ↦ div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (truncSubstProcess_le _ _ _ _ T ω j)) (hr j).le)
        (pow_nonneg hρ0.le T)) (by rwa [h0] at hc)
  let B : ℝ := 4 * K / r i₀ + 1
  have hB_pos : 0 < B := add_pos (div_pos (mul_pos (by norm_num) hK_pos) (hr i₀)) zero_lt_one
  have hKB_lt : K / B < r i₀ / 4 := (div_lt_iff₀ hB_pos).mpr <| by
    have : r i₀ / 4 * B = K + r i₀ / 4 := by dsimp [B]; field_simp [(hr i₀).ne']
    linarith [hr i₀]
  have hm_W (T : ℕ) : Measurable (W_tr T) := (Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp ((measurable_pi_apply i).comp ((measurable_truncSubstProcess _ c ρ n₀
      T).mono (ℱ.le T) le_rfl))).mul_const _).div_const _
  have hmin_bdd (T ω) : ‖min (W_tr T ω) B‖ ≤ B := (Real.norm_of_nonneg
    (le_min (substMartingale_nonneg γ (fun i ↦ (hr i).le) hρ0.le T ω) hB_pos.le)).symm ▸
    min_le_right _ _
  have hmin_lim : Tendsto (fun T ↦ ∫ ω, min (W_tr T ω) B ∂ν) atTop (𝓝 0) :=
    (show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂ν from (integral_zero _ _).symm) ▸
      tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun T ↦
        ((hm_W T).min measurable_const).aestronglyMeasurable) (integrable_const B)
        (fun T ↦ .of_forall (hmin_bdd T)) (hWtr_lim0.mono fun ω hω ↦ by
          simpa only [min_eq_left hB_pos.le] using hω.min (tendsto_const_nhds (x := B)))
  obtain ⟨T, hT⟩ := (hmin_lim.eventually (gt_mem_nhds (div_pos (hr i₀) (by norm_num :
    (0 : ℝ) < 4)))).exists
  obtain ⟨hint_W, hint_WT2, hWT_lo, hWT_sq⟩ := hbd T
  have hint_min : Integrable (fun ω ↦ min (W_tr T ω) B) ν :=
    .of_bound ((hm_W T).min measurable_const).aestronglyMeasurable B (.of_forall (hmin_bdd T))
  have hint_rhs : Integrable (fun ω ↦ min (W_tr T ω) B + (W_tr T ω) ^ 2 / B) ν :=
    hint_min.add (hint_WT2.div_const B)
  have hWT_ub : ∫ ω, W_tr T ω ∂ν ≤ (∫ ω, min (W_tr T ω) B ∂ν) + K / B :=
    (integral_mono hint_W hint_rhs fun ω ↦ by
      by_cases hxB : W_tr T ω ≤ B
      · rw [min_eq_left hxB]; linarith [div_nonneg (sq_nonneg (W_tr T ω)) hB_pos.le]
      · rw [min_eq_right (not_le.mp hxB).le]
        have : W_tr T ω ≤ (W_tr T ω) ^ 2 / B := (le_div_iff₀ hB_pos).mpr (by nlinarith)
        linarith).trans <| by
      rw [integral_add hint_min (hint_WT2.div_const B), integral_div]
      linarith [div_le_div_of_nonneg_right hWT_sq hB_pos.le]
  linarith [hWT_lo, hWT_ub, hT, hKB_lt, show r i₀ / 4 = (r i₀ / 2) / 2 by ring]

/-- **`L log L` positivity on non-extinction**: for a supercritical primitive stochastic
substitution process with countable offspring choice spaces and summable `L log L` moments, the
martingale limit `substLimit α r ρ ω` is almost surely strictly positive on the survival event
`{ω | ∀ t, ∃ j, 0 < α t ω j}`. -/
theorem ae_substLimit_pos_of_llogL {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hMr : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) :
    ∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) → 0 < substLimit α r ρ ω :=
  ae_substLimit_pos_of_prob_eq_zero_lt_one_countable
    (fun i j ↦ summable_mul_cast_of_summable_mul_log (p i) _ (hllog i j)) hproc
    (fun i ↦ (hr i).le) (zero_lt_one.trans hρ) hMr
    (canonicalZeroLimitProb_lt_one_of_llogL p offspring hllog hprim hr hρ hMr)

/-- **Countable Kesten–Stigum survival growth and empirical type proportions under `L log L`**:
for a primitive supercritical countable-offspring stochastic substitution process satisfying the
`L log L` condition and normalized positive left Perron eigenvector `w` (`∑ i, w i = 1`,
`w ᵥ* M = perronRoot M • w`):
1. There exists a measurable nonnegative random variable `W` such that
   `(α t ω j : ℝ) / perronRoot M ^ t → w j * W ω` almost surely for all `j` and `0 < W ω` almost
   surely on the survival event `{∀ t, ∃ j, 0 < α t ω j}`.
2. Almost surely on the survival event, the total population `∑ j, (α t ω j : ℝ)` diverges to
   `+∞` and the empirical type proportions `(α t ω j : ℝ) / ∑ l, (α t ω l : ℝ)` converge to
   `w j` for every `j`. -/
theorem ae_tendsto_sum_atTop_and_ratio_of_llogL {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (countableOffspringMeanMatrix p offspring))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwM : w ᵥ* countableOffspringMeanMatrix p offspring =
      Matrix.perronRoot (countableOffspringMeanMatrix p offspring) • w) :
    (∃ W : Ω → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun t ↦ (α t ω j : ℝ) /
        Matrix.perronRoot (countableOffspringMeanMatrix p offspring) ^ t) atTop
        (𝓝 (w j * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) →
      Tendsto (fun t ↦ ∑ j, (α t ω j : ℝ)) atTop atTop ∧
      ∀ j, Tendsto (fun t ↦ (α t ω j : ℝ) / ∑ l, (α t ω l : ℝ)) atTop (𝓝 (w j))) := by
  have : Nonempty ι := by by_contra! h; simp at hw_sum
  have hsumm (i j : ι) := summable_mul_cast_of_summable_mul_log (p i) _ (hllog i j)
  set M := countableOffspringMeanMatrix p offspring; set ρ := Matrix.perronRoot M
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨r₀, _, _, hr₀, _, _, hMr₀, _, _⟩ := Matrix.exists_perronProjection_of_isPrimitive hprim
  have hdot : 0 < w ⬝ᵥ r₀ := Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hr₀ i)) Finset.univ_nonempty
  let r : ι → ℝ := (w ⬝ᵥ r₀)⁻¹ • r₀
  have hr : ∀ i, 0 < r i := fun i ↦ mul_pos (inv_pos.mpr hdot) (hr₀ i)
  have hwr : w ⬝ᵥ r = 1 := by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdot.ne']
  have hMr : M *ᵥ r = ρ • r := by rw [Matrix.mulVec_smul, hMr₀, smul_comm]
  have hcoord := ae_tendsto_div_pow_countable hsumm hproc hr hwr hρ hMr hwM hprim
  have hpos := ae_substLimit_pos_of_llogL hllog hproc hprim hr hρ hMr
  refine ⟨⟨substLimit α r ρ, measurable_substLimit (fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl)
    r ρ, substLimit_nonneg α (fun i ↦ (hr i).le) hρ0.le, hcoord, hpos⟩, ?_⟩
  filter_upwards [hcoord, ae_tendsto_sum_div_pow_countable hsumm hproc hr hwr hρ hMr hwM hprim,
    hpos] with ω hc hs hp hsurv
  have hs1 : Tendsto (fun t ↦ (∑ j, (α t ω j : ℝ)) / ρ ^ t) atTop (𝓝 (substLimit α r ρ ω)) := by
    simpa [hw_sum] using hs
  have hW_pos : 0 < substLimit α r ρ ω := hp hsurv
  refine ⟨(Filter.Tendsto.pos_mul_atTop hW_pos hs1 (tendsto_pow_atTop_atTop_of_one_lt hρ)).congr
    fun t ↦ div_mul_cancel₀ _ (pow_ne_zero t hρ0.ne'), fun j ↦ ?_⟩
  simpa [mul_div_cancel_right₀ (w j) hW_pos.ne'] using
    ((hc j).div hs1 hW_pos.ne').congr fun t ↦ div_div_div_cancel_right₀ (pow_ne_zero t hρ0.ne') _ _

end LLogLNonDegeneracy

/-! ### 2. Infinite-support geometric Kesten–Stigum example -/

section Witness

private def ksGeomPMF : PMF ℕ :=
  ⟨fun k ↦ ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_; have hr : (1 / 2 : ℝ≥0) < 1 := by norm_num
    rw [ENNReal.tsum_mul_left, show (fun k : ℕ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k) =
        fun k ↦ (((1 / 2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) from funext fun k ↦ (ENNReal.coe_pow _ k).symm,
      ← ENNReal.coe_tsum (NNReal.summable_geometric hr), NNReal.tsum_geometric hr,
      ← ENNReal.coe_mul, mul_inv_cancel₀ (tsub_pos_of_lt hr).ne', ENNReal.coe_one]⟩

private lemma ksGeomPMF_toReal (k : ℕ) : (ksGeomPMF k).toReal = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  change (((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_sub (by norm_num)]; norm_num

/-- Infinite-support `ℕ`-indexed geometric two-type witness on `Fin 2` verifying all hypotheses
and conclusions of `ae_tendsto_div_pow_countable`, `canonicalZeroLimitProb_lt_one_of_llogL`, and
`ae_tendsto_sum_atTop_and_ratio_of_llogL` on a nontrivial probability space. -/
private theorem witness_fin2_countable_kesten_stigum :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF ℕ)
      (offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      let r : Fin 2 → ℝ := ![1, 1]
      let l : Fin 2 → ℝ := ![2 / 3, 1 / 3]
      let ρ : ℝ := 3
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      (∀ i : Fin 2, ((p i).map (offspring i)).support.Infinite) ∧
      (∀ i j : Fin 2, Summable fun k ↦
        (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ))) ∧
      (countableOffspringMeanMatrix p offspring).IsPrimitive ∧
      Matrix.perronRoot (countableOffspringMeanMatrix p offspring) = ρ ∧
      countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r ∧
      l ᵥ* countableOffspringMeanMatrix p offspring = ρ • l ∧
      (∀ i : Fin 2, canonicalZeroLimitProb p offspring r ρ i < 1) ∧
      (∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω) ∧
      (∀ᵐ ω ∂μ, ∀ j : Fin 2,
        Tendsto (fun t ↦ (α t ω j : ℝ) / ρ ^ t) atTop (𝓝 (l j * substLimit α r ρ ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ∑ j : Fin 2, (α t ω j : ℝ)) atTop atTop ∧
        ∀ j : Fin 2, Tendsto (fun t ↦ (α t ω j : ℝ) / ∑ m : Fin 2, (α t ω m : ℝ)) atTop
          (𝓝 (l j))) := by
  let p : ∀ _ : Fin 2, PMF ℕ := fun _ ↦ ksGeomPMF
  let offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ) := fun _ k ↦ ![k + 1, 1]
  let α₀ : Fin 2 → ℕ := Pi.single 0 1; let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ ℕ)
  let μ := canonicalSubstMeasure p; let ℱ := canonicalSubstFiltration (ι := Fin 2) (fun _ ↦ ℕ)
  let α := canonicalSubstProcess offspring α₀; set M := countableOffspringMeanMatrix p offspring
  have hΩ : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring α₀
  have hinf (i : Fin 2) : ((p i).map (offspring i)).support.Infinite := by
    rw [PMF.support_map]
    refine Set.infinite_of_injective_forall_mem (f := offspring i)
      (fun _ _ h ↦ by simpa [offspring] using congrFun h 0) fun k ↦ ⟨k, fun h ↦ ?_, rfl⟩
    have h0 := ksGeomPMF_toReal k; rw [show ksGeomPMF k = p i k from rfl, h, ENNReal.toReal_zero]
      at h0; linarith [show (0 : ℝ) < 1 / 2 * (1 / 2) ^ k by positivity]
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs0 := ENNReal.summable_toReal ksGeomPMF.tsum_coe_ne_top
  have hs1 : Summable fun k : ℕ ↦ (ksGeomPMF k).toReal * (k : ℝ) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 / 2 : ℝ)).congr
      fun _ ↦ by rw [ksGeomPMF_toReal]; ring
  have hs2 : Summable fun k : ℕ ↦ (ksGeomPMF k).toReal * (k : ℝ) ^ 2 :=
    ((hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 / 2 : ℝ)).congr
      fun _ ↦ by rw [ksGeomPMF_toReal]; ring
  have hs_sq1 : Summable fun k : ℕ ↦ (ksGeomPMF k).toReal * ((k : ℝ) + 1) ^ 2 :=
    ((hs2.add (hs1.mul_left 2)).add hs0).congr fun _ ↦ by ring
  have hllog (i j : Fin 2) : Summable fun k ↦
      (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)) :=
    .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by fin_cases j <;> simp [offspring])))) (fun k ↦ by
      have h1 : (1 : ℝ) ≤ offspring i k j := by fin_cases j <;> simp [offspring]
      have h2 : (offspring i k j : ℝ) ≤ k + 1 := by fin_cases j <;> simp [offspring]
      have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
      exact mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg) hs_sq1
  have hsumm (i j : Fin 2) := summable_mul_cast_of_summable_mul_log (p i) _ (hllog i j)
  have hone : ∑' k : ℕ, (ksGeomPMF k).toReal = 1 := by
    rw [tsum_congr ksGeomPMF_toReal, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
      (by norm_num)]; norm_num
  have hmean (i : Fin 2) : M i 0 = 2 ∧ M i 1 = 1 := ⟨by
    dsimp only [M]; rw [countableOffspringMeanMatrix_apply,
      show (fun k : ℕ ↦ (p i k).toReal * (offspring i k 0 : ℝ)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (ksGeomPMF k).toReal from
        funext fun _ ↦ by simp [p, offspring, ksGeomPMF_toReal]; ring,
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 / 2 : ℝ)).tsum_add hs0,
      tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm, hone]; norm_num,
    by dsimp only [M]; rw [countableOffspringMeanMatrix_apply]; simpa [p, offspring] using hone⟩
  let r : Fin 2 → ℝ := ![1, 1]; let l : Fin 2 → ℝ := ![2 / 3, 1 / 3]; let ρ : ℝ := 3
  have hr : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hl : ∀ i : Fin 2, 0 < l i := fun i ↦ by fin_cases i <;> norm_num [l]
  have hlr : l ⬝ᵥ r = 1 := by simp [dotProduct, Fin.sum_univ_two, l, r]; norm_num
  have hl_sum : ∑ i : Fin 2, l i = 1 := by simp [Fin.sum_univ_two, l]; norm_num
  have hρ1 : 1 < ρ := by norm_num [ρ]
  have hprim : M.IsPrimitive := ⟨countableOffspringMeanMatrix_nonneg p offspring, ⟨1, Nat.one_pos,
    fun i j ↦ by rw [pow_one]; fin_cases j <;> simp [(hmean i).1, (hmean i).2]⟩⟩
  have hMr : M *ᵥ r = ρ • r := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (hmean _).1, (hmean _).2, r, ρ] <;> norm_num
  have hlM : l ᵥ* M = ρ • l := by
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      (hmean 0).1, (hmean 1).1, (hmean 0).2, (hmean 1).2, l, ρ] <;> norm_num
  have hroot := Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim.isIrreducible (by norm_num [ρ])
    hr hMr
  have hsurv (ω : Ω) (t : ℕ) : ∃ j : Fin 2, 0 < α t ω j :=
    Nat.rec ⟨0, by simp [α, α₀, canonicalSubstProcess_zero]⟩ (fun t ⟨i₀, hi₀⟩ ↦ ⟨1, by
      rw [show α (t + 1) ω 1 = canonicalSubstStep offspring t (α t ω) ω 1 by
        simp [α, canonicalSubstProcess_succ], canonicalSubstStep_apply]
      exact lt_of_lt_of_le (by simpa [offspring] using hi₀) (Finset.single_le_sum
        (f := fun i ↦ ∑ q ∈ Finset.range (α t ω i), offspring i (ω (t, i, q) i) 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))⟩) t
  exact ⟨Ω, hΩ, inferInstance, ℱ, μ, inferInstance, p, offspring, α, hproc, hinf, hllog, hprim,
    hroot, hMr, hlM, canonicalZeroLimitProb_lt_one_of_llogL p offspring hllog hprim hr hρ1 hMr,
    (ae_substLimit_pos_of_llogL hllog hproc hprim hr hρ1 hMr).mono fun ω hω ↦ hω (hsurv ω),
    ae_tendsto_div_pow_countable hsumm hproc hr hlr hρ1 hMr hlM hprim,
    (ae_tendsto_sum_atTop_and_ratio_of_llogL hllog hproc hprim (hroot ▸ hρ1) hl hl_sum
      (hroot ▸ hlM)).2.mono fun ω hω ↦ hω (hsurv ω)⟩

end Witness

end ProbabilityTheory
