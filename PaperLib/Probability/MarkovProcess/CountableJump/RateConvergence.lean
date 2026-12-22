module

public import PaperLib.Probability.MarkovProcess.CountableJump.Kolmogorov
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Rate-Matrix Convergence and Total-Variation Ergodicity for Countable Jump Processes

Uniform-on-compact-time rate-matrix perturbation convergence in total variation and continuous-time
total-variation ergodicity to an invariant probability measure for countable-state Markov jump
processes (concrete `Bool` and `ℕ` witnesses live in
`PaperLib.Probability.MarkovProcess.CountableJump.Witnesses`):

1. **Scheffé's lemma on countable spaces and uniform-on-compact rate-matrix convergence**:
   `ProbabilityTheory.tendsto_tsum_abs_sub_zero_of_nonneg`,
   `ProbabilityTheory.tendsto_biSup_tsum_abs_jumpTruncProb_sub_of_tendsto_rate`,
   `ProbabilityTheory.jumpTruncProb_tendsto_of_tendsto_rate`,
   `ProbabilityTheory.tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate`,
   `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_of_tendsto_rate`, and
   `ProbabilityTheory.tendsto_jumpTransitionKernel_real_of_tendsto_rate` (along any filter `l`
   without countably-generated assumptions).
2. **Continuous-time total-variation ergodicity**:
   `ProbabilityTheory.antitone_tvDist_jumpTransitionKernel_invariant`,
   `ProbabilityTheory.tvDist_jumpTransitionKernel_le_of_le`,
   `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_comp_atTop_of_invariant`, and
   `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant`.

## Main declarations

* `ProbabilityTheory.tendsto_tsum_abs_sub_zero_of_nonneg`,
  `ProbabilityTheory.tendsto_biSup_tsum_abs_jumpTruncProb_sub_of_tendsto_rate`,
  `ProbabilityTheory.jumpTruncProb_tendsto_of_tendsto_rate`,
  `ProbabilityTheory.tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate`,
  `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_of_tendsto_rate`,
  `ProbabilityTheory.tendsto_jumpTransitionKernel_real_of_tendsto_rate`.
* `ProbabilityTheory.antitone_tvDist_jumpTransitionKernel_invariant`,
  `ProbabilityTheory.tvDist_jumpTransitionKernel_le_of_le`,
  `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_comp_atTop_of_invariant`,
  `ProbabilityTheory.tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant`.

## References

* Peter W. Glynn, Zeyu Zheng, *Approximation of Markov chain expectations and the key role of
  stationary distribution convergence*, arXiv:2505.03168 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Scheffé's Lemma and Uniform-on-Compact Rate-Matrix Convergence -/

section RateConvergence

private lemma tendsto_finset_sum_zero {ι β : Type*} {l : Filter ι} (F : Finset β)
    (f : β → ι → ℝ) (hf : ∀ b ∈ F, Tendsto (f b) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑ b ∈ F, f b n) l (𝓝 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h_a : Tendsto (f a) l (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have h_s : Tendsto (fun n ↦ ∑ b ∈ s, f b n) l (𝓝 0) :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h_a.add h_s

private lemma exists_finset_tsum_sub_lt {β : Type*} {f : β → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset β, (∑' y, f y) - ∑ y ∈ F, f y < ε := by
  have hmem : Metric.ball (∑' y, f y) ε ∈ 𝓝 (∑' y, f y) := Metric.ball_mem_nhds _ hε
  obtain ⟨F, hF⟩ := (hf.hasSum.eventually hmem).exists
  refine ⟨F, ?_⟩
  change dist (∑ y ∈ F, f y) (∑' y, f y) < ε at hF
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hf.sum_le_tsum F (fun y _ ↦ hf_nn y)))] at hF
  exact hF

private lemma summable_and_tsum_measureReal_singleton {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] :
    Summable (fun y : S ↦ μ.real {y}) ∧ (∑' y : S, μ.real {y}) = 1 := by
  have hsum : (∑' y : S, μ {y}) = 1 := by
    rw [← measure_iUnion (fun x y h ↦ Set.disjoint_singleton.mpr h)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
  have hsumm : Summable (fun y : S ↦ μ.real {y}) :=
    ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)
  have htsum : (∑' y : S, μ.real {y}) = 1 := by
    have h' : (∑' y : S, (μ {y}).toReal) = (∑' y : S, μ {y}).toReal :=
      (ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)).symm
    simpa only [Measure.real, hsum, ENNReal.toReal_one] using h'
  exact ⟨hsumm, htsum⟩

private lemma biSup_Icc_le_of_nonneg {T : ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ≤ C) :
    (⨆ t ∈ Set.Icc (0 : ℝ) T, f t) ≤ C := by
  refine ciSup_le fun t ↦ ?_
  by_cases ht : t ∈ Set.Icc (0 : ℝ) T
  · have : Unique (t ∈ Set.Icc (0 : ℝ) T) := ⟨⟨ht⟩, fun _ ↦ rfl⟩
    rw [ciSup_unique]
    exact hle t ht
  · have : IsEmpty (t ∈ Set.Icc (0 : ℝ) T) := ⟨ht⟩
    rw [Real.iSup_of_isEmpty]
    exact hC

private lemma le_biSup_Icc_of_bdd {T : ℝ} (f : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) T, f s ≤ B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    f t ≤ ⨆ s ∈ Set.Icc (0 : ℝ) T, f s := by
  have hbdd : BddAbove (Set.range fun s : ℝ ↦ ⨆ (_ : s ∈ Set.Icc (0 : ℝ) T), f s) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only
    by_cases hs : s ∈ Set.Icc (0 : ℝ) T
    · have : Unique (s ∈ Set.Icc (0 : ℝ) T) := ⟨⟨hs⟩, fun _ ↦ rfl⟩
      rw [ciSup_unique]
      exact hle s hs
    · have : IsEmpty (s ∈ Set.Icc (0 : ℝ) T) := ⟨hs⟩
      rw [Real.iSup_of_isEmpty]
      exact hB
  have : Unique (t ∈ Set.Icc (0 : ℝ) T) := ⟨⟨ht⟩, fun _ ↦ rfl⟩
  calc f t = ⨆ (_ : t ∈ Set.Icc (0 : ℝ) T), f t := (ciSup_unique (s := fun _ ↦ f t)).symm
    _ ≤ ⨆ s ∈ Set.Icc (0 : ℝ) T, f s := le_ciSup hbdd t

private lemma abs_exp_neg_mul_sub_le {a b t T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |Real.exp (-a * t) - Real.exp (-b * t)| ≤ |a - b| * T := by
  have hexp_le : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
    intro u v huv hv0
    have h1 : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
    have h2 : 0 ≤ 1 - Real.exp (u - v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr huv))
    have h3 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv0
    have hid : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hid]
    exact (mul_le_of_le_one_left h2 h3).trans h1
  have hu0 : -a * t ≤ 0 := by nlinarith [ht.1]
  have hv0 : -b * t ≤ 0 := by nlinarith [ht.1]
  have hstep : |Real.exp (-a * t) - Real.exp (-b * t)| ≤ |a - b| * t := by
    rcases le_total (-a * t) (-b * t) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))]
      have h := hexp_le hle hv0
      have h2 : (a - b) * t ≤ |a - b| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hge))]
      have h := hexp_le hge hu0
      have h2 : (b - a) * t ≤ |a - b| * t := by
        rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
      linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))

private lemma tendsto_tsum_mul_zero_of_bdd {ι β : Type*} {l : Filter ι} {w : β → ℝ}
    (hw_nn : ∀ z, 0 ≤ w z) (hw_sum : Summable w) {u : ι → β → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu_nn : ∀ n z, 0 ≤ u n z) (hu_le : ∀ n z, u n z ≤ B)
    (hu_tend : ∀ z, Tendsto (fun n ↦ u n z) l (𝓝 0)) :
    Tendsto (fun n ↦ ∑' z : β, w z * u n z) l (𝓝 0) := by
  have hsum_n : ∀ n, Summable (fun z ↦ w z * u n z) := fun n ↦
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hw_nn z) (hu_nn n z))
      (fun z ↦ mul_le_mul_of_nonneg_left (hu_le n z) (hw_nn z)) (hw_sum.mul_right B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB1 : 0 < B + 1 := by linarith
  have hε_scaled : 0 < ε / (2 * (B + 1)) := div_pos hε (by positivity)
  obtain ⟨G, hG⟩ := exists_finset_tsum_sub_lt hw_nn hw_sum hε_scaled
  have hfin : Tendsto (fun n ↦ ∑ z ∈ G, w z * u n z) l (𝓝 0) :=
    tendsto_finset_sum_zero G _ fun z _ ↦ by
      simpa using (tendsto_const_nhds (x := w z)).mul (hu_tend z)
  filter_upwards [Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun z ↦ mul_nonneg (hw_nn z) (hu_nn n z))]
  have hfn : (∑ z ∈ G, w z * u n z) < ε / 2 := by
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hw_nn z) (hu_nn n z))] at hn
  have hsplit := ((hsum_n n).sum_add_tsum_subtype_compl G).symm
  have htail_le : (∑' z : {z // z ∉ G}, w z.val * u n z.val) ≤
      (B + 1) * ∑' z : {z // z ∉ G}, w z.val := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum
      (fun z ↦ by
        have h1 : u n z.val ≤ B + 1 := (hu_le n z.val).trans (by linarith)
        nlinarith [hw_nn z.val])
      ((hsum_n n).comp_injective Subtype.val_injective)
      ((hw_sum.comp_injective Subtype.val_injective).mul_left (B + 1))
  have hw_split : (∑' z : {z // z ∉ G}, w z.val) = (∑' z, w z) - ∑ z ∈ G, w z := by
    linarith [(hw_sum.sum_add_tsum_subtype_compl G).symm]
  rw [hw_split] at htail_le
  have htail_lt : (B + 1) * ((∑' z, w z) - ∑ z ∈ G, w z) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hG hB1
    have hsimp : (B + 1) * (ε / (2 * (B + 1))) = ε / 2 := by
      field_simp [hB1.ne']
    linarith
  linarith [hsplit, htail_le, htail_lt, hfn]

/-- **Generalized Scheffé's lemma on discrete spaces**: if `a n y ≥ 0` is summable with
`∑' y, a n y → L` along `l`, `aInf y ≥ 0` is summable with `∑' y, aInf y = L`, and
`a n y → aInf y` pointwise for every `y : β`, then `∑' y, |a n y - aInf y| → 0` along `l`. -/
theorem tendsto_tsum_abs_sub_zero_of_nonneg {ι β : Type*} {l : Filter ι}
    {a : ι → β → ℝ} {aInf : β → ℝ} {L : ℝ}
    (ha_nn : ∀ n y, 0 ≤ a n y) (ha_sum : ∀ n, Summable (a n))
    (haInf_nn : ∀ y, 0 ≤ aInf y) (haInf_sum : Summable aInf) (haInf_tsum : (∑' y, aInf y) = L)
    (hpt : ∀ y, Tendsto (fun n ↦ a n y) l (𝓝 (aInf y)))
    (htot : Tendsto (fun n ↦ ∑' y, a n y) l (𝓝 L)) :
    Tendsto (fun n ↦ ∑' y, |a n y - aInf y|) l (𝓝 0) := by
  have hpos_le : ∀ n y, max (aInf y - a n y) 0 ≤ aInf y := fun n y ↦
    max_le (sub_le_self _ (ha_nn n y)) (haInf_nn y)
  have hpos_sum : ∀ n, Summable (fun y ↦ max (aInf y - a n y) 0) := fun n ↦
    Summable.of_nonneg_of_le (fun y ↦ le_max_right _ _) (hpos_le n) haInf_sum
  have hpos_tendsto : Tendsto (fun n ↦ ∑' y, max (aInf y - a n y) 0) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨F, hF⟩ := exists_finset_tsum_sub_lt haInf_nn haInf_sum hε2
    have htail_le : ∀ n : ι,
        (∑' y, max (aInf y - a n y) 0) ≤
          (∑ y ∈ F, max (aInf y - a n y) 0) + ((∑' y, aInf y) - ∑ y ∈ F, aInf y) := fun n ↦ by
      have hsplit_max := ((hpos_sum n).sum_add_tsum_subtype_compl F).symm
      have hsplit_inf := (haInf_sum.sum_add_tsum_subtype_compl F).symm
      have hle_tail : (∑' y : {y // y ∉ F}, max (aInf y - a n y) 0) ≤
          ∑' y : {y // y ∉ F}, aInf y :=
        Summable.tsum_le_tsum (fun y ↦ hpos_le n y.val)
          ((hpos_sum n).comp_injective Subtype.val_injective)
          (haInf_sum.comp_injective Subtype.val_injective)
      linarith [hsplit_max, hsplit_inf, hle_tail]
    have hfin_tend : Tendsto (fun n ↦ ∑ y ∈ F, max (aInf y - a n y) 0) l (𝓝 0) := by
      refine tendsto_finset_sum_zero F _ fun y _ ↦ ?_
      have hsub : Tendsto (fun n ↦ aInf y - a n y) l (𝓝 (aInf y - aInf y)) :=
        (tendsto_const_nhds (x := aInf y)).sub (hpt y)
      rw [sub_self] at hsub
      simpa using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
    filter_upwards [Metric.tendsto_nhds.mp hfin_tend (ε / 2) hε2] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun y ↦ le_max_right _ _)]
    have hfn : (∑ y ∈ F, max (aInf y - a n y) 0) < ε / 2 := by
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)] at hn
    exact (htail_le n).trans_lt ((add_lt_add hfn hF).trans_eq (add_halves ε))
  have heq_abs : ∀ n y, |a n y - aInf y| = 2 * max (aInf y - a n y) 0 + (a n y - aInf y) := by
    intro n y
    rcases le_or_gt (a n y) (aInf y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_pos (sub_pos.mpr h), max_eq_right (sub_nonpos.mpr h.le)]; ring
  have htsum_eq : ∀ n, (∑' y, |a n y - aInf y|) =
      2 * (∑' y, max (aInf y - a n y) 0) + ((∑' y, a n y) - L) := fun n ↦ by
    simp_rw [heq_abs n]
    rw [Summable.tsum_add ((hpos_sum n).mul_left 2) ((ha_sum n).sub haInf_sum),
      tsum_mul_left, Summable.tsum_sub (ha_sum n) haInf_sum, haInf_tsum]
  simp_rw [htsum_eq]
  have hlim : Tendsto (fun n ↦ 2 * (∑' y, max (aInf y - a n y) 0) + ((∑' y, a n y) - L)) l
      (𝓝 (2 * 0 + (L - L))) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hpos_tendsto).add
      (htot.sub (tendsto_const_nhds (x := L)))
  simpa using hlim

private lemma tsum_abs_jumpTruncProb_sub_le_two {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    (∑' y : S, |jumpTruncProb Q₁ m t x y - jumpTruncProb Q₂ m t x y|) ≤ 2 := by
  have hs1 := summable_jumpTruncProb Q₁ m t x
  have hs2 := summable_jumpTruncProb Q₂ m t x
  have hpt : ∀ y : S, |jumpTruncProb Q₁ m t x y - jumpTruncProb Q₂ m t x y| ≤
      jumpTruncProb Q₁ m t x y + jumpTruncProb Q₂ m t x y := fun y ↦ by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (jumpTruncProb_nonneg Q₁ m t x y),
      abs_of_nonneg (jumpTruncProb_nonneg Q₂ m t x y)]
  calc (∑' y : S, |jumpTruncProb Q₁ m t x y - jumpTruncProb Q₂ m t x y|)
      ≤ ∑' y : S, (jumpTruncProb Q₁ m t x y + jumpTruncProb Q₂ m t x y) :=
        Summable.tsum_le_tsum hpt (hs1.sub hs2).abs (hs1.add hs2)
    _ = (∑' y : S, jumpTruncProb Q₁ m t x y) + ∑' y : S, jumpTruncProb Q₂ m t x y :=
        hs1.tsum_add hs2
    _ ≤ 1 + 1 := add_le_add (tsum_jumpTruncProb_le_one Q₁ m ht x)
        (tsum_jumpTruncProb_le_one Q₂ m ht x)
    _ = 2 := by norm_num

private def truncL1Sup {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q₁ Q₂ : S → S → ℝ) (m : ℕ) (T : ℝ) (x : S) : ℝ :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T, ∑' y : S, |jumpTruncProb Q₁ m t x y - jumpTruncProb Q₂ m t x y|

private lemma truncL1Sup_le_two {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) (T : ℝ) (x : S) :
    truncL1Sup Q₁ Q₂ m T x ≤ 2 :=
  biSup_Icc_le_of_nonneg (by norm_num) fun _ ht ↦
    tsum_abs_jumpTruncProb_sub_le_two Q₁ Q₂ m ht.1 x

private lemma truncL1Sup_nonneg {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : S) :
    0 ≤ truncL1Sup Q₁ Q₂ m T x :=
  le_trans (tsum_nonneg fun _ ↦ abs_nonneg _)
    (le_biSup_Icc_of_bdd _ (by norm_num)
      (fun _ hs ↦ tsum_abs_jumpTruncProb_sub_le_two Q₁ Q₂ m hs.1 x) ⟨le_rfl, hT⟩)

private lemma truncL1Sup_symm {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) (m : ℕ) (T : ℝ) (x : S) :
    truncL1Sup Q₁ Q₂ m T x = truncL1Sup Q₂ Q₁ m T x := by
  simp only [truncL1Sup, abs_sub_comm]

private lemma ofReal_abs_sub_le_of_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d₁ d₂ : ℝ≥0∞}
    (h1 : ENNReal.ofReal a ≤ ENNReal.ofReal b + d₁)
    (h2 : ENNReal.ofReal b ≤ ENNReal.ofReal a + d₂) :
    ENNReal.ofReal |a - b| ≤ d₁ + d₂ := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have heq : ENNReal.ofReal b + ENNReal.ofReal (a - b) = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add hb (sub_nonneg.mpr hba), add_sub_cancel]
    have hle : ENNReal.ofReal b + ENNReal.ofReal (a - b) ≤ ENNReal.ofReal b + d₁ := heq ▸ h1
    exact ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle).trans le_self_add
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    have heq : ENNReal.ofReal a + ENNReal.ofReal (b - a) = ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr hab), add_sub_cancel]
    have hle : ENNReal.ofReal a + ENNReal.ofReal (b - a) ≤ ENNReal.ofReal a + d₂ := heq ▸ h2
    exact ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle).trans le_add_self

private def backwardExcessIntegrand {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) (m : ℕ) (t T : ℝ) (x y : S) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) *
      (∑' z : {z // z ≠ x},
        ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)) +
    (∑' z : {z // z ≠ x},
      ENNReal.ofReal |Q₁ x z - Q₂ x z| * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)) +
    (∑' z : {z // z ≠ x},
      ENNReal.ofReal (Q₂ x z) *
        ENNReal.ofReal |jumpTruncProb Q₁ m (t - s) z y - jumpTruncProb Q₂ m (t - s) z y|)

private def backwardStepExcess {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) (m : ℕ) (t T : ℝ) (x y : S) : ℝ≥0∞ :=
  ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y| +
    ∫⁻ s in Set.Ioc 0 t, backwardExcessIntegrand Q₁ Q₂ m t T x y s

private lemma measurable_backwardExcessIntegrand {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) (t T : ℝ) (x y : S) :
    Measurable (backwardExcessIntegrand Q₁ Q₂ m t T x y) :=
  ((measurable_const.mul (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
    ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)) fun z ↦
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_jumpTruncProb Q₁ m z.val y).comp (measurable_const.sub measurable_id))))).add
  (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
    ENNReal.ofReal |Q₁ x z - Q₂ x z| * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y))
    fun z ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_jumpTruncProb Q₁ m z.val y).comp (measurable_const.sub measurable_id))))).add
  (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
    ENNReal.ofReal (Q₂ x z) *
      ENNReal.ofReal |jumpTruncProb Q₁ m (t - s) z y - jumpTruncProb Q₂ m (t - s) z y|)
    fun z ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (((measurable_jumpTruncProb Q₁ m z.val y).comp (measurable_const.sub measurable_id)).sub
          ((measurable_jumpTruncProb Q₂ m z.val y).comp (measurable_const.sub measurable_id))))))

private lemma ofReal_jumpTruncProb_succ_le_add_excess {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ)
    [IsConservativeRateMatrix Q₁] [IsConservativeRateMatrix Q₂] (m : ℕ)
    {t T : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x y : S) :
    ENNReal.ofReal (jumpTruncProb Q₁ (m + 1) t x y) ≤
      ENNReal.ofReal (jumpTruncProb Q₂ (m + 1) t x y) +
        backwardStepExcess Q₁ Q₂ m t T x y := by
  rw [jumpTruncProb_succ_eq_backward Q₁ m ht.1 x y,
    jumpTruncProb_succ_eq_backward Q₂ m ht.1 x y, backwardStepExcess]
  have ha : ENNReal.ofReal (jumpTruncProb Q₁ 1 t x y) ≤
      ENNReal.ofReal (jumpTruncProb Q₂ 1 t x y) +
        ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y| := by
    rw [← ENNReal.ofReal_add (jumpTruncProb_nonneg Q₂ 1 t x y) (abs_nonneg _)]
    have habs := le_abs_self (jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let S₁ : ℝ → ℝ≥0∞ := fun s ↦ ∑' z : {z // z ≠ x},
    ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)
  let S₂ : ℝ → ℝ≥0∞ := fun s ↦ ∑' z : {z // z ≠ x},
    ENNReal.ofReal (Q₂ x z) * ENNReal.ofReal (jumpTruncProb Q₂ m (t - s) z y)
  let g₂ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * S₂ s
  have hg₂_meas : Measurable g₂ :=
    (ENNReal.measurable_ofReal.comp ((measurable_const_mul _).exp)).mul
      (Measurable.tsum (f := fun (z : {z // z ≠ x}) (s : ℝ) ↦
        ENNReal.ofReal (Q₂ x z) * ENNReal.ofReal (jumpTruncProb Q₂ m (t - s) z y)) fun z ↦
        measurable_const.mul (ENNReal.measurable_ofReal.comp
          ((measurable_jumpTruncProb Q₂ m z.val y).comp (measurable_const.sub measurable_id))))
  calc ENNReal.ofReal (jumpTruncProb Q₁ 1 t x y) +
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₁ x * s)) * S₁ s
      ≤ (ENNReal.ofReal (jumpTruncProb Q₂ 1 t x y) +
          ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y|) +
        ∫⁻ s in Set.Ioc 0 t, (g₂ s + backwardExcessIntegrand Q₁ Q₂ m t T x y s) := by
        refine add_le_add ha (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hexp_le : ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₁ x * s)) ≤
            ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) +
              ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _)
            (mul_nonneg (abs_nonneg _) (hs_Icc.1.trans hs_Icc.2))]
          have h := abs_exp_neg_mul_sub_le (jumpHoldingRate_nonneg Q₁ x)
            (jumpHoldingRate_nonneg Q₂ x) hs_Icc
          have habs := le_abs_self
            (Real.exp (-jumpHoldingRate Q₁ x * s) - Real.exp (-jumpHoldingRate Q₂ x * s))
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hexp2_le1 : ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (by nlinarith [jumpHoldingRate_nonneg Q₂ x, hs.1]))
        let D : ℝ≥0∞ :=
          (∑' z : {z // z ≠ x},
            ENNReal.ofReal |Q₁ x z - Q₂ x z| * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)) +
          (∑' z : {z // z ≠ x},
            ENNReal.ofReal (Q₂ x z) *
              ENNReal.ofReal |jumpTruncProb Q₁ m (t - s) z y - jumpTruncProb Q₂ m (t - s) z y|)
        have hsum_le : S₁ s ≤ S₂ s + D := by
          simp only [S₁, S₂, D, ← tsum_add]
          refine tsum_le_tsum fun z ↦ ?_
          have hqz : ENNReal.ofReal (Q₁ x z) ≤
              ENNReal.ofReal (Q₂ x z) + ENNReal.ofReal |Q₁ x z - Q₂ x z| := by
            rw [← ENNReal.ofReal_add
                (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
              (abs_nonneg _)]
            have habs := le_abs_self (Q₁ x z - Q₂ x z)
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have hpz : ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y) ≤
              ENNReal.ofReal (jumpTruncProb Q₂ m (t - s) z y) +
                ENNReal.ofReal |jumpTruncProb Q₁ m (t - s) z y -
                  jumpTruncProb Q₂ m (t - s) z y| := by
            rw [← ENNReal.ofReal_add (jumpTruncProb_nonneg Q₂ m (t - s) z.val y) (abs_nonneg _)]
            have habs := le_abs_self
              (jumpTruncProb Q₁ m (t - s) z y - jumpTruncProb Q₂ m (t - s) z y)
            exact ENNReal.ofReal_le_ofReal (by linarith)
          calc ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y)
              ≤ (ENNReal.ofReal (Q₂ x z) + ENNReal.ofReal |Q₁ x z - Q₂ x z|) *
                  ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y) :=
                mul_le_mul_of_nonneg_right hqz zero_le
            _ = ENNReal.ofReal (Q₂ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y) +
                  ENNReal.ofReal |Q₁ x z - Q₂ x z| *
                    ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y) := add_mul _ _ _
            _ ≤ ENNReal.ofReal (Q₂ x z) *
                  (ENNReal.ofReal (jumpTruncProb Q₂ m (t - s) z y) +
                    ENNReal.ofReal |jumpTruncProb Q₁ m (t - s) z y -
                      jumpTruncProb Q₂ m (t - s) z y|) +
                ENNReal.ofReal |Q₁ x z - Q₂ x z| *
                  ENNReal.ofReal (jumpTruncProb Q₁ m (t - s) z y) :=
                add_le_add (mul_le_mul_of_nonneg_left hpz zero_le) le_rfl
            _ = _ := by ring
        have hpart2 : ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * S₁ s ≤ g₂ s + D :=
          calc ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * S₁ s
              ≤ ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * (S₂ s + D) :=
                mul_le_mul_of_nonneg_left hsum_le zero_le
            _ = g₂ s + ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * D := mul_add _ _ _
            _ ≤ g₂ s + D := add_le_add le_rfl (mul_le_of_le_one_left zero_le hexp2_le1)
        calc ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₁ x * s)) * S₁ s
            ≤ (ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) +
                ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T)) * S₁ s :=
              mul_le_mul_of_nonneg_right hexp_le zero_le
          _ = ENNReal.ofReal (Real.exp (-jumpHoldingRate Q₂ x * s)) * S₁ s +
              ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) * S₁ s :=
              add_mul _ _ _
          _ ≤ (g₂ s + D) +
              ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) * S₁ s :=
              add_le_add hpart2 le_rfl
          _ = g₂ s + backwardExcessIntegrand Q₁ Q₂ m t T x y s := by
              simp only [backwardExcessIntegrand, S₁, D]; ring
    _ = _ := by
        rw [lintegral_add_left hg₂_meas]
        simp only [g₂, S₂]
        ring

private lemma summable_offDiag {S : Type*} (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (x : S) :
    Summable (fun z : {z // z ≠ x} ↦ Q x z.val) :=
  (IsConservativeRateMatrix.summable_row x).comp_injective Subtype.val_injective

private lemma tsum_excess_termA_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    (m : ℕ) {u T : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) (x : S) :
    (∑' y : S, ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) *
        ∑' z : {z // z ≠ x},
          ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m u z y)) ≤
      ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T *
        jumpHoldingRate Q₁ x) := by
  rw [ENNReal.tsum_mul_left, tsum_comm]
  have hz : ∀ z : {z // z ≠ x},
      (∑' y : S, ENNReal.ofReal (Q₁ x z) * ENNReal.ofReal (jumpTruncProb Q₁ m u z y)) ≤
        ENNReal.ofReal (Q₁ x z) := fun z ↦ by
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right zero_le ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ jumpTruncProb_nonneg Q₁ m u z y)
      (summable_jumpTruncProb Q₁ m u z), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (tsum_jumpTruncProb_le_one Q₁ m hu z)
  refine (mul_le_mul_of_nonneg_left (tsum_le_tsum hz) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun z : {z // z ≠ x} ↦ IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
      (summable_offDiag Q₁ x),
    tsum_offDiag_eq_jumpHoldingRate Q₁ x,
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hT)]

private lemma tsum_excess_termB_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (x : S) :
    (∑' y : S, ∑' z : {z // z ≠ x},
        ENNReal.ofReal |Q₁ x z - Q₂ x z| * ENNReal.ofReal (jumpTruncProb Q₁ m u z y)) ≤
      ENNReal.ofReal (∑' z : {z // z ≠ x}, |Q₁ x z - Q₂ x z|) := by
  rw [tsum_comm]
  have hz : ∀ z : {z // z ≠ x},
      (∑' y : S, ENNReal.ofReal |Q₁ x z - Q₂ x z| *
        ENNReal.ofReal (jumpTruncProb Q₁ m u z y)) ≤
        ENNReal.ofReal |Q₁ x z - Q₂ x z| := fun z ↦ by
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right zero_le ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ jumpTruncProb_nonneg Q₁ m u z y)
      (summable_jumpTruncProb Q₁ m u z), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (tsum_jumpTruncProb_le_one Q₁ m hu z)
  have hs_abs : Summable (fun z : {z // z ≠ x} ↦ |Q₁ x z.val - Q₂ x z.val|) :=
    ((summable_offDiag Q₁ x).sub (summable_offDiag Q₂ x)).abs
  exact (tsum_le_tsum hz).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs_abs).symm

private lemma tsum_excess_termC_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {u : ℝ} (U : S → ℝ)
    (hU_nn : ∀ z, 0 ≤ U z) (hU_le2 : ∀ z, U z ≤ 2)
    (hU_bd : ∀ z, (∑' y : S, |jumpTruncProb Q₁ m u z y - jumpTruncProb Q₂ m u z y|) ≤ U z)
    (x : S) :
    (∑' y : S, ∑' z : {z // z ≠ x},
        ENNReal.ofReal (Q₂ x z.val) *
          ENNReal.ofReal |jumpTruncProb Q₁ m u z.val y - jumpTruncProb Q₂ m u z.val y|) ≤
      ENNReal.ofReal (∑' z : {z // z ≠ x}, Q₂ x z.val * U z.val) := by
  rw [tsum_comm]
  have hz : ∀ z : {z // z ≠ x},
      (∑' y : S, ENNReal.ofReal (Q₂ x z.val) *
        ENNReal.ofReal |jumpTruncProb Q₁ m u z.val y - jumpTruncProb Q₂ m u z.val y|) ≤
        ENNReal.ofReal (Q₂ x z.val * U z.val) := fun z ↦ by
    rw [ENNReal.tsum_mul_left,
      ENNReal.ofReal_mul (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (((summable_jumpTruncProb Q₁ m u z.val).sub (summable_jumpTruncProb Q₂ m u z.val)).abs)]
    exact ENNReal.ofReal_le_ofReal (hU_bd z.val)
  have hs_u : Summable fun z : {z // z ≠ x} ↦ Q₂ x z.val * U z.val :=
    Summable.of_nonneg_of_le
      (fun z ↦ mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
          (hU_nn z.val))
      (fun z ↦ mul_le_mul_of_nonneg_left (hU_le2 z.val)
        (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm))
      ((summable_offDiag Q₂ x).mul_right 2)
  exact (tsum_le_tsum hz).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg
      (fun z : {z // z ≠ x} ↦
        mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm) (hU_nn z.val))
      hs_u).symm

private lemma tsum_backwardExcessIntegrand_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {t T s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Ioc 0 t) (U : S → ℝ) (hU_nn : ∀ z, 0 ≤ U z) (hU_le2 : ∀ z, U z ≤ 2)
    (hU_bd : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z,
      (∑' y : S, |jumpTruncProb Q₁ m r z y - jumpTruncProb Q₂ m r z y|) ≤ U z)
    (x : S) :
    (∑' y : S, backwardExcessIntegrand Q₁ Q₂ m t T x y s) ≤
      ENNReal.ofReal
        (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T * jumpHoldingRate Q₁ x +
          (∑' z : {z // z ≠ x}, |Q₁ x z.val - Q₂ x z.val|) +
          (∑' z : {z // z ≠ x}, Q₂ x z.val * U z.val)) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hts_Icc : t - s ∈ Set.Icc (0 : ℝ) T :=
    ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
  simp only [backwardExcessIntegrand]
  rw [tsum_add, tsum_add]
  refine (add_le_add
    (add_le_add (tsum_excess_termA_le Q₁ Q₂ m hts_Icc.1 hT x)
      (tsum_excess_termB_le Q₁ Q₂ m hts_Icc.1 x))
    (tsum_excess_termC_le Q₁ Q₂ m U hU_nn hU_le2 (hU_bd (t - s) hts_Icc) x)).trans_eq ?_
  rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (abs_nonneg _) hT) (jumpHoldingRate_nonneg Q₁ x))
      (tsum_nonneg fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_add
      (add_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) hT) (jumpHoldingRate_nonneg Q₁ x))
        (tsum_nonneg fun _ ↦ abs_nonneg _))
      (tsum_nonneg fun z : {z // z ≠ x} ↦
        mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm) (hU_nn z.val))]

private lemma tsum_backwardStepExcess_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q₁ Q₂ : S → S → ℝ) [IsConservativeRateMatrix Q₁]
    [IsConservativeRateMatrix Q₂] (m : ℕ) {t T : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (U : S → ℝ) (hU_nn : ∀ z, 0 ≤ U z) (hU_le2 : ∀ z, U z ≤ 2)
    (hU_bd : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z,
      (∑' y : S, |jumpTruncProb Q₁ m r z y - jumpTruncProb Q₂ m r z y|) ≤ U z)
    (x : S) :
    (∑' y : S, backwardStepExcess Q₁ Q₂ m t T x y) ≤
      ENNReal.ofReal
        (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T +
          T * (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T * jumpHoldingRate Q₁ x +
            (∑' z : {z // z ≠ x}, |Q₁ x z.val - Q₂ x z.val|) +
            (∑' z : {z // z ≠ x}, Q₂ x z.val * U z.val))) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  simp only [backwardStepExcess]
  rw [tsum_add, ← lintegral_tsum fun y ↦
    (measurable_backwardExcessIntegrand Q₁ Q₂ m t T x y).aemeasurable.restrict]
  have h1_sum : (∑' y : S,
        ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y|) ≤
      ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) := by
    classical
    have h1_eq : ∀ y : S,
        ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y| =
          if y = x then ENNReal.ofReal
            |Real.exp (-jumpHoldingRate Q₁ x * t) - Real.exp (-jumpHoldingRate Q₂ x * t)|
          else 0 := fun y ↦ by
      rw [jumpTruncProb_one_eq Q₁ ht.1 x y, jumpTruncProb_one_eq Q₂ ht.1 x y]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    rw [tsum_congr h1_eq, tsum_ite_eq]
    exact ENNReal.ofReal_le_ofReal
      (abs_exp_neg_mul_sub_le (jumpHoldingRate_nonneg Q₁ x) (jumpHoldingRate_nonneg Q₂ x) ht)
  set C : ℝ := |jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T * jumpHoldingRate Q₁ x +
    (∑' z : {z // z ≠ x}, |Q₁ x z.val - Q₂ x z.val|) +
    (∑' z : {z // z ≠ x}, Q₂ x z.val * U z.val) with hC_def
  have hC_nn : 0 ≤ C :=
    add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) hT) (jumpHoldingRate_nonneg Q₁ x))
      (tsum_nonneg fun _ ↦ abs_nonneg _))
      (tsum_nonneg fun z ↦ mul_nonneg
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (hU_nn z.val))
  calc (∑' y : S, ENNReal.ofReal |jumpTruncProb Q₁ 1 t x y - jumpTruncProb Q₂ 1 t x y|) +
        ∫⁻ s in Set.Ioc 0 t, ∑' y : S, backwardExcessIntegrand Q₁ Q₂ m t T x y s
      ≤ ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) +
          ∫⁻ _s in Set.Ioc 0 t, ENNReal.ofReal C :=
        add_le_add h1_sum (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
          tsum_backwardExcessIntegrand_le Q₁ Q₂ m ht hs U hU_nn hU_le2 hU_bd x)
    _ = ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) +
          ENNReal.ofReal t * ENNReal.ofReal C := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (ENNReal.ofReal C)]
    _ ≤ ENNReal.ofReal (|jumpHoldingRate Q₁ x - jumpHoldingRate Q₂ x| * T) +
          ENNReal.ofReal T * ENNReal.ofReal C :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ht.2) zero_le)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hT,
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hT) (mul_nonneg hT hC_nn), hC_def]

/-- **Uniform-on-compact-time `ℓ¹` convergence of `m`-jump truncated transition probabilities**
under entrywise rate-matrix convergence along an arbitrary filter `l`. -/
theorem tendsto_biSup_tsum_abs_jumpTruncProb_sub_of_tendsto_rate {S ι : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {l : Filter ι}
    (Qseq : ι → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Qseq n)]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hconv : ∀ x y, Tendsto (fun n ↦ Qseq n x y) l (𝓝 (Q x y)))
    (m : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : S) :
    Tendsto (fun n ↦ ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ∑' y : S, |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y|)
      l (𝓝 0) := by
  change Tendsto (fun n ↦ truncL1Sup (Qseq n) Q m T x) l (𝓝 0)
  induction m generalizing x with
  | zero =>
    have h0 : ∀ n : ι, truncL1Sup (Qseq n) Q 0 T x = 0 := fun n ↦
      le_antisymm (biSup_Icc_le_of_nonneg le_rfl fun _ _ ↦ by simp [jumpTruncProb_zero])
        (truncL1Sup_nonneg (Qseq n) Q 0 hT x)
    simp_rw [h0]
    exact tendsto_const_nhds
  | succ m ih =>
    have hq_lim : Tendsto (fun n ↦ jumpHoldingRate (Qseq n) x) l (𝓝 (jumpHoldingRate Q x)) := by
      simpa [jumpHoldingRate_def] using (hconv x x).neg
    have hq_diff : Tendsto (fun n ↦ |jumpHoldingRate (Qseq n) x - jumpHoldingRate Q x|)
        l (𝓝 0) := by
      have hsub := hq_lim.sub (tendsto_const_nhds (x := jumpHoldingRate Q x))
      rw [sub_self] at hsub
      simpa using hsub.abs
    have hrate_l1 : Tendsto (fun n ↦ ∑' z : {z // z ≠ x}, |Qseq n x z.val -
        Q x z.val|) l (𝓝 0) := by
      refine tendsto_tsum_abs_sub_zero_of_nonneg
        (fun n z ↦ IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (fun n ↦ summable_offDiag (Qseq n) x)
        (fun z ↦ IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (summable_offDiag Q x)
        (tsum_offDiag_eq_jumpHoldingRate Q x)
        (fun z ↦ hconv x z.val) ?_
      simp_rw [tsum_offDiag_eq_jumpHoldingRate _ x, jumpHoldingRate_def]
      exact (hconv x x).neg
    have hih_Q : Tendsto (fun n ↦ ∑' z : {z // z ≠ x}, Q x z.val * truncL1Sup (Qseq n) Q m T z.val)
        l (𝓝 0) :=
      tendsto_tsum_mul_zero_of_bdd (w := fun z : {z // z ≠ x} ↦ Q x z.val)
        (fun z ↦ IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
        (summable_offDiag Q x)
        (show (0 : ℝ) ≤ 2 by norm_num)
        (u := fun n (z : {z // z ≠ x}) ↦ truncL1Sup (Qseq n) Q m T z.val)
        (fun n z ↦ truncL1Sup_nonneg (Qseq n) Q m hT z.val)
        (fun n z ↦ truncL1Sup_le_two (Qseq n) Q m T z.val)
        (fun z ↦ ih z.val)
    have hih_Qn : Tendsto (fun n ↦ ∑' z : {z // z ≠ x},
          Qseq n x z.val * truncL1Sup Q (Qseq n) m T z.val) l (𝓝 0) := by
      have hdom : Tendsto (fun n ↦
          (∑' z : {z // z ≠ x}, Q x z.val * truncL1Sup (Qseq n) Q m T z.val) +
            2 * ∑' z : {z // z ≠ x}, |Qseq n x z.val - Q x z.val|) l (𝓝 0) := by
        have h := hih_Q.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hrate_l1)
        simpa only [mul_zero, add_zero] using h
      refine squeeze_zero
        (fun n ↦ tsum_nonneg fun z ↦ mul_nonneg
          (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
          (truncL1Sup_nonneg Q (Qseq n) m hT z.val))
        (fun n ↦ ?_) hdom
      have hs1 : Summable fun z : {z // z ≠ x} ↦ Qseq n x z.val * truncL1Sup Q (Qseq n) m T z.val :=
        Summable.of_nonneg_of_le
          (fun z ↦ mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
            (truncL1Sup_nonneg Q (Qseq n) m hT z.val))
          (fun z ↦ mul_le_mul_of_nonneg_left (truncL1Sup_le_two Q (Qseq n) m T z.val)
            (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm))
          ((summable_offDiag (Qseq n) x).mul_right 2)
      have hs2 : Summable fun z : {z // z ≠ x} ↦ Q x z.val * truncL1Sup (Qseq n) Q m T z.val :=
        Summable.of_nonneg_of_le
          (fun z ↦ mul_nonneg (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
            (truncL1Sup_nonneg (Qseq n) Q m hT z.val))
          (fun z ↦ mul_le_mul_of_nonneg_left (truncL1Sup_le_two (Qseq n) Q m T z.val)
            (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm))
          ((summable_offDiag Q x).mul_right 2)
      have hs3 : Summable fun z : {z // z ≠ x} ↦ 2 * |Qseq n x z.val - Q x z.val| :=
        (((summable_offDiag (Qseq n) x).sub (summable_offDiag Q x)).abs).mul_left 2
      rw [← tsum_mul_left]
      refine (Summable.tsum_le_tsum (fun z ↦ ?_) hs1 (hs2.add hs3)).trans_eq (hs2.tsum_add hs3)
      rw [truncL1Sup_symm Q (Qseq n)]
      have hq_le : Qseq n x z.val ≤ Q x z.val + |Qseq n x z.val - Q x z.val| := by
        linarith [le_abs_self (Qseq n x z.val - Q x z.val)]
      have hu_nn := truncL1Sup_nonneg (Qseq n) Q m hT z.val
      have hu_le := truncL1Sup_le_two (Qseq n) Q m T z.val
      nlinarith [abs_nonneg (Qseq n x z.val - Q x z.val)]
    let R₁ : ι → ℝ := fun n ↦
      |jumpHoldingRate (Qseq n) x - jumpHoldingRate Q x| * T +
        T * (|jumpHoldingRate (Qseq n) x - jumpHoldingRate Q x| * T * jumpHoldingRate (Qseq n) x +
          (∑' z : {z // z ≠ x}, |Qseq n x z.val - Q x z.val|) +
          (∑' z : {z // z ≠ x}, Q x z.val * truncL1Sup (Qseq n) Q m T z.val))
    let R₂ : ι → ℝ := fun n ↦
      |jumpHoldingRate Q x - jumpHoldingRate (Qseq n) x| * T +
        T * (|jumpHoldingRate Q x - jumpHoldingRate (Qseq n) x| * T * jumpHoldingRate Q x +
          (∑' z : {z // z ≠ x}, |Q x z.val - Qseq n x z.val|) +
          (∑' z : {z // z ≠ x}, Qseq n x z.val * truncL1Sup Q (Qseq n) m T z.val))
    have hR1_nn : ∀ n : ι, 0 ≤ R₁ n := fun n ↦
      add_nonneg (mul_nonneg (abs_nonneg _) hT) (mul_nonneg hT
        (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (abs_nonneg _) hT) (jumpHoldingRate_nonneg (Qseq n) x))
          (tsum_nonneg fun _ ↦ abs_nonneg _))
          (tsum_nonneg fun z ↦ mul_nonneg
              (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
            (truncL1Sup_nonneg (Qseq n) Q m hT z.val))))
    have hR2_nn : ∀ n : ι, 0 ≤ R₂ n := fun n ↦
      add_nonneg (mul_nonneg (abs_nonneg _) hT) (mul_nonneg hT
        (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (abs_nonneg _) hT) (jumpHoldingRate_nonneg Q x))
          (tsum_nonneg fun _ ↦ abs_nonneg _))
          (tsum_nonneg fun z ↦ mul_nonneg
              (IsConservativeRateMatrix.offDiag_nonneg x z.val z.property.symm)
            (truncL1Sup_nonneg Q (Qseq n) m hT z.val))))
    have hR1_tend : Tendsto R₁ l (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ |jumpHoldingRate (Qseq n) x - jumpHoldingRate Q x| * T)
          l (𝓝 0) := by
        simpa only [zero_mul] using hq_diff.mul (tendsto_const_nhds (x := T))
      have h2 : Tendsto (fun n ↦ |jumpHoldingRate (Qseq n) x - jumpHoldingRate Q x| * T *
          jumpHoldingRate (Qseq n) x) l (𝓝 0) := by
        simpa only [zero_mul] using h1.mul hq_lim
      have h3 := h1.add ((tendsto_const_nhds (x := T)).mul ((h2.add hrate_l1).add hih_Q))
      simpa only [R₁, add_zero, mul_zero] using h3
    have hR2_tend : Tendsto R₂ l (𝓝 0) := by
      have hq_diff' : Tendsto (fun n ↦ |jumpHoldingRate Q x - jumpHoldingRate (Qseq n) x|)
          l (𝓝 0) := by simpa only [abs_sub_comm] using hq_diff
      have hrate_l1' : Tendsto (fun n ↦ ∑' z : {z // z ≠ x}, |Q x z.val - Qseq n x z.val|)
          l (𝓝 0) := by
        simpa only [abs_sub_comm] using hrate_l1
      have h1 : Tendsto (fun n ↦ |jumpHoldingRate Q x - jumpHoldingRate (Qseq n) x| * T)
          l (𝓝 0) := by
        simpa only [zero_mul] using hq_diff'.mul (tendsto_const_nhds (x := T))
      have h2 : Tendsto (fun n ↦ |jumpHoldingRate Q x - jumpHoldingRate (Qseq n) x| * T *
          jumpHoldingRate Q x) l (𝓝 0) := by
        simpa only [zero_mul] using h1.mul (tendsto_const_nhds (x := jumpHoldingRate Q x))
      have h3 := h1.add ((tendsto_const_nhds (x := T)).mul ((h2.add hrate_l1').add hih_Qn))
      simpa only [R₂, add_zero, mul_zero] using h3
    have hR_sum : Tendsto (fun n ↦ R₁ n + R₂ n) l (𝓝 0) := by
      simpa only [add_zero] using hR1_tend.add hR2_tend
    refine squeeze_zero (fun n ↦ truncL1Sup_nonneg (Qseq n) Q (m + 1) hT x) (fun n ↦ ?_) hR_sum
    refine biSup_Icc_le_of_nonneg (add_nonneg (hR1_nn n) (hR2_nn n)) fun t ht ↦ ?_
    have hs_abs : Summable fun y : S ↦
        |jumpTruncProb (Qseq n) (m + 1) t x y - jumpTruncProb Q (m + 1) t x y| :=
      ((summable_jumpTruncProb (Qseq n) (m + 1) t x).sub
        (summable_jumpTruncProb Q (m + 1) t x)).abs
    have henn : ENNReal.ofReal
        (∑' y : S, |jumpTruncProb (Qseq n) (m + 1) t x y - jumpTruncProb Q (m + 1) t x y|) ≤
        ENNReal.ofReal (R₁ n + R₂ n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs_abs,
        ENNReal.ofReal_add (hR1_nn n) (hR2_nn n)]
      have hpt : ∀ y : S,
          ENNReal.ofReal |jumpTruncProb (Qseq n) (m + 1) t x y - jumpTruncProb Q (m + 1) t x y| ≤
            backwardStepExcess (Qseq n) Q m t T x y + backwardStepExcess Q (Qseq n) m t T x y :=
        fun y ↦ ofReal_abs_sub_le_of_le_add
          (jumpTruncProb_nonneg (Qseq n) (m + 1) t x y) (jumpTruncProb_nonneg Q (m + 1) t x y)
          (ofReal_jumpTruncProb_succ_le_add_excess (Qseq n) Q m ht x y)
          (ofReal_jumpTruncProb_succ_le_add_excess Q (Qseq n) m ht x y)
      refine (tsum_le_tsum hpt).trans ?_
      rw [tsum_add]
      exact add_le_add
        (tsum_backwardStepExcess_le (Qseq n) Q m ht (truncL1Sup (Qseq n) Q m T)
          (truncL1Sup_nonneg (Qseq n) Q m hT) (truncL1Sup_le_two (Qseq n) Q m T)
          (fun r hr z ↦ le_biSup_Icc_of_bdd _ (by norm_num)
            (fun _ hs ↦ tsum_abs_jumpTruncProb_sub_le_two (Qseq n) Q m hs.1 z) hr) x)
        (tsum_backwardStepExcess_le Q (Qseq n) m ht (truncL1Sup Q (Qseq n) m T)
          (truncL1Sup_nonneg Q (Qseq n) m hT) (truncL1Sup_le_two Q (Qseq n) m T)
          (fun r hr z ↦ le_biSup_Icc_of_bdd _ (by norm_num)
            (fun _ hs ↦ tsum_abs_jumpTruncProb_sub_le_two Q (Qseq n) m hs.1 z) hr) x)
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hR1_nn n) (hR2_nn n))).mp henn

/-- **Pointwise convergence of `m`-jump truncated probabilities under rate-matrix convergence**
along any filter `l`. -/
theorem jumpTruncProb_tendsto_of_tendsto_rate {S ι : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {l : Filter ι}
    (Qseq : ι → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Qseq n)]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hconv : ∀ x y, Tendsto (fun n ↦ Qseq n x y) l (𝓝 (Q x y)))
    (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : S) :
    Tendsto (fun n ↦ jumpTruncProb (Qseq n) m t x y) l (𝓝 (jumpTruncProb Q m t x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_biSup_tsum_abs_jumpTruncProb_sub_of_tendsto_rate Qseq Q hconv m ht x)
  rw [Real.norm_eq_abs]
  have h1 : |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y| ≤
      ∑' z : S, |jumpTruncProb (Qseq n) m t x z - jumpTruncProb Q m t x z| :=
    Summable.le_tsum (((summable_jumpTruncProb (Qseq n) m t x).sub
      (summable_jumpTruncProb Q m t x)).abs) y fun _ _ ↦ abs_nonneg _
  exact h1.trans (le_biSup_Icc_of_bdd _ (by norm_num)
    (fun _ hs ↦ tsum_abs_jumpTruncProb_sub_le_two (Qseq n) Q m hs.1 x) ⟨ht, le_rfl⟩)

/-- **Uniform-on-compact-time total-variation rate-matrix convergence theorem**: if conservative
rate matrices `Qseq n` converge entrywise along a filter `l` to a conservative non-explosive rate
matrix `Q`, then for every horizon `T ≥ 0` and initial state `x : S`,
`⨆ t ∈ Set.Icc 0 T, tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x) → 0`.
Note that the approximating rate matrices `Qseq n` need not be non-explosive. -/
theorem tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate {S ι : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {l : Filter ι}
    (Qseq : ι → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Qseq n)]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    (hconv : ∀ x y, Tendsto (fun n ↦ Qseq n x y) l (𝓝 (Q x y)))
    {T : ℝ} (hT : 0 ≤ T) (x : S) :
    Tendsto (fun n ↦
        ⨆ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x))
      l (𝓝 0) := by
  have htv_le2 : ∀ (n : ι) (t : ℝ),
      tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x) ≤ 2 := fun n t ↦ by
    rw [tvDist_eq_tsum_abs_singleton]
    have h1 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel (Qseq n) t x)
    have h2 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel Q t x)
    calc (∑' y : S, |(jumpTransitionKernel (Qseq n) t x).real {y} -
            (jumpTransitionKernel Q t x).real {y}|)
        ≤ ∑' y : S, ((jumpTransitionKernel (Qseq n) t x).real {y} +
            (jumpTransitionKernel Q t x).real {y}) :=
          Summable.tsum_le_tsum (fun y ↦ (abs_sub _ _).trans (by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
            (h1.1.sub h2.1).abs (h1.1.add h2.1)
      _ = 2 := by rw [h1.1.tsum_add h2.1, h1.2, h2.2]; norm_num
  have hsup_nn : ∀ n : ι, 0 ≤ ⨆ t ∈ Set.Icc (0 : ℝ) T,
      tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x) := fun n ↦
    le_trans tvDist_nonneg (le_biSup_Icc_of_bdd _ (by norm_num)
      (fun s _ ↦ htv_le2 n s) ⟨le_rfl, hT⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htsum_1 := tendsto_tsum_jumpTruncProb_atTop_of_isNonExplosive Q hnonexp hT x
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htsum_1 (ε / 4) (by linarith))
  have hm_rem : 2 * (1 - ∑' y : S, jumpTruncProb Q m T x y) < ε / 2 := by
    have hd := hm m le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (tsum_jumpTruncProb_le_one Q m hT x))] at hd
    linarith
  have hm_conv : Tendsto (fun n ↦ truncL1Sup (Qseq n) Q m T x) l (𝓝 0) :=
    tendsto_biSup_tsum_abs_jumpTruncProb_sub_of_tendsto_rate Qseq Q hconv m hT x
  filter_upwards [Metric.tendsto_nhds.mp hm_conv (ε / 4) (by linarith)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (truncL1Sup_nonneg (Qseq n) Q m hT x)] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nn n)]
  have hbd : (⨆ t ∈ Set.Icc (0 : ℝ) T,
        tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x)) ≤
      2 * truncL1Sup (Qseq n) Q m T x +
      2 * (1 - ∑' y : S, jumpTruncProb Q m T x y) := by
    have hrem_nn : 0 ≤ 1 - ∑' y : S, jumpTruncProb Q m T x y :=
      sub_nonneg.mpr (tsum_jumpTruncProb_le_one Q m hT x)
    have hU_nn := truncL1Sup_nonneg (Qseq n) Q m hT x
    refine biSup_Icc_le_of_nonneg (by linarith) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [jumpTransitionKernel_zero, tvDist_self]
      linarith
    · rw [tvDist_eq_tsum_abs_singleton]
      have hp1 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel (Qseq n) t x)
      have hp2 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel Q t x)
      have htr1 := summable_jumpTruncProb (Qseq n) m t x
      have htr2 := summable_jumpTruncProb Q m t x
      have hpt : ∀ y : S,
          |(jumpTransitionKernel (Qseq n) t x).real {y} -
              (jumpTransitionKernel Q t x).real {y}| ≤
            ((jumpTransitionKernel (Qseq n) t x).real {y} - jumpTruncProb (Qseq n) m t x y) +
            |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y| +
            ((jumpTransitionKernel Q t x).real {y} - jumpTruncProb Q m t x y) := fun y ↦ by
        have hle1 := jumpTruncProb_le_jumpTransitionKernel_real (Qseq n) m ht_pos x y
        have hle2 := jumpTruncProb_le_jumpTransitionKernel_real Q m ht_pos x y
        have hid : (jumpTransitionKernel (Qseq n) t x).real {y} -
            (jumpTransitionKernel Q t x).real {y} =
            ((jumpTransitionKernel (Qseq n) t x).real {y} - jumpTruncProb (Qseq n) m t x y) +
              (jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y) -
              ((jumpTransitionKernel Q t x).real {y} - jumpTruncProb Q m t x y) := by ring
        rw [hid]
        have h1 := abs_sub
          (((jumpTransitionKernel (Qseq n) t x).real {y} - jumpTruncProb (Qseq n) m t x y) +
            (jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y))
          ((jumpTransitionKernel Q t x).real {y} - jumpTruncProb Q m t x y)
        have h2 := abs_add_le
          ((jumpTransitionKernel (Qseq n) t x).real {y} - jumpTruncProb (Qseq n) m t x y)
          (jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y)
        rw [abs_of_nonneg (sub_nonneg.mpr hle1)] at h2
        rw [abs_of_nonneg (sub_nonneg.mpr hle2)] at h1
        linarith
      have hsum_bd : (∑' y : S,
            |(jumpTransitionKernel (Qseq n) t x).real {y} -
              (jumpTransitionKernel Q t x).real {y}|) ≤
          (1 - ∑' y : S, jumpTruncProb (Qseq n) m t x y) +
            (∑' y : S, |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y|) +
            (1 - ∑' y : S, jumpTruncProb Q m t x y) := by
        refine (Summable.tsum_le_tsum hpt (hp1.1.sub hp2.1).abs
          (((hp1.1.sub htr1).add (htr1.sub htr2).abs).add (hp2.1.sub htr2))).trans_eq ?_
        rw [Summable.tsum_add ((hp1.1.sub htr1).add (htr1.sub htr2).abs) (hp2.1.sub htr2),
          Summable.tsum_add (hp1.1.sub htr1) (htr1.sub htr2).abs,
          hp1.1.tsum_sub htr1, hp2.1.tsum_sub htr2, hp1.2, hp2.2]
      have hdiff_tot : (1 - ∑' y : S, jumpTruncProb (Qseq n) m t x y) ≤
          (1 - ∑' y : S, jumpTruncProb Q m t x y) +
            ∑' y : S, |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y| := by
        have hsub_le : (∑' y : S, jumpTruncProb Q m t x y) -
            (∑' y : S, jumpTruncProb (Qseq n) m t x y) ≤
            ∑' y : S, |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y| := by
          rw [← htr2.tsum_sub htr1]
          exact Summable.tsum_le_tsum (fun y ↦ by rw [abs_sub_comm]; exact le_abs_self _)
            (htr2.sub htr1) (htr1.sub htr2).abs
        linarith
      have hmono_T : (∑' y : S, jumpTruncProb Q m T x y) ≤
          ∑' y : S, jumpTruncProb Q m t x y := by
        rw [tsum_jumpTruncProb_eq_measureReal Q m hT x,
          tsum_jumpTruncProb_eq_measureReal Q m ht.1 x]
        exact measureReal_mono fun ω hω ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hω
      have hle_sup : (∑' y : S, |jumpTruncProb (Qseq n) m t x y - jumpTruncProb Q m t x y|) ≤
          truncL1Sup (Qseq n) Q m T x :=
        le_biSup_Icc_of_bdd _ (by norm_num)
          (fun _ hs ↦ tsum_abs_jumpTruncProb_sub_le_two (Qseq n) Q m hs.1 x) ht
      linarith
  change truncL1Sup (Qseq n) Q m T x < ε / 4 at hn
  linarith

/-- **Fixed-time total-variation rate-matrix convergence**: if `Qseq n → Q` entrywise along a
filter `l` and the limit conservative rate matrix `Q` is non-explosive, then
`tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x) → 0` for every `t ≥ 0`
and `x : S`. -/
theorem tendsto_tvDist_jumpTransitionKernel_of_tendsto_rate {S ι : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {l : Filter ι}
    (Qseq : ι → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Qseq n)]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    (hconv : ∀ x y, Tendsto (fun n ↦ Qseq n x y) l (𝓝 (Q x y)))
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    Tendsto (fun n ↦ tvDist (jumpTransitionKernel (Qseq n) t x) (jumpTransitionKernel Q t x))
      l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (tendsto_biSup_tvDist_jumpTransitionKernel_of_tendsto_rate Qseq Q hnonexp hconv ht x)
  refine le_biSup_Icc_of_bdd
    (fun s ↦ tvDist (jumpTransitionKernel (Qseq n) s x) (jumpTransitionKernel Q s x))
    (by norm_num : (0 : ℝ) ≤ 2) (fun s _ ↦ ?_) ⟨ht, le_rfl⟩
  rw [tvDist_eq_tsum_abs_singleton]
  have h1 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel (Qseq n) s x)
  have h2 := summable_and_tsum_measureReal_singleton (jumpTransitionKernel Q s x)
  calc (∑' y : S, |(jumpTransitionKernel (Qseq n) s x).real {y} -
          (jumpTransitionKernel Q s x).real {y}|)
      ≤ ∑' y : S, ((jumpTransitionKernel (Qseq n) s x).real {y} +
          (jumpTransitionKernel Q s x).real {y}) :=
        Summable.tsum_le_tsum (fun y ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]))
          (h1.1.sub h2.1).abs (h1.1.add h2.1)
    _ = 2 := by rw [h1.1.tsum_add h2.1, h1.2, h2.2]; norm_num

/-- **Entrywise transition probability convergence** under entrywise rate-matrix convergence along
any filter `l` to a conservative non-explosive limit `Q`. -/
theorem tendsto_jumpTransitionKernel_real_of_tendsto_rate {S ι : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {l : Filter ι}
    (Qseq : ι → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Qseq n)]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    (hconv : ∀ x y, Tendsto (fun n ↦ Qseq n x y) l (𝓝 (Q x y)))
    {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    Tendsto (fun n ↦ (jumpTransitionKernel (Qseq n) t x).real {y}) l
      (𝓝 ((jumpTransitionKernel Q t x).real {y})) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_tvDist_jumpTransitionKernel_of_tendsto_rate Qseq Q hnonexp hconv ht x)
  rw [Real.norm_eq_abs]
  exact abs_measureReal_sub_le_tvDist (measurableSet_singleton y)

end RateConvergence

/-! ### 2. Continuous-Time Total-Variation Ergodicity -/

section Ergodicity

private lemma kernel_comp_dirac_eq {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    (x : S) : κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs
  rw [Measure.bind_apply hs κ.measurable.aemeasurable, lintegral_dirac' _ (κ.measurable_coe hs)]

/-- Along an invariant probability measure `π`, the distance `t ↦ tvDist (P_t ∘ₘ ν) π` is
antitone on `[0, ∞)`. -/
theorem antitone_tvDist_jumpTransitionKernel_invariant {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    {π ν : Measure S} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) :
    AntitoneOn (fun t : ℝ ↦ tvDist ((jumpTransitionKernel Q t) ∘ₘ ν) π) (Set.Ici 0) := by
  intro s hs t _ hst
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsemi := isMarkovSemigroup_jumpTransitionKernel Q hnonexp
  have hadd : jumpTransitionKernel Q t ∘ₘ ν =
      jumpTransitionKernel Q (t - s) ∘ₘ (jumpTransitionKernel Q s ∘ₘ ν) := by
    conv_lhs =>
      rw [show t = s + (t - s) by ring, hsemi.add_eq_comp hs hts, ← Measure.comp_assoc]
  dsimp only
  rw [hadd]
  conv_lhs => rw [← (hπ (t - s) hts).def]
  exact tvDist_comp_le (jumpTransitionKernel Q (t - s)) (by simp)

/-- Pointwise initial-state antitonicity of total-variation distance to a semigroup-invariant
probability measure `π`: for `0 ≤ s ≤ t`,
`tvDist (jumpTransitionKernel Q t x) π ≤ tvDist (jumpTransitionKernel Q s x) π`. -/
theorem tvDist_jumpTransitionKernel_le_of_le {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : S) :
    tvDist (jumpTransitionKernel Q t x) π ≤ tvDist (jumpTransitionKernel Q s x) π := by
  have h := antitone_tvDist_jumpTransitionKernel_invariant Q hnonexp
    (π := π) (ν := Measure.dirac x) hπ hs (hs.trans hst) hst
  simpa only [kernel_comp_dirac_eq] using h

/-- **Continuous-time total-variation convergence to equilibrium**: if `Q` is conservative,
non-explosive, its embedded jump chain is irreducible, and `π` is a semigroup-invariant probability
measure, then `tvDist ((jumpTransitionKernel Q t) ∘ₘ ν) π → 0` as `t → ∞` for every initial
probability measure `ν`. -/
theorem tendsto_tvDist_jumpTransitionKernel_comp_atTop_of_invariant {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun t : ℝ ↦ tvDist ((jumpTransitionKernel Q t) ∘ₘ ν) π) atTop (𝓝 0) := by
  have hsemi := isMarkovSemigroup_jumpTransitionKernel Q hnonexp
  have hirr : Kernel.IsIrreducible Measure.count (jumpTransitionKernel Q 1) :=
    isIrreducible_jumpTransitionKernel_of_embedded Q zero_lt_one
  have hap : (jumpTransitionKernel Q 1).IsAperiodic :=
    isAperiodic_jumpTransitionKernel Q zero_le_one
  have hnat : Tendsto (fun n : ℕ ↦ tvDist ((jumpTransitionKernel Q (n : ℝ)) ∘ₘ ν) π)
      atTop (𝓝 0) := by
    have hpow : ∀ n : ℕ, jumpTransitionKernel Q (n : ℝ) = (jumpTransitionKernel Q 1) ^ n :=
      fun n ↦ by simpa using hsemi.mul_nat_eq_pow zero_le_one n
    simp_rw [hpow]
    exact (hπ 1 zero_le_one).tendsto_tvDist_pow_comp hap ν
  have hanti := antitone_tvDist_jumpTransitionKernel_invariant Q hnonexp (π := π) (ν := ν) hπ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hnat ε hε)
  refine eventually_atTop.mpr ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have ht_nonneg : (0 : ℝ) ≤ t := hN_nonneg.trans ht
  have hle : tvDist ((jumpTransitionKernel Q t) ∘ₘ ν) π ≤
      tvDist ((jumpTransitionKernel Q (N : ℝ)) ∘ₘ ν) π :=
    hanti hN_nonneg ht_nonneg ht
  have hN_lt : tvDist ((jumpTransitionKernel Q (N : ℝ)) ∘ₘ ν) π < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  exact hle.trans_lt hN_lt

/-- Pointwise initial-state version of continuous-time total-variation convergence to equilibrium:
`tvDist (jumpTransitionKernel Q t x) π → 0` as `t → ∞`. -/
theorem tendsto_tvDist_jumpTransitionKernel_atTop_of_invariant {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q)]
    {π : Measure S} [IsProbabilityMeasure π]
    (hπ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π) (x : S) :
    Tendsto (fun t : ℝ ↦ tvDist (jumpTransitionKernel Q t x) π) atTop (𝓝 0) := by
  have h := tendsto_tvDist_jumpTransitionKernel_comp_atTop_of_invariant Q hnonexp hπ
    (Measure.dirac x)
  simpa only [kernel_comp_dirac_eq] using h

end Ergodicity

end ProbabilityTheory
