module

public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Symmetric and Asymmetric Gambler's Ruin and Half-Line Escape on `ℤ`

Specializing the Markov-kernel harmonic Dirichlet and signed Poisson uniqueness theory from
`PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore` to the nearest-neighbor random walk
`TauCeti.Probability.integerWalk p` on `ℤ` yields closed-form exit probabilities, mean exit
durations, and one-sided half-line escape laws.

First, for any step parameter `p : unitInterval` with `0 < (p : ℝ)`, we use block tail contraction
on two-sided rays `Set.Iic a ∪ Set.Ici b` together with unit-step pathwise intermediate value to
establish almost-sure finite exit (`integerWalk_hittingAfter_pair_ne_top`) and finite expected exit
time (`integerWalk_meanSetHittingTime_pair_ne_top`) from `{a, b}` for `a ≤ x ≤ b`.

Second, in the symmetric case `(p : ℝ) = 1 / 2`, we obtain the exact linear exit probabilities
`(x - a) / (b - a)` and `(b - x) / (b - a)` and quadratic expected exit duration `(x - a) * (b - x)`
in both real and `ℝ≥0∞` forms.

Third, in the asymmetric case `0 < (p : ℝ) < 1` with `(p : ℝ) ≠ 1 / 2`, we prove the geometric
`zpow` exit probabilities and drift mean exit duration. Letting the upper barrier tend to `+∞`
yields the universal one-sided half-line hitting formula `min 1 (((1 - p) / p) ^ (x - a))` for all
`0 < (p : ℝ) < 1`, together with strict positivity of rightward escape when `1 / 2 < (p : ℝ) < 1`.

Fourth, we exhibit a bounded harmonic non-uniqueness witness on `ℤ` under rightward drift
(`exists_bounded_harmonic_ne_on_intWalk`), demonstrating that the almost-sure absorption hypothesis
in `ProbabilityTheory.Kernel.eq_hitBeforeProb_of_bounded` cannot be omitted.

## Main declarations

* `TauCeti.Probability.integerWalk_hittingAfter_pair_ne_top`,
  `TauCeti.Probability.integerWalk_meanSetHittingTime_pair_ne_top`: almost-sure finite exit and
  finite expected entrance time into `{a, b}` for `0 < (p : ℝ)`.
* `TauCeti.Probability.integerWalk_hittingAfter_pair_ne_top_of_eq_half`,
  `TauCeti.Probability.integerWalk_meanSetHittingTime_pair_ne_top_of_eq_half`,
  `TauCeti.Probability.integerWalk_hitBeforeProb_right_of_eq_half`,
  `TauCeti.Probability.integerWalk_hitBeforeProb_left_of_eq_half`,
  `TauCeti.Probability.integerWalk_toReal_meanSetHittingTime_pair_of_eq_half`,
  `TauCeti.Probability.integerWalk_meanSetHittingTime_pair_of_eq_half`: symmetric gambler's ruin
  exit probabilities and quadratic mean exit duration.
* `TauCeti.Probability.integerWalk_hitBeforeProb_right_of_ne_half`,
  `TauCeti.Probability.integerWalk_hitBeforeProb_left_of_ne_half`,
  `TauCeti.Probability.integerWalk_toReal_meanSetHittingTime_pair_of_ne_half`,
  `TauCeti.Probability.integerWalk_meanSetHittingTime_pair_of_ne_half`: asymmetric gambler's ruin
  exit probabilities and drift mean exit duration.
* `TauCeti.Probability.integerWalk_hittingAfter_singleton_ne_top_real`,
  `TauCeti.Probability.integerWalk_hittingAfter_singleton_eq_top_real`,
  `TauCeti.Probability.integerWalk_hittingAfter_singleton_eq_top_real_pos`: one-sided half-line
  hitting law and positive rightward escape probability.
* `TauCeti.Probability.exists_bounded_harmonic_ne_on_intWalk`: bounded harmonic Dirichlet
  non-uniqueness witness on `ℤ` when almost-sure absorption fails.

## References

* Hong-Quan Tran, *Cutoff for the Glauber-Exclusion process in the full high-temperature regime:
  an information percolation approach*, arXiv:2310.15810 (2023) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Symmetric and asymmetric Gambler's Ruin and half-line escape on `ℤ` -/

namespace TauCeti.Probability

section IntegerWalkExitHelpers

private lemma integral_integerWalk_apply (p : unitInterval) (z : ℤ) (f : ℤ → ℝ) :
    ∫ y, f y ∂integerWalk p z = (p : ℝ) * f (z + 1) + (1 - (p : ℝ)) * f (z - 1) := by
  rw [integerWalk_apply, integral_bernoulliMeasure]; simp [smul_eq_mul]

private lemma ae_unit_steps_integerWalk (p : unitInterval) (x : ℤ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (integerWalk p),
      ω 0 = x ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 := by
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (integerWalk p) x) ?_
  rw [ae_all_iff]; intro n
  let s : Set (ℤ × ℤ) := {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (integerWalk p), (ω n, ω (n + 1)) ∈ s
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) (integerWalk p)
    ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hs.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hs.compl]
  have hzero : ∀ z : ℤ, (integerWalk p) z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    rw [integerWalk_apply]
    apply bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete <;> simp [s]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

private lemma hittingAfter_Ici_eq_singleton {b : ℤ} {ω : ℕ → ℤ} (h0 : ω 0 ≤ b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) :
    Function.hittingAfter ω (Set.Ici b) 0 =
      Function.hittingAfter ω {b} 0 := by
  refine le_antisymm
    (Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    ?_
  induction h : Function.hittingAfter ω (Set.Ici b) 0 using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm_mem : b ≤ ω m := by
      have hm' := Function.hittingAfter_mem_of_ne_top (f := ω) (A := Set.Ici b) (t₀ := 0)
        (by simp [h])
      rwa [h] at hm'
    refine Function.hittingAfter_le_of_mem (Nat.zero_le m) ?_
    rw [Set.mem_singleton_iff]
    cases m with
    | zero => exact le_antisymm h0 hm_mem
    | succ k =>
      have hnot : ¬ Function.hittingAfter ω (Set.Ici b) 0 ≤ WithTop.some k := by
        rw [h]; exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
      rw [Function.hittingAfter_le_iff] at hnot; push Not at hnot
      have hk_lt : ω k < b := lt_of_not_ge (hnot k ⟨Nat.zero_le k, le_rfl⟩)
      rcases hstep k with hk1 | hk2 <;> omega

private lemma hittingAfter_Iic_eq_singleton {a : ℤ} {ω : ℕ → ℤ} (h0 : a ≤ ω 0)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) :
    Function.hittingAfter ω (Set.Iic a) 0 =
      Function.hittingAfter ω {a} 0 := by
  have hneg := hittingAfter_Ici_eq_singleton (b := -a) (ω := fun k ↦ -ω k) (by omega) fun n ↦ by
    rcases hstep n with h1 | h2 <;> [right; left] <;> omega
  have h1 : Function.hittingAfter (fun k ↦ -ω k) (Set.Ici (-a)) 0 =
      Function.hittingAfter ω (Set.Iic a) 0 := by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [Function.hittingAfter_le_iff, Set.mem_Ici, Set.mem_Iic]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨by omega, by omega⟩
  have h2 : Function.hittingAfter (fun k ↦ -ω k) {-a} 0 =
      Function.hittingAfter ω {a} 0 := by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [Function.hittingAfter_le_iff, Set.mem_singleton_iff]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨by omega, by omega⟩
  rwa [h1, h2] at hneg

private lemma hittingAfter_two_rays_eq_pair {a b : ℤ} {ω : ℕ → ℤ} (ha : a ≤ ω 0) (hb : ω 0 ≤ b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) :
    Function.hittingAfter ω (Set.Iic a ∪ Set.Ici b) 0 =
      Function.hittingAfter ω ({a, b} : Set ℤ) 0 := by
  rw [Set.insert_eq a {b},
    hittingAfter_union_apply (fun k (w : ℕ → ℤ) ↦ w k),
    hittingAfter_union_apply (fun k (w : ℕ → ℤ) ↦ w k),
    hittingAfter_Iic_eq_singleton ha hstep, hittingAfter_Ici_eq_singleton hb hstep]

private lemma maxHittingTail_integerWalk_two_rays_lt_one {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b : ℤ} (hab : a < b) :
    ∃ m : ℕ, 0 < m ∧ (integerWalk p).maxHittingTail (Set.Iic a ∪ Set.Ici b) m < 1 := by
  let A : Set ℤ := Set.Iic a ∪ Set.Ici b
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab.le)
  let m : ℕ := N + 1
  refine ⟨m, by omega, ?_⟩
  rw [Kernel.maxHittingTail_def]
  have hq : (1 - ENNReal.ofReal ((p : ℝ) ^ N)) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (pow_pos hp0 N)).ne'
  refine (iSup_le fun z ↦ ?_).trans_lt hq
  by_cases hz : z ∈ A
  · have hsub : {ω : ℕ → ℤ | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ⊆
        (fun ω : ℕ → ℤ ↦ ω 0) ⁻¹' Aᶜ := fun ω hω hmem ↦ by
      have hm0 : m ≤ 0 :=
        WithTop.coe_le_coe.mp (hω.trans (Function.hittingAfter_le_of_mem le_rfl hmem))
      omega
    calc markovChainLaw (Measure.dirac z) (integerWalk p)
          {ω | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0}
        ≤ markovChainLaw (Measure.dirac z) (integerWalk p) ((fun ω ↦ ω 0) ⁻¹' Aᶜ) :=
          measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac z) (integerWalk p)).map (fun ω ↦ ω 0)) Aᶜ :=
          (Measure.map_apply (measurable_pi_apply 0) hA.compl).symm
      _ = 0 := by rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' z hA.compl]; simp [hz]
      _ ≤ 1 - ENNReal.ofReal ((p : ℝ) ^ N) := zero_le
  · have hza : a < z := by
      simp only [A, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hz; exact hz.1
    have hzA : z + (N : ℤ) ∈ A := Or.inr (by omega : b ≤ z + (N : ℤ))
    have hsub : {ω : ℕ → ℤ | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0} ⊆
        (fun ω : ℕ → ℤ ↦ ω N) ⁻¹' ({z + (N : ℤ)} : Set ℤ)ᶜ := fun ω hω hmem ↦ by
      have hmemA : ω N ∈ A := (show ω N = z + (N : ℤ) from hmem) ▸ hzA
      have hmN : m ≤ N :=
        WithTop.coe_le_coe.mp (hω.trans (Function.hittingAfter_le_of_mem (Nat.zero_le N) hmemA))
      omega
    have hsing := integerWalk_pow_apply_singleton p N N z
    rw [show z + 2 * (N : ℤ) - (N : ℤ) = z + (N : ℤ) by omega, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one] at hsing
    calc markovChainLaw (Measure.dirac z) (integerWalk p)
          {ω | (m : WithTop ℕ) ≤ Function.hittingAfter ω A 0}
        ≤ markovChainLaw (Measure.dirac z) (integerWalk p)
            ((fun ω ↦ ω N) ⁻¹' ({z + (N : ℤ)} : Set ℤ)ᶜ) := measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac z) (integerWalk p)).map (fun ω ↦ ω N))
            ({z + (N : ℤ)} : Set ℤ)ᶜ :=
          (Measure.map_apply (measurable_pi_apply N) MeasurableSet.of_discrete).symm
      _ = ((integerWalk p ^ N) z) ({z + (N : ℤ)} : Set ℤ)ᶜ := by
          rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      _ = 1 - (integerWalk p ^ N) z {z + (N : ℤ)} :=
          prob_compl_eq_one_sub MeasurableSet.of_discrete
      _ = 1 - ENNReal.ofReal ((p : ℝ) ^ N) := by rw [hsing]

private lemma meanSetHittingTime_two_rays_ne_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b : ℤ} (hab : a < b) (z : ℤ) :
    (integerWalk p).meanSetHittingTime (Set.Iic a ∪ Set.Ici b) z ≠ ⊤ := by
  obtain ⟨m, hm, hq⟩ := maxHittingTail_integerWalk_two_rays_lt_one hp0 hab
  exact ((le_iSup ((integerWalk p).meanSetHittingTime (Set.Iic a ∪ Set.Ici b)) z).trans_lt
    ((integerWalk p).iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one
      MeasurableSet.of_discrete hm hq)).ne

private lemma hittingAfter_two_rays_ne_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b : ℤ} (hab : a < b) (z : ℤ) :
    markovChainLaw (Measure.dirac z) (integerWalk p)
      {ω | Function.hittingAfter ω (Set.Iic a ∪ Set.Ici b) 0 ≠ ⊤} = 1 :=
  (integerWalk p).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    MeasurableSet.of_discrete (meanSetHittingTime_two_rays_ne_top hp0 hab z)

private lemma hitBeforeProb_rays_eq_singletons (p : unitInterval) {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb (Set.Ici b) (Set.Iic a) x =
      (integerWalk p).hitBeforeProb {b} {a} x := by
  rw [Kernel.hitBeforeProb_def, Kernel.hitBeforeProb_def, measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_unit_steps_integerWalk p x] with ω ⟨h0, hstep⟩
  rw [mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff,
    hittingAfter_Ici_eq_singleton (h0 ▸ hxb) hstep,
    hittingAfter_Iic_eq_singleton (h0 ▸ hax) hstep]

private lemma meanSetHittingTime_two_rays_eq_pair (p : unitInterval) {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime (Set.Iic a ∪ Set.Ici b) x =
      (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x := by
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_unit_steps_integerWalk p x] with ω ⟨h0, hstep⟩
  rw [hittingAfter_two_rays_eq_pair (h0 ▸ hax) (h0 ▸ hxb) hstep]

/-- **Almost-sure two-barrier exit for positive rightward step probability.** Whenever
`0 < (p : ℝ)`, `a < b`, and `a ≤ x ≤ b`, `integerWalk p` started at `x` enters `{a, b}` almost
surely. -/
theorem integerWalk_hittingAfter_pair_ne_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
      {ω | Function.hittingAfter ω ({a, b} : Set ℤ) 0 ≠ ⊤} = 1 := by
  rw [← hittingAfter_two_rays_ne_top hp0 hab x]
  symm
  refine measure_congr ?_
  filter_upwards [ae_unit_steps_integerWalk p x] with ω ⟨h0, hstep⟩
  change Function.hittingAfter ω (Set.Iic a ∪ Set.Ici b) 0 ≠ ⊤ ↔
    Function.hittingAfter ω ({a, b} : Set ℤ) 0 ≠ ⊤
  rw [hittingAfter_two_rays_eq_pair (h0 ▸ hax) (h0 ▸ hxb) hstep]

/-- **Finite expected two-barrier exit time for positive rightward step probability.** Whenever
`0 < (p : ℝ)`, `a < b`, and `a ≤ x ≤ b`, `(integerWalk p).meanSetHittingTime {a, b} x ≠ ⊤`. -/
theorem integerWalk_meanSetHittingTime_pair_ne_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x ≠ ⊤ := by
  rw [← meanSetHittingTime_two_rays_eq_pair p hax hxb]
  exact meanSetHittingTime_two_rays_ne_top hp0 hab x

private lemma hitBeforeProb_left_eq_one_sub_right {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb {a} {b} x =
      1 - (integerWalk p).hitBeforeProb {b} {a} x := by
  have hdisj : Disjoint ({b} : Set ℤ) ({a} : Set ℤ) := Set.disjoint_singleton.mpr hab.ne'
  have hhit1 := integerWalk_hittingAfter_pair_ne_top hp0 hab hax hxb
  rw [show ({a, b} : Set ℤ) = {b} ∪ {a} by rw [Set.union_comm, ← Set.insert_eq]] at hhit1
  linarith [(integerWalk p).hitBeforeProb_add_symm_eq_one
    MeasurableSet.of_discrete MeasurableSet.of_discrete hdisj hhit1]

private lemma eq_hitBeforeProb_integerWalk_of_harmonic {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    {φ : ℤ → ℝ} (hφa : φ a = 0) (hφb : φ b = 1)
    (hharm : ∀ z : ℤ, a < z → z < b →
      φ z = (p : ℝ) * φ (z + 1) + (1 - (p : ℝ)) * φ (z - 1)) :
    (integerWalk p).hitBeforeProb {b} {a} x = φ x := by
  let B : Set ℤ := Set.Ici b
  let C : Set ℤ := Set.Iic a
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun z hzb hza ↦ by
    simp only [B, C, Set.mem_Ici, Set.mem_Iic] at hzb hza; omega
  have hhit : ∀ z : ℤ, markovChainLaw (Measure.dirac z) (integerWalk p)
      {ω | Function.hittingAfter ω (B ∪ C) 0 ≠ ⊤} = 1 := fun z ↦ by
    rw [Set.union_comm]; exact hittingAfter_two_rays_ne_top hp0 hab z
  let u : ℤ → ℝ := fun z ↦ if z ≤ a then 0 else if b ≤ z then 1 else φ z
  have hu_val : ∀ {z : ℤ}, a ≤ z → z ≤ b → u z = φ z := fun {z} hza hzb ↦ by
    dsimp only [u]; split_ifs with h1 h2
    · rw [le_antisymm h1 hza, hφa]
    · rw [le_antisymm hzb h2, hφb]
    · rfl
  have hu_bdd : ∃ M : ℝ, ∀ z : ℤ, |u z| ≤ M :=
    ⟨1 + ∑ w ∈ Finset.Ioo a b, |φ w|, fun z ↦ by
      have hsum0 : 0 ≤ ∑ w ∈ Finset.Ioo a b, |φ w| := Finset.sum_nonneg fun w _ ↦ abs_nonneg (φ w)
      dsimp only [u]; split_ifs with h1 h2
      · rw [abs_zero]; linarith
      · rw [abs_one]; linarith
      · push Not at h1 h2
        have hle := Finset.single_le_sum (fun w _ ↦ abs_nonneg (φ w))
          (Finset.mem_Ioo.mpr ⟨h1, h2⟩)
        linarith⟩
  have hu_eq := (integerWalk p).eq_hitBeforeProb_of_bounded
    MeasurableSet.of_discrete MeasurableSet.of_discrete hBC hhit Measurable.of_discrete hu_bdd
    (fun z hzB ↦ by
      simp only [B, Set.mem_Ici] at hzB
      dsimp only [u]; rw [ite_eq_right (by omega), ite_eq_left hzB])
    (fun z hzC ↦ by simp only [C, Set.mem_Iic] at hzC; dsimp only [u]; rw [ite_eq_left hzC])
    (fun z hzBC ↦ by
      simp only [B, C, Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_or, not_le] at hzBC
      rw [integral_integerWalk_apply, hu_val (by omega) (by omega),
        hu_val (by omega) (by omega), hu_val (by omega) (by omega)]
      exact hharm z hzBC.2 hzBC.1)
    x
  rw [← hitBeforeProb_rays_eq_singletons p hax hxb, ← hu_eq, hu_val hax hxb]

private lemma eq_toReal_meanSetHittingTime_integerWalk_of_poisson {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    {ψ : ℤ → ℝ} (hψa : ψ a = 0) (hψb : ψ b = 0)
    (hpoiss : ∀ z : ℤ, a < z → z < b →
      ψ z = 1 + ((p : ℝ) * ψ (z + 1) + (1 - (p : ℝ)) * ψ (z - 1))) :
    ((integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x).toReal = ψ x := by
  let A : Set ℤ := Set.Iic a ∪ Set.Ici b
  let v : ℤ → ℝ := fun z ↦ if a < z ∧ z < b then ψ z else 0
  have hv_val : ∀ {z : ℤ}, a ≤ z → z ≤ b → v z = ψ z := fun {z} hza hzb ↦ by
    dsimp only [v]; split_ifs with h
    · rfl
    · rcases eq_or_lt_of_le hza with rfl | hza_lt
      · exact hψa.symm
      · rw [le_antisymm hzb (le_of_not_gt fun hlt ↦ h ⟨hza_lt, hlt⟩), hψb]
  have hv_bdd : ∃ M : ℝ, ∀ z : ℤ, |v z| ≤ M :=
    ⟨∑ w ∈ Finset.Ioo a b, |ψ w|, fun z ↦ by
      dsimp only [v]; split_ifs with hz
      · exact Finset.single_le_sum (fun w _ ↦ abs_nonneg (ψ w)) (Finset.mem_Ioo.mpr hz)
      · rw [abs_zero]; exact Finset.sum_nonneg fun w _ ↦ abs_nonneg (ψ w)⟩
  have hv_eq := (integerWalk p).eq_toReal_meanSetHittingTime_of_bounded
    (A := A) MeasurableSet.of_discrete (meanSetHittingTime_two_rays_ne_top hp0 hab)
    Measurable.of_discrete hv_bdd
    (fun z hzA ↦ by
      simp only [A, Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hzA
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ by omega)
    (fun z hzA ↦ by
      simp only [A, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hzA
      rw [integral_integerWalk_apply, hv_val (by omega) (by omega),
        hv_val (by omega) (by omega), hv_val (by omega) (by omega)]
      exact hpoiss z hzA.1 hzA.2)
    x
  rw [← meanSetHittingTime_two_rays_eq_pair p hax hxb, ← hv_eq, hv_val hax hxb]

end IntegerWalkExitHelpers

/-! #### Symmetric walk (`p = 1 / 2`) -/

section SymmetricGamblerRuin

/-- **Almost-sure two-barrier exit (`p = 1 / 2`).** For `a < b` and `a ≤ x ≤ b`, the symmetric
nearest-neighbor walk on `ℤ` started at `x` enters `{a, b}` almost surely. -/
theorem integerWalk_hittingAfter_pair_ne_top_of_eq_half {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    markovChainLaw (Measure.dirac x) (integerWalk p)
      {ω | Function.hittingAfter ω ({a, b} : Set ℤ) 0 ≠ ⊤} = 1 :=
  integerWalk_hittingAfter_pair_ne_top (by linarith) hab hax hxb

/-- **Finite expected two-barrier exit time (`p = 1 / 2`).** For `a < b` and `a ≤ x ≤ b`, the
symmetric nearest-neighbor walk on `ℤ` has finite mean entrance time into `{a, b}`. -/
theorem integerWalk_meanSetHittingTime_pair_ne_top_of_eq_half {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x ≠ ⊤ :=
  integerWalk_meanSetHittingTime_pair_ne_top (by linarith) hab hax hxb

/-- **Symmetric Gambler's Ruin upper-barrier exit probability.** When `(p : ℝ) = 1 / 2`, `a < b`,
and `a ≤ x ≤ b`, the probability that `integerWalk p` started at `x` hits `b` strictly before `a`
is `(x - a) / (b - a)`. -/
theorem integerWalk_hitBeforeProb_right_of_eq_half {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb {b} {a} x = ((x - a : ℤ) : ℝ) / ((b - a : ℤ) : ℝ) := by
  have hba_ne : ((b - a : ℤ) : ℝ) ≠ 0 := (Int.cast_pos.mpr (sub_pos.mpr hab)).ne'
  exact eq_hitBeforeProb_integerWalk_of_harmonic (by linarith) hab hax hxb
    (φ := fun z ↦ ((z - a : ℤ) : ℝ) / ((b - a : ℤ) : ℝ))
    (by simp) (div_self hba_ne) fun z _ _ ↦ by rw [hp]; push_cast; field_simp [hba_ne]; ring

/-- **Symmetric Gambler's Ruin lower-barrier exit probability.** When `(p : ℝ) = 1 / 2`, `a < b`,
and `a ≤ x ≤ b`, the probability that `integerWalk p` started at `x` hits `a` strictly before `b`
is `(b - x) / (b - a)`. -/
theorem integerWalk_hitBeforeProb_left_of_eq_half {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb {a} {b} x = ((b - x : ℤ) : ℝ) / ((b - a : ℤ) : ℝ) := by
  have hba_ne : ((b - a : ℤ) : ℝ) ≠ 0 := (Int.cast_pos.mpr (sub_pos.mpr hab)).ne'
  rw [hitBeforeProb_left_eq_one_sub_right (by linarith) hab hax hxb,
    integerWalk_hitBeforeProb_right_of_eq_half hp hab hax hxb]
  field_simp [hba_ne]; push_cast; ring

/-- **Symmetric Gambler's Ruin quadratic mean exit duration (`toReal` form).** When
`(p : ℝ) = 1 / 2`, `a < b`, and `a ≤ x ≤ b`, the real expected exit time from `{a, b}` started at
`x` equals `(x - a) * (b - x)`. -/
theorem integerWalk_toReal_meanSetHittingTime_pair_of_eq_half {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ((integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x).toReal =
      ((x - a : ℤ) : ℝ) * ((b - x : ℤ) : ℝ) :=
  eq_toReal_meanSetHittingTime_integerWalk_of_poisson (by linarith) hab hax hxb
    (ψ := fun z ↦ ((z - a : ℤ) : ℝ) * ((b - z : ℤ) : ℝ))
    (by simp) (by simp) fun z _ _ ↦ by rw [hp]; push_cast; ring

/-- **Symmetric Gambler's Ruin quadratic mean exit duration (`ℝ≥0∞` form).** When
`(p : ℝ) = 1 / 2`, `a < b`, and `a ≤ x ≤ b`,
`(integerWalk p).meanSetHittingTime {a, b} x = ENNReal.ofReal ((x - a) * (b - x))`. -/
theorem integerWalk_meanSetHittingTime_pair_of_eq_half {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x =
      ENNReal.ofReal (((x - a : ℤ) : ℝ) * ((b - x : ℤ) : ℝ)) := by
  rw [← integerWalk_toReal_meanSetHittingTime_pair_of_eq_half hp hab hax hxb,
    ENNReal.ofReal_toReal (integerWalk_meanSetHittingTime_pair_ne_top_of_eq_half hp hab hax hxb)]

end SymmetricGamblerRuin

/-! #### Asymmetric walk and half-line escape -/

section AsymmetricAndHalfLine

private lemma rho_zpow_step {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (z a : ℤ) :
    (p : ℝ) * (((1 - (p : ℝ)) / p) ^ (z + 1 - a)) +
      (1 - (p : ℝ)) * (((1 - (p : ℝ)) / p) ^ (z - 1 - a)) =
    ((1 - (p : ℝ)) / p) ^ (z - a) := by
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  have hρ_ne : (1 - (p : ℝ)) / p ≠ 0 := div_ne_zero (sub_pos.mpr hp1).ne' hp_ne
  rw [show z + 1 - a = (z - a) + 1 by omega, show z - 1 - a = (z - a) - 1 by omega,
    zpow_add_one₀ hρ_ne, zpow_sub_one₀ hρ_ne]
  field_simp; ring

private lemma one_sub_rho_zpow_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) {a b : ℤ} (hab : a < b) :
    1 - ((1 - (p : ℝ)) / p) ^ (b - a) ≠ 0 := by
  have hρ_pos : 0 < (1 - (p : ℝ)) / p := div_pos (sub_pos.mpr hp1) hp0
  have hρ_ne_one : (1 - (p : ℝ)) / p ≠ 1 := fun h ↦ by
    rw [div_eq_one_iff_eq hp0.ne'] at h; exact hp_ne (by linarith)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab.le)
  rw [hN, zpow_natCast, sub_ne_zero]
  exact fun hpow ↦ hρ_ne_one ((pow_eq_one_iff_of_nonneg hρ_pos.le (by omega)).mp hpow.symm)

/-- **Asymmetric Gambler's Ruin upper-barrier exit probability.** For `0 < (p : ℝ) < 1` with
`(p : ℝ) ≠ 1 / 2`, `a < b`, and `a ≤ x ≤ b`, the probability that `integerWalk p` started at `x`
hits `b` strictly before `a` is `(1 - ((1 - p) / p) ^ (x - a)) / (1 - ((1 - p) / p) ^ (b - a))`. -/
theorem integerWalk_hitBeforeProb_right_of_ne_half {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) {a b x : ℤ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb {b} {a} x =
      (1 - ((1 - (p : ℝ)) / p) ^ (x - a)) / (1 - ((1 - (p : ℝ)) / p) ^ (b - a)) := by
  have hden_ne : 1 - ((1 - (p : ℝ)) / p) ^ (b - a) ≠ 0 :=
    one_sub_rho_zpow_ne_zero hp0 hp1 hp_ne hab
  exact eq_hitBeforeProb_integerWalk_of_harmonic hp0 hab hax hxb
    (φ := fun z ↦ (1 - ((1 - (p : ℝ)) / p) ^ (z - a)) / (1 - ((1 - (p : ℝ)) / p) ^ (b - a)))
    (by simp) (div_self hden_ne) fun z _ _ ↦ by
      have hstep := rho_zpow_step hp0 hp1 z a
      field_simp [hden_ne]; linarith

/-- **Asymmetric Gambler's Ruin lower-barrier exit probability.** For `0 < (p : ℝ) < 1` with
`(p : ℝ) ≠ 1 / 2`, `a < b`, and `a ≤ x ≤ b`, the probability that `integerWalk p` started at `x`
hits `a` strictly before `b` is
`(((1 - p) / p) ^ (x - a) - ((1 - p) / p) ^ (b - a)) / (1 - ((1 - p) / p) ^ (b - a))`. -/
theorem integerWalk_hitBeforeProb_left_of_ne_half {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) {a b x : ℤ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).hitBeforeProb {a} {b} x =
      (((1 - (p : ℝ)) / p) ^ (x - a) - ((1 - (p : ℝ)) / p) ^ (b - a)) /
        (1 - ((1 - (p : ℝ)) / p) ^ (b - a)) := by
  have hden_ne : 1 - ((1 - (p : ℝ)) / p) ^ (b - a) ≠ 0 :=
    one_sub_rho_zpow_ne_zero hp0 hp1 hp_ne hab
  rw [hitBeforeProb_left_eq_one_sub_right hp0 hab hax hxb,
    integerWalk_hitBeforeProb_right_of_ne_half hp0 hp1 hp_ne hab hax hxb]
  field_simp [hden_ne]; ring

/-- **Asymmetric Gambler's Ruin drift expected exit duration.** For `0 < (p : ℝ) < 1` with
`(p : ℝ) ≠ 1 / 2`, `a < b`, and `a ≤ x ≤ b`, the real expected entrance time into `{a, b}` equals
`(1 / (1 - 2 * p)) * ((x - a) - (b - a) * ((1 - ρ ^ (x - a)) / (1 - ρ ^ (b - a))))` where
`ρ = (1 - p) / p`. -/
theorem integerWalk_toReal_meanSetHittingTime_pair_of_ne_half {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ((integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x).toReal =
      (1 / (1 - 2 * (p : ℝ))) *
        (((x - a : ℤ) : ℝ) -
          ((b - a : ℤ) : ℝ) *
            ((1 - ((1 - (p : ℝ)) / p) ^ (x - a)) /
              (1 - ((1 - (p : ℝ)) / p) ^ (b - a)))) := by
  have hden_ne : 1 - ((1 - (p : ℝ)) / p) ^ (b - a) ≠ 0 :=
    one_sub_rho_zpow_ne_zero hp0 hp1 hp_ne hab
  have hdrift_ne : 1 - 2 * (p : ℝ) ≠ 0 := fun h ↦ hp_ne (by linarith)
  exact eq_toReal_meanSetHittingTime_integerWalk_of_poisson hp0 hab hax hxb
    (ψ := fun z ↦ (1 / (1 - 2 * (p : ℝ))) *
      (((z - a : ℤ) : ℝ) - ((b - a : ℤ) : ℝ) *
        ((1 - ((1 - (p : ℝ)) / p) ^ (z - a)) / (1 - ((1 - (p : ℝ)) / p) ^ (b - a)))))
    (by simp) (by simp [div_self hden_ne]) fun z _ _ ↦ by
      have hstep := rho_zpow_step hp0 hp1 z a
      push_cast; field_simp [hden_ne, hdrift_ne]
      linear_combination (-(b - a : ℝ)) * hstep

/-- **Asymmetric Gambler's Ruin drift expected exit duration (`ℝ≥0∞` form).** For `0 < (p : ℝ) < 1`
with `(p : ℝ) ≠ 1 / 2`, `a < b`, and `a ≤ x ≤ b`, `(integerWalk p).meanSetHittingTime {a, b} x`
equals `ENNReal.ofReal` of the drift exit formula. -/
theorem integerWalk_meanSetHittingTime_pair_of_ne_half {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (integerWalk p).meanSetHittingTime ({a, b} : Set ℤ) x =
      ENNReal.ofReal ((1 / (1 - 2 * (p : ℝ))) *
        (((x - a : ℤ) : ℝ) -
          ((b - a : ℤ) : ℝ) *
            ((1 - ((1 - (p : ℝ)) / p) ^ (x - a)) /
              (1 - ((1 - (p : ℝ)) / p) ^ (b - a))))) := by
  rw [← integerWalk_toReal_meanSetHittingTime_pair_of_ne_half hp0 hp1 hp_ne hab hax hxb,
    ENNReal.ofReal_toReal (integerWalk_meanSetHittingTime_pair_ne_top hp0 hab hax hxb)]

private lemma unit_step_upper_bound {ω : ℕ → ℤ}
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) (j : ℕ) :
    ω j ≤ ω 0 + (j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih => rcases hstep j with h1 | h2 <;> omega

private lemma hittingAfter_singleton_mono_barrier {ω : ℕ → ℤ} {b : ℤ} (h0 : ω 0 < b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1) :
    Function.hittingAfter ω {b} 0 ≤ Function.hittingAfter ω {b + 1} 0 := by
  rw [← hittingAfter_Ici_eq_singleton h0.le hstep,
    ← hittingAfter_Ici_eq_singleton (by omega : ω 0 ≤ b + 1) hstep]
  exact Function.hittingAfter_set_antitone ω 0 fun y hy ↦ by
    simp only [Set.mem_Ici] at hy ⊢; omega

private lemma tendsto_halfLine_limit {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {a x : ℤ} (hax : a ≤ x) :
    Filter.Tendsto (fun n : ℕ ↦
      if (p : ℝ) = 1 / 2 then
        (((x + (n : ℤ) + 1 - x : ℤ) : ℝ) / ((x + (n : ℤ) + 1 - a : ℤ) : ℝ))
      else
        ((((1 - (p : ℝ)) / p) ^ (x - a) - ((1 - (p : ℝ)) / p) ^ (x + (n : ℤ) + 1 - a)) /
          (1 - ((1 - (p : ℝ)) / p) ^ (x + (n : ℤ) + 1 - a))))
      Filter.atTop (nhds (min 1 (((1 - (p : ℝ)) / p) ^ (x - a)))) := by
  set ρ : ℝ := (1 - (p : ℝ)) / p
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hp1) hp0
  by_cases hp_half : (p : ℝ) = 1 / 2
  · simp_rw [ite_eq_left hp_half]
    have hρ_eq : ρ = 1 := by simp [ρ, hp_half]; norm_num
    rw [hρ_eq, one_zpow, min_self]
    let c : ℝ := ((x - a : ℤ) : ℝ)
    have hc_nonneg : 0 ≤ c := Int.cast_nonneg (sub_nonneg.mpr hax)
    have hfn : (fun n : ℕ ↦ (((x + (n : ℤ) + 1 - x : ℤ) : ℝ) /
        ((x + (n : ℤ) + 1 - a : ℤ) : ℝ))) = fun n : ℕ ↦ 1 - c / ((n : ℝ) + 1 + c) := by
      funext n
      have hden_pos : 0 < (n : ℝ) + 1 + c := by positivity
      rw [show ((x + (n : ℤ) + 1 - x : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        show ((x + (n : ℤ) + 1 - a : ℤ) : ℝ) = (n : ℝ) + 1 + c by dsimp [c]; push_cast; ring]
      field_simp [hden_pos.ne']; ring
    rw [hfn]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
  · simp_rw [ite_eq_right hp_half]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hax)
    rcases lt_trichotomy ρ 1 with hρ_lt | hρ_eq | hρ_gt
    · rw [min_eq_right (by rw [hk, zpow_natCast]; exact pow_le_one₀ hρ_pos.le hρ_lt.le)]
      have hseq : ∀ n : ℕ, ρ ^ (x + (n : ℤ) + 1 - a) = ρ ^ (k + 1) * ρ ^ n := fun n ↦ by
        rw [show x + (n : ℤ) + 1 - a = ((k + 1 + n : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
      simp_rw [hseq]
      have ht0 : Filter.Tendsto (fun n : ℕ ↦ ρ ^ (k + 1) * ρ ^ n) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt)
      have hquot := Filter.Tendsto.div
        (tendsto_const_nhds (x := ρ ^ (x - a)).sub ht0)
        (tendsto_const_nhds (x := (1 : ℝ)).sub ht0) (by norm_num)
      simpa only [Pi.div_def, sub_zero, div_one] using hquot
    · exfalso
      dsimp [ρ] at hρ_eq; rw [div_eq_one_iff_eq hp0.ne'] at hρ_eq
      exact hp_half (by linarith)
    · rw [min_eq_left (by rw [hk, zpow_natCast]; exact one_le_pow₀ hρ_gt.le)]
      have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
      have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt
      have hrewrite : (fun n : ℕ ↦ (ρ ^ (x - a) - ρ ^ (x + (n : ℤ) + 1 - a)) /
          (1 - ρ ^ (x + (n : ℤ) + 1 - a))) =
          fun n : ℕ ↦ (1 - (ρ⁻¹) ^ (n + 1)) / (1 - (ρ⁻¹) ^ (k + 1) * (ρ⁻¹) ^ n) := by
        funext n
        rw [hk, show x + (n : ℤ) + 1 - a = ((k + 1 + n : ℕ) : ℤ) by omega,
          zpow_natCast, zpow_natCast]
        have hbn_ne : ρ ^ (k + 1 + n) ≠ 0 := pow_ne_zero _ hρ_pos.ne'
        have hnum_eq : ρ ^ k - ρ ^ (k + 1 + n) =
            -(ρ ^ (k + 1 + n)) * (1 - (ρ⁻¹) ^ (n + 1)) := by
          rw [inv_pow, show k + 1 + n = k + (n + 1) by omega, pow_add]
          field_simp [pow_ne_zero (n + 1) hρ_pos.ne']; ring
        have hden_eq : 1 - ρ ^ (k + 1 + n) =
            -(ρ ^ (k + 1 + n)) * (1 - (ρ⁻¹) ^ (k + 1) * (ρ⁻¹) ^ n) := by
          rw [← pow_add, inv_pow]; field_simp [hbn_ne]; ring
        rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (neg_ne_zero.mpr hbn_ne)]
      rw [hrewrite]
      have ht1 : Filter.Tendsto (fun n : ℕ ↦ (ρ⁻¹) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt).comp
          (Filter.tendsto_add_atTop_nat 1)
      have ht2 : Filter.Tendsto (fun n : ℕ ↦ (ρ⁻¹) ^ (k + 1) * (ρ⁻¹) ^ n)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos.le hinv_lt)
      have hquot := Filter.Tendsto.div
        (tendsto_const_nhds (x := (1 : ℝ)).sub ht1)
        (tendsto_const_nhds (x := (1 : ℝ)).sub ht2) (by norm_num)
      simpa only [Pi.div_def, sub_zero, div_one] using hquot

/-- **One-sided half-line hitting probability.** For any nondeterministic step parameter
`0 < (p : ℝ) < 1` (including `p = 1 / 2`) and any `a ≤ x`, the real probability that
`integerWalk p` started at `x` ever visits `a` equals `min 1 (((1 - p) / p) ^ (x - a))`. -/
theorem integerWalk_hittingAfter_singleton_ne_top_real {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {a x : ℤ} (hax : a ≤ x) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real
      {ω | Function.hittingAfter ω {a} 0 ≠ ⊤} =
      min 1 (((1 - (p : ℝ)) / p) ^ (x - a)) := by
  set P := markovChainLaw (Measure.dirac x) (integerWalk p)
  let S_step : Set (ℕ → ℤ) :=
    {ω | ω 0 = x ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1}
  have hS_ae : ∀ᵐ ω ∂P, ω ∈ S_step := ae_unit_steps_integerWalk p x
  let E : ℕ → Set (ℕ → ℤ) := fun n ↦ S_step ∩ hitBeforeEvent {a} {x + (n : ℤ) + 1}
  have hE_mono : Monotone E := by
    refine monotone_nat_of_le_succ fun n ω hω ↦ ?_
    obtain ⟨⟨h0, hstep⟩, hhit_n⟩ := hω
    refine ⟨⟨h0, hstep⟩, ?_⟩
    have hlt := mem_hitBeforeEvent_iff.mp hhit_n
    rw [mem_hitBeforeEvent_iff]
    have hbar := hittingAfter_singleton_mono_barrier (b := x + (n : ℤ) + 1) (by omega) hstep
    rw [show x + (n : ℤ) + 1 + 1 = x + ((n + 1 : ℕ) : ℤ) + 1 by omega] at hbar
    exact lt_of_lt_of_le hlt hbar
  have hUnion : (⋃ n : ℕ, E n) =
      S_step ∩ {ω | Function.hittingAfter ω {a} 0 ≠ ⊤} := by
    ext ω
    simp only [E, Set.mem_iUnion, Set.mem_inter_iff, mem_hitBeforeEvent_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hS, hlt⟩ ↦ ⟨hS, (lt_of_lt_of_le hlt le_top).ne⟩, fun ⟨hS, hne⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    refine ⟨k, hS, ?_⟩
    rw [← hk]
    by_contra! hle
    rw [Function.hittingAfter_le_iff] at hle
    obtain ⟨j, ⟨_, hjk⟩, hjb⟩ := hle
    rw [Set.mem_singleton_iff] at hjb
    have hub := unit_step_upper_bound hS.2 j
    have h0 := hS.1
    omega
  have hinter_real : ∀ A : Set (ℕ → ℤ), P.real (S_step ∩ A) = P.real A := fun A ↦ by
    rw [measureReal_def, measureReal_def]
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hS_ae] with ω hS
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS, h⟩⟩
  have ht_meas : Filter.Tendsto (fun n : ℕ ↦ P.real (E n)) Filter.atTop
      (nhds (P.real {ω | Function.hittingAfter ω {a} 0 ≠ ⊤})) := by
    rw [← hinter_real, ← hUnion]
    have hP_tend := tendsto_measure_iUnion_atTop (μ := P) hE_mono
    simp_rw [measureReal_def]
    simpa only [Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hP_tend
  have hformula : (fun n : ℕ ↦ P.real (E n)) = fun n : ℕ ↦
      if (p : ℝ) = 1 / 2 then
        (((x + (n : ℤ) + 1 - x : ℤ) : ℝ) / ((x + (n : ℤ) + 1 - a : ℤ) : ℝ))
      else
        ((((1 - (p : ℝ)) / p) ^ (x - a) - ((1 - (p : ℝ)) / p) ^ (x + (n : ℤ) + 1 - a)) /
          (1 - ((1 - (p : ℝ)) / p) ^ (x + (n : ℤ) + 1 - a))) := by
    funext n
    rw [hinter_real, ← Kernel.hitBeforeProb_def]
    by_cases hp_half : (p : ℝ) = 1 / 2
    · rw [ite_eq_left hp_half,
        integerWalk_hitBeforeProb_left_of_eq_half hp_half (by omega) hax (by omega)]
    · rw [ite_eq_right hp_half,
        integerWalk_hitBeforeProb_left_of_ne_half hp0 hp1 hp_half (by omega) hax (by omega)]
  rw [hformula] at ht_meas
  exact tendsto_nhds_unique ht_meas (tendsto_halfLine_limit hp0 hp1 hax)

/-- **One-sided rightward escape probability.** When `1 / 2 < (p : ℝ) < 1` and `a ≤ x`, the real
probability that `integerWalk p` started at `x` never visits `a` equals
`1 - ((1 - p) / p) ^ (x - a)`. -/
theorem integerWalk_hittingAfter_singleton_eq_top_real {p : unitInterval}
    (hp_gt : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {a x : ℤ} (hax : a ≤ x) :
    (markovChainLaw (Measure.dirac x) (integerWalk p)).real
      {ω | Function.hittingAfter ω {a} 0 = ⊤} =
      1 - ((1 - (p : ℝ)) / p) ^ (x - a) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hρ_pos : 0 < (1 - (p : ℝ)) / p := div_pos (sub_pos.mpr hp1) hp0
  have hρ_lt : (1 - (p : ℝ)) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hax)
  have hpow_le : ((1 - (p : ℝ)) / p) ^ (x - a) ≤ 1 := by
    rw [hk, zpow_natCast]; exact pow_le_one₀ hρ_pos.le hρ_lt.le
  have hF : MeasurableSet {ω : ℕ → ℤ | Function.hittingAfter ω {a} 0 ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0
  rw [show {ω : ℕ → ℤ | Function.hittingAfter ω {a} 0 = ⊤} =
      {ω : ℕ → ℤ | Function.hittingAfter ω {a} 0 ≠ ⊤}ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub hF,
    integerWalk_hittingAfter_singleton_ne_top_real hp0 hp1 hax, min_eq_right hpow_le]

/-- **Strict positivity of rightward half-line escape.** When `1 / 2 < (p : ℝ) < 1` and `a < x`,
`integerWalk p` started at `x` escapes to `+∞` without ever hitting `a` with strictly positive
probability. -/
theorem integerWalk_hittingAfter_singleton_eq_top_real_pos {p : unitInterval}
    (hp_gt : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {a x : ℤ} (hax : a < x) :
    0 < (markovChainLaw (Measure.dirac x) (integerWalk p)).real
      {ω | Function.hittingAfter ω {a} 0 = ⊤} := by
  rw [integerWalk_hittingAfter_singleton_eq_top_real hp_gt hp1 hax.le]
  have hp0 : 0 < (p : ℝ) := by linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hax.le)
  rw [hk, zpow_natCast, sub_pos]
  exact pow_lt_one₀ (div_pos (sub_pos.mpr hp1) hp0).le ((div_lt_one hp0).mpr (by linarith))
    (by omega)

end AsymmetricAndHalfLine

/-! ### Sharpness witness: non-uniqueness without almost-sure absorption -/

section NonUniquenessWitness

/-- **Dirichlet boundary non-uniqueness without almost-sure absorption.** Under rightward drift
`1 / 2 < (p : ℝ) < 1` on `ℤ` with `B = ∅` and `C = Set.Iic 0`, there exist two distinct
`[0, 1]`-valued functions `u₀ ≠ u₁` on `ℤ` that both vanish on `Set.Iic 0` (and vacuously equal `1`
on `∅`) and are `integerWalk p`-harmonic everywhere outside `Set.Iic 0`, witnessing that the
almost-sure absorption hypothesis in `Kernel.eq_hitBeforeProb_of_bounded` cannot be omitted. -/
theorem exists_bounded_harmonic_ne_on_intWalk {p : unitInterval}
    (hp_gt : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ u₀ u₁ : ℤ → ℝ,
      u₀ ≠ u₁ ∧
      (∀ z : ℤ, 0 ≤ u₀ z ∧ u₀ z ≤ 1) ∧
      (∀ z : ℤ, 0 ≤ u₁ z ∧ u₁ z ≤ 1) ∧
      (∀ z ∈ Set.Iic (0 : ℤ), u₀ z = 0) ∧
      (∀ z ∈ Set.Iic (0 : ℤ), u₁ z = 0) ∧
      (∀ z ∉ Set.Iic (0 : ℤ), u₀ z = ∫ y, u₀ y ∂integerWalk p z) ∧
      (∀ z ∉ Set.Iic (0 : ℤ), u₁ z = ∫ y, u₁ y ∂integerWalk p z) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  set ρ : ℝ := (1 - (p : ℝ)) / p
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hp1) hp0
  have hρ_lt : ρ < 1 := (div_lt_one hp0).mpr (by linarith)
  let u₀ : ℤ → ℝ := fun _ ↦ 0
  let u₁ : ℤ → ℝ := fun z ↦ if z ≤ 0 then 0 else 1 - ρ ^ z
  have hu₁_val : ∀ {z : ℤ}, 0 ≤ z → u₁ z = 1 - ρ ^ z := fun {z} hz ↦ by
    dsimp only [u₁]; split_ifs with hle
    · simp [le_antisymm hle hz]
    · rfl
  refine ⟨u₀, u₁, ?_, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun z ↦ ?_,
    fun _ _ ↦ rfl, fun z hz ↦ ?_, fun _ _ ↦ by simp [u₀], fun z hz ↦ ?_⟩
  · intro heq
    have h1 := congrFun heq 1
    dsimp only [u₀, u₁] at h1
    rw [ite_eq_right (by omega), zpow_one] at h1
    linarith
  · dsimp only [u₁]; split_ifs with hle
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at hle
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hle.le
      rw [hk, zpow_natCast]
      exact ⟨sub_nonneg.mpr (pow_le_one₀ hρ_pos.le hρ_lt.le),
        sub_le_self 1 (pow_nonneg hρ_pos.le k)⟩
  · simp only [Set.mem_Iic] at hz; dsimp only [u₁]; exact ite_eq_left hz
  · simp only [Set.mem_Iic, not_le] at hz
    rw [integral_integerWalk_apply, hu₁_val (by omega), hu₁_val (by omega), hu₁_val (by omega)]
    have hstep := rho_zpow_step hp0 hp1 z 0
    simp only [sub_zero] at hstep; dsimp only [ρ] at hstep ⊢; linarith

end NonUniquenessWitness

end TauCeti.Probability

end
