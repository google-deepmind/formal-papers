module

public import PaperLib.Probability.Renewal.LadderDuality
public import PaperLib.Probability.Renewal.SpreadOut
public import TauCeti.Probability.Renewal.Measure

import PaperLib.Probability.Renewal.UniformRenewal.Stone
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Sided Key Renewal Theorem for Spread-Out Step Laws via Ladder Decomposition

This module proves the Feller–Spitzer ascending ladder decomposition $U = (\iota_\# U_+) * V_-$
and the two-sided key renewal theorem on $\mathbb{R}$ for positive-mean, absolutely continuous
step laws $\nu \ll \lambda$. On $\mathbb{R}^{\mathbb{N}}$ with partial sums $S_n$ and product law
$\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$ (`PaperLib.Probability.Renewal.LadderDuality`), we
define the strict ascending ladder epoch $\tau_+$, iterated epochs $\sigma_k$, ladder height $H_+$
with law $\mu_+$ on $\mathbb{R}_{\ge 0}$, and pre-ladder occupation measure $V_-$ on $\mathbb{R}$
(supported on $(-\infty, 0]$). For integrable $\nu$ with $\int x\,\mathrm{d}\nu > 0$, the strong
law, last-global-minimum factorization, and prefix reversal yield
$\mathbf{P}_0(\forall j \ge 1,\, S_j > 0) > 0$, $V_-(\mathbb{R}) = \mathbf{E}[\tau_+] < \infty$,
and Wald's identity $\int x\,\mathrm{d}\mu_+ = V_-(\mathbb{R}) \int x\,\mathrm{d}\nu$. When
$\nu \ll \lambda$, $\iota_\# \mu_+$ is spread-out, strong Markov partitioning gives
$U = (\iota_\# U_+) * V_-$, and Stone's renewal decomposition yields
$\int g(t - z)\,\mathrm{d}U(z) = \sum_{n=0}^\infty \int g(t - z)\,\mathrm{d}\nu^{*n}(z) \to
(\int x\,\mathrm{d}\nu)^{-1} \int g(u)\,\mathrm{d}u$ as $t \to +\infty$ for bounded measurable
$g \in L^1(\mathbb{R})$ with $g(t) \to 0$ as $t \to +\infty$.

## Main declarations

- `ProbabilityTheory.strictAscLadderEpoch`, `strictAscLadderIter`, `ascLadderHeight`,
  `ascLadderHeightLaw`, `preAscLadderMeasure`: strict ascending ladder objects.
- `ProbabilityTheory.hasLaw_walkPartialSum`, `ae_tendsto_walkPartialSum_atTop`,
  `ae_strictAscLadderEpoch_ne_top`, `ae_strictAscLadderIter_ne_top`,
  `pos_walkStepLaw_forall_pos_walkPartialSum`, `isFiniteMeasure_preAscLadderMeasure`,
  `integrable_coe_ascLadderHeightLaw`, `integral_coe_ascLadderHeightLaw`,
  `lintegral_coe_ascLadderHeightLaw`: drift, finiteness of $\mathbf{E}[\tau_+]$, and Wald's
  identity.
- `ProbabilityTheory.restrict_Ioi_zero_le_map_coe_ascLadderHeightLaw`,
  `isSpreadOut_map_coe_ascLadderHeightLaw`, `lintegral_renewalMeasure_eq_ladder`,
  `renewalMeasure_eq_conv_preAscLadderMeasure`: spread-out heights and ladder decomposition.
- `ProbabilityTheory.integrable_sub_renewalMeasure`, `summable_integral_sub_convolutionPower`,
  `tsum_integral_sub_convolutionPower_eq_integral_renewalMeasure`,
  `tendsto_twoSidedRenewal_integral`, `tendsto_twoSidedRenewal_tsum_integral`,
  `lintegral_sub_renewalMeasure_lt_top`, `tendsto_twoSidedRenewal_lintegral`,
  `tendsto_twoSidedRenewal_lintegral_toReal`, `tendsto_twoSidedRenewal_tsum_lintegral_toReal`,
  `exists_signed_absolutelyContinuous_positiveMean_measure`: key renewal theorems and witness.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Prefix-Suffix Independence and Partial-Sum Shift Helpers -/

section PrefixShiftHelpers

private def walkPrefix (m : ℕ) (ω : ℕ → ℝ) : Fin m → ℝ := fun i ↦ ω i.val

private def walkShift (m : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun k ↦ ω (m + k)

private def prefixPartialSum (m k : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, if i.val < k then u i else 0

private lemma measurable_walkPrefix (m : ℕ) : Measurable (walkPrefix m) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val

private lemma measurable_walkShift (m : ℕ) : Measurable (walkShift m) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply (m + k)

private lemma measurable_prefixPartialSum (m k : ℕ) : Measurable (prefixPartialSum m k) :=
  Finset.measurable_sum _ fun i _ ↦ by by_cases hik : i.val < k <;> simp [hik, measurable_pi_apply]

private lemma prefixPartialSum_walkPrefix {m k : ℕ} (hkm : k ≤ m) (ω : ℕ → ℝ) :
    prefixPartialSum m k (walkPrefix m ω) = walkPartialSum k ω := by
  rw [prefixPartialSum, walkPartialSum_def]; simp only [walkPrefix]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then ω i else 0), ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

private lemma walkPartialSum_add (m j : ℕ) (ω : ℕ → ℝ) :
    walkPartialSum (m + j) ω = walkPartialSum m ω + walkPartialSum j (walkShift m ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, walkPartialSum_succ, walkPartialSum_succ, ih, walkShift, add_assoc]

private lemma map_walkPrefix_walkShift_walkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m : ℕ) : (walkStepLaw ν).map (fun ω ↦ (walkPrefix m ω, walkShift m ω)) =
      ((walkStepLaw ν).map (walkPrefix m)).prod (walkStepLaw ν) := by
  rw [walkStepLaw_def]
  have hdisj :
      Disjoint (Set.range fun i : Fin m ↦ (i.val : ℕ)) (Set.range fun k : ℕ ↦ m + k) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨k, hk⟩; have := i.isLt; dsimp only at hk; omega
  exact TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ ν) (add_right_injective m) hdisj

private lemma indepFun_walkPrefix_walkShift (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) :
    IndepFun (walkPrefix m) (walkShift m) (walkStepLaw ν) := by
  rw [walkStepLaw_def]
  have hdisj : Disjoint ({i : ℕ | i < m} : Set ℕ) ({i : ℕ | m ≤ i} : Set ℕ) :=
    Set.disjoint_left.2 fun _ hi1 hi2 ↦ (show m ≤ _ from hi2).not_gt hi1
  exact IndepFun.comp (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν) hdisj)
    (φ := fun (y : ↥({i : ℕ | i < m} : Set ℕ) → ℝ) (i : Fin m) ↦ y ⟨i.val, i.isLt⟩)
    (ψ := fun (y : ↥({i : ℕ | m ≤ i} : Set ℕ) → ℝ) (k : ℕ) ↦ y ⟨m + k, Nat.le_add_right m k⟩)
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)

private lemma lintegral_prefix_shift_walkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    {H : (Fin m → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω, H (walkPrefix m ω) (walkShift m ω) ∂(walkStepLaw ν) =
      ∫⁻ ω, (∫⁻ ω', H (walkPrefix m ω) ω' ∂(walkStepLaw ν)) ∂(walkStepLaw ν) := by
  change ∫⁻ ω, Function.uncurry H (walkPrefix m ω, walkShift m ω) ∂(walkStepLaw ν) = _
  rw [← lintegral_map hH ((measurable_walkPrefix m).prodMk (measurable_walkShift m)),
    map_walkPrefix_walkShift_walkStepLaw, lintegral_prod (Function.uncurry H) hH.aemeasurable,
    lintegral_map hH.lintegral_prod_right' (measurable_walkPrefix m)]; rfl

private lemma lintegral_set_prefix_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    {B : Set (Fin m → ℝ)} (hB : MeasurableSet B)
    {H : (Fin m → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ ω in walkPrefix m ⁻¹' B, H (walkPrefix m ω) (walkShift m ω) ∂(walkStepLaw ν) =
      ∫⁻ ω in walkPrefix m ⁻¹' B,
        (∫⁻ ω', H (walkPrefix m ω) ω' ∂(walkStepLaw ν)) ∂(walkStepLaw ν) := by
  let H' : (Fin m → ℝ) → (ℕ → ℝ) → ℝ≥0∞ := fun u ω' ↦ B.indicator (fun u ↦ H u ω') u
  have hH' : Measurable (Function.uncurry H') :=
    (show Function.uncurry H' = (Prod.fst ⁻¹' B).indicator (Function.uncurry H) from by
      ext ⟨u, ω'⟩; by_cases hu : u ∈ B <;> simp [H', hu]) ▸ hH.indicator (measurable_fst hB)
  rw [← lintegral_indicator (measurable_walkPrefix m hB),
    lintegral_congr (g := fun ω ↦ H' (walkPrefix m ω) (walkShift m ω))
      fun ω ↦ by by_cases hu : walkPrefix m ω ∈ B <;> simp [H', hu],
    lintegral_prefix_shift_walkStepLaw ν m hH', ← lintegral_indicator (measurable_walkPrefix m hB)]
  exact lintegral_congr fun ω ↦ by by_cases hu : walkPrefix m ω ∈ B <;> simp [H', hu]

private lemma walkStepLaw_inter_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    {B : Set (Fin m → ℝ)} (hB : MeasurableSet B) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
    walkStepLaw ν ((walkPrefix m ⁻¹' B) ∩ (walkShift m ⁻¹' C)) =
      walkStepLaw ν (walkPrefix m ⁻¹' B) * walkStepLaw ν C := by
  rw [inter_comm, ← Measure.restrict_apply (measurable_walkShift m hC),
    ← lintegral_indicator_one (measurable_walkShift m hC)]
  have h1 (ω : ℕ → ℝ) : (walkShift m ⁻¹' C).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
      C.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (walkShift m ω) := by
    by_cases h : walkShift m ω ∈ C <;> simp [h]
  rw [lintegral_congr h1, lintegral_set_prefix_shift ν m hB
    (H := fun _ ω' ↦ C.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω')
    ((measurable_const.indicator hC).comp measurable_snd)]
  simp_rw [lintegral_indicator_one hC]; rw [setLIntegral_const, mul_comm]

private lemma integral_eval_walkStepLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    ∫ ω, ω k ∂(walkStepLaw ν) = ∫ x, x ∂ν := by
  have h := integral_map (hasLaw_eval_walkStepLaw ν k).aemeasurable (f := id) (by fun_prop)
  rw [(hasLaw_eval_walkStepLaw ν k).map_eq] at h; exact h.symm

private lemma pos_measure_Ioi_of_pos_integral (ν : Measure ℝ) (hpos : 0 < ∫ x, x ∂ν) :
    0 < ν (Set.Ioi 0) :=
  pos_iff_ne_zero.2 fun h0 ↦ hpos.not_ge (integral_nonpos_of_ae <| show ∀ᵐ x : ℝ ∂ν, x ≤ 0 by
    rwa [ae_iff, show {a : ℝ | ¬ a ≤ 0} = Set.Ioi 0 from by ext a; simp [not_le]])

end PrefixShiftHelpers

/-! ### Strict Ascending Ladder Epochs, Heights, and Pre-Ladder Occupation Measure -/

section AscLadderDefs

/-- The first strict ascending ladder epoch $\tau_+(\omega) = \inf\{k \ge 1 : S_k(\omega) > 0\}$. -/
noncomputable def strictAscLadderEpoch (ω : ℕ → ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ 0 < walkPartialSum k ω}

/-- Definitional unfolding of `ProbabilityTheory.strictAscLadderEpoch`. -/
lemma strictAscLadderEpoch_def (ω : ℕ → ℝ) : strictAscLadderEpoch ω =
    sInf {m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = m ∧ 0 < walkPartialSum k ω} := by rfl

/-- Characterization of `(n : ℕ∞) < strictAscLadderEpoch ω`. -/
lemma lt_strictAscLadderEpoch_iff {n : ℕ} {ω : ℕ → ℝ} :
    (n : ℕ∞) < strictAscLadderEpoch ω ↔ ∀ m ∈ Finset.Icc 1 n, walkPartialSum m ω ≤ 0 := by
  rw [strictAscLadderEpoch_def, lt_sInf_iff]
  refine ⟨fun ⟨b, hnb, hb⟩ m hm ↦ by_contra fun h ↦ ?_, fun h ↦
    ⟨((n + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self n, fun m ⟨k, hk1, hkm, hkpos⟩ ↦ by
      rw [← hkm, Nat.cast_le]; by_contra! hkn
      exact (h k (Finset.mem_Icc.2 ⟨hk1, by omega⟩)).not_gt hkpos⟩⟩
  push Not at h; rw [Finset.mem_Icc] at hm
  have hnm : (n : ℕ∞) < (m : ℕ∞) := hnb.trans_le (hb ⟨m, hm.1, rfl, h⟩)
  rw [Nat.cast_lt] at hnm; omega

/-- $0 < \tau_+(\omega)$ identically. -/
lemma zero_lt_strictAscLadderEpoch (ω : ℕ → ℝ) : (0 : ℕ∞) < strictAscLadderEpoch ω := by
  rw [← Nat.cast_zero, lt_strictAscLadderEpoch_iff]; simp

/-- Characterization of `strictAscLadderEpoch ω = (n : ℕ∞)`. -/
lemma strictAscLadderEpoch_eq_natCast_iff {n : ℕ} {ω : ℕ → ℝ} :
    strictAscLadderEpoch ω = (n : ℕ∞) ↔
      1 ≤ n ∧ (∀ m ∈ Finset.Icc 1 (n - 1), walkPartialSum m ω ≤ 0) ∧ 0 < walkPartialSum n ω := by
  refine ⟨fun h ↦ ?_, fun ⟨hn1, hle, hpos⟩ ↦ le_antisymm (sInf_le ⟨n, hn1, rfl, hpos⟩) ?_⟩
  · have hn1 : 1 ≤ n := by
      have h0 := zero_lt_strictAscLadderEpoch ω; rw [h, ← Nat.cast_zero, Nat.cast_lt] at h0; omega
    have hle := lt_strictAscLadderEpoch_iff.1 (show ((n - 1 : ℕ) : ℕ∞) < strictAscLadderEpoch ω by
      rw [h, Nat.cast_lt]; omega)
    refine ⟨hn1, hle, by_contra fun hnp ↦ ?_⟩
    push Not at hnp
    have hnlt : (n : ℕ∞) < strictAscLadderEpoch ω := lt_strictAscLadderEpoch_iff.2 fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rcases eq_or_lt_of_le hm.2 with rfl | hlt
      · exact hnp
      · exact hle m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)
    exact lt_irrefl _ (h ▸ hnlt)
  · have hprev := lt_strictAscLadderEpoch_iff.2 hle
    rcases eq_or_ne (strictAscLadderEpoch ω) ⊤ with htop | hne
    · simp [htop]
    · lift strictAscLadderEpoch ω to ℕ using hne with k hk
      rw [Nat.cast_lt] at hprev; rw [Nat.cast_le]; omega

/-- Finiteness characterization of `ProbabilityTheory.strictAscLadderEpoch`. -/
lemma strictAscLadderEpoch_ne_top_iff {ω : ℕ → ℝ} :
    strictAscLadderEpoch ω ≠ ⊤ ↔ ∃ k : ℕ, 1 ≤ k ∧ 0 < walkPartialSum k ω :=
  ⟨fun hne ↦ by
    obtain ⟨hn1, -, hpos⟩ := strictAscLadderEpoch_eq_natCast_iff.1 (ENat.natCast_toNat hne).symm
    exact ⟨_, hn1, hpos⟩,
   fun ⟨k, hk1, hpos⟩ ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top k) (sInf_le ⟨k, hk1, rfl, hpos⟩)⟩

private lemma exists_prefix_set_lt_strictAscLadderEpoch (n : ℕ) :
    ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
      {ω : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω} = walkPrefix n ⁻¹' B := by
  refine ⟨⋂ m ∈ Finset.Icc 1 n, {u : Fin n → ℝ | prefixPartialSum n m u ≤ 0},
    Finset.measurableSet_biInter _ fun m _ ↦
      measurableSet_le (measurable_prefixPartialSum n m) measurable_const, ?_⟩
  ext ω; simp only [mem_ofPred_eq, lt_strictAscLadderEpoch_iff, mem_preimage, mem_iInter]
  exact forall₂_congr fun m hm ↦ by rw [prefixPartialSum_walkPrefix (Finset.mem_Icc.1 hm).2]

/-- Measurability of $\{\omega : \tau_+(\omega) > n\}$. -/
lemma measurableSet_lt_strictAscLadderEpoch (n : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω} := by
  obtain ⟨B, hB, heq⟩ := exists_prefix_set_lt_strictAscLadderEpoch n
  exact heq ▸ measurable_walkPrefix n hB

private lemma exists_prefix_set_strictAscLadderEpoch_eq (n : ℕ) :
    ∃ B : Set (Fin n → ℝ), MeasurableSet B ∧
      {ω : ℕ → ℝ | strictAscLadderEpoch ω = (n : ℕ∞)} = walkPrefix n ⁻¹' B := by
  by_cases hn : 1 ≤ n
  · refine ⟨(⋂ m ∈ Finset.Icc 1 (n - 1), {u : Fin n → ℝ | prefixPartialSum n m u ≤ 0}) ∩
        {u : Fin n → ℝ | 0 < prefixPartialSum n n u},
      (Finset.measurableSet_biInter _ fun m _ ↦
        measurableSet_le (measurable_prefixPartialSum n m) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_prefixPartialSum n n)), ?_⟩
    ext ω; simp only [mem_ofPred_eq, strictAscLadderEpoch_eq_natCast_iff, hn, true_and,
      mem_preimage, mem_inter_iff, mem_iInter]
    exact and_congr (forall₂_congr fun m hm ↦ by
      rw [prefixPartialSum_walkPrefix ((Finset.mem_Icc.1 hm).2.trans (Nat.sub_le n 1))])
      (by rw [prefixPartialSum_walkPrefix le_rfl])
  · exact ⟨∅, MeasurableSet.empty, by ext ω; simp [strictAscLadderEpoch_eq_natCast_iff, hn]⟩

/-- Measurability of $\{\omega : \tau_+(\omega) = n\}$. -/
lemma measurableSet_strictAscLadderEpoch_eq (n : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | strictAscLadderEpoch ω = (n : ℕ∞)} := by
  obtain ⟨B, hB, heq⟩ := exists_prefix_set_strictAscLadderEpoch_eq n
  exact heq ▸ measurable_walkPrefix n hB

/-- Iterated strict ascending ladder epoch $\sigma_k(\omega) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def strictAscLadderIter : ℕ → (ℕ → ℝ) → ℕ∞
  | 0, _ => 0
  | k + 1, ω => if strictAscLadderIter k ω = ⊤ then ⊤ else strictAscLadderIter k ω +
      strictAscLadderEpoch (fun j ↦ ω ((strictAscLadderIter k ω).toNat + j))

/-- $\sigma_0(\omega) = 0$. -/
@[simp] lemma strictAscLadderIter_zero (ω : ℕ → ℝ) : strictAscLadderIter 0 ω = 0 := by rfl

/-- $\sigma_1(\omega) = \tau_+(\omega)$. -/
@[simp] lemma strictAscLadderIter_one (ω : ℕ → ℝ) :
    strictAscLadderIter 1 ω = strictAscLadderEpoch ω := by simp [strictAscLadderIter]

/-- Recursive step equation for `ProbabilityTheory.strictAscLadderIter`. -/
lemma strictAscLadderIter_succ (k : ℕ) (ω : ℕ → ℝ) : strictAscLadderIter (k + 1) ω =
    if strictAscLadderIter k ω = ⊤ then ⊤ else strictAscLadderIter k ω +
      strictAscLadderEpoch (fun j ↦ ω ((strictAscLadderIter k ω).toNat + j)) := by rfl

private lemma strictAscLadderIter_succ_eq_natCast_iff {k m : ℕ} {ω : ℕ → ℝ} :
    strictAscLadderIter (k + 1) ω = (m : ℕ∞) ↔
      ∃ r < m, strictAscLadderIter k ω = (r : ℕ∞) ∧
        strictAscLadderEpoch (walkShift r ω) = ((m - r : ℕ) : ℕ∞) := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hrm, hr, hd⟩ ↦ by
    rw [strictAscLadderIter_succ, hr, ite_eq_right (ENat.natCast_ne_top r), ENat.toNat_natCast]
    change (r : ℕ∞) + strictAscLadderEpoch (walkShift r ω) = (m : ℕ∞)
    rw [hd, ← Nat.cast_add, Nat.add_sub_of_le hrm.le]⟩
  rw [strictAscLadderIter_succ] at h
  by_cases htop : strictAscLadderIter k ω = ⊤
  · simp [htop] at h
  · rw [ite_eq_right htop] at h
    set r := (strictAscLadderIter k ω).toNat
    have hr : strictAscLadderIter k ω = (r : ℕ∞) := (ENat.natCast_toNat htop).symm
    have h' : (r : ℕ∞) + strictAscLadderEpoch (walkShift r ω) = (m : ℕ∞) := hr ▸ h
    have hne_d : strictAscLadderEpoch (walkShift r ω) ≠ ⊤ := fun hd ↦
      ENat.top_ne_natCast m (by rwa [hd, add_top] at h')
    set d := (strictAscLadderEpoch (walkShift r ω)).toNat
    have hd : strictAscLadderEpoch (walkShift r ω) = (d : ℕ∞) := (ENat.natCast_toNat hne_d).symm
    have hd1 := (strictAscLadderEpoch_eq_natCast_iff.1 hd).1
    have hsum : r + d = m := Nat.cast_injective (by rwa [hd, ← Nat.cast_add] at h')
    exact ⟨r, by omega, hr, by rwa [show m - r = d by omega]⟩

private lemma exists_prefix_set_strictAscLadderIter_eq (k m : ℕ) :
    ∃ B : Set (Fin m → ℝ), MeasurableSet B ∧
      {ω : ℕ → ℝ | strictAscLadderIter k ω = (m : ℕ∞)} = walkPrefix m ⁻¹' B := by
  induction k generalizing m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨Set.univ, MeasurableSet.univ, by ext ω; simp⟩
    · exact ⟨∅, MeasurableSet.empty, by
        ext ω; have hne : (0 : ℕ∞) ≠ (m : ℕ∞) := by exact_mod_cast hm.ne
        simp [hne]⟩
  | succ k ih =>
    have hstep (r : ℕ) (hrm : r < m) :
        ∃ C : Set (Fin m → ℝ), MeasurableSet C ∧
          {ω : ℕ → ℝ | strictAscLadderIter k ω = (r : ℕ∞) ∧
            strictAscLadderEpoch (walkShift r ω) = ((m - r : ℕ) : ℕ∞)} = walkPrefix m ⁻¹' C := by
      obtain ⟨B₁, hB₁, heq₁⟩ := ih r
      obtain ⟨B₂, hB₂, heq₂⟩ := exists_prefix_set_strictAscLadderEpoch_eq (m - r)
      refine ⟨((fun u (i : Fin r) ↦ u ⟨i.val, lt_trans i.isLt hrm⟩) ⁻¹' B₁) ∩
          ((fun u (i : Fin (m - r)) ↦ u ⟨r + i.val, by omega⟩) ⁻¹' B₂),
        ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _) hB₁).inter
          ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _) hB₂), ?_⟩
      ext ω; have hm1 := Set.ext_iff.1 heq₁ ω; have hm2 := Set.ext_iff.1 heq₂ (walkShift r ω)
      simp only [mem_ofPred_eq] at hm1 hm2
      simp only [mem_ofPred_eq, hm1, hm2, mem_preimage, mem_inter_iff]; rfl
    choose C hC_meas hC_eq using hstep
    refine ⟨⋃ r : Fin m, C r.val r.isLt, MeasurableSet.iUnion fun r ↦ hC_meas r.val r.isLt, ?_⟩
    ext ω
    simp only [mem_ofPred_eq, strictAscLadderIter_succ_eq_natCast_iff, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨r, hrm, h1, h2⟩ ↦ ⟨⟨r, hrm⟩, (Set.ext_iff.1 (hC_eq r hrm) ω).1 ⟨h1, h2⟩⟩,
      fun ⟨⟨r, hrm⟩, hm⟩ ↦ let ⟨h1, h2⟩ := (Set.ext_iff.1 (hC_eq r hrm) ω).2 hm; ⟨r, hrm, h1, h2⟩⟩

private lemma measurableSet_strictAscLadderIter_eq (k m : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | strictAscLadderIter k ω = (m : ℕ∞)} := by
  obtain ⟨B, hB, heq⟩ := exists_prefix_set_strictAscLadderIter_eq k m
  exact heq ▸ measurable_walkPrefix m hB

private lemma walkPartialSum_nonneg_of_strictAscLadderIter_eq {k m : ℕ} {ω : ℕ → ℝ}
    (h : strictAscLadderIter k ω = (m : ℕ∞)) : 0 ≤ walkPartialSum m ω := by
  induction k generalizing m with
  | zero => have hm : m = 0 := (Nat.cast_injective (by simpa using h)).symm; subst hm; simp
  | succ k ih =>
    obtain ⟨r, hrm, hr, hd⟩ := strictAscLadderIter_succ_eq_natCast_iff.1 h
    rw [show m = r + (m - r) by omega, walkPartialSum_add]
    linarith [ih hr, (strictAscLadderEpoch_eq_natCast_iff.1 hd).2.2]

/-- The strict ascending ladder height $H_+(\omega) = (S_{\tau_+(\omega)}(\omega))_+$. -/
noncomputable def ascLadderHeight (ω : ℕ → ℝ) : ℝ≥0 :=
  (walkPartialSum (strictAscLadderEpoch ω).toNat ω).toNNReal

/-- Definitional unfolding of `ProbabilityTheory.ascLadderHeight`. -/
lemma ascLadderHeight_def (ω : ℕ → ℝ) :
    ascLadderHeight ω = (walkPartialSum (strictAscLadderEpoch ω).toNat ω).toNNReal := by rfl

/-- Measurability of `ProbabilityTheory.ascLadderHeight`. -/
@[fun_prop] lemma measurable_ascLadderHeight : Measurable ascLadderHeight := by
  have htoNat : Measurable fun ω : ℕ → ℝ ↦ (strictAscLadderEpoch ω).toNat := by
    intro s _; rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · convert (MeasurableSet.iUnion fun k ↦ measurableSet_strictAscLadderEpoch_eq (k + 1)).compl
        using 1
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun h0 ⟨k, hk⟩ ↦ by rw [hk, ENat.toNat_natCast] at h0; omega, fun hne ↦ ?_⟩
      by_cases htop : strictAscLadderEpoch ω = ⊤
      · simp [htop]
      · have hm1 := (strictAscLadderEpoch_eq_natCast_iff.1 (ENat.natCast_toNat htop).symm).1
        exact False.elim (hne ⟨(strictAscLadderEpoch ω).toNat - 1, by
          rw [Nat.sub_add_cancel hm1, ENat.natCast_toNat htop]⟩)
    · convert measurableSet_strictAscLadderEpoch_eq n using 1
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ by
        have htop : strictAscLadderEpoch ω ≠ ⊤ := fun ht ↦ by simp [ht] at h; omega
        rw [← h, ENat.natCast_toNat htop], fun h ↦ by rw [h, ENat.toNat_natCast]⟩
  exact ((measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) ↦ walkPartialSum p.1 p.2)
    fun n ↦ measurable_walkPartialSum n).comp (htoNat.prodMk measurable_id)).real_toNNReal

private lemma coe_ascLadderHeight_of_ne_top {ω : ℕ → ℝ} (h : strictAscLadderEpoch ω ≠ ⊤) :
    (ascLadderHeight ω : ℝ) = walkPartialSum (strictAscLadderEpoch ω).toNat ω :=
  Real.coe_toNNReal _ (strictAscLadderEpoch_eq_natCast_iff.1 (ENat.natCast_toNat h).symm).2.2.le

/-- Strict ascending ladder height law $\mu_+ = (H_+)_\# \mathbf{P}_0$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def ascLadderHeightLaw (ν : Measure ℝ) : Measure ℝ≥0 :=
  (walkStepLaw ν).map ascLadderHeight

/-- Definitional unfolding of `ProbabilityTheory.ascLadderHeightLaw`. -/
lemma ascLadderHeightLaw_def (ν : Measure ℝ) :
    ascLadderHeightLaw ν = (walkStepLaw ν).map ascLadderHeight := by rfl

/-- `ProbabilityTheory.ascLadderHeightLaw ν` is a probability measure whenever `ν` is. -/
instance instIsProbabilityMeasureAscLadderHeightLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ascLadderHeightLaw ν) := by rw [ascLadderHeightLaw_def]; infer_instance

/-- The pre-ladder occupation measure
$V_- = \sum_{n=0}^\infty (S_n)_\# (\mathbf{P}_0|_{\{\tau_+ > n\}})$ on $\mathbb{R}$. -/
noncomputable def preAscLadderMeasure (ν : Measure ℝ) : Measure ℝ := Measure.sum fun n : ℕ ↦
  ((walkStepLaw ν).restrict {ω | (n : ℕ∞) < strictAscLadderEpoch ω}).map (walkPartialSum n)

/-- Definitional unfolding of `ProbabilityTheory.preAscLadderMeasure`. -/
lemma preAscLadderMeasure_def (ν : Measure ℝ) : preAscLadderMeasure ν = Measure.sum fun n : ℕ ↦
    ((walkStepLaw ν).restrict {ω | (n : ℕ∞) < strictAscLadderEpoch ω}).map
      (walkPartialSum n) := by rfl

/-- `ProbabilityTheory.preAscLadderMeasure ν` is s-finite for every probability measure `ν`. -/
instance instSFinitePreAscLadderMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    SFinite (preAscLadderMeasure ν) := by rw [preAscLadderMeasure_def]; infer_instance

/-- Total mass $V_-(\mathbb{R}) = \sum_{n=0}^\infty \mathbf{P}_0(\tau_+ > n)$. -/
theorem preAscLadderMeasure_univ (ν : Measure ℝ) : preAscLadderMeasure ν Set.univ =
    ∑' n : ℕ, walkStepLaw ν {ω | (n : ℕ∞) < strictAscLadderEpoch ω} := by
  rw [preAscLadderMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun n ↦ by
    rw [Measure.map_apply (measurable_walkPartialSum n) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]

/-- The pre-ladder occupation measure $V_-$ vanishes on $(0, \infty)$: $V_-((0, \infty)) = 0$. -/
theorem preAscLadderMeasure_Ioi_zero (ν : Measure ℝ) : preAscLadderMeasure ν (Set.Ioi 0) = 0 := by
  rw [preAscLadderMeasure_def, Measure.sum_apply _ measurableSet_Ioi, tsum_eq_zero_iff]; intro n
  rw [Measure.map_apply (measurable_walkPartialSum n) measurableSet_Ioi,
    Measure.restrict_apply ((measurable_walkPartialSum n) measurableSet_Ioi)]
  convert measure_empty (μ := walkStepLaw ν)
  ext ω; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq,
    lt_strictAscLadderEpoch_iff, mem_empty_iff_false, iff_false, not_and]
  intro hpos hle
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hpos
  · exact (hle n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)).not_gt hpos

/-- Lebesgue integration against `ProbabilityTheory.preAscLadderMeasure`. -/
theorem lintegral_preAscLadderMeasure (ν : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(preAscLadderMeasure ν) =
      ∑' n : ℕ, ∫⁻ ω in {ω | (n : ℕ∞) < strictAscLadderEpoch ω},
        f (walkPartialSum n ω) ∂(walkStepLaw ν) := by
  rw [preAscLadderMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun n ↦ lintegral_map hf (measurable_walkPartialSum n)

end AscLadderDefs

/-! ### Partial-Sum Laws, Upward Drift, Finiteness of $\mathbf{E}[\tau_+]$, and Wald's Identity -/

section DriftFinitenessWald

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Under $\mathbf{P}_0 = \nu^{\otimes \mathbb{N}}$, $S_n$ has law $\nu^{*n}$. -/
theorem hasLaw_walkPartialSum (n : ℕ) :
    HasLaw (walkPartialSum n) (ν.convolutionPower n) (walkStepLaw ν) := by
  have hindep : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) (walkStepLaw ν) := by
    rw [walkStepLaw_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)
  have hlaw := hindep.hasLaw_finset_sum_convolutionPower (fun k ↦ hasLaw_eval_walkStepLaw ν k)
    (Finset.range n)
  rw [Finset.card_range] at hlaw
  rwa [show (∑ i ∈ Finset.range n, fun ω : ℕ → ℝ ↦ ω i) = walkPartialSum n from by
    ext ω; simp [walkPartialSum_def]] at hlaw

/-- Under a positive-mean integrable step law $\nu$, $S_n \to +\infty$ almost surely. -/
theorem ae_tendsto_walkPartialSum_atTop (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    ∀ᵐ ω ∂(walkStepLaw ν), Tendsto (fun n : ℕ ↦ walkPartialSum n ω) atTop atTop := by
  have h0_law := hasLaw_eval_walkStepLaw ν 0
  have hint0 : Integrable (fun ω : ℕ → ℝ ↦ ω 0) (walkStepLaw ν) := by
    have h := integrable_map_measure (μ := walkStepLaw ν) (f := fun ω : ℕ → ℝ ↦ ω 0) (g := id)
      (by rw [h0_law.map_eq]; exact hν_int.aestronglyMeasurable) h0_law.aemeasurable
    rw [h0_law.map_eq] at h; exact h.1 hν_int
  have hindep : Pairwise ((· ⟂ᵢ[walkStepLaw ν] ·) on fun n (ω : ℕ → ℝ) ↦ ω n) := by
    rw [walkStepLaw_def]
    exact fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).indepFun hij
  have hslln := ProbabilityTheory.strong_law_ae_real (fun n (ω : ℕ → ℝ) ↦ ω n) hint0 hindep
    (fun i ↦ by rw [walkStepLaw_def]; exact ν.identDistrib_eval_infinitePi i 0)
  rw [integral_eval_walkStepLaw ν 0] at hslln
  filter_upwards [hslln] with ω hω
  have hev := (by simpa only [walkPartialSum_def] using hω :
      Tendsto (fun n : ℕ ↦ walkPartialSum n ω / (n : ℝ)) atTop (𝓝 (∫ x, x ∂ν))).eventually
    (Ioi_mem_nhds (half_lt_self hν_pos))
  rw [tendsto_atTop]; intro M
  have hmul := tendsto_atTop.1 (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hν_pos)) M
  filter_upwards [hev, eventually_ge_atTop 1, hmul] with n hn hn1 hM
  exact hM.trans ((lt_div_iff₀ (Nat.cast_pos.2 hn1)).1 hn).le

/-- Under a positive-mean integrable step law $\nu$, $\tau_+ < \infty$ almost surely. -/
theorem ae_strictAscLadderEpoch_ne_top (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderEpoch ω ≠ ⊤ := by
  filter_upwards [ae_tendsto_walkPartialSum_atTop ν hν_int hν_pos] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hω) 1)
  exact strictAscLadderEpoch_ne_top_iff.2 ⟨max N 1, le_max_right N 1,
    lt_of_lt_of_le zero_lt_one (hN (max N 1) (le_max_left N 1))⟩

/-- If $\tau_+ < \infty$ a.s., then every iterated epoch $\sigma_k$ is a.s. finite. -/
theorem ae_strictAscLadderIter_ne_top
    (hτ : ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderEpoch ω ≠ ⊤) (k : ℕ) :
    ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderIter k ω ≠ ⊤ := by
  induction k with
  | zero => exact ae_of_all _ fun _ ↦ by simp
  | succ k ih =>
    rw [ae_iff]
    have hτ0 : walkStepLaw ν {ω | strictAscLadderEpoch ω = ⊤} = 0 := by simpa [ae_iff] using hτ
    have hmeas_top : MeasurableSet {ω : ℕ → ℝ | strictAscLadderEpoch ω = ⊤} := by
      convert (MeasurableSet.iUnion measurableSet_strictAscLadderEpoch_eq).compl using 1
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      exact ⟨fun h ⟨n, hn⟩ ↦ ENat.top_ne_natCast n (h ▸ hn),
        fun h ↦ by_contra fun hne ↦ h ⟨_, (ENat.natCast_toNat hne).symm⟩⟩
    have hsub : {ω : ℕ → ℝ | ¬ strictAscLadderIter (k + 1) ω ≠ ⊤} ⊆
        {ω : ℕ → ℝ | strictAscLadderIter k ω = ⊤} ∪
          ⋃ m : ℕ, ({ω : ℕ → ℝ | strictAscLadderIter k ω = (m : ℕ∞)} ∩
            walkShift m ⁻¹' {ω' : ℕ → ℝ | strictAscLadderEpoch ω' = ⊤}) := by
      intro ω hω; simp only [mem_ofPred_eq, not_not] at hω
      by_cases hk : strictAscLadderIter k ω = ⊤
      · exact Or.inl hk
      · refine Or.inr (mem_iUnion.2 ⟨(strictAscLadderIter k ω).toNat,
          (ENat.natCast_toNat hk).symm, ?_⟩)
        rw [strictAscLadderIter_succ, ite_eq_right hk, (ENat.natCast_toNat hk).symm] at hω
        exact by_contra fun hne ↦ (WithTop.add_ne_top.2 ⟨ENat.natCast_ne_top _, hne⟩) hω
    refine measure_mono_null hsub (measure_union_null (by simpa [ae_iff] using ih)
      (measure_iUnion_null fun m ↦ ?_))
    obtain ⟨B, hB, heq⟩ := exists_prefix_set_strictAscLadderIter_eq k m
    rw [heq, walkStepLaw_inter_shift ν m hB hmeas_top, hτ0, mul_zero]

private lemma preimage_walkPrefixRev_lt_strictAscLadderEpoch (n : ℕ) :
    walkPrefixRev n ⁻¹' {ω : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω} =
      {ω : ℕ → ℝ | ∀ k < n, walkPartialSum n ω ≤ walkPartialSum k ω} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, lt_strictAscLadderEpoch_iff, Finset.mem_Icc]
  refine ⟨fun h k hkn ↦ ?_, fun h m hm ↦ by
    rw [walkPartialSum_walkPrefixRev hm.2]; linarith [h (n - m) (by omega)]⟩
  have hle := h (n - k) ⟨by omega, by omega⟩
  rw [walkPartialSum_walkPrefixRev (by omega), show n - (n - k) = k by omega] at hle; linarith

private lemma preAscLadderMeasure_univ_mul_pos_event (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) : preAscLadderMeasure ν Set.univ *
      walkStepLaw ν {ω : ℕ → ℝ | ∀ j ≥ 1, 0 < walkPartialSum j ω} = 1 := by
  let A (n : ℕ) : Set (ℕ → ℝ) := {ω | ∀ k < n, walkPartialSum n ω ≤ walkPartialSum k ω}
  let B : Set (ℕ → ℝ) := {ω | ∀ j ≥ 1, 0 < walkPartialSum j ω}
  let E (n : ℕ) : Set (ℕ → ℝ) := A n ∩ walkShift n ⁻¹' B
  have hB_meas : MeasurableSet B := (show B = ⋂ j : ℕ, {ω | 0 < walkPartialSum (j + 1) ω} from by
      ext ω; simp only [B, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j ↦ h (j + 1) (Nat.succ_pos j), fun h j hj ↦ Nat.sub_add_cancel hj ▸ h (j - 1)⟩)
    ▸ MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (measurable_walkPartialSum _)
  have hA_pref (n : ℕ) : ∃ D : Set (Fin n → ℝ), MeasurableSet D ∧ A n = walkPrefix n ⁻¹' D := by
    refine ⟨⋂ k ∈ Finset.range n,
        {u : Fin n → ℝ | prefixPartialSum n n u ≤ prefixPartialSum n k u},
      Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_le (measurable_prefixPartialSum n n) (measurable_prefixPartialSum n k), ?_⟩
    ext ω; simp only [A, mem_ofPred_eq, mem_preimage, mem_iInter, Finset.mem_range]
    exact forall₂_congr fun k hk ↦ by
      rw [prefixPartialSum_walkPrefix le_rfl, prefixPartialSum_walkPrefix hk.le]
  have hE_meas (n : ℕ) : MeasurableSet (E n) := by
    obtain ⟨D, hD, heq⟩ := hA_pref n
    exact (heq ▸ measurable_walkPrefix n hD).inter (measurable_walkShift n hB_meas)
  have hE_disj : Pairwise (Disjoint on E) := fun n₁ n₂ hne ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadd := walkPartialSum_add n₁ (n₂ - n₁) ω
      rw [Nat.add_sub_of_le hlt.le] at hadd; linarith [h2.1 n₁ hlt, h1.2 (n₂ - n₁) (by omega)]
    · have hadd := walkPartialSum_add n₂ (n₁ - n₂) ω
      rw [Nat.add_sub_of_le hgt.le] at hadd; linarith [h1.1 n₂ hgt, h2.2 (n₁ - n₂) (by omega)]
  have hE_ae : ∀ᵐ ω ∂(walkStepLaw ν), ω ∈ ⋃ n : ℕ, E n := by
    filter_upwards [ae_tendsto_walkPartialSum_atTop ν hν_int hν_pos] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hω) 1)
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.range (N + 1))
      (fun k ↦ walkPartialSum k ω) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    have hk₀_le0 : walkPartialSum k₀ ω ≤ 0 := by
      simpa using hk₀_min 0 (Finset.mem_range.2 (Nat.succ_pos N))
    have hk₀_global (k : ℕ) : walkPartialSum k₀ ω ≤ walkPartialSum k ω :=
      if hk : k < N + 1 then hk₀_min k (Finset.mem_range.2 hk)
      else hk₀_le0.trans (zero_le_one.trans (hN k (by omega)))
    let M := (Finset.range (N + 1)).filter fun n ↦ walkPartialSum n ω = walkPartialSum k₀ ω
    have hM_ne : M.Nonempty := ⟨k₀, Finset.mem_filter.2 ⟨hk₀_mem, rfl⟩⟩
    set n₀ := M.max' hM_ne
    have hn₀_eq : walkPartialSum n₀ ω = walkPartialSum k₀ ω :=
      (Finset.mem_filter.1 (Finset.max'_mem M hM_ne)).2
    refine mem_iUnion.2 ⟨n₀, fun k _ ↦ hn₀_eq ▸ hk₀_global k, fun j hj ↦ ?_⟩
    have hadd := walkPartialSum_add n₀ j ω
    have hgt : walkPartialSum n₀ ω < walkPartialSum (n₀ + j) ω := by
      by_cases hleN : n₀ + j < N + 1
      · refine lt_of_le_of_ne (hn₀_eq ▸ hk₀_global (n₀ + j)) fun heq ↦ ?_
        have := Finset.le_max' M (n₀ + j)
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 hleN, heq.symm.trans hn₀_eq⟩); omega
      · exact (hn₀_eq ▸ hk₀_le0).trans_lt (lt_of_lt_of_le zero_lt_one (hN (n₀ + j) (by omega)))
    linarith
  have hE_union : walkStepLaw ν (⋃ n : ℕ, E n) = 1 := by
    have hcompl : walkStepLaw ν (⋃ n : ℕ, E n)ᶜ = 0 := by rwa [ae_iff] at hE_ae
    have hsum := measure_add_measure_compl (μ := walkStepLaw ν) (MeasurableSet.iUnion hE_meas)
    rwa [hcompl, add_zero, measure_univ] at hsum
  have hE_eq (n : ℕ) : walkStepLaw ν (E n) =
      walkStepLaw ν {ω | (n : ℕ∞) < strictAscLadderEpoch ω} * walkStepLaw ν B := by
    obtain ⟨D, hD, heq⟩ := hA_pref n
    have hrev : walkStepLaw ν (A n) = walkStepLaw ν {ω | (n : ℕ∞) < strictAscLadderEpoch ω} := by
      rw [← (measurePreserving_walkPrefixRev ν n).measure_preimage
        (measurableSet_lt_strictAscLadderEpoch n).nullMeasurableSet,
        preimage_walkPrefixRev_lt_strictAscLadderEpoch]
    rw [show E n = walkPrefix n ⁻¹' D ∩ walkShift n ⁻¹' B from by simp only [E, heq],
      walkStepLaw_inter_shift ν n hD hB_meas, ← heq, hrev]
  rw [preAscLadderMeasure_univ, ← ENNReal.tsum_mul_right,
    tsum_congr fun n ↦ (hE_eq n).symm, ← measure_iUnion hE_disj hE_meas, hE_union]

/-- Under positive-mean integrable $\nu$, $\mathbf{P}_0(\forall j \ge 1,\, S_j > 0) > 0$. -/
theorem pos_walkStepLaw_forall_pos_walkPartialSum (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) :
    0 < walkStepLaw ν {ω : ℕ → ℝ | ∀ j ≥ 1, 0 < walkPartialSum j ω} :=
  pos_iff_ne_zero.2 fun h0 ↦ by
    have h := preAscLadderMeasure_univ_mul_pos_event ν hν_int hν_pos
    rw [h0, mul_zero] at h; exact zero_ne_one h

/-- Under a positive-mean integrable step law $\nu$, $V_-(\mathbb{R}) < \infty$. -/
theorem preAscLadderMeasure_univ_ne_top (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    preAscLadderMeasure ν Set.univ ≠ ∞ := fun htop ↦ by
  have h := preAscLadderMeasure_univ_mul_pos_event ν hν_int hν_pos
  rw [htop, ENNReal.top_mul (pos_walkStepLaw_forall_pos_walkPartialSum ν hν_int hν_pos).ne'] at h
  exact ENNReal.top_ne_one h

/-- Under a positive-mean integrable step law $\nu$, $V_-$ is a finite measure. -/
theorem isFiniteMeasure_preAscLadderMeasure (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    IsFiniteMeasure (preAscLadderMeasure ν) :=
  ⟨(preAscLadderMeasure_univ_ne_top ν hν_int hν_pos).lt_top⟩

/-- For any probability measure $\nu$, $1 \le V_-(\mathbb{R})$. -/
theorem one_le_preAscLadderMeasure_univ : 1 ≤ preAscLadderMeasure ν Set.univ := by
  rw [preAscLadderMeasure_univ]
  have h0 : walkStepLaw ν {ω | ((0 : ℕ) : ℕ∞) < strictAscLadderEpoch ω} = 1 := by
    rw [show {ω | ((0 : ℕ) : ℕ∞) < strictAscLadderEpoch ω} = Set.univ from by
      ext ω; simp [zero_lt_strictAscLadderEpoch], measure_univ]
  exact h0 ▸ le_tsum (f := fun n : ℕ ↦ walkStepLaw ν {ω | (n : ℕ∞) < strictAscLadderEpoch ω}) 0

/-- Under a positive-mean integrable step law $\nu$, $0 < (V_-(\mathbb{R}))_{\mathbb{R}}$. -/
theorem preAscLadderMeasure_univ_pos (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    0 < (preAscLadderMeasure ν Set.univ).toReal := by
  have h1 : (1 : ℝ) ≤ (preAscLadderMeasure ν Set.univ).toReal := by
    simpa using ENNReal.toReal_mono (preAscLadderMeasure_univ_ne_top ν hν_int hν_pos)
      (one_le_preAscLadderMeasure_univ ν)
  linarith

private lemma lintegral_enorm_indicator_lt_strictAscLadderEpoch (n : ℕ) :
    ∫⁻ ω, ‖({ω' : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω'}).indicator
        (fun ω' ↦ ω' n) ω‖ₑ ∂(walkStepLaw ν) =
      walkStepLaw ν {ω' | (n : ℕ∞) < strictAscLadderEpoch ω'} * ∫⁻ x, ‖x‖ₑ ∂ν := by
  obtain ⟨B, hB, heq⟩ := exists_prefix_set_lt_strictAscLadderEpoch n
  have h0 : ∫⁻ ω', ‖ω' 0‖ₑ ∂(walkStepLaw ν) = ∫⁻ x, ‖x‖ₑ ∂ν := by
    have h := lintegral_map (μ := walkStepLaw ν) (f := fun x : ℝ ↦ ‖x‖ₑ)
      measurable_id.eNorm (measurable_pi_apply 0)
    rw [(hasLaw_eval_walkStepLaw ν 0).map_eq] at h; exact h.symm
  rw [lintegral_congr (g := ({ω' : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω'}).indicator
        fun ω' ↦ ‖ω' n‖ₑ) fun ω ↦ by by_cases h : (n : ℕ∞) < strictAscLadderEpoch ω <;> simp [h],
    lintegral_indicator (measurableSet_lt_strictAscLadderEpoch n), heq,
    setLIntegral_congr_fun (measurable_walkPrefix n hB) (g := fun ω ↦ ‖(walkShift n ω) 0‖ₑ)
      fun _ _ ↦ by simp [walkShift],
    lintegral_set_prefix_shift ν n hB (H := fun _ ω' ↦ ‖ω' 0‖ₑ)
      ((measurable_pi_apply 0).eNorm.comp measurable_snd)]
  simp_rw [h0]; rw [setLIntegral_const, mul_comm]

private lemma tsum_lintegral_enorm_indicator_ne_top (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) :
    ∑' n : ℕ, ∫⁻ ω, ‖({ω' : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω'}).indicator
        (fun ω' ↦ ω' n) ω‖ₑ ∂(walkStepLaw ν) ≠ ∞ := by
  simp_rw [lintegral_enorm_indicator_lt_strictAscLadderEpoch]
  rw [ENNReal.tsum_mul_right, ← preAscLadderMeasure_univ]
  exact ENNReal.mul_ne_top (preAscLadderMeasure_univ_ne_top ν hν_int hν_pos) hν_int.2.ne

private lemma coe_ascLadderHeight_eq_sum {ω : ℕ → ℝ} (hω : strictAscLadderEpoch ω ≠ ⊤) :
    (ascLadderHeight ω : ℝ) = ∑ n ∈ Finset.range (strictAscLadderEpoch ω).toNat,
      ({ω' : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω'}).indicator (fun ω' ↦ ω' n) ω := by
  rw [coe_ascLadderHeight_of_ne_top hω, walkPartialSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt : (n : ℕ∞) < strictAscLadderEpoch ω := by
    rw [(ENat.natCast_toNat hω).symm, Nat.cast_lt]; exact Finset.mem_range.1 hn
  simp [hlt]

/-- Under positive-mean integrable $\nu$, $H_+$ has finite first moment under $\mu_+$. -/
theorem integrable_coe_ascLadderHeightLaw (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (ascLadderHeightLaw ν) := by
  rw [ascLadderHeightLaw_def, integrable_map_measure (by fun_prop)
    measurable_ascLadderHeight.aemeasurable]
  refine ⟨(NNReal.continuous_coe.measurable.comp measurable_ascLadderHeight).aestronglyMeasurable,
    ?_⟩
  let f (n : ℕ) : (ℕ → ℝ) → ℝ :=
    ({ω : ℕ → ℝ | (n : ℕ∞) < strictAscLadderEpoch ω}).indicator fun ω ↦ ω n
  have hae : ∀ᵐ ω ∂(walkStepLaw ν), ‖(ascLadderHeight ω : ℝ)‖ₑ ≤ ∑' n : ℕ, ‖f n ω‖ₑ := by
    filter_upwards [ae_strictAscLadderEpoch_ne_top ν hν_int hν_pos] with ω hω
    rw [coe_ascLadderHeight_eq_sum hω]; exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
  exact lt_of_le_of_lt ((lintegral_mono_ae hae).trans_eq (lintegral_tsum fun n ↦
      ((measurable_pi_apply n).indicator
        (measurableSet_lt_strictAscLadderEpoch n)).eNorm.aemeasurable))
    (tsum_lintegral_enorm_indicator_ne_top ν hν_int hν_pos).lt_top

/-- **Wald's identity**:
$\int x\,\mathrm{d}\mu_+ = (V_-(\mathbb{R}))_{\mathbb{R}} \int x\,\mathrm{d}\nu$. -/
theorem integral_coe_ascLadderHeightLaw (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    ∫ x, (x : ℝ) ∂(ascLadderHeightLaw ν) =
      (preAscLadderMeasure ν Set.univ).toReal * ∫ x, x ∂ν := by
  rw [ascLadderHeightLaw_def, integral_map measurable_ascLadderHeight.aemeasurable (by fun_prop)]
  let A (n : ℕ) : Set (ℕ → ℝ) := {ω | (n : ℕ∞) < strictAscLadderEpoch ω}
  let f (n : ℕ) : (ℕ → ℝ) → ℝ := (A n).indicator fun ω ↦ ω n
  have hae : (fun ω ↦ (ascLadderHeight ω : ℝ)) =ᵐ[walkStepLaw ν] fun ω ↦ ∑' n : ℕ, f n ω := by
    filter_upwards [ae_strictAscLadderEpoch_ne_top ν hν_int hν_pos] with ω hω
    rw [coe_ascLadderHeight_eq_sum hω,
      tsum_eq_sum (s := Finset.range (strictAscLadderEpoch ω).toNat)]
    intro n hn
    have hnot : ¬ (n : ℕ∞) < strictAscLadderEpoch ω := by
      rw [(ENat.natCast_toNat hω).symm, Nat.cast_lt]; exact Finset.mem_range.not.1 hn
    simp [f, A, hnot]
  have hterm (n : ℕ) : ∫ ω, f n ω ∂(walkStepLaw ν) = (walkStepLaw ν).real (A n) * ∫ x, x ∂ν := by
    obtain ⟨B, hB, heq⟩ := exists_prefix_set_lt_strictAscLadderEpoch n
    have hmul : f n = fun ω ↦ (A n).indicator (1 : (ℕ → ℝ) → ℝ) ω * ω n := by
      ext ω; by_cases h : ω ∈ A n <;> simp [f, h]
    have hind : IndepFun ((A n).indicator (1 : (ℕ → ℝ) → ℝ)) (fun ω ↦ ω n) (walkStepLaw ν) := by
      have hcomp1 : (A n).indicator (1 : (ℕ → ℝ) → ℝ) =
          (B.indicator (1 : (Fin n → ℝ) → ℝ)) ∘ walkPrefix n := by
        ext ω; have hmem : ω ∈ A n ↔ walkPrefix n ω ∈ B := by
          simpa only [mem_preimage] using Set.ext_iff.1 heq ω
        by_cases h : walkPrefix n ω ∈ B <;> simp [h, hmem]
      rw [hcomp1, show (fun ω : ℕ → ℝ ↦ ω n) = (fun ω' : ℕ → ℝ ↦ ω' 0) ∘ walkShift n from by
        ext ω; simp [walkShift]]
      exact (indepFun_walkPrefix_walkShift ν n).comp (measurable_const.indicator hB)
        (measurable_pi_apply 0)
    rw [hmul, IndepFun.integral_fun_mul_eq_mul_integral hind
      (measurable_const.indicator (measurableSet_lt_strictAscLadderEpoch n)).aestronglyMeasurable
      (measurable_pi_apply n).aestronglyMeasurable,
      integral_indicator_one (measurableSet_lt_strictAscLadderEpoch n), integral_eval_walkStepLaw]
  rw [integral_congr_ae hae, integral_tsum (fun n ↦
    ((measurable_pi_apply n).indicator
      (measurableSet_lt_strictAscLadderEpoch n)).aestronglyMeasurable)
    (tsum_lintegral_enorm_indicator_ne_top ν hν_int hν_pos), tsum_congr hterm, tsum_mul_right,
    preAscLadderMeasure_univ]
  simp only [measureReal_def, A]; rw [← ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]

/-- Extended-real Wald identity:
$\int x\,\mathrm{d}\mu_+ = V_-(\mathbb{R}) \cdot \mathrm{ofReal}(\int x\,\mathrm{d}\nu)$. -/
theorem lintegral_coe_ascLadderHeightLaw (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    ∫⁻ x, (x : ℝ≥0∞) ∂(ascLadderHeightLaw ν) =
      preAscLadderMeasure ν Set.univ * ENNReal.ofReal (∫ x, x ∂ν) := by
  have hlint : ∫⁻ x, (x : ℝ≥0∞) ∂(ascLadderHeightLaw ν) =
      ENNReal.ofReal (∫ x, (x : ℝ) ∂(ascLadderHeightLaw ν)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_coe_ascLadderHeightLaw ν hν_int hν_pos)
      (ae_of_all _ fun x ↦ x.coe_nonneg)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm
  rw [hlint, integral_coe_ascLadderHeightLaw ν hν_int hν_pos,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (preAscLadderMeasure_univ_ne_top ν hν_int hν_pos)]

end DriftFinitenessWald

/-! ### Spread-Out Property of the Ascending Ladder Height Law -/

section SpreadOutLadder

/-- First-step domination $\nu|_{(0, \infty)} \le \iota_\# \mu_+$. -/
theorem restrict_Ioi_zero_le_map_coe_ascLadderHeightLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ν.restrict (Set.Ioi 0) ≤ (ascLadderHeightLaw ν).map ((↑) : ℝ≥0 → ℝ) := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [ascLadderHeightLaw_def,
    Measure.map_map NNReal.continuous_coe.measurable measurable_ascLadderHeight,
    Measure.map_apply (NNReal.continuous_coe.measurable.comp measurable_ascLadderHeight) hs,
    Measure.restrict_apply hs]
  have h0 := Measure.map_apply (μ := walkStepLaw ν) (measurable_pi_apply 0)
    (hs.inter (measurableSet_Ioi (a := (0 : ℝ))))
  rw [(hasLaw_eval_walkStepLaw ν 0).map_eq] at h0; rw [h0]
  refine measure_mono fun ω ⟨hmem, hpos⟩ ↦ ?_
  have htau : strictAscLadderEpoch ω = (1 : ℕ∞) := by
    rw [← Nat.cast_one, strictAscLadderEpoch_eq_natCast_iff]
    exact ⟨le_rfl, by simp, by simpa [walkPartialSum_one] using hpos⟩
  have hH : (ascLadderHeight ω : ℝ) = ω 0 := by
    rw [ascLadderHeight_def, htau, ENat.toNat_one, walkPartialSum_one,
      Real.coe_toNNReal _ (le_of_lt hpos)]
  simpa [hH] using hmem

/-- If $\nu \ll \lambda$ is a probability measure with $\nu((0, \infty)) > 0$, then
$\iota_\# \mu_+$ is spread-out on $\mathbb{R}$. -/
theorem isSpreadOut_map_coe_ascLadderHeightLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_ac : ν ≪ volume) (hpos : 0 < ν (Set.Ioi 0)) :
    ((ascLadderHeightLaw ν).map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut := by
  refine (Measure.isSpreadOut_of_not_mutuallySingular_volume ?_).mono
    (restrict_Ioi_zero_le_map_coe_ascLadderHeightLaw ν)
  rintro ⟨t, ht, hνt, hvt⟩
  have hrest_tc : (ν.restrict (Set.Ioi 0)) tᶜ = 0 := by
    rw [Measure.restrict_apply ht.compl]; exact measure_mono_null Set.inter_subset_left (hν_ac hvt)
  have huniv := measure_add_measure_compl (μ := ν.restrict (Set.Ioi 0)) ht
  rw [hνt, hrest_tc, add_zero, Measure.restrict_apply_univ] at huniv; exact hpos.ne huniv

end SpreadOutLadder

/-! ### Feller–Spitzer Ascending Ladder Decomposition of the Two-Sided Renewal Measure -/

section LadderDecomposition

private lemma lintegral_strictAscLadderIter_eq_convolutionPower (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hτ : ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderEpoch ω ≠ ⊤) (k : ℕ)
    {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∑' m : ℕ, ∫⁻ ω in {ω | strictAscLadderIter k ω = (m : ℕ∞)},
        h (walkPartialSum m ω).toNNReal ∂(walkStepLaw ν) =
      ∫⁻ x, h x ∂((ascLadderHeightLaw ν).convolutionPower k) := by
  induction k generalizing h with
  | zero =>
    rw [Measure.convolutionPower_zero, lintegral_dirac' _ hh, tsum_eq_single 0]
    · rw [show {ω : ℕ → ℝ | strictAscLadderIter 0 ω = ((0 : ℕ) : ℕ∞)} = Set.univ from by
        ext ω; simp, Measure.restrict_univ]; simp [walkPartialSum_zero]
    · intro m hm
      have hne : (0 : ℕ∞) ≠ (m : ℕ∞) := by exact_mod_cast hm.symm
      rw [show {ω : ℕ → ℝ | strictAscLadderIter 0 ω = (m : ℕ∞)} = ∅ from by ext ω; simp [hne]]
      simp
  | succ k ih =>
    let P := walkStepLaw ν
    let S (j m : ℕ) : Set (ℕ → ℝ) := {ω | strictAscLadderIter j ω = (m : ℕ∞)}
    have hpt : ∀ᵐ ω ∂P,
        (∑' m : ℕ, (S (k + 1) m).indicator (fun ω ↦ h (walkPartialSum m ω).toNNReal) ω) =
          ∑' r : ℕ, (S k r).indicator
            (fun ω ↦ h ((walkPartialSum r ω).toNNReal + ascLadderHeight (walkShift r ω))) ω := by
      filter_upwards [ae_strictAscLadderIter_ne_top ν hτ k,
        ae_strictAscLadderIter_ne_top ν hτ (k + 1)] with ω hk hk1
      set r := (strictAscLadderIter k ω).toNat
      have hr : strictAscLadderIter k ω = (r : ℕ∞) := (ENat.natCast_toNat hk).symm
      set m := (strictAscLadderIter (k + 1) ω).toNat
      have hm : strictAscLadderIter (k + 1) ω = (m : ℕ∞) := (ENat.natCast_toNat hk1).symm
      rw [tsum_eq_single m, tsum_eq_single r]
      · simp only [S, mem_ofPred_eq, hm, hr, indicator_of_mem]
        obtain ⟨r', hrm, hr', hd⟩ := strictAscLadderIter_succ_eq_natCast_iff.1 hm
        have hrr' : r = r' := Nat.cast_injective (hr.symm.trans hr'); subst hrr'
        rw [ascLadderHeight_def, hd, ENat.toNat_natCast,
          ← Real.toNNReal_add (walkPartialSum_nonneg_of_strictAscLadderIter_eq hr)
            (strictAscLadderEpoch_eq_natCast_iff.1 hd).2.2.le,
          ← walkPartialSum_add, Nat.add_sub_of_le hrm.le]
      · intro r' hr'; exact indicator_of_notMem (by simp [S, hr, Ne.symm hr']) _
      · intro m' hm'; exact indicator_of_notMem (by simp [S, hm, Ne.symm hm']) _
    have hstep (r : ℕ) :
        ∫⁻ ω in S k r, h ((walkPartialSum r ω).toNNReal + ascLadderHeight (walkShift r ω)) ∂P =
          ∫⁻ ω in S k r,
            (∫⁻ y, h ((walkPartialSum r ω).toNNReal + y) ∂(ascLadderHeightLaw ν)) ∂P := by
      obtain ⟨B, hB, heq⟩ := exists_prefix_set_strictAscLadderIter_eq k r
      rw [show S k r = walkPrefix r ⁻¹' B from heq,
        setLIntegral_congr_fun (measurable_walkPrefix r hB)
          (g := fun ω ↦ h ((prefixPartialSum r r (walkPrefix r ω)).toNNReal +
            ascLadderHeight (walkShift r ω)))
          fun _ _ ↦ by dsimp only; rw [prefixPartialSum_walkPrefix le_rfl],
        lintegral_set_prefix_shift ν r hB
          (H := fun u ω' ↦ h ((prefixPartialSum r r u).toNNReal + ascLadderHeight ω'))
          (hh.comp (((measurable_prefixPartialSum r r).comp measurable_fst).real_toNNReal.add
            (measurable_ascLadderHeight.comp measurable_snd)))]
      refine setLIntegral_congr_fun (measurable_walkPrefix r hB) fun ω _ ↦ ?_
      rw [prefixPartialSum_walkPrefix le_rfl, ascLadderHeightLaw_def,
        lintegral_map (f := fun y : ℝ≥0 ↦ h ((walkPartialSum r ω).toNNReal + y))
          (hh.comp (measurable_const.add measurable_id)) measurable_ascLadderHeight]
    rw [← tsum_congr fun m ↦ lintegral_indicator (measurableSet_strictAscLadderIter_eq (k + 1) m)
        (fun ω ↦ h (walkPartialSum m ω).toNNReal),
      ← lintegral_tsum (f := fun m ω ↦ (S (k + 1) m).indicator
        (fun ω ↦ h (walkPartialSum m ω).toNNReal) ω) fun m ↦
        ((hh.comp (measurable_walkPartialSum m).real_toNNReal).indicator
          (measurableSet_strictAscLadderIter_eq (k + 1) m)).aemeasurable,
      lintegral_congr_ae hpt,
      lintegral_tsum (f := fun r ω ↦ (S k r).indicator
        (fun ω ↦ h ((walkPartialSum r ω).toNNReal + ascLadderHeight (walkShift r ω))) ω) fun r ↦
        ((hh.comp ((measurable_walkPartialSum r).real_toNNReal.add
          (measurable_ascLadderHeight.comp (measurable_walkShift r)))).indicator
          (measurableSet_strictAscLadderIter_eq k r)).aemeasurable,
      tsum_congr fun r ↦ lintegral_indicator (measurableSet_strictAscLadderIter_eq k r) _,
      tsum_congr hstep,
      ih (h := fun x ↦ ∫⁻ y, h (x + y) ∂ascLadderHeightLaw ν)
        (hh.comp measurable_add).lintegral_prod_right',
      Measure.convolutionPower_succ, Measure.lintegral_conv hh]

private lemma tsum_walkPartialSum_eq_ladder_partition {ω : ℕ → ℝ}
    (hω : ∀ k : ℕ, strictAscLadderIter k ω ≠ ⊤) (f : ℝ → ℝ≥0∞) :
    ∑' n : ℕ, f (walkPartialSum n ω) =
      ∑' k : ℕ, ∑' m : ℕ, if strictAscLadderIter k ω = (m : ℕ∞) then
        ∑' j : ℕ, if (j : ℕ∞) < strictAscLadderEpoch (walkShift m ω) then
          f (walkPartialSum (m + j) ω) else 0 else 0 := by
  let seq (k : ℕ) : ℕ := (strictAscLadderIter k ω).toNat
  have hseq_eq (k : ℕ) : strictAscLadderIter k ω = (seq k : ℕ∞) := (ENat.natCast_toNat (hω k)).symm
  have hseq_succ (k : ℕ) :
      seq (k + 1) = seq k + (strictAscLadderEpoch (walkShift (seq k) ω)).toNat ∧
        strictAscLadderEpoch (walkShift (seq k) ω) ≠ ⊤ := by
    have h1 := hseq_eq (k + 1)
    rw [strictAscLadderIter_succ, ite_eq_right (hω k), hseq_eq k, ENat.toNat_natCast] at h1
    have h1' : (seq k : ℕ∞) + strictAscLadderEpoch (walkShift (seq k) ω) = (seq (k + 1) : ℕ∞) := h1
    have hne : strictAscLadderEpoch (walkShift (seq k) ω) ≠ ⊤ := fun ht ↦
      ENat.top_ne_natCast _ (by rwa [ht, add_top] at h1')
    exact ⟨(Nat.cast_injective (by
      rwa [← ENat.natCast_toNat hne, ← Nat.cast_add] at h1')).symm, hne⟩
  have hseq_strictMono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨hadd, hne⟩ := hseq_succ k
    have hd1 := (strictAscLadderEpoch_eq_natCast_iff.1 (ENat.natCast_toNat hne).symm).1; omega
  have hterm_k (k : ℕ) :
      (∑' m : ℕ, if strictAscLadderIter k ω = (m : ℕ∞) then
          ∑' j : ℕ, if (j : ℕ∞) < strictAscLadderEpoch (walkShift m ω) then
            f (walkPartialSum (m + j) ω) else 0 else 0) =
        ∑' n : ℕ, if seq k ≤ n ∧ n < seq (k + 1) then f (walkPartialSum n ω) else 0 := by
    rw [tsum_eq_single (seq k)]
    · rw [ite_eq_left (hseq_eq k)]
      obtain ⟨hadd, hne⟩ := hseq_succ k
      set d := (strictAscLadderEpoch (walkShift (seq k) ω)).toNat
      have hd_eq : strictAscLadderEpoch (walkShift (seq k) ω) = (d : ℕ∞) :=
        (ENat.natCast_toNat hne).symm
      rw [tsum_eq_sum (s := Finset.range d), tsum_eq_sum (s := Finset.Ico (seq k) (seq (k + 1)))]
      · rw [hadd, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjd := Finset.mem_range.1 hj
        rw [ite_eq_left (by rw [hd_eq, Nat.cast_lt]; exact hjd),
          ite_eq_left ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hjd _⟩]
      · intro n hn; exact ite_eq_right (by simpa [Finset.mem_Ico] using hn)
      · intro j hj; exact ite_eq_right (by rw [hd_eq, Nat.cast_lt]; exact Finset.mem_range.not.1 hj)
    · intro m hm; exact ite_eq_right (by rw [hseq_eq k, Nat.cast_inj]; exact Ne.symm hm)
  simp_rw [hterm_k]; rw [tsum_comm]; refine tsum_congr fun n ↦ ?_
  have hex : ∃ j : ℕ, n < seq j :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hseq_strictMono.id_le (n + 1))⟩
  classical
  set j₀ := Nat.find hex
  have hj₀_gt : n < seq j₀ := Nat.find_spec hex
  have hj₀_pos : 1 ≤ j₀ := by
    by_contra! h0; have : j₀ = 0 := by omega
    rw [this, show seq 0 = 0 by simp [seq]] at hj₀_gt; omega
  have hk₀_mem : seq (j₀ - 1) ≤ n ∧ n < seq (j₀ - 1 + 1) :=
    ⟨le_of_not_gt (Nat.find_min hex (by omega)), by rwa [Nat.sub_add_cancel hj₀_pos]⟩
  rw [tsum_eq_single (j₀ - 1)]
  · exact (ite_eq_left hk₀_mem).symm
  · intro k hk; refine ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : seq (k + 1) ≤ seq (j₀ - 1) := hseq_strictMono.monotone (by omega); omega
    · have : seq (j₀ - 1 + 1) ≤ seq k := hseq_strictMono.monotone (by omega); omega

/-- **Feller–Spitzer ascending ladder decomposition (Lebesgue integral form)**:
$\int f\,\mathrm{d}U = \int (\int f(x + y)\,\mathrm{d}U_+(x))\,\mathrm{d}V_-(y)$ whenever
$\tau_+ < \infty$ almost surely. -/
theorem lintegral_renewalMeasure_eq_ladder (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hτ : ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderEpoch ω ≠ ⊤) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂ν.renewalMeasure =
      ∫⁻ y, (∫⁻ x, f ((x : ℝ) + y) ∂(ascLadderHeightLaw ν).renewalMeasure)
        ∂(preAscLadderMeasure ν) := by
  let P := walkStepLaw ν
  let Φ (x : ℝ≥0) : ℝ≥0∞ := ∫⁻ y, f ((x : ℝ) + y) ∂(preAscLadderMeasure ν)
  have hΦ_meas : Measurable Φ :=
    (hf.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).add
      measurable_snd)).lintegral_prod_right'
  let term (k m : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
    if strictAscLadderIter k ω = (m : ℕ∞) then
      ∑' j : ℕ, if (j : ℕ∞) < strictAscLadderEpoch (walkShift m ω) then
        f (walkPartialSum (m + j) ω) else 0 else 0
  have hmeas_inner (k m : ℕ) : Measurable (term k m) :=
    Measurable.ite (measurableSet_strictAscLadderIter_eq k m)
      (Measurable.tsum fun j ↦
        Measurable.ite (measurable_walkShift m (measurableSet_lt_strictAscLadderEpoch j))
          (hf.comp (measurable_walkPartialSum (m + j))) measurable_const) measurable_const
  have hstep_km (k m : ℕ) : ∫⁻ ω, term k m ω ∂P =
      ∫⁻ ω in {ω | strictAscLadderIter k ω = (m : ℕ∞)}, Φ (walkPartialSum m ω).toNNReal ∂P := by
    obtain ⟨B, hB, heq⟩ := exists_prefix_set_strictAscLadderIter_eq k m
    have hind (ω : ℕ → ℝ) : term k m ω =
        ({ω : ℕ → ℝ | strictAscLadderIter k ω = (m : ℕ∞)}).indicator (fun ω ↦
          ∑' j : ℕ, if (j : ℕ∞) < strictAscLadderEpoch (walkShift m ω) then
            f (prefixPartialSum m m (walkPrefix m ω) + walkPartialSum j (walkShift m ω))
          else 0) ω := by
      by_cases h : strictAscLadderIter k ω = (m : ℕ∞)
      · simp only [term, h, ↓reduceIte, mem_ofPred_eq, indicator_of_mem,
          prefixPartialSum_walkPrefix le_rfl]
        exact tsum_congr fun j ↦ by rw [walkPartialSum_add]
      · simp [term, h]
    have hH_meas : Measurable (Function.uncurry fun (u : Fin m → ℝ) (ω' : ℕ → ℝ) ↦
        ∑' j : ℕ, if (j : ℕ∞) < strictAscLadderEpoch ω' then
          f (prefixPartialSum m m u + walkPartialSum j ω') else 0) :=
      Measurable.tsum fun j ↦
        Measurable.ite (measurable_snd (measurableSet_lt_strictAscLadderEpoch j))
          (hf.comp (((measurable_prefixPartialSum m m).comp measurable_fst).add
            ((measurable_walkPartialSum j).comp measurable_snd))) measurable_const
    rw [lintegral_congr hind, lintegral_indicator (measurableSet_strictAscLadderIter_eq k m),
      heq, lintegral_set_prefix_shift ν m hB hH_meas]
    refine setLIntegral_congr_fun (measurable_walkPrefix m hB) fun ω hω ↦ ?_
    have hm_eq : strictAscLadderIter k ω = (m : ℕ∞) := by
      simpa only [mem_ofPred_eq] using (Set.ext_iff.1 heq ω).2 hω
    rw [prefixPartialSum_walkPrefix le_rfl]
    simp only [Φ, Real.coe_toNNReal _ (walkPartialSum_nonneg_of_strictAscLadderIter_eq hm_eq)]
    rw [lintegral_preAscLadderMeasure ν (f := fun y : ℝ ↦ f (walkPartialSum m ω + y))
      (hf.comp (measurable_const.add measurable_id)),
      lintegral_tsum (f := fun (j : ℕ) (ω' : ℕ → ℝ) ↦ if (j : ℕ∞) < strictAscLadderEpoch ω' then
          f (walkPartialSum m ω + walkPartialSum j ω') else 0)
        fun j ↦ (Measurable.ite (measurableSet_lt_strictAscLadderEpoch j)
          (hf.comp (measurable_const.add (measurable_walkPartialSum j)))
          measurable_const).aemeasurable]
    exact tsum_congr fun j ↦ by
      rw [← lintegral_indicator (measurableSet_lt_strictAscLadderEpoch j)]
      exact lintegral_congr fun ω' ↦ by
        by_cases hj : (j : ℕ∞) < strictAscLadderEpoch ω' <;> simp [hj]
  rw [Measure.renewalMeasure_def, lintegral_sum_measure,
    tsum_congr fun n ↦ by
      rw [← (hasLaw_walkPartialSum ν n).map_eq, lintegral_map hf (measurable_walkPartialSum n)],
    ← lintegral_tsum (f := fun n ω ↦ f (walkPartialSum n ω))
      fun n ↦ (hf.comp (measurable_walkPartialSum n)).aemeasurable,
    lintegral_congr_ae ((ae_all_iff.2 fun k ↦ ae_strictAscLadderIter_ne_top ν hτ k).mono
      fun ω hω ↦ tsum_walkPartialSum_eq_ladder_partition hω f),
    lintegral_tsum (f := fun k ω ↦ ∑' m : ℕ, term k m ω)
      fun k ↦ (Measurable.tsum (hmeas_inner k)).aemeasurable,
    tsum_congr fun k ↦ lintegral_tsum (f := term k) fun m ↦ (hmeas_inner k m).aemeasurable,
    tsum_congr fun k ↦ tsum_congr fun m ↦ hstep_km k m,
    tsum_congr fun k ↦ lintegral_strictAscLadderIter_eq_convolutionPower ν hτ k hΦ_meas,
    ← lintegral_sum_measure, ← Measure.renewalMeasure_def]
  exact lintegral_lintegral_swap
    (hf.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).add
      measurable_snd)).aemeasurable

/-- **Feller–Spitzer ascending ladder decomposition (measure convolution form)**:
$U = (\iota_\# U_+) * V_-$ whenever $\tau_+ < \infty$ almost surely. -/
theorem renewalMeasure_eq_conv_preAscLadderMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hτ : ∀ᵐ ω ∂(walkStepLaw ν), strictAscLadderEpoch ω ≠ ⊤) :
    ν.renewalMeasure =
      ((ascLadderHeightLaw ν).renewalMeasure.map ((↑) : ℝ≥0 → ℝ)) ∗ preAscLadderMeasure ν := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_renewalMeasure_eq_ladder ν hτ hf, Measure.lintegral_conv hf,
    lintegral_map (f := fun x : ℝ ↦ ∫⁻ y, f (x + y) ∂preAscLadderMeasure ν)
      (hf.comp measurable_add).lintegral_prod_right' NNReal.continuous_coe.measurable]
  exact (lintegral_lintegral_swap (f := fun (x : ℝ≥0) (y : ℝ) ↦ f ((x : ℝ) + y))
    (hf.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).add
      measurable_snd)).aemeasurable).symm

end LadderDecomposition

/-! ### Two-Sided Key Renewal Theorem for Spread-Out Positive-Mean Step Laws -/

section TwoSidedKeyRenewal

private lemma exists_twoSided_stone_decomposition (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_ac : ν ≪ volume) (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) :
    ∃ (W₁ : Measure ℝ) (q : ℝ → ℝ) (M_q : ℝ),
      IsFiniteMeasure W₁ ∧ Measurable q ∧ (∀ u, 0 ≤ q u) ∧ (0 ≤ M_q) ∧ (∀ u, q u ≤ M_q) ∧
      Tendsto q atTop (𝓝 (((preAscLadderMeasure ν Set.univ).toReal)⁻¹ * (∫ x, x ∂ν)⁻¹)) ∧
      ν.renewalMeasure = W₁ ∗ preAscLadderMeasure ν +
        volume.withDensity (fun u ↦ ENNReal.ofReal (q u)) ∗ preAscLadderMeasure ν := by
  have hspread := isSpreadOut_map_coe_ascLadderHeightLaw ν hν_ac
    (pos_measure_Ioi_of_pos_integral ν hν_pos)
  obtain ⟨W₁₀, p, hW₁₀_fin, hp_meas, hp_nn, ⟨M_p, hpM⟩, hp_lim, hU_eq⟩ :=
    Measure.exists_stone_renewalMeasure_decomposition (ascLadderHeightLaw ν) hspread
  let q (u : ℝ) : ℝ := if 0 ≤ u then p u.toNNReal else 0
  have hq_meas : Measurable q :=
    Measurable.ite measurableSet_Ici (hp_meas.comp measurable_real_toNNReal) measurable_const
  have hq_nn (u : ℝ) : 0 ≤ q u := by dsimp only [q]; split_ifs <;> [exact hp_nn _; exact le_rfl]
  have hM_nn : 0 ≤ M_p := (hp_nn 0).trans (hpM 0)
  have hqM (u : ℝ) : q u ≤ M_p := by dsimp only [q]; split_ifs <;> [exact hpM _; exact hM_nn]
  have hlim_val : ((∫⁻ u, (u : ℝ≥0∞) ∂(ascLadderHeightLaw ν))⁻¹).toReal =
      ((preAscLadderMeasure ν Set.univ).toReal)⁻¹ * (∫ x, x ∂ν)⁻¹ := by
    rw [lintegral_coe_ascLadderHeightLaw ν hν_int hν_pos,
      ENNReal.mul_inv (Or.inl ((one_le_preAscLadderMeasure_univ ν).trans_lt' zero_lt_one).ne')
        (Or.inl (preAscLadderMeasure_univ_ne_top ν hν_int hν_pos)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hν_pos.le]
  have hq_lim : Tendsto q atTop
      (𝓝 (((preAscLadderMeasure ν Set.univ).toReal)⁻¹ * (∫ x, x ∂ν)⁻¹)) := by
    rw [← hlim_val]
    have htoNN : Tendsto Real.toNNReal atTop atTop :=
      tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b : ℝ)).mono fun x hx ↦
        (Real.le_toNNReal_iff_coe_le (b.coe_nonneg.trans hx)).2 hx
    exact (hp_lim.comp htoNN).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ by simp [q, hu])
  have hmap_wd : (nnvolume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map ((↑) : ℝ≥0 → ℝ) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (q u)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      withDensity_apply _ (NNReal.continuous_coe.measurable hs), withDensity_apply _ hs,
      ← lintegral_indicator (NNReal.continuous_coe.measurable hs), ← lintegral_indicator hs,
      lintegral_congr fun x ↦ show (((↑) : ℝ≥0 → ℝ) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (p x))
          x = s.indicator (fun u ↦ ENNReal.ofReal (q u)) (x : ℝ) by
        by_cases hx : (x : ℝ) ∈ s <;> simp [q, hx],
      ← lintegral_map (hq_meas.ennreal_ofReal.indicator hs) NNReal.continuous_coe.measurable,
      TauCeti.map_coe_nnvolume, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : 0 ≤ u
    · simp [hu]
    · by_cases hmem : u ∈ s <;> simp [q, hu, hmem]
  have hV_fin := isFiniteMeasure_preAscLadderMeasure ν hν_int hν_pos
  exact ⟨W₁₀.map ((↑) : ℝ≥0 → ℝ), q, M_p, Measure.isFiniteMeasure_map _ _, hq_meas, hq_nn, hM_nn,
    hqM, hq_lim, by
      rw [renewalMeasure_eq_conv_preAscLadderMeasure ν
          (ae_strictAscLadderEpoch_ne_top ν hν_int hν_pos),
        hU_eq, Measure.map_add _ _ NNReal.continuous_coe.measurable, hmap_wd, Measure.add_conv]⟩

private lemma lintegral_enorm_sub_withDensity_prod_lt_top {V : Measure ℝ} [IsFiniteMeasure V]
    {q g : ℝ → ℝ} {M_q : ℝ} (hq_meas : Measurable q) (hqM : ∀ u, q u ≤ M_q)
    (hg_meas : Measurable g) (hg_int : Integrable g volume) (t : ℝ) :
    ∫⁻ y, (∫⁻ u, ‖g (t - (u + y))‖ₑ ∂(volume.withDensity fun u ↦ ENNReal.ofReal (q u))) ∂V < ∞ := by
  refine lt_of_le_of_lt (b := ∫⁻ _y, ENNReal.ofReal M_q * ∫⁻ w, ‖g w‖ₑ ∂volume ∂V)
    (lintegral_mono fun y ↦ ?_) ?_
  · rw [lintegral_withDensity_eq_lintegral_mul (g := fun u : ℝ ↦ ‖g (t - (u + y))‖ₑ) _
      hq_meas.ennreal_ofReal
      (hg_meas.comp (measurable_const.sub (measurable_id.add measurable_const))).eNorm]
    refine (lintegral_mono (g := fun u : ℝ ↦ ENNReal.ofReal M_q * ‖g (t - (u + y))‖ₑ)
      fun u ↦ by simp only [Pi.mul_apply]; gcongr; exact hqM u).trans_eq ?_
    rw [lintegral_const_mul (f := fun u : ℝ ↦ ‖g (t - (u + y))‖ₑ) _
      (hg_meas.comp (measurable_const.sub (measurable_id.add measurable_const))).eNorm,
      ← lintegral_sub_left_eq_self (fun w ↦ ‖g w‖ₑ) (t - y)]
    congr 1; exact lintegral_congr fun u ↦ by ring_nf
  · rw [lintegral_const, mul_comm]
    exact ENNReal.mul_lt_top (measure_lt_top _ _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int.2)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Integrability of $z \mapsto g(t - z)$ with respect to `ν.renewalMeasure` for bounded
measurable $g \in L^1(\mathbb{R})$. -/
theorem integrable_sub_renewalMeasure (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M, ∀ s, |g s| ≤ M)
    (hg_int : Integrable g volume) (t : ℝ) : Integrable (fun z ↦ g (t - z)) ν.renewalMeasure := by
  obtain ⟨W₁, q, M_q, hW₁_fin, hq_meas, -, -, hqM, -, hdecomp⟩ :=
    exists_twoSided_stone_decomposition ν hν_ac hν_int hν_pos
  obtain ⟨M_g, hgM⟩ := hg_bdd
  have hV_fin := isFiniteMeasure_preAscLadderMeasure ν hν_int hν_pos
  have hmeas_sub : Measurable (fun z : ℝ ↦ g (t - z)) :=
    hg_meas.comp (measurable_const.sub measurable_id)
  rw [hdecomp, integrable_add_measure]
  refine ⟨Integrable.of_bound hmeas_sub.aestronglyMeasurable M_g
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hgM (t - z)),
    ⟨hmeas_sub.aestronglyMeasurable, ?_⟩⟩
  change ∫⁻ z, ‖g (t - z)‖ₑ
      ∂(volume.withDensity (fun u ↦ ENNReal.ofReal (q u)) ∗ preAscLadderMeasure ν) < ∞
  rw [Measure.lintegral_conv hmeas_sub.eNorm,
    lintegral_lintegral_swap (f := fun u y : ℝ ↦ ‖g (t - (u + y))‖ₑ)
      ((hg_meas.comp (measurable_const.sub measurable_add)).eNorm).aemeasurable]
  exact lintegral_enorm_sub_withDensity_prod_lt_top hq_meas hqM hg_meas hg_int t

/-- Summability of $\int g(t - z)\,\mathrm{d}\nu^{*n}(z)$ for bounded measurable
$g \in L^1(\mathbb{R})$. -/
theorem summable_integral_sub_convolutionPower (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M, ∀ s, |g s| ≤ M)
    (hg_int : Integrable g volume) (t : ℝ) :
    Summable fun n : ℕ ↦ ∫ z, g (t - z) ∂(ν.convolutionPower n) := by
  have hint := integrable_sub_renewalMeasure ν hν_ac hν_int hν_pos hg_meas hg_bdd hg_int t
  rw [Measure.renewalMeasure_def] at hint; exact (hasSum_integral_measure hint).summable

/-- $\sum_{n=0}^\infty \int g(t - z)\,\mathrm{d}\nu^{*n}(z) = \int g(t - z)\,\mathrm{d}U(z)$. -/
theorem tsum_integral_sub_convolutionPower_eq_integral_renewalMeasure (hν_ac : ν ≪ volume)
    (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M, ∀ s, |g s| ≤ M) (hg_int : Integrable g volume) (t : ℝ) :
    ∑' n : ℕ, ∫ z, g (t - z) ∂(ν.convolutionPower n) = ∫ z, g (t - z) ∂ν.renewalMeasure := by
  have hint := integrable_sub_renewalMeasure ν hν_ac hν_int hν_pos hg_meas hg_bdd hg_int t
  rw [Measure.renewalMeasure_def] at hint ⊢; exact (integral_sum_measure hint).symm

/-- **Two-Sided Key Renewal Theorem (Bochner integral form)**: for $\nu \ll \lambda$ with finite
positive mean and bounded measurable $g \in L^1(\mathbb{R})$ with $g(t) \to 0$ as $t \to +\infty$,
$\int g(t - z)\,\mathrm{d}U(z) \to (\int x\,\mathrm{d}\nu)^{-1} \int g(u)\,\mathrm{d}u$. -/
theorem tendsto_twoSidedRenewal_integral (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M, ∀ s, |g s| ≤ M)
    (hg_int : Integrable g volume) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∫ z, g (t - z) ∂ν.renewalMeasure) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ u, g u)) := by
  obtain ⟨W₁, q, M_q, hW₁_fin, hq_meas, hq_nn, _, hqM, hq_lim, hdecomp⟩ :=
    exists_twoSided_stone_decomposition ν hν_ac hν_int hν_pos
  obtain ⟨M_g, hgM⟩ := hg_bdd
  let V : Measure ℝ := preAscLadderMeasure ν
  have hV_fin : IsFiniteMeasure V := isFiniteMeasure_preAscLadderMeasure ν hν_int hν_pos
  let ρ : Measure ℝ := volume.withDensity (fun u ↦ ENNReal.ofReal (q u))
  have hsplit (t : ℝ) : ∫ z, g (t - z) ∂ν.renewalMeasure =
      (∫ z, g (t - z) ∂(W₁ ∗ V)) + (∫ z, g (t - z) ∂(ρ ∗ V)) := by
    have hint := integrable_sub_renewalMeasure ν hν_ac hν_int hν_pos hg_meas ⟨M_g, hgM⟩ hg_int t
    rw [hdecomp] at hint ⊢; rw [integrable_add_measure] at hint
    exact integral_add_measure hint.1 hint.2
  have hlim₁ : Tendsto (fun t : ℝ ↦ ∫ z, g (t - z) ∂(W₁ ∗ V)) atTop (𝓝 0) := by
    rw [← show ∫ _z, (0 : ℝ) ∂(W₁ ∗ V) = 0 by simp]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_g)
      (Eventually.of_forall fun _ ↦
        (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using hgM (t - z))
      (integrable_const M_g)
      (ae_of_all _ fun _ ↦ hg_lim.comp (tendsto_id.atTop_add tendsto_const_nhds))
  let r : ℝ := ((V Set.univ).toReal)⁻¹ * (∫ x, x ∂ν)⁻¹
  let H (t y : ℝ) : ℝ := ∫ w, q (t - y - w) * g w
  have hM₂_eq (t : ℝ) : ∫ z, g (t - z) ∂(ρ ∗ V) = ∫ y, H t y ∂V := by
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ g (t - (p.1 + p.2))) (ρ.prod V) := by
      refine ⟨(hg_meas.comp (measurable_const.sub measurable_add)).aestronglyMeasurable, ?_⟩
      change ∫⁻ p, ‖g (t - (p.1 + p.2))‖ₑ ∂(ρ.prod V) < ∞
      rw [lintegral_prod_symm (fun p : ℝ × ℝ ↦ ‖g (t - (p.1 + p.2))‖ₑ)
        ((hg_meas.comp (measurable_const.sub measurable_add)).eNorm).aemeasurable]
      exact lintegral_enorm_sub_withDensity_prod_lt_top hq_meas hqM hg_meas hg_int t
    rw [show ρ ∗ V = (ρ.prod V).map (fun p : ℝ × ℝ ↦ p.1 + p.2) from rfl,
      integral_map (f := fun z : ℝ ↦ g (t - z)) measurable_add.aemeasurable
        (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable,
      integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [H]
    have hwd : ∫ u, g (t - (u + y)) ∂ρ = ∫ u, q u * g (t - (u + y)) := by
      rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [ENNReal.toReal_ofReal (hq_nn u)])
    rw [hwd, ← integral_sub_left_eq_self (fun w ↦ q (t - y - w) * g w) volume (t - y)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring_nf)
  have hH_meas (t : ℝ) : AEStronglyMeasurable (H t) V :=
    (((hq_meas.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
      (hg_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  have hH_bdd (t : ℝ) : ∀ᵐ y ∂V, ‖H t y‖ ≤ M_q * ∫ w, |g w| := by
    refine ae_of_all _ fun y ↦ (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hg_int.abs.const_mul M_q) (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn _)]
    exact mul_le_mul_of_nonneg_right (hqM _) (abs_nonneg _)
  have hH_lim : ∀ᵐ y ∂V, Tendsto (fun t : ℝ ↦ H t y) atTop (𝓝 (r * ∫ w, g w)) := by
    refine ae_of_all _ fun y ↦ ?_; rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ M_q * |g w|)
      (Eventually.of_forall fun _ ↦
        ((hq_meas.comp (measurable_const.sub measurable_id)).mul hg_meas).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn _)]
        exact mul_le_mul_of_nonneg_right (hqM _) (abs_nonneg _))
      (hg_int.abs.const_mul M_q) (ae_of_all _ fun w ↦ ?_)
    have hshift : Tendsto (fun t : ℝ ↦ t - y - w) atTop atTop :=
      (show (fun t : ℝ ↦ t - y - w) = fun t ↦ t + (-(y + w)) by ext t; ring) ▸
        tendsto_id.atTop_add tendsto_const_nhds
    exact (hq_lim.comp hshift).mul_const (g w)
  have hlim₂ : Tendsto (fun t : ℝ ↦ ∫ z, g (t - z) ∂(ρ ∗ V)) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ u, g u)) := by
    simp_rw [hM₂_eq]
    have hlimV := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_q * ∫ w, |g w|)
      (Eventually.of_forall hH_meas) (Eventually.of_forall hH_bdd) (integrable_const _) hH_lim
    have hconst : ∫ _y, (r * ∫ w, g w) ∂V = (∫ x, x ∂ν)⁻¹ * ∫ u, g u := by
      have hV_ne : (V Set.univ).toReal ≠ 0 := (preAscLadderMeasure_univ_pos ν hν_int hν_pos).ne'
      rw [integral_const, smul_eq_mul, measureReal_def]; dsimp only [r]; field_simp [hV_ne]
    rwa [hconst] at hlimV
  simp_rw [hsplit]; simpa using hlim₁.add hlim₂

/-- **Two-Sided Key Renewal Theorem (convolution-power series form)**. -/
theorem tendsto_twoSidedRenewal_tsum_integral (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M, ∀ s, |g s| ≤ M)
    (hg_int : Integrable g volume) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℕ, ∫ z, g (t - z) ∂(ν.convolutionPower n)) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ u, g u)) := by
  simp_rw [tsum_integral_sub_convolutionPower_eq_integral_renewalMeasure ν hν_ac hν_int hν_pos
    hg_meas hg_bdd hg_int]
  exact tendsto_twoSidedRenewal_integral ν hν_ac hν_int hν_pos hg_meas hg_bdd hg_int hg_lim

/-- Finiteness of $\int^- \mathrm{ofReal}(g(t - z))\,\mathrm{d}U(z)$ for nonnegative bounded
measurable $g \in L^1(\mathbb{R})$. -/
theorem lintegral_sub_renewalMeasure_lt_top (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_bdd : ∃ M, ∀ s, g s ≤ M) (hg_int : Integrable g volume) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (g (t - z)) ∂ν.renewalMeasure < ∞ := by
  obtain ⟨M, hgM⟩ := hg_bdd
  have hint := integrable_sub_renewalMeasure ν hν_ac hν_int hν_pos hg_meas
    ⟨M, fun s ↦ (abs_of_nonneg (hg_nn s)).symm ▸ hgM s⟩ hg_int t
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ hg_nn _)]
  exact ENNReal.ofReal_lt_top

/-- **Two-Sided Key Renewal Theorem (nonnegative `ENNReal` lintegral form)**. -/
theorem tendsto_twoSidedRenewal_lintegral (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_bdd : ∃ M, ∀ s, g s ≤ M) (hg_int : Integrable g volume) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∫⁻ z, ENNReal.ofReal (g (t - z)) ∂ν.renewalMeasure) atTop
      (𝓝 (ENNReal.ofReal ((∫ x, x ∂ν)⁻¹ * ∫ u, g u))) := by
  obtain ⟨M, hgM⟩ := hg_bdd
  have hbdd : ∃ M, ∀ s, |g s| ≤ M := ⟨M, fun s ↦ (abs_of_nonneg (hg_nn s)).symm ▸ hgM s⟩
  exact ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_twoSidedRenewal_integral ν hν_ac hν_int hν_pos hg_meas hbdd hg_int hg_lim)).congr
    fun t ↦ ofReal_integral_eq_lintegral_ofReal
      (integrable_sub_renewalMeasure ν hν_ac hν_int hν_pos hg_meas hbdd hg_int t)
      (ae_of_all _ fun _ ↦ hg_nn _)

/-- **Two-Sided Key Renewal Theorem (nonnegative `ENNReal.toReal` lintegral form)**. -/
theorem tendsto_twoSidedRenewal_lintegral_toReal (hν_ac : ν ≪ volume) (hν_int : Integrable id ν)
    (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_bdd : ∃ M, ∀ s, g s ≤ M) (hg_int : Integrable g volume) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (∫⁻ z, ENNReal.ofReal (g (t - z)) ∂ν.renewalMeasure).toReal) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ u, g u)) := by
  obtain ⟨M, hgM⟩ := hg_bdd
  have hbdd : ∃ M, ∀ s, |g s| ≤ M := ⟨M, fun s ↦ (abs_of_nonneg (hg_nn s)).symm ▸ hgM s⟩
  exact (tendsto_twoSidedRenewal_integral ν hν_ac hν_int hν_pos hg_meas hbdd hg_int hg_lim).congr
    fun t ↦ integral_eq_lintegral_of_nonneg_ae (f := fun z : ℝ ↦ g (t - z))
      (ae_of_all _ fun _ ↦ hg_nn _)
      (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable

/-- **Two-Sided Key Renewal Theorem (nonnegative convolution-power `lintegral` series `toReal`
form)**. -/
theorem tendsto_twoSidedRenewal_tsum_lintegral_toReal (hν_ac : ν ≪ volume)
    (hν_int : Integrable id ν) (hν_pos : 0 < ∫ x, x ∂ν) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ s, 0 ≤ g s) (hg_bdd : ∃ M, ∀ s, g s ≤ M) (hg_int : Integrable g volume)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
        (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (g (t - z)) ∂(ν.convolutionPower n)).toReal) atTop
      (𝓝 ((∫ x, x ∂ν)⁻¹ * ∫ u, g u)) := by
  simp_rw [show ∀ t : ℝ, ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (g (t - z)) ∂(ν.convolutionPower n) =
    ∫⁻ z, ENNReal.ofReal (g (t - z)) ∂ν.renewalMeasure from fun _ ↦ by
      rw [Measure.renewalMeasure_def, lintegral_sum_measure]]
  exact tendsto_twoSidedRenewal_lintegral_toReal ν hν_ac hν_int hν_pos hg_meas hg_nn hg_bdd
    hg_int hg_lim

end TwoSidedKeyRenewal

/-! ### Non-Vacuity Witness on a Genuinely Signed Step Law -/

section Witness

/-- Non-vacuity witness: the shifted unit exponential distribution
$\nu = (\cdot - \tfrac{1}{2})_\# \mathrm{Exp}(1)$ satisfies `IsProbabilityMeasure ν`,
$\nu \ll \lambda$, `Integrable id ν`, $\int x\,\mathrm{d}\nu = \tfrac{1}{2} > 0$, and assigns
strictly positive mass to both $(-\infty, 0)$ and $(0, \infty)$. -/
theorem exists_signed_absolutelyContinuous_positiveMean_measure :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧ Integrable id ν ∧
      0 < ∫ x, x ∂ν ∧ 0 < ν (Set.Iio 0) ∧ 0 < ν (Set.Ioi 0) := by
  let shift (x : ℝ) : ℝ := x - (1 / 2 : ℝ)
  have hshift : Measurable shift := measurable_id.sub measurable_const
  let ν : Measure ℝ := (expMeasure 1).map shift
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hac : ν ≪ volume := Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ by
    rw [Measure.map_apply hshift hs, TauCeti.Probability.expMeasure_eq_withDensity]
    refine withDensity_absolutelyContinuous _ _ ?_
    rwa [show shift ⁻¹' s = (fun x : ℝ ↦ x + (-(1 / 2 : ℝ))) ⁻¹' s from by
      ext x; simp [shift, sub_eq_add_neg], measure_preimage_add_right]
  have hint_exp : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa [pow_one] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have hint : Integrable id ν := by
    rw [integrable_map_measure aemeasurable_id.aestronglyMeasurable hshift.aemeasurable]
    exact hint_exp.sub (integrable_const (1 / 2 : ℝ))
  have hpos_mean : 0 < ∫ x, x ∂ν := by
    rw [integral_map (f := fun x : ℝ ↦ x) hshift.aemeasurable aemeasurable_id.aestronglyMeasurable]
    change 0 < ∫ x, (x - (1 / 2 : ℝ)) ∂(expMeasure 1)
    rw [integral_sub hint_exp (integrable_const _),
      TauCeti.Probability.integral_id_expMeasure zero_lt_one, integral_const, probReal_univ,
      one_smul]; norm_num
  have hneg_mass : 0 < ν (Set.Iio 0) := by
    rw [Measure.map_apply hshift measurableSet_Iio, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ (hshift measurableSet_Iio)]
    have hconst_le :
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) * volume (Set.Ioo (0 : ℝ) (1 / 2)) ≤
          ∫⁻ x in shift ⁻¹' Set.Iio 0, exponentialPDF 1 x ∂volume := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans
        (lintegral_mono_set fun x hx ↦ by simp only [mem_preimage, mem_Iio, shift]; linarith [hx.2])
      rw [exponentialPDF_eq, ite_eq_left hx.1.le, one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hx.2]))
    refine lt_of_lt_of_le ?_ hconst_le; rw [Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  exact ⟨ν, inferInstance, hac, hint, hpos_mean, hneg_mass,
    pos_measure_Ioi_of_pos_integral ν hpos_mean⟩

end Witness

end ProbabilityTheory
