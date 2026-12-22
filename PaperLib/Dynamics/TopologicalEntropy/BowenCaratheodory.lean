module

public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

import Mathlib.Probability.ProductMeasure

/-!
# Bowen–Pesin Carathéodory Entropy, Capacity Comparisons, and Pesin Coincidence

This module formalizes the Bowen–Pesin Carathéodory dimension structure for topological entropy on
pseudometric spaces: the Bowen Carathéodory premeasure `m(Z, s, N, ε)`, outer-type measure
`m(Z, s, ε)`, scale entropy `h^B_{top}(Z, f, ε)`, the Entropy Distribution Principle, fixed-horizon
capacity premeasures and upper/lower capacity scale entropies, the open-cover Carathéodory and
capacity entropies, Pesin's metric–open-cover diameter/Lebesgue-number comparison sandwiches, and
Pesin's coincidence theorem identifying open-cover Carathéodory entropy, lower and upper capacity
entropies, and Adler–Konheim–McAndrew cover entropy on compact forward-invariant subsets.

## Main declarations

- `Dynamics.bowenCarathPremeasure`, `Dynamics.bowenCarathMeasure`,
  `Dynamics.bowenCarathScaleEntropy`: Bowen Carathéodory premeasure, measure, and scale entropy.
- `Dynamics.bowenCarathScaleEntropy_ge_of_measure_bowenBall_le`: Entropy Distribution Principle.
- `Dynamics.capCarathPremeasure`, `Dynamics.upperCapMeasure`, `Dynamics.lowerCapMeasure`,
  `Dynamics.upperCapScaleEntropy`, `Dynamics.lowerCapScaleEntropy`: fixed-horizon capacity
  premeasure, upper/lower capacity measures, and capacity scale entropies.
- `Dynamics.bowenCarathScaleEntropy_le_expGrowthSup_metricSpan`,
  `Dynamics.bowenCarathScaleEntropy_le_expGrowthSup_metricSep`,
  `Dynamics.expGrowthSup_metricSep_two_mul_le_upperCapScaleEntropy`,
  `Dynamics.expGrowthInf_metricSep_two_mul_le_lowerCapScaleEntropy`: comparisons with spanning and
  separated exponential growth rates.
- `Dynamics.openCoverCarathPremeasure`, `Dynamics.openCoverCarathMeasure`,
  `Dynamics.openCoverCarathEntropy`, `Dynamics.openCoverCapPremeasure`,
  `Dynamics.openCoverUpperCapMeasure`, `Dynamics.openCoverLowerCapMeasure`,
  `Dynamics.openCoverUpperCapEntropy`, `Dynamics.openCoverLowerCapEntropy`: open-cover Carathéodory
  and capacity dimension quantities.
- `Dynamics.bowenCarathScaleEntropy_le_openCoverCarathEntropy`,
  `Dynamics.openCoverCarathEntropy_le_bowenCarathScaleEntropy`,
  `Dynamics.upperCapScaleEntropy_le_openCoverUpperCapEntropy`,
  `Dynamics.openCoverUpperCapEntropy_le_upperCapScaleEntropy`,
  `Dynamics.lowerCapScaleEntropy_le_openCoverLowerCapEntropy`,
  `Dynamics.openCoverLowerCapEntropy_le_lowerCapScaleEntropy`: Pesin's diameter and Lebesgue-number
  sandwiches.
- `Dynamics.openCoverCarathEntropy_eq_akmCoverEntropy`,
  `Dynamics.openCoverLowerCapEntropy_eq_akmCoverEntropy`,
  `Dynamics.openCoverUpperCapEntropy_eq_akmCoverEntropy`,
  `Dynamics.openCoverCarathEntropy_eq_capEntropies`: Pesin's coincidence theorem on compact
  forward-invariant subsets.
- `Dynamics.bowenCarathScaleEntropy_id_eq_zero`,
  `Dynamics.bowenCarathScaleEntropy_oneSidedShift_bool_pos`: nontrivial zero and positive witnesses.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Bornology ExpGrowth ENNReal MeasureTheory
open scoped NNReal ENNReal

section PrivateHelpers

private noncomputable def expWeight (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * (n : ℝ)))

private lemma expWeight_ne_zero (s : ℝ) (n : ℕ) : expWeight s n ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private lemma expWeight_anti_exp {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (n : ℕ) :
    expWeight s₂ n ≤ expWeight s₁ n :=
  ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (neg_le_neg hs) n.cast_nonneg

private lemma expWeight_mul_factor (s₁ s₂ : ℝ) (n : ℕ) :
    expWeight s₂ n = ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (n : ℝ))) * expWeight s₁ n := by
  simp only [expWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring

private lemma expWeight_mul_ereal_exp (s : ℝ) (n : ℕ) :
    EReal.exp ((s : EReal) * (n : EReal)) * expWeight s n = 1 := by
  rw [expWeight, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    show s * (n : ℝ) + -s * (n : ℝ) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]

private lemma tsum_const_set {α : Type*} (I : Set α) (c : ℝ≥0∞) :
    (∑' _ : I, c) = (I.encard : ℝ≥0∞) * c := by
  by_cases hfin : I.Finite
  · have : Fintype I := hfin.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, Set.Finite.card_toFinset]
  · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [ENNReal.top_mul hc]
      have : Infinite I := Set.infinite_coe_iff.mpr hfin
      exact ENNReal.tsum_const_eq_top_of_ne_zero hc

private lemma tendsto_expWeight_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_natCast_atTop_atTop

private lemma tsum_snd_image_le {α β : Type*} {I : Set (α × ℕ)} (g : α × ℕ → β × ℕ)
    (hg : ∀ p ∈ I, (g p).2 = p.2) (s : ℝ) :
    (∑' q : g '' I, ENNReal.ofReal (Real.exp (-s * (q.val.2 : ℝ)))) ≤
      ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) := by
  classical
  have hinv : ∀ q : g '' I, ∃ p : I, g p.val = q.val := by
      rintro ⟨q, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  choose sec hsec using hinv
  have hinj : Function.Injective sec := fun _ _ h ↦ Subtype.ext (by rw [← hsec _, ← hsec _, h])
  have heq : ∀ q : g '' I, ENNReal.ofReal (Real.exp (-s * (q.val.2 : ℝ))) =
      ENNReal.ofReal (Real.exp (-s * ((sec q).val.2 : ℝ))) := fun q ↦ by
    rw [← congrArg Prod.snd (hsec q), hg (sec q).val (sec q).property]
  simp_rw [heq]
  exact tsum_comp_le_tsum_of_injective hinj
    (fun p : I ↦ ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))))

private lemma mul_expWeight_le_of_le_exp {u : ℕ → ℝ≥0∞} {r c : ℝ} {n : ℕ}
    (hn : u n ≤ EReal.exp ((r : EReal) * (n : EReal))) :
    u n * expWeight c n ≤ ENNReal.ofReal (Real.exp (-(c - r) * (n : ℝ))) :=
  (mul_le_mul_left hn _).trans_eq <| by
    rw [expWeight_mul_factor r c n, ← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
      expWeight_mul_ereal_exp, mul_one]

private lemma le_ereal_exp_of_mul_expWeight_le_one {u : ℕ → ℝ≥0∞} {s : ℝ} {n : ℕ}
    (hn : u n * expWeight s n ≤ 1) : u n ≤ EReal.exp ((s : EReal) * (n : EReal)) := by
  calc u n = (u n * expWeight s n) * EReal.exp ((s : EReal) * (n : EReal)) := by
        rw [mul_assoc, mul_comm (expWeight _ _), expWeight_mul_ereal_exp, mul_one]
    _ ≤ 1 * EReal.exp ((s : EReal) * (n : EReal)) := mul_le_mul_left hn _
    _ = EReal.exp ((s : EReal) * (n : EReal)) := one_mul _

private lemma exp_critical_sup_eq {u : ℕ → ℝ≥0∞} (hu_ge : 1 ≤ᶠ[atTop] u) :
    (⨅ (s : ℝ≥0) (_ : limsup (fun n ↦ u n * expWeight (s : ℝ) n) atTop = 0), (s : ℝ≥0∞)) =
      (expGrowthSup u).toENNReal := by
  have hnonneg : (0 : EReal) ≤ expGrowthSup u := by
    have h0 : expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) ≤ expGrowthSup u :=
      expGrowthSup_eventually_monotone hu_ge
    rwa [expGrowthSup_const one_ne_zero one_ne_top] at h0
  apply le_antisymm
  · rcases eq_top_or_lt_top (expGrowthSup u).toENNReal with htop | _
    · exact htop ▸ le_top
    · refine le_of_forall_gt_imp_ge_of_dense fun c (hc : (expGrowthSup u).toENNReal < c) ↦ ?_
      rcases eq_top_or_lt_top c with rfl | hcfin; · exact le_top
      lift c to ℝ≥0 using hcfin.ne
      have hlt_er : expGrowthSup u < ((c : ℝ) : EReal) := by
        rw [← EReal.coe_toENNReal hnonneg]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt_er
      have hcr : (0 : ℝ) < (c : ℝ) - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr_lt)
      have hlim0 : limsup (fun n ↦ u n * expWeight (c : ℝ) n) atTop = 0 :=
        nonpos_iff_eq_zero.mp <| (limsup_le_limsup ((eventually_le_exp hr_gt).mono fun _ ↦
          mul_expWeight_le_of_le_exp)).trans_eq (tendsto_expWeight_zero hcr).limsup_eq
      exact iInf₂_le (f := fun (s : ℝ≥0) (_ : limsup (fun n ↦ u n * expWeight (s : ℝ) n)
        atTop = 0) ↦ (s : ℝ≥0∞)) c hlim0
  · refine le_iInf₂ fun s hs ↦ ?_
    have hgr : expGrowthSup u ≤ ((s : ℝ) : EReal) := Eventually.expGrowthSup_le <|
      (eventually_lt_of_limsup_lt (hs.symm ▸ zero_lt_one)).mono fun _ h ↦
        le_ereal_exp_of_mul_expWeight_le_one h.le
    exact (EReal.toENNReal_le_toENNReal hgr).trans_eq (by simp)

private lemma exp_critical_inf_eq {u : ℕ → ℝ≥0∞} (hu_ge : 1 ≤ᶠ[atTop] u) :
    (⨅ (s : ℝ≥0) (_ : liminf (fun n ↦ u n * expWeight (s : ℝ) n) atTop = 0), (s : ℝ≥0∞)) =
      (expGrowthInf u).toENNReal := by
  have hnonneg : (0 : EReal) ≤ expGrowthInf u := by
    have h0 : expGrowthInf (fun _ ↦ (1 : ℝ≥0∞)) ≤ expGrowthInf u :=
      expGrowthInf_eventually_monotone hu_ge
    rwa [expGrowthInf_const one_ne_zero one_ne_top] at h0
  apply le_antisymm
  · rcases eq_top_or_lt_top (expGrowthInf u).toENNReal with htop | _
    · exact htop ▸ le_top
    · refine le_of_forall_gt_imp_ge_of_dense fun c (hc : (expGrowthInf u).toENNReal < c) ↦ ?_
      rcases eq_top_or_lt_top c with rfl | hcfin; · exact le_top
      lift c to ℝ≥0 using hcfin.ne
      have hlt_er : expGrowthInf u < ((c : ℝ) : EReal) := by
        rw [← EReal.coe_toENNReal hnonneg]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt_er
      have hcr : (0 : ℝ) < (c : ℝ) - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr_lt)
      have hlim0 : liminf (fun n ↦ u n * expWeight (c : ℝ) n) atTop = 0 := by
        refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
        exact liminf_le_of_frequently_le' <| ((frequently_le_exp hr_gt).and_eventually
          ((tendsto_expWeight_zero hcr).eventually (gt_mem_nhds hε))).mono fun _ ⟨hn, hne⟩ ↦
            (mul_expWeight_le_of_le_exp hn).trans hne.le
      exact iInf₂_le (f := fun (s : ℝ≥0) (_ : liminf (fun n ↦ u n * expWeight (s : ℝ) n)
        atTop = 0) ↦ (s : ℝ≥0∞)) c hlim0
  · refine le_iInf₂ fun s hs ↦ ?_
    have hgr : expGrowthInf u ≤ ((s : ℝ) : EReal) := Frequently.expGrowthInf_le <|
      (frequently_lt_of_liminf_lt (h := hs.symm ▸ zero_lt_one)).mono fun _ h ↦
        le_ereal_exp_of_mul_expWeight_le_one h.le
    exact (EReal.toENNReal_le_toENNReal hgr).trans_eq (by simp)

private lemma threshold_mono {g₁ g₂ : ℝ≥0 → ℝ≥0∞} (h : ∀ s : ℝ≥0, g₁ s ≤ g₂ s) :
    (⨅ (s : ℝ≥0) (_ : g₁ s = 0), (s : ℝ≥0∞)) ≤ ⨅ (s : ℝ≥0) (_ : g₂ s = 0), (s : ℝ≥0∞) :=
  iInf_mono fun s ↦ iInf_mono' fun hs ↦ ⟨nonpos_iff_eq_zero.mp ((h s).trans_eq hs), le_rfl⟩

end PrivateHelpers

/-! ## Section 1: Bowen–Pesin Carathéodory Premeasure, Measure, and Scale Entropy -/

section BowenCaratheodory
variable {X : Type*} [PseudoMetricSpace X]

/-- Bowen–Pesin Carathéodory premeasure $m(Z, s, N, \varepsilon)$: infimum of
$\sum_{(x, n) \in I} \exp(-s n)$ over countable families $I \subseteq X \times \mathbb{N}$ with
$Z \subseteq \bigcup_{(x, n) \in I} B_n^f(x, \varepsilon)$ and $N \le n$ for all $(x, n) \in I$. -/
noncomputable def bowenCarathPremeasure (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, N ≤ p.2)
    (_ : Z ⊆ ⋃ p ∈ I, bowenBall f p.2 p.1 ε),
      ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))

theorem bowenCarathPremeasure_def (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    bowenCarathPremeasure f Z s N ε =
      ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, N ≤ p.2)
        (_ : Z ⊆ ⋃ p ∈ I, bowenBall f p.2 p.1 ε),
          ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) := rfl

/-- Bowen–Pesin Carathéodory measure
$m(Z, s, \varepsilon) = \sup_{N \in \mathbb{N}} m(Z, s, N, \varepsilon)$. -/
noncomputable def bowenCarathMeasure (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, bowenCarathPremeasure f Z s N ε

theorem bowenCarathMeasure_def (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    bowenCarathMeasure f Z s ε = ⨆ N : ℕ, bowenCarathPremeasure f Z s N ε := rfl

/-- Bowen–Pesin Carathéodory scale entropy
$h_{\mathrm{top}}^B(Z, f, \varepsilon) = \inf \{s \ge 0 \mid m(Z, s, \varepsilon) = 0\}$. -/
noncomputable def bowenCarathScaleEntropy (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : bowenCarathMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem bowenCarathScaleEntropy_def (f : X → X) (Z : Set X) (ε : ℝ) :
    bowenCarathScaleEntropy f Z ε =
      ⨅ (s : ℝ≥0) (_ : bowenCarathMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞) := rfl

/-- Upper bound on `bowenCarathPremeasure` from any countable admissible cover. -/
theorem bowenCarathPremeasure_le_tsum {f : X → X} {Z : Set X} {s : ℝ} {N : ℕ} {ε : ℝ}
    {I : Set (X × ℕ)} (hI : I.Countable) (hN : ∀ p ∈ I, N ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ I, bowenBall f p.2 p.1 ε) :
    bowenCarathPremeasure f Z s N ε ≤ ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) :=
  iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hN hcov))

/-- Upper bound on `bowenCarathPremeasure` from any finite admissible cover `I : Finset (X × ℕ)`. -/
theorem bowenCarathPremeasure_le_finset_sum {f : X → X} {Z : Set X} {s : ℝ} {N : ℕ} {ε : ℝ}
    {I : Finset (X × ℕ)} (hN : ∀ p ∈ I, N ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ (I : Set (X × ℕ)), bowenBall f p.2 p.1 ε) :
    bowenCarathPremeasure f Z s N ε ≤ ∑ p ∈ I, ENNReal.ofReal (Real.exp (-s * (p.2 : ℝ))) := by
  refine (bowenCarathPremeasure_le_tsum I.countable_toSet hN hcov).trans_eq ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort I fun p ↦ ENNReal.ofReal (Real.exp (-s * (p.2 : ℝ)))]; rfl

/-- On the empty set, `bowenCarathPremeasure` vanishes identically. -/
@[simp] theorem bowenCarathPremeasure_empty (f : X → X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    bowenCarathPremeasure f ∅ s N ε = 0 :=
  nonpos_iff_eq_zero.mp <|
    (bowenCarathPremeasure_le_finset_sum (I := ∅) (by simp) (empty_subset _)).trans_eq
      Finset.sum_empty

/-- Monotonicity of `N ↦ bowenCarathPremeasure f Z s N ε` in the minimal horizon `N`. -/
theorem bowenCarathPremeasure_monotone_horizon (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    Monotone fun N ↦ bowenCarathPremeasure f Z s N ε := fun _ _ hMN ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hN ↦ ⟨fun p hp ↦ hMN.trans (hN p hp), le_rfl⟩

/-- Subset monotonicity of `bowenCarathPremeasure` in `Z`. -/
theorem bowenCarathPremeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (N : ℕ) (ε : ℝ) :
    bowenCarathPremeasure f Z₁ s N ε ≤ bowenCarathPremeasure f Z₂ s N ε :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hZ.trans hc, le_rfl⟩

/-- Antitonicity of `bowenCarathPremeasure` in the exponent `s`. -/
theorem bowenCarathPremeasure_anti_exp (f : X → X) (Z : Set X) (N : ℕ) (ε : ℝ) :
    Antitone fun s ↦ bowenCarathPremeasure f Z s N ε := fun _ _ hs ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun p ↦ expWeight_anti_exp hs p.val.2

/-- Antitonicity of `bowenCarathPremeasure` in the radius `ε`. -/
theorem bowenCarathPremeasure_anti_radius (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ) :
    Antitone fun ε ↦ bowenCarathPremeasure f Z s N ε := fun _ _ hε ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦
    ⟨hc.trans (iUnion₂_mono fun _ _ _ hy k hk ↦ lt_of_lt_of_le (hy k hk) hε), le_rfl⟩

/-- On the empty set, `bowenCarathMeasure` vanishes identically. -/
@[simp] theorem bowenCarathMeasure_empty (f : X → X) (s : ℝ) (ε : ℝ) :
    bowenCarathMeasure f ∅ s ε = 0 := by simp [bowenCarathMeasure_def]

/-- Subset monotonicity of `bowenCarathMeasure` in `Z`. -/
theorem bowenCarathMeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (s : ℝ) (ε : ℝ) : bowenCarathMeasure f Z₁ s ε ≤ bowenCarathMeasure f Z₂ s ε :=
  iSup_mono fun N ↦ bowenCarathPremeasure_mono_subset hZ s N ε

/-- Antitonicity of `bowenCarathMeasure` in the exponent `s`. -/
theorem bowenCarathMeasure_anti_exp (f : X → X) (Z : Set X) (ε : ℝ) :
    Antitone fun s ↦ bowenCarathMeasure f Z s ε := fun _ _ hs ↦
  iSup_mono fun N ↦ bowenCarathPremeasure_anti_exp f Z N ε hs

/-- Antitonicity of `bowenCarathMeasure` in the radius `ε`. -/
theorem bowenCarathMeasure_anti_radius (f : X → X) (Z : Set X) (s : ℝ) :
    Antitone fun ε ↦ bowenCarathMeasure f Z s ε := fun _ _ hε ↦
  iSup_mono fun N ↦ bowenCarathPremeasure_anti_radius f Z s N hε

/-- Carathéodory jump property: if `s₁ < s₂` and `m(Z, s₁, ε) < ⊤`, then `m(Z, s₂, ε) = 0`. -/
theorem bowenCarathMeasure_eq_zero_of_lt_top {f : X → X} {Z : Set X} {s₁ s₂ : ℝ} {ε : ℝ}
    (hs : s₁ < s₂) (hfin : bowenCarathMeasure f Z s₁ ε < ⊤) :
    bowenCarathMeasure f Z s₂ ε = 0 := by
  have hbound : ∀ N : ℕ, bowenCarathPremeasure f Z s₂ N ε ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * bowenCarathMeasure f Z s₁ ε := fun N ↦ by
    have hc0 : ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) ≠ 0 := expWeight_ne_zero (s₂ - s₁) N
    have hpre : bowenCarathPremeasure f Z s₂ N ε ≤
        ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * bowenCarathPremeasure f Z s₁ N ε := by
      rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
      rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left]
      refine (bowenCarathPremeasure_le_tsum hI hN hcov).trans (tsum_le_tsum fun p ↦ ?_)
      change expWeight s₂ p.val.2 ≤ _; rw [expWeight_mul_factor s₁ s₂ p.val.2]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hN p.val p.property))
          (neg_nonpos.mpr (sub_pos.mpr hs).le)))) _
    exact hpre.trans (mul_le_mul_right (le_iSup (fun n ↦ bowenCarathPremeasure f Z s₁ n ε) N) _)
  have hlim : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (N : ℝ))) * bowenCarathMeasure f Z s₁ ε)
      atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const (tendsto_expWeight_zero (sub_pos.mpr hs))
      (Or.inr hfin.ne)
  exact nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto
    (tendsto_atTop_iSup (bowenCarathPremeasure_monotone_horizon f Z s₂ ε)) hlim
    (Eventually.of_forall hbound)

/-- For any nonempty `Z` and nonpositive exponent `s ≤ 0`, `1 ≤ m(Z, s, ε)`. -/
theorem one_le_bowenCarathMeasure_of_nonpos {f : X → X} {Z : Set X} (hZ : Z.Nonempty)
    {s : ℝ} (hs : s ≤ 0) (ε : ℝ) : 1 ≤ bowenCarathMeasure f Z s ε := by
  refine le_iSup_of_le 0 <| le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  obtain ⟨z, hz⟩ := hZ; obtain ⟨p, hpI, _⟩ := mem_iUnion₂.mp (hcov hz)
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (-s * (p.2 : ℝ))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (neg_nonneg.mpr hs) p.2.cast_nonneg))
  exact h1.trans (le_tsum (fun q : I ↦ ENNReal.ofReal (Real.exp (-s * (q.val.2 : ℝ)))) ⟨p, hpI⟩)

/-- For any nonempty `Z` and strictly negative exponent `s < 0`, `m(Z, s, ε) = ⊤`. -/
theorem bowenCarathMeasure_eq_top_of_neg {f : X → X} {Z : Set X} (hZ : Z.Nonempty)
    {s : ℝ} (hs : s < 0) (ε : ℝ) : bowenCarathMeasure f Z s ε = ⊤ := by
  by_contra hne
  have h0 := bowenCarathMeasure_eq_zero_of_lt_top hs (lt_top_iff_ne_top.mpr hne)
  have h1 := one_le_bowenCarathMeasure_of_nonpos (f := f) hZ le_rfl ε
  rw [h0] at h1; exact not_le_of_gt zero_lt_one h1

/-- On the empty set, `bowenCarathScaleEntropy` equals `0`. -/
@[simp] theorem bowenCarathScaleEntropy_empty (f : X → X) (ε : ℝ) :
    bowenCarathScaleEntropy f ∅ ε = 0 :=
  nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) (bowenCarathMeasure_empty f 0 ε))

/-- Subset monotonicity of `bowenCarathScaleEntropy` in `Z`. -/
theorem bowenCarathScaleEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    bowenCarathScaleEntropy f Z₁ ε ≤ bowenCarathScaleEntropy f Z₂ ε :=
  threshold_mono fun s ↦ bowenCarathMeasure_mono_subset hZ (s : ℝ) ε

/-- Antitonicity of `bowenCarathScaleEntropy` in the radius `ε`. -/
theorem bowenCarathScaleEntropy_anti_radius (f : X → X) (Z : Set X) :
    Antitone fun ε ↦ bowenCarathScaleEntropy f Z ε := fun _ _ hε ↦
  threshold_mono fun s ↦ bowenCarathMeasure_anti_radius f Z (s : ℝ) hε

/-- Above the critical threshold `h^B_{top}(Z, f, ε) < s`, the Carathéodory measure vanishes. -/
theorem bowenCarathMeasure_eq_zero_of_lt {f : X → X} {Z : Set X} {ε : ℝ} {s : ℝ≥0}
    (hs : bowenCarathScaleEntropy f Z ε < (s : ℝ≥0∞)) : bowenCarathMeasure f Z (s : ℝ) ε = 0 := by
  rw [bowenCarathScaleEntropy_def] at hs
  obtain ⟨t, ht0, hts⟩ := by simpa [iInf_lt_iff] using hs
  exact nonpos_iff_eq_zero.mp
    ((bowenCarathMeasure_anti_exp f Z ε (NNReal.coe_le_coe.mpr hts.le)).trans_eq ht0)

/-- Below the critical threshold `s < h^B_{top}(Z, f, ε)`, the Carathéodory measure is infinite. -/
theorem bowenCarathMeasure_eq_top_of_lt {f : X → X} {Z : Set X} {ε : ℝ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < bowenCarathScaleEntropy f Z ε) : bowenCarathMeasure f Z (s : ℝ) ε = ⊤ := by
  by_contra hne
  obtain ⟨t, hst, ht_lt⟩ := exists_between hs; lift t to ℝ≥0 using (ht_lt.trans_le le_top).ne
  exact ht_lt.not_ge (iInf₂_le t (bowenCarathMeasure_eq_zero_of_lt_top
    (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hst)) (lt_top_iff_ne_top.mpr hne)))

/-- **Entropy Distribution Principle**: if `μ` is a measure assigning positive mass to `Z` and
every Bowen ball `bowenBall f n x ε` (`n ≥ N`) intersecting `Z` satisfies
`μ (bowenBall f n x ε) ≤ C * exp(-s * n)` with `0 < C < ⊤`, then `s ≤ h^B_{top}(Z, f, ε)`. -/
theorem bowenCarathScaleEntropy_ge_of_measure_bowenBall_le [MeasurableSpace X]
    {f : X → X} {Z : Set X} {μ : Measure X} (hμZ : 0 < μ Z)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ⊤) {s : ℝ≥0} {N : ℕ} {ε : ℝ}
    (hball : ∀ n ≥ N, ∀ x : X, (bowenBall f n x ε ∩ Z).Nonempty →
      μ (bowenBall f n x ε) ≤ C * ENNReal.ofReal (Real.exp (-(s : ℝ) * (n : ℝ)))) :
    (s : ℝ≥0∞) ≤ bowenCarathScaleEntropy f Z ε := by
  have hpre_ge : μ Z / C ≤ bowenCarathPremeasure f Z (s : ℝ) N ε := by
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
    rw [ENNReal.div_le_iff hC0 hCtop, mul_comm, ← ENNReal.tsum_mul_left]
    let I' : Set (X × ℕ) := {p ∈ I | (bowenBall f p.2 p.1 ε ∩ Z).Nonempty}
    have hI'sub : I' ⊆ I := fun _ hp ↦ hp.1
    have : Countable I' := (hI.mono hI'sub).to_subtype
    have hZ_sub : Z ⊆ ⋃ p : I', bowenBall f p.val.2 p.val.1 ε := fun z hz ↦ by
      obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion.mpr ⟨⟨p, hpI, z, hzp, hz⟩, hzp⟩
    calc μ Z ≤ μ (⋃ p : I', bowenBall f p.val.2 p.val.1 ε) := measure_mono hZ_sub
      _ ≤ ∑' p : I', μ (bowenBall f p.val.2 p.val.1 ε) := measure_iUnion_le _
      _ ≤ ∑' p : I', C * ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))) :=
          tsum_le_tsum fun p ↦ hball p.val.2 (hN p.val p.property.1) p.val.1 p.property.2
      _ ≤ ∑' p : I, C * ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))) :=
          tsum_comp_le_tsum_of_injective (Set.inclusion_injective hI'sub)
            (fun p : I ↦ C * ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))))
  have hmeas_pos : 0 < bowenCarathMeasure f Z (s : ℝ) ε :=
    lt_of_lt_of_le (ENNReal.div_pos hμZ.ne' hCtop)
      (hpre_ge.trans (le_iSup (fun n ↦ bowenCarathPremeasure f Z (s : ℝ) n ε) N))
  refine le_iInf₂ fun t ht ↦ ?_; by_contra! hlt
  have hle : bowenCarathMeasure f Z (s : ℝ) ε ≤ bowenCarathMeasure f Z (t : ℝ) ε :=
    bowenCarathMeasure_anti_exp f Z ε (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hlt).le)
  rw [ht] at hle; exact hmeas_pos.not_ge hle

end BowenCaratheodory

/-! ## Section 2: Fixed-Horizon Capacity Measures and Metric Spanning/Separated Bounds -/

section CapacityCaratheodory
variable {X : Type*} [PseudoMetricSpace X]

/-- Fixed-horizon Bowen capacity premeasure $M(Z, s, N, \varepsilon)$: infimum of
$\sum_{x \in I} \exp(-s N)$ over countable sets $I \subseteq X$ covering $Z$ by
$(N, \varepsilon)$-Bowen balls. -/
noncomputable def capCarathPremeasure (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (I : Set X) (_ : I.Countable) (_ : Z ⊆ ⋃ x ∈ I, bowenBall f N x ε),
    ∑' _ : I, ENNReal.ofReal (Real.exp (-s * (N : ℝ)))

theorem capCarathPremeasure_def (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ) (ε : ℝ) :
    capCarathPremeasure f Z s N ε =
      ⨅ (I : Set X) (_ : I.Countable) (_ : Z ⊆ ⋃ x ∈ I, bowenBall f N x ε),
        ∑' _ : I, ENNReal.ofReal (Real.exp (-s * (N : ℝ))) := rfl

/-- Upper Bowen capacity measure
$\overline{M}(Z, s, \varepsilon) = \limsup_{N \to \infty} M(Z, s, N, \varepsilon)$. -/
noncomputable def upperCapMeasure (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) : ℝ≥0∞ :=
  limsup (fun N ↦ capCarathPremeasure f Z s N ε) atTop

theorem upperCapMeasure_def (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    upperCapMeasure f Z s ε = limsup (fun N ↦ capCarathPremeasure f Z s N ε) atTop := rfl

/-- Lower Bowen capacity measure
$\underline{M}(Z, s, \varepsilon) = \liminf_{N \to \infty} M(Z, s, N, \varepsilon)$. -/
noncomputable def lowerCapMeasure (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) : ℝ≥0∞ :=
  liminf (fun N ↦ capCarathPremeasure f Z s N ε) atTop

theorem lowerCapMeasure_def (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    lowerCapMeasure f Z s ε = liminf (fun N ↦ capCarathPremeasure f Z s N ε) atTop := rfl

/-- Upper Bowen capacity scale entropy $\overline{CP}(Z, \varepsilon)$. -/
noncomputable def upperCapScaleEntropy (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : upperCapMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem upperCapScaleEntropy_def (f : X → X) (Z : Set X) (ε : ℝ) :
    upperCapScaleEntropy f Z ε =
      ⨅ (s : ℝ≥0) (_ : upperCapMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞) := rfl

/-- Lower Bowen capacity scale entropy $\underline{CP}(Z, \varepsilon)$. -/
noncomputable def lowerCapScaleEntropy (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : lowerCapMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞)

theorem lowerCapScaleEntropy_def (f : X → X) (Z : Set X) (ε : ℝ) :
    lowerCapScaleEntropy f Z ε =
      ⨅ (s : ℝ≥0) (_ : lowerCapMeasure f Z (s : ℝ) ε = 0), (s : ℝ≥0∞) := rfl

/-- Exact factorization `M(Z, s, N, ε) = r_N(f, Z, ε) * exp(-s * N)` in `ℝ≥0∞`. -/
theorem capCarathPremeasure_eq_metricSpanMincard_mul (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ)
    (ε : ℝ) :
    capCarathPremeasure f Z s N ε =
      (metricSpanMincard f Z N ε : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-s * (N : ℝ))) := by
  classical
  have hc0 : ENNReal.ofReal (Real.exp (-s * (N : ℝ))) ≠ 0 := expWeight_ne_zero s N
  apply le_antisymm
  · rcases eq_top_or_lt_top (metricSpanMincard f Z N ε) with htop | hfin
    · rw [htop, ENat.toENNReal_top, ENNReal.top_mul hc0]; exact le_top
    · rw [metricSpanMincard_eq_coverMincard] at hfin ⊢
      obtain ⟨t, ht_cov, ht_card⟩ := (coverMincard_finite_iff f Z (metricEntourage ε) N).mp hfin
      have hcov : Z ⊆ ⋃ x ∈ (t : Set X), bowenBall f N x ε := fun y hy ↦ by
        obtain ⟨x, hx, hyx⟩ := ht_cov hy
        exact mem_iUnion₂.mpr ⟨x, hx, (bowenBall_eq_dynEntourage_ball f N x ε).symm ▸ hyx⟩
      refine (iInf_le_of_le (t : Set X)
        (iInf_le_of_le t.countable_toSet (iInf_le _ hcov))).trans_eq ?_
      rw [tsum_const_set, Set.encard_coe_eq_coe_finsetCard, ht_card]
  · refine le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    rw [tsum_const_set]
    by_cases hfin : I.Finite
    · have hspan : IsMetricSpanning f Z N ε (hfin.toFinset : Set X) := fun y hy ↦ by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcov hy); exact ⟨x, hfin.mem_toFinset.mpr hx, hyx⟩
      have hcard : metricSpanMincard f Z N ε ≤ (hfin.toFinset.card : ℕ∞) := by
        rw [metricSpanMincard_def]; exact iInf₂_le hfin.toFinset hspan
      rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      exact mul_le_mul_left ((ENat.toENNReal_mono hcard).trans_eq (ENat.toENNReal_coe _)) _
    · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, ENNReal.top_mul hc0]; exact le_top

/-- `bowenCarathPremeasure f Z s N ε ≤ capCarathPremeasure f Z s N ε`. -/
theorem bowenCarathPremeasure_le_capCarathPremeasure (f : X → X) (Z : Set X) (s : ℝ) (N : ℕ)
    (ε : ℝ) : bowenCarathPremeasure f Z s N ε ≤ capCarathPremeasure f Z s N ε := by
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
  let J : Set (X × ℕ) := (fun x ↦ (x, N)) '' I
  have hJcov : Z ⊆ ⋃ p ∈ J, bowenBall f p.2 p.1 ε := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨(x, N), ⟨x, hx, rfl⟩, hzx⟩
  refine (bowenCarathPremeasure_le_tsum (hI.image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl)
    hJcov).trans ?_
  have hconst : (∑' p : J, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))) =
      ∑' _ : J, ENNReal.ofReal (Real.exp (-s * (N : ℝ))) :=
    tsum_congr fun p ↦ by obtain ⟨_, _, hy⟩ := p.property; rw [(congrArg Prod.snd hy).symm]
  rw [hconst, tsum_const_set, tsum_const_set]
  exact mul_le_mul_left (ENat.toENNReal_mono (Set.encard_image_le _ I)) _

/-- `bowenCarathMeasure f Z s ε ≤ lowerCapMeasure f Z s ε`. -/
theorem bowenCarathMeasure_le_lowerCapMeasure (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    bowenCarathMeasure f Z s ε ≤ lowerCapMeasure f Z s ε := by
  rw [bowenCarathMeasure_def,
    ← (tendsto_atTop_iSup (bowenCarathPremeasure_monotone_horizon f Z s ε)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun N ↦
    bowenCarathPremeasure_le_capCarathPremeasure f Z s N ε)

/-- `lowerCapMeasure f Z s ε ≤ upperCapMeasure f Z s ε`. -/
theorem lowerCapMeasure_le_upperCapMeasure (f : X → X) (Z : Set X) (s : ℝ) (ε : ℝ) :
    lowerCapMeasure f Z s ε ≤ upperCapMeasure f Z s ε := liminf_le_limsup

/-- `bowenCarathScaleEntropy f Z ε ≤ lowerCapScaleEntropy f Z ε`. -/
theorem bowenCarathScaleEntropy_le_lowerCapScaleEntropy (f : X → X) (Z : Set X) (ε : ℝ) :
    bowenCarathScaleEntropy f Z ε ≤ lowerCapScaleEntropy f Z ε :=
  threshold_mono fun s ↦ bowenCarathMeasure_le_lowerCapMeasure f Z (s : ℝ) ε

/-- `lowerCapScaleEntropy f Z ε ≤ upperCapScaleEntropy f Z ε`. -/
theorem lowerCapScaleEntropy_le_upperCapScaleEntropy (f : X → X) (Z : Set X) (ε : ℝ) :
    lowerCapScaleEntropy f Z ε ≤ upperCapScaleEntropy f Z ε :=
  threshold_mono fun s ↦ lowerCapMeasure_le_upperCapMeasure f Z (s : ℝ) ε

/-- Subset monotonicity of `upperCapScaleEntropy` in `Z`. -/
theorem upperCapScaleEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    upperCapScaleEntropy f Z₁ ε ≤ upperCapScaleEntropy f Z₂ ε :=
  threshold_mono fun _ ↦ limsup_le_limsup (Eventually.of_forall fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hZ.trans hc, le_rfl⟩)

/-- Subset monotonicity of `lowerCapScaleEntropy` in `Z`. -/
theorem lowerCapScaleEntropy_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    lowerCapScaleEntropy f Z₁ ε ≤ lowerCapScaleEntropy f Z₂ ε :=
  threshold_mono fun _ ↦ liminf_le_liminf (Eventually.of_forall fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hZ.trans hc, le_rfl⟩)

/-- Antitonicity of `upperCapScaleEntropy` in the radius `ε`. -/
theorem upperCapScaleEntropy_anti_radius (f : X → X) (Z : Set X) :
    Antitone fun ε ↦ upperCapScaleEntropy f Z ε := fun _ _ hε ↦
  threshold_mono fun _ ↦ limsup_le_limsup (Eventually.of_forall fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦
      ⟨hc.trans (iUnion₂_mono fun _ _ _ hy k hk ↦ lt_of_lt_of_le (hy k hk) hε), le_rfl⟩)

/-- Antitonicity of `lowerCapScaleEntropy` in the radius `ε`. -/
theorem lowerCapScaleEntropy_anti_radius (f : X → X) (Z : Set X) :
    Antitone fun ε ↦ lowerCapScaleEntropy f Z ε := fun _ _ hε ↦
  threshold_mono fun _ ↦ liminf_le_liminf (Eventually.of_forall fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦
      ⟨hc.trans (iUnion₂_mono fun _ _ _ hy k hk ↦ lt_of_lt_of_le (hy k hk) hε), le_rfl⟩)

private lemma one_le_metricSpanMincard (f : X → X) {Z : Set X} (hZ : Z.Nonempty) (n : ℕ) (ε : ℝ) :
    (1 : ℝ≥0∞) ≤ (metricSpanMincard f Z n ε : ℝ≥0∞) := by
  rw [metricSpanMincard_eq_coverMincard]
  exact_mod_cast Order.one_le_iff_ne_zero.mpr
    ((coverMincard_eq_zero_iff f Z (metricEntourage ε) n).not.mpr hZ.ne_empty)

/-- On nonempty `Z`, `upperCapScaleEntropy f Z ε = (expGrowthSup (r_n(f, Z, ε))).toENNReal`. -/
theorem upperCapScaleEntropy_eq_expGrowthSup_metricSpan (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    (ε : ℝ) :
    upperCapScaleEntropy f Z ε =
      (expGrowthSup fun n ↦ (metricSpanMincard f Z n ε : ℝ≥0∞)).toENNReal := by
  simpa only [upperCapScaleEntropy_def, upperCapMeasure_def,
    capCarathPremeasure_eq_metricSpanMincard_mul, expWeight] using
    exp_critical_sup_eq (Eventually.of_forall fun n ↦ one_le_metricSpanMincard f hZ n ε)

/-- On nonempty `Z`, `lowerCapScaleEntropy f Z ε = (expGrowthInf (r_n(f, Z, ε))).toENNReal`. -/
theorem lowerCapScaleEntropy_eq_expGrowthInf_metricSpan (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    (ε : ℝ) :
    lowerCapScaleEntropy f Z ε =
      (expGrowthInf fun n ↦ (metricSpanMincard f Z n ε : ℝ≥0∞)).toENNReal := by
  simpa only [lowerCapScaleEntropy_def, lowerCapMeasure_def,
    capCarathPremeasure_eq_metricSpanMincard_mul, expWeight] using
    exp_critical_inf_eq (Eventually.of_forall fun n ↦ one_le_metricSpanMincard f hZ n ε)

/-- Upper bound `h^B_{top}(Z, f, ε) ≤ (expGrowthSup (r_n(f, Z, ε))).toENNReal` for nonempty `Z`. -/
theorem bowenCarathScaleEntropy_le_expGrowthSup_metricSpan (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    (ε : ℝ) :
    bowenCarathScaleEntropy f Z ε ≤
      (expGrowthSup fun n ↦ (metricSpanMincard f Z n ε : ℝ≥0∞)).toENNReal := by
  rw [← upperCapScaleEntropy_eq_expGrowthSup_metricSpan f hZ ε]
  exact (bowenCarathScaleEntropy_le_lowerCapScaleEntropy f Z ε).trans
    (lowerCapScaleEntropy_le_upperCapScaleEntropy f Z ε)

/-- Upper bound `h^B_{top}(Z, f, ε) ≤ (expGrowthSup (s_n(f, Z, ε))).toENNReal` for `0 < ε`. -/
theorem bowenCarathScaleEntropy_le_expGrowthSup_metricSep (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    bowenCarathScaleEntropy f Z ε ≤
      (expGrowthSup fun n ↦ (metricSepMaxcard f Z n ε : ℝ≥0∞)).toENNReal :=
  (bowenCarathScaleEntropy_le_expGrowthSup_metricSpan f hZ ε).trans
    (EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard f Z n hε))

/-- Lower bound `(expGrowthSup (s_n(f, Z, 2 * ε))).toENNReal ≤ upperCapScaleEntropy f Z ε`. -/
theorem expGrowthSup_metricSep_two_mul_le_upperCapScaleEntropy (f : X → X) {Z : Set X}
    (hZ : Z.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (expGrowthSup fun n ↦ (metricSepMaxcard f Z n (2 * ε) : ℝ≥0∞)).toENNReal ≤
      upperCapScaleEntropy f Z ε := by
  rw [upperCapScaleEntropy_eq_expGrowthSup_metricSpan f hZ ε]
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ?_)
  have hle := metricSepMaxcard_le_metricSpanMincard_half f Z n (mul_pos two_pos hε)
  rw [mul_div_cancel_left₀ ε two_ne_zero] at hle; exact ENat.toENNReal_mono hle

/-- Lower bound `(expGrowthInf (s_n(f, Z, 2 * ε))).toENNReal ≤ lowerCapScaleEntropy f Z ε`. -/
theorem expGrowthInf_metricSep_two_mul_le_lowerCapScaleEntropy (f : X → X) {Z : Set X}
    (hZ : Z.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (expGrowthInf fun n ↦ (metricSepMaxcard f Z n (2 * ε) : ℝ≥0∞)).toENNReal ≤
      lowerCapScaleEntropy f Z ε := by
  rw [lowerCapScaleEntropy_eq_expGrowthInf_metricSpan f hZ ε]
  refine EReal.toENNReal_le_toENNReal (expGrowthInf_monotone fun n ↦ ?_)
  have hle := metricSepMaxcard_le_metricSpanMincard_half f Z n (mul_pos two_pos hε)
  rw [mul_div_cancel_left₀ ε two_ne_zero] at hle; exact ENat.toENNReal_mono hle

end CapacityCaratheodory

/-! ## Section 3: Open-Cover Carathéodory Entropy and Capacity Comparisons -/

section OpenCoverCaratheodory
variable {X : Type*}

/-- Open-cover Carathéodory premeasure `m(Z, s, N, 𝒰)` using dynamical cover cylinders
`E ∈ dynSetCover f 𝒰 n` of horizon `n ≥ N`. -/
noncomputable def openCoverCarathPremeasure (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ (I : Set (Set X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, N ≤ p.2 ∧ p.1 ∈ dynSetCover f 𝒰 p.2)
    (_ : Z ⊆ ⋃ p ∈ I, p.1),
      ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))

theorem openCoverCarathPremeasure_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) (s : ℝ) (N : ℕ) :
    openCoverCarathPremeasure f Z 𝒰 s N =
      ⨅ (I : Set (Set X × ℕ)) (_ : I.Countable)
        (_ : ∀ p ∈ I, N ≤ p.2 ∧ p.1 ∈ dynSetCover f 𝒰 p.2) (_ : Z ⊆ ⋃ p ∈ I, p.1),
          ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) := rfl

/-- Open-cover Carathéodory measure `m(Z, s, 𝒰) = ⨆ N, openCoverCarathPremeasure f Z 𝒰 s N`. -/
noncomputable def openCoverCarathMeasure (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) : ℝ≥0∞ := ⨆ N : ℕ, openCoverCarathPremeasure f Z 𝒰 s N

theorem openCoverCarathMeasure_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) (s : ℝ) :
    openCoverCarathMeasure f Z 𝒰 s = ⨆ N : ℕ, openCoverCarathPremeasure f Z 𝒰 s N := rfl

/-- Open-cover Carathéodory entropy $P_Z(\mathcal{U})$. -/
noncomputable def openCoverCarathEntropy (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : openCoverCarathMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞)

theorem openCoverCarathEntropy_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) :
    openCoverCarathEntropy f Z 𝒰 =
      ⨅ (s : ℝ≥0) (_ : openCoverCarathMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞) := rfl

/-- Fixed-horizon open-cover capacity premeasure `M(Z, s, N, 𝒰)`. -/
noncomputable def openCoverCapPremeasure (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ (I : Set (Set X)) (_ : I.Countable) (_ : I ⊆ dynSetCover f 𝒰 N) (_ : Z ⊆ ⋃ E ∈ I, E),
    ∑' _ : I, ENNReal.ofReal (Real.exp (-s * (N : ℝ)))

theorem openCoverCapPremeasure_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) (s : ℝ) (N : ℕ) :
    openCoverCapPremeasure f Z 𝒰 s N =
      ⨅ (I : Set (Set X)) (_ : I.Countable) (_ : I ⊆ dynSetCover f 𝒰 N) (_ : Z ⊆ ⋃ E ∈ I, E),
        ∑' _ : I, ENNReal.ofReal (Real.exp (-s * (N : ℝ))) := rfl

/-- Upper open-cover capacity measure `limsup_{N → ∞} M(Z, s, N, 𝒰)`. -/
noncomputable def openCoverUpperCapMeasure (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) : ℝ≥0∞ := limsup (fun N ↦ openCoverCapPremeasure f Z 𝒰 s N) atTop

theorem openCoverUpperCapMeasure_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) (s : ℝ) :
    openCoverUpperCapMeasure f Z 𝒰 s =
      limsup (fun N ↦ openCoverCapPremeasure f Z 𝒰 s N) atTop := rfl

/-- Lower open-cover capacity measure `liminf_{N → ∞} M(Z, s, N, 𝒰)`. -/
noncomputable def openCoverLowerCapMeasure (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) : ℝ≥0∞ := liminf (fun N ↦ openCoverCapPremeasure f Z 𝒰 s N) atTop

theorem openCoverLowerCapMeasure_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) (s : ℝ) :
    openCoverLowerCapMeasure f Z 𝒰 s =
      liminf (fun N ↦ openCoverCapPremeasure f Z 𝒰 s N) atTop := rfl

/-- Upper open-cover capacity entropy $\overline{CP}_Z(\mathcal{U})$. -/
noncomputable def openCoverUpperCapEntropy (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : openCoverUpperCapMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞)

theorem openCoverUpperCapEntropy_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) :
    openCoverUpperCapEntropy f Z 𝒰 =
      ⨅ (s : ℝ≥0) (_ : openCoverUpperCapMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞) := rfl

/-- Lower open-cover capacity entropy $\underline{CP}_Z(\mathcal{U})$. -/
noncomputable def openCoverLowerCapEntropy (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : openCoverLowerCapMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞)

theorem openCoverLowerCapEntropy_def (f : X → X) (Z : Set X) (𝒰 : Set (Set X)) :
    openCoverLowerCapEntropy f Z 𝒰 =
      ⨅ (s : ℝ≥0) (_ : openCoverLowerCapMeasure f Z 𝒰 (s : ℝ) = 0), (s : ℝ≥0∞) := rfl

private lemma openCoverCarathPremeasure_monotone_horizon (f : X → X) (Z : Set X)
    (𝒰 : Set (Set X)) (s : ℝ) : Monotone fun N ↦ openCoverCarathPremeasure f Z 𝒰 s N :=
  fun _ _ hMN ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hN ↦
    ⟨fun p hp ↦ ⟨hMN.trans (hN p hp).1, (hN p hp).2⟩, le_rfl⟩

/-- Exact factorization `openCoverCapPremeasure = subcoverMincard * exp(-s * N)`. -/
theorem openCoverCapPremeasure_eq_subcoverMincard_mul (f : X → X) (Z : Set X) (𝒰 : Set (Set X))
    (s : ℝ) (N : ℕ) :
    openCoverCapPremeasure f Z 𝒰 s N =
      (subcoverMincard Z (dynSetCover f 𝒰 N) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-s * (N : ℝ))) := by
  classical
  have hc0 : ENNReal.ofReal (Real.exp (-s * (N : ℝ))) ≠ 0 := expWeight_ne_zero s N
  apply le_antisymm
  · rcases eq_top_or_lt_top (subcoverMincard Z (dynSetCover f 𝒰 N)) with htop | hfin
    · rw [htop, ENat.toENNReal_top, ENNReal.top_mul hc0]; exact le_top
    · obtain ⟨G, hG, hcov, hcard⟩ := (subcoverMincard_finite_iff Z (dynSetCover f 𝒰 N)).mp hfin
      refine (iInf_le_of_le (G : Set (Set X))
        (iInf_le_of_le G.countable_toSet (iInf₂_le hG (by simpa using hcov)))).trans_eq ?_
      rw [tsum_const_set, Set.encard_coe_eq_coe_finsetCard, hcard]
  · refine le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun hIsub ↦ le_iInf fun hcov ↦ ?_
    rw [tsum_const_set]
    by_cases hfin : I.Finite
    · have hcard : subcoverMincard Z (dynSetCover f 𝒰 N) ≤ (hfin.toFinset.card : ℕ∞) :=
        subcoverMincard_le_card (by simpa using hIsub) (by simpa using hcov)
      rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      exact mul_le_mul_left ((ENat.toENNReal_mono hcard).trans_eq (ENat.toENNReal_coe _)) _
    · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, ENNReal.top_mul hc0]; exact le_top

/-- `openCoverCarathPremeasure ≤ openCoverCapPremeasure`. -/
theorem openCoverCarathPremeasure_le_openCoverCapPremeasure (f : X → X) (Z : Set X)
    (𝒰 : Set (Set X)) (s : ℝ) (N : ℕ) :
    openCoverCarathPremeasure f Z 𝒰 s N ≤ openCoverCapPremeasure f Z 𝒰 s N := by
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hsub ↦ le_iInf fun hcov ↦ ?_
  let J : Set (Set X × ℕ) := (fun E ↦ (E, N)) '' I
  have hJcov : Z ⊆ ⋃ p ∈ J, p.1 := fun z hz ↦ by
    obtain ⟨E, hE, hzE⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨(E, N), ⟨E, hE, rfl⟩, hzE⟩
  refine (iInf_le_of_le J (iInf_le_of_le (hI.image _) (iInf₂_le
    (by rintro _ ⟨E, hE, rfl⟩; exact ⟨le_rfl, hsub hE⟩) hJcov))).trans ?_
  have hconst : (∑' p : J, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))) =
      ∑' _ : J, ENNReal.ofReal (Real.exp (-s * (N : ℝ))) :=
    tsum_congr fun p ↦ by obtain ⟨_, _, hF⟩ := p.property; rw [(congrArg Prod.snd hF).symm]
  rw [hconst, tsum_const_set, tsum_const_set]
  exact mul_le_mul_left (ENat.toENNReal_mono (Set.encard_image_le _ I)) _

/-- `openCoverCarathEntropy ≤ openCoverLowerCapEntropy`. -/
theorem openCoverCarathEntropy_le_openCoverLowerCapEntropy (f : X → X) (Z : Set X)
    (𝒰 : Set (Set X)) :
    openCoverCarathEntropy f Z 𝒰 ≤ openCoverLowerCapEntropy f Z 𝒰 :=
  threshold_mono fun s ↦ by
    rw [openCoverLowerCapMeasure_def, openCoverCarathMeasure_def,
      ← (tendsto_atTop_iSup (openCoverCarathPremeasure_monotone_horizon f Z 𝒰 s)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun N ↦
      openCoverCarathPremeasure_le_openCoverCapPremeasure f Z 𝒰 s N)

/-- `openCoverLowerCapEntropy ≤ openCoverUpperCapEntropy`. -/
theorem openCoverLowerCapEntropy_le_openCoverUpperCapEntropy (f : X → X) (Z : Set X)
    (𝒰 : Set (Set X)) :
    openCoverLowerCapEntropy f Z 𝒰 ≤ openCoverUpperCapEntropy f Z 𝒰 :=
  threshold_mono fun _ ↦ liminf_le_limsup

/-- On nonempty `Z`, `openCoverUpperCapEntropy f Z 𝒰 = (akmCoverEntropy f Z 𝒰).toENNReal`. -/
theorem openCoverUpperCapEntropy_eq_akmCoverEntropy (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    (𝒰 : Set (Set X)) :
    openCoverUpperCapEntropy f Z 𝒰 = (akmCoverEntropy f Z 𝒰).toENNReal := by
  simpa only [openCoverUpperCapEntropy_def, openCoverUpperCapMeasure_def,
    openCoverCapPremeasure_eq_subcoverMincard_mul, akmCoverEntropy_def, expWeight] using
    exp_critical_sup_eq (Eventually.of_forall fun n ↦
      (by exact_mod_cast one_le_subcoverMincard_iff.mpr hZ :
        (1 : ℝ≥0∞) ≤ (subcoverMincard Z (dynSetCover f 𝒰 n) : ℝ≥0∞)))

/-- On nonempty `Z`, `openCoverLowerCapEntropy f Z 𝒰 = (akmCoverEntropyInf f Z 𝒰).toENNReal`. -/
theorem openCoverLowerCapEntropy_eq_akmCoverEntropyInf (f : X → X) {Z : Set X} (hZ : Z.Nonempty)
    (𝒰 : Set (Set X)) :
    openCoverLowerCapEntropy f Z 𝒰 = (akmCoverEntropyInf f Z 𝒰).toENNReal := by
  simpa only [openCoverLowerCapEntropy_def, openCoverLowerCapMeasure_def,
    openCoverCapPremeasure_eq_subcoverMincard_mul, akmCoverEntropyInf_def, expWeight] using
    exp_critical_inf_eq (Eventually.of_forall fun n ↦
      (by exact_mod_cast one_le_subcoverMincard_iff.mpr hZ :
        (1 : ℝ≥0∞) ≤ (subcoverMincard Z (dynSetCover f 𝒰 n) : ℝ≥0∞)))

/-- Under `MapsTo f Z Z`, `openCoverLowerCapEntropy f Z 𝒰 = (akmCoverEntropy f Z 𝒰).toENNReal`. -/
theorem openCoverLowerCapEntropy_eq_akmCoverEntropy {f : X → X} {Z : Set X} (hZ : Z.Nonempty)
    (hf : MapsTo f Z Z) (𝒰 : Set (Set X)) :
    openCoverLowerCapEntropy f Z 𝒰 = (akmCoverEntropy f Z 𝒰).toENNReal := by
  rw [openCoverLowerCapEntropy_eq_akmCoverEntropyInf f hZ 𝒰,
    akmCoverEntropyInf_eq_akmCoverEntropy hf 𝒰]

end OpenCoverCaratheodory

/-! ## Section 4: Pesin's Metric–Open-Cover Comparison Sandwiches -/

section PesinSandwich
variable {X : Type*} [PseudoMetricSpace X]

private lemma dynSetCover_subset_bowenBall_of_diam_le {f : X → X} {𝒰 : Set (Set X)} {δ : ℝ}
    (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ) {n : ℕ} {E : Set X}
    (hE : E ∈ dynSetCover f 𝒰 n) {x : X} (hx : x ∈ E) : E ⊆ bowenBall f n x (2 * δ) := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
    intro y hy k hk
    exact (Metric.dist_le_diam_of_mem (hdiam _ (hA _)).1
      (mem_iInter.mp hy ⟨k, hk⟩) (mem_iInter.mp hx ⟨k, hk⟩)).trans_lt
      ((hdiam _ (hA _)).2.trans_lt (lt_two_mul_self hδ))

private lemma bowenBall_subset_dynSetCover_of_lebesgue {f : X → X} {𝒰 : Set (Set X)} {δ : ℝ}
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) (n : ℕ) (x : X) :
    ∃ E ∈ dynSetCover f 𝒰 n, bowenBall f n x δ ⊆ E := by
  cases n with
  | zero => exact ⟨Set.univ, by simp, subset_univ _⟩
  | succ m =>
    choose A hA hball using fun k : Fin (m + 1) ↦ hleb (f^[(k : ℕ)] x)
    refine ⟨⋂ k : Fin (m + 1), f^[(k : ℕ)] ⁻¹' A k, ⟨A, hA, rfl⟩, fun y hy ↦ ?_⟩
    simpa only [mem_iInter, mem_preimage] using fun k ↦ hball k (Metric.mem_ball.mpr
        (hy k.val k.isLt))

private lemma bowenCarathPremeasure_le_openCoverCarathPremeasure {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ)
    (s : ℝ) (N : ℕ) :
    bowenCarathPremeasure f Z s N (2 * δ) ≤ openCoverCarathPremeasure f Z 𝒰 s N := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, _⟩; · simp
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hIN ↦ le_iInf fun hcov ↦ ?_
  let I' : Set (Set X × ℕ) := {p ∈ I | p.1.Nonempty}
  have hI'sub : I' ⊆ I := fun _ hp ↦ hp.1
  let hpt : Set X × ℕ → X × ℕ := fun p ↦ if h : p.1.Nonempty then (h.some, p.2) else (z₀, p.2)
  have hJN : ∀ q ∈ hpt '' I', N ≤ q.2 := by
    rintro _ ⟨p, hp, rfl⟩; dsimp only [hpt]; split_ifs <;> exact (hIN p hp.1).1
  have hJcov : Z ⊆ ⋃ q ∈ hpt '' I', bowenBall f q.2 q.1 (2 * δ) := fun z hz ↦ by
    obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz); have hne : p.1.Nonempty := ⟨z, hzp⟩
    refine mem_iUnion₂.mpr ⟨hpt p, ⟨p, ⟨hpI, hne⟩, rfl⟩, ?_⟩
    simpa [hpt, hne] using
      dynSetCover_subset_bowenBall_of_diam_le hδ hdiam (hIN p hpI).2 hne.some_mem hzp
  refine (bowenCarathPremeasure_le_tsum ((hI.mono hI'sub).image hpt) hJN hJcov).trans ?_
  exact (tsum_snd_image_le hpt (fun _ _ ↦ by dsimp only [hpt]; split_ifs <;> rfl) s).trans
    (tsum_comp_le_tsum_of_injective (Set.inclusion_injective hI'sub)
      (fun p : I ↦ ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ)))))

private lemma openCoverCarathPremeasure_le_bowenCarathPremeasure {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) (s : ℝ) (N : ℕ) :
    openCoverCarathPremeasure f Z 𝒰 s N ≤ bowenCarathPremeasure f Z s N δ := by
  classical
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
  choose E hE_mem hE_sub using fun p : X × ℕ ↦
    bowenBall_subset_dynSetCover_of_lebesgue (f := f) hleb p.2 p.1
  let φ : X × ℕ → Set X × ℕ := fun p ↦ (E p, p.2)
  have hJcov : Z ⊆ ⋃ q ∈ φ '' I, q.1 := fun z hz ↦ by
    obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨φ p, ⟨p, hpI, rfl⟩, hE_sub p hzp⟩
  exact (iInf_le_of_le (φ '' I) (iInf_le_of_le (hI.image φ)
    (iInf₂_le (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hN p hp, hE_mem p⟩) hJcov))).trans
    (tsum_snd_image_le φ (fun _ _ ↦ rfl) s)

private lemma capCarathPremeasure_le_openCoverCapPremeasure {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ)
    (s : ℝ) (N : ℕ) :
    capCarathPremeasure f Z s N (2 * δ) ≤ openCoverCapPremeasure f Z 𝒰 s N := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, _⟩
  · rw [capCarathPremeasure_eq_metricSpanMincard_mul, openCoverCapPremeasure_eq_subcoverMincard_mul]
    simp [metricSpanMincard_eq_coverMincard]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hIsub ↦ le_iInf fun hcov ↦ ?_
  let I' : Set (Set X) := {E ∈ I | E.Nonempty}
  have hI'sub : I' ⊆ I := fun _ hE ↦ hE.1
  let hpt : Set X → X := fun E ↦ if h : E.Nonempty then h.some else z₀
  have hJcov : Z ⊆ ⋃ x ∈ hpt '' I', bowenBall f N x (2 * δ) := fun z hz ↦ by
    obtain ⟨E, hEI, hzE⟩ := mem_iUnion₂.mp (hcov hz); have hne : E.Nonempty := ⟨z, hzE⟩
    refine mem_iUnion₂.mpr ⟨hpt E, ⟨E, ⟨hEI, hne⟩, rfl⟩, ?_⟩
    simpa [hpt, hne] using
      dynSetCover_subset_bowenBall_of_diam_le hδ hdiam (hIsub hEI) hne.some_mem hzE
  refine (iInf_le_of_le (hpt '' I')
    (iInf_le_of_le ((hI.mono hI'sub).image hpt) (iInf_le _ hJcov))).trans ?_
  rw [tsum_const_set, tsum_const_set]
  exact mul_le_mul_left (ENat.toENNReal_mono ((Set.encard_image_le hpt I').trans
    (Set.encard_le_encard hI'sub))) _

private lemma openCoverCapPremeasure_le_capCarathPremeasure {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) (s : ℝ) (N : ℕ) :
    openCoverCapPremeasure f Z 𝒰 s N ≤ capCarathPremeasure f Z s N δ := by
  classical
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
  choose E hE_mem hE_sub using fun x : X ↦
    bowenBall_subset_dynSetCover_of_lebesgue (f := f) hleb N x
  have hJcov : Z ⊆ ⋃ A ∈ E '' I, A := fun z hz ↦ by
    obtain ⟨x, hxI, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨E x, ⟨x, hxI, rfl⟩, hE_sub x hzx⟩
  refine (iInf_le_of_le (E '' I) (iInf_le_of_le (hI.image E)
    (iInf₂_le (by rintro _ ⟨x, _, rfl⟩; exact hE_mem x) hJcov))).trans ?_
  rw [tsum_const_set, tsum_const_set]
  exact mul_le_mul_left (ENat.toENNReal_mono (Set.encard_image_le E I)) _

/-- **Pesin diameter lower bound for Carathéodory entropy**: if every `U ∈ 𝒰` is bounded with
`diam U ≤ δ` (`0 < δ`), then `h^B_{top}(Z, f, 2 * δ) ≤ openCoverCarathEntropy f Z 𝒰`. -/
theorem bowenCarathScaleEntropy_le_openCoverCarathEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ) :
    bowenCarathScaleEntropy f Z (2 * δ) ≤ openCoverCarathEntropy f Z 𝒰 :=
  threshold_mono fun s ↦ iSup_mono fun N ↦
    bowenCarathPremeasure_le_openCoverCarathPremeasure hδ hdiam (s : ℝ) N

/-- **Pesin Lebesgue-number upper bound for Carathéodory entropy**: if every open `δ`-ball lies in
some `U ∈ 𝒰`, then `openCoverCarathEntropy f Z 𝒰 ≤ h^B_{top}(Z, f, δ)`. -/
theorem openCoverCarathEntropy_le_bowenCarathScaleEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) :
    openCoverCarathEntropy f Z 𝒰 ≤ bowenCarathScaleEntropy f Z δ :=
  threshold_mono fun s ↦ iSup_mono fun N ↦
    openCoverCarathPremeasure_le_bowenCarathPremeasure hleb (s : ℝ) N

/-- **Pesin diameter lower bound for upper capacity entropy**: if every `U ∈ 𝒰` is bounded with
`diam U ≤ δ` (`0 < δ`), then `upperCapScaleEntropy f Z (2 * δ) ≤ openCoverUpperCapEntropy f Z 𝒰`. -/
theorem upperCapScaleEntropy_le_openCoverUpperCapEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ) :
    upperCapScaleEntropy f Z (2 * δ) ≤ openCoverUpperCapEntropy f Z 𝒰 :=
  threshold_mono fun s ↦ limsup_le_limsup (Eventually.of_forall fun N ↦
    capCarathPremeasure_le_openCoverCapPremeasure hδ hdiam (s : ℝ) N)

/-- **Pesin Lebesgue-number upper bound for upper capacity entropy**: if every open `δ`-ball lies
in some `U ∈ 𝒰`, then `openCoverUpperCapEntropy f Z 𝒰 ≤ upperCapScaleEntropy f Z δ`. -/
theorem openCoverUpperCapEntropy_le_upperCapScaleEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) :
    openCoverUpperCapEntropy f Z 𝒰 ≤ upperCapScaleEntropy f Z δ :=
  threshold_mono fun s ↦ limsup_le_limsup (Eventually.of_forall fun N ↦
    openCoverCapPremeasure_le_capCarathPremeasure hleb (s : ℝ) N)

/-- **Pesin diameter lower bound for lower capacity entropy**: if every `U ∈ 𝒰` is bounded with
`diam U ≤ δ` (`0 < δ`), then `lowerCapScaleEntropy f Z (2 * δ) ≤ openCoverLowerCapEntropy f Z 𝒰`. -/
theorem lowerCapScaleEntropy_le_openCoverLowerCapEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ δ) :
    lowerCapScaleEntropy f Z (2 * δ) ≤ openCoverLowerCapEntropy f Z 𝒰 :=
  threshold_mono fun s ↦ liminf_le_liminf (Eventually.of_forall fun N ↦
    capCarathPremeasure_le_openCoverCapPremeasure hδ hdiam (s : ℝ) N)

/-- **Pesin Lebesgue-number upper bound for lower capacity entropy**: if every open `δ`-ball lies
in some `U ∈ 𝒰`, then `openCoverLowerCapEntropy f Z 𝒰 ≤ lowerCapScaleEntropy f Z δ`. -/
theorem openCoverLowerCapEntropy_le_lowerCapScaleEntropy {f : X → X} {Z : Set X}
    {𝒰 : Set (Set X)} {δ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x δ ⊆ U) :
    openCoverLowerCapEntropy f Z 𝒰 ≤ lowerCapScaleEntropy f Z δ :=
  threshold_mono fun s ↦ liminf_le_liminf (Eventually.of_forall fun N ↦
    openCoverCapPremeasure_le_capCarathPremeasure hleb (s : ℝ) N)

end PesinSandwich

/-! ## Section 5: Pesin's Coincidence Theorem -/

section PesinCoincidence

private lemma dynSetCover_concat_mem {X : Type*} {f : X → X} {𝒰 : Set (Set X)} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {E₁ E₂ : Set X}
    (hE₁ : E₁ ∈ dynSetCover f 𝒰 m) (hE₂ : E₂ ∈ dynSetCover f 𝒰 n) :
    E₁ ∩ f^[m] ⁻¹' E₂ ∈ dynSetCover f 𝒰 (m + n) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₁
  obtain ⟨B, hB, rfl⟩ := mem_dynSetCover_succ_iff.mp hE₂
  rw [show m' + 1 + (n' + 1) = (m' + n' + 1) + 1 by omega, mem_dynSetCover_succ_iff]
  let D : Fin ((m' + n' + 1) + 1) → Set X := fun k ↦
    if hk : (k : ℕ) < m' + 1 then A ⟨k.val, hk⟩ else B ⟨k.val - (m' + 1), by omega⟩
  refine ⟨D, fun k ↦ by dsimp only [D]; split_ifs <;> [exact hA _; exact hB _], ?_⟩
  ext x; simp only [mem_inter_iff, mem_preimage, mem_iInter]
  refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · dsimp only [D]; split_ifs with hk
    · exact h1 ⟨k.val, hk⟩
    · rw [show f^[(k : ℕ)] x = f^[k.val - (m' + 1)] (f^[m' + 1] x) by
        rw [← Function.iterate_add_apply]; congr 1; omega]
      exact h2 ⟨k.val - (m' + 1), by omega⟩
  · have h' := h ⟨k.val, by omega⟩; dsimp only [D] at h'; simpa [k.isLt] using h'
  · have h' := h ⟨m' + 1 + k.val, by omega⟩
    dsimp only [D] at h'; simp only [show ¬ (m' + 1 + k.val < m' + 1) by omega, ↓reduceDIte] at h'
    rw [show f^[k.val] (f^[m' + 1] x) = f^[m' + 1 + k.val] x by
      rw [← Function.iterate_add_apply, add_comm]]
    simpa [show m' + 1 + k.val - (m' + 1) = k.val by omega] using h'

private lemma dynSetCover_truncate_of_le {X : Type*} {f : X → X} {𝒰 : Set (Set X)} {m n : ℕ}
    (hmn : m ≤ n) {E : Set X} (hE : E ∈ dynSetCover f 𝒰 n) :
    ∃ E' ∈ dynSetCover f 𝒰 m, E ⊆ E' := by
  cases m with
  | zero => exact ⟨Set.univ, by simp, subset_univ _⟩
  | succ m' =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
    let B : Fin (m' + 1) → Set X := fun k ↦ A ⟨k.val, by omega⟩
    refine ⟨⋂ k : Fin (m' + 1), f^[(k : ℕ)] ⁻¹' B k, ⟨B, fun k ↦ hA _, rfl⟩, fun x hx ↦ ?_⟩
    simp only [mem_iInter, mem_preimage] at hx ⊢; exact fun k ↦ hx ⟨k.val, by omega⟩

private lemma subcoverMincard_le_of_finset_cylinder_cover {X : Type*} {f : X → X} {Z : Set X}
    (hf_inv : MapsTo f Z Z) {𝒰 : Set (Set X)} {G : Finset (Set X × ℕ)}
    (hG_mem : ∀ p ∈ G, 1 ≤ p.2 ∧ p.1 ∈ dynSetCover f 𝒰 p.2)
    (hG_cov : Z ⊆ ⋃ p ∈ (G : Set (Set X × ℕ)), p.1)
    {s : ℝ} (hs0 : 0 ≤ s) (hG_sum : ∑ p ∈ G, Real.exp (-s * (p.2 : ℝ)) ≤ 1) :
    ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n →
      ((subcoverMincard Z (dynSetCover f 𝒰 n) : ℕ∞) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (s * ((n + M : ℕ) : ℝ))) := by
  classical
  let M : ℕ := G.sup Prod.snd
  have hle_M : ∀ p ∈ G, p.2 ≤ M := fun p hp ↦ Finset.le_sup (f := Prod.snd) hp
  have hbuild : ∀ n : ℕ, 1 ≤ n → ∃ H : Finset (Set X × ℕ),
      (∀ q ∈ H, n ≤ q.2 ∧ q.2 ≤ n + M ∧ q.1 ∈ dynSetCover f 𝒰 q.2) ∧
      (Z ⊆ ⋃ q ∈ (H : Set (Set X × ℕ)), q.1) ∧
      (∑ q ∈ H, Real.exp (-s * (q.2 : ℝ)) ≤ 1) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨G, fun p hp ↦ ⟨(hG_mem p hp).1, by have := hle_M p hp; omega, (hG_mem p hp).2⟩,
        hG_cov, hG_sum⟩
    | succ n hn ih =>
      obtain ⟨H, hH_mem, hH_cov, hH_sum⟩ := ih
      let H_keep := H.filter fun q ↦ n + 1 ≤ q.2
      let H_eq := H.filter fun q ↦ q.2 = n
      let H_ext := (H_eq ×ˢ G).image fun r ↦ (r.1.1 ∩ f^[r.1.2] ⁻¹' r.2.1, r.1.2 + r.2.2)
      refine ⟨H_keep ∪ H_ext, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_union.mp hq with hqk | hqe
        · have h1 := Finset.mem_filter.mp hqk
          exact ⟨h1.2, by have := (hH_mem q h1.1).2.1; omega, (hH_mem q h1.1).2.2⟩
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hqe
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab; have ha1 := Finset.mem_filter.mp ha
          have ha_eq : a.2 = n := ha1.2; have hb1 := hG_mem b hb
          have hb_pos : 1 ≤ b.2 := hb1.1; have hbM : b.2 ≤ M := hle_M b hb
          have ha_pos : 1 ≤ a.2 := by omega
          exact ⟨by dsimp only; omega, by dsimp only; omega,
            dynSetCover_concat_mem ha_pos hb_pos (hH_mem a ha1.1).2.2 hb1.2⟩
      · intro z hz
        obtain ⟨a, haH, hza⟩ := mem_iUnion₂.mp (hH_cov hz); have ha_len := (hH_mem a haH).1
        by_cases hgt : n + 1 ≤ a.2
        · exact mem_iUnion₂.mpr ⟨a, Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haH, hgt⟩)), hza⟩
        · have ha_eq : a.2 = n := by omega
          obtain ⟨b, hbG, hfzb⟩ := mem_iUnion₂.mp (hG_cov (hf_inv.iterate a.2 hz))
          exact mem_iUnion₂.mpr ⟨(a.1 ∩ f^[a.2] ⁻¹' b.1, a.2 + b.2), Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨haH, ha_eq⟩, hbG⟩, rfl⟩)), ⟨hza, hfzb⟩⟩
      · have hsplit : ∑ q ∈ H, Real.exp (-s * (q.2 : ℝ)) =
            (∑ q ∈ H_keep, Real.exp (-s * (q.2 : ℝ))) +
            (∑ q ∈ H_eq, Real.exp (-s * (q.2 : ℝ))) := by
          have hdisj : Disjoint H_keep H_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
          have hunion : H_keep ∪ H_eq = H := by
            ext q; simp only [H_keep, H_eq, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun h ↦ h.elim And.left And.left, fun hq ↦ ?_⟩
            have hqn : n ≤ q.2 := (hH_mem q hq).1
            by_cases hgt : n + 1 ≤ q.2
            · exact Or.inl ⟨hq, hgt⟩
            · exact Or.inr ⟨hq, by omega⟩
          rw [← hunion, Finset.sum_union hdisj]
        have hext_le : ∑ q ∈ H_ext, Real.exp (-s * (q.2 : ℝ)) ≤
            ∑ q ∈ H_eq, Real.exp (-s * (q.2 : ℝ)) := by
          calc ∑ q ∈ H_ext, Real.exp (-s * (q.2 : ℝ))
              ≤ ∑ r ∈ H_eq ×ˢ G, Real.exp (-s * ((r.1.2 + r.2.2 : ℕ) : ℝ)) :=
                Finset.sum_image_le_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
            _ = (∑ a ∈ H_eq, Real.exp (-s * (a.2 : ℝ))) *
                (∑ b ∈ G, Real.exp (-s * (b.2 : ℝ))) := by
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ ↦ by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
            _ ≤ (∑ a ∈ H_eq, Real.exp (-s * (a.2 : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hG_sum (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            _ = ∑ a ∈ H_eq, Real.exp (-s * (a.2 : ℝ)) := mul_one _
        have hunion_le : ∑ q ∈ H_keep ∪ H_ext, Real.exp (-s * (q.2 : ℝ)) ≤
            (∑ q ∈ H_keep, Real.exp (-s * (q.2 : ℝ))) +
            (∑ q ∈ H_ext, Real.exp (-s * (q.2 : ℝ))) := by
          linarith [Finset.sum_union_inter (s₁ := H_keep) (s₂ := H_ext)
              (f := fun q ↦ Real.exp (-s * (q.2 : ℝ))),
            Finset.sum_nonneg (s := H_keep ∩ H_ext)
              (f := fun q ↦ Real.exp (-s * (q.2 : ℝ))) fun _ _ ↦ (Real.exp_pos _).le]
        linarith
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨H, hH_mem, hH_cov, hH_sum⟩ := hbuild n hn
  choose! tr htr_mem htr_sub using fun q (hq : q ∈ H) ↦
    dynSetCover_truncate_of_le (hH_mem q hq).1 (hH_mem q hq).2.2
  have hsub_le : subcoverMincard Z (dynSetCover f 𝒰 n) ≤ (H.card : ℕ∞) :=
    (subcoverMincard_le_card (G := H.image tr)
      (fun _ hE ↦ let ⟨q, hq, heq⟩ := Finset.mem_image.mp hE; heq ▸ htr_mem q hq)
      (fun z hz ↦ let ⟨q, hq, hzq⟩ := mem_iUnion₂.mp (hH_cov hz)
        mem_iUnion₂.mpr ⟨tr q, Finset.mem_image_of_mem tr hq, htr_sub q hq hzq⟩)).trans
      (WithTop.coe_le_coe.mpr Finset.card_image_le)
  have h1 : (H.card : ℝ) * Real.exp (-s * ((n + M : ℕ) : ℝ)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun q hq ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hH_mem q hq).2.1) (neg_nonpos.mpr hs0))).trans
      hH_sum
  have hcard_le : (H.card : ℝ) ≤ Real.exp (s * ((n + M : ℕ) : ℝ)) := by
    calc (H.card : ℝ) = ((H.card : ℝ) * Real.exp (-s * ((n + M : ℕ) : ℝ))) *
            Real.exp (s * ((n + M : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (s * ((n + M : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (s * ((n + M : ℕ) : ℝ)) := one_mul _
  exact ((by exact_mod_cast hsub_le : ((subcoverMincard Z (dynSetCover f 𝒰 n) : ℕ∞) : ℝ≥0∞) ≤
      (H.card : ℝ≥0∞)).trans_eq (ENNReal.ofReal_natCast H.card).symm).trans
    (ENNReal.ofReal_le_ofReal hcard_le)

variable {X : Type*} [TopologicalSpace X]

/-- **Pesin's Coincidence Theorem (zero potential)**: for continuous `f`, compact nonempty
`f`-invariant `Z`, and an open cover `𝒰` of `Z`, the open-cover Carathéodory entropy coincides with
the Adler–Konheim–McAndrew cover entropy. -/
theorem openCoverCarathEntropy_eq_akmCoverEntropy {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hZ_ne : Z.Nonempty) (hf_inv : MapsTo f Z Z)
    {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover Z 𝒰) :
    openCoverCarathEntropy f Z 𝒰 = (akmCoverEntropy f Z 𝒰).toENNReal := by
  classical
  refine le_antisymm
    ((openCoverCarathEntropy_le_openCoverLowerCapEntropy f Z 𝒰).trans_eq
      (openCoverLowerCapEntropy_eq_akmCoverEntropy hZ_ne hf_inv 𝒰)) ?_
  refine le_iInf₂ fun s hs0 ↦ ?_
  have hpre1 : openCoverCarathPremeasure f Z 𝒰 (s : ℝ) 1 < 1 := by
    refine (le_iSup (fun N ↦ openCoverCarathPremeasure f Z 𝒰 (s : ℝ) N) 1).trans_lt ?_
    change openCoverCarathMeasure f Z 𝒰 (s : ℝ) < 1; rw [hs0]; exact zero_lt_one
  rw [openCoverCarathPremeasure_def] at hpre1; simp only [iInf_lt_iff] at hpre1
  obtain ⟨I, _, hI_mem, hI_cov, hI_sum⟩ := hpre1
  obtain ⟨t, htI, ht_fin, ht_cov⟩ := hZ_comp.elim_finite_subcover_image
    (fun p hp ↦ isOpen_mem_dynSetCover hf_cont h𝒰.1 p.2 (hI_mem p hp).2) hI_cov
  let G : Finset (Set X × ℕ) := ht_fin.toFinset
  have hG_sub : (G : Set (Set X × ℕ)) ⊆ I := by simpa [G] using htI
  have hG_sum_enn : ∑ p ∈ G, ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.2 : ℝ))) ≤ 1 := by
    have h1 : (∑ p ∈ G, ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.2 : ℝ)))) =
        ∑' p : (G : Set (Set X × ℕ)), ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))) := by
      rw [tsum_fintype, ← Finset.sum_coe_sort G fun p ↦
        ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.2 : ℝ)))]; rfl
    rw [h1]
    exact (tsum_comp_le_tsum_of_injective (Set.inclusion_injective hG_sub)
      (fun p : I ↦ ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ))))).trans hI_sum.le
  have hG_sum : ∑ p ∈ G, Real.exp (-(s : ℝ) * (p.2 : ℝ)) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ENNReal.ofReal_one]
      exact hG_sum_enn
  obtain ⟨M, hM⟩ := subcoverMincard_le_of_finset_cylinder_cover hf_inv
    (fun p hp ↦ hI_mem p (hG_sub hp)) (by simpa [G] using ht_cov) s.coe_nonneg hG_sum
  have hev : ∀ᶠ n : ℕ in atTop,
      ((subcoverMincard Z (dynSetCover f 𝒰 n) : ℕ∞) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp ((s : ℝ) * (M : ℝ))) *
          EReal.exp (((s : ℝ) : EReal) * (n : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (hM n hn).trans_eq ?_
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; push_cast; ring
  have hgr : akmCoverEntropy f Z 𝒰 ≤ ((s : ℝ) : EReal) := by
    rw [akmCoverEntropy_def]
    exact (expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev).trans_eq expGrowthSup_exp
  exact (EReal.toENNReal_le_toENNReal hgr).trans_eq (by simp)

/-- **Pesin's Coincidence Theorem (three-way equality)**: for continuous `f`, compact nonempty
`f`-invariant `Z`, and an open cover `𝒰` of `Z`,
`openCoverCarathEntropy = openCoverLowerCapEntropy = openCoverUpperCapEntropy`. -/
theorem openCoverCarathEntropy_eq_capEntropies {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hZ_ne : Z.Nonempty) (hf_inv : MapsTo f Z Z)
    {𝒰 : Set (Set X)} (h𝒰 : IsOpenCover Z 𝒰) :
    openCoverCarathEntropy f Z 𝒰 = openCoverLowerCapEntropy f Z 𝒰 ∧
      openCoverLowerCapEntropy f Z 𝒰 = openCoverUpperCapEntropy f Z 𝒰 := by
  rw [openCoverCarathEntropy_eq_akmCoverEntropy hf_cont hZ_comp hZ_ne hf_inv h𝒰,
    openCoverLowerCapEntropy_eq_akmCoverEntropy hZ_ne hf_inv 𝒰,
    openCoverUpperCapEntropy_eq_akmCoverEntropy f hZ_ne 𝒰]
  exact ⟨rfl, rfl⟩

end PesinCoincidence

/-! ## Section 6: Nontrivial Witnesses -/

section NontrivialWitnesses

/-- On any totally bounded pseudometric space (for instance `[0, 1] ⊆ ℝ`), the identity map has
zero Bowen Carathéodory scale entropy at every positive scale `ε > 0`. -/
theorem bowenCarathScaleEntropy_id_eq_zero {X : Type*} [PseudoMetricSpace X] {Z : Set X}
    (hZ_tb : TotallyBounded Z) {ε : ℝ} (hε : 0 < ε) :
    bowenCarathScaleEntropy (id : X → X) Z ε = 0 := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne; · simp
  refine nonpos_iff_eq_zero.mp ?_
  have hle : expGrowthSup (fun n ↦ (metricSpanMincard (id : X → X) Z n ε : ℝ≥0∞)) ≤ 0 := by
    rw [← coverEntropy_eq_zero_of_isometry hZ_ne hZ_tb isometry_id, coverEntropy_eq_sSup_metricSpan]
    exact le_sSup ⟨ε, hε, rfl⟩
  exact (bowenCarathScaleEntropy_le_expGrowthSup_metricSpan id hZ_ne ε).trans
    ((EReal.toENNReal_le_toENNReal hle).trans_eq (by simp))

/-- On the one-sided full shift over `Bool` equipped with `Dynamics.oneSidedShiftMetricSpace Bool`,
the Bowen Carathéodory scale entropy at scale `ε = 1 / 2` is strictly positive (`≥ log 2`). -/
theorem bowenCarathScaleEntropy_oneSidedShift_bool_pos :
    let _ := oneSidedShiftMetricSpace Bool
    0 < bowenCarathScaleEntropy (oneSidedShift (A := Bool)) Set.univ (1 / 2) := by
  let _ := oneSidedShiftMetricSpace Bool
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hμ₀_sing : ∀ b : Bool, μ₀ {b} = (1 / 2 : ℝ≥0∞) := fun b ↦ by cases b <;> simp [μ₀]
  have hball_le : ∀ n ≥ 0, ∀ x : ℕ → Bool,
      (bowenBall (oneSidedShift (A := Bool)) n x (1 / 2) ∩ Set.univ).Nonempty →
        μ (bowenBall (oneSidedShift (A := Bool)) n x (1 / 2)) ≤
          1 * ENNReal.ofReal (Real.exp (-(Real.log 2) * (n : ℝ))) := fun n _ x _ ↦ by
    have hsub : bowenBall (oneSidedShift (A := Bool)) n x (1 / 2) ⊆
        Set.pi (Finset.range n : Set ℕ) (fun k ↦ ({x k} : Set Bool)) := by
      intro y hy k hk; have hdist := hy k (Finset.mem_range.mp hk)
      change y k = x k; by_contra hne
      have hne_s : (oneSidedShift (A := Bool))^[k] y ≠ (oneSidedShift (A := Bool))^[k] x :=
        fun heq ↦ hne (by simpa [oneSidedShift_iterate_apply] using congrFun heq 0)
      have hfd : PiNat.firstDiff ((oneSidedShift (A := Bool))^[k] y)
          ((oneSidedShift (A := Bool))^[k] x) = 0 := by
        by_contra hpos; exact hne (by simpa [oneSidedShift_iterate_apply] using
          PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
      linarith [show dist ((oneSidedShift (A := Bool))^[k] y)
        ((oneSidedShift (A := Bool))^[k] x) = 1 by rw [PiNat.dist_eq_of_ne hne_s, hfd, pow_zero]]
    have hmeas_cyl : μ (Set.pi (Finset.range n : Set ℕ) (fun k ↦ ({x k} : Set Bool))) =
        (1 / 2 : ℝ≥0∞) ^ n := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ₀) (s := Finset.range n)
        (fun k _ ↦ measurableSet_singleton (x k))]; simp [hμ₀_sing]
    refine (measure_mono hsub).trans (hmeas_cyl.trans_le ?_)
    have hexp_eq : Real.exp (-(Real.log 2) * (n : ℝ)) = (1 / 2 : ℝ) ^ n := by
      rw [show -(Real.log 2) * (n : ℝ) = (n : ℝ) * (-Real.log 2) by ring,
        Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [one_mul, hexp_eq, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  let s₀ : ℝ≥0 := ⟨Real.log 2, Real.log_nonneg one_le_two⟩
  have hs₀_pos : (0 : ℝ≥0∞) < (s₀ : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (show (0 : ℝ≥0) < s₀ from Real.log_pos one_lt_two)
  exact hs₀_pos.trans_le (bowenCarathScaleEntropy_ge_of_measure_bowenBall_le (by simp [μ])
    one_ne_zero one_ne_top hball_le)

end NontrivialWitnesses

end Dynamics
