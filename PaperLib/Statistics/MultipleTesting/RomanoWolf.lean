/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.MultipleTesting.EValue
public import TauCeti.Probability.Quantile

/-!
# Generalized Familywise Error Rate (`k-FWER`) and Romano–Wolf Step-Down Procedure

Reusable multiple testing theory for the generalized familywise error rate (`k-FWER`),
subset `k`-th largest order statistics via `Statistics.descOrderStat`, and the Romano–Wolf (2007)
step-down multiple testing procedure. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized familywise error rate (`k-FWER`)**: `Statistics.kFWER`, with
   nonnegativity, unit upper bound under a probability measure, vanishing when
   `#(trueNulls H μ) < k`, monotonicity in the rejection set and antitone dependence in `k`, and the
   identity `kFWER H μ 1 R = fwer H μ R` connecting to `Statistics.fwer`.
2. **Subset `k`-th largest order statistic API on `Statistics.descOrderStat`**: counting
   characterizations `descOrderStat_subtype_le_iff_card_lt` and
   `lt_descOrderStat_subtype_iff_card_ge`, subset monotonicity `descOrderStat_subtype_mono`,
   measurability `measurable_descOrderStat_subtype`, and pushforward quantile monotonicity
   `quantile_map_descOrderStat_subtype_mono` and `quantile_map_descOrderStat_subtype_id_mono`.
3. **Romano–Wolf (2007) Algorithm 2.1 step-down procedure**: `Statistics.romanoWolfStepThreshold`,
   `Statistics.romanoWolfLoop`, and `Statistics.romanoWolfRejectionSet`, measurability
   `measurable_romanoWolfRejectionSet`, the deterministic Theorem 2.1 key implication
   `romanoWolf_false_rejections_imp_lt_descOrderStat`, the finite-sample `k-FWER` upper bound
   `kFWER_romanoWolfRejectionSet_le`, and a quantile-calibrated `k-FWER ≤ α` corollary
   `kFWER_romanoWolfRejectionSet_le_of_cdf_le`.
4. **Non-vacuity concrete witness**: an explicit multi-round step-down witness on `Fin 3` with
   `k = 2` (`romanoWolfWitness_stepDown`).

## Main definitions

- `Statistics.kFWER`: generalized familywise error rate (`k-FWER`).
- `Statistics.romanoWolfStepThreshold`, `Statistics.romanoWolfLoop`,
  `Statistics.romanoWolfRejectionSet`: step-down critical value threshold, loop, and final
  rejection set for Romano–Wolf (2007) Algorithm 2.1.

## Main results

- `Statistics.kFWER_def`, `Statistics.kFWER_nonneg`, `Statistics.kFWER_le_one`,
  `Statistics.kFWER_zero`, `Statistics.kFWER_anti_left`, `Statistics.kFWER_mono_rejectionSet`,
  `Statistics.kFWER_eq_zero_of_card_trueNulls_lt`, `Statistics.kFWER_one_eq_fwer`.
- `Statistics.descOrderStat_subtype_le_iff_card_lt`,
  `Statistics.lt_descOrderStat_subtype_iff_card_ge`,
  `Statistics.descOrderStat_subtype_mono`, `Statistics.measurable_descOrderStat_subtype`,
  `Statistics.quantile_map_descOrderStat_subtype_mono`,
  `Statistics.quantile_map_descOrderStat_subtype_id_mono`.
- `Statistics.romanoWolfStepThreshold_def`, `Statistics.le_romanoWolfStepThreshold_of_mem`,
  `Statistics.romanoWolfRejectionSet_def`, `Statistics.measurable_romanoWolfRejectionSet`,
  `Statistics.romanoWolf_false_rejections_imp_lt_descOrderStat`,
  `Statistics.kFWER_romanoWolfRejectionSet_le`,
  `Statistics.kFWER_romanoWolfRejectionSet_le_of_cdf_le`,
  `Statistics.kFWER_romanoWolfRejectionSet_quantile_le`.
- `Statistics.romanoWolfWitness_stepDown`.

## References

- E. L. Lehmann and J. P. Romano, *Generalizations of the familywise error rate*, Ann. Statist.
  **33** (2005), no. 3, 1138–1154, `doi:10.1214/009053605000000084`.
- J. P. Romano and M. Wolf, *Control of generalized error rates in multiple testing*, Ann. Statist.
  **35** (2007), no. 4, 1378–1408, `doi:10.1214/009053606000001622`.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, New York,
  2005, `doi:10.1007/0-387-27605-x`.
* Damian Kozbur, *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with
  Discussion of Applications to Multiple Testing*, arXiv:2107.10766 (2021) (source licensed
  under CC BY 4.0).

## Tags

multiple testing, familywise error rate, k-FWER, Romano-Wolf procedure, step-down procedure,
order statistics
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Generalized familywise error rate (`k-FWER`) -/

section kFWER

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- The generalized familywise error rate (`k-FWER`) of a rejection rule `R : 𝒳 → Finset ι`
under null family `H` and measure `μ`: the probability that at least `k` true null hypotheses are
rejected. -/
@[expose]
noncomputable def kFWER (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ)
    (R : 𝒳 → Finset ι) : ℝ :=
  μ.real {x | k ≤ falseDiscoveries H μ (R x)}

/-- Definitional equality for `kFWER`. -/
theorem kFWER_def (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (R : 𝒳 → Finset ι) :
    kFWER H μ k R = μ.real {x | k ≤ falseDiscoveries H μ (R x)} := by
  dsimp only [kFWER]

/-- `kFWER` is nonnegative. -/
theorem kFWER_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (R : 𝒳 → Finset ι) :
    0 ≤ kFWER H μ k R :=
  measureReal_nonneg

/-- Under a probability measure, `kFWER` is bounded above by `1`. -/
theorem kFWER_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (k : ℕ) (R : 𝒳 → Finset ι) : kFWER H μ k R ≤ 1 := by
  rw [kFWER_def]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- At `k = 0`, `kFWER` equals `1` under a probability measure. -/
@[simp]
theorem kFWER_zero (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (R : 𝒳 → Finset ι) : kFWER H μ 0 R = 1 := by
  have huniv : {x | 0 ≤ falseDiscoveries H μ (R x)} = Set.univ := by
    ext x; simp
  rw [kFWER_def, huniv, probReal_univ]

/-- `kFWER` is antitone in the threshold `k`. -/
theorem kFWER_anti_left (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (R : 𝒳 → Finset ι) :
    kFWER H μ k₂ R ≤ kFWER H μ k₁ R := by
  rw [kFWER_def, kFWER_def]
  exact measureReal_mono fun _ hx ↦ hk.trans hx

/-- `kFWER` is monotone in the rejection set. -/
theorem kFWER_mono_rejectionSet (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (k : ℕ) {R₁ R₂ : 𝒳 → Finset ι} (hR : ∀ x, R₁ x ⊆ R₂ x) :
    kFWER H μ k R₁ ≤ kFWER H μ k R₂ := by
  rw [kFWER_def, kFWER_def]
  exact measureReal_mono fun x hx ↦ hx.trans (falseDiscoveries_mono H μ (hR x))

/-- When strictly fewer than `k` null hypotheses are true, `kFWER` vanishes identically. -/
theorem kFWER_eq_zero_of_card_trueNulls_lt (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    {k : ℕ} (hk : #(trueNulls H μ) < k) (R : 𝒳 → Finset ι) :
    kFWER H μ k R = 0 := by
  have hempty : {x | k ≤ falseDiscoveries H μ (R x)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hle : falseDiscoveries H μ (R x) ≤ #(trueNulls H μ) := by
      rw [falseDiscoveries_def]
      exact Finset.card_le_card Finset.inter_subset_right
    exact hle.trans_lt hk
  rw [kFWER_def, hempty, measureReal_empty]

/-- `kFWER` at `k = 1` coincides with `fwer`. -/
@[simp]
theorem kFWER_one_eq_fwer (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (R : 𝒳 → Finset ι) :
    kFWER H μ 1 R = fwer H μ R := by
  rw [kFWER_def, fwer_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, falseDiscoveries_def, Nat.one_le_iff_ne_zero, ne_eq,
    Finset.card_eq_zero, Finset.ne_empty_iff_nonempty]

end kFWER

/-! ### Subset `k`-th largest order statistic API on `Statistics.descOrderStat` -/

section DescOrderStatSubtype

variable {ι : Type*}

private lemma card_filter_subtype_eq {ι : Type*} (K : Finset ι) (p : ι → Prop)
    [DecidablePred p] :
    #(Finset.univ.filter fun i : K ↦ p i.val) = #(K.filter p) :=
  Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

/-- Strict counting characterization of `Statistics.descOrderStat` restricted to a subset `K`:
for `1 ≤ k ≤ #K`, `t < descOrderStat (fun i : K ↦ T i.1) k` if and only if at least `k` entries
of `T` on `K` strictly exceed `t`. -/
theorem lt_descOrderStat_subtype_iff_card_ge (K : Finset ι) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ #K)
    (T : ι → ℝ) (t : ℝ) :
    t < descOrderStat (fun i : K ↦ T i.val) k ↔ k ≤ #(K.filter fun i ↦ t < T i) := by
  classical
  have hk₂' : k ≤ Fintype.card K := by simpa using hk₂
  constructor
  · intro hlt
    have hcard :
        k ≤ #(Finset.univ.filter fun i : K ↦ descOrderStat (fun j : K ↦ T j.val) k ≤ T i.val) :=
      (le_descOrderStat_iff_card_ge (fun i : K ↦ T i.val) hk₁ hk₂' _).mp le_rfl
    have hsub :
        (Finset.univ.filter fun i : K ↦ descOrderStat (fun j : K ↦ T j.val) k ≤ T i.val) ⊆
          Finset.univ.filter fun i : K ↦ t < T i.val := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt.trans_le (Finset.mem_filter.mp hi).2⟩
    exact (hcard.trans (Finset.card_le_card hsub)).trans_eq (card_filter_subtype_eq K (t < T ·))
  · intro hcard
    let F := K.filter fun i ↦ t < T i
    have hFne : F.Nonempty := Finset.card_pos.mp (hk₁.trans hcard)
    let d : ℝ := F.inf' hFne T
    have htd : t < d := (Finset.lt_inf'_iff hFne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hF_sub : F ⊆ K.filter fun i ↦ d ≤ T i := fun i hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, Finset.inf'_le T hi⟩
    have hd_le : d ≤ descOrderStat (fun i : K ↦ T i.val) k :=
      (le_descOrderStat_iff_card_ge (fun i : K ↦ T i.val) hk₁ hk₂' d).mpr
        ((hcard.trans (Finset.card_le_card hF_sub)).trans_eq
          (card_filter_subtype_eq K (d ≤ T ·)).symm)
    exact htd.trans_le hd_le

/-- Counting characterization of `Statistics.descOrderStat` restricted to a subset `K`: for
`1 ≤ k ≤ #K`, `descOrderStat (fun i : K ↦ T i.1) k ≤ t` if and only if strictly fewer than `k`
entries of `T` on `K` exceed `t`. -/
theorem descOrderStat_subtype_le_iff_card_lt (K : Finset ι) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ #K)
    (T : ι → ℝ) (t : ℝ) :
    descOrderStat (fun i : K ↦ T i.val) k ≤ t ↔ #(K.filter fun i ↦ t < T i) < k := by
  classical
  rw [← not_lt, lt_descOrderStat_subtype_iff_card_ge K hk₁ hk₂ T t, not_le]

/-- Subset monotonicity of `Statistics.descOrderStat` when `1 ≤ k ≤ #K₁`. -/
theorem descOrderStat_subtype_mono {K₁ K₂ : Finset ι} (hK : K₁ ⊆ K₂) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ #K₁) (T : ι → ℝ) :
    descOrderStat (fun i : K₁ ↦ T i.val) k ≤ descOrderStat (fun i : K₂ ↦ T i.val) k := by
  classical
  have hk₂' : k ≤ #K₂ := hk₂.trans (Finset.card_le_card hK)
  by_contra hlt
  rw [not_le] at hlt
  have hcard1 : k ≤ #(K₁.filter fun i ↦ descOrderStat (fun j : K₂ ↦ T j.val) k < T i) :=
    (lt_descOrderStat_subtype_iff_card_ge K₁ hk₁ hk₂ T _).mp hlt
  have hcard2 : #(K₂.filter fun i ↦ descOrderStat (fun j : K₂ ↦ T j.val) k < T i) < k :=
    (descOrderStat_subtype_le_iff_card_lt K₂ hk₁ hk₂' T _).mp le_rfl
  have hsub :
      K₁.filter (fun i ↦ descOrderStat (fun j : K₂ ↦ T j.val) k < T i) ⊆
        K₂.filter (fun i ↦ descOrderStat (fun j : K₂ ↦ T j.val) k < T i) :=
    Finset.filter_subset_filter _ hK
  have hle := Finset.card_le_card hsub
  omega

/-- Borel measurability of `fun T : ι → ℝ ↦ descOrderStat (fun i : K ↦ T i.1) k`. -/
@[fun_prop]
theorem measurable_descOrderStat_subtype (K : Finset ι) (k : ℕ) :
    Measurable (fun T : ι → ℝ ↦ descOrderStat (fun i : K ↦ T i.val) k) := by
  classical
  by_cases h : 1 ≤ k ∧ k ≤ #K
  · have h1 : 1 ≤ k := h.1
    have h2 : k ≤ Fintype.card K := by simpa using h.2
    refine measurable_of_Ici fun c ↦ ?_
    have hpre : (fun T : ι → ℝ ↦ descOrderStat (fun i : K ↦ T i.val) k) ⁻¹' Set.Ici c =
        {T : ι → ℝ | k ≤ ∑ i : K, if c ≤ T i.val then (1 : ℕ) else 0} := by
      ext T
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
        le_descOrderStat_iff_card_ge (fun i : K ↦ T i.val) h1 h2 c, Finset.card_filter]
    rw [hpre]
    refine measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i.val))
      measurable_const measurable_const
  · have hk' : ¬ (1 ≤ k ∧ k ≤ Fintype.card K) := by simpa using h
    have heq : (fun T : ι → ℝ ↦ descOrderStat (fun i : K ↦ T i.val) k) = fun _ ↦ 0 := by
      ext T
      rw [descOrderStat_def, dite_eq_right hk']
      rfl
    rw [heq]
    exact measurable_const

/-- Pushforward quantile monotonicity for `Statistics.descOrderStat` restricted to a subset with
respect to subset inclusion `K₁ ⊆ K₂` (for any probability measure `ν` on `Ω` and measurable
statistic vector `T : Ω → ι → ℝ`). -/
theorem quantile_map_descOrderStat_subtype_mono {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {K₁ K₂ : Finset ι} (hK : K₁ ⊆ K₂) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ #K₁) {T : Ω → ι → ℝ} (hT : Measurable T) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    (ν.map fun x ↦ descOrderStat (fun i : K₁ ↦ T x i.val) k).quantile u ≤
      (ν.map fun x ↦ descOrderStat (fun i : K₂ ↦ T x i.val) k).quantile u := by
  have hm₁ : Measurable fun x ↦ descOrderStat (fun i : K₁ ↦ T x i.val) k :=
    (measurable_descOrderStat_subtype K₁ k).comp hT
  have hm₂ : Measurable fun x ↦ descOrderStat (fun i : K₂ ↦ T x i.val) k :=
    (measurable_descOrderStat_subtype K₂ k).comp hT
  refine (Measure.cdf_le_iff_quantile_le
    (ν.map fun x ↦ descOrderStat (fun i : K₁ ↦ T x i.val) k)
    (ν.map fun x ↦ descOrderStat (fun i : K₂ ↦ T x i.val) k)).mp ?_ u hu₀ hu₁
  intro t
  rw [Measure.cdf_map ν _ hm₁.aemeasurable t, Measure.cdf_map ν _ hm₂.aemeasurable t]
  refine measureReal_mono fun x hx ↦ ?_
  exact (descOrderStat_subtype_mono hK hk₁ hk₂ (T x)).trans hx

/-- Specialized pushforward quantile monotonicity for `Statistics.descOrderStat` restricted to a
subset on `ι → ℝ`. -/
theorem quantile_map_descOrderStat_subtype_id_mono (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {K₁ K₂ : Finset ι} (hK : K₁ ⊆ K₂) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ #K₁) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    (ν.map fun T ↦ descOrderStat (fun i : K₁ ↦ T i.val) k).quantile u ≤
      (ν.map fun T ↦ descOrderStat (fun i : K₂ ↦ T i.val) k).quantile u :=
  quantile_map_descOrderStat_subtype_mono ν hK hk₁ hk₂ measurable_id hu₀ hu₁

end DescOrderStatSubtype

/-! ### Romano–Wolf (2007) Algorithm 2.1 step-down rejection procedure -/

section RomanoWolf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step-down critical value threshold at current rejection set `R` for `k`-FWER control:
`max_{M ⊆ R, |M| = k - 1} c((Finset.univ \ R) ∪ M)` when `k ≤ #R`, and `c Finset.univ` otherwise. -/
@[expose]
noncomputable def romanoWolfStepThreshold (k : ℕ) (c : Finset ι → ℝ) (R : Finset ι) : ℝ :=
  if h : k ≤ #R then
    ((R.powersetCard (k - 1)).image fun M ↦ c ((Finset.univ \ R) ∪ M)).sup'
      (Finset.Nonempty.image
        (Finset.powersetCard_nonempty.mpr ((Nat.sub_le k 1).trans h)) _) id
  else c Finset.univ

/-- Definitional equality for `romanoWolfStepThreshold`. -/
theorem romanoWolfStepThreshold_def (k : ℕ) (c : Finset ι → ℝ) (R : Finset ι) :
    romanoWolfStepThreshold k c R =
      if h : k ≤ #R then
        ((R.powersetCard (k - 1)).image fun M ↦ c ((Finset.univ \ R) ∪ M)).sup'
          (Finset.Nonempty.image
            (Finset.powersetCard_nonempty.mpr ((Nat.sub_le k 1).trans h)) _) id
      else c Finset.univ := by
  dsimp only [romanoWolfStepThreshold]

/-- Every `(k - 1)`-element subset `M ⊆ R` gives a lower bound on `romanoWolfStepThreshold k c R`
when `k ≤ #R`. -/
theorem le_romanoWolfStepThreshold_of_mem {k : ℕ} {c : Finset ι → ℝ} {R M : Finset ι}
    (hkR : k ≤ #R) (hMR : M ⊆ R) (hMcard : #M = k - 1) :
    c ((Finset.univ \ R) ∪ M) ≤ romanoWolfStepThreshold k c R := by
  rw [romanoWolfStepThreshold_def]
  simp only [hkR, ↓reduceDIte]
  have hmem : c ((Finset.univ \ R) ∪ M) ∈
      (R.powersetCard (k - 1)).image fun M ↦ c ((Finset.univ \ R) ∪ M) :=
    Finset.mem_image.mpr ⟨M, Finset.mem_powersetCard.mpr ⟨hMR, hMcard⟩, rfl⟩
  exact Finset.le_sup' (f := id) hmem

private lemma sdiff_union_ssubset {R R_new : Finset ι} (hsub : R_new ⊆ Finset.univ \ R)
    (hne : R_new.Nonempty) : Finset.univ \ (R ∪ R_new) ⊂ Finset.univ \ R := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left, ?_⟩
  obtain ⟨i, hi⟩ := hne
  intro heq
  have hi1 : i ∈ Finset.univ \ (R ∪ R_new) := heq ▸ hsub hi
  rw [Finset.mem_sdiff, Finset.mem_union] at hi1
  exact hi1.2 (Or.inr hi)

/-- Iterative step-down loop for Romano–Wolf (2007) Algorithm 2.1 starting from a rejection set `R`
satisfying `k ≤ #R`. -/
@[expose]
noncomputable def romanoWolfLoop (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ) (R : Finset ι) :
    Finset ι :=
  if k ≤ #R then
    let A := Finset.univ \ R
    let d := romanoWolfStepThreshold k c R
    let R_new := A.filter fun i ↦ d < T i
    if R_new.Nonempty then
      romanoWolfLoop k T c (R ∪ R_new)
    else R
  else R
termination_by #(Finset.univ \ R)
decreasing_by
  exact Finset.card_lt_card (sdiff_union_ssubset (Finset.filter_subset _ _) ‹R_new.Nonempty›)

/-- The Romano–Wolf (2007) Algorithm 2.1 step-down rejection set for `k`-FWER control given test
statistics `T : ι → ℝ` and critical-value function `c : Finset ι → ℝ`. -/
@[expose]
noncomputable def romanoWolfRejectionSet (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ) : Finset ι :=
  let R₁ := Finset.univ.filter fun i ↦ c Finset.univ < T i
  if #R₁ < k then R₁ else romanoWolfLoop k T c R₁

/-- Definitional equality for `romanoWolfRejectionSet`. -/
theorem romanoWolfRejectionSet_def (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ) :
    romanoWolfRejectionSet k T c =
      let R₁ := Finset.univ.filter fun i ↦ c Finset.univ < T i
      if #R₁ < k then R₁ else romanoWolfLoop k T c R₁ := by
  dsimp only [romanoWolfRejectionSet]

/-- Single step of the Romano–Wolf step-down loop. -/
private noncomputable def romanoWolfStep (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ)
    (R : Finset ι) : Finset ι :=
  if k ≤ #R then
    let R_new := (Finset.univ \ R).filter fun i ↦ romanoWolfStepThreshold k c R < T i
    if R_new.Nonempty then R ∪ R_new else R
  else R

private lemma iterate_eq_of_fixed {α : Type*} (f : α → α) {x : α} (hx : f x = x) :
    ∀ m : ℕ, f^[m] x = x
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_eq_of_fixed f hx m, hx]

/-- Unfolding `romanoWolfLoop` as a finite iterate of `romanoWolfStep`. -/
private theorem romanoWolfLoop_eq_iterate (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ) :
    ∀ n : ℕ, ∀ R : Finset ι, #(Finset.univ \ R) ≤ n →
      romanoWolfLoop k T c R = (romanoWolfStep k T c)^[n] R := by
  intro n
  induction n with
  | zero =>
    intro R h0
    have hempty : Finset.univ \ R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    rw [romanoWolfLoop, Function.iterate_zero, id_eq]
    simp [hempty]
  | succ n ih =>
    intro R hn
    rw [Function.iterate_succ_apply, romanoWolfLoop]
    by_cases hk : k ≤ #R
    · let R_new := (Finset.univ \ R).filter fun i ↦ romanoWolfStepThreshold k c R < T i
      by_cases hne : R_new.Nonempty
      · have hssub : Finset.univ \ (R ∪ R_new) ⊂ Finset.univ \ R :=
          sdiff_union_ssubset (Finset.filter_subset _ _) hne
        have hstep : romanoWolfStep k T c R = R ∪ R_new := by
          simp only [romanoWolfStep, R_new, hk, hne, ↓reduceIte]
        rw [hstep]
        change (if k ≤ #R then if R_new.Nonempty then
            romanoWolfLoop k T c (R ∪ R_new) else R else R) =
            (romanoWolfStep k T c)^[n] (R ∪ R_new)
        simp only [hk, hne, ↓reduceIte]
        exact ih (R ∪ R_new) (Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hn))
      · have hstep : romanoWolfStep k T c R = R := by
          simp only [romanoWolfStep, R_new, hk, hne, ↓reduceIte]
        rw [hstep, iterate_eq_of_fixed _ hstep n]
        simp [R_new, hk, hne]
    · have hstep : romanoWolfStep k T c R = R := by
        simp only [romanoWolfStep, hk, ↓reduceIte]
      rw [hstep, iterate_eq_of_fixed _ hstep n]
      simp [hk]

/-- Measurability of a single Romano–Wolf step-down threshold. -/
private theorem measurable_romanoWolfStepThreshold {𝒳 : Type*} [MeasurableSpace 𝒳]
    (k : ℕ) {c : 𝒳 → Finset ι → ℝ} (hc : ∀ K, Measurable (c · K))
    {R : 𝒳 → Finset ι} (hR : Measurable R) :
    Measurable fun x ↦ romanoWolfStepThreshold k (c x) (R x) := by
  intro s hs
  have h_eq : (fun x ↦ romanoWolfStepThreshold k (c x) (R x)) ⁻¹' s =
      ⋃ S : Finset ι,
        ({x | R x = S} ∩ {x | romanoWolfStepThreshold k (c x) S ∈ s}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨R x, rfl, hx⟩, fun ⟨_S, hS, hx⟩ ↦ hS ▸ hx⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun S ↦ ?_
  refine (measurableSet_eq_fun hR measurable_const).inter ?_
  have hS_meas : Measurable fun x ↦ romanoWolfStepThreshold k (c x) S := by
    by_cases h : k ≤ #S
    · have hsup :
          (fun x ↦ romanoWolfStepThreshold k (c x) S) =
            (S.powersetCard (k - 1)).sup'
              (Finset.powersetCard_nonempty.mpr ((Nat.sub_le k 1).trans h))
              (fun M x ↦ c x ((Finset.univ \ S) ∪ M)) := by
        funext x
        rw [romanoWolfStepThreshold_def]
        simp only [h, ↓reduceDIte, Finset.sup'_image, Finset.sup'_apply]
        rfl
      rw [hsup]
      exact Finset.measurable_sup' _ fun M _ ↦ hc ((Finset.univ \ S) ∪ M)
    · have hconst :
          (fun x ↦ romanoWolfStepThreshold k (c x) S) = fun x ↦ c x Finset.univ := by
        funext x
        rw [romanoWolfStepThreshold_def]
        simp only [h, ↓reduceDIte]
      rw [hconst]
      exact hc Finset.univ
  exact hS_meas hs

/-- Measurability of a single Romano–Wolf step-down update `romanoWolfStep`. -/
private theorem measurable_romanoWolfStep {𝒳 : Type*} [MeasurableSpace 𝒳]
    (k : ℕ) {T : 𝒳 → ι → ℝ} (hT : Measurable T)
    {c : 𝒳 → Finset ι → ℝ} (hc : ∀ K, Measurable (c · K))
    {R : 𝒳 → Finset ι} (hR : Measurable R) :
    Measurable fun x ↦ romanoWolfStep k (T x) (c x) (R x) := by
  have hthresh : Measurable fun x ↦ romanoWolfStepThreshold k (c x) (R x) :=
    measurable_romanoWolfStepThreshold k hc hR
  let R_new : 𝒳 → Finset ι := fun x ↦
    (Finset.univ \ R x).filter fun i ↦ romanoWolfStepThreshold k (c x) (R x) < T x i
  have hR_new : Measurable R_new := by
    rw [measurable_finset_iff]
    intro i
    refine measurableSet_setOfPred.mp ?_
    have h_eq : {x | i ∈ R_new x} =
        {x | i ∈ R x}ᶜ ∩ {x | romanoWolfStepThreshold k (c x) (R x) < T x i} := by
      ext x; simp [R_new]
    rw [h_eq]
    exact (measurableSet_setOfPred.mpr (measurable_finset_iff.mp hR i)).compl.inter
      (measurableSet_lt hthresh ((measurable_pi_apply i).comp hT))
  have hk_meas : MeasurableSet {x | k ≤ #(R x)} := by
    have hcard_meas : Measurable fun x ↦ #(R x) :=
      (measurable_of_finite (Finset.card : Finset ι → ℕ)).comp hR
    exact measurableSet_le measurable_const hcard_meas
  have hne_meas : MeasurableSet {x | (R_new x).Nonempty} := by
    have hne_eq : {x | (R_new x).Nonempty} = {x | R_new x ≠ ∅} := by
      ext x; exact Finset.ne_empty_iff_nonempty.symm
    rw [hne_eq]
    exact (measurableSet_eq_fun hR_new measurable_const).compl
  have hcond : MeasurableSet {x | k ≤ #(R x) ∧ (R_new x).Nonempty} := hk_meas.inter hne_meas
  have h_eq : (fun x ↦ romanoWolfStep k (T x) (c x) (R x)) =
      fun x ↦ if k ≤ #(R x) ∧ (R_new x).Nonempty then R x ∪ R_new x else R x := by
    funext x
    rw [romanoWolfStep]
    by_cases hk : k ≤ #(R x) <;> by_cases hne : (R_new x).Nonempty <;> simp [R_new, hk, hne]
  rw [h_eq]
  exact Measurable.ite hcond (hR.union_finset hR_new) hR

/-- The Romano–Wolf step-down rejection set is measurable whenever `T` and each `c · K` are
measurable. -/
theorem measurable_romanoWolfRejectionSet {𝒳 : Type*} [MeasurableSpace 𝒳]
    (k : ℕ) {T : 𝒳 → ι → ℝ} (hT : Measurable T)
    {c : 𝒳 → Finset ι → ℝ} (hc : ∀ K, Measurable (c · K)) :
    Measurable fun x ↦ romanoWolfRejectionSet k (T x) (c x) := by
  let R₁ : 𝒳 → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ c x Finset.univ < T x i
  have hR₁ : Measurable R₁ := by
    rw [measurable_finset_iff]
    intro i
    refine measurableSet_setOfPred.mp ?_
    have h_eq : {x | i ∈ R₁ x} = {x | c x Finset.univ < T x i} := by
      ext x; simp [R₁]
    rw [h_eq]
    exact measurableSet_lt (hc Finset.univ) ((measurable_pi_apply i).comp hT)
  have hiter : ∀ n : ℕ, Measurable fun x ↦ (romanoWolfStep k (T x) (c x))^[n] (R₁ x) := by
    intro n
    induction n with
    | zero => simpa using hR₁
    | succ n ih =>
      simp_rw [Function.iterate_succ_apply']
      exact measurable_romanoWolfStep k hT hc ih
  have hloop : Measurable fun x ↦ romanoWolfLoop k (T x) (c x) (R₁ x) := by
    have h_eq : (fun x ↦ romanoWolfLoop k (T x) (c x) (R₁ x)) =
        fun x ↦ (romanoWolfStep k (T x) (c x))^[Fintype.card ι] (R₁ x) := by
      funext x
      exact romanoWolfLoop_eq_iterate k (T x) (c x) (Fintype.card ι) (R₁ x)
        (Finset.card_le_univ _)
    rw [h_eq]
    exact hiter (Fintype.card ι)
  have hk_meas : MeasurableSet {x | #(R₁ x) < k} := by
    have hcard_meas : Measurable fun x ↦ #(R₁ x) :=
      (measurable_of_finite (Finset.card : Finset ι → ℕ)).comp hR₁
    exact measurableSet_lt hcard_meas measurable_const
  have h_eq :
      (fun x ↦ romanoWolfRejectionSet k (T x) (c x)) =
        fun x ↦ if #(R₁ x) < k then R₁ x else romanoWolfLoop k (T x) (c x) (R₁ x) := by
    funext x
    rw [romanoWolfRejectionSet_def]
  rw [h_eq]
  exact Measurable.ite hk_meas hR₁ hloop

private theorem romanoWolfLoop_invariant (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ) (I : Finset ι)
    (hk₁ : 1 ≤ k) (hkI : k ≤ #I)
    (hmono : ∀ K : Finset ι, I ⊆ K → k ≤ #K → c I ≤ c K)
    (R : Finset ι)
    (hinv : k ≤ #(I.filter fun i ↦ c I < T i) ∨ ∀ i ∈ R ∩ I, c I < T i) :
    k ≤ #(I.filter fun i ↦ c I < T i) ∨
      ∀ i ∈ romanoWolfLoop k T c R ∩ I, c I < T i := by
  fun_induction romanoWolfLoop k T c R with
  | case1 R hkR A d R_new _ ih =>
    apply ih
    rcases hinv with hge | hall
    · exact Or.inl hge
    · by_cases hge : k ≤ #(I.filter fun i ↦ c I < T i)
      · exact Or.inl hge
      · right
        -- Step 1: Bound `|R ∩ I| < k` and extend `R ∩ I` inside `R` to a `(k - 1)`-set `M`.
        have hRI_lt : #(R ∩ I) < k := by
          have hsub : R ∩ I ⊆ I.filter fun i ↦ c I < T i := fun i hi ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi).2, hall i hi⟩
          exact (Finset.card_le_card hsub).trans_lt (Nat.lt_of_not_ge hge)
        have h_sdiff_card : (k - 1) - #(R ∩ I) ≤ #(R \ I) := by
          have hadd := Finset.card_sdiff_add_card_inter R I
          omega
        obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq h_sdiff_card
        let M := (R ∩ I) ∪ M₀
        have hdisj : Disjoint (R ∩ I) M₀ :=
          Finset.disjoint_left.mpr fun i hi1 hi2 ↦
            (Finset.mem_sdiff.mp (hM₀_sub hi2)).2 (Finset.mem_inter.mp hi1).2
        have hM_sub : M ⊆ R :=
          Finset.union_subset Finset.inter_subset_left (hM₀_sub.trans Finset.sdiff_subset)
        have hM_card : #M = k - 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hM₀_card]
          omega
        -- Step 2: Use `I ⊆ A ∪ M` and monotonicity of `c` to obtain `c I ≤ d`, preserving `hinv`.
        have hI_sub : I ⊆ A ∪ M := by
          intro i hiI
          by_cases hiR : i ∈ R
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiR, hiI⟩))
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiR⟩)
        have hAM_card : k ≤ #(A ∪ M) := hkI.trans (Finset.card_le_card hI_sub)
        have hcI_le_d : c I ≤ d :=
          (hmono (A ∪ M) hI_sub hAM_card).trans
            (le_romanoWolfStepThreshold_of_mem hkR hM_sub hM_card)
        intro i hi
        rw [Finset.mem_inter, Finset.mem_union] at hi
        rcases hi.1 with hiR | hi_new
        · exact hall i (Finset.mem_inter.mpr ⟨hiR, hi.2⟩)
        · exact hcI_le_d.trans_lt (Finset.mem_filter.mp hi_new).2
  | case2 => exact hinv
  | case3 => exact hinv

/-- **Deterministic Romano–Wolf Theorem 2.1 key implication**: suppose `1 ≤ k ≤ #I` and the
critical-value map `c` satisfies monotonicity at `I` (`I ⊆ K → k ≤ #K → c I ≤ c K`). If the
step-down procedure rejects at least `k` elements of `I`, then
`c I < descOrderStat (fun i : I ↦ T i.1) k`. -/
theorem romanoWolf_false_rejections_imp_lt_descOrderStat (k : ℕ) (T : ι → ℝ) (c : Finset ι → ℝ)
    (I : Finset ι) (hk₁ : 1 ≤ k) (hkI : k ≤ #I)
    (hmono : ∀ K : Finset ι, I ⊆ K → k ≤ #K → c I ≤ c K)
    (hrej : k ≤ #(romanoWolfRejectionSet k T c ∩ I)) :
    c I < descOrderStat (fun i : I ↦ T i.val) k := by
  rw [lt_descOrderStat_subtype_iff_card_ge I hk₁ hkI T (c I)]
  let R₁ := Finset.univ.filter fun i ↦ c Finset.univ < T i
  have hR₁_inv : ∀ i ∈ R₁ ∩ I, c I < T i := by
    intro i hi
    rw [Finset.mem_inter, Finset.mem_filter] at hi
    have hle : c I ≤ c Finset.univ :=
      hmono Finset.univ (Finset.subset_univ I) (hkI.trans (Finset.card_le_univ I))
    exact hle.trans_lt hi.1.2
  have h_inv : k ≤ #(I.filter fun i ↦ c I < T i) ∨
      ∀ i ∈ romanoWolfRejectionSet k T c ∩ I, c I < T i := by
    rw [romanoWolfRejectionSet_def]
    dsimp only
    split_ifs with hlt
    · exact Or.inr hR₁_inv
    · exact romanoWolfLoop_invariant k T c I hk₁ hkI hmono R₁ (Or.inr hR₁_inv)
  rcases h_inv with hge | hall
  · exact hge
  · have hsub : romanoWolfRejectionSet k T c ∩ I ⊆ I.filter fun i ↦ c I < T i := fun i hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi).2, hall i hi⟩
    exact hrej.trans (Finset.card_le_card hsub)

/-- **Romano–Wolf (2007) Theorem 2.1**: if for every outcome `x` and superset `K ⊇ trueNulls H μ`
of size at least `k` we have `c x (trueNulls H μ) ≤ c x K`, then under any finite measure `μ` the
`k-FWER` of the step-down rejection set is bounded above by the probability that
`c x (trueNulls H μ)` is strictly exceeded by the `k`-th largest test statistic among the true
nulls. -/
theorem kFWER_romanoWolfRejectionSet_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {k : ℕ} (hk₁ : 1 ≤ k) (T : 𝒳 → ι → ℝ) (c : 𝒳 → Finset ι → ℝ)
    (hmono : ∀ x K, trueNulls H μ ⊆ K → k ≤ #K → c x (trueNulls H μ) ≤ c x K) :
    kFWER H μ k (fun x ↦ romanoWolfRejectionSet k (T x) (c x)) ≤
      μ.real {x | c x (trueNulls H μ) <
        descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k} := by
  by_cases hlt : #(trueNulls H μ) < k
  · rw [kFWER_eq_zero_of_card_trueNulls_lt H μ hlt]
    exact measureReal_nonneg
  · have hkI : k ≤ #(trueNulls H μ) := Nat.le_of_not_lt hlt
    rw [kFWER_def]
    refine measureReal_mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, falseDiscoveries_def] at hx
    exact romanoWolf_false_rejections_imp_lt_descOrderStat k (T x) (c x) (trueNulls H μ) hk₁ hkI
      (hmono x) hx

/-- **Romano–Wolf (2007) Theorem 2.1 under quantile calibration**: when deterministic critical
values `c K` satisfy monotonicity at `trueNulls H μ` and
`1 - α ≤ cdf (μ.map fun x ↦ descOrderStat (fun i : I ↦ T x i.1) k) (c I)` at `I = trueNulls H μ`,
the step-down procedure controls `k-FWER` at level `α`. -/
theorem kFWER_romanoWolfRejectionSet_le_of_cdf_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {k : ℕ} (hk₁ : 1 ≤ k) (T : 𝒳 → ι → ℝ) (hT : Measurable T)
    (c : Finset ι → ℝ) (hmono : ∀ K, trueNulls H μ ⊆ K → k ≤ #K → c (trueNulls H μ) ≤ c K)
    {α : ℝ} (hcdf : 1 - α ≤ cdf (μ.map fun x ↦
      descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k) (c (trueNulls H μ))) :
    kFWER H μ k (fun x ↦ romanoWolfRejectionSet k (T x) c) ≤ α := by
  have h1 := kFWER_romanoWolfRejectionSet_le H μ hk₁ T (fun _ ↦ c) (fun _ ↦ hmono)
  have hm : Measurable fun x ↦ descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k :=
    (measurable_descOrderStat_subtype (trueNulls H μ) k).comp hT
  have h2 :
      μ.real {x | c (trueNulls H μ) < descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k} =
        1 - cdf (μ.map fun x ↦ descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k)
          (c (trueNulls H μ)) := by
    have hpre :
        {x | c (trueNulls H μ) < descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k} =
          (fun x ↦ descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k) ⁻¹'
            Ioi (c (trueNulls H μ)) := rfl
    rw [hpre, ← map_measureReal_apply hm measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith

/-- **Romano–Wolf (2007) Theorem 2.1 with quantile critical values**: when critical values are
calibrated as `(1 - α)`-quantiles
`c K = (ν.map fun y ↦ descOrderStat (fun i : K ↦ S y i.1) k).quantile (1 - α)` of a reference
probability measure `ν` (which automatically satisfy subset monotonicity by
`quantile_map_descOrderStat_subtype_mono`), and `μ.map (fun x ↦ descOrderStat (T x |_ I) k)` has
CDF at `c I` at least that of `ν.map (fun y ↦ descOrderStat (S y |_ I) k)` at `I = trueNulls H μ`,
the step-down procedure controls `k-FWER` at level `α`. -/
theorem kFWER_romanoWolfRejectionSet_quantile_le {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {k : ℕ} (hk₁ : 1 ≤ k)
    (T : 𝒳 → ι → ℝ) (hT : Measurable T) (S : Ω → ι → ℝ) (hS : Measurable S)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hcdf :
      cdf (ν.map fun y ↦ descOrderStat (fun i : trueNulls H μ ↦ S y i.val) k)
          ((ν.map fun y ↦ descOrderStat (fun i : trueNulls H μ ↦ S y i.val) k).quantile (1 - α)) ≤
        cdf (μ.map fun x ↦ descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k)
          ((ν.map fun y ↦ descOrderStat (fun i : trueNulls H μ ↦ S y i.val) k).quantile
            (1 - α))) :
    kFWER H μ k (fun x ↦ romanoWolfRejectionSet k (T x)
      fun K ↦ (ν.map fun y ↦ descOrderStat (fun i : K ↦ S y i.val) k).quantile (1 - α)) ≤ α := by
  by_cases hlt : #(trueNulls H μ) < k
  · rw [kFWER_eq_zero_of_card_trueNulls_lt H μ hlt]
    exact hα₀.le
  · have hkI : k ≤ #(trueNulls H μ) := Nat.le_of_not_lt hlt
    have hmono : ∀ K, trueNulls H μ ⊆ K → k ≤ #K →
        (ν.map fun y ↦ descOrderStat (fun i : trueNulls H μ ↦ S y i.val) k).quantile (1 - α) ≤
          (ν.map fun y ↦ descOrderStat (fun i : K ↦ S y i.val) k).quantile (1 - α) :=
      fun K hK _ ↦
        quantile_map_descOrderStat_subtype_mono ν hK hk₁ hkI hS (by linarith) (by linarith)
    have hle_cdf :
        1 - α ≤ cdf (μ.map fun x ↦ descOrderStat (fun i : trueNulls H μ ↦ T x i.val) k)
          ((ν.map fun y ↦ descOrderStat (fun i : trueNulls H μ ↦ S y i.val) k).quantile (1 - α)) :=
      (Measure.le_cdf_quantile _ (by linarith)).trans hcdf
    exact kFWER_romanoWolfRejectionSet_le_of_cdf_le H μ hk₁ T hT
      (fun K ↦ (ν.map fun y ↦ descOrderStat (fun i : K ↦ S y i.val) k).quantile (1 - α))
      hmono hle_cdf

end RomanoWolf

/-! ### Concrete `[Nontrivial]` multi-round non-vacuity witness -/

section Witness

/-- Concrete multi-round non-vacuity witness on `Fin 3` with `k = 2`: the step-down procedure
rejects `{0, 1}` in round 1, steps down to threshold `2` in round 2 to reject `{2}` as well
(reaching `Finset.univ`), and satisfies `kFWER_romanoWolfRejectionSet_le` for a model with
`trueNulls H μ = {1, 2}` and `k = 2`. -/
theorem romanoWolfWitness_stepDown :
    let T : Fin 3 → ℝ := ![10, 4, 3]
    let c : Finset (Fin 3) → ℝ := fun K ↦ (#K : ℝ)
    let R₁ : Finset (Fin 3) := Finset.univ.filter fun i ↦ c Finset.univ < T i
    let μ : Measure (Fin 3) := Measure.dirac 0
    let H : Fin 3 → Set (Measure (Fin 3)) := fun i ↦ if i = 0 then ∅ else {μ}
    Nontrivial (Fin 3) ∧
      trueNulls H μ = {1, 2} ∧
      R₁ = {0, 1} ∧
      romanoWolfStepThreshold 2 c R₁ = 2 ∧
      romanoWolfRejectionSet 2 T c = Finset.univ ∧
      kFWER H μ 2 (fun _ ↦ romanoWolfRejectionSet 2 T c) ≤
        μ.real {_x | c (trueNulls H μ) <
          descOrderStat (fun i : trueNulls H μ ↦ T i.val) 2} ∧
      c {1, 2} < descOrderStat (fun i : ({1, 2} : Finset (Fin 3)) ↦ T i.val) 2 := by
  classical
  intro T c R₁ μ H
  have htn : trueNulls H μ = {1, 2} := by
    ext i
    fin_cases i <;> simp [H]
  have hc_univ : c Finset.univ = 3 := by simp [c]
  have hT0 : T 0 = 10 := rfl
  have hT1 : T 1 = 4 := rfl
  have hT2 : T 2 = 3 := rfl
  have hR₁_eq : R₁ = {0, 1} := by
    ext i
    fin_cases i <;> simp [R₁, hc_univ, hT0, hT1, hT2] <;> norm_num
  have hthresh : romanoWolfStepThreshold 2 c R₁ = 2 := by
    rw [hR₁_eq, romanoWolfStepThreshold_def]
    have hkR : 2 ≤ #({0, 1} : Finset (Fin 3)) := by decide
    simp only [hkR, ↓reduceDIte]
    have hpow : ({0, 1} : Finset (Fin 3)).powersetCard 1 = {{0}, {1}} := by decide
    have himg :
        ((({0, 1} : Finset (Fin 3)).powersetCard 1).image
          fun M ↦ c ((Finset.univ \ {0, 1}) ∪ M)) = {2} := by
      rw [hpow]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, c]
      constructor
      · rintro ⟨M, rfl | rfl, rfl⟩
        · norm_num [show (Finset.univ \ ({0, 1} : Finset (Fin 3)) ∪ {0}) = {0, 2} by decide]
        · norm_num [show (Finset.univ \ ({0, 1} : Finset (Fin 3)) ∪ {1}) = {1, 2} by decide]
      · rintro rfl
        refine ⟨{0}, Or.inl rfl, ?_⟩
        norm_num [show (Finset.univ \ ({0, 1} : Finset (Fin 3)) ∪ {0}) = {0, 2} by decide]
    simp only [Nat.add_one_sub_one, himg, Finset.sup'_singleton, id_eq]
  have hR_final : romanoWolfRejectionSet 2 T c = Finset.univ := by
    rw [romanoWolfRejectionSet_def]
    change (if #R₁ < 2 then R₁ else romanoWolfLoop 2 T c R₁) = Finset.univ
    have hnot_lt : ¬ #R₁ < 2 := by rw [hR₁_eq]; decide
    simp only [hnot_lt, ↓reduceIte]
    rw [romanoWolfLoop]
    have hkR : 2 ≤ #R₁ := by rw [hR₁_eq]; decide
    simp only [hkR, ↓reduceIte]
    rw [hthresh]
    have hR_new : (Finset.univ \ R₁).filter (fun i ↦ 2 < T i) = {2} := by
      rw [hR₁_eq]
      ext i
      fin_cases i <;> simp [hT2]
      norm_num
    have h2ne : ({2} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 2
    have huniv : R₁ ∪ {2} = Finset.univ := by
      rw [hR₁_eq]
      decide
    rw [hR_new]
    simp only [h2ne, ↓reduceIte, huniv]
    rw [romanoWolfLoop]
    have hk_univ : 2 ≤ #(Finset.univ : Finset (Fin 3)) := by decide
    simp only [hk_univ, ↓reduceIte, Finset.sdiff_self]
    have hne2 : ¬ (∅ : Finset (Fin 3)).Nonempty := by simp
    simp [hne2]
  have hbound :
      kFWER H μ 2 (fun _ ↦ romanoWolfRejectionSet 2 T c) ≤
        μ.real {_x | c (trueNulls H μ) <
          descOrderStat (fun i : trueNulls H μ ↦ T i.val) 2} :=
    kFWER_romanoWolfRejectionSet_le H μ (by decide : 1 ≤ 2) (fun _ ↦ T) (fun _ ↦ c)
      fun _ K hK _ ↦ Nat.cast_le.mpr (Finset.card_le_card hK)
  have hsubK : c {1, 2} < descOrderStat (fun i : ({1, 2} : Finset (Fin 3)) ↦ T i.val) 2 := by
    have hc12 : c {1, 2} = 2 := by simp [c]
    rw [hc12, lt_descOrderStat_subtype_iff_card_ge {1, 2} (by decide) (by decide)]
    have hfilt : ({1, 2} : Finset (Fin 3)).filter (fun i ↦ (2 : ℝ) < T i) = {1, 2} := by
      ext i
      fin_cases i <;> simp [hT1, hT2] <;> norm_num
    rw [hfilt]
    decide
  exact ⟨inferInstance, htn, hR₁_eq, hthresh, hR_final, hbound, hsubK⟩

end Witness

end Statistics
