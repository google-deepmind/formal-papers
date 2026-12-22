module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.LargeDeviations.Dirac

/-!
# Weak Large Deviation Principles, Exponential Tightness, and Rate Uniqueness

This module extends `TauCeti.Probability.LargeDeviations.Basic` (`IsGoodRateFunction`, `HasLDP`)
and `TauCeti.Probability.LargeDeviations.Contraction` (`contractedRate`) with weak large deviation
principles (`HasWeakLDP`), exponential tightness (`IsExponentiallyTight`), exponential equivalence
(`AreExponentiallyEquivalent`), logarithmic asymptotics of finite sums and unions, compact-space
collapse and exponential-tightness upgrades, rate uniqueness on regular and locally compact
Hausdorff spaces, stability under exponential equivalence, Borel–Cantelli tail summability and
a.s. convergence at speed `((n + 1 : ℝ≥0))⁻¹`, good-rate infimum attainment and contraction
functoriality, and witnesses on `ℝ`.

## Main declarations

- `HasWeakLDP`, `hasWeakLDP_iff`, `hasWeakLDP_iff_biInf`, `hasLDP_iff_sInf_image`,
  `IsExponentiallyTight`, `isExponentiallyTight_def`, `AreExponentiallyEquivalent`,
  `areExponentiallyEquivalent_def`, `AreExponentiallyEquivalent.refl`,
  `AreExponentiallyEquivalent.symm`, `AreExponentiallyEquivalent.trans`
- `limsup_coe_add_of_tendsto_zero`, `mul_log_add_le_coe_add_max`, `limsup_mul_log_add`,
  `limsup_mul_log_finset_sum_of_nonempty`, `limsup_mul_log_finset_sum`,
  `limsup_mul_log_measure_union`, `limsup_mul_log_measure_biUnion_finset_of_nonempty`,
  `limsup_mul_log_measure_biUnion_finset`
- `HasLDP.hasWeakLDP`, `isGoodRateFunction_of_lowerSemicontinuous`, `hasLDP_iff_hasWeakLDP`,
  `isExponentiallyTight_of_compactSpace`, `HasWeakLDP.hasLDP_of_isExponentiallyTight`,
  `HasWeakLDP.isGoodRateFunction_of_isExponentiallyTight`, `HasLDP.sInf_range_eq_zero`,
  `HasLDP.exists_eq_zero`
- `HasLDP.neg_apply_eq_sInf_liminf`, `HasLDP.neg_apply_eq_sInf_limsup`, `HasLDP.rate_unique`,
  `HasWeakLDP.neg_apply_eq_sInf_liminf`, `HasWeakLDP.neg_apply_eq_sInf_limsup`,
  `HasWeakLDP.rate_unique`, `lower_bound_of_areExponentiallyEquivalent`,
  `HasLDP.of_areExponentiallyEquivalent`, `sInf_compl_ball_pos_of_unique_zero`,
  `summable_measureReal_dist_ge_of_hasLDP`, `ae_tendsto_of_hasLDP`,
  `ae_tendsto_of_hasLDP_of_unique_zero`
- `hasLDP_dirac_real`, `hasWeakLDP_dirac_real`, `isExponentiallyTight_dirac_real`,
  `hasWeakLDP_escaping_dirac_real`, `not_isExponentiallyTight_escaping_dirac_real`,
  `not_hasLDP_escaping_dirac_real`, `not_hasWeakLDP_dirac_real_top`,
  `areExponentiallyEquivalent_const_real`, `not_areExponentiallyEquivalent_const_real`
- `PaperLib.Probability.LargeDeviations`: `goodRateFunction_isClosed_sublevel`,
  `goodRateFunction_infimum_zero_attained`, `isGoodRateFunction_mono_of_lsc`,
  `isGoodRateFunction_add_const`, `isGoodRateFunction_comp_isClosedEmbedding`,
  `isGoodRateFunction_indicator_compl_singleton`, `contractedRate_id`, `contractedRate_comp`,
  `contractedRate_mono_rate`, `contractedRate_eq_top_of_notMem_range`,
  `contractedRate_eq_of_injective`, `contractedRate_equiv_apply`, `sInf_range_contractedRate`,
  `contractedRate_zero_at_image`, `contractedRate_indicator_compl_singleton`

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, Ch. 1 and §§4.1–4.2.
* S. R. S. Varadhan, *Large Deviations and Applications*, CBMS-NSF Regional Conference Series in
  Applied Mathematics, Vol. 46, SIAM, 1984.
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Weak LDP, Exponential Tightness, and Exponential Equivalence -/

section Definitions

variable {ι X : Type*}

/-- The family `μ i` along `l` satisfies a *weak large deviation principle* at speed `ε` with rate
`I : X → ℝ≥0∞` if `I` is lower semicontinuous, open sets satisfy the asymptotic lower bound,
and compact sets satisfy the asymptotic upper bound. -/
structure HasWeakLDP [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    (μ : ι → Measure X) (I : X → ℝ≥0∞) : Prop where
  /-- Lower semicontinuity of the rate function `I`. -/
  lowerSemicontinuous : LowerSemicontinuous I
  /-- Open-set asymptotic logarithmic lower bound. -/
  lower_bound : ∀ G : Set X, IsOpen G →
    -(↑(sInf (I '' G)) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l
  /-- Compact-set asymptotic logarithmic upper bound. -/
  upper_bound : ∀ K : Set X, IsCompact K →
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
      -(↑(sInf (I '' K)) : EReal)

/-- Uncurried characterization of `HasWeakLDP` in terms of `sInf (I '' S)`. -/
theorem hasWeakLDP_iff [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} :
    HasWeakLDP l ε μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ∧
      (∀ K : Set X, IsCompact K →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
          -(↑(sInf (I '' K)) : EReal)) :=
  ⟨fun h ↦ ⟨h.lowerSemicontinuous, h.lower_bound, h.upper_bound⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Bridge characterization of `HasWeakLDP` written with `⨅ x ∈ S, I x` in `ℝ≥0∞`. -/
theorem hasWeakLDP_iff_biInf [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} :
    HasWeakLDP l ε μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ∧
      (∀ K : Set X, IsCompact K →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
          -((⨅ x ∈ K, I x : ℝ≥0∞) : EReal)) := by
  simp only [hasWeakLDP_iff, sInf_image]

/-- Bridge characterization of `HasLDP` in terms of set-image infima `sInf (I '' S)`. -/
theorem hasLDP_iff_sInf_image [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} :
    HasLDP l ε μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ∧
      (∀ F : Set X, IsClosed F →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
          -(↑(sInf (I '' F)) : EReal)) := by
  simp only [sInf_image]
  exact ⟨fun h ↦ ⟨h.lowerSemicontinuous, h.lower_bound, h.upper_bound⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂,
    h₃⟩⟩

/-- A family of measures `μ i` on `X` is *exponentially tight* along `l` at speed `ε` if for every
threshold `M : ℝ≥0` there exists a compact set `K ⊆ X` whose complement has scaled logarithmic
upper limit strictly below `-M`. -/
def IsExponentiallyTight [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) : Prop :=
  ∀ M : ℝ≥0, ∃ K : Set X, IsCompact K ∧
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) l < -((M : ℝ) : EReal)

/-- Definitional unfolding of `IsExponentiallyTight`. -/
theorem isExponentiallyTight_def [TopologicalSpace X] [MeasurableSpace X] (l : Filter ι)
    (ε : ι → ℝ≥0) (μ : ι → Measure X) :
    IsExponentiallyTight l ε μ ↔ ∀ M : ℝ≥0, ∃ K : Set X, IsCompact K ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) l <
        -((M : ℝ) : EReal) :=
  Iff.rfl

/-- Two families of maps `Y i, Z i : Ω i → X` into a pseudometric space `X` are *exponentially
equivalent* along `l` at speed `ε` under `P i` if for every `δ > 0`, the outer measure of
`{ω | δ < dist (Y i ω) (Z i ω)}` decays faster than any exponential scale. -/
def AreExponentiallyEquivalent [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y Z : ∀ i, Ω i → X) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    limsup (fun i ↦
      ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z i ω)})) l = ⊥

/-- Definitional unfolding of `AreExponentiallyEquivalent`. -/
theorem areExponentiallyEquivalent_def [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y Z : ∀ i, Ω i → X) :
    AreExponentiallyEquivalent l ε P Y Z ↔ ∀ δ : ℝ, 0 < δ →
      limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z i ω)})) l = ⊥ :=
  Iff.rfl

private lemma coe_nnreal_mul_bot_of_pos {e : ℝ≥0} (he : 0 < e) :
    ((e : ℝ) : EReal) * ⊥ = ⊥ :=
  EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 he))

private lemma limsup_mul_bot_of_eventually_pos {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : ∀ᶠ i in l, 0 < ε i) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ⊥) l = ⊥ := by
  have hEq : (fun i ↦ ((ε i : ℝ) : EReal) * ⊥) =ᶠ[l] fun _ ↦ (⊥ : EReal) := by
    filter_upwards [hε] with i hi using coe_nnreal_mul_bot_of_pos hi
  rw [limsup_congr hEq, limsup_const_bot]

/-- Every family of maps is exponentially equivalent to itself whenever the speed `ε` is eventually
positive along `l`. -/
@[simp]
theorem AreExponentiallyEquivalent.refl [PseudoMetricSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε : ∀ᶠ i in l, 0 < ε i) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (Y : ∀ i, Ω i → X) :
    AreExponentiallyEquivalent l ε P Y Y := by
  intro δ hδ
  have hempty : ∀ i, {ω : Ω i | δ < dist (Y i ω) (Y i ω)} = ∅ := fun i ↦ by
    ext ω; simp [hδ.not_gt]
  simp only [hempty, measure_empty, ENNReal.log_zero]
  exact limsup_mul_bot_of_eventually_pos hε

/-- Exponential equivalence is symmetric. -/
theorem AreExponentiallyEquivalent.symm [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y Z : ∀ i, Ω i → X} (h : AreExponentiallyEquivalent l ε P Y Z) :
    AreExponentiallyEquivalent l ε P Z Y := fun δ hδ ↦ by simpa only [dist_comm] using h δ hδ

end Definitions

/-! ### Principle of the Largest Term for Logarithmic Asymptotics -/

section LargestTerm

variable {ι α X : Type*}

/-- Adding a vanishing real sequence `c i → 0` leaves the `EReal` upper limit unchanged. -/
theorem limsup_coe_add_of_tendsto_zero {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (u : ι → EReal) :
    limsup (fun i ↦ (c i : EReal) + u i) l = limsup u l := by
  rcases eq_or_neBot l with rfl | _
  · simp [limsup_eq]
  have hc0 : Tendsto (fun i ↦ (c i : EReal)) l (𝓝 (0 : EReal)) := by
    simpa using EReal.tendsto_coe.2 hc
  have hc_sup : limsup (fun i ↦ (c i : EReal)) l = 0 := hc0.limsup_eq
  have hc_inf : liminf (fun i ↦ (c i : EReal)) l = 0 := hc0.liminf_eq
  refine le_antisymm
    ((EReal.limsup_add_le (.inl (by simp [hc_sup])) (.inl (by simp [hc_sup]))).trans_eq
      (by simp [hc_sup])) ?_
  calc
    limsup u l = limsup u l + liminf (fun i ↦ (c i : EReal)) l := by simp [hc_inf]
    _ ≤ limsup (fun i ↦ u i + (c i : EReal)) l := EReal.le_limsup_add
    _ = limsup (fun i ↦ (c i : EReal) + u i) l := by simp [add_comm]

/-- Pointwise largest-term bound for scaled extended logarithms:
`e * ENNReal.log (x + y) ≤ e * Real.log 2 + max (e * ENNReal.log x) (e * ENNReal.log y)`. -/
theorem mul_log_add_le_coe_add_max (e : ℝ≥0) (x y : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (x + y) ≤
      (((e : ℝ) * Real.log 2) : EReal) +
        max (((e : ℝ) : EReal) * ENNReal.log x) (((e : ℝ) : EReal) * ENNReal.log y) := by
  have hle : x + y ≤ 2 * max x y :=
    two_mul (max x y) ▸ add_le_add (le_max_left x y) (le_max_right x y)
  have he : (0 : EReal) ≤ ((e : ℝ) : EReal) := by exact_mod_cast e.coe_nonneg
  have hlog2 : ENNReal.log 2 = (Real.log 2 : EReal) := by
    have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [h2, ENNReal.log_of_nnreal (by norm_num)]; norm_num
  calc
    ((e : ℝ) : EReal) * ENNReal.log (x + y)
      ≤ ((e : ℝ) : EReal) * ENNReal.log (2 * max x y) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle) he
    _ = ((e : ℝ) : EReal) * ENNReal.log 2 + ((e : ℝ) : EReal) * ENNReal.log (max x y) := by
        rw [ENNReal.log_mul_add]
        exact EReal.left_distrib_of_nonneg_of_ne_top he (EReal.coe_ne_top _) _ _
    _ = (((e : ℝ) * Real.log 2) : EReal) +
          max (((e : ℝ) : EReal) * ENNReal.log x) (((e : ℝ) : EReal) * ENNReal.log y) := by
        rw [hlog2, ← EReal.coe_mul]; congr 1
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy,
            max_eq_right (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hxy) he)]
        · rw [max_eq_left hyx,
            max_eq_left (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hyx) he)]

/-- **Principle of the largest term for binary sums.** When `ε → 0` along `l`, the scaled
logarithmic upper limit of `a i + b i` equals the maximum of the individual upper limits. -/
theorem limsup_mul_log_add {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (a b : ι → ℝ≥0∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i + b i)) l =
      max (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a i)) l)
          (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (b i)) l) := by
  have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  refine le_antisymm ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_log_add_le_coe_add_max (ε i) (a i) (b i))).trans_eq
    ((limsup_coe_add_of_tendsto_zero hc _).trans limsup_max)) (max_le ?_ ?_)
  · exact limsup_le_limsup (Eventually.of_forall fun i ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone le_self_add)
        (by exact_mod_cast (ε i).val_nonneg))
  · exact limsup_le_limsup (Eventually.of_forall fun i ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone le_add_self)
        (by exact_mod_cast (ε i).val_nonneg))

/-- **Principle of the largest term for nonempty finite sums.** For any nonempty `s : Finset α`
and `ε → 0`, the scaled logarithmic upper limit of `∑ k ∈ s, a k i` equals the supremum over
`k ∈ s` of the individual upper limits (requiring neither `[l.NeBot]` nor eventual positivity). -/
theorem limsup_mul_log_finset_sum_of_nonempty {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {s : Finset α} (hs : s.Nonempty) (a : α → ι → ℝ≥0∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (∑ k ∈ s, a k i)) l =
      s.sup (fun k ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a k i)) l) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons k t hkt _ ih => simp_rw [Finset.sum_cons]; rw [limsup_mul_log_add hε, ih, Finset.sup_cons]

/-- **Principle of the largest term for arbitrary finite sums.** When `ε → 0` and `ε` is
eventually positive along `l`, the scaled logarithmic upper limit of `∑ k ∈ s, a k i` equals
`s.sup` of the individual upper limits for every `s : Finset α` (including `s = ∅`). -/
theorem limsup_mul_log_finset_sum {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) (s : Finset α)
    (a : α → ι → ℝ≥0∞) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (∑ k ∈ s, a k i)) l =
      s.sup (fun k ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (a k i)) l) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, ENNReal.log_zero, Finset.sup_empty]
    exact limsup_mul_bot_of_eventually_pos hε_pos
  · exact limsup_mul_log_finset_sum_of_nonempty hε hs a

/-- **Principle of the largest term for binary unions.** For arbitrary subsets `A, B ⊆ X` (with no
measurability assumption) and `ε → 0` along `l`, the scaled logarithmic upper limit of
`μ i (A ∪ B)` equals the maximum of those of `μ i A` and `μ i B`. -/
theorem limsup_mul_log_measure_union [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (μ : ι → Measure X) (A B : Set X) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A ∪ B))) l =
      max (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l)
          (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l) := by
  refine le_antisymm ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_union_le A B))
      (by exact_mod_cast (ε i).val_nonneg))).trans_eq (limsup_mul_log_add hε _ _)) (max_le ?_ ?_)
  · exact limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono Set.subset_union_left))
        (by exact_mod_cast (ε i).val_nonneg))
  · exact limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono Set.subset_union_right))
        (by exact_mod_cast (ε i).val_nonneg))

/-- **Principle of the largest term for nonempty finite unions.** For any nonempty `s : Finset α`
and arbitrary sets `A k ⊆ X` (without measurability assumptions), the scaled logarithmic upper
limit of `μ i (⋃ k ∈ s, A k)` equals the supremum over `k ∈ s`. -/
theorem limsup_mul_log_measure_biUnion_finset_of_nonempty [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (μ : ι → Measure X) {s : Finset α}
    (hs : s.Nonempty) (A : α → Set X) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (⋃ k ∈ s, A k))) l =
      s.sup (fun k ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A k))) l) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons k t hkt _ ih =>
    have hunion : (⋃ x ∈ Finset.cons k t hkt, A x) = A k ∪ ⋃ x ∈ t, A x := by
      simp [Finset.cons_eq_insert]
    rw [hunion, limsup_mul_log_measure_union hε, ih, Finset.sup_cons]

/-- **Principle of the largest term for arbitrary finite unions.** When `ε → 0` and `ε` is
eventually positive along `l`, the scaled logarithmic upper limit of `μ i (⋃ k ∈ s, A k)`
equals `s.sup` of the individual upper limits for all `s : Finset α` and `A k ⊆ X`. -/
theorem limsup_mul_log_measure_biUnion_finset [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (μ : ι → Measure X) (s : Finset α) (A : α → Set X) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (⋃ k ∈ s, A k))) l =
      s.sup (fun k ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A k))) l) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, measure_empty,
      ENNReal.log_zero, Finset.sup_empty]
    exact limsup_mul_bot_of_eventually_pos hε_pos
  · exact limsup_mul_log_measure_biUnion_finset_of_nonempty hε μ hs A

/-- Exponential equivalence is transitive whenever the speed `ε` tends to `0` along `l`. -/
theorem AreExponentiallyEquivalent.trans [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {Y Z W : ∀ i, Ω i → X}
    (hYZ : AreExponentiallyEquivalent l ε P Y Z)
    (hZW : AreExponentiallyEquivalent l ε P Z W) :
    AreExponentiallyEquivalent l ε P Y W := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub : ∀ i, P i {ω | δ < dist (Y i ω) (W i ω)} ≤
      P i {ω | δ / 2 < dist (Y i ω) (Z i ω)} + P i {ω | δ / 2 < dist (Z i ω) (W i ω)} := by
    intro i
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcontr; push Not at hcontr; linarith [dist_triangle (Y i ω) (Z i ω) (W i ω)]
  refine le_bot_iff.1 ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub i))
      (by exact_mod_cast (ε i).val_nonneg))).trans_eq ?_)
  rw [limsup_mul_log_add hε, hYZ _ hδ2, hZW _ hδ2, max_self]

end LargestTerm

/-! ### Full-to-Weak Implication, Compact Collapse, and Exponential-Tightness Upgrade -/

section WeakPlusTight

variable {ι X : Type*}

/-- Every full large deviation principle on a Hausdorff space implies the weak large deviation
principle with the same rate function, since compact subsets of a Hausdorff space are closed. -/
theorem HasLDP.hasWeakLDP [TopologicalSpace X] [T2Space X] [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) :
    HasWeakLDP l ε μ I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := sInf_image (f := I) (s := G) ▸ h.lower_bound G hG
  upper_bound K hK := sInf_image (f := I) (s := K) ▸ h.upper_bound K hK.isClosed

/-- On a compact topological space, every lower semicontinuous rate function `I : X → ℝ≥0∞`
is automatically a good rate function. -/
theorem isGoodRateFunction_of_lowerSemicontinuous [TopologicalSpace X] [CompactSpace X]
    {I : X → ℝ≥0∞} (hI : LowerSemicontinuous I) :
    IsGoodRateFunction I where
  lowerSemicontinuous := hI
  isCompact_sublevel α _ := (hI.isClosed_preimage α).isCompact

/-- On a compact Hausdorff space, the full and weak large deviation principles are equivalent. -/
theorem hasLDP_iff_hasWeakLDP [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I : X → ℝ≥0∞} :
    HasLDP l ε μ I ↔ HasWeakLDP l ε μ I :=
  ⟨HasLDP.hasWeakLDP, fun h ↦
    ⟨h.lowerSemicontinuous, fun G hG ↦ sInf_image (f := I) (s := G) ▸ h.lower_bound G hG,
      fun F hF ↦ sInf_image (f := I) (s := F) ▸ h.upper_bound F hF.isCompact⟩⟩

/-- On a compact topological space, every family of measures is exponentially tight along `l`
whenever the speed `ε` is eventually positive. -/
theorem isExponentiallyTight_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : ∀ᶠ i in l, 0 < ε i) (μ : ι → Measure X) :
    IsExponentiallyTight l ε μ := fun M ↦ ⟨Set.univ, isCompact_univ, by
  simp only [Set.compl_univ, measure_empty, ENNReal.log_zero, limsup_mul_bot_of_eventually_pos hε,
    ← EReal.coe_neg]
  exact EReal.bot_lt_coe _⟩

/-- **Exponential tightness upgrades a weak LDP to a full LDP.** If `ε → 0` along `l`, `μ` is
exponentially tight, and `μ` satisfies `HasWeakLDP l ε μ I`, then `μ` satisfies the full
`HasLDP l ε μ I` (without requiring `T2Space X` for the closed-set upper bound). -/
theorem HasWeakLDP.hasLDP_of_isExponentiallyTight [TopologicalSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (hw : HasWeakLDP l ε μ I)
    (ht : IsExponentiallyTight l ε μ) :
    HasLDP l ε μ I where
  lowerSemicontinuous := hw.lowerSemicontinuous
  lower_bound G hG := sInf_image (f := I) (s := G) ▸ hw.lower_bound G hG
  upper_bound F hF := by
    have hM : ∀ M : ℝ≥0,
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i F)) l ≤
          max (-((⨅ x ∈ F, I x : ℝ≥0∞) : EReal)) (-((M : ℝ) : EReal)) := fun M ↦ by
      obtain ⟨K, hK, hKc⟩ := ht M
      have hsub : F ⊆ (F ∩ K) ∪ Kᶜ := fun x hx ↦
        (em (x ∈ K)).imp (fun hxK ↦ ⟨hx, hxK⟩) id
      have hinf : (⨅ x ∈ F, I x) ≤ sInf (I '' (F ∩ K)) :=
        sInf_image (f := I) (s := F ∩ K) ▸ biInf_mono Set.inter_subset_left
      refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono hsub)) (by exact_mod_cast (ε i).val_nonneg))).trans_eq
        (limsup_mul_log_measure_union hε μ _ _)).trans ?_
      exact (max_le_max (hw.upper_bound _ (hK.inter_left hF)) hKc.le).trans
        (max_le_max (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf)) le_rfl)
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · have hnonneg : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) ≤ 0 := by
        simp [EReal.coe_ennreal_nonneg]
      exact (hM 0).trans ((max_le hnonneg (by simp)).trans (EReal.coe_nonneg.2 hz0))
    · let M : ℝ≥0 := ⟨-z, by linarith⟩
      have hMz : -((M : ℝ) : EReal) ≤ (z : EReal) := by
        rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; change -(-z) ≤ z; linarith
      exact (hM M).trans (max_le hz.le hMz)

/-- **Exponential tightness forces the rate function of a weak LDP to be good.** On a Hausdorff
space along a nontrivial filter `l`, if `μ` is exponentially tight and satisfies
`HasWeakLDP l ε μ I`, then `I` is a good rate function. -/
theorem HasWeakLDP.isGoodRateFunction_of_isExponentiallyTight [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I : X → ℝ≥0∞} (hw : HasWeakLDP l ε μ I) (ht : IsExponentiallyTight l ε μ) :
    IsGoodRateFunction I where
  lowerSemicontinuous := hw.lowerSemicontinuous
  isCompact_sublevel α hα := by
    lift α to ℝ≥0 using hα
    obtain ⟨K, hK, hKc⟩ := ht (α + 1)
    have hlt : -(↑(sInf (I '' Kᶜ)) : EReal) < -(((α + 1 : ℝ≥0) : ℝ) : EReal) :=
      lt_of_le_of_lt ((hw.lower_bound Kᶜ hK.isClosed.isOpen_compl).trans liminf_le_limsup) hKc
    have hgt : (((α + 1 : ℝ≥0) : ℝ≥0∞)) < sInf (I '' Kᶜ) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real]
      exact EReal.neg_lt_neg_iff.1 hlt
    refine hK.of_isClosed_subset (hw.lowerSemicontinuous.isClosed_preimage α) fun x hx ↦ ?_
    by_contra hxK
    have hIx : sInf (I '' Kᶜ) ≤ I x := sInf_le (Set.mem_image_of_mem I hxK)
    exact absurd (ENNReal.coe_lt_coe.1 ((hgt.trans_le hIx).trans_le hx)) (by simp)

/-- For any family of probability measures satisfying `HasLDP l ε μ I` along a nontrivial filter
`l`, the global infimum of `I` over `X` equals `0`. -/
theorem HasLDP.sInf_range_eq_zero [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) :
    sInf (Set.range I) = 0 := by
  have hub := h.upper_bound Set.univ isClosed_univ
  have hzero :
      (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i Set.univ)) = fun _ ↦ (0 : EReal) :=
    funext fun i ↦ by simp [measure_univ]
  rw [hzero, limsup_const] at hub
  have h0 : ((⨅ x ∈ (Set.univ : Set X), I x : ℝ≥0∞) : EReal) ≤ 0 := by
    simpa using EReal.neg_le_neg_iff.2 hub
  rw [← Set.image_univ, sInf_image]
  exact le_antisymm (by exact_mod_cast h0) bot_le

/-- Every good rate function governing a full LDP of probability measures along a nontrivial
filter attains the value `0` at some point `x₀ : X`. -/
theorem HasLDP.exists_eq_zero [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
    [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) :
    ∃ x₀ : X, I x₀ = 0 := by
  have hinf := h.sInf_range_eq_zero
  obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := sInf_lt_iff.1 (by simp [hinf] : sInf (Set.range I) < 1)
  have hK : IsCompact {x : X | I x ≤ 1} := hI.isCompact_sublevel 1 (by simp)
  have hne : ({x : X | I x ≤ 1} : Set X).Nonempty := ⟨x₁, hx₁.le⟩
  obtain ⟨x₀, -, hmin⟩ :=
    (hI.lowerSemicontinuous.lowerSemicontinuousOn {x : X | I x ≤ 1}).exists_isMinOn hne hK
  refine ⟨x₀, le_antisymm (hinf ▸ le_sInf ?_) bot_le⟩
  rintro _ ⟨x, rfl⟩
  exact if hx : I x ≤ 1 then hmin hx else (hmin hx₁.le).trans (hx₁.le.trans (not_le.1 hx).le)

end WeakPlusTight

/-! ### Rate Uniqueness, Exponential Equivalence Transfer, and Borel–Cantelli Concentration -/

section UniquenessAndTransfer

variable {ι X : Type*}

private lemma ofReal_neg_lt_of_neg_lt {r : ℝ} (hr0 : 0 ≤ -r) {b : ℝ≥0∞}
    (h : -(b : EReal) < (r : EReal)) : ENNReal.ofReal (-r) < b := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0,
    EReal.coe_neg]
  simpa using EReal.neg_lt_neg_iff.2 h

private lemma coe_le_coe_ennreal_of_ofReal_le {r : ℝ} {b : ℝ≥0∞} (h : ENNReal.ofReal r ≤ b) :
    (r : EReal) ≤ (b : EReal) :=
  (EReal.coe_le_coe (le_max_left r 0)).trans
    (EReal.coe_ennreal_ofReal.symm.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.2 h))

private lemma neg_coe_sInf_image_le_iff {I : X → ℝ≥0∞} {S : Set X} {a : EReal} :
    -(↑(sInf (I '' S)) : EReal) ≤ a ↔ ∀ x ∈ S, -(I x : EReal) ≤ a := by
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]

private lemma limsup_mul_log_mono_set [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hAB))
      (by exact_mod_cast (ε i).val_nonneg))

private lemma regular_open_nhds_sInf_limsup_le [TopologicalSpace X] [RegularSpace X]
    [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I : X → ℝ≥0∞} (h : HasLDP l ε μ I) (x : X) :
    sInf ((fun G : Set X ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) ≤ -(I x : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · refine sInf_le_of_le ⟨Set.univ, ⟨isOpen_univ, trivial⟩, rfl⟩
      ((h.upper_bound Set.univ isClosed_univ).trans ?_)
    have huniv : -((⨅ y ∈ (Set.univ : Set X), I y : ℝ≥0∞) : EReal) ≤ 0 := by
      simp [EReal.coe_ennreal_nonneg]
    exact huniv.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le
  · have hU := (h.lowerSemicontinuous.isOpen_preimage (ENNReal.ofReal (-z))).mem_nhds
      (ofReal_neg_lt_of_neg_lt hz0 hz)
    obtain ⟨G, ⟨hGx, hGclosed⟩, hGsub⟩ := (closed_nhds_basis x).mem_iff.1 hU
    have hcl_sub : closure (interior G) ⊆ {y : X | ENNReal.ofReal (-z) < I y} :=
      (closure_mono interior_subset).trans (hGclosed.closure_subset.trans hGsub)
    have hGint : IsOpen (interior G) ∧ x ∈ interior G :=
      ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 hGx⟩
    refine sInf_le_of_le ⟨interior G, hGint, rfl⟩ ?_
    exact (limsup_mul_log_mono_set subset_closure).trans
      ((h.upper_bound _ isClosed_closure).trans
        (EReal.neg_le_of_neg_le (EReal.coe_neg z ▸
          coe_le_coe_ennreal_of_ofReal_le (le_iInf₂ fun y hy ↦ (hcl_sub hy).le))))

/-- **Pointwise lower-limit rate formula on regular spaces.** If `μ` satisfies `HasLDP l ε μ I`
on a regular space `X` along a nontrivial filter `l`, then `-(I x : EReal)` equals the infimum
over open neighborhoods `G` of `x` of `liminf (fun i ↦ ε i * log (μ i G)) l`. -/
theorem HasLDP.neg_apply_eq_sInf_liminf [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) := by
  refine le_antisymm (le_sInf ?_) ((le_sInf ?_).trans (regular_open_nhds_sInf_limsup_le h x))
  · rintro _ ⟨G, ⟨hG, hxG⟩, rfl⟩
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hxG))).trans
      (h.lower_bound G hG)
  · rintro _ ⟨G, hG, rfl⟩; exact sInf_le_of_le ⟨G, hG, rfl⟩ liminf_le_limsup

/-- **Pointwise upper-limit rate formula on regular spaces.** If `μ` satisfies `HasLDP l ε μ I`
on a regular space `X` along a nontrivial filter `l`, then `-(I x : EReal)` equals the infimum
over open neighborhoods `G` of `x` of `limsup (fun i ↦ ε i * log (μ i G)) l`. -/
theorem HasLDP.neg_apply_eq_sInf_limsup [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) := by
  refine le_antisymm (h.neg_apply_eq_sInf_liminf x ▸ le_sInf ?_)
    (regular_open_nhds_sInf_limsup_le h x)
  rintro _ ⟨G, hG, rfl⟩; exact sInf_le_of_le ⟨G, hG, rfl⟩ liminf_le_limsup

/-- **Uniqueness of the rate function on regular spaces.** On a regular topological space along a
nontrivial filter `l`, a family of measures admits at most one rate function for `HasLDP`. -/
theorem HasLDP.rate_unique [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I₁ I₂ : X → ℝ≥0∞} (h₁ : HasLDP l ε μ I₁) (h₂ : HasLDP l ε μ I₂) :
    I₁ = I₂ :=
  funext fun x ↦ EReal.coe_ennreal_injective (neg_injective
    ((h₁.neg_apply_eq_sInf_liminf x).trans (h₂.neg_apply_eq_sInf_liminf x).symm))

private lemma locallyCompact_open_nhds_sInf_limsup_le [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasWeakLDP l ε μ I) (x : X) :
    sInf ((fun G : Set X ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) ≤ -(I x : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · obtain ⟨K, hKcpt, hxK⟩ := exists_compact_mem_nhds x
    have hKint : IsOpen (interior K) ∧ x ∈ interior K :=
      ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 hxK⟩
    refine sInf_le_of_le ⟨interior K, hKint, rfl⟩ ?_
    have hnonneg : -(↑(sInf (I '' K)) : EReal) ≤ 0 := by simp [EReal.coe_ennreal_nonneg]
    exact (limsup_mul_log_mono_set interior_subset).trans
      ((h.upper_bound K hKcpt).trans (hnonneg.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le))
  · have hU := (h.lowerSemicontinuous.isOpen_preimage (ENNReal.ofReal (-z))).mem_nhds
      (ofReal_neg_lt_of_neg_lt hz0 hz)
    obtain ⟨K, hxK, hKsub, hKcpt⟩ := local_compact_nhds hU
    have hKint : IsOpen (interior K) ∧ x ∈ interior K :=
      ⟨isOpen_interior, mem_interior_iff_mem_nhds.2 hxK⟩
    refine sInf_le_of_le ⟨interior K, hKint, rfl⟩ ?_
    refine (limsup_mul_log_mono_set interior_subset).trans
      ((h.upper_bound K hKcpt).trans
        (EReal.neg_le_of_neg_le (EReal.coe_neg z ▸
          coe_le_coe_ennreal_of_ofReal_le (le_sInf ?_))))
    rintro _ ⟨y, hy, rfl⟩; exact (hKsub hy).le

/-- **Pointwise lower-limit rate formula for weak LDP on locally compact spaces.** -/
theorem HasWeakLDP.neg_apply_eq_sInf_liminf [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasWeakLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) := by
  refine le_antisymm (le_sInf ?_) ((le_sInf ?_).trans (locallyCompact_open_nhds_sInf_limsup_le h x))
  · rintro _ ⟨G, ⟨hG, hxG⟩, rfl⟩
    exact (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (sInf_le (Set.mem_image_of_mem I hxG)))).trans (h.lower_bound G hG)
  · rintro _ ⟨G, hG, rfl⟩; exact sInf_le_of_le ⟨G, hG, rfl⟩ liminf_le_limsup

/-- **Pointwise upper-limit rate formula for weak LDP on locally compact spaces.** -/
theorem HasWeakLDP.neg_apply_eq_sInf_limsup [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    {μ : ι → Measure X} {I : X → ℝ≥0∞} (h : HasWeakLDP l ε μ I) (x : X) :
    -(I x : EReal) = sInf ((fun G : Set X ↦
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l) ''
      {G : Set X | IsOpen G ∧ x ∈ G}) := by
  refine le_antisymm (h.neg_apply_eq_sInf_liminf x ▸ le_sInf ?_)
    (locallyCompact_open_nhds_sInf_limsup_le h x)
  rintro _ ⟨G, hG, rfl⟩; exact sInf_le_of_le ⟨G, hG, rfl⟩ liminf_le_limsup

/-- **Uniqueness of weak LDP rate functions on locally compact spaces.** Along a nontrivial
filter `l`, a family of measures on a locally compact space admits at most one rate function for
`HasWeakLDP`. -/
theorem HasWeakLDP.rate_unique [TopologicalSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    {I₁ I₂ : X → ℝ≥0∞} (h₁ : HasWeakLDP l ε μ I₁)
    (h₂ : HasWeakLDP l ε μ I₂) :
    I₁ = I₂ :=
  funext fun x ↦ EReal.coe_ennreal_injective (neg_injective
    ((h₁.neg_apply_eq_sInf_liminf x).trans (h₂.neg_apply_eq_sInf_liminf x).symm))

/-- **Open-set lower-bound transfer under exponential equivalence.** On a Borel pseudometric space
with `ε → 0`, if the pushforward laws `(P i).map (Y i)` satisfy the open-set LDP lower bound with
`I : X → ℝ≥0∞` and `Y` is exponentially equivalent to `Z`, then `(P i).map (Z i)` satisfies
the same open-set lower bound (without assuming `I` is good or lower semicontinuous). -/
theorem lower_bound_of_areExponentiallyEquivalent [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y Z : ∀ i, Ω i → X} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (heq : AreExponentiallyEquivalent l ε P Y Z) {I : X → ℝ≥0∞}
    (hlow : ∀ G : Set X, IsOpen G →
      -(↑(sInf (I '' G)) : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Y i)) G)) l)
    (G : Set X) (hG : IsOpen G) :
    -(↑(sInf (I '' G)) : EReal) ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Z i)) G)) l := by
  rw [neg_coe_sInf_image_le_iff]
  intro x hxG
  rcases eq_top_or_lt_top (I x) with hx_top | _
  · simp [hx_top]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hG x hxG
  set δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hle_ball : -(I x : EReal) ≤
      liminf (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Y i)) (Metric.ball x δ))) l :=
    (neg_coe_sInf_image_le_iff.1 (hlow _ Metric.isOpen_ball)) x (Metric.mem_ball_self hδ_pos)
  have hsub_meas : ∀ i, ((P i).map (Y i)) (Metric.ball x δ) ≤
      ((P i).map (Z i)) G + P i {ω | δ < dist (Y i ω) (Z i ω)} := by
    intro i
    rw [Measure.map_apply (hY i) Metric.isOpen_ball.measurableSet,
      Measure.map_apply (hZ i) hG.measurableSet]
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hd : δ < dist (Y i ω) (Z i ω)
    · exact Or.inr hd
    · refine Or.inl (hr_sub ?_)
      simp only [Set.mem_preimage, Metric.mem_ball] at hω ⊢
      have hd' : dist (Y i ω) (Z i ω) ≤ δ := not_lt.1 hd
      have htri : dist (Z i ω) x ≤ dist (Y i ω) (Z i ω) + dist (Y i ω) x := by
        rw [dist_comm (Y i ω) (Z i ω)]; exact dist_triangle (Z i ω) (Y i ω) x
      linarith [show 2 * δ = r by ring]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  obtain ⟨z', hz_z', hz'_I⟩ := EReal.exists_between_coe_real hz
  have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  have hev2 : ∀ᶠ i in l, (ε i : ℝ) * Real.log 2 < (z' - z) / 2 :=
    (tendsto_order.1 hc).2 _ (by linarith [EReal.coe_lt_coe_iff.1 hz_z'])
  have hbot : limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (P i {ω | δ < dist (Y i ω) (Z i ω)})) l < (z - 1 : ℝ) := by
    rw [heq δ hδ_pos]; exact EReal.bot_lt_coe _
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le hz'_I hle_ball), hev2,
    eventually_lt_of_limsup_lt hbot] with i hi1 hi2 hi3
  set c_i : ℝ := (ε i : ℝ) * Real.log 2
  set d_i : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z i ω)})
  have hlt_max := lt_of_lt_of_le hi1
    ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub_meas i))
      (by exact_mod_cast (ε i).val_nonneg)).trans (mul_log_add_le_coe_add_max _ _ _))
  rcases le_total (((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Z i)) G)) d_i with
    hle_m | hle_m
  · rw [max_eq_right hle_m] at hlt_max
    have hbad : (c_i : EReal) + d_i < (z' : EReal) := by
      refine (add_le_add (EReal.coe_le_coe_iff.2 hi2.le) hi3.le).trans_lt ?_
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.1 hz_z']
    exact absurd (lt_trans hlt_max hbad) (lt_irrefl _)
  · rw [max_eq_left hle_m] at hlt_max
    have hgood : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.1 hz_z']
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (lt_trans hgood hlt_max) (add_le_add_right hcontr.le (c_i : EReal))

/-- **Full good-rate LDP transfer under exponential equivalence.** On a Borel metric space `X` with
`ε → 0`, if `(P i).map (Y i)` satisfies `HasLDP l ε _ I` with a good rate function `I` and `Y`
is exponentially equivalent to `Z`, then `(P i).map (Z i)` also satisfies `HasLDP l ε _ I`. -/
theorem HasLDP.of_areExponentiallyEquivalent [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y Z : ∀ i, Ω i → X} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (heq : AreExponentiallyEquivalent l ε P Y Z) {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I)
    (h : HasLDP l ε (fun i ↦ (P i).map (Y i)) I) :
    HasLDP l ε (fun i ↦ (P i).map (Z i)) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := sInf_image (f := I) (s := G) ▸
    lower_bound_of_areExponentiallyEquivalent hε hY hZ heq
      (fun U hU ↦ sInf_image (f := I) (s := U) ▸ h.lower_bound U hU) G hG
  upper_bound F hF := by
    rcases F.eq_empty_or_nonempty with rfl | _
    · simpa using h.upper_bound ∅ isClosed_empty
    have hbound_δ : ∀ δ : ℝ, 0 < δ →
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Z i)) F)) l ≤
          -((⨅ y ∈ Metric.cthickening δ F, I y : ℝ≥0∞) : EReal) := fun δ hδ ↦ by
      have hFδ_closed : IsClosed (Metric.cthickening δ F) := Metric.isClosed_cthickening
      have hmeas : ∀ i, ((P i).map (Z i)) F ≤
          ((P i).map (Y i)) (Metric.cthickening δ F) + P i {ω | δ < dist (Y i ω) (Z i ω)} := by
        intro i
        rw [Measure.map_apply (hZ i) hF.measurableSet,
          Measure.map_apply (hY i) hFδ_closed.measurableSet]
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        exact if hd : δ < dist (Y i ω) (Z i ω) then Or.inr hd
          else Or.inl (Metric.mem_cthickening_of_dist_le _ _ δ F hω (not_lt.1 hd))
      refine ((limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas i))
          (by exact_mod_cast (ε i).val_nonneg))).trans_eq ?_).trans (h.upper_bound _ hFδ_closed)
      rw [limsup_mul_log_add hε, heq δ hδ, max_bot_right]
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · have hnonneg : -((⨅ y ∈ Metric.cthickening 1 F, I y : ℝ≥0∞) : EReal) ≤ 0 := by
        simp [EReal.coe_ennreal_nonneg]
      exact (hbound_δ 1 zero_lt_one).trans
        (hnonneg.trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le)
    · have hrz : ENNReal.ofReal (-z) < ⨅ y ∈ F, I y := ofReal_neg_lt_of_neg_lt hz0 hz
      have hK : IsCompact {y : X | I y ≤ ENNReal.ofReal (-z)} :=
        hI.isCompact_sublevel _ ENNReal.ofReal_ne_top
      have hdisj : Disjoint {y : X | I y ≤ ENNReal.ofReal (-z)} F :=
        Set.disjoint_left.2 fun y hy hyF ↦ not_lt_of_ge ((biInf_le _ hyF).trans hy) hrz
      obtain ⟨δ, hδ_pos, hdisj_δ⟩ := hdisj.exists_cthickenings hK hF
      have hsub_disj : Disjoint {y : X | I y ≤ ENNReal.ofReal (-z)} (Metric.cthickening δ F) :=
        hdisj_δ.mono_left (Metric.self_subset_cthickening _)
      refine (hbound_δ δ hδ_pos).trans
        (EReal.neg_le_of_neg_le (EReal.coe_neg z ▸
          coe_le_coe_ennreal_of_ofReal_le (le_iInf₂ fun y hy ↦ ?_)))
      by_contra hlt
      exact Set.disjoint_left.1 hsub_disj (le_of_lt (not_le.1 hlt)) hy

/-- A good rate function `I` on a pseudometric space whose unique zero is `x₀` has strictly
positive infimum outside every open ball `Metric.ball x₀ δ` (`δ > 0`). -/
theorem sInf_compl_ball_pos_of_unique_zero [PseudoMetricSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < sInf (I '' (Metric.ball x₀ δ)ᶜ) := by
  by_contra hnot
  have h0 : sInf (I '' (Metric.ball x₀ δ)ᶜ) = 0 := le_antisymm (not_lt.1 hnot) bot_le
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩ :=
    sInf_lt_iff.1 (by simp [h0] : sInf (I '' (Metric.ball x₀ δ)ᶜ) < 1)
  set K : Set X := {y : X | I y ≤ 1} ∩ (Metric.ball x₀ δ)ᶜ
  have hKcpt : IsCompact K :=
    (hI.isCompact_sublevel 1 (by simp)).inter_right Metric.isOpen_ball.isClosed_compl
  have hKne : K.Nonempty := ⟨y₁, ⟨hy₁_lt.le, hy₁⟩⟩
  obtain ⟨y₀, ⟨-, hy₀_ball⟩, hmin⟩ :=
    (hI.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hKne hKcpt
  have hy₀_zero : I y₀ = 0 := by
    refine le_antisymm (h0 ▸ le_sInf ?_) bot_le
    rintro _ ⟨y, hy, rfl⟩
    exact if hy1 : I y ≤ 1 then hmin ⟨hy1, hy⟩
      else (hmin ⟨hy₁_lt.le, hy₁⟩).trans (hy₁_lt.le.trans (not_le.1 hy1).le)
  exact hy₀_ball (by rw [(hzero y₀).1 hy₀_zero]; exact Metric.mem_ball_self hδ)

/-- **Borel–Cantelli summability of large-deviation tails.** For a finite measure `P` and
measurable maps `Y n : Ω → X` into a Borel metric space `X` whose laws satisfy `HasLDP` at speed
`ε n = ((n + 1 : ℝ≥0))⁻¹` with rate `I`, if `0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)` then
`∑' n, P.real {ω | δ ≤ dist (Y n ω) x₀}` is summable. -/
theorem summable_measureReal_dist_ge_of_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℕ → Ω → X} (hY : ∀ n, Measurable (Y n)) {I : X → ℝ≥0∞}
    (h : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ P.map (Y n)) I)
    {x₀ : X} {δ : ℝ} (hc : 0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)) :
    Summable (fun n : ℕ ↦ P.real {ω | δ ≤ dist (Y n ω) x₀}) := by
  set F : Set X := (Metric.ball x₀ δ)ᶜ
  have hF_closed : IsClosed F := Metric.isOpen_ball.isClosed_compl
  have hF_pre : ∀ n, (Y n) ⁻¹' F = {ω | δ ≤ dist (Y n ω) x₀} := fun n ↦ by
    ext ω; simp [F]
  obtain ⟨γ, h0γ, hγc⟩ := EReal.exists_between_coe_real (EReal.coe_ennreal_pos.2 hc)
  have hγ_pos : 0 < γ := EReal.coe_pos.1 h0γ
  have hup : limsup (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log ((P.map (Y n)) F)) atTop < (-γ : EReal) :=
    lt_of_le_of_lt (sInf_image (f := I) (s := F) ▸ h.upper_bound F hF_closed)
      (by simpa using EReal.neg_lt_neg_iff.2 hγc)
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-γ) * (Real.exp (-γ)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_lt_of_limsup_lt hup] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  rw [Measure.map_apply (hY n) hF_closed.measurableSet, hF_pre] at hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases eq_or_ne (P {ω | δ ≤ dist (Y n ω) x₀}) 0 with hp0 | hp0
  · simp [Measure.real, hp0, mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)]
  · have hptop : P {ω | δ ≤ dist (Y n ω) x₀} ≠ ∞ := measure_ne_top P _
    have hp_pos : 0 < P.real {ω | δ ≤ dist (Y n ω) x₀} := ENNReal.toReal_pos hp0 hptop
    rw [ENNReal.log_pos_real hp0 hptop] at hn
    norm_cast at hn; rw [NNReal.coe_inv] at hn; push_cast at hn
    rw [inv_mul_lt_iff₀ hn1_pos] at hn
    have hlog : Real.log (P.real {ω | δ ≤ dist (Y n ω) x₀}) ≤ -γ * ((n : ℝ) + 1) := by
      change Real.log (P {ω | δ ≤ dist (Y n ω) x₀}).toReal ≤ _; linarith
    refine (Real.exp_log hp_pos).symm.trans_le ((Real.exp_le_exp.2 hlog).trans_eq ?_)
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- **Almost-sure convergence from an LDP via Borel–Cantelli.** If `Y n : Ω → X` are measurable
maps into a Borel metric space whose laws satisfy `HasLDP` at speed `((n + 1 : ℝ≥0))⁻¹` and
`0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)` holds for every `δ > 0`, then `Y n → x₀` `P`-a.e. -/
theorem ae_tendsto_of_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℕ → Ω → X} (hY : ∀ n, Measurable (Y n)) {I : X → ℝ≥0∞}
    (h : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ P.map (Y n)) I)
    {x₀ : X} (hc : ∀ δ : ℝ, 0 < δ → 0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 x₀) := by
  have hbc : ∀ k : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, dist (Y n ω) x₀ < ((k : ℝ) + 1)⁻¹ := by
    intro k
    set rk : ℝ := ((k : ℝ) + 1)⁻¹
    have hk : 0 < rk := by positivity
    have hsum := summable_measureReal_dist_ge_of_hasLDP hY h (hc _ hk)
    have htsum : (∑' n : ℕ, P {ω | rk ≤ dist (Y n ω) x₀}) ≠ ∞ := by
      have hconv : (fun n : ℕ ↦ P {ω | rk ≤ dist (Y n ω) x₀}) =
          fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | rk ≤ dist (Y n ω) x₀}) :=
        funext fun n ↦ (ofReal_measureReal (measure_ne_top P _)).symm
      rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk_inv : ((k : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (lt_trans hk (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  exact ⟨N, fun n hn ↦ (hN n hn).trans hk_inv⟩

/-- **Almost-sure convergence when a good rate function has a unique zero.** Specialization of
`ae_tendsto_of_hasLDP` to any good rate function `I` satisfying `∀ x, I x = 0 ↔ x = x₀`. -/
theorem ae_tendsto_of_hasLDP_of_unique_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℕ → Ω → X} (hY : ∀ n, Measurable (Y n)) {I : X → ℝ≥0∞}
    (h : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ P.map (Y n)) I)
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 x₀) :=
  ae_tendsto_of_hasLDP hY h fun _ hδ ↦ sInf_compl_ball_pos_of_unique_zero hI hzero hδ

end UniquenessAndTransfer

/-! ### Non-Vacuity and Strict Separation Witnesses on `ℝ` -/

section Witnesses

/-- Constant Dirac mass `Measure.dirac x₀` on `ℝ` satisfies the full `HasLDP` along `atTop` at
speed `((n + 1 : ℝ≥0))⁻¹` with rate `0` at `x₀` and `∞` elsewhere. -/
theorem hasLDP_dirac_real (x₀ : ℝ) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun _ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) := by
  classical
  have hEq : Set.indicator ({x₀}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) =
      fun x : ℝ ↦ if x = x₀ then 0 else ∞ := funext fun x ↦ by simp [Set.indicator_apply]
  exact hEq ▸ hasLDP_dirac atTop (Eventually.of_forall fun _ ↦ by positivity) x₀

/-- Constant Dirac mass `Measure.dirac x₀` on `ℝ` satisfies `HasWeakLDP` along `atTop` at speed
`((n + 1 : ℝ≥0))⁻¹`. -/
theorem hasWeakLDP_dirac_real (x₀ : ℝ) :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun _ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) :=
  (hasLDP_dirac_real x₀).hasWeakLDP

/-- Constant Dirac mass `Measure.dirac x₀` on `ℝ` is exponentially tight along `atTop` at speed
`((n + 1 : ℝ≥0))⁻¹`. -/
theorem isExponentiallyTight_dirac_real (x₀ : ℝ) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ ↦ Measure.dirac x₀) := fun M ↦ ⟨{x₀}, isCompact_singleton, by
  have hEq : (fun i : ℕ ↦ ((((i + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (Measure.dirac x₀ ({x₀} : Set ℝ)ᶜ)) = fun _ ↦ (⊥ : EReal) := by
    ext i
    have hnot : x₀ ∉ ({x₀} : Set ℝ)ᶜ := by simp
    simp only [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
      Set.indicator_of_notMem hnot, ENNReal.log_zero]
    exact coe_nnreal_mul_bot_of_pos (by positivity)
  rw [hEq, limsup_const_bot, ← EReal.coe_neg]
  exact EReal.bot_lt_coe _⟩

private lemma escaping_dirac_notMem_eventually {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ∉ K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine eventually_atTop.2 ⟨N, fun n hn hmem ↦ ?_⟩
  have hdist : |(n : ℝ)| ≤ R := by simpa [Real.dist_eq] using hR hmem
  linarith [lt_of_lt_of_le hN (by exact_mod_cast hn : (N : ℝ) ≤ n), le_abs_self (n : ℝ)]

/-- **Escaping Dirac masses satisfy `HasWeakLDP` with identically infinite rate.** On `ℝ`, the
family `n ↦ Measure.dirac (n : ℝ)` along `atTop` at speed `((n + 1 : ℝ≥0))⁻¹` satisfies
`HasWeakLDP` with rate `fun _ ↦ ∞`. -/
theorem hasWeakLDP_escaping_dirac_real :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ Measure.dirac (n : ℝ)) (fun _ : ℝ ↦ ∞) where
  lowerSemicontinuous := lowerSemicontinuous_const
  lower_bound G _ := by
    rcases G.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · simp only [Set.image_empty, sInf_empty]; exact bot_le
    · have htop : sInf ((fun _ : ℝ ↦ (∞ : ℝ≥0∞)) '' G) = ∞ := by
        refine le_antisymm le_top (le_sInf ?_)
        rintro _ ⟨_, -, rfl⟩; exact le_rfl
      rw [htop]; exact bot_le
  upper_bound K hK := by
    have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log (Measure.dirac (n : ℝ) K)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [escaping_dirac_notMem_eventually hK] with n hn
      simp only [Measure.dirac_apply' _ hK.isClosed.measurableSet, Set.indicator_of_notMem hn,
        ENNReal.log_zero]
      exact coe_nnreal_mul_bot_of_pos (by positivity)
    rw [limsup_congr hEq, limsup_const_bot]; exact bot_le

/-- **Escaping Dirac masses fail exponential tightness.** The sequence
`n ↦ Measure.dirac (n : ℝ)` on `ℝ` is not exponentially tight along `atTop` at speed
`((n + 1 : ℝ≥0))⁻¹`. -/
theorem not_isExponentiallyTight_escaping_dirac_real :
    ¬ IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n : ℕ ↦ Measure.dirac (n : ℝ)) := by
  intro ht
  obtain ⟨K, hK, hKc⟩ := ht 1
  have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (Measure.dirac (n : ℝ) Kᶜ)) =ᶠ[atTop] fun _ ↦ (0 : EReal) := by
    filter_upwards [escaping_dirac_notMem_eventually hK] with n hn
    simp [Measure.dirac_apply' _ hK.isClosed.isOpen_compl.measurableSet, hn]
  rw [limsup_congr hEq, limsup_const] at hKc
  have hnot : ¬ ((0 : EReal) < -(((1 : ℝ≥0) : ℝ) : EReal)) := by
    rw [← EReal.coe_zero, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num
  exact hnot hKc

/-- **Escaping Dirac masses fail the full `HasLDP` for every rate function.** Although
`n ↦ Measure.dirac (n : ℝ)` satisfies `HasWeakLDP` with rate `fun _ ↦ ∞`, there is no rate
function `I : ℝ → ℝ≥0∞` for which it satisfies `HasLDP`. -/
theorem not_hasLDP_escaping_dirac_real (I : ℝ → ℝ≥0∞) :
    ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun n : ℕ ↦ Measure.dirac (n : ℝ)) I := by
  intro h
  have hI_top : I = fun _ : ℝ ↦ ∞ :=
    HasWeakLDP.rate_unique h.hasWeakLDP hasWeakLDP_escaping_dirac_real
  have h0 : sInf (Set.range I) = 0 := h.sInf_range_eq_zero
  rw [hI_top, Set.range_const, sInf_singleton] at h0
  exact ENNReal.top_ne_zero h0

/-- Negative witness for `HasWeakLDP` on `ℝ`: the constant Dirac mass `Measure.dirac x₀` does not
satisfy `HasWeakLDP` with the identically infinite rate `fun _ ↦ ∞`. -/
theorem not_hasWeakLDP_dirac_real_top (x₀ : ℝ) :
    ¬ HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ ↦ Measure.dirac x₀) (fun _ : ℝ ↦ ∞) := by
  intro h
  have hK := h.upper_bound {x₀} isCompact_singleton
  have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (Measure.dirac x₀ {x₀})) = fun _ ↦ (0 : EReal) := by
    ext n; simp [Measure.dirac_apply' _ (measurableSet_singleton x₀)]
  rw [hEq, limsup_const, Set.image_singleton, sInf_singleton] at hK
  exact absurd hK (by simp)

/-- Positive witness for `AreExponentiallyEquivalent` on `ℝ`: any constant family of maps on the
nontrivial probability space `(ℝ, Measure.dirac 0)` is exponentially equivalent to itself. -/
theorem areExponentiallyEquivalent_const_real (a : ℝ) :
    AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) (fun _ _ ↦ a) (fun _ _ ↦ a) :=
  AreExponentiallyEquivalent.refl (Eventually.of_forall fun _ ↦ by positivity) _ _

/-- Negative witness for `AreExponentiallyEquivalent` on `ℝ`: distinct constant maps `a ≠ b` on
`(ℝ, Measure.dirac 0)` are not exponentially equivalent. -/
theorem not_areExponentiallyEquivalent_const_real {a b : ℝ} (hab : a ≠ b) :
    ¬ AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
        (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) (fun _ _ ↦ a) (fun _ _ ↦ b) := by
  intro h
  have hdist : 0 < dist a b := dist_pos.2 hab
  have hhalf := h (dist a b / 2) (half_pos hdist)
  have hset : {ω : ℝ | dist a b / 2 < dist a b} = Set.univ := by
    ext ω; simp [half_lt_self hdist]
  simp only [hset, measure_univ, ENNReal.log_one, mul_zero, limsup_const] at hhalf
  exact EReal.zero_ne_bot hhalf

end Witnesses

end TauCeti.Probability

namespace PaperLib.Probability.LargeDeviations

open TauCeti.Probability

/-! ### Good Rate Function Attainment, Stability, and Contraction Functoriality -/

section GoodRateFunction

variable {X Y : Type*}

/-- Every sublevel set `{x | I x ≤ α}` of a good rate function is closed. -/
theorem goodRateFunction_isClosed_sublevel [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (α : ℝ≥0∞) :
    IsClosed {x : X | I x ≤ α} :=
  lowerSemicontinuous_iff_isClosed_preimage.mp hI.lowerSemicontinuous α

/-- A good rate function whose global infimum is `0` attains the minimum value `0` at some
point. -/
theorem goodRateFunction_infimum_zero_attained [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (hinf : sInf (Set.range I) = 0) :
    ∃ x₀ : X, I x₀ = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [Set.range_eq_empty] at hinf
  · have hbi : (⨅ x ∈ (Set.univ : Set X), I x) = 0 := by
      simpa [sInf_range] using hinf
    obtain ⟨x₀, -, hx₀⟩ := hI.exists_eq_biInf isClosed_univ Set.univ_nonempty
    exact ⟨x₀, hx₀.trans hbi⟩

/-- Any lower semicontinuous function dominating a good rate function is itself a good rate
function. -/
theorem isGoodRateFunction_mono_of_lsc [TopologicalSpace X] {I₁ I₂ : X → ℝ≥0∞}
    (hI₁ : IsGoodRateFunction I₁) (hI₂ : LowerSemicontinuous I₂)
    (hle : ∀ x, I₁ x ≤ I₂ x) :
    IsGoodRateFunction I₂ := by
  refine ⟨hI₂, fun α hα ↦ ?_⟩
  have hsub : {x : X | I₂ x ≤ α} ⊆ {x : X | I₁ x ≤ α} := fun x hx ↦ (hle x).trans hx
  have hclosed : IsClosed {x : X | I₂ x ≤ α} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp hI₂ α
  exact (hI₁.isCompact_sublevel α hα).of_isClosed_subset hclosed hsub

/-- Shifting a good rate function upward by any constant `c : ℝ≥0∞` preserves goodness. -/
theorem isGoodRateFunction_add_const [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (c : ℝ≥0∞) :
    IsGoodRateFunction (fun x ↦ I x + c) := by
  by_cases hc : c = ∞
  · subst hc
    have hconst : (fun x : X ↦ I x + ∞) = fun _ ↦ ∞ := by funext x; simp
    rw [hconst]
    refine ⟨lowerSemicontinuous_const, fun α hα ↦ ?_⟩
    have hempty : {x : X | (∞ : ℝ≥0∞) ≤ α} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hle
      exact hα (top_unique hle)
    rw [hempty]
    exact isCompact_empty
  · have hlsc : LowerSemicontinuous (fun x ↦ I x + c) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro α
      change IsClosed {x : X | I x + c ≤ α}
      by_cases hα : c ≤ α
      · have heq : {x : X | I x + c ≤ α} = {x : X | I x ≤ α - c} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hx
            exact ENNReal.le_sub_of_add_le_right hc hx
          · intro hx
            calc
              I x + c ≤ (α - c) + c := add_le_add_left hx c
              _ = α := tsub_add_cancel_of_le hα
        rw [heq]
        exact goodRateFunction_isClosed_sublevel hI (α - c)
      · have hempty : {x : X | I x + c ≤ α} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hx
          exact hα (le_add_self.trans hx)
        rw [hempty]
        exact isClosed_empty
    exact isGoodRateFunction_mono_of_lsc hI hlsc fun _ ↦ le_self_add

/-- Precomposing a good rate function with a closed embedding yields a good rate function. -/
theorem isGoodRateFunction_comp_isClosedEmbedding [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {J : Y → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (hf : Topology.IsClosedEmbedding f) :
    IsGoodRateFunction (J ∘ f) := by
  refine ⟨hJ.lowerSemicontinuous.comp hf.continuous, fun α hα ↦ ?_⟩
  have hsub : {x : X | (J ∘ f) x ≤ α} = f ⁻¹' {y : Y | J y ≤ α} := rfl
  rw [hsub]
  exact hf.isCompact_preimage (hJ.isCompact_sublevel α hα)

/-- On a `T1` space, the Dirac indicator rate `Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)` is a good
rate function. -/
theorem isGoodRateFunction_indicator_compl_singleton [TopologicalSpace X] [T1Space X] (x₀ : X) :
    IsGoodRateFunction (Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) := by
  refine ⟨isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le, ?_⟩
  intro α hα
  have hsub :
      {x : X | Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) x ≤ α} = {x₀} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      rw [Set.indicator_of_mem hne] at hx
      exact hα (top_unique hx)
    · rintro rfl
      simp
  rw [hsub]
  exact isCompact_singleton

end GoodRateFunction

section Contraction

variable {X Y Z : Type*}

/-- Contracting along the identity map leaves any rate function unchanged. -/
@[simp]
theorem contractedRate_id (I : X → ℝ≥0∞) : contractedRate id I = I := by
  funext x
  rw [contractedRate_apply]
  simp

/-- Functoriality of contracted rate functions under composition of maps. -/
theorem contractedRate_comp (g : Y → Z) (f : X → Y) (I : X → ℝ≥0∞) :
    contractedRate (g ∘ f) I = contractedRate g (contractedRate f I) := by
  funext z
  rw [contractedRate_apply, contractedRate_apply, iInf_contractedRate]
  rfl

/-- Contraction is monotone in the underlying rate function. -/
theorem contractedRate_mono_rate (f : X → Y) {I₁ I₂ : X → ℝ≥0∞}
    (hle : ∀ x, I₁ x ≤ I₂ x) :
    ∀ y, contractedRate f I₁ y ≤ contractedRate f I₂ y := fun y ↦ by
  rw [contractedRate_apply, contractedRate_apply]
  exact iInf₂_mono fun x _ ↦ hle x

/-- Outside the range of `f`, the contracted rate function equals `∞`. -/
theorem contractedRate_eq_top_of_notMem_range {f : X → Y} {I : X → ℝ≥0∞} {y : Y}
    (hy : y ∉ Set.range f) :
    contractedRate f I y = ∞ := by
  rw [contractedRate_apply]
  have hempty : f ⁻¹' {y} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hfx
    exact hy ⟨x, hfx⟩
  simp [hempty]

/-- Along an injective map `f`, the contracted rate recovers `I` on `Set.range f`. -/
theorem contractedRate_eq_of_injective {f : X → Y} (hf : Function.Injective f)
    (I : X → ℝ≥0∞) (x : X) :
    contractedRate f I (f x) = I x := by
  refine le_antisymm contractedRate_le ?_
  rw [le_contractedRate_iff]
  intro x' hx'
  rw [hf hx']

/-- Contracting along an equivalence `e : X ≃ Y` acts by precomposition with `e.symm`. -/
theorem contractedRate_equiv_apply (e : X ≃ Y) (I : X → ℝ≥0∞) (y : Y) :
    contractedRate e I y = I (e.symm y) := by
  have h := contractedRate_eq_of_injective e.injective I (e.symm y)
  simpa using h

/-- Contraction preserves the global infimum of a rate function. -/
theorem sInf_range_contractedRate (f : X → Y) (I : X → ℝ≥0∞) :
    sInf (Set.range (contractedRate f I)) = sInf (Set.range I) := by
  have h := iInf_contractedRate f I Set.univ
  simpa [sInf_range] using h

/-- If `I x₀ = 0`, then the contracted rate vanishes at `f x₀`. -/
theorem contractedRate_zero_at_image (f : X → Y) {I : X → ℝ≥0∞} {x₀ : X}
    (hx₀ : I x₀ = 0) :
    contractedRate f I (f x₀) = 0 :=
  le_antisymm (contractedRate_le.trans hx₀.le) bot_le

/-- Contracting the Dirac indicator rate at `x₀` along `f` produces the Dirac indicator rate at
`f x₀`. -/
@[simp]
theorem contractedRate_indicator_compl_singleton (f : X → Y) (x₀ : X) :
    contractedRate f (Set.indicator ({x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞))) =
      Set.indicator ({f x₀}ᶜ) (fun _ ↦ (∞ : ℝ≥0∞)) := by
  funext y
  by_cases hy : y = f x₀
  · subst hy
    rw [Set.indicator_of_notMem (by simp)]
    exact contractedRate_zero_at_image f (by simp)
  · rw [Set.indicator_of_mem (show y ∈ ({f x₀} : Set Y)ᶜ from hy)]
    refine le_antisymm le_top ?_
    rw [le_contractedRate_iff]
    intro x hfx
    have hx : x ≠ x₀ := fun h ↦ hy (hfx.symm.trans (congrArg f h))
    simp [hx]

end Contraction

end PaperLib.Probability.LargeDeviations

