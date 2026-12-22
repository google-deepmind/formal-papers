module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Min-Entropy Sources, Flat $K$-Sources, and Seeded Randomness Extractors

Foundational finite-alphabet theory of min-entropy sources (`InformationTheory.IsKSource`),
flat $K$-sources (`InformationTheory.IsFlatKSource` and `InformationTheory.flatKSource`),
the Chor--Goldreich convex-hull decomposition of every $K$-source into flat $K$-sources,
weak, average-case strong, and high-probability strong seeded extractors
(`InformationTheory.IsWeakExtractor`, `InformationTheory.IsAvgStrongExtractor`,
`InformationTheory.IsStrongExtractor`) with their quantitative equivalences and flat-source
reductions, and the impossibility of deterministic (seedless) extraction.

## Main declarations

- `IsKSource`, `isKSource_def`, `isKSource_iff`, `IsKSource.apply_le`, `IsKSource.mono`,
  `IsKSource.pmfMinEntropy_ge`, `isKSource_iff_pmfMinEntropy_ge`, `IsKSource.uniformFintype`.
- `IsFlatKSource`, `isFlatKSource_def`, `isFlatKSource_iff`, `flatKSource`, `flatKSource_def`,
  `flatKSource_apply`, `isFlatKSource_flatKSource`, `isFlatKSource_uniformOfFinset`,
  `IsFlatKSource.isKSource`.
- `exists_convexComb_isFlatKSource`: convex-hull decomposition into flat $K$-sources.
- `IsWeakExtractor`, `isWeakExtractor_def`, `isWeakExtractor_iff`, `IsAvgStrongExtractor`,
  `isAvgStrongExtractor_def`, `isAvgStrongExtractor_iff`, `IsStrongExtractor`,
  `isStrongExtractor_def`, `isStrongExtractor_iff`, `IsAvgStrongExtractor.isWeakExtractor`,
  `IsStrongExtractor.isAvgStrongExtractor`, `IsAvgStrongExtractor.isStrongExtractor`,
  `statisticalDistance_convex`, `isWeakExtractor_of_forall_isFlatKSource`,
  `isAvgStrongExtractor_of_forall_isFlatKSource`.
- `not_exists_isWeakExtractor_singleton_seed`, `exists_nontrivial_isAvgStrongExtractor`,
  `exists_nontrivial_isWeakExtractor`, `exists_nontrivial_isStrongExtractor`,
  `not_exists_isWeakExtractor_fin_two_bool`.

## References

* Swastik Kopparty, Vishvajeet N, *Extracting Mergers and Projections of Partitions*,
  arXiv:2306.16915 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Min-entropy sources -/

section KSource

variable {α : Type*}

/-- A probability mass function `p : PMF α` is a `k`-source (has min-entropy at least `k` bits)
if every point mass `(p x).toReal` is at most `2 ^ (-k)`. -/
def IsKSource (k : ℝ) (p : PMF α) : Prop := ∀ x : α, (p x).toReal ≤ (2 : ℝ) ^ (-k)

/-- Definitional unfolding of `InformationTheory.IsKSource`. -/
lemma isKSource_def (k : ℝ) (p : PMF α) :
    IsKSource k p = ∀ x : α, (p x).toReal ≤ (2 : ℝ) ^ (-k) := rfl

/-- Characterization of `InformationTheory.IsKSource`. -/
@[simp, grind =]
lemma isKSource_iff {k : ℝ} {p : PMF α} :
    IsKSource k p ↔ ∀ x : α, (p x).toReal ≤ (2 : ℝ) ^ (-k) := Iff.rfl

/-- Pointwise mass bound for a `k`-source. -/
lemma IsKSource.apply_le {k : ℝ} {p : PMF α} (hp : IsKSource k p) (x : α) :
    (p x).toReal ≤ (2 : ℝ) ^ (-k) := hp x

/-- Monotonicity of `IsKSource` in the min-entropy threshold `k`. -/
theorem IsKSource.mono {k₁ k₂ : ℝ} {p : PMF α} (hp : IsKSource k₂ p) (hk : k₁ ≤ k₂) :
    IsKSource k₁ p := fun x ↦
  (hp x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hk))

private lemma iSup_pmf_pos (p : PMF α) : 0 < ⨆ x, p x :=
  let ⟨a, ha⟩ := p.support_nonempty; ((p.apply_pos_iff a).mpr ha).trans_le (le_iSup p a)

private lemma iSup_pmf_ne_top (p : PMF α) : ⨆ x, p x ≠ ∞ :=
  ((iSup_le p.coe_le_one).trans_lt ENNReal.one_lt_top).ne

/-- Equivalence bridging `IsKSource k p` to `InformationTheory.pmfMinEntropy p` (in nats). -/
theorem isKSource_iff_pmfMinEntropy_ge {k : ℝ} {p : PMF α} :
    IsKSource k p ↔ ENNReal.ofReal (k * Real.log 2) ≤ pmfMinEntropy p := by
  have hM_pos := ENNReal.toReal_pos (iSup_pmf_pos p).ne' (iSup_pmf_ne_top p)
  have hM_le1 : (⨆ x, p x).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (iSup_le p.coe_le_one)
  have hlog_nn : 0 ≤ -Real.log (⨆ x, p x).toReal :=
    neg_nonneg.mpr (Real.log_nonpos hM_pos.le hM_le1)
  have hmin : pmfMinEntropy p = ENNReal.ofReal (-Real.log (⨆ x, p x).toReal) := by
    rw [pmfMinEntropy_def, ENNReal.log_pos_real (iSup_pmf_pos p).ne' (iSup_pmf_ne_top p)]; rfl
  rw [hmin, ENNReal.ofReal_le_ofReal_iff hlog_nn, isKSource_iff]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos zero_lt_two (-k)
  have hlog_eq : Real.log ((2 : ℝ) ^ (-k)) = (-k) * Real.log 2 := Real.log_rpow zero_lt_two (-k)
  refine ⟨fun hp ↦ ?_, fun hle x ↦ ?_⟩
  · have hiSup_le : ⨆ x, p x ≤ ENNReal.ofReal ((2 : ℝ) ^ (-k)) := iSup_le fun x ↦ by
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]; exact ENNReal.ofReal_le_ofReal (hp x)
    have hM_le : (⨆ x, p x).toReal ≤ (2 : ℝ) ^ (-k) := by
      simpa [ENNReal.toReal_ofReal hpow_pos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hiSup_le
    linarith [Real.log_le_log hM_pos hM_le]
  · have hlog : Real.log (⨆ y, p y).toReal ≤ Real.log ((2 : ℝ) ^ (-k)) := by rw [hlog_eq]; linarith
    exact (ENNReal.toReal_mono (iSup_pmf_ne_top p) (le_iSup p x)).trans
      ((Real.log_le_log_iff hM_pos hpow_pos).mp hlog)

/-- A `k`-source has min-entropy at least `k * Real.log 2` nats. -/
theorem IsKSource.pmfMinEntropy_ge {k : ℝ} {p : PMF α} (hp : IsKSource k p) :
    ENNReal.ofReal (k * Real.log 2) ≤ pmfMinEntropy p :=
  isKSource_iff_pmfMinEntropy_ge.mp hp

/-- The uniform distribution `PMF.uniformFintype α` is a `(log₂ |α|)`-source. -/
theorem IsKSource.uniformFintype {α : Type*} [Fintype α] [Nonempty α] :
    IsKSource (Real.logb 2 (Fintype.card α)) (PMF.uniformFintype α) := by
  intro x
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hcard_pos]

end KSource

/-! ### Flat $K$-sources -/

section FlatKSource

variable {α : Type*}

/-- A probability mass function `p : PMF α` is a flat `K`-source if `0 < K` and `p` is uniform on
some `K`-element subset `S : Finset α`. -/
def IsFlatKSource (K : ℕ) (p : PMF α) : Prop := by
  classical
  exact ∃ S : Finset α, S.card = K ∧ 0 < K ∧
    ∀ x : α, p x = if x ∈ S then (K : ℝ≥0∞)⁻¹ else 0

/-- Definitional unfolding of `InformationTheory.IsFlatKSource`. -/
lemma isFlatKSource_def (K : ℕ) (p : PMF α) :
    IsFlatKSource K p =
      (by
        classical
        exact ∃ S : Finset α, S.card = K ∧ 0 < K ∧
          ∀ x : α, p x = if x ∈ S then (K : ℝ≥0∞)⁻¹ else 0) := rfl

/-- Characterization of `InformationTheory.IsFlatKSource` without decidability hypotheses. -/
@[simp, grind =]
lemma isFlatKSource_iff {K : ℕ} {p : PMF α} :
    IsFlatKSource K p ↔ ∃ S : Finset α, S.card = K ∧ 0 < K ∧
      (∀ x ∈ S, p x = (K : ℝ≥0∞)⁻¹) ∧ (∀ x ∉ S, p x = 0) := by
  classical
  rw [isFlatKSource_def]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨fun x hx ↦ (h x).trans (ite_eq_left hx),
      fun x hx ↦ (h x).trans (ite_eq_right hx)⟩, fun ⟨hin, hout⟩ x ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact (hin x hx).trans (ite_eq_left hx).symm
  · exact (hout x hx).trans (ite_eq_right hx).symm

/-- The flat `K`-source (uniform probability mass function) supported on a nonempty finset `S`. -/
def flatKSource (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset (fun x ↦ by classical exact if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      classical
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
        (ENNReal.natCast_ne_top S.card))
    (fun _ hx ↦ by classical exact ite_eq_right hx)

/-- Definitional unfolding of `InformationTheory.flatKSource`. -/
lemma flatKSource_def (S : Finset α) (hS : S.Nonempty) :
    flatKSource S hS =
      PMF.ofFinset (fun x ↦ by classical exact if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
        (by
          classical
          rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
            (ENNReal.natCast_ne_top S.card))
        (fun _ hx ↦ by classical exact ite_eq_right hx) := rfl

/-- Pointwise evaluation of `InformationTheory.flatKSource`. -/
@[simp, grind =]
lemma flatKSource_apply (S : Finset α) (hS : S.Nonempty) (x : α) :
    flatKSource S hS x = by classical exact if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Evaluation of `flatKSource S hS` at a member `x ∈ S`. -/
lemma flatKSource_apply_of_mem {S : Finset α} (hS : S.Nonempty) {x : α} (hx : x ∈ S) :
    flatKSource S hS x = (S.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [flatKSource_apply, ite_eq_left hx]

/-- Evaluation of `flatKSource S hS` outside `S`. -/
lemma flatKSource_apply_of_notMem {S : Finset α} (hS : S.Nonempty) {x : α} (hx : x ∉ S) :
    flatKSource S hS x = 0 := by
  classical
  rw [flatKSource_apply, ite_eq_right hx]

/-- `flatKSource S hS` is a flat `S.card`-source. -/
theorem isFlatKSource_flatKSource (S : Finset α) (hS : S.Nonempty) :
    IsFlatKSource S.card (flatKSource S hS) :=
  isFlatKSource_iff.mpr ⟨S, rfl, hS.card_pos, fun _ ↦ flatKSource_apply_of_mem hS,
    fun _ ↦ flatKSource_apply_of_notMem hS⟩

/-- For any nonempty finset `S`, `MeasureTheory.Measure.uniformOfFinset S` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOfFinset [MeasurableSpace α] (S : Finset α) (hS : S.Nonempty) :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset S) := by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.uniformOfFinset, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- The `PMF` associated to `MeasureTheory.Measure.uniformOfFinset S` coincides with
`flatKSource S hS`. -/
theorem flatKSource_eq_toPMF_uniformOfFinset [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (hS : S.Nonempty)
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset S)] :
    flatKSource S hS = (MeasureTheory.Measure.uniformOfFinset S).toPMF := by
  ext x
  rw [MeasureTheory.Measure.toPMF_apply]
  by_cases hx : x ∈ S
  · rw [flatKSource_apply_of_mem hS hx,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem hx]
  · rw [flatKSource_apply_of_notMem hS hx,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_notMem hx]

/-- The `PMF` associated to `MeasureTheory.Measure.uniformOfFinset S` is a flat
`S.card`-source. -/
theorem isFlatKSource_uniformOfFinset [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α)
    [hprob : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.uniformOfFinset S)] :
    IsFlatKSource S.card (MeasureTheory.Measure.uniformOfFinset S).toPMF := by
  have hS : S.Nonempty := by
    by_contra hemp
    have huniv : MeasureTheory.Measure.uniformOfFinset S Set.univ = 0 := by
      simp [MeasureTheory.Measure.uniformOfFinset, Finset.not_nonempty_iff_eq_empty.mp hemp]
    exact zero_ne_one (huniv.symm.trans hprob.measure_univ)
  rw [← flatKSource_eq_toPMF_uniformOfFinset S hS]
  exact isFlatKSource_flatKSource S hS

/-- Every flat `K`-source is a `(Real.logb 2 K)`-source. -/
theorem IsFlatKSource.isKSource {K : ℕ} {p : PMF α} (hp : IsFlatKSource K p) :
    IsKSource (Real.logb 2 K) p := by
  obtain ⟨S, _, hK, hin, hout⟩ := isFlatKSource_iff.mp hp
  have hpow : (2 : ℝ) ^ (-Real.logb 2 K) = (K : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (Nat.cast_pos.mpr hK)]
  intro x
  rw [hpow]
  by_cases hx : x ∈ S
  · rw [hin x hx, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [hout x hx, ENNReal.toReal_zero]; positivity

end FlatKSource

/-! ### Convex-hull decomposition into flat $K$-sources -/

section FlatKSourceConvexHull

private def stepFrac {α : Type*} (a : α → ℝ) (u v : α) (x : α) : ℝ := by
  classical
  exact let d := min (a u) (1 - a v); if x = u then a u - d else if x = v then a v + d else a x

private lemma stepFrac_self_left {α : Type*} (a : α → ℝ) (u v : α) :
    stepFrac a u v u = a u - min (a u) (1 - a v) := by classical simp [stepFrac]

private lemma stepFrac_self_right {α : Type*} (a : α → ℝ) {u v : α} (huv : u ≠ v) :
    stepFrac a u v v = a v + min (a u) (1 - a v) := by classical simp [stepFrac, huv.symm]

private lemma stepFrac_of_ne {α : Type*} (a : α → ℝ) {u v x : α} (hxu : x ≠ u) (hxv : x ≠ v) :
    stepFrac a u v x = a x := by classical simp [stepFrac, hxu, hxv]

private lemma stepFrac_nonneg {α : Type*} {a : α → ℝ} (ha0 : ∀ x, 0 ≤ a x) {u v : α}
    (hv1 : a v ≤ 1) (x : α) : 0 ≤ stepFrac a u v x := by
  by_cases hxu : x = u
  · subst hxu; rw [stepFrac_self_left]; exact sub_nonneg.mpr (min_le_left _ _)
  · by_cases hxv : x = v
    · subst hxv; rw [stepFrac_self_right a (Ne.symm hxu)]
      linarith [le_min (ha0 u) (sub_nonneg.mpr hv1), ha0 x]
    · rw [stepFrac_of_ne a hxu hxv]; exact ha0 x

private lemma stepFrac_le_one {α : Type*} {a : α → ℝ} (ha1 : ∀ x, a x ≤ 1) {u v : α}
    (hu0 : 0 ≤ a u) (hv1 : a v ≤ 1) (x : α) : stepFrac a u v x ≤ 1 := by
  by_cases hxu : x = u
  · subst hxu; rw [stepFrac_self_left]; linarith [le_min hu0 (sub_nonneg.mpr hv1), ha1 x]
  · by_cases hxv : x = v
    · subst hxv; rw [stepFrac_self_right a (Ne.symm hxu)]; linarith [min_le_right (a u) (1 - a x)]
    · rw [stepFrac_of_ne a hxu hxv]; exact ha1 x

private lemma sum_stepFrac {α : Type*} [Fintype α] (a : α → ℝ) {u v : α} (huv : u ≠ v) :
    ∑ x : α, stepFrac a u v x = ∑ x : α, a x := by
  classical
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase Finset.univ (stepFrac a u v) (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) (stepFrac a u v) hv_mem,
    ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) a hv_mem]
  have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, stepFrac a u v x =
      ∑ x ∈ (Finset.univ.erase u).erase v, a x := Finset.sum_congr rfl fun x hx ↦
    stepFrac_of_ne a (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      (Finset.mem_erase.mp hx).1
  rw [hrest, stepFrac_self_left, stepFrac_self_right a huv]; ring

private lemma card_frac_stepFrac_lt {α : Type*} [Fintype α] (a : α → ℝ) {u v : α}
    (huv : u ≠ v) (hu0 : 0 < a u) (hu1 : a u < 1) (hv0 : 0 < a v) (hv1 : a v < 1) :
    (by classical exact (Finset.univ.filter fun x ↦
      0 < stepFrac a u v x ∧ stepFrac a u v x < 1).card) <
    (by classical exact (Finset.univ.filter fun x ↦ 0 < a x ∧ a x < 1).card) := by
  classical
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, Finset.not_subset.mpr ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hxu : x = u
    · subst hxu; exact ⟨hu0, hu1⟩
    · by_cases hxv : x = v
      · subst hxv; exact ⟨hv0, hv1⟩
      · rwa [stepFrac_of_ne a hxu hxv] at hx
  · by_cases hmin : a u ≤ 1 - a v
    · refine ⟨u, by simpa using ⟨hu0, hu1⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hpos; exfalso
      rw [stepFrac_self_left, min_eq_left hmin, sub_self] at hpos; exact lt_irrefl 0 hpos
    · refine ⟨v, by simpa using ⟨hv0, hv1⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
      intro _; rw [stepFrac_self_right a huv, min_eq_right (le_of_not_ge hmin)]; linarith

private lemma convex_stepFrac {α : Type*} (a : α → ℝ) {u v : α} (huv : u ≠ v)
    (hu0 : 0 < a u) (hu1 : a u < 1) (hv0 : 0 < a v) (hv1 : a v < 1) :
    let d₁ := min (a u) (1 - a v); let d₂ := min (a v) (1 - a u); let t := d₂ / (d₁ + d₂)
    0 < t ∧ t < 1 ∧ ∀ x : α, t * stepFrac a u v x + (1 - t) * stepFrac a v u x = a x := by
  intro d₁ d₂ t
  have hd₁ : 0 < d₁ := lt_min hu0 (sub_pos.mpr hv1)
  have hd₂ : 0 < d₂ := lt_min hv0 (sub_pos.mpr hu1)
  have hden : 0 < d₁ + d₂ := add_pos hd₁ hd₂
  refine ⟨div_pos hd₂ hden, (div_lt_one hden).mpr (by linarith), fun x ↦ ?_⟩
  by_cases hxu : x = u
  · subst hxu; rw [stepFrac_self_left, stepFrac_self_right a huv.symm]
    change t * (a x - d₁) + (1 - t) * (a x + d₂) = a x
    dsimp only [t]; field_simp [hden.ne']; ring
  · by_cases hxv : x = v
    · subst hxv; rw [stepFrac_self_right a huv, stepFrac_self_left]
      change t * (a x + d₁) + (1 - t) * (a x - d₂) = a x
      dsimp only [t]; field_simp [hden.ne']; ring
    · rw [stepFrac_of_ne a hxu hxv, stepFrac_of_ne a hxv hxu]; ring

private lemma exists_two_frac_of_nonempty {α : Type*} [Fintype α] {K : ℕ} {a : α → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (hsum : ∑ x : α, a x = (K : ℝ))
    {u : α} (hu : by classical exact u ∈ Finset.univ.filter fun x ↦ 0 < a x ∧ a x < 1) :
    ∃ v, (by classical exact v ∈ Finset.univ.filter fun x ↦ 0 < a x ∧ a x < 1) ∧ v ≠ u := by
  classical
  by_contra hnone; push Not at hnone
  have hu_mem := (Finset.mem_filter.mp hu).2
  let S₁ : Finset α := Finset.univ.filter fun x ↦ a x = 1
  have hS₁_sub : S₁ ⊆ Finset.univ.erase u :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S₁, by simp [S₁, hu_mem.2.ne]⟩
  have hrest : ∑ x ∈ Finset.univ.erase u, a x = (S₁.card : ℝ) := by
    have hval : ∀ x ∈ Finset.univ.erase u, a x = if x ∈ S₁ then (1 : ℝ) else 0 := fun x hx ↦ by
      have hnotF : ¬ (0 < a x ∧ a x < 1) := fun hfx ↦
        (Finset.mem_erase.mp hx).1 (hnone x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩))
      by_cases hx1 : x ∈ S₁
      · rw [ite_eq_left hx1]; exact (Finset.mem_filter.mp hx1).2
      · rw [ite_eq_right hx1]
        have hlt1 : a x < 1 := lt_of_le_of_ne (ha1 x) (by simpa [S₁] using hx1)
        exact le_antisymm (by by_contra! hpos; exact hnotF ⟨hpos, hlt1⟩) (ha0 x)
    rw [Finset.sum_congr rfl hval, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS₁_sub]; simp
  have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ u); rw [hsum, hrest] at hsplit
  have hk1 : S₁.card < K := (Nat.cast_lt (α := ℝ)).mp (by linarith [hu_mem.1])
  have hk2 : K < S₁.card + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hu_mem.2])
  omega

private lemma exists_convexComb_isFlatKSource_aux {α : Type*} [Fintype α] {K : ℕ} (hK : 1 ≤ K) :
    ∀ (n : ℕ) (a : α → ℝ),
      (∀ x, 0 ≤ a x) → (∀ x, a x ≤ 1) → (∑ x : α, a x = (K : ℝ)) →
      (by classical exact (Finset.univ.filter fun x ↦ 0 < a x ∧ a x < 1).card) = n →
      ∃ (m : ℕ) (w : Fin m → ℝ) (q : Fin m → PMF α),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsFlatKSource K (q i)) ∧
        ∀ x : α, a x / (K : ℝ) = ∑ i, w i * (q i x).toReal := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro a ha0 ha1 hsum hcard
    let F : Finset α := Finset.univ.filter fun x ↦ 0 < a x ∧ a x < 1
    rcases F.eq_empty_or_nonempty with hF | hF
    · let S : Finset α := Finset.univ.filter fun x ↦ a x = 1
      have ha_ite : ∀ x : α, a x = if x ∈ S then (1 : ℝ) else 0 := fun x ↦ by
        have hxF : x ∉ F := hF ▸ Finset.notMem_empty x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hxF
        by_cases hx : x ∈ S
        · rw [ite_eq_left hx]; exact (Finset.mem_filter.mp hx).2
        · rw [ite_eq_right hx]
          have hlt1 : a x < 1 := lt_of_le_of_ne (ha1 x) (by simpa [S] using hx)
          exact le_antisymm (by by_contra! hpos; exact (hxF hpos).not_gt hlt1) (ha0 x)
      have hScard : S.card = K := Nat.cast_injective <| by
        calc (S.card : ℝ) = ∑ x : α, (if x ∈ S then (1 : ℝ) else 0) := by simp [S]
          _ = ∑ x : α, a x := Finset.sum_congr rfl fun x _ ↦ (ha_ite x).symm
          _ = (K : ℝ) := hsum
      have hS : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hK)
      refine ⟨1, (fun _ ↦ 1), (fun _ ↦ flatKSource S hS), fun _ ↦ zero_le_one,
        by simp, fun _ ↦ hScard ▸ isFlatKSource_flatKSource S hS, fun x ↦ ?_⟩
      rw [Fin.sum_univ_one, one_mul, ha_ite x]
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, flatKSource_apply_of_mem hS hx, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hScard, one_div]
      · rw [ite_eq_right hx, flatKSource_apply_of_notMem hS hx, ENNReal.toReal_zero, zero_div]
    · obtain ⟨u, hu⟩ := hF
      obtain ⟨v, hv, hvu⟩ := exists_two_frac_of_nonempty ha0 ha1 hsum hu
      have hu_mem := (Finset.mem_filter.mp hu).2; have hv_mem := (Finset.mem_filter.mp hv).2
      let a₁ := stepFrac a u v; let a₂ := stepFrac a v u
      have hlt₁ : (Finset.univ.filter fun x ↦ 0 < a₁ x ∧ a₁ x < 1).card < n :=
        hcard ▸ card_frac_stepFrac_lt a hvu.symm hu_mem.1 hu_mem.2 hv_mem.1 hv_mem.2
      have hlt₂ : (Finset.univ.filter fun x ↦ 0 < a₂ x ∧ a₂ x < 1).card < n :=
        hcard ▸ card_frac_stepFrac_lt a hvu hv_mem.1 hv_mem.2 hu_mem.1 hu_mem.2
      obtain ⟨m₁, w₁, q₁, hw₁0, hw₁1, hq₁, hrep₁⟩ :=
        ih _ hlt₁ a₁ (stepFrac_nonneg ha0 (ha1 v)) (stepFrac_le_one ha1 (ha0 u) (ha1 v))
          ((sum_stepFrac a hvu.symm).trans hsum) rfl
      obtain ⟨m₂, w₂, q₂, hw₂0, hw₂1, hq₂, hrep₂⟩ :=
        ih _ hlt₂ a₂ (stepFrac_nonneg ha0 (ha1 u)) (stepFrac_le_one ha1 (ha0 v) (ha1 u))
          ((sum_stepFrac a hvu).trans hsum) rfl
      obtain ⟨ht0, ht1, hconv⟩ := convex_stepFrac a hvu.symm hu_mem.1 hu_mem.2 hv_mem.1 hv_mem.2
      set d₁ := min (a u) (1 - a v); set d₂ := min (a v) (1 - a u); set t := d₂ / (d₁ + d₂)
      let w : Fin (m₁ + m₂) → ℝ := Fin.append (fun i ↦ t * w₁ i) (fun j ↦ (1 - t) * w₂ j)
      let q : Fin (m₁ + m₂) → PMF α := Fin.append q₁ q₂
      refine ⟨m₁ + m₂, w, q, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa [w] using mul_nonneg ht0.le (hw₁0 i)
        · simpa [w] using mul_nonneg (sub_nonneg.mpr ht1.le) (hw₂0 j)
      · rw [Fin.sum_univ_add]
        simp only [w, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁1, hw₂1, mul_one]
        ring
      · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa [q] using hq₁ i
        · simpa [q] using hq₂ j
      · intro x; rw [Fin.sum_univ_add]
        simp only [w, q, Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum,
          ← hrep₁ x, ← hrep₂ x]
        rw [← hconv x]; ring

/-- Any `PMF α` whose entries are at most `1 / K` (`1 ≤ K`) implies `K ≤ Fintype.card α`. -/
theorem card_ge_of_forall_toReal_le {α : Type*} [Fintype α] {K : ℕ} (hK : 1 ≤ K)
    {p : PMF α} (hp : ∀ x : α, (p x).toReal ≤ (K : ℝ)⁻¹) : K ≤ Fintype.card α := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) * (K : ℝ)⁻¹ :=
    p.sum_toReal_eq_one.symm.trans_le ((Finset.sum_le_sum fun x _ ↦ hp x).trans_eq (by simp))
  exact (Nat.cast_le (α := ℝ)).mp <| by
    simpa [mul_assoc, inv_mul_cancel₀ hK_pos.ne'] using mul_le_mul_of_nonneg_right h1 hK_pos.le

/-- **Convex-hull theorem for flat $K$-sources**: every probability mass function `p : PMF α` on
a finite type satisfying `∀ x, (p x).toReal ≤ (K : ℝ)⁻¹` (`1 ≤ K`) is a finite convex
combination of flat `K`-sources. -/
theorem exists_convexComb_isFlatKSource {α : Type*} [Finite α] {K : ℕ} (hK : 1 ≤ K)
    {p : PMF α} (hp : ∀ x : α, (p x).toReal ≤ (K : ℝ)⁻¹) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (q : Fin m → PMF α),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsFlatKSource K (q i)) ∧
      ∀ x : α, (p x).toReal = ∑ i, w i * (q i x).toReal := by
  classical
  let _ := Fintype.ofFinite α
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let a : α → ℝ := fun x ↦ (K : ℝ) * (p x).toReal
  have hsum : ∑ x : α, a x = (K : ℝ) := by
    simp only [a, ← Finset.mul_sum, p.sum_toReal_eq_one, mul_one]
  obtain ⟨m, w, q, hw0, hw1, hq, hrep⟩ := exists_convexComb_isFlatKSource_aux hK _ a
    (fun x ↦ mul_nonneg hK_pos.le ENNReal.toReal_nonneg)
    (fun x ↦ (mul_le_mul_of_nonneg_left (hp x) hK_pos.le).trans_eq (mul_inv_cancel₀ hK_pos.ne'))
    hsum rfl
  exact ⟨m, w, q, hw0, hw1, hq, fun x ↦ by
    have hx := hrep x; dsimp only [a] at hx; rwa [mul_div_cancel_left₀ _ hK_pos.ne'] at hx⟩

end FlatKSourceConvexHull

/-! ### Weak, average-case strong, and strong seeded extractors -/

section Extractors

section ExtractorPredicates

variable {α β γ : Type*} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]

/-- A function `Ext : α → β → γ` is a `(k, ε)`-weak extractor if for every `k`-source `p` on `α`,
evaluating `Ext` on `p` and an independent uniform seed `PMF.uniformFintype β` yields output
within statistical distance `ε` of `PMF.uniformFintype γ`. -/
def IsWeakExtractor (k ε : ℝ) (Ext : α → β → γ) : Prop :=
  ∀ p : PMF α, IsKSource k p →
    Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2))
      (PMF.uniformFintype γ) ≤ ε

/-- Definitional unfolding of `InformationTheory.IsWeakExtractor`. -/
lemma isWeakExtractor_def (k ε : ℝ) (Ext : α → β → γ) :
    IsWeakExtractor k ε Ext = (∀ p : PMF α, IsKSource k p → Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2))
      (PMF.uniformFintype γ) ≤ ε) := rfl

/-- Characterization of `InformationTheory.IsWeakExtractor`. -/
@[simp, grind =]
lemma isWeakExtractor_iff {k ε : ℝ} {Ext : α → β → γ} :
    IsWeakExtractor k ε Ext ↔ ∀ p : PMF α, IsKSource k p → Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2))
      (PMF.uniformFintype γ) ≤ ε := Iff.rfl

/-- A function `Ext : α → β → γ` is a `(k, ε)`-average-case strong extractor if for every
`k`-source `p`, the joint distribution `(Y, Ext(X, Y))` with uniform seed `Y ~ U_β` is within
statistical distance `ε` of `(U_β, U_γ)`. -/
def IsAvgStrongExtractor (k ε : ℝ) (Ext : α → β → γ) : Prop :=
  ∀ p : PMF α, IsKSource k p →
    Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
      ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) ≤ ε

/-- Definitional unfolding of `InformationTheory.IsAvgStrongExtractor`. -/
lemma isAvgStrongExtractor_def (k ε : ℝ) (Ext : α → β → γ) :
    IsAvgStrongExtractor k ε Ext = (∀ p : PMF α, IsKSource k p → Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
      ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) ≤ ε) := rfl

/-- Characterization of `InformationTheory.IsAvgStrongExtractor`. -/
@[simp, grind =]
lemma isAvgStrongExtractor_iff {k ε : ℝ} {Ext : α → β → γ} :
    IsAvgStrongExtractor k ε Ext ↔ ∀ p : PMF α, IsKSource k p → Computability.statisticalDistance
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
      ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) ≤ ε := Iff.rfl

omit [Nonempty γ] in
/-- Joint statistical distance `Δ((Y, Ext(X, Y)), (U_β, r))` equals the seed-averaged
statistical distance `|β|⁻¹ * ∑ y, Δ(Ext(X, y), r)`. -/
theorem statisticalDistance_prod_map_eq_avg (p : PMF α) (Ext : α → β → γ) (r : PMF γ) :
    Computability.statisticalDistance
        ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
        ((PMF.uniformFintype β).prod r) =
      (Fintype.card β : ℝ)⁻¹ *
        ∑ y : β, Computability.statisticalDistance (p.map (fun x ↦ Ext x y)) r := by
  classical
  have hmass : ∀ (y : β) (z : γ),
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2))) (y, z) =
        (Fintype.card β : ℝ≥0∞)⁻¹ * p.map (fun x ↦ Ext x y) z := fun y z ↦ by
    rw [PMF.map_apply, _root_.tsum_prod']; dsimp only
    rw [tsum_comm, tsum_fintype, Finset.sum_eq_single y]
    · rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun x ↦ by
        simp only [PMF.prod_apply, PMF.uniformFintype_apply, Prod.mk.injEq, true_and]
        split_ifs <;> simp [mul_comm]
    · exact fun y' _ hy' ↦ tsum_eq_zero_iff.mpr fun x ↦ by simp [Ne.symm hy']
    · exact fun hy_mem ↦ False.elim (hy_mem (Finset.mem_univ y))
  rw [Computability.statisticalDistance_def, Fintype.sum_prod_type]
  have hterm : ∀ (y : β) (z : γ),
      |(((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2))) (y, z)).toReal -
          (((PMF.uniformFintype β).prod r) (y, z)).toReal| =
        (Fintype.card β : ℝ)⁻¹ * |(p.map (fun x ↦ Ext x y) z).toReal - (r z).toReal| := fun y z ↦ by
    rw [hmass y z, PMF.prod_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ) (Fintype.card β : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  exact congrArg ((Fintype.card β : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun y _ ↦ (Computability.statisticalDistance_def _ _).symm)

/-- Equivalence between joint statistical distance `(Y, Ext(X, Y))` and seed-averaged statistical
distance `|β|⁻¹ * ∑ y, Δ(Ext(X, y), U_γ)`. -/
theorem isAvgStrongExtractor_iff_avg {k ε : ℝ} {Ext : α → β → γ} :
    IsAvgStrongExtractor k ε Ext ↔
      ∀ p : PMF α, IsKSource k p → (Fintype.card β : ℝ)⁻¹ * ∑ y : β,
        Computability.statisticalDistance (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) ≤ ε :=
  forall₂_congr fun p _ ↦ by rw [statisticalDistance_prod_map_eq_avg]

/-- Every `(k, ε)`-average-case strong extractor is a `(k, ε)`-weak extractor. -/
theorem IsAvgStrongExtractor.isWeakExtractor {k ε : ℝ} {Ext : α → β → γ}
    (hExt : IsAvgStrongExtractor k ε Ext) : IsWeakExtractor k ε Ext := by
  intro p hp
  have h1 : (p.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2) =
      ((p.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2))).bind
        (fun yz ↦ PMF.pure yz.2) := by
    rw [show (fun yz : β × γ ↦ PMF.pure yz.2) = PMF.pure ∘ Prod.snd from rfl,
      PMF.bind_pure_comp, PMF.map_comp]; rfl
  have h2 : PMF.uniformFintype γ =
      ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)).bind (fun yz ↦ PMF.pure yz.2) := by
    ext z; classical
    rw [PMF.bind_apply, _root_.tsum_prod']
    have hinner : ∀ y : β, (∑' z' : γ,
        ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) (y, z') * PMF.pure z' z) =
        PMF.uniformFintype β y * PMF.uniformFintype γ z := fun y ↦ by
      rw [tsum_eq_single z (fun z' hz' ↦ by simp [PMF.pure_apply, hz'.symm])]
      simp [PMF.prod_apply, PMF.pure_apply]
    simp_rw [hinner, ENNReal.tsum_mul_right, (PMF.uniformFintype β).tsum_coe, one_mul]
  rw [h1, h2]
  exact (Computability.statisticalDistance_bind_le _ _ _).trans (hExt p hp)

/-- A function `Ext : α → β → γ` is a `(k, ε)`-strong extractor if for every `k`-source `p`,
at most an `ε` probability mass of seeds `y : β` under `PMF.uniformFintype β` produce output at
statistical distance `> ε` from uniform. -/
def IsStrongExtractor (k ε : ℝ) (Ext : α → β → γ) : Prop :=
  ∀ p : PMF α, IsKSource k p → by
    classical
    exact ∑ y ∈ Finset.univ.filter (fun y : β ↦ ε < Computability.statisticalDistance
      (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)), (PMF.uniformFintype β y).toReal ≤ ε

/-- Definitional unfolding of `InformationTheory.IsStrongExtractor`. -/
lemma isStrongExtractor_def (k ε : ℝ) (Ext : α → β → γ) :
    IsStrongExtractor k ε Ext = (∀ p : PMF α, IsKSource k p → by
      classical
      exact ∑ y ∈ Finset.univ.filter (fun y : β ↦ ε < Computability.statisticalDistance
        (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)),
        (PMF.uniformFintype β y).toReal ≤ ε) := rfl

/-- Characterization of `InformationTheory.IsStrongExtractor`. -/
@[simp, grind =]
lemma isStrongExtractor_iff {k ε : ℝ} {Ext : α → β → γ} :
    IsStrongExtractor k ε Ext ↔ ∀ p : PMF α, IsKSource k p → by
      classical
      exact ∑ y ∈ Finset.univ.filter (fun y : β ↦ ε < Computability.statisticalDistance
        (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)),
        (PMF.uniformFintype β y).toReal ≤ ε := Iff.rfl

/-- Bad-seed cardinality fraction characterization of `InformationTheory.IsStrongExtractor`. -/
theorem isStrongExtractor_iff_card_div {k ε : ℝ} {Ext : α → β → γ} :
    IsStrongExtractor k ε Ext ↔ ∀ p : PMF α, IsKSource k p → by
      classical
      exact ((Finset.univ.filter fun y : β ↦ ε < Computability.statisticalDistance
        (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)).card : ℝ) /
        (Fintype.card β : ℝ) ≤ ε := by
  classical
  refine forall₂_congr fun p _ ↦ ?_
  simp [PMF.uniformFintype_apply, div_eq_mul_inv]

/-- Complementary good-seed fraction characterization of `InformationTheory.IsStrongExtractor`. -/
theorem isStrongExtractor_iff_good_fraction {k ε : ℝ} {Ext : α → β → γ} :
    IsStrongExtractor k ε Ext ↔ ∀ p : PMF α, IsKSource k p → by
      classical
      exact 1 - ε ≤ ((Finset.univ.filter fun y : β ↦ Computability.statisticalDistance
        (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ) ≤ ε).card : ℝ) /
        (Fintype.card β : ℝ) := by
  classical
  rw [isStrongExtractor_iff_card_div]
  refine forall₂_congr fun p _ ↦ ?_
  let d : β → ℝ := fun y ↦
    Computability.statisticalDistance (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)
  have hsum : ((Finset.univ.filter fun y : β ↦ ε < d y).card : ℝ) +
      ((Finset.univ.filter fun y : β ↦ d y ≤ ε).card : ℝ) = (Fintype.card β : ℝ) := by
    exact_mod_cast (by simpa only [not_lt, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun y : β ↦ ε < d y))
  have hcard_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : ((Finset.univ.filter fun y : β ↦ ε < d y).card : ℝ) / (Fintype.card β : ℝ) +
      ((Finset.univ.filter fun y : β ↦ d y ≤ ε).card : ℝ) / (Fintype.card β : ℝ) = 1 := by
    rw [← add_div, hsum, div_self hcard_pos.ne']
  constructor <;> intro h <;> linarith

/-- Every `(k, ε)`-strong extractor (`0 ≤ ε`) is a `(k, 2 * ε)`-average-case strong extractor. -/
theorem IsStrongExtractor.isAvgStrongExtractor {k ε : ℝ} {Ext : α → β → γ}
    (hExt : IsStrongExtractor k ε Ext) (hε : 0 ≤ ε) : IsAvgStrongExtractor k (2 * ε) Ext := by
  classical
  rw [isAvgStrongExtractor_iff_avg]
  have hExt' := isStrongExtractor_iff_card_div.mp hExt
  intro p hp
  let d : β → ℝ := fun y ↦
    Computability.statisticalDistance (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)
  let bad := Finset.univ.filter fun y ↦ ε < d y
  let good := Finset.univ.filter fun y ↦ ¬ (ε < d y)
  have hsplit : ∑ y : β, d y = (∑ y ∈ bad, d y) + ∑ y ∈ good, d y :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ ε < d y) d).symm
  have hbad : ∑ y ∈ bad, d y ≤ (bad.card : ℝ) :=
    (Finset.sum_le_sum fun y _ ↦ Computability.statisticalDistance_le_one _ _).trans_eq (by simp)
  have hgood : ∑ y ∈ good, d y ≤ (Fintype.card β : ℝ) * ε :=
    (Finset.sum_le_sum fun y hy ↦ not_lt.mp (Finset.mem_filter.mp hy).2).trans
      ((by simp : ∑ _y ∈ good, ε = (good.card : ℝ) * ε).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le Finset.univ _) hε))
  have hcard_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbad_frac : (Fintype.card β : ℝ)⁻¹ * (bad.card : ℝ) ≤ ε := by
    rw [mul_comm, ← div_eq_mul_inv]; exact hExt' p hp
  calc (Fintype.card β : ℝ)⁻¹ * ∑ y : β, d y
      ≤ (Fintype.card β : ℝ)⁻¹ * ((bad.card : ℝ) + (Fintype.card β : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hcard_pos.le)
    _ = (Fintype.card β : ℝ)⁻¹ * (bad.card : ℝ) + ε := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    _ ≤ ε + ε := by gcongr
    _ = 2 * ε := by ring

/-- By Markov's inequality, every `(k, ε ^ 2)`-average-case strong extractor (`0 < ε`) is a
`(k, ε)`-strong extractor. -/
theorem IsAvgStrongExtractor.isStrongExtractor {k ε : ℝ} {Ext : α → β → γ}
    (hExt : IsAvgStrongExtractor k (ε ^ 2) Ext) (hε : 0 < ε) : IsStrongExtractor k ε Ext := by
  classical
  rw [isAvgStrongExtractor_iff_avg] at hExt
  rw [isStrongExtractor_iff_card_div]
  intro p hp
  let d : β → ℝ := fun y ↦
    Computability.statisticalDistance (p.map (fun x ↦ Ext x y)) (PMF.uniformFintype γ)
  let bad := Finset.univ.filter fun y ↦ ε < d y
  have hcard_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ y : β, d y ≤ (Fintype.card β : ℝ) * ε ^ 2 := by
    simpa [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne'] using
      mul_le_mul_of_nonneg_left (hExt p hp) hcard_pos.le
  have hmarkov : (bad.card : ℝ) * ε ≤ ∑ y : β, d y :=
    (by simp : (bad.card : ℝ) * ε = ∑ _y ∈ bad, ε).trans_le
      ((Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2.le).trans
        (Finset.sum_le_univ_sum_of_nonneg fun y ↦ Computability.statisticalDistance_nonneg _ _))
  have hprod : (bad.card : ℝ) * ε ≤ (Fintype.card β : ℝ) * ε ^ 2 := hmarkov.trans hsum_le
  rw [div_le_iff₀ hcard_pos]; nlinarith

end ExtractorPredicates

/-- Convexity of `Computability.statisticalDistance` in its first argument. -/
theorem statisticalDistance_convex {δ : Type*} [Fintype δ] {m : ℕ}
    {w : Fin m → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {P : Fin m → PMF δ} {Pmix R : PMF δ}
    (hmix : ∀ z : δ, (Pmix z).toReal = ∑ i, w i * (P i z).toReal) :
    Computability.statisticalDistance Pmix R ≤
      ∑ i, w i * Computability.statisticalDistance (P i) R := by
  rw [Computability.statisticalDistance_def]
  have hpoint : ∀ z : δ,
      |(Pmix z).toReal - (R z).toReal| ≤ ∑ i, w i * |(P i z).toReal - (R z).toReal| := fun z ↦ by
    have hdiff : (Pmix z).toReal - (R z).toReal = ∑ i, w i * ((P i z).toReal - (R z).toReal) := by
      conv_lhs =>
        rw [hmix z, ← one_mul (R z).toReal, ← hw₁, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
    rw [hdiff]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw₀ i)])
  calc (1 / 2 : ℝ) * ∑ z : δ, |(Pmix z).toReal - (R z).toReal|
      ≤ (1 / 2 : ℝ) * ∑ z : δ, ∑ i, w i * |(P i z).toReal - (R z).toReal| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpoint z) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ i, ∑ z : δ, w i * |(P i z).toReal - (R z).toReal| := by rw [Finset.sum_comm]
    _ = ∑ i, w i * Computability.statisticalDistance (P i) R := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_sum, Computability.statisticalDistance_def]; ring

private lemma toReal_prod_map_convex {α β δ : Type*} [Finite α] [Finite β]
    {m : ℕ} (w : Fin m → ℝ) {p : PMF α} {q : Fin m → PMF α} (s : PMF β)
    (hpq : ∀ x : α, (p x).toReal = ∑ i, w i * (q i x).toReal) (f : α × β → δ) (d : δ) :
    (((p.prod s).map f) d).toReal = ∑ i, w i * (((q i).prod s).map f d).toReal := by
  classical
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  have hsingle : ∀ (r : PMF α), (((r.prod s).map f) d).toReal =
      ∑ xy : α × β, if d = f xy then (r xy.1).toReal * (s xy.2).toReal else 0 := fun r ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun xy _ ↦ by
        split_ifs <;> simp [PMF.prod_apply, ENNReal.toReal_mul]
    · intro xy _; split_ifs
      · exact ENNReal.mul_ne_top (r.apply_ne_top xy.1) (s.apply_ne_top xy.2)
      · exact ENNReal.zero_ne_top
  rw [hsingle p]; simp_rw [hsingle, hpq, Finset.sum_mul]
  have hterm : ∀ xy : α × β,
      (if d = f xy then ∑ i, w i * (q i xy.1).toReal * (s xy.2).toReal else 0) =
        ∑ i, w i * (if d = f xy then (q i xy.1).toReal * (s xy.2).toReal else 0) := fun xy ↦ by
    split_ifs <;> [exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _; simp]
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum Finset.univ _ _).symm

private lemma statisticalDistance_prod_map_le_of_forall_isFlatKSource
    {α β δ : Type*} [Finite α] [Fintype β] [Nonempty β] [Fintype δ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) (f : α × β → δ) (R : PMF δ)
    (hflat : ∀ q : PMF α, IsFlatKSource K q →
      Computability.statisticalDistance ((q.prod (PMF.uniformFintype β)).map f) R ≤ ε) :
    ∀ p : PMF α, IsKSource k p →
      Computability.statisticalDistance ((p.prod (PMF.uniformFintype β)).map f) R ≤ ε := by
  intro p hp
  have hp_le : ∀ x : α, (p x).toReal ≤ (K : ℝ)⁻¹ := fun x ↦ ((hp.mono hk) x).trans_eq <| by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (Nat.cast_pos.mpr hK)]
  obtain ⟨m, w, q, hw0, hw1, hq, hrep⟩ := exists_convexComb_isFlatKSource hK hp_le
  calc Computability.statisticalDistance ((p.prod (PMF.uniformFintype β)).map f) R
      ≤ ∑ i, w i * Computability.statisticalDistance
          (((q i).prod (PMF.uniformFintype β)).map f) R :=
        statisticalDistance_convex hw0 hw1
          (toReal_prod_map_convex w (PMF.uniformFintype β) hrep f)
    _ ≤ ∑ i, w i * ε :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hflat (q i) (hq i)) (hw0 i)
    _ = ε := by rw [← Finset.sum_mul, hw1, one_mul]

/-- To verify that `Ext : α → β → γ` is a `(k, ε)`-weak extractor when `Real.logb 2 K ≤ k`
(`1 ≤ K`), it suffices to check all flat `K`-sources. -/
theorem isWeakExtractor_of_forall_isFlatKSource {α β γ : Type*}
    [Finite α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) {Ext : α → β → γ}
    (hflat : ∀ q : PMF α, IsFlatKSource K q →
      Computability.statisticalDistance
        ((q.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2))
        (PMF.uniformFintype γ) ≤ ε) : IsWeakExtractor k ε Ext :=
  statisticalDistance_prod_map_le_of_forall_isFlatKSource hK hk
    (fun xy ↦ Ext xy.1 xy.2) (PMF.uniformFintype γ) hflat

/-- To verify that `Ext : α → β → γ` is a `(k, ε)`-average-case strong extractor when
`Real.logb 2 K ≤ k` (`1 ≤ K`), it suffices to check all flat `K`-sources. -/
theorem isAvgStrongExtractor_of_forall_isFlatKSource {α β γ : Type*}
    [Finite α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {K : ℕ} (hK : 1 ≤ K) {k ε : ℝ} (hk : Real.logb 2 K ≤ k) {Ext : α → β → γ}
    (hflat : ∀ q : PMF α, IsFlatKSource K q →
      Computability.statisticalDistance
        ((q.prod (PMF.uniformFintype β)).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
        ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) ≤ ε) : IsAvgStrongExtractor k ε Ext :=
  statisticalDistance_prod_map_le_of_forall_isFlatKSource hK hk
    (fun xy ↦ (xy.2, Ext xy.1 xy.2)) ((PMF.uniformFintype β).prod (PMF.uniformFintype γ)) hflat

end Extractors

/-! ### Impossibility of seedless extractors -/

section SeedlessImpossibility

/-- Statistical distance between a Dirac mass `PMF.pure y₀` and `PMF.uniformFintype γ` equals
`1 - (Fintype.card γ : ℝ)⁻¹`. -/
theorem statisticalDistance_pure_uniformFintype {γ : Type*} [Fintype γ] [Nonempty γ] (y₀ : γ) :
    Computability.statisticalDistance (PMF.pure y₀) (PMF.uniformFintype γ) =
      1 - (Fintype.card γ : ℝ)⁻¹ := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_le1 : (Fintype.card γ : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  rw [Computability.statisticalDistance_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)]
  have hy₀ : |(PMF.pure y₀ y₀).toReal - (PMF.uniformFintype γ y₀).toReal| =
      1 - (Fintype.card γ : ℝ)⁻¹ := by
    rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, abs_of_nonneg (sub_nonneg.mpr hinv_le1)]
  have hrest : ∑ z ∈ Finset.univ.erase y₀,
      |(PMF.pure y₀ z).toReal - (PMF.uniformFintype γ z).toReal| = 1 - (Fintype.card γ : ℝ)⁻¹ := by
    have hcongr : ∑ z ∈ Finset.univ.erase y₀,
        |(PMF.pure y₀ z).toReal - (PMF.uniformFintype γ z).toReal| =
        ∑ _z ∈ Finset.univ.erase y₀, (Fintype.card γ : ℝ)⁻¹ := Finset.sum_congr rfl fun z hz ↦ by
      rw [PMF.pure_apply, ite_eq_right (Finset.mem_erase.mp hz).1, ENNReal.toReal_zero,
        PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, zero_sub, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hcard_pos.ne']
  rw [hy₀, hrest]; ring

/-- **Impossibility of seedless extractors**: when the seed type `β` is a singleton
(`Fintype.card β = 1`), `1 ≤ K`, `K * Fintype.card γ ≤ Fintype.card α`, `k ≤ Real.logb 2 K`,
and `ε < 1 - (Fintype.card γ : ℝ)⁻¹`, no `(k, ε)`-weak extractor `α → β → γ` exists. -/
theorem not_exists_isWeakExtractor_singleton_seed {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hβ : Fintype.card β = 1) {K : ℕ} (hK : 1 ≤ K)
    (hcard : K * Fintype.card γ ≤ Fintype.card α) {k ε : ℝ}
    (hk : k ≤ Real.logb 2 K) (hε : ε < 1 - (Fintype.card γ : ℝ)⁻¹) :
    ¬ ∃ Ext : α → β → γ, IsWeakExtractor k ε Ext := by
  classical
  rintro ⟨Ext, hExt⟩
  obtain ⟨b₀, hb₀⟩ := Fintype.card_eq_one_iff.mp hβ
  have huβ : PMF.uniformFintype β = PMF.pure b₀ := by
    ext b; rw [hb₀ b, PMF.uniformFintype_apply, hβ, Nat.cast_one, inv_one, PMF.pure_apply,
      ite_eq_left rfl]
  let A : γ → Finset α := fun y ↦ Finset.univ.filter fun x ↦ Ext x b₀ = y
  have hpart : Fintype.card α = ∑ y : γ, (A y).card := by
    simpa only [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
      (f := fun x ↦ Ext x b₀) (s := Finset.univ) (t := Finset.univ) fun x _ ↦ Finset.mem_univ _
  have hpigeon : ∃ y₀ : γ, K ≤ (A y₀).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hlt y
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    rw [Nat.mul_comm] at hcard; omega
  obtain ⟨y₀, hy₀⟩ := hpigeon; obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hy₀
  have hS : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hK)
  let p : PMF α := flatKSource S hS
  have hp : IsKSource k p := ((hScard ▸ isFlatKSource_flatKSource S hS).isKSource).mono hk
  have hmap : (p.prod (PMF.uniformFintype β)).map (fun xy ↦ Ext xy.1 xy.2) = PMF.pure y₀ := by
    ext z; rw [huβ, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hinner : ∀ x : α, (∑ b : β, if z = Ext x b then (p.prod (PMF.pure b₀)) (x, b) else 0) =
        if z = Ext x b₀ then p x else 0 := fun x ↦ by
      rw [Finset.sum_eq_single b₀]
      · simp [PMF.prod_apply, PMF.pure_apply]
      · intro b _ hbb₀; simp [PMF.prod_apply, PMF.pure_apply, hbb₀]
      · exact fun hb₀_mem ↦ False.elim (hb₀_mem (Finset.mem_univ b₀))
    simp_rw [hinner]
    rcases eq_or_ne z y₀ with rfl | hz
    · rw [PMF.pure_apply, ite_eq_left rfl,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ S)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S),
          (if z = Ext x b₀ then p x else 0) = 0 := Finset.sum_eq_zero fun x hx ↦ by
        rw [flatKSource_apply_of_notMem hS (Finset.mem_filter.mp hx).2, ite_self]
      have hfilt : Finset.univ.filter (fun x ↦ x ∈ S) = S := by ext x; simp
      rw [hzero, add_zero, hfilt]
      calc ∑ x ∈ S, (if z = Ext x b₀ then p x else 0)
          = ∑ _x ∈ S, (S.card : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun x hx ↦ by
              rw [ite_eq_left ((Finset.mem_filter.mp (hSA hx)).2).symm,
                flatKSource_apply_of_mem hS hx]
        _ = 1 := ((Finset.sum_const _).trans (nsmul_eq_mul _ _)).trans <|
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
              (ENNReal.natCast_ne_top _)
    · rw [PMF.pure_apply, ite_eq_right hz]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hx : x ∈ S
        · rw [ite_eq_right ((Finset.mem_filter.mp (hSA hx)).2 ▸ hz)]
        · rw [flatKSource_apply_of_notMem hS hx, ite_self]
  have hle := hExt p hp; rw [hmap, statisticalDistance_pure_uniformFintype y₀] at hle; linarith

/-- Specialization of `not_exists_isWeakExtractor_singleton_seed` at zero error `ε = 0` when
`2 ≤ Fintype.card γ`. -/
theorem not_exists_isWeakExtractor_singleton_seed_zero {α β γ : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (hβ : Fintype.card β = 1) (hγ : 2 ≤ Fintype.card γ) {K : ℕ} (hK : 1 ≤ K)
    (hcard : K * Fintype.card γ ≤ Fintype.card α) {k : ℝ} (hk : k ≤ Real.logb 2 K) :
    ¬ ∃ Ext : α → β → γ, IsWeakExtractor k 0 Ext := by
  have hcard_gt : (1 : ℝ) < (Fintype.card γ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hγ
  exact not_exists_isWeakExtractor_singleton_seed hβ hK hcard hk
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hcard_gt))

end SeedlessImpossibility

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma isFlatKSource_two_bool_prod_cases {q : PMF (Bool × Bool)} (hq : IsFlatKSource 2 q) :
    ∃ a b : Bool × Bool, a ≠ b ∧
      ∀ x : Bool × Bool, q x = if x = a ∨ x = b then (2 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  obtain ⟨S, hcard, _, hin, hout⟩ := isFlatKSource_iff.mp hq
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hcard ▸ by norm_num : 0 < S.card)
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ha, hcard])
  have hS_eq : S = {a, b} := by rw [← Finset.insert_erase ha, hb_eq]
  refine ⟨a, b, (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b)).1.symm, fun x ↦ ?_⟩
  by_cases hx : x = a ∨ x = b
  · rw [ite_eq_left hx]; simpa using hin x (by rw [hS_eq]; simpa using hx)
  · rw [ite_eq_right hx]; exact hout x (by rw [hS_eq]; simpa using hx)

private lemma statisticalDistance_map_boolProd_finThree_le
    {a b : Bool × Bool} (hab : a ≠ b) {q : PMF (Bool × Bool)}
    (hq : ∀ x : Bool × Bool, q x = if x = a ∨ x = b then (2 : ℝ≥0∞)⁻¹ else 0) :
    let Ext : (Bool × Bool) → Fin 3 → Bool := fun x y ↦
      match y with | 0 => x.1 | 1 => x.2 | 2 => xor x.1 x.2
    Computability.statisticalDistance
      ((q.prod (PMF.uniformFintype (Fin 3))).map (fun xy ↦ (xy.2, Ext xy.1 xy.2)))
      ((PMF.uniformFintype (Fin 3)).prod (PMF.uniformFintype Bool)) ≤ (1 / 6 : ℝ) := by
  intro Ext
  rw [statisticalDistance_prod_map_eq_avg, Fintype.card_fin, Fin.sum_univ_three]
  have hd : ∀ y : Fin 3,
      Computability.statisticalDistance (q.map (fun x ↦ Ext x y)) (PMF.uniformFintype Bool) =
        (1 / 2 : ℝ) * (|(q.map (fun x ↦ Ext x y) false).toReal - 2⁻¹| +
          |(q.map (fun x ↦ Ext x y) true).toReal - 2⁻¹|) := fun y ↦ by
    rw [Computability.statisticalDistance_def, Fintype.sum_bool, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_bool]
    simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, add_comm]
  have hmap : ∀ (y : Fin 3) (z : Bool), (q.map (fun x ↦ Ext x y) z).toReal =
      ∑ x : Bool × Bool, if z = Ext x y then (q x).toReal else 0 := fun y z ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    · intro x _; split_ifs <;> [exact q.apply_ne_top x; exact ENNReal.zero_ne_top]
  simp_rw [hd, hmap, hq]
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
  all_goals first
    | exact absurd rfl hab
    | (simp only [Ext, Fintype.sum_prod_type, Fintype.sum_bool]; norm_num)

/-- Concrete `[Nontrivial]` positive witness: the 3-seed extractor
`Ext (x₁, x₂) y = (x₁, x₂, x₁ ⊕ x₂)_y` on `Bool × Bool` (`Nontrivial`) is a
`(1, 1/6)`-average-case strong extractor. -/
theorem exists_nontrivial_isAvgStrongExtractor :
    ∃ (α β γ : Type) (_ : Fintype α) (_ : Nontrivial α)
      (_ : Fintype β) (_ : Nontrivial β) (_ : Fintype γ) (_ : Nontrivial γ)
      (Ext : α → β → γ), IsAvgStrongExtractor 1 (1 / 6) Ext := by
  let Ext : (Bool × Bool) → Fin 3 → Bool := fun x y ↦
    match y with | 0 => x.1 | 1 => x.2 | 2 => xor x.1 x.2
  refine ⟨Bool × Bool, Fin 3, Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Ext,
    isAvgStrongExtractor_of_forall_isFlatKSource (K := 2) (by norm_num)
      (by simp : Real.logb 2 (2 : ℕ) ≤ 1) fun q hq ↦ ?_⟩
  obtain ⟨a, b, hab, hq_eq⟩ := isFlatKSource_two_bool_prod_cases hq
  exact statisticalDistance_map_boolProd_finThree_le hab hq_eq

/-- Concrete `[Nontrivial]` positive witness of a `(1, 1/6)`-weak extractor on `Bool × Bool`. -/
theorem exists_nontrivial_isWeakExtractor :
    ∃ (α β γ : Type) (_ : Fintype α) (_ : Nontrivial α)
      (_ : Fintype β) (_ : Nontrivial β) (_ : Fintype γ) (_ : Nontrivial γ)
      (Ext : α → β → γ), IsWeakExtractor 1 (1 / 6) Ext :=
  let ⟨α, β, γ, _, _, _, _, _, _, Ext, hExt⟩ := exists_nontrivial_isAvgStrongExtractor
  ⟨α, β, γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Ext, hExt.isWeakExtractor⟩

/-- Concrete `[Nontrivial]` positive witness of a `(1, 1/2)`-strong extractor on `Bool × Bool`
derived via Markov's inequality from `exists_nontrivial_isAvgStrongExtractor`. -/
theorem exists_nontrivial_isStrongExtractor :
    ∃ (α β γ : Type) (_ : Fintype α) (_ : Nontrivial α)
      (_ : Fintype β) (_ : Nontrivial β) (_ : Fintype γ) (_ : Nontrivial γ)
      (Ext : α → β → γ), IsStrongExtractor 1 (1 / 2) Ext := by
  obtain ⟨α, β, γ, _, _, _, _, _, _, Ext, hExt⟩ := exists_nontrivial_isAvgStrongExtractor
  exact ⟨α, β, γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Ext,
    (show IsAvgStrongExtractor 1 ((1 / 2 : ℝ) ^ 2) Ext from fun p hp ↦
      (hExt p hp).trans (by norm_num)).isStrongExtractor (by norm_num)⟩

/-- Concrete negative witness instantiating `not_exists_isWeakExtractor_singleton_seed` on
`Fin 2 → Bool`: no deterministic map `Fin 2 → Fin 1 → Bool` is a `(0, ε)`-weak extractor for any
`ε < 1 / 2`. -/
theorem not_exists_isWeakExtractor_fin_two_bool {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ ∃ Ext : Fin 2 → Fin 1 → Bool, IsWeakExtractor 0 ε Ext :=
  not_exists_isWeakExtractor_singleton_seed (Fintype.card_fin 1) (K := 1) le_rfl (by simp)
    (by simp) (by rw [Fintype.card_bool]; norm_num; exact hε)

end Witnesses

end InformationTheory

end
