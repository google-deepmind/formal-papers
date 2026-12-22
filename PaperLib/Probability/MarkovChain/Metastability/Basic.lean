module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Exponentiality and Hitting-Time Cut-off for Nonnegative Laws

This module develops the measure-theoretic framework of asymptotic exponentiality (metastability)
and abrupt linear-window concentration (cut-off) for families of nonnegative extended-real
observables and discrete-time homogeneous Markov-kernel entrance times.

First, for an arbitrary filter `l : Filter ι`, a family of measures `P : ∀ i, Measure (Ω i)`,
`ℝ≥0∞`-valued observables `τ : ∀ i, Ω i → ℝ≥0∞`, and normalizing scales `m : ι → ℝ`, we define
`ProbabilityTheory.IsAsymptoticallyExponential` and prove its equivalence with weak convergence in
`MeasureTheory.ProbabilityMeasure ℝ` of the rescaled pushforward `fun ω ↦ (τ i ω).toReal / m i` to
the unit-rate exponential law `ProbabilityTheory.expMeasure 1`, together with a bridge to
`MeasureTheory.TendstoInDistribution`.

Second, we define `ProbabilityTheory.HasAsymptoticCutoff` (Bertoncini–Barrera–Fernández), establish
sufficient criteria from convergence in probability and almost-sure convergence of
`(τ i ω).toReal / m i` to `1`, prove mutual exclusivity of `IsAsymptoticallyExponential` and
`HasAsymptoticCutoff` along any `[l.NeBot]` filter, and exhibit a genuine atomless law on `ℝ` with
mean `1` satisfying neither regime.

Third, we specialize both notions to Markov-kernel first entrance times
(`ProbabilityTheory.Kernel.IsMetastableSeq` and `ProbabilityTheory.Kernel.HasHittingCutoffSeq`),
prove invariance under replacing `hittingAfter ... 0` by `hittingAfter ... 1` when `x₀ N ∉ T N`,
and deduce their mutual exclusivity.

## Main declarations

* `ProbabilityTheory.IsAsymptoticallyExponential`,
  `ProbabilityTheory.isAsymptoticallyExponential_def`,
  `ProbabilityTheory.isAsymptoticallyExponential_iff`,
  `ProbabilityTheory.isAsymptoticallyExponential_iff_tendsto_expMeasure`,
  `ProbabilityTheory.IsAsymptoticallyExponential.tendsto_expMeasure`,
  `ProbabilityTheory.IsAsymptoticallyExponential.tendstoInDistribution_expMeasure`: asymptotic
  exponentiality and weak convergence to `expMeasure 1`.
* `ProbabilityTheory.HasAsymptoticCutoff`, `ProbabilityTheory.hasAsymptoticCutoff_def`,
  `ProbabilityTheory.hasAsymptoticCutoff_iff`,
  `ProbabilityTheory.hasAsymptoticCutoff_of_tendsto_measureReal_abs_sub_ge`,
  `ProbabilityTheory.hasAsymptoticCutoff_of_ae_tendsto_div_one`,
  `ProbabilityTheory.not_isAsymptoticallyExponential_and_hasAsymptoticCutoff`,
  `ProbabilityTheory.exists_not_isAsymptoticallyExponential_and_not_hasAsymptoticCutoff`: abrupt
  cut-off, concentration criteria, mutual exclusivity, and non-exhaustiveness on `ℝ`.
* `ProbabilityTheory.Kernel.IsMetastableSeq`, `ProbabilityTheory.Kernel.HasHittingCutoffSeq`,
  `ProbabilityTheory.Kernel.isMetastableSeq_iff_hittingAfter_one`,
  `ProbabilityTheory.Kernel.hasHittingCutoffSeq_iff_hittingAfter_one`,
  `ProbabilityTheory.Kernel.not_isMetastableSeq_and_hasHittingCutoffSeq`: Markov-kernel entrance
  time specializations.

## References

* S. Gallo, G. Iacobelli, G. Ost, D. Y. Takahashi, *Self-Switching Markov Chains: Emerging
  dominance phenomena*, arXiv:2010.13279 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Asymptotic exponentiality and weak convergence to `expMeasure 1` -/

section AsymptoticExponential

/-- A family of `ℝ≥0∞`-valued observables `τ i` under measures `P i` with normalizing scales
`m : ι → ℝ` is **asymptotically exponential** along a filter `l : Filter ι` if for every threshold
`t ≥ 0`, the real survival measure `(P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω}` converges
along `l` to `Real.exp (-t)`. -/
def IsAsymptoticallyExponential {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω}) l (𝓝 (Real.exp (-t)))

/-- Definitional expansion of `ProbabilityTheory.IsAsymptoticallyExponential`. -/
theorem isAsymptoticallyExponential_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) :
    IsAsymptoticallyExponential P τ m l =
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω})
          l (𝓝 (Real.exp (-t))) := by rfl

@[simp, grind =]
theorem isAsymptoticallyExponential_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) :
    IsAsymptoticallyExponential P τ m l ↔
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω})
          l (𝓝 (Real.exp (-t))) := by rfl

/-- Pointwise survival convergence extracted from `IsAsymptoticallyExponential`. -/
theorem IsAsymptoticallyExponential.tendsto_measureReal_gt {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ}
    {l : Filter ι} (h : IsAsymptoticallyExponential P τ m l) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω}) l (𝓝 (Real.exp (-t))) :=
  h t ht

/-- Monotonicity of `IsAsymptoticallyExponential` along a finer index filter `l₁ ≤ l₂`. -/
theorem IsAsymptoticallyExponential.mono_left {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ}
    {l₁ l₂ : Filter ι} (h : IsAsymptoticallyExponential P τ m l₂) (hl : l₁ ≤ l₂) :
    IsAsymptoticallyExponential P τ m l₁ :=
  fun t ht ↦ (h t ht).mono_left hl

/-- Invariance of `IsAsymptoticallyExponential` under replacing the normalizing scale `m` by an
asymptotically equivalent scale `m'` satisfying `m' i / m i → 1`. -/
theorem IsAsymptoticallyExponential.of_tendsto_div_one {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m m' : ι → ℝ} {l : Filter ι}
    (h : IsAsymptoticallyExponential P τ m l) (hm : ∀ᶠ i in l, 0 < m i)
    (hdiv : Tendsto (fun i ↦ m' i / m i) l (𝓝 1)) :
    IsAsymptoticallyExponential P τ m' l := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [zero_mul] using h 0 le_rfl
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-s)) t := by fun_prop
    obtain ⟨u, htu, hau⟩ := (hcont.eventually (lt_mem_nhds ha)).exists_gt
    filter_upwards [hm, (tendsto_order.1 hdiv).2 (u / t) ((one_lt_div ht_pos).2 htu),
      (tendsto_order.1 (h u (ht_pos.le.trans htu.le))).1 a hau] with i hmi hdiv_lt hgt
    refine hgt.trans_le (measureReal_mono fun ω hω ↦ ?_)
    have hmul : t * m' i ≤ u * m i := by
      have := (div_le_div_iff₀ hmi ht_pos).1 hdiv_lt.le; linarith
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hmul) hω
  · have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-s)) t := by fun_prop
    obtain ⟨u, hut, hub⟩ := (hcont.eventually (gt_mem_nhds hb)).exists_lt
    let v : ℝ := max u 0
    have hv_lt_b : Real.exp (-v) < b :=
      (Real.exp_le_exp.2 (neg_le_neg (le_max_left u 0))).trans_lt hub
    filter_upwards [hm,
      (tendsto_order.1 hdiv).1 (v / t) ((div_lt_one ht_pos).2 (max_lt hut ht_pos)),
      (tendsto_order.1 (h v (le_max_right u 0))).2 b hv_lt_b] with i hmi hdiv_gt hlt
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hlt
    have hmul : v * m i ≤ t * m' i := by
      have := (div_le_div_iff₀ ht_pos hmi).1 hdiv_gt.le; linarith
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hmul) hω

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- **Weak-convergence equivalence for `IsAsymptoticallyExponential`.** When `τ i` is eventually
`P i`-almost-everywhere measurable, `τ i < ⊤` holds `P i`-almost everywhere eventually, and the
normalizing scales satisfy `0 < m i` eventually along any countably generated filter `l` (such as
`atTop` on `ℕ`), `IsAsymptoticallyExponential P τ m l` holds if and only if the rescaled real laws
`(P i).map (fun ω ↦ (τ i ω).toReal / m i)` converge weakly in `ProbabilityMeasure ℝ` along `l` to
the unit-rate exponential law `expMeasure 1`. -/
theorem isAsymptoticallyExponential_iff_tendsto_expMeasure {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hτ : ∀ᶠ i in l, AEMeasurable (τ i) (P i))
    (hfin : ∀ᶠ i in l, ∀ᵐ ω ∂P i, τ i ω < ⊤)
    (hm : ∀ᶠ i in l, 0 < m i) :
    IsAsymptoticallyExponential P τ m l ↔
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun i ↦ ⟨(P i).map (fun ω ↦ (τ i ω).toReal / m i), inferInstance⟩)
        l (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one⟩) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦
    ⟨(P i).map (fun ω ↦ (τ i ω).toReal / m i), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, this⟩
  have hNull : NullSingletonClass (ν : Measure ℝ) := by
    change NullSingletonClass (expMeasure 1); infer_instance
  have hIoi_eq : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i in l,
      (μs i : Measure ℝ).real (Ioi t) =
        (P i).real {ω | ENNReal.ofReal (t * m i) < τ i ω} := by
    intro t ht
    filter_upwards [hτ, hfin, hm] with i hτi hfini hmi
    have hg : AEMeasurable (fun ω ↦ (τ i ω).toReal / m i) (P i) :=
      (ENNReal.measurable_toReal.comp_aemeasurable hτi).div_const (m i)
    rw [ProbabilityMeasure.coe_mk, map_measureReal_apply_of_aemeasurable hg measurableSet_Ioi]
    refine measureReal_congr (hfini.mono fun ω hω ↦ ?_)
    change t < (τ i ω).toReal / m i ↔ ENNReal.ofReal (t * m i) < τ i ω
    rw [lt_div_iff₀ hmi, ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg ht hmi.le) hω.ne_top]
  constructor
  · intro hexp
    refine (@ProbabilityMeasure.tendsto_iff_tendsto_cdf _ _ μs ν _ hNull).2 fun x ↦ ?_
    have hcdf_eq : ∀ᶠ i in l, cdf (μs i : Measure ℝ) x =
        if x < 0 then 0 else 1 - (P i).real {ω | ENNReal.ofReal (x * m i) < τ i ω} := by
      rcases lt_or_ge x 0 with hx | hx
      · filter_upwards [hτ, hm] with i hτi hmi
        have hg : AEMeasurable (fun ω ↦ (τ i ω).toReal / m i) (P i) :=
          (ENNReal.measurable_toReal.comp_aemeasurable hτi).div_const (m i)
        have hpre : (fun ω ↦ (τ i ω).toReal / m i) ⁻¹' Iic x = ∅ :=
          eq_empty_of_forall_notMem fun ω hω ↦
            not_le.2 hx ((div_nonneg ENNReal.toReal_nonneg hmi.le).trans hω)
        rw [ite_eq_left hx, ProbabilityMeasure.coe_mk, Measure.cdf_map _ _ hg x, hpre,
          measureReal_empty]
      · filter_upwards [hIoi_eq x hx] with i hi
        rw [ite_eq_right (not_lt.2 hx), ← hi, Measure.measureReal_Ioi_eq_one_sub_cdf]
        ring
    have hlim : Tendsto (fun i ↦
        if x < 0 then 0 else 1 - (P i).real {ω | ENNReal.ofReal (x * m i) < τ i ω})
        l (𝓝 (cdf (expMeasure 1) x)) := by
      rw [cdf_expMeasure_eq zero_lt_one x]
      rcases lt_or_ge x 0 with hx | hx
      · simp only [ite_eq_left hx, ite_eq_right (not_le.2 hx)]
        exact tendsto_const_nhds
      · simp only [ite_eq_right (not_lt.2 hx), ite_eq_left hx, one_mul]
        exact tendsto_const_nhds.sub (hexp x hx)
    exact hlim.congr' (hcdf_eq.mono fun _ hi ↦ hi.symm)
  · intro hweak t ht
    have hcdf := (@ProbabilityMeasure.tendsto_iff_tendsto_cdf _ _ μs ν _ hNull).1 hweak t
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
    have hrew : (fun i ↦ 1 - cdf (μs i : Measure ℝ) t) =
        fun i ↦ (μs i : Measure ℝ).real (Ioi t) :=
      funext fun i ↦ (Measure.measureReal_Ioi_eq_one_sub_cdf _ t).symm
    have hnu : 1 - cdf (ν : Measure ℝ) t = Real.exp (-t) := by
      change 1 - cdf (expMeasure 1) t = Real.exp (-t)
      rw [cdf_expMeasure_eq zero_lt_one t, ite_eq_left ht, one_mul]; ring
    rw [hrew, hnu] at hsub
    exact hsub.congr' (hIoi_eq t ht)

/-- Forward projection of `isAsymptoticallyExponential_iff_tendsto_expMeasure`: asymptotic
exponentiality implies weak convergence in `ProbabilityMeasure ℝ` to `expMeasure 1`. -/
theorem IsAsymptoticallyExponential.tendsto_expMeasure {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (h : IsAsymptoticallyExponential P τ m l)
    (hτ : ∀ᶠ i in l, AEMeasurable (τ i) (P i))
    (hfin : ∀ᶠ i in l, ∀ᵐ ω ∂P i, τ i ω < ⊤)
    (hm : ∀ᶠ i in l, 0 < m i) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨(P i).map (fun ω ↦ (τ i ω).toReal / m i), inferInstance⟩)
      l (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one⟩) :=
  (isAsymptoticallyExponential_iff_tendsto_expMeasure hτ hfin hm).1 h

/-- Bridge from `IsAsymptoticallyExponential` to `MeasureTheory.TendstoInDistribution` against the
identity coordinate on `(ℝ, expMeasure 1)`. -/
theorem IsAsymptoticallyExponential.tendstoInDistribution_expMeasure {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated] {μ' : Measure ℝ}
    [IsProbabilityMeasure μ'] (hμ' : μ' = expMeasure 1)
    (h : IsAsymptoticallyExponential P τ m l)
    (hτ : ∀ i, AEMeasurable (τ i) (P i))
    (hfin : ∀ᶠ i in l, ∀ᵐ ω ∂P i, τ i ω < ⊤)
    (hm : ∀ᶠ i in l, 0 < m i) :
    TendstoInDistribution (fun i ω ↦ (τ i ω).toReal / m i) l id P μ' := by
  refine ⟨fun i ↦ (ENNReal.measurable_toReal.comp_aemeasurable (hτ i)).div_const (m i),
    aemeasurable_id, ?_⟩
  have hid : (μ'.map id).toProbabilityMeasure =
      (⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one⟩ : ProbabilityMeasure ℝ) :=
    ProbabilityMeasure.toMeasure_injective (by simp [hμ'])
  rw [hid]
  exact h.tendsto_expMeasure (.of_forall hτ) hfin hm

end AsymptoticExponential

/-! ### Abrupt cut-off, concentration criteria, duality, and non-exhaustiveness -/

section AsymptoticCutoff

/-- A family of `ℝ≥0∞`-valued observables `τ i` under measures `P i` with normalizing scales
`m : ι → ℝ` exhibits **asymptotic cut-off** along a filter `l : Filter ι` (in the sense of
Bertoncini–Barrera–Fernández) if there exist positive constants `0 < c₁ < c₂` such that the real
measure of the window `{ω | ENNReal.ofReal (c₁ * m i) < τ i ω ∧ τ i ω < ENNReal.ofReal (c₂ * m i)}`
converges along `l` to `1`. -/
def HasAsymptoticCutoff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, c₁ < c₂ ∧
    Tendsto
      (fun i ↦ (P i).real
        {ω | ENNReal.ofReal (c₁ * m i) < τ i ω ∧ τ i ω < ENNReal.ofReal (c₂ * m i)})
      l (𝓝 1)

/-- Definitional expansion of `ProbabilityTheory.HasAsymptoticCutoff`. -/
theorem hasAsymptoticCutoff_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) :
    HasAsymptoticCutoff P τ m l =
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, c₁ < c₂ ∧
        Tendsto
          (fun i ↦ (P i).real
            {ω | ENNReal.ofReal (c₁ * m i) < τ i ω ∧ τ i ω < ENNReal.ofReal (c₂ * m i)})
          l (𝓝 1)) := by rfl

@[simp, grind =]
theorem hasAsymptoticCutoff_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (τ : ∀ i, Ω i → ℝ≥0∞) (m : ι → ℝ) (l : Filter ι) :
    HasAsymptoticCutoff P τ m l ↔
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, c₁ < c₂ ∧
        Tendsto
          (fun i ↦ (P i).real
            {ω | ENNReal.ofReal (c₁ * m i) < τ i ω ∧ τ i ω < ENNReal.ofReal (c₂ * m i)})
          l (𝓝 1) := by rfl

/-- Monotonicity of `HasAsymptoticCutoff` along a finer index filter `l₁ ≤ l₂`. -/
theorem HasAsymptoticCutoff.mono_left {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l₁ l₂ : Filter ι}
    (h : HasAsymptoticCutoff P τ m l₂) (hl : l₁ ≤ l₂) :
    HasAsymptoticCutoff P τ m l₁ := by
  rcases h with ⟨c₁, hc₁, c₂, hc₁₂, ht⟩
  exact ⟨c₁, hc₁, c₂, hc₁₂, ht.mono_left hl⟩

/-- Invariance of `HasAsymptoticCutoff` under replacing `m` by an asymptotically equivalent scale
`m'` satisfying `m' i / m i → 1`. -/
theorem HasAsymptoticCutoff.of_tendsto_div_one {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m m' : ι → ℝ} {l : Filter ι}
    (h : HasAsymptoticCutoff P τ m l) (hm : ∀ᶠ i in l, 0 < m i)
    (hdiv : Tendsto (fun i ↦ m' i / m i) l (𝓝 1)) :
    HasAsymptoticCutoff P τ m' l := by
  rcases h with ⟨c₁, hc₁, c₂, hc₁₂, ht⟩
  refine ⟨c₁ / 2, half_pos hc₁, 2 * c₂, by linarith,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
      (.of_forall fun i ↦ measureReal_le_one_of_prob (P i) _)⟩
  filter_upwards [hm, (tendsto_order.1 hdiv).1 (1 / 2) (by norm_num),
    (tendsto_order.1 hdiv).2 2 (by norm_num)] with i hmi hlo hhi
  refine measureReal_mono fun ω hω ↦ ?_
  have h1 := (div_lt_iff₀ hmi).1 hhi
  have h2 := (lt_div_iff₀ hmi).1 hlo
  exact ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by nlinarith)) hω.1,
    lt_of_lt_of_le hω.2 (ENNReal.ofReal_le_ofReal (by have := hc₁.trans hc₁₂; nlinarith))⟩

/-- **Convergence-in-probability criterion for `HasAsymptoticCutoff`.** If `(τ i ω).toReal / m i`
converges in probability to `1` along `l` and `0 < m i` eventually, then `HasAsymptoticCutoff`
holds (witnessed by `c₁ = 1 / 2` and `c₂ = 3 / 2`). -/
theorem hasAsymptoticCutoff_of_tendsto_measureReal_abs_sub_ge {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι}
    (hm : ∀ᶠ i in l, 0 < m i)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |(τ i ω).toReal / m i - 1|}) l (𝓝 0)) :
    HasAsymptoticCutoff P τ m l := by
  refine ⟨1 / 2, by norm_num, 3 / 2, by norm_num,
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (hprob (1 / 2) (by norm_num)))
      tendsto_const_nhds ?_ (.of_forall fun i ↦ measureReal_le_one_of_prob (P i) _)⟩
  filter_upwards [hm] with i hmi
  let A : Set (Ω i) :=
    {ω | ENNReal.ofReal ((1 / 2 : ℝ) * m i) < τ i ω ∧ τ i ω < ENNReal.ofReal ((3 / 2 : ℝ) * m i)}
  let B : Set (Ω i) := {ω | (1 / 2 : ℝ) ≤ |(τ i ω).toReal / m i - 1|}
  have hcov : (univ : Set (Ω i)) ⊆ A ∪ B := fun ω _ ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · refine Or.inl ?_
      have hB' : ¬ ((1 / 2 : ℝ) ≤ |(τ i ω).toReal / m i - 1|) := hB
      have hlt := abs_sub_lt_iff.1 (not_le.1 hB')
      have hlo : 1 / 2 < (τ i ω).toReal / m i := by linarith [hlt.2]
      have hhi : (τ i ω).toReal / m i < 3 / 2 := by linarith [hlt.1]
      have hne_top : τ i ω ≠ ⊤ := fun htop ↦ by
        rw [htop, ENNReal.toReal_top, zero_div] at hlo; linarith
      refine ⟨(ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hne_top).2 ((lt_div_iff₀ hmi).1 hlo),
        ?_⟩
      rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ((div_lt_iff₀ hmi).1 hhi)
  have h1 : (1 : ℝ≥0∞) ≤ P i A + P i B :=
    (measure_univ.symm.trans_le (measure_mono hcov)).trans (measure_union_le A B)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hB_eq : B = {ω | (2⁻¹ : ℝ) ≤ |(τ i ω).toReal / m i - 1|} := by simp [B]
  change 1 ≤ (P i).real A + (P i).real B at hreal
  have hle : 1 - (P i).real B ≤ (P i).real A := by linarith
  simpa only [hB_eq, A, one_div] using hle

/-- **Almost-sure convergence criterion for `HasAsymptoticCutoff`.** On a shared probability space
`(Ω, μ)` along any countably generated filter `l` (in particular `atTop` on `ℕ`), if `τ i` is
eventually `μ`-almost-everywhere measurable, `0 < m i` eventually, and `(τ i ω).toReal / m i → 1`
for `μ`-almost every `ω`, then `HasAsymptoticCutoff (fun _ ↦ μ) τ m l` holds. -/
theorem hasAsymptoticCutoff_of_ae_tendsto_div_one {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : ι → Ω → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (hτ : ∀ᶠ i in l, AEMeasurable (τ i) μ)
    (hm : ∀ᶠ i in l, 0 < m i)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ (τ i ω).toReal / m i) l (𝓝 1)) :
    HasAsymptoticCutoff (fun _ ↦ μ) τ m l := by
  refine hasAsymptoticCutoff_of_tendsto_measureReal_abs_sub_ge hm fun ε hε ↦
    Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu.eventually hτ)
  let f : ℕ → Ω → ℝ := fun n ω ↦ if N₀ ≤ n then (τ (u n) ω).toReal / m (u n) else 1
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · simp only [f, hn, ↓reduceIte]
      exact ((ENNReal.measurable_toReal.comp_aemeasurable
        (hN₀ n hn)).div_const _).aestronglyMeasurable
    · simp only [f, hn, ↓reduceIte]; exact aestronglyMeasurable_const
  have hf_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 ((fun _ : Ω ↦ (1 : ℝ)) ω)) :=
    hae.mono fun ω hω ↦
      (hω.comp hu).congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ by simp [f, hn])
  have hlim_real :
      Tendsto (fun n ↦ μ.real {ω | ENNReal.ofReal ε ≤ edist (f n ω) 1}) atTop (𝓝 0) := by
    simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendstoInMeasure_of_tendsto_ae hf_meas hf_ae (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
  refine hlim_real.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ congrArg μ.real ?_)
  ext ω
  simp only [mem_ofPred_eq, f, hn, ↓reduceIte, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

/-- **Mutual exclusivity of asymptotic exponentiality and abrupt cut-off.** Along any proper filter
`[l.NeBot]` on probability spaces, a family `(P, τ, m)` cannot simultaneously satisfy
`IsAsymptoticallyExponential` and `HasAsymptoticCutoff`. -/
theorem not_isAsymptoticallyExponential_and_hasAsymptoticCutoff {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.NeBot] :
    ¬ (IsAsymptoticallyExponential P τ m l ∧ HasAsymptoticCutoff P τ m l) := by
  rintro ⟨hexp, c₁, hc₁, c₂, -, hcut⟩
  have hlim_le : 1 ≤ Real.exp (-c₁) := le_of_tendsto_of_tendsto' hcut (hexp c₁ hc₁.le)
    fun _ ↦ measureReal_mono fun _ hω ↦ hω.1
  have hexp_lt : Real.exp (-c₁) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc₁)
  linarith

/-- An asymptotically exponential family along `[l.NeBot]` never has asymptotic cut-off. -/
theorem IsAsymptoticallyExponential.not_hasAsymptoticCutoff {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.NeBot]
    (h : IsAsymptoticallyExponential P τ m l) : ¬ HasAsymptoticCutoff P τ m l :=
  fun hcut ↦ not_isAsymptoticallyExponential_and_hasAsymptoticCutoff ⟨h, hcut⟩

/-- A family exhibiting asymptotic cut-off along `[l.NeBot]` is never asymptotically exponential. -/
theorem HasAsymptoticCutoff.not_isAsymptoticallyExponential {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {τ : ∀ i, Ω i → ℝ≥0∞} {m : ι → ℝ} {l : Filter ι} [l.NeBot]
    (h : HasAsymptoticCutoff P τ m l) : ¬ IsAsymptoticallyExponential P τ m l :=
  fun hexp ↦ not_isAsymptoticallyExponential_and_hasAsymptoticCutoff ⟨hexp, h⟩

/-- **Non-exhaustiveness of asymptotic exponentiality and cut-off.** On the `[Nontrivial]` Borel
space `ℝ`, the uniform probability measure `(2⁻¹ : ℝ≥0∞) • volume.restrict (Ioc 0 2)` with
observable `τ x = ENNReal.ofReal x` is atomless, satisfies `0 < τ x ∧ τ x < ⊤` almost everywhere,
and has exact mean `∫⁻ x, τ x ∂P = 1`, yet the constant sequence `(P, τ, 1)` along `atTop` on `ℕ`
satisfies neither `IsAsymptoticallyExponential` nor `HasAsymptoticCutoff`. -/
theorem exists_not_isAsymptoticallyExponential_and_not_hasAsymptoticCutoff :
    ∃ (P : Measure ℝ) (τ : ℝ → ℝ≥0∞),
      IsProbabilityMeasure P ∧ ∀ [IsProbabilityMeasure P],
        Measurable τ ∧ (∀ᵐ x ∂P, 0 < τ x ∧ τ x < ⊤) ∧ ∫⁻ x, τ x ∂P = 1 ∧
        ¬ IsAsymptoticallyExponential (fun _ : ℕ ↦ P) (fun _ ↦ τ) (fun _ ↦ 1) atTop ∧
        ¬ HasAsymptoticCutoff (fun _ : ℕ ↦ P) (fun _ ↦ τ) (fun _ ↦ 1) atTop := by
  let P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Ioc 0 2)
  let τ : ℝ → ℝ≥0∞ := ENNReal.ofReal
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [show (2 : ℝ) - 0 = 2 by ring, ENNReal.ofReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine ⟨P, τ, hP_prob, fun {_} ↦ ⟨ENNReal.measurable_ofReal, ?_, ?_, ?_, ?_⟩⟩
  · have hcompl : P {x : ℝ | x ∉ Ioc (0 : ℝ) 2} = 0 := by
      change 2⁻¹ * (volume.restrict (Ioc 0 2)) (Ioc (0 : ℝ) 2)ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty, mul_zero]
    filter_upwards [ae_iff.2 hcompl] with x (hx : x ∈ Ioc (0 : ℝ) 2)
    exact ⟨ENNReal.ofReal_pos.2 hx.1, ENNReal.ofReal_lt_top⟩
  · have hlint : ∫⁻ x in Ioc (0 : ℝ) 2, ENNReal.ofReal x ∂volume = 2 := by
      have hint : Integrable (fun x : ℝ ↦ x) (volume.restrict (Ioc (0 : ℝ) 2)) :=
        (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 2)] fun x : ℝ ↦ x :=
        (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ hx.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        show ∫ x in (0 : ℝ)..2, x = 2 by rw [integral_id]; norm_num, ENNReal.ofReal_ofNat]
    simp only [P, τ, lintegral_smul_measure, smul_eq_mul, hlint]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · intro hexp
    have h2 := hexp 2 (by norm_num)
    have hnull : P {x : ℝ | ENNReal.ofReal (2 * (1 : ℝ)) < τ x} = 0 := by
      have hempty : {x : ℝ | ENNReal.ofReal (2 * (1 : ℝ)) < τ x} ∩ Ioc 0 2 = ∅ := by
        ext x
        refine ⟨fun ⟨hlt, hx0, hx2⟩ ↦ False.elim ?_, False.elim⟩
        rw [mul_one] at hlt; linarith [(ENNReal.ofReal_lt_ofReal_iff hx0).1 hlt]
      change 2⁻¹ * (volume.restrict (Ioc 0 2)) {x : ℝ | ENNReal.ofReal (2 * (1 : ℝ)) < τ x} = 0
      rw [Measure.restrict_apply' measurableSet_Ioc, hempty, measure_empty, mul_zero]
    have hzero : P.real {x : ℝ | ENNReal.ofReal (2 * (1 : ℝ)) < τ x} = 0 := by
      rw [Measure.real, hnull, ENNReal.toReal_zero]
    change Tendsto (fun _ : ℕ ↦ P.real {x : ℝ | ENNReal.ofReal (2 * (1 : ℝ)) < τ x}) atTop
      (𝓝 (Real.exp (-2))) at h2
    rw [hzero] at h2
    exact (Real.exp_pos (-2)).ne (tendsto_nhds_unique tendsto_const_nhds h2)
  · rintro ⟨c₁, hc₁, c₂, -, hcut⟩
    let δ : ℝ := min c₁ 2
    have hδ_pos : 0 < δ := lt_min hc₁ (by norm_num)
    have hub : ∀ _n : ℕ,
        P.real {x : ℝ | ENNReal.ofReal (c₁ * 1) < τ x ∧ τ x < ENNReal.ofReal (c₂ * 1)} ≤
          1 - δ / 2 := fun _ ↦ by
      have hsub : {x : ℝ | ENNReal.ofReal c₁ < ENNReal.ofReal x ∧
          ENNReal.ofReal x < ENNReal.ofReal c₂} ∩ Ioc 0 2 ⊆ Ioc δ 2 := by
        rintro x ⟨⟨hx1, -⟩, hx0, hx2⟩
        exact ⟨(min_le_left c₁ 2).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hx0).1 hx1), hx2⟩
      have hmeas_le : P {x : ℝ | ENNReal.ofReal (c₁ * 1) < τ x ∧ τ x < ENNReal.ofReal (c₂ * 1)} ≤
          ENNReal.ofReal (1 - δ / 2) := by
        simp only [P, τ, mul_one, smul_apply, smul_eq_mul]
        calc (2⁻¹ : ℝ≥0∞) * (volume.restrict (Ioc 0 2))
              {x | ENNReal.ofReal c₁ < ENNReal.ofReal x ∧ ENNReal.ofReal x < ENNReal.ofReal c₂}
            = (2⁻¹ : ℝ≥0∞) * volume ({x | ENNReal.ofReal c₁ < ENNReal.ofReal x ∧
                ENNReal.ofReal x < ENNReal.ofReal c₂} ∩ Ioc 0 2) := by
              rw [Measure.restrict_apply' measurableSet_Ioc]
          _ ≤ (2⁻¹ : ℝ≥0∞) * volume (Ioc δ 2) := mul_le_mul_right (measure_mono hsub) _
          _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 - δ) := by
              rw [Real.volume_Ioc, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
                ENNReal.ofReal_ofNat, one_div]
          _ = ENNReal.ofReal (1 - δ / 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
      rwa [ENNReal.toReal_ofReal (by linarith [min_le_right c₁ 2])] at h1
    linarith [le_of_tendsto' hcut hub]

end AsymptoticCutoff

/-! ### Markov-kernel entrance-time metastability and cut-off -/

namespace Kernel

section Definitions

/-- A sequence of discrete-time homogeneous Markov kernels `κ N` on measurable state spaces `S N`
with starting states `x₀ N` and target sets `T N` is **metastable** (`Kernel.IsMetastableSeq`) if
the first entrance time `hittingAfter (fun k w ↦ w k) (T N) 0` under
`markovChainLaw (Measure.dirac (x₀ N)) (κ N)`, normalized by the mean entrance time
`((κ N).meanSetHittingTime (T N) (x₀ N)).toReal`, is asymptotically exponential along `atTop`. -/
def IsMetastableSeq {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) : Prop :=
  IsAsymptoticallyExponential
    (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
    (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 0))
    (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
    atTop

/-- Definitional expansion of `Kernel.IsMetastableSeq` in terms of
`ProbabilityTheory.IsAsymptoticallyExponential`. -/
theorem isMetastableSeq_def {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) :
    IsMetastableSeq κ x₀ T =
      IsAsymptoticallyExponential
        (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
        (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 0))
        (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
        atTop := by rfl

@[simp, grind =]
theorem isMetastableSeq_iff {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) :
    IsMetastableSeq κ x₀ T ↔
      ∀ t : ℝ, 0 ≤ t →
        Tendsto
          (fun N ↦ (markovChainLaw (Measure.dirac (x₀ N)) (κ N)).real
            {ω | ENNReal.ofReal (t * ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) <
              ENat.toENNReal (Function.hittingAfter ω (T N) 0)})
          atTop (𝓝 (Real.exp (-t))) := by rfl

/-- A sequence of discrete-time homogeneous Markov kernels `κ N` with starting states `x₀ N` and
target sets `T N` exhibits **hitting-time cut-off** (`Kernel.HasHittingCutoffSeq`) if the first
entrance time `hittingAfter (fun k w ↦ w k) (T N) 0` under
`markovChainLaw (Measure.dirac (x₀ N)) (κ N)`, normalized by
`((κ N).meanSetHittingTime (T N) (x₀ N)).toReal`, satisfies `HasAsymptoticCutoff` along `atTop`. -/
def HasHittingCutoffSeq {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) : Prop :=
  HasAsymptoticCutoff
    (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
    (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 0))
    (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
    atTop

/-- Definitional expansion of `Kernel.HasHittingCutoffSeq` in terms of
`ProbabilityTheory.HasAsymptoticCutoff`. -/
theorem hasHittingCutoffSeq_def {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) :
    HasHittingCutoffSeq κ x₀ T =
      HasAsymptoticCutoff
        (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
        (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 0))
        (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
        atTop := by rfl

@[simp, grind =]
theorem hasHittingCutoffSeq_iff {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) :
    HasHittingCutoffSeq κ x₀ T ↔
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, c₁ < c₂ ∧
        Tendsto
          (fun N ↦ (markovChainLaw (Measure.dirac (x₀ N)) (κ N)).real
            {ω | ENNReal.ofReal (c₁ * ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) <
                ENat.toENNReal (Function.hittingAfter ω (T N) 0) ∧
              ENat.toENNReal (Function.hittingAfter ω (T N) 0) <
                ENNReal.ofReal (c₂ * ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)})
          atTop (𝓝 1) := by rfl

private lemma hittingAfter_zero_eq_one_of_notMem {α : Type*} {A : Set α} {ω : ℕ → α}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  exact ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact absurd hjA hω
      · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩,
    fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩

/-- When `x₀ N ∉ T N` and `T N` is measurable eventually, `IsMetastableSeq` is unchanged upon
replacing `hittingAfter ... 0` by the positive-time hitting time `hittingAfter ... 1`. -/
theorem isMetastableSeq_iff_hittingAfter_one {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    {κ : ∀ N, Kernel (S N) (S N)} [∀ N, IsMarkovKernel (κ N)]
    {x₀ : ∀ N, S N} {T : ∀ N, Set (S N)}
    (hx₀ : ∀ᶠ N in atTop, x₀ N ∉ T N) (hT : ∀ᶠ N in atTop, MeasurableSet (T N)) :
    IsMetastableSeq κ x₀ T ↔
      IsAsymptoticallyExponential
        (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
        (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 1))
        (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
        atTop := by
  rw [isMetastableSeq_def, isAsymptoticallyExponential_iff, isAsymptoticallyExponential_iff]
  refine forall₂_congr fun t _ ↦ tendsto_congr' ?_
  filter_upwards [hx₀, hT] with N hx₀N hTN
  refine measureReal_congr ?_
  filter_upwards [(κ N).ae_eval_zero_mem_of_mem hTN.compl hx₀N] with ω hω
  simp only [hittingAfter_zero_eq_one_of_notMem hω]

/-- When `x₀ N ∉ T N` and `T N` is measurable eventually, `HasHittingCutoffSeq` is unchanged upon
replacing `hittingAfter ... 0` by `hittingAfter ... 1`. -/
theorem hasHittingCutoffSeq_iff_hittingAfter_one {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    {κ : ∀ N, Kernel (S N) (S N)} [∀ N, IsMarkovKernel (κ N)]
    {x₀ : ∀ N, S N} {T : ∀ N, Set (S N)}
    (hx₀ : ∀ᶠ N in atTop, x₀ N ∉ T N) (hT : ∀ᶠ N in atTop, MeasurableSet (T N)) :
    HasHittingCutoffSeq κ x₀ T ↔
      HasAsymptoticCutoff
        (fun N ↦ markovChainLaw (Measure.dirac (x₀ N)) (κ N))
        (fun N ω ↦ ENat.toENNReal (Function.hittingAfter ω (T N) 1))
        (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal)
        atTop := by
  rw [hasHittingCutoffSeq_def, hasAsymptoticCutoff_iff, hasAsymptoticCutoff_iff]
  refine exists_congr fun c₁ ↦ and_congr_right fun _ ↦ exists_congr fun c₂ ↦ and_congr_right fun _ ↦
    tendsto_congr' ?_
  filter_upwards [hx₀, hT] with N hx₀N hTN
  refine measureReal_congr ?_
  filter_upwards [(κ N).ae_eval_zero_mem_of_mem hTN.compl hx₀N] with ω hω
  simp only [hittingAfter_zero_eq_one_of_notMem hω]

/-- **Mutual exclusivity of metastability and hitting-time cut-off** for Markov kernel sequences. -/
theorem not_isMetastableSeq_and_hasHittingCutoffSeq {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N)) :
    ¬ (IsMetastableSeq κ x₀ T ∧ HasHittingCutoffSeq κ x₀ T) := by
  rw [isMetastableSeq_def, hasHittingCutoffSeq_def]
  exact not_isAsymptoticallyExponential_and_hasAsymptoticCutoff

end Definitions

end Kernel

end ProbabilityTheory
