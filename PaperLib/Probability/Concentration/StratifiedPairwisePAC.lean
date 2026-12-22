module

public import PaperLib.Probability.Concentration.StratifiedPairwise
public import PaperLib.Probability.EmpiricalProcess.Generalization

/-!
# Pairwise Classifier Risk and Uniform Covering-Number PAC Generalization

Uniform generalization bounds for stratified multi-class pairwise empirical risk estimators:

1. **Internal net extraction**: `exists_internal_isSupNet_card_le_of_supCoveringNumber_le` upgrades
   an external `supCoveringNumber` bound at radius `η` to an internal `Finset` `2η`-net inside `𝒱`.
2. **Pairwise classifier risk and unbiasedness**: `pairwiseClassifierRisk`,
   `empiricalPairwiseClassifierRisk`, measurability, unbiasedness, and deterministic `[0, 4 * Bℓ]`
   discrepancy envelope.
3. **Finite-class and uniform covering-number PAC generalization**:
   `measureReal_forall_abs_empiricalPairwiseClassifierRisk_sub_le_ge` and
   `measureReal_sSup_abs_empiricalPairwiseClassifierRisk_sub_le_ge`.

## Main declarations

* `ProbabilityTheory.exists_internal_isSupNet_card_le_of_supCoveringNumber_le`
* `ProbabilityTheory.pairwiseClassifierRisk`, `ProbabilityTheory.empiricalPairwiseClassifierRisk`,
  `ProbabilityTheory.measurable_empiricalPairwiseClassifierRisk`,
  `ProbabilityTheory.integral_empiricalPairwiseClassifierRisk_eq`,
  `ProbabilityTheory.abs_empiricalPairwiseClassifierRisk_sub_le`
* `ProbabilityTheory.measureReal_forall_abs_empiricalPairwiseClassifierRisk_sub_le_ge`,
  `ProbabilityTheory.measureReal_sSup_abs_empiricalPairwiseClassifierRisk_sub_le_ge`

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma abs_sum_le_card_mul {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ C) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * C :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]))

private lemma osc_of_Icc {β : Type*} {h : β → ℝ} {B : ℝ} (hh : ∀ u, h u ∈ Icc 0 B) (u v : β) :
    |h u - h v| ≤ B :=
  abs_sub_le_iff.mpr ⟨by linarith [(hh u).2, (hh v).1], by linarith [(hh v).2, (hh u).1]⟩

private lemma compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : P.real B ≤ δ) :
    1 - δ ≤ P.real A := by
  linarith [(probReal_univ (μ := P)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le A B))]

private lemma rad_exp_eq {K m : ℕ} (hK : 2 ≤ K) (hm : 2 ≤ m)
    {B M δ : ℝ} (hB : 0 < B) (hM : 1 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.exp (-((K : ℝ) * (m : ℝ)) *
      (4 * B * √(Real.log (2 * M / δ) / (2 * ((K : ℝ) * (m : ℝ))))) ^ 2 / (8 * B ^ 2)) =
      δ / M := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlog_nn : 0 ≤ Real.log (2 * M / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hKm_pos : 0 < (K : ℝ) * (m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have harg : -((K : ℝ) * (m : ℝ)) *
      (4 * B * √(Real.log (2 * M / δ) / (2 * ((K : ℝ) * (m : ℝ))))) ^ 2 / (8 * B ^ 2) =
      -Real.log (2 * M / δ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
    field_simp [hB.ne', hKm_pos.ne']; ring
  rw [harg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ)]
  field_simp [hδ.ne', hM_pos.ne']

/-- **Internal `2η`-net extraction from bounded `supCoveringNumber`.** Whenever
`supCoveringNumber S η 𝒱 ≤ ENNReal.ofReal M` with `0 ≤ M`, there exists an internal finite subset
`𝒩' : Finset (β → ℝ)` with `↑𝒩' ⊆ 𝒱`, `IsSupNet S (2 * η) 𝒱 𝒩'`, and `(𝒩'.card : ℝ) ≤ M`. -/
theorem exists_internal_isSupNet_card_le_of_supCoveringNumber_le {β : Type*} {S : Set β}
    {η : ℝ} {𝒱 : Set (β → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hcov : supCoveringNumber S η 𝒱 ≤ ENNReal.ofReal M) :
    ∃ 𝒩' : Finset (β → ℝ), (↑𝒩' : Set (β → ℝ)) ⊆ 𝒱 ∧ IsSupNet S (2 * η) 𝒱 𝒩' ∧
      (𝒩'.card : ℝ) ≤ M := by
  classical
  obtain ⟨𝒩, h𝒩_net, h𝒩_card⟩ := exists_isSupNet_card_le_of_supCoveringNumber_le hM hcov
  rw [isSupNet_iff] at h𝒩_net
  let 𝒩_act : Finset (β → ℝ) := 𝒩.filter fun g ↦ ∃ h ∈ 𝒱, ∀ z ∈ S, |h z - g z| ≤ η
  let 𝒩' : Finset (β → ℝ) := 𝒩_act.attach.image fun g ↦ (Finset.mem_filter.mp g.property).2.choose
  refine ⟨𝒩', fun w hw ↦ ?_, isSupNet_iff.mpr fun f hf ↦ ?_, ?_⟩
  · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact (Finset.mem_filter.mp g.property).2.choose_spec.1
  · obtain ⟨g, hg_mem, hfg⟩ := h𝒩_net f hf
    have hg_act : g ∈ 𝒩_act := Finset.mem_filter.mpr ⟨hg_mem, f, hf, hfg⟩
    refine ⟨(Finset.mem_filter.mp hg_act).2.choose,
      Finset.mem_image.mpr ⟨⟨g, hg_act⟩, Finset.mem_attach _ _, rfl⟩, fun z hz ↦ ?_⟩
    have hwg := (Finset.mem_filter.mp hg_act).2.choose_spec.2 z hz
    rw [show f z - (Finset.mem_filter.mp hg_act).2.choose z =
      (f z - g z) - ((Finset.mem_filter.mp hg_act).2.choose z - g z) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hfg z hz) hwg).trans_eq (two_mul η).symm)
  · exact (Nat.cast_le.mpr (Finset.card_image_le.trans
      ((Finset.card_attach).trans_le (Finset.card_filter_le _ _)))).trans h𝒩_card

section Generalization

variable {κ α : Type*} [Fintype κ]

/-- Population pairwise classifier risk for binary loss `ℓ : Bool → ℝ → ℝ` and kernel `V`. -/
def pairwiseClassifierRisk [MeasurableSpace α] (μ : κ → Measure α) (ℓ : Bool → ℝ → ℝ)
    (V : α × α → ℝ) : ℝ :=
  stratifiedPairwiseMean μ (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p))

theorem pairwiseClassifierRisk_def [MeasurableSpace α] (μ : κ → Measure α) (ℓ : Bool → ℝ → ℝ)
    (V : α × α → ℝ) : pairwiseClassifierRisk μ ℓ V =
      stratifiedPairwiseMean μ (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p)) := by rfl

/-- Empirical pairwise classifier risk on a stratified sample `X : κ × Fin m → α`. -/
def empiricalPairwiseClassifierRisk (m : ℕ) (ℓ : Bool → ℝ → ℝ) (V : α × α → ℝ)
    (X : κ × Fin m → α) : ℝ :=
  empiricalStratifiedPairwise (m := m) (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p)) X

theorem empiricalPairwiseClassifierRisk_def (m : ℕ) (ℓ : Bool → ℝ → ℝ) (V : α × α → ℝ)
    (X : κ × Fin m → α) : empiricalPairwiseClassifierRisk m ℓ V X =
      empiricalStratifiedPairwise (m := m) (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p)) X := by
  rfl

/-- Measurability of `empiricalPairwiseClassifierRisk` when `ℓ b` and `V` are measurable. -/
theorem measurable_empiricalPairwiseClassifierRisk [MeasurableSpace α] (m : ℕ)
    {ℓ : Bool → ℝ → ℝ} (hℓ : ∀ b, Measurable (ℓ b)) {V : α × α → ℝ} (hV : Measurable V) :
    Measurable (empiricalPairwiseClassifierRisk (κ := κ) m ℓ V) := by
  rw [show empiricalPairwiseClassifierRisk (κ := κ) m ℓ V = _ from
    funext (empiricalPairwiseClassifierRisk_def m ℓ V)]
  exact measurable_empiricalStratifiedPairwise ((hℓ false).comp hV) ((hℓ true).comp hV)

/-- Unbiasedness of `empiricalPairwiseClassifierRisk` for bounded measurable pairwise losses. -/
theorem integral_empiricalPairwiseClassifierRisk_eq [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Bool → ℝ → ℝ} (hℓ : ∀ b, Measurable (ℓ b)) {Bℓ : ℝ}
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ) {V : α × α → ℝ} (hV : Measurable V) :
    ∫ X, empiricalPairwiseClassifierRisk m ℓ V X ∂stratifiedSampleMeasure μ m =
      pairwiseClassifierRisk μ ℓ V :=
  integral_empiricalStratifiedPairwise_eq_of_abs_sub_le μ hκ hm
    ((hℓ false).comp hV) ((hℓ true).comp hV)
    (osc_of_Icc fun p ↦ hℓ_bdd false (V p)) (osc_of_Icc fun p ↦ hℓ_bdd true (V p))

private lemma meas_of_lip {f : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ y₁ y₂, |f y₁ - f y₂| ≤ L * |y₁ - y₂|) : Measurable f := by
  refine (Metric.continuous_iff.mpr fun y ε hε ↦ ⟨ε / (|L| + 1), div_pos hε (by positivity),
    fun y' hy' ↦ ?_⟩).measurable
  rw [Real.dist_eq] at hy' ⊢
  have hL1 : L ≤ |L| + 1 := by linarith [le_abs_self L]
  exact (hlip y' y).trans_lt ((mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hy' (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))))

private lemma abs_inv_nat_mul_le {N : ℕ} {D C : ℝ} (hC : 0 ≤ C) (hD : |D| ≤ (N : ℝ) * C) :
    |(N : ℝ)⁻¹ * D| ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simpa using hC
  · rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hpos))]
    exact (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
      (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hpos.ne') C)

private lemma abs_emp_le {m : ℕ} {h₁ h₂ : α × α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {X : κ × Fin m → α} (hh₁ : ∀ p q, |h₁ (X p, X q)| ≤ C) (hh₂ : ∀ p q, |h₂ (X p, X q)| ≤ C) :
    |empiricalStratifiedPairwise h₁ h₂ X| ≤ 2 * C := by
  classical
  have hc : |empiricalCrossStratumPairwise h₁ X| ≤ C := by
    rw [empiricalCrossStratumPairwise_def]; refine abs_inv_nat_mul_le hC ?_
    have hr : ∀ i j r, |∑ s : Fin m, h₁ (X (i, r), X (j, s))| ≤ (m : ℝ) * C := fun _ _ _ ↦
      (abs_sum_le_card_mul _ fun _ _ ↦ hh₁ _ _).trans_eq (by simp [Fintype.card_fin])
    have hj : ∀ i j, |∑ r : Fin m, ∑ s : Fin m, h₁ (X (i, r), X (j, s))| ≤
        (m : ℝ) * ((m : ℝ) * C) := fun i j ↦
      (abs_sum_le_card_mul _ fun r _ ↦ hr i j r).trans_eq (by simp [Fintype.card_fin])
    have hi : ∀ i : κ, |∑ j ∈ Finset.univ.erase i, ∑ r : Fin m, ∑ s : Fin m,
        h₁ (X (i, r), X (j, s))| ≤ ((Fintype.card κ - 1 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) * C)) :=
      fun i ↦ (abs_sum_le_card_mul _ fun j _ ↦ hj i j).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
    exact (abs_sum_le_card_mul _ fun i _ ↦ hi i).trans_eq (by simp; ring)
  have hw : |empiricalWithinStratumPairwise h₂ X| ≤ C := by
    rw [empiricalWithinStratumPairwise_def]; refine abs_inv_nat_mul_le hC ?_
    have hr : ∀ k (r : Fin m), |∑ s ∈ Finset.univ.erase r, h₂ (X (k, r), X (k, s))| ≤
        ((m - 1 : ℕ) : ℝ) * C := fun _ r ↦
      (abs_sum_le_card_mul _ fun _ _ ↦ hh₂ _ _).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ r), Fintype.card_fin])
    have hk : ∀ k : κ, |∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, h₂ (X (k, r), X (k, s))| ≤
        (m : ℝ) * (((m - 1 : ℕ) : ℝ) * C) := fun k ↦
      (abs_sum_le_card_mul _ fun r _ ↦ hr k r).trans_eq (by simp [Fintype.card_fin])
    exact (abs_sum_le_card_mul _ fun k _ ↦ hk k).trans_eq (by simp; ring)
  rw [empiricalStratifiedPairwise_def]
  linarith [abs_add_le (empiricalCrossStratumPairwise h₁ X) (empiricalWithinStratumPairwise h₂ X)]

private lemma abs_pop_le [MeasurableSpace α] (μ : κ → Measure α) {h₁ h₂ : α × α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hh₁ : ∀ i j : κ, |∫ p, h₁ p ∂(μ i).prod (μ j)| ≤ C)
    (hh₂ : ∀ k : κ, |∫ p, h₂ p ∂(μ k).prod (μ k)| ≤ C) :
    |stratifiedPairwiseMean μ h₁ h₂| ≤ 2 * C := by
  classical
  have hc : |crossStratumPairwiseMean μ h₁| ≤ C := by
    rw [crossStratumPairwiseMean_def]; refine abs_inv_nat_mul_le hC ?_
    have hi : ∀ i : κ, |∑ j ∈ Finset.univ.erase i, ∫ p, h₁ p ∂(μ i).prod (μ j)| ≤
        ((Fintype.card κ - 1 : ℕ) : ℝ) * C := fun i ↦
      (abs_sum_le_card_mul _ fun j _ ↦ hh₁ i j).trans_eq
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
    exact (abs_sum_le_card_mul _ fun i _ ↦ hi i).trans_eq (by simp; ring)
  have hw : |withinStratumPairwiseMean μ h₂| ≤ C := by
    rw [withinStratumPairwiseMean_def]
    exact abs_inv_nat_mul_le hC ((abs_sum_le_card_mul _ fun k _ ↦ hh₂ k).trans_eq (by simp))
  rw [stratifiedPairwiseMean_def]
  linarith [abs_add_le (crossStratumPairwiseMean μ h₁) (withinStratumPairwiseMean μ h₂)]

/-- **Deterministic `[0, 4 * Bℓ]` discrepancy envelope** for `[0, Bℓ]`-valued pairwise losses. -/
theorem abs_empiricalPairwiseClassifierRisk_sub_le [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (m : ℕ) {ℓ : Bool → ℝ → ℝ} {Bℓ : ℝ} (hBℓ : 0 ≤ Bℓ)
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ) (V : α × α → ℝ) (X : κ × Fin m → α) :
    |empiricalPairwiseClassifierRisk m ℓ V X - pairwiseClassifierRisk μ ℓ V| ≤ 4 * Bℓ := by
  have habs : ∀ b y, |ℓ b y| ≤ Bℓ := fun b y ↦
    (abs_of_nonneg (hℓ_bdd b y).1).trans_le (hℓ_bdd b y).2
  have hIb : ∀ (ν : Measure (α × α)) [IsProbabilityMeasure ν] (b : Bool),
      |∫ p, ℓ b (V p) ∂ν| ≤ Bℓ := fun ν _ b ↦ by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (ae_of_all ν fun p ↦ (Real.norm_eq_abs _).trans_le (habs b (V p)))
  have hemp := abs_emp_le (h₁ := fun p ↦ ℓ false (V p)) (h₂ := fun p ↦ ℓ true (V p)) (X := X)
    hBℓ (fun _ _ ↦ habs false _) (fun _ _ ↦ habs true _)
  have hpop := abs_pop_le μ hBℓ
    (fun i j ↦ hIb ((μ i).prod (μ j)) false) (fun k ↦ hIb ((μ k).prod (μ k)) true)
  rw [empiricalPairwiseClassifierRisk_def, pairwiseClassifierRisk_def]
  linarith [abs_sub (empiricalStratifiedPairwise (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p)) X)
    (stratifiedPairwiseMean μ (fun p ↦ ℓ false (V p)) (fun p ↦ ℓ true (V p)))]

private lemma abs_emp_lip {m : ℕ} {ℓ : Bool → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |ℓ b y₁ - ℓ b y₂| ≤ L * |y₁ - y₂|) {Ω : Set α}
    {V W : α × α → ℝ} {r : ℝ} (hr : 0 ≤ r) (hVW : ∀ z ∈ Ω ×ˢ Ω, |V z - W z| ≤ r)
    {X : κ × Fin m → α} (hX : ∀ q, X q ∈ Ω) :
    |empiricalPairwiseClassifierRisk m ℓ V X - empiricalPairwiseClassifierRisk m ℓ W X| ≤
      2 * L * r := by
  classical
  have hlin : empiricalPairwiseClassifierRisk m ℓ V X - empiricalPairwiseClassifierRisk m ℓ W X =
      empiricalStratifiedPairwise (fun p ↦ ℓ false (V p) - ℓ false (W p))
        (fun p ↦ ℓ true (V p) - ℓ true (W p)) X := by
    simp only [empiricalPairwiseClassifierRisk_def, empiricalStratifiedPairwise_def,
      empiricalCrossStratumPairwise_def, empiricalWithinStratumPairwise_def,
      Finset.sum_sub_distrib, mul_sub]; ring
  rw [hlin, mul_assoc]
  exact abs_emp_le (mul_nonneg hL hr)
    (fun p q ↦ (hlip false _ _).trans (mul_le_mul_of_nonneg_left (hVW _ ⟨hX p, hX q⟩) hL))
    (fun p q ↦ (hlip true _ _).trans (mul_le_mul_of_nonneg_left (hVW _ ⟨hX p, hX q⟩) hL))

private lemma abs_pop_lip [MeasurableSpace α] (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)]
    {ℓ : Bool → ℝ → ℝ} {L Bℓ : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |ℓ b y₁ - ℓ b y₂| ≤ L * |y₁ - y₂|) (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ)
    {Ω : Set α} (hΩ : ∀ k, ∀ᵐ x ∂μ k, x ∈ Ω) {V W : α × α → ℝ} (hV : Measurable V)
    (hW : Measurable W) {r : ℝ} (hr : 0 ≤ r) (hVW : ∀ z ∈ Ω ×ˢ Ω, |V z - W z| ≤ r) :
    |pairwiseClassifierRisk μ ℓ V - pairwiseClassifierRisk μ ℓ W| ≤ 2 * L * r := by
  classical
  have hI : ∀ i j : κ, ∀ b : Bool, ∀ U : α × α → ℝ, Measurable U →
      Integrable (fun z ↦ ℓ b (U z)) ((μ i).prod (μ j)) := fun i j b U hU ↦
    Integrable.of_bound ((meas_of_lip (hlip b)).comp hU).aestronglyMeasurable Bℓ
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hℓ_bdd b (U z)).1]
        exact (hℓ_bdd b (U z)).2)
  have hlin : pairwiseClassifierRisk μ ℓ V - pairwiseClassifierRisk μ ℓ W =
      stratifiedPairwiseMean μ (fun p ↦ ℓ false (V p) - ℓ false (W p))
        (fun p ↦ ℓ true (V p) - ℓ true (W p)) := by
    simp only [pairwiseClassifierRisk_def, stratifiedPairwiseMean_def, crossStratumPairwiseMean_def,
      withinStratumPairwiseMean_def]
    have hc : ∀ i j : κ, (∫ p, ℓ false (V p) ∂(μ i).prod (μ j)) -
        ∫ p, ℓ false (W p) ∂(μ i).prod (μ j) =
        ∫ p, (ℓ false (V p) - ℓ false (W p)) ∂(μ i).prod (μ j) := fun i j ↦
      (integral_sub (hI i j false V hV) (hI i j false W hW)).symm
    have hw : ∀ k : κ, (∫ p, ℓ true (V p) ∂(μ k).prod (μ k)) -
        ∫ p, ℓ true (W p) ∂(μ k).prod (μ k) =
        ∫ p, (ℓ true (V p) - ℓ true (W p)) ∂(μ k).prod (μ k) := fun k ↦
      (integral_sub (hI k k true V hV) (hI k k true W hW)).symm
    simp_rw [← hc, ← hw, Finset.sum_sub_distrib, mul_sub]; ring
  have hbd : ∀ i j : κ, ∀ b : Bool,
      |∫ z, (ℓ b (V z) - ℓ b (W z)) ∂(μ i).prod (μ j)| ≤ L * r := fun i j b ↦ by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (((Measure.quasiMeasurePreserving_fst.ae (hΩ i)).and
        (Measure.quasiMeasurePreserving_snd.ae (hΩ j))).mono fun z hz ↦
          (Real.norm_eq_abs _).trans_le
            ((hlip b _ _).trans (mul_le_mul_of_nonneg_left (hVW z hz) hL)))
  rw [hlin, mul_assoc]
  exact abs_pop_le μ (mul_nonneg hL hr) (fun i j ↦ hbd i j false) (fun k ↦ hbd k k true)

private lemma bad_union_le [MeasurableSpace α] (μ : κ → Measure α)
    [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Bool → ℝ → ℝ} (hℓ_meas : ∀ b, Measurable (ℓ b)) {Bℓ : ℝ} (hBℓ : 0 ≤ Bℓ)
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ) {ℱ : Finset (α × α → ℝ)}
    (hℱ_meas : ∀ V ∈ ℱ, Measurable V) {M : ℝ} (hM1 : 1 ≤ M) (hcard : (ℱ.card : ℝ) ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (stratifiedSampleMeasure μ m).real
      (⋃ V ∈ ℱ, {X : κ × Fin m → α |
        ¬ |empiricalPairwiseClassifierRisk m ℓ V X - pairwiseClassifierRisk μ ℓ V| ≤
          4 * Bℓ * √(Real.log (2 * M / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))}) ≤ δ := by
  set ε : ℝ := 4 * Bℓ * √(Real.log (2 * M / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))
  rcases eq_or_lt_of_le hBℓ with rfl | hBℓ_pos
  · have hempty : (⋃ V ∈ ℱ, {X : κ × Fin m → α |
        ¬ |empiricalPairwiseClassifierRisk m ℓ V X - pairwiseClassifierRisk μ ℓ V| ≤ ε}) = ∅ := by
      ext X; simp only [mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      push Not; intro V _
      linarith [abs_empiricalPairwiseClassifierRisk_sub_le μ m le_rfl hℓ_bdd V X,
        show 0 ≤ ε from mul_nonneg (by positivity) (Real.sqrt_nonneg _)]
    rw [hempty, measureReal_empty]; exact hδ.le
  · have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    have hsingle : ∀ V ∈ ℱ, (stratifiedSampleMeasure μ m).real
        {X : κ × Fin m → α | ¬ |empiricalPairwiseClassifierRisk m ℓ V X -
          pairwiseClassifierRisk μ ℓ V| ≤ ε} ≤ δ / M := fun V hV ↦
      (measureReal_mono fun _ hX ↦ (not_le.mp hX).le).trans
        ((measureReal_abs_empiricalStratifiedPairwise_sub_ge_le_of_mem_Icc
          μ hκ hm ((hℓ_meas false).comp (hℱ_meas V hV)) ((hℓ_meas true).comp (hℱ_meas V hV))
          (fun u ↦ hℓ_bdd false (V u)) (fun u ↦ hℓ_bdd true (V u))
          (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans_eq
          (rad_exp_eq hκ hm hBℓ_pos hM1 hδ hδ1))
    exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hsingle).trans
      ((by simp [Finset.sum_const, nsmul_eq_mul] : (∑ _V ∈ ℱ, δ / M) ≤ (ℱ.card : ℝ) * (δ / M)).trans
        ((mul_le_mul_of_nonneg_right hcard (div_nonneg hδ.le hM_pos.le)).trans_eq
          (mul_div_cancel₀ δ hM_pos.ne'))))

/-- **Finite-class uniform PAC generalization bound for stratified pairwise classifier risk.** -/
theorem measureReal_forall_abs_empiricalPairwiseClassifierRisk_sub_le_ge [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {ℓ : Bool → ℝ → ℝ} (hℓ_meas : ∀ b, Measurable (ℓ b))
    {Bℓ : ℝ} (hBℓ : 0 ≤ Bℓ) (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ)
    {ℱ : Finset (α × α → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_meas : ∀ V ∈ ℱ, Measurable V)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure μ m).real
      {X | ∀ V ∈ ℱ, |empiricalPairwiseClassifierRisk m ℓ V X - pairwiseClassifierRisk μ ℓ V| ≤
        4 * Bℓ * √(Real.log (2 * (ℱ.card : ℝ) / δ) /
          (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} := by
  refine compl_ge_one_sub (fun X _ ↦ ?_)
    (bad_union_le μ hκ hm hℓ_meas hBℓ hℓ_bdd hℱ_meas
      (Nat.one_le_cast.mpr hℱ_ne.card_pos) le_rfl hδ hδ1)
  by_cases hX : ∀ V ∈ ℱ, |empiricalPairwiseClassifierRisk m ℓ V X - pairwiseClassifierRisk μ ℓ V| ≤
      4 * Bℓ * √(Real.log (2 * (ℱ.card : ℝ) / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))
  · exact Or.inl hX
  · push Not at hX; obtain ⟨V, hV, hgt⟩ := hX; exact Or.inr (mem_iUnion₂.mpr ⟨V, hV, hgt.not_ge⟩)

/-- **Uniform covering-number PAC generalization bound for stratified pairwise classifier risk.** -/
theorem measureReal_sSup_abs_empiricalPairwiseClassifierRisk_sub_le_ge [MeasurableSpace α]
    (μ : κ → Measure α) [∀ k, IsProbabilityMeasure (μ k)] (hκ : 2 ≤ Fintype.card κ)
    {m : ℕ} (hm : 2 ≤ m) {Ω : Set α} (hΩ : ∀ k, ∀ᵐ x ∂μ k, x ∈ Ω)
    {ℓ : Bool → ℝ → ℝ} {L Bℓ : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |ℓ b y₁ - ℓ b y₂| ≤ L * |y₁ - y₂|) (hBℓ : 0 ≤ Bℓ)
    (hℓ_bdd : ∀ b y, ℓ b y ∈ Icc 0 Bℓ) {𝒱 : Set (α × α → ℝ)}
    (h𝒱_meas : ∀ V ∈ 𝒱, Measurable V) {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hcov : supCoveringNumber (Ω ×ˢ Ω) η 𝒱 ≤ ENNReal.ofReal M)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (stratifiedSampleMeasure μ m).real
      {X | sSup ((fun V ↦ |empiricalPairwiseClassifierRisk m ℓ V X -
          pairwiseClassifierRisk μ ℓ V|) '' 𝒱) ≤
        8 * L * η + 4 * Bℓ * √(Real.log (2 * M / δ) /
          (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))} := by
  let Rhat := empiricalPairwiseClassifierRisk (κ := κ) (α := α) m ℓ
  let R := pairwiseClassifierRisk μ ℓ
  set ε_stat : ℝ := 4 * Bℓ * √(Real.log (2 * M / δ) / (2 * ((Fintype.card κ : ℝ) * (m : ℝ))))
  have hrhs_nn : 0 ≤ 8 * L * η + ε_stat :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rcases 𝒱.eq_empty_or_nonempty with rfl | h𝒱_ne
  · have huniv : {X : κ × Fin m → α | sSup ((fun V ↦ |Rhat V X - R V|) '' ∅) ≤
        8 * L * η + ε_stat} = univ := by ext X; simpa using hrhs_nn
    rw [huniv, probReal_univ]; linarith
  · obtain ⟨𝒩', h𝒩'_sub, h𝒩'_net, h𝒩'_card⟩ :=
      exists_internal_isSupNet_card_le_of_supCoveringNumber_le hM hcov
    rw [isSupNet_iff] at h𝒩'_net
    obtain ⟨V₀, hV₀⟩ := h𝒱_ne
    obtain ⟨W₀, hW₀_mem, _⟩ := h𝒩'_net V₀ hV₀
    have hM1 : 1 ≤ M := (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨W₀, hW₀_mem⟩)).trans h𝒩'_card
    let B_Ω : Set (κ × Fin m → α) := {X | ¬ ∀ q, X q ∈ Ω}
    have hB_Ω0 : (stratifiedSampleMeasure μ m).real B_Ω = 0 := by
      rw [Measure.real, show (stratifiedSampleMeasure μ m) B_Ω = 0 from
        ae_iff.mp (ae_all_mem_stratifiedSampleMeasure μ m hΩ), ENNReal.toReal_zero]
    let B_net : Set (κ × Fin m → α) := ⋃ W ∈ 𝒩', {X : κ × Fin m → α | ¬ |Rhat W X - R W| ≤ ε_stat}
    have hB_tot : (stratifiedSampleMeasure μ m).real (B_Ω ∪ B_net) ≤ δ :=
      (measureReal_union_le _ _).trans ((add_le_add hB_Ω0.le
        (bad_union_le μ hκ hm (fun b ↦ meas_of_lip (hlip b)) hBℓ hℓ_bdd
          (fun W hW ↦ h𝒱_meas W (h𝒩'_sub (Finset.mem_coe.mpr hW))) hM1 h𝒩'_card hδ hδ1)).trans_eq
        (zero_add δ))
    refine compl_ge_one_sub (fun X _ ↦ ?_) hB_tot
    by_cases hbad : X ∈ B_Ω ∪ B_net
    · exact Or.inr hbad
    · have hne_im : ((fun V ↦ |Rhat V X - R V|) '' 𝒱).Nonempty := ⟨_, ⟨V₀, hV₀, rfl⟩⟩
      refine Or.inl (csSup_le hne_im ?_)
      rintro _ ⟨V, hV, rfl⟩
      have hX_Ω : ∀ q, X q ∈ Ω := fun q ↦ by
        by_contra hnot; exact hbad (Or.inl fun h ↦ hnot (h q))
      obtain ⟨W, hW_mem, hVW⟩ := h𝒩'_net V hV
      have hW_err : |Rhat W X - R W| ≤ ε_stat := by
        by_contra hnot; exact hbad (Or.inr (mem_iUnion₂.mpr ⟨W, hW_mem, hnot⟩))
      have hemp := abs_emp_lip hL hlip (mul_nonneg zero_le_two hη) hVW hX_Ω
      have hpop := abs_pop_lip μ hL hlip hℓ_bdd hΩ (h𝒱_meas V hV)
        (h𝒱_meas W (h𝒩'_sub (Finset.mem_coe.mpr hW_mem))) (mul_nonneg zero_le_two hη) hVW
      have hid : Rhat V X - R V = (Rhat V X - Rhat W X) + (Rhat W X - R W) + -(R V - R W) := by
        ring
      have h1 := abs_add_le ((Rhat V X - Rhat W X) + (Rhat W X - R W)) (-(R V - R W))
      have h2 := abs_add_le (Rhat V X - Rhat W X) (Rhat W X - R W)
      rw [← hid, abs_neg] at h1; linarith

end Generalization

end ProbabilityTheory

end
