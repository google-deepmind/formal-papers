module

public import PaperLib.InformationTheory.ChannelCoding.BasicExt
public import PaperLib.Probability.Decision.NeymanPearson

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Minimum Type II Error, Neyman–Pearson Threshold Bounds, and the PPV Meta-Converse

This module develops hypothesis-testing lower bounds for channel coding on general measurable
spaces using `PaperLib.Probability.Decision.NeymanPearson` and
`PaperLib.InformationTheory.ChannelCoding.Basic`:

1. **Minimum Type II error probability**: `InformationTheory.minTypeIIError P Q α`, defined as
   the infimum of $\beta_\varphi(Q)$ over all randomized tests $\varphi : X \to [0, 1]$ achieving
   power at least $\alpha$ under $P$, with boundary/boundedness API (`_def`, `nonneg`, `le_one`).
2. **Neyman–Pearson threshold inequalities**:
   `InformationTheory.sub_measureReal_le_mul_minTypeIIError`
   and its dominating-measure Radon–Nikodym and `Measure.withDensity` variants
   (`sub_measureReal_le_mul_minTypeIIError_rnDeriv`,
   `sub_measureReal_le_mul_minTypeIIError_withDensity`), bounding
   $\max(0, \alpha - P\{\rho\,q < p\}) \le \rho\,\beta_{1-\alpha}(P, Q)$ for every $\rho > 0$ and
   $\alpha \le 1$.
3. **Polyanskiy–Poor–Verdú Meta-Converse**: `InformationTheory.RandomCode.one_sub_avgErrorProb_le`
   and its explicit-PDF version
   `InformationTheory.RandomCode.one_sub_avgErrorProb_le_of_withDensity`,
   proving for any random code `c : RandomCode α β Ω M₀` (`0 < M₀`) over a channel `W` with
   $\mu$-density `w`, any auxiliary probability measure `q` on `β`, and any `0 < ρ`:
   `max 0 (1 - c.avgErrorProb W - (c.inputDist ⊗ₘ W).real
     {p | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)}) ≤ ρ / (M₀ : ℝ)`.
4. **Witnesses on `Bool` under standard Lean axioms**:
   an unnamed `Bool` hypothesis-testing example and
   `InformationTheory.exists_metaConverse_bool_witness` establishing both universal converse lower
   bound `1 / 2 ≤ c.avgErrorProb Kernel.id` for `M₀ = 4` messages over the 1-bit noiseless channel
   on `Bool` and exact attainment `avgErrorProb = 1 / 2`.

## Main declarations

* `InformationTheory.minTypeIIError`, `InformationTheory.minTypeIIError_def`,
  `InformationTheory.minTypeIIError_nonneg`, `InformationTheory.minTypeIIError_le_one`,
  `InformationTheory.minTypeIIError_le_testPower`.
* `InformationTheory.sub_measureReal_le_mul_minTypeIIError`,
  `InformationTheory.sub_measureReal_le_mul_minTypeIIError_rnDeriv`,
  `InformationTheory.sub_measureReal_le_mul_minTypeIIError_withDensity`.
* `InformationTheory.RandomCode.one_sub_avgErrorProb_le`,
  `InformationTheory.RandomCode.one_sub_avgErrorProb_le_of_withDensity`.
* `InformationTheory.exists_metaConverse_bool_witness`.

## References

* Adeel Mahmood, Aaron B. Wagner, *Channel Coding for Gaussian Channels With Mean and Variance
  Constraints*, arXiv:2501.10953 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Minimum Type II error probability -/

section MinTypeIIError

/-- The minimum Type II error probability $\beta_\alpha(P, Q)$ of testing $P$ against $Q$ at
minimum Type I power $\alpha$, defined as the infimum of `testPower φ Q` over all randomized tests
`φ` satisfying `α ≤ testPower φ P`. -/
@[expose]
noncomputable def minTypeIIError {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ φ : X → ℝ, IsRandomizedTest φ ∧ α ≤ testPower φ P ∧ testPower φ Q = t}

/-- Definitional unfolding of `InformationTheory.minTypeIIError`. -/
lemma minTypeIIError_def {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (α : ℝ) :
    minTypeIIError P Q α =
      sInf {t : ℝ | ∃ φ : X → ℝ, IsRandomizedTest φ ∧ α ≤ testPower φ P ∧ testPower φ Q = t} :=
  rfl

/-- `minTypeIIError P Q α` is always nonnegative. -/
theorem minTypeIIError_nonneg {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) (α : ℝ) :
    0 ≤ minTypeIIError P Q α := by
  rw [minTypeIIError_def]
  refine Real.sInf_nonneg ?_
  rintro t ⟨φ, hφ, _, rfl⟩
  exact hφ.testPower_nonneg Q

/-- For probability measures `P` and `Q`, `minTypeIIError P Q α ≤ 1`. -/
theorem minTypeIIError_le_one {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α : ℝ) :
    minTypeIIError P Q α ≤ 1 := by
  rw [minTypeIIError_def]
  by_cases hα : α ≤ 1
  · refine csInf_le ⟨0, ?_⟩ ⟨fun _ ↦ 1, isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rintro t ⟨φ, hφ, _, rfl⟩; exact hφ.testPower_nonneg Q
    · simpa [testPower_const] using hα
    · simp [testPower_const]
  · have hempty :
        {t : ℝ | ∃ φ : X → ℝ, IsRandomizedTest φ ∧ α ≤ testPower φ P ∧ testPower φ Q = t} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨φ, hφ, hpow, _⟩
      exact hα (hpow.trans (hφ.testPower_le_one P))
    rw [hempty, Real.sInf_empty]
    exact zero_le_one

/-- Any randomized test `φ` with `α ≤ testPower φ P` yields an upper bound
`minTypeIIError P Q α ≤ testPower φ Q`. -/
theorem minTypeIIError_le_testPower {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {α : ℝ} {φ : X → ℝ} (hφ : IsRandomizedTest φ) (hα : α ≤ testPower φ P) :
    minTypeIIError P Q α ≤ testPower φ Q := by
  rw [minTypeIIError_def]
  refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, hα, rfl⟩
  rintro t ⟨ψ, hψ, _, rfl⟩
  exact hψ.testPower_nonneg Q

end MinTypeIIError

/-! ### Neyman–Pearson threshold bounds -/

section NeymanPearsonBounds

private lemma testPower_npTest_sub_zero_eq_measureReal {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (ρ : ℝ) :
    testPower (npTest P₀ P₁ ρ 0) P₁ =
      P₁.real {x | ρ * (P₀.rnDeriv (P₀ + P₁) x).toReal <
        (P₁.rnDeriv (P₀ + P₁) x).toReal} := by
  let A : Set X := {x | ρ * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal}
  have hm0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
  have hm1 := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  have hA_meas : MeasurableSet A := measurableSet_lt (measurable_const.mul hm0) hm1
  have hfun : npTest P₀ P₁ ρ 0 = A.indicator 1 := by
    ext x
    rw [npTest_apply]
    by_cases hx : x ∈ A
    · have hlt : ρ * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := hx
      rw [ite_eq_left hlt, indicator_of_mem hx, Pi.one_apply]
    · have hnlt : ¬ ρ * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := hx
      rw [ite_eq_right hnlt, indicator_of_notMem hx]
      split_ifs <;> rfl
  rw [hfun, testPower_indicator_one hA_meas]

private lemma sub_measureReal_le_mul_testPower_sum {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) {α ρ : ℝ} (hα : α ≤ testPower φ P) (hρ : 0 < ρ) :
    α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x} ≤
      ρ * testPower φ Q := by
  have hex := npTest_excess_power_le Q P ρ (left_mem_Icc.mpr zero_le_one) hφ
  have hnp_nn : 0 ≤ testPower (npTest Q P ρ 0) Q :=
    (isRandomizedTest_npTest Q P ρ (left_mem_Icc.mpr zero_le_one)).testPower_nonneg Q
  have hstep : α - testPower (npTest Q P ρ 0) P ≤ ρ * testPower φ Q := by
    nlinarith [mul_nonneg hρ.le hnp_nn]
  have hevent_ae :
      {x : X | ρ * (Q.rnDeriv (Q + P) x).toReal < (P.rnDeriv (Q + P) x).toReal} =ᵐ[P]
        {x : X | ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x} := by
    have hacQ : Q ≪ P + Q := by
      rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
    have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hq_lt : ∀ᵐ x ∂P, Q.rnDeriv (P + Q) x < ∞ :=
      hacP.ae_le (Q.rnDeriv_lt_top (P + Q))
    have hp_lt : ∀ᵐ x ∂P, P.rnDeriv (P + Q) x < ∞ :=
      hacP.ae_le (P.rnDeriv_lt_top (P + Q))
    have hiff : ∀ᵐ x ∂P,
        (ρ * (Q.rnDeriv (Q + P) x).toReal < (P.rnDeriv (Q + P) x).toReal) ↔
          (ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x) := by
      filter_upwards [hq_lt, hp_lt] with x hqx hpx
      rw [add_comm Q P]
      have hmul_lt : ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hqx
      rw [← ENNReal.toReal_lt_toReal hmul_lt.ne hpx.ne, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hρ.le]
    filter_upwards [hiff] with x hx
    exact hx
  have hmeas_eq :
      P.real {x | ρ * (Q.rnDeriv (Q + P) x).toReal < (P.rnDeriv (Q + P) x).toReal} =
        P.real {x | ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x} :=
    measureReal_congr hevent_ae
  rw [testPower_npTest_sub_zero_eq_measureReal Q P ρ, hmeas_eq] at hstep
  exact hstep

/-- **Neyman–Pearson Likelihood-Ratio Threshold Bound**: for any probability measures `P, Q`,
significance target `α ≤ 1`, and likelihood-ratio threshold `ρ > 0`,
`max 0 (α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x}) ≤
  ρ * minTypeIIError P Q α`. -/
theorem sub_measureReal_le_mul_minTypeIIError {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ρ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ) :
    max 0 (α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x}) ≤
      ρ * minTypeIIError P Q α := by
  refine max_le (mul_nonneg hρ.le (minTypeIIError_nonneg P Q α)) ?_
  rw [← div_le_iff₀' hρ, minTypeIIError_def]
  refine le_csInf ?_ ?_
  · refine ⟨1, fun _ ↦ 1, isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simpa [testPower_const] using hα
    · simp [testPower_const]
  · rintro t ⟨φ, hφ, hφ_pow, rfl⟩
    rw [div_le_iff₀' hρ]
    exact sub_measureReal_le_mul_testPower_sum P Q hφ hφ_pow hρ

private lemma sub_measureReal_le_mul_testPower_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hP : P ≪ μ) {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    {α ρ : ℝ} (hα : α ≤ testPower φ P) (hρ : 0 < ρ) :
    α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x} ≤ ρ * testPower φ Q := by
  let Qac : Measure X := μ.withDensity (Q.rnDeriv μ)
  have hQac_le : Qac ≤ Q := Measure.withDensity_rnDeriv_le Q μ
  have _ : IsFiniteMeasure Qac := isFiniteMeasure_of_le Q hQac_le
  have hQac_ac : Qac ≪ μ := withDensity_absolutelyContinuous μ (Q.rnDeriv μ)
  have hpow_le : testPower φ Qac ≤ testPower φ Q := by
    rw [testPower_def, testPower_def]
    exact integral_mono_measure hQac_le (ae_of_all _ hφ.nonneg) (hφ.integrable Q)
  have hbase := sub_measureReal_le_mul_testPower_sum P Qac hφ hα hρ
  have hchainP : P.rnDeriv (P + Qac) * (P + Qac).rnDeriv μ =ᵐ[μ] P.rnDeriv μ :=
    Measure.rnDeriv_mul_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Qac)
  have hchainQ : Qac.rnDeriv (P + Qac) * (P + Qac).rnDeriv μ =ᵐ[μ] Qac.rnDeriv μ :=
    Measure.rnDeriv_mul_rnDeriv
      (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P)
  have hQac_rn : Qac.rnDeriv μ =ᵐ[μ] Q.rnDeriv μ :=
    Measure.rnDeriv_withDensity μ (Measure.measurable_rnDeriv Q μ)
  have hR_lt : ∀ᵐ x ∂P, (P + Qac).rnDeriv μ x < ∞ := hP.ae_le ((P + Qac).rnDeriv_lt_top μ)
  have hP_pos : ∀ᵐ x ∂P, 0 < P.rnDeriv μ x := Measure.rnDeriv_pos hP
  have hPQ_lt : ∀ᵐ x ∂P, P.rnDeriv (P + Qac) x < ∞ :=
    (Measure.AbsolutelyContinuous.rfl.add_right Qac).ae_le (P.rnDeriv_lt_top (P + Qac))
  have hQQ_lt : ∀ᵐ x ∂P, Qac.rnDeriv (P + Qac) x < ∞ :=
    (Measure.AbsolutelyContinuous.rfl.add_right Qac).ae_le (Qac.rnDeriv_lt_top (P + Qac))
  have hevent_ae :
      {x : X | ENNReal.ofReal ρ * Qac.rnDeriv (P + Qac) x < P.rnDeriv (P + Qac) x} =ᵐ[P]
        {x : X | ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x} := by
    have hiff : ∀ᵐ x ∂P,
        (ENNReal.ofReal ρ * Qac.rnDeriv (P + Qac) x < P.rnDeriv (P + Qac) x) ↔
          (ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x) := by
      filter_upwards [hP.ae_le hchainP, hP.ae_le hchainQ, hP.ae_le hQac_rn,
        hR_lt, hP_pos, hPQ_lt, hQQ_lt] with x hxP hxQ hxQr hxRlt hxPpos hxPQlt hxQQlt
      have hxP' : P.rnDeriv (P + Qac) x * (P + Qac).rnDeriv μ x = P.rnDeriv μ x := hxP
      have hxQ' : Qac.rnDeriv (P + Qac) x * (P + Qac).rnDeriv μ x = Qac.rnDeriv μ x := hxQ
      have hxRpos : 0 < (P + Qac).rnDeriv μ x := by
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        rw [h0, mul_zero] at hxP'
        exact hxPpos.ne' hxP'.symm
      have hmul_lt1 : ENNReal.ofReal ρ * Qac.rnDeriv (P + Qac) x < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxQQlt
      have hmul_lt2 : ENNReal.ofReal ρ * Q.rnDeriv μ x < ∞ := by
        have hxQ_lt : Qac.rnDeriv μ x < ∞ := by
          rw [← hxQ']; exact ENNReal.mul_lt_top hxQQlt hxRlt
        rw [← hxQr]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxQ_lt
      have hxR_real_pos : 0 < ((P + Qac).rnDeriv μ x).toReal :=
        ENNReal.toReal_pos hxRpos.ne' hxRlt.ne
      rw [← ENNReal.toReal_lt_toReal hmul_lt1.ne hxPQlt.ne,
        ← ENNReal.toReal_lt_toReal hmul_lt2.ne (by
          rw [← hxP']; exact (ENNReal.mul_lt_top hxPQlt hxRlt).ne),
        ← mul_lt_mul_iff_left₀ hxR_real_pos, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
        mul_assoc (ENNReal.ofReal ρ), hxQ', hxP', hxQr]
    filter_upwards [hiff] with x hx
    exact hx
  rw [measureReal_congr hevent_ae] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow_le hρ.le)

/-- **Dominating-Measure Neyman–Pearson Threshold Bound**: when `P ≪ μ` (`[SigmaFinite μ]`) and
`P, Q` are probability measures, `α ≤ 1`, and `0 < ρ`,
`max 0 (α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x}) ≤
  ρ * minTypeIIError P Q α`. -/
theorem sub_measureReal_le_mul_minTypeIIError_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ≪ μ) {α ρ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ) :
    max 0 (α - P.real {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x}) ≤
      ρ * minTypeIIError P Q α := by
  refine max_le (mul_nonneg hρ.le (minTypeIIError_nonneg P Q α)) ?_
  rw [← div_le_iff₀' hρ, minTypeIIError_def]
  refine le_csInf ?_ ?_
  · refine ⟨1, fun _ ↦ 1, isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simpa [testPower_const] using hα
    · simp [testPower_const]
  · rintro t ⟨φ, hφ, hφ_pow, rfl⟩
    rw [div_le_iff₀' hρ]
    exact sub_measureReal_le_mul_testPower_rnDeriv hP hφ hφ_pow hρ

/-- Specialization of `sub_measureReal_le_mul_minTypeIIError_rnDeriv` when `P` is given by an
explicit measurable density `p` with respect to `μ`. -/
theorem sub_measureReal_le_mul_minTypeIIError_withDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p : X → ℝ} (hp_meas : Measurable p)
    (Q : Measure X) [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsProbabilityMeasure Q] {α ρ : ℝ} (hα : α ≤ 1) (hρ : 0 < ρ) :
    max 0 (α - (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))).real
      {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < ENNReal.ofReal (p x)}) ≤
      ρ * minTypeIIError (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) Q α := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hP_ac : P ≪ μ := withDensity_absolutelyContinuous μ _
  have hrn : P.rnDeriv μ =ᵐ[P] fun x ↦ ENNReal.ofReal (p x) :=
    hP_ac.ae_le (Measure.rnDeriv_withDensity μ hp_meas.ennreal_ofReal)
  have hbound := sub_measureReal_le_mul_minTypeIIError_rnDeriv P Q hP_ac hα hρ
  have hcongr : P.real {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < P.rnDeriv μ x} =
      P.real {x | ENNReal.ofReal ρ * Q.rnDeriv μ x < ENNReal.ofReal (p x)} := by
    refine measureReal_congr ?_
    filter_upwards [hrn] with x hx
    simp only [hx]
  rwa [hcongr] at hbound

end NeymanPearsonBounds

/-! ### Polyanskiy–Poor–Verdú Meta-Converse -/

section MetaConverse

private lemma measurable_dec_singleton_prod {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω] {M₀ : ℕ} (c : RandomCode α β Ω M₀) :
    Measurable (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real {p.1.1.2}) := by
  have heq : (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real {p.1.1.2}) =
      fun p ↦ ∑ m : Fin M₀, if m = p.1.1.2 then (c.dec (p.1.1.1, p.2)).real {m} else 0 := by
    ext p; simp
  rw [heq]
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun measurable_const
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
  · exact ((c.dec.measurable_coe (measurableSet_singleton m)).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).ennreal_toReal

private lemma testPower_dec_prod_aux {α β Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace Ω] {M₀ : ℕ} (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec]
    (hM : 0 < M₀) (q : Measure β) [IsProbabilityMeasure q] :
    testPower (fun p : ((Ω × Fin M₀) × α) × β ↦ (c.dec (p.1.1.1, p.2)).real {p.1.1.2})
        (c.inputJoint.prod q) =
      1 / (M₀ : ℝ) := by
  have _ : IsProbabilityMeasure (uniformFinMeasure M₀) := isProbabilityMeasure_uniformFinMeasure hM
  have _ : IsProbabilityMeasure c.inputJoint := c.isProbabilityMeasure_inputJoint hM
  have hφ_meas := measurable_dec_singleton_prod c
  have hint : Integrable (fun p : ((Ω × Fin M₀) × α) × β ↦
      (c.dec (p.1.1.1, p.2)).real {p.1.1.2}) (c.inputJoint.prod q) :=
    Integrable.of_mem_Icc 0 1 hφ_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  rw [testPower_def, integral_prod_symm _ hint]
  have hinner : ∀ y : β,
      ∫ e : (Ω × Fin M₀) × α, (c.dec (e.1.1, y)).real {e.1.2} ∂c.inputJoint =
        1 / (M₀ : ℝ) := fun y ↦ by
    have hmap : ∫ e : (Ω × Fin M₀) × α, (c.dec (e.1.1, y)).real {e.1.2} ∂c.inputJoint =
        ∫ z : Ω × Fin M₀, (c.dec (z.1, y)).real {z.2} ∂c.inputJoint.fst := by
      have hm : Measurable (fun z : Ω × Fin M₀ ↦ (c.dec (z.1, y)).real {z.2}) := by
        have : (fun z : Ω × Fin M₀ ↦ (c.dec (z.1, y)).real {z.2}) =
            fun z ↦ ∑ m : Fin M₀, if m = z.2 then (c.dec (z.1, y)).real {m} else 0 := by
          ext z; simp
        rw [this]
        refine Finset.measurable_sum _ fun m _ ↦ Measurable.ite ?_ ?_ measurable_const
        · exact measurableSet_eq_fun measurable_const measurable_snd
        · exact ((c.dec.measurable_coe (measurableSet_singleton m)).comp
            (measurable_fst.prodMk measurable_const)).ennreal_toReal
      rw [Measure.fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    rw [hmap, c.fst_inputJoint]
    have hint_prod : Integrable (fun z : Ω × Fin M₀ ↦ (c.dec (z.1, y)).real {z.2})
        (c.seedMeasure.prod (uniformFinMeasure M₀)) :=
      Integrable.of_mem_Icc 0 1 (by
        have : (fun z : Ω × Fin M₀ ↦ (c.dec (z.1, y)).real {z.2}) =
            fun z ↦ ∑ m : Fin M₀, if m = z.2 then (c.dec (z.1, y)).real {m} else 0 := by
          ext z; simp
        rw [this]
        exact (Finset.measurable_sum _ fun m _ ↦ Measurable.ite
          (measurableSet_eq_fun measurable_const measurable_snd)
          (((c.dec.measurable_coe (measurableSet_singleton m)).comp
            (measurable_fst.prodMk measurable_const)).ennreal_toReal)
          measurable_const).aemeasurable)
        (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    rw [integral_prod _ hint_prod]
    have hfin : ∀ ω : Ω,
        ∫ m : Fin M₀, (c.dec (ω, y)).real {m} ∂uniformFinMeasure M₀ = 1 / (M₀ : ℝ) := fun ω ↦ by
      rw [integral_uniformFinMeasure]
      have hsum1 : ∑ m : Fin M₀, (c.dec (ω, y)).real {m} = 1 := by
        have hdisj : ((Finset.univ : Finset (Fin M₀)) : Set (Fin M₀)).PairwiseDisjoint
            (fun m ↦ ({m} : Set (Fin M₀))) := fun a _ b _ hab ↦ disjoint_singleton.mpr hab
        rw [← measureReal_biUnion_finset hdisj (fun m _ ↦ measurableSet_singleton m)]
        have huniv : (⋃ m ∈ (Finset.univ : Finset (Fin M₀)), ({m} : Set (Fin M₀))) = Set.univ := by
          ext m; simp
        rw [huniv, probReal_univ]
      rw [hsum1, mul_one, one_div]
    simp_rw [hfin, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hinner, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Polyanskiy–Poor–Verdú Meta-Converse** (general auxiliary probability measure `q`): for any
random code `c : RandomCode α β Ω M₀` (`0 < M₀`), Markov channel `W` with product-measurable real
score `w : α → β → ℝ` whose positive part `w₊ = max w 0` is a `μ`-density of `W`, auxiliary
probability measure `q` on `β`, and threshold `0 < ρ`,
`max 0 (1 - c.avgErrorProb W -
  (c.inputDist ⊗ₘ W).real {p | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)}) ≤
  ρ / (M₀ : ℝ)`. -/
theorem RandomCode.one_sub_avgErrorProb_le {α β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] {M₀ : ℕ}
    (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec]
    (hM : 0 < M₀) {W : Kernel α β} [IsMarkovKernel W]
    {μ : Measure β} [SigmaFinite μ] {w : α → β → ℝ}
    (hw_meas : Measurable (Function.uncurry w))
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    (q : Measure β) [IsProbabilityMeasure q] {ρ : ℝ} (hρ : 0 < ρ) :
    max 0 (1 - c.avgErrorProb W -
      (c.inputDist ⊗ₘ W).real
        {p | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)}) ≤
      ρ / (M₀ : ℝ) := by
  have _ : IsProbabilityMeasure c.inputJoint := c.isProbabilityMeasure_inputJoint hM
  have _ : IsProbabilityMeasure (c.channelJoint W) := c.isProbabilityMeasure_channelJoint W hM
  let E := (Ω × Fin M₀) × α
  let P : Measure (E × β) := c.channelJoint W
  let qAc : Measure β := μ.withDensity (q.rnDeriv μ)
  let Qac : Measure (E × β) := c.inputJoint.prod qAc
  let Λ : Measure (E × β) := c.inputJoint.prod μ
  have _ : IsFiniteMeasure qAc := isFiniteMeasure_of_le q (Measure.withDensity_rnDeriv_le q μ)
  have _ : IsFiniteMeasure Qac := inferInstance
  have hP_eq : P = Λ.withDensity (fun p ↦ ENNReal.ofReal (w p.1.2 p.2)) := by
    ext s hs
    rw [show P = c.channelJoint W from rfl, RandomCode.channelJoint_def,
      Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
    have hinner : ∀ e : (Ω × Fin M₀) × α,
        (W e.2) (Prod.mk e ⁻¹' s) =
          ∫⁻ y : β, s.indicator (fun p : E × β ↦ ENNReal.ofReal (w p.1.2 p.2)) (e, y) ∂μ :=
      fun e ↦ by
        rw [hW e.2, withDensity_apply _ (measurable_prodMk_left hs),
          ← lintegral_indicator (measurable_prodMk_left hs)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : (e, y) ∈ s <;> simp [hy]
    simp_rw [Kernel.comap_apply, hinner]
    have hm_ind : Measurable (s.indicator (fun p : E × β ↦ ENNReal.ofReal (w p.1.2 p.2))) :=
      ((hw_meas.comp (f := fun p : E × β ↦ (p.1.2, p.2))
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal).indicator hs
    rw [← lintegral_prod _ hm_ind.aemeasurable]
  have hQac_eq : Qac = Λ.withDensity (fun p ↦ q.rnDeriv μ p.2) := by
    ext s hs
    rw [show Qac = c.inputJoint.prod qAc from rfl, Measure.prod_apply hs,
      withDensity_apply _ hs, ← lintegral_indicator hs]
    have hinner : ∀ e : E,
        qAc (Prod.mk e ⁻¹' s) =
          ∫⁻ y : β, s.indicator (fun p : E × β ↦ q.rnDeriv μ p.2) (e, y) ∂μ := fun e ↦ by
      rw [show qAc = μ.withDensity (q.rnDeriv μ) from rfl,
        withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_indicator (measurable_prodMk_left hs)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (e, y) ∈ s <;> simp [hy]
    simp_rw [hinner]
    have hm_ind : Measurable (s.indicator (fun p : E × β ↦ q.rnDeriv μ p.2)) :=
      ((Measure.measurable_rnDeriv q μ).comp measurable_snd).indicator hs
    rw [← lintegral_prod _ hm_ind.aemeasurable]
  have hP_ac : P ≪ Λ := by rw [hP_eq]; exact withDensity_absolutelyContinuous _ _
  let φ : E × β → ℝ := fun p ↦ (c.dec (p.1.1.1, p.2)).real {p.1.1.2}
  have hφ : IsRandomizedTest φ :=
    isRandomizedTest_iff.mpr
      ⟨measurable_dec_singleton_prod c, fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hφ_pow : 1 - c.avgErrorProb W ≤ testPower φ P := by
    rw [testPower_def]
    exact (c.one_sub_avgErrorProb_eq_integral W hM).le
  have hbound := sub_measureReal_le_mul_testPower_rnDeriv (Q := Qac) hP_ac hφ hφ_pow hρ
  have hQac_le : Qac ≤ c.inputJoint.prod q :=
    Measure.prod_mono le_rfl (Measure.withDensity_rnDeriv_le q μ)
  have htest_Q : testPower φ Qac ≤ 1 / (M₀ : ℝ) := by
    calc testPower φ Qac
        ≤ testPower φ (c.inputJoint.prod q) := by
          rw [testPower_def, testPower_def]
          exact integral_mono_measure hQac_le (ae_of_all _ hφ.nonneg)
            (hφ.integrable (c.inputJoint.prod q))
      _ = 1 / (M₀ : ℝ) := testPower_dec_prod_aux c hM q
  have hP_rn : P.rnDeriv Λ =ᵐ[P] fun p ↦ ENNReal.ofReal (w p.1.2 p.2) := by
    refine hP_ac.ae_le ?_
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity Λ
      (hw_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hQac_rn : Qac.rnDeriv Λ =ᵐ[P] fun p ↦ q.rnDeriv μ p.2 := by
    refine hP_ac.ae_le ?_
    rw [hQac_eq]
    exact Measure.rnDeriv_withDensity Λ ((Measure.measurable_rnDeriv q μ).comp measurable_snd)
  have hcongr_rn :
      P.real {p | ENNReal.ofReal ρ * Qac.rnDeriv Λ p < P.rnDeriv Λ p} =
        P.real {p : E × β | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1.2 p.2)} := by
    refine measureReal_congr ?_
    filter_upwards [hP_rn, hQac_rn] with p hp hq
    simp only [hp, hq]
  have hmap_ev :
      P.real {p : E × β | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1.2 p.2)} =
        (c.inputDist ⊗ₘ W).real
          {p : α × β | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)} := by
    have hm : Measurable (fun p : E × β ↦ (p.1.2, p.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hs : MeasurableSet
        {p : α × β | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)} :=
      measurableSet_lt
        (measurable_const.mul ((Measure.measurable_rnDeriv q μ).comp measurable_snd))
        (hw_meas.ennreal_ofReal)
    rw [← c.map_channelJoint_eq_compProd W, map_measureReal_apply hm hs]
    rfl
  rw [hcongr_rn, hmap_ev] at hbound
  refine max_le (div_nonneg hρ.le (Nat.cast_nonneg M₀)) ?_
  calc 1 - c.avgErrorProb W -
        (c.inputDist ⊗ₘ W).real
          {p | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)}
      ≤ ρ * testPower φ Qac := hbound
    _ ≤ ρ * (1 / (M₀ : ℝ)) := mul_le_mul_of_nonneg_left htest_Q hρ.le
    _ = ρ / (M₀ : ℝ) := by rw [mul_one_div]

/-- **Polyanskiy–Poor–Verdú Meta-Converse** with explicit positive `μ`-density `q_pdf` for the
auxiliary probability measure `q = μ.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))`:
`max 0 (1 - c.avgErrorProb W - (c.inputDist ⊗ₘ W).real {p | ρ < w p.1 p.2 / q_pdf p.2}) ≤
  ρ / (M₀ : ℝ)`. -/
theorem RandomCode.one_sub_avgErrorProb_le_of_withDensity {α β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] {M₀ : ℕ}
    (c : RandomCode α β Ω M₀)
    [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec]
    (hM : 0 < M₀) {W : Kernel α β} [IsMarkovKernel W]
    {μ : Measure β} [SigmaFinite μ] {w : α → β → ℝ}
    (hw_meas : Measurable (Function.uncurry w))
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    {q_pdf : β → ℝ} (hq_meas : Measurable q_pdf) (hq_pos : ∀ y, 0 < q_pdf y)
    [IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y)))]
    {ρ : ℝ} (hρ : 0 < ρ) :
    max 0 (1 - c.avgErrorProb W -
      (c.inputDist ⊗ₘ W).real {p | ρ < w p.1 p.2 / q_pdf p.2}) ≤ ρ / (M₀ : ℝ) := by
  let q : Measure β := μ.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))
  have hbound := c.one_sub_avgErrorProb_le hM hw_meas hW q hρ
  have hq_rn : q.rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (q_pdf y) :=
    Measure.rnDeriv_withDensity μ hq_meas.ennreal_ofReal
  have _ : SFinite c.inputDist := inferInstance
  have hPW_ae : ∀ᵐ p : α × β ∂(c.inputDist ⊗ₘ W),
      q.rnDeriv μ p.2 = ENNReal.ofReal (q_pdf p.2) := by
    rw [Measure.ae_compProd_iff]
    · refine ae_of_all c.inputDist fun x ↦ ?_
      rw [hW x]
      exact (withDensity_absolutelyContinuous _ _).ae_le hq_rn
    · exact (measurableSet_eq_fun (Measure.measurable_rnDeriv q μ) hq_meas.ennreal_ofReal).preimage
        measurable_snd
  have hcongr :
      (c.inputDist ⊗ₘ W).real
          {p | ENNReal.ofReal ρ * q.rnDeriv μ p.2 < ENNReal.ofReal (w p.1 p.2)} =
        (c.inputDist ⊗ₘ W).real {p | ρ < w p.1 p.2 / q_pdf p.2} := by
    refine measureReal_congr ?_
    filter_upwards [hPW_ae] with ⟨x, y⟩ hy
    change (ENNReal.ofReal ρ * q.rnDeriv μ y < ENNReal.ofReal (w x y)) ↔ (ρ < w x y / q_pdf y)
    rw [hy, ← ENNReal.ofReal_mul hρ.le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hρ.le (hq_pos y).le),
      lt_div_iff₀ (hq_pos y)]
  rwa [hcongr] at hbound

end MetaConverse

/-! ### Witnesses (under standard Lean axioms) on `Bool` -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/- Non-vacuity witness on `Bool` for `minTypeIIError` and `sub_measureReal_le_mul_minTypeIIError`,
computing `minTypeIIError (dirac false) uniformBoolMeasure (1/2) = 1/4` and verifying the threshold
inequality strictly. -/
example :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < minTypeIIError P Q (1 / 2) ∧ minTypeIIError P Q (1 / 2) < 1 ∧
      max 0 ((1 / 2 : ℝ) - P.real
        {x | ENNReal.ofReal 2 * Q.rnDeriv (P + Q) x < P.rnDeriv (P + Q) x}) ≤
        2 * minTypeIIError P Q (1 / 2) := by
  let P : Measure Bool := Measure.dirac false
  let Q : Measure Bool := uniformBoolMeasure
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_uniformBoolMeasure
  let φ0 : Bool → ℝ := fun b ↦ if b then 0 else 1 / 2
  have hφ0 : IsRandomizedTest φ0 :=
    isRandomizedTest_iff.mpr ⟨.of_discrete, fun b ↦ by cases b <;> norm_num [φ0]⟩
  have hφ0_Q : testPower φ0 Q = 1 / 4 := by
    have h1 : Integrable φ0 ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by norm_num)
    have h2 : Integrable φ0 ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by norm_num)
    rw [testPower_def, show Q = uniformBoolMeasure from rfl, uniformBoolMeasure,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num [φ0]
  have hlower : (1 / 4 : ℝ) ≤ minTypeIIError P Q (1 / 2) := by
    rw [minTypeIIError_def]
    refine le_csInf ⟨1 / 4, φ0, hφ0, by simp [P, φ0, testPower_def], hφ0_Q⟩ ?_
    rintro t ⟨φ, hφ, hpow, rfl⟩
    have hpow' : 1 / 2 ≤ φ false := by simpa [P, testPower_def] using hpow
    have h1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by norm_num)
    have h2 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by norm_num)
    have hq : testPower φ Q = (1 / 2 : ℝ) * φ false + (1 / 2 : ℝ) * φ true := by
      rw [testPower_def, show Q = uniformBoolMeasure from rfl, uniformBoolMeasure,
        integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      norm_num
    linarith [hφ.nonneg true]
  have hupper : minTypeIIError P Q (1 / 2) ≤ 1 / 4 := by
    have htest := minTypeIIError_le_testPower (P := P) (Q := Q) (α := 1 / 2) hφ0
      (by simp [P, φ0, testPower_def])
    linarith
  have hbound := sub_measureReal_le_mul_minTypeIIError P Q (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2)
  exact ⟨P, Q, inferInstance, isProbabilityMeasure_uniformBoolMeasure, by linarith, by linarith,
    hbound⟩

/-- Sharp witness under standard Lean axioms for the Polyanskiy–Poor–Verdú Meta-Converse on the
1-bit noiseless channel `Kernel.id : Kernel Bool Bool` with `M₀ = 4` messages: every code satisfies
`1 / 2 ≤ c.avgErrorProb Kernel.id`, and an explicit code attains `avgErrorProb = 1 / 2`. -/
theorem exists_metaConverse_bool_witness.{u} :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (c : RandomCode Bool Bool Ω 4)
        [IsProbabilityMeasure c.seedMeasure] [IsMarkovKernel c.enc] [IsMarkovKernel c.dec],
        (1 / 2 : ℝ) ≤ c.avgErrorProb Kernel.id) ∧
      ∃ (c : RandomCode Bool Bool Unit 4),
        IsProbabilityMeasure c.seedMeasure ∧ IsMarkovKernel c.enc ∧ IsMarkovKernel c.dec ∧
          c.avgErrorProb Kernel.id = 1 / 2 := by
  let w : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else 0
  have hw_meas : Measurable (Function.uncurry w) := by fun_prop
  have hW : ∀ x : Bool, Kernel.id x = (Measure.count : Measure Bool).withDensity
      (fun y ↦ ENNReal.ofReal (w x y)) := fun x ↦ by
    ext s _
    rw [Kernel.id_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete,
      lintegral_count, tsum_fintype, Fintype.sum_bool]
    cases x <;> by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;>
      simp [w, h0, h1]
  let q_pdf : Bool → ℝ := fun _ ↦ 1 / 2
  have _ : IsProbabilityMeasure
      ((Measure.count : Measure Bool).withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype]
    simp only [q_pdf, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨fun Ω _ c _ _ _ ↦ ?_, ?_⟩
  · have hmc := c.one_sub_avgErrorProb_le_of_withDensity (by norm_num : 0 < 4) hw_meas
      hW (q_pdf := q_pdf) measurable_const (fun _ ↦ by norm_num) (by norm_num : (0 : ℝ) < 2)
    have hbad : {p : Bool × Bool | (2 : ℝ) < w p.1 p.2 / q_pdf p.2} = ∅ := by
      ext ⟨x, y⟩
      cases x <;> cases y <;> norm_num [w, q_pdf]
    rw [hbad, measureReal_empty, sub_zero] at hmc
    have hle := (le_max_right 0 (1 - c.avgErrorProb Kernel.id)).trans hmc
    linarith
  · let encFun : Unit × Fin 4 → Bool := fun p ↦ decide (p.2.val % 2 = 1)
    let decFun : Unit × Bool → Fin 4 := fun p ↦ if p.2 then 1 else 0
    let c0 : RandomCode Bool Bool Unit 4 :=
      { seedMeasure := Measure.dirac ()
        enc := Kernel.deterministic encFun .of_discrete
        dec := Kernel.deterministic decFun .of_discrete }
    refine ⟨c0, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [RandomCode.avgErrorProb_def, RandomCode.channelJoint_def, RandomCode.inputJoint_def]
    have hm_pair : Measurable (fun e : (Unit × Fin 4) × Bool ↦ (e, e.2)) :=
      measurable_id.prodMk measurable_snd
    have h1 : (((Measure.dirac ()).prod (uniformFinMeasure 4) ⊗ₘ
          Kernel.deterministic encFun .of_discrete) ⊗ₘ
            (Kernel.id.comap Prod.snd measurable_snd)) =
        ((Measure.dirac ()).prod (uniformFinMeasure 4) ⊗ₘ
          Kernel.deterministic encFun .of_discrete).map
            (fun e ↦ (e, e.2)) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply hm_pair hs]
      have heq : ∀ e : (Unit × Fin 4) × Bool,
          (Kernel.id e.2) (Prod.mk e ⁻¹' s) =
            ((fun e ↦ (e, e.2)) ⁻¹' s).indicator 1 e := fun e ↦ by
        rw [Kernel.id_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
        by_cases he : (e, e.2) ∈ s <;> simp [he]
      simp_rw [Kernel.comap_apply, heq, lintegral_indicator_one (hm_pair hs)]
    have h2 : ((Measure.dirac ()).prod (uniformFinMeasure 4) ⊗ₘ
          Kernel.deterministic encFun .of_discrete) =
        ((Measure.dirac ()).prod (uniformFinMeasure 4)).map (fun z ↦ (z, encFun z)) :=
      Measure.compProd_deterministic (.of_discrete : Measurable encFun)
    rw [h1, h2,
      Measure.map_map hm_pair (.of_discrete : Measurable (fun z : Unit × Fin 4 ↦ (z, encFun z))),
      integral_map (Measurable.aemeasurable (.of_discrete))
        (Measurable.aestronglyMeasurable (.of_discrete)),
      integral_prod _ (Integrable.of_finite (μ := (Measure.dirac ()).prod (uniformFinMeasure 4))),
      integral_dirac, integral_uniformFinMeasure]
    have hsum : ∑ m : Fin 4,
        (Kernel.deterministic decFun .of_discrete ((), encFun ((), m))).real ({m}ᶜ) = 2 := by
      rw [Fin.sum_univ_four]
      simp only [Kernel.deterministic_apply, encFun, decFun, measureReal_def,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      norm_num
    change (4 : ℝ)⁻¹ * ∑ m : Fin 4,
        (Kernel.deterministic decFun .of_discrete ((), encFun ((), m))).real ({m}ᶜ) = 1 / 2
    rw [hsum]
    norm_num

end Witnesses

end InformationTheory
