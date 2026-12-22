module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Triangular-Array Stochastic Order Calculus and Asymptotic Rate Relations

Asymptotic order calculus in probability ($o_p$, $O_p$) and deterministic asymptotic rate
relations ($\ll$, $\gg$, $\asymp$) for sequences and triangular arrays of seminormed-space-valued
random variables, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.IsAsympNegligible`, `ProbabilityTheory.IsAsympDominant`,
  `ProbabilityTheory.IsAsympEquivRate`: rate relations $a_n \ll b_n$, $a_n \gg b_n$,
  and $a_n \asymp b_n$.
- `ProbabilityTheory.IsLittleOProbArray`, `ProbabilityTheory.IsBigOProbArray`,
  `ProbabilityTheory.IsLittleOInProb`, `ProbabilityTheory.IsBigOInProb`: $o_p(a_n)$ and
  $O_p(a_n)$ for triangular arrays and fixed-space sequences.
- `ProbabilityTheory.isLittleOInProb_one_iff_tendstoInMeasure`: equivalence of $o_p(1)$ with
  `MeasureTheory.TendstoInMeasure` to $0$.
- Calculus (`isBigOProbArray`, `add`, `neg`, `sub`, `const_smul`, `smul`, `mul`,
  `of_isAsympNegligible`, `of_isAsympEquivRate`) and moment criteria (`of_lintegral_le`,
  `of_integral_norm_le`, `of_integral_norm_tendsto_zero`, `of_integral_norm_sq_tendsto_zero`).
- `ProbabilityTheory.exists_isLittleOInProb_witness`,
  `ProbabilityTheory.exists_isBigOInProb_not_isLittleOInProb`: Rademacher witnesses.

## References

* Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis, *Simultaneous statistical inference
  for second order parameters of time series under weak conditions*, arXiv:2110.14067 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

universe u v w

/-! ### Deterministic asymptotic rate relations -/

section DeterministicRates

variable {a b c a₁ b₁ a₂ b₂ : ℕ → ℝ}

/-- `a` is asymptotically negligible relative to `b` ($a_n \ll b_n$). -/
def IsAsympNegligible (a b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n| ≤ ε * |b n|

theorem isAsympNegligible_def (a b : ℕ → ℝ) :
    IsAsympNegligible a b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |a n| ≤ ε * |b n| := Iff.rfl

/-- `a` asymptotically dominates `b` ($a_n \gg b_n$) if `b` is negligible relative to `a`. -/
def IsAsympDominant (a b : ℕ → ℝ) : Prop := IsAsympNegligible b a

theorem isAsympDominant_def (a b : ℕ → ℝ) : IsAsympDominant a b ↔ IsAsympNegligible b a := Iff.rfl

/-- `a` and `b` have equivalent asymptotic rates ($a_n \asymp b_n$). -/
def IsAsympEquivRate (a b : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c * |b n| ≤ |a n| ∧ |a n| ≤ C * |b n|

theorem isAsympEquivRate_def (a b : ℕ → ℝ) :
    IsAsympEquivRate a b ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, c * |b n| ≤ |a n| ∧ |a n| ≤ C * |b n| := Iff.rfl

/-- The zero sequence is asymptotically negligible relative to any sequence. -/
@[simp]
theorem isAsympNegligible_zero (b : ℕ → ℝ) : IsAsympNegligible 0 b := fun ε hε ↦
  Eventually.of_forall fun n ↦ by simp [mul_nonneg hε.le (abs_nonneg (b n))]

/-- When `b n ≠ 0` eventually, `IsAsympNegligible a b` is equivalent to `a n / b n → 0`. -/
theorem isAsympNegligible_iff_tendsto_div (hb : ∀ᶠ n in atTop, b n ≠ 0) :
    IsAsympNegligible a b ↔ Tendsto (fun n ↦ a n / b n) atTop (𝓝 0) := by
  rw [isAsympNegligible_def, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases eventually_atTop.mp ((h (ε / 2) (half_pos hε)).and hb) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hle, hbn⟩
    rw [Real.dist_eq, sub_zero, abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hbn)).mpr hle).trans_lt (half_lt_self hε)
  · rcases h ε hε with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N, hb] with n hn hbn
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_div] at hlt
    exact (div_le_iff₀ (abs_pos.mpr hbn)).mp hlt.le

/-- When `a n > 0` and `b n > 0` eventually, `IsAsympDominant a b` iff `a n / b n → +∞`. -/
theorem isAsympDominant_iff_tendsto_div_atTop
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n) :
    IsAsympDominant a b ↔ Tendsto (fun n ↦ a n / b n) atTop atTop := by
  rw [isAsympDominant_def, isAsympNegligible_def, tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h ε hε ↦ ?_⟩
  · set K : ℝ := max M 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [h K⁻¹ (inv_pos.mpr hK), ha, hb] with n hle han hbn
    rw [abs_of_pos hbn, abs_of_pos han] at hle
    exact (le_max_left M 1).trans ((le_div_iff₀ hbn).mpr (by
      have := mul_le_mul_of_nonneg_left hle hK.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at this))
  · filter_upwards [h ε⁻¹, ha, hb] with n hle han hbn
    rw [abs_of_pos hbn, abs_of_pos han]
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hbn).mp hle) hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this

/-- Reflexivity of asymptotic rate equivalence. -/
@[simp]
theorem isAsympEquivRate_refl (a : ℕ → ℝ) : IsAsympEquivRate a a :=
  ⟨1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall fun _ ↦ by simp⟩

/-- Symmetry of asymptotic rate equivalence. -/
theorem IsAsympEquivRate.symm (h : IsAsympEquivRate a b) : IsAsympEquivRate b a := by
  rcases h with ⟨c, C, hc, hC, hEv⟩
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, hEv.mono fun _ ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hC.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-- Transitivity of asymptotic rate equivalence. -/
theorem IsAsympEquivRate.trans (hab : IsAsympEquivRate a b) (hbc : IsAsympEquivRate b c) :
    IsAsympEquivRate a c := by
  rcases hab with ⟨c₁, C₁, hc₁, hC₁, hEv₁⟩; rcases hbc with ⟨c₂, C₂, hc₂, hC₂, hEv₂⟩
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hEv₁, hEv₂] with _ ⟨h1, h2⟩ ⟨h3, h4⟩
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h3 hc₁.le).trans h1,
    h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hC₁.le)⟩

/-- Transitivity of asymptotic negligibility. -/
theorem IsAsympNegligible.trans (hab : IsAsympNegligible a b) (hbc : IsAsympNegligible b c) :
    IsAsympNegligible a c := fun ε hε ↦ by
  filter_upwards [hab ε hε, hbc 1 zero_lt_one] with _ h1 h2
  rw [one_mul] at h2; exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)

/-- Product closure of asymptotic negligibility. -/
theorem IsAsympNegligible.mul (h₁ : IsAsympNegligible a₁ b₁) (h₂ : IsAsympNegligible a₂ b₂) :
    IsAsympNegligible (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) := fun ε hε ↦ by
  filter_upwards [h₁ ε hε, h₂ 1 zero_lt_one] with n hn₁ hn₂
  rw [abs_mul, abs_mul]
  exact (mul_le_mul hn₁ hn₂ (abs_nonneg _) (mul_nonneg hε.le (abs_nonneg _))).trans_eq (by ring)

/-- Product closure of asymptotic rate equivalence. -/
theorem IsAsympEquivRate.mul (h₁ : IsAsympEquivRate a₁ b₁) (h₂ : IsAsympEquivRate a₂ b₂) :
    IsAsympEquivRate (fun n ↦ a₁ n * a₂ n) (fun n ↦ b₁ n * b₂ n) := by
  rcases h₁ with ⟨c₁, C₁, hc₁, hC₁, hEv₁⟩; rcases h₂ with ⟨c₂, C₂, hc₂, hC₂, hEv₂⟩
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hEv₁, hEv₂] with n ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩
  rw [abs_mul, abs_mul]
  exact ⟨(by ring : c₁ * c₂ * (|b₁ n| * |b₂ n|) = (c₁ * |b₁ n|) * (c₂ * |b₂ n|)) ▸
      mul_le_mul hl₁ hl₂ (mul_nonneg hc₂.le (abs_nonneg _)) (abs_nonneg _),
    (mul_le_mul hu₁ hu₂ (abs_nonneg _) (mul_nonneg hC₁.le (abs_nonneg _))).trans_eq (by ring)⟩

/-- Positive-power closure of asymptotic negligibility. -/
theorem IsAsympNegligible.pow {k : ℕ} (hk : 0 < k) (h : IsAsympNegligible a b) :
    IsAsympNegligible (fun n ↦ a n ^ k) (fun n ↦ b n ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; clear hk
  induction m with
  | zero => simpa using h
  | succ _ ih => simpa [pow_succ] using ih.mul h

/-- Power closure of asymptotic rate equivalence. -/
theorem IsAsympEquivRate.pow (k : ℕ) (h : IsAsympEquivRate a b) :
    IsAsympEquivRate (fun n ↦ a n ^ k) (fun n ↦ b n ^ k) := by
  induction k with
  | zero => simp
  | succ _ ih => simpa [pow_succ] using ih.mul h

end DeterministicRates

/-! ### Stochastic order $o_p$ and $O_p$ -/

section Definitions

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
variable {Ω₀ : Type u} [MeasurableSpace Ω₀] {E : Type v} [SeminormedAddCommGroup E]

/-- A triangular array `X` over `(Ω n, μ n)` is $o_p(a_n)$:
for all `ε > 0`, `μ n {ω | ε * |a n| < ‖X n ω‖} → 0`. -/
def IsLittleOProbArray (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {ω | ε * |a n| < ‖X n ω‖}) atTop (𝓝 0)

theorem isLittleOProbArray_def (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) (a : ℕ → ℝ) :
    IsLittleOProbArray μ X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {ω | ε * |a n| < ‖X n ω‖}) atTop (𝓝 0) := Iff.rfl

/-- A triangular array `X` over `(Ω n, μ n)` is $O_p(a_n)$:
for all `ε > 0`, there is `M > 0` with eventually `μ n {ω | M * |a n| < ‖X n ω‖} ≤ ofReal ε`. -/
def IsBigOProbArray (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ n {ω | M * |a n| < ‖X n ω‖} ≤ ENNReal.ofReal ε

theorem isBigOProbArray_def (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) (a : ℕ → ℝ) :
    IsBigOProbArray μ X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ n {ω | M * |a n| < ‖X n ω‖} ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- A sequence `X` on a fixed measure space `(Ω₀, μ)` is $o_p(a_n)$. -/
def IsLittleOInProb (μ : Measure Ω₀) (X : ℕ → Ω₀ → E) (a : ℕ → ℝ) : Prop :=
  IsLittleOProbArray (fun _ ↦ μ) X a

theorem isLittleOInProb_def (μ : Measure Ω₀) (X : ℕ → Ω₀ → E) (a : ℕ → ℝ) :
    IsLittleOInProb μ X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {ω | ε * |a n| < ‖X n ω‖}) atTop (𝓝 0) := Iff.rfl

/-- A sequence `X` on a fixed measure space `(Ω₀, μ)` is $O_p(a_n)$. -/
def IsBigOInProb (μ : Measure Ω₀) (X : ℕ → Ω₀ → E) (a : ℕ → ℝ) : Prop :=
  IsBigOProbArray (fun _ ↦ μ) X a

theorem isBigOInProb_def (μ : Measure Ω₀) (X : ℕ → Ω₀ → E) (a : ℕ → ℝ) :
    IsBigOInProb μ X a ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | M * |a n| < ‖X n ω‖} ≤ ENNReal.ofReal ε := Iff.rfl

/-- On a fixed measure space, `IsLittleOInProb μ X (fun _ ↦ 1)` is equivalent to
`MeasureTheory.TendstoInMeasure μ X atTop 0`. -/
theorem isLittleOInProb_one_iff_tendstoInMeasure (μ : Measure Ω₀) (X : ℕ → Ω₀ → E) :
    IsLittleOInProb μ X (fun _ ↦ 1) ↔ TendstoInMeasure μ X atTop 0 := by
  rw [isLittleOInProb_def, tendstoInMeasure_iff_norm]
  refine ⟨fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_),
    fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)⟩
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, abs_one, mul_one] at hω ⊢
    exact lt_of_lt_of_le (half_lt_self hε) hω
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, abs_one, mul_one] at hω ⊢
    exact le_of_lt hω

end Definitions

private lemma ofReal_half_add_half {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

private lemma tendsto_ennreal_zero_of_forall_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal δ) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  rcases eventually_atTop.mp (h r hr0) with ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ (hN n hn).trans hrε⟩

private lemma eventually_le_ofReal_of_tendsto_zero {f : ℕ → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal δ :=
  (h.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).mono fun _ ↦ le_of_lt

/-! ### Core calculus for triangular arrays -/

section ArrayCalculus

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {E : Type v} [SeminormedAddCommGroup E]
variable {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → E} {a b : ℕ → ℝ}

/-- Every $o_p(a_n)$ array is $O_p(a_n)$. -/
theorem IsLittleOProbArray.isBigOProbArray (h : IsLittleOProbArray μ X a) :
    IsBigOProbArray μ X a := fun _ hε ↦
  ⟨1, zero_lt_one, eventually_le_ofReal_of_tendsto_zero (h 1 zero_lt_one) hε⟩

/-- The identically zero array is $o_p(a_n)$ for every rate sequence `a`. -/
@[simp]
theorem isLittleOProbArray_zero (μ : ∀ n, Measure (Ω n)) (a : ℕ → ℝ) :
    IsLittleOProbArray μ (0 : ∀ n, Ω n → E) a := fun ε hε ↦ by
  have hEmpty : ∀ n, {ω : Ω n | ε * |a n| < ‖(0 : ∀ n, Ω n → E) n ω‖} = ∅ := fun n ↦ by
    ext ω; simp [not_lt.mpr (mul_nonneg hε.le (abs_nonneg (a n)))]
  simp only [hEmpty, measure_empty, tendsto_const_nhds]

/-- The identically zero array is $O_p(a_n)$ for every rate sequence `a`. -/
@[simp]
theorem isBigOProbArray_zero (μ : ∀ n, Measure (Ω n)) (a : ℕ → ℝ) :
    IsBigOProbArray μ (0 : ∀ n, Ω n → E) a :=
  (isLittleOProbArray_zero (E := E) μ a).isBigOProbArray

/-- Comparison principle for $o_p$: almost-everywhere norm domination preserves $o_p(a_n)$. -/
theorem IsLittleOProbArray.of_ae_norm_le (hY : IsLittleOProbArray μ Y a)
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ‖X n ω‖ ≤ ‖Y n ω‖) : IsLittleOProbArray μ X a :=
  fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ ↦ zero_le)
    (hle.mono fun _ hn ↦ measure_mono_ae (hn.mono fun _ hω hlt ↦ lt_of_lt_of_le hlt hω))

/-- Pointwise comparison principle for $o_p$. -/
theorem IsLittleOProbArray.of_norm_le (hY : IsLittleOProbArray μ Y a)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : IsLittleOProbArray μ X a :=
  hY.of_ae_norm_le (hle.mono fun _ hn ↦ Eventually.of_forall hn)

/-- Comparison principle for $O_p$: almost-everywhere norm domination preserves $O_p(a_n)$. -/
theorem IsBigOProbArray.of_ae_norm_le (hY : IsBigOProbArray μ Y a)
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ‖X n ω‖ ≤ ‖Y n ω‖) : IsBigOProbArray μ X a := fun ε hε ↦ by
  rcases hY ε hε with ⟨M, hM, hEv⟩
  refine ⟨M, hM, ?_⟩
  filter_upwards [hEv, hle] with _ hn hle_n
  exact le_trans (measure_mono_ae (hle_n.mono fun _ hω hlt ↦ lt_of_lt_of_le hlt hω)) hn

/-- Pointwise comparison principle for $O_p$. -/
theorem IsBigOProbArray.of_norm_le (hY : IsBigOProbArray μ Y a)
    (hle : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : IsBigOProbArray μ X a :=
  hY.of_ae_norm_le (hle.mono fun _ hn ↦ Eventually.of_forall hn)

/-- Negation preserves $o_p(a_n)$. -/
theorem IsLittleOProbArray.neg (hX : IsLittleOProbArray μ X a) :
    IsLittleOProbArray μ (fun n ω ↦ -X n ω) a :=
  hX.of_norm_le (Eventually.of_forall fun _ _ ↦ by simp)

/-- Negation preserves $O_p(a_n)$. -/
theorem IsBigOProbArray.neg (hX : IsBigOProbArray μ X a) :
    IsBigOProbArray μ (fun n ω ↦ -X n ω) a :=
  hX.of_norm_le (Eventually.of_forall fun _ _ ↦ by simp)

/-- Sum of two $o_p(a_n)$ arrays is $o_p(a_n)$. -/
theorem IsLittleOProbArray.add (hX : IsLittleOProbArray μ X a) (hY : IsLittleOProbArray μ Y a) :
    IsLittleOProbArray μ (fun n ω ↦ X n ω + Y n ω) a := fun ε hε ↦ by
  have hSum := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ ↦ zero_le) (fun n ↦ le_trans (measure_mono fun ω hω ↦ ?_) (measure_union_le _ _))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra h; push Not at h; exact not_lt.mpr (by linarith [norm_add_le (X n ω) (Y n ω)]) hω

/-- Difference of two $o_p(a_n)$ arrays is $o_p(a_n)$. -/
theorem IsLittleOProbArray.sub (hX : IsLittleOProbArray μ X a) (hY : IsLittleOProbArray μ Y a) :
    IsLittleOProbArray μ (fun n ω ↦ X n ω - Y n ω) a := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Sum of two $O_p(a_n)$ arrays is $O_p(a_n)$. -/
theorem IsBigOProbArray.add (hX : IsBigOProbArray μ X a) (hY : IsBigOProbArray μ Y a) :
    IsBigOProbArray μ (fun n ω ↦ X n ω + Y n ω) a := fun ε hε ↦ by
  rcases hX (ε / 2) (half_pos hε) with ⟨M₁, hM₁, hEv₁⟩
  rcases hY (ε / 2) (half_pos hε) with ⟨M₂, hM₂, hEv₂⟩
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, ?_⟩
  filter_upwards [hEv₁, hEv₂] with n hn₁ hn₂
  refine ((measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)).trans
    ((add_le_add hn₁ hn₂).trans_eq (ofReal_half_add_half hε))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra h; push Not at h; exact not_lt.mpr (by linarith [norm_add_le (X n ω) (Y n ω)]) hω

/-- Difference of two $O_p(a_n)$ arrays is $O_p(a_n)$. -/
theorem IsBigOProbArray.sub (hX : IsBigOProbArray μ X a) (hY : IsBigOProbArray μ Y a) :
    IsBigOProbArray μ (fun n ω ↦ X n ω - Y n ω) a := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication preserves $o_p(a_n)$. -/
theorem IsLittleOProbArray.const_smul {𝕜 : Type w} [SeminormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hX : IsLittleOProbArray μ X a) :
    IsLittleOProbArray μ (fun n ω ↦ c • X n ω) a := fun ε hε ↦ by
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hc
  · have hEmpty : ∀ n, {ω : Ω n | ε * |a n| < ‖c • X n ω‖} = ∅ := fun n ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (norm_smul_le c (X n ω)).trans (by rw [← hc0, zero_mul]; positivity)
    simp only [hEmpty, measure_empty, tendsto_const_nhds]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hX (ε / ‖c‖) (div_pos hε hc)) (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm ‖X n ω‖ ‖c‖]
    exact lt_of_lt_of_le hω (norm_smul_le c (X n ω))

/-- Constant scalar multiplication preserves $O_p(a_n)$. -/
theorem IsBigOProbArray.const_smul {𝕜 : Type w} [SeminormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hX : IsBigOProbArray μ X a) :
    IsBigOProbArray μ (fun n ω ↦ c • X n ω) a := fun ε hε ↦ by
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hc
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    have hEmpty : {ω : Ω n | 1 * |a n| < ‖c • X n ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, one_mul]
      exact (norm_smul_le c (X n ω)).trans (by rw [← hc0, zero_mul]; exact abs_nonneg _)
    simp only [hEmpty, measure_empty, zero_le]
  · rcases hX ε hε with ⟨M, hM, hEv⟩
    refine ⟨‖c‖ * M, mul_pos hc hM, hEv.mono fun n hn ↦ le_trans (measure_mono fun ω hω ↦ ?_) hn⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_mul_lt_mul_left
      (by rw [← mul_assoc]; exact lt_of_lt_of_le hω (norm_smul_le c (X n ω))) hc.le

/-- If `X` is $O_p(a_n)$ and $a_n \ll b_n$, then `X` is $o_p(b_n)$. -/
theorem IsBigOProbArray.of_isAsympNegligible (hX : IsBigOProbArray μ X a)
    (hab : IsAsympNegligible a b) : IsLittleOProbArray μ X b := fun ε hε ↦
  tendsto_ennreal_zero_of_forall_ofReal fun δ hδ ↦ by
    rcases hX δ hδ with ⟨M, hM, hEv⟩
    filter_upwards [hEv, hab (ε / M) (div_pos hε hM)] with _ hn hrate
    refine le_trans (measure_mono fun ω hω ↦ ?_) hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hle := mul_le_mul_of_nonneg_left hrate hM.le
    rw [← mul_assoc, mul_div_cancel₀ _ hM.ne'] at hle; exact hle.trans_lt hω

/-- Rate equivalence $a_n \asymp b_n$ preserves $o_p$. -/
theorem IsLittleOProbArray.of_isAsympEquivRate (hX : IsLittleOProbArray μ X a)
    (hab : IsAsympEquivRate a b) : IsLittleOProbArray μ X b := fun ε hε ↦ by
  rcases hab with ⟨_, C, _, hC, hEv⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hX (ε / C) (div_pos hε hC)) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hEv] with n ⟨_, hu⟩
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hle : (ε / C) * |a n| ≤ ε * |b n| := by
    calc (ε / C) * |a n| ≤ (ε / C) * (C * |b n|) :=
          mul_le_mul_of_nonneg_left hu (div_nonneg hε.le hC.le)
      _ = ε * |b n| := by field_simp [hC.ne']
  exact hle.trans_lt hω

/-- Rate equivalence $a_n \asymp b_n$ preserves $O_p$. -/
theorem IsBigOProbArray.of_isAsympEquivRate (hX : IsBigOProbArray μ X a)
    (hab : IsAsympEquivRate a b) : IsBigOProbArray μ X b := fun ε hε ↦ by
  rcases hab with ⟨_, C, _, hC, hEv⟩
  rcases hX ε hε with ⟨M, hM, hEvX⟩
  refine ⟨M * C, mul_pos hM hC, ?_⟩
  filter_upwards [hEv, hEvX] with n ⟨_, hu⟩ hn
  refine (measure_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hle : M * |a n| ≤ M * C * |b n| := by
    calc M * |a n| ≤ M * (C * |b n|) := mul_le_mul_of_nonneg_left hu hM.le
      _ = M * C * |b n| := (mul_assoc _ _ _).symm
  exact hle.trans_lt hω

private lemma isLittleOProbArray_of_mul_norm_le {F G : Type*}
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {X : ∀ n, Ω n → F} {Y : ∀ n, Ω n → G} {Z : ∀ n, Ω n → E}
    (hX : IsLittleOProbArray μ X a) (hY : IsBigOProbArray μ Y b)
    (hZ : ∀ n ω, ‖Z n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖) :
    IsLittleOProbArray μ Z (fun n ↦ a n * b n) := fun ε hε ↦
  tendsto_ennreal_zero_of_forall_ofReal fun δ hδ ↦ by
    rcases hY (δ / 2) (half_pos hδ) with ⟨M, hM, hEvY⟩
    have hEvX := eventually_le_ofReal_of_tendsto_zero (hX (ε / M) (div_pos hε hM)) (half_pos hδ)
    filter_upwards [hEvX, hEvY] with n hnX hnY
    refine ((measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)).trans
      ((add_le_add hnX hnY).trans_eq (ofReal_half_add_half hδ))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra h; push Not at h
    exact not_lt.mpr (((hZ n ω).trans (mul_le_mul h.1 h.2 (norm_nonneg _)
      (mul_nonneg (div_nonneg hε.le hM.le) (abs_nonneg _)))).trans_eq
      (by rw [abs_mul]; field_simp [hM.ne'])) hω

private lemma isBigOProbArray_of_mul_norm_le {F G : Type*}
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {X : ∀ n, Ω n → F} {Y : ∀ n, Ω n → G} {Z : ∀ n, Ω n → E}
    (hX : IsBigOProbArray μ X a) (hY : IsBigOProbArray μ Y b)
    (hZ : ∀ n ω, ‖Z n ω‖ ≤ ‖X n ω‖ * ‖Y n ω‖) :
    IsBigOProbArray μ Z (fun n ↦ a n * b n) := fun ε hε ↦ by
  rcases hX (ε / 2) (half_pos hε) with ⟨M₁, hM₁, hEvX⟩
  rcases hY (ε / 2) (half_pos hε) with ⟨M₂, hM₂, hEvY⟩
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, ?_⟩
  filter_upwards [hEvX, hEvY] with n hnX hnY
  refine ((measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)).trans
    ((add_le_add hnX hnY).trans_eq (ofReal_half_add_half hε))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra h; push Not at h
  exact not_lt.mpr (((hZ n ω).trans (mul_le_mul h.1 h.2 (norm_nonneg _)
    (mul_nonneg hM₁.le (abs_nonneg _)))).trans_eq (by rw [abs_mul]; ring)) hω

/-- Scalar product of $o_p(a_n)$ with $O_p(b_n)$ is $o_p(a_n b_n)$. -/
theorem IsLittleOProbArray.smul_isBigOProbArray {𝕜 : Type w} [SeminormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {C : ∀ n, Ω n → 𝕜}
    (hC : IsLittleOProbArray μ C a) (hX : IsBigOProbArray μ X b) :
    IsLittleOProbArray μ (fun n ω ↦ C n ω • X n ω) (fun n ↦ a n * b n) :=
  isLittleOProbArray_of_mul_norm_le hC hX (fun n ω ↦ norm_smul_le (C n ω) (X n ω))

/-- Scalar product of $O_p(a_n)$ with $o_p(b_n)$ is $o_p(a_n b_n)$. -/
theorem IsBigOProbArray.smul_isLittleOProbArray {𝕜 : Type w} [SeminormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {C : ∀ n, Ω n → 𝕜}
    (hC : IsBigOProbArray μ C a) (hX : IsLittleOProbArray μ X b) :
    IsLittleOProbArray μ (fun n ω ↦ C n ω • X n ω) (fun n ↦ a n * b n) := by
  have hmul : (fun n ↦ a n * b n) = (fun n ↦ b n * a n) := funext fun n ↦ mul_comm (a n) (b n)
  rw [hmul]
  exact isLittleOProbArray_of_mul_norm_le hX hC
    (fun n ω ↦ (norm_smul_le (C n ω) (X n ω)).trans_eq (mul_comm ‖C n ω‖ ‖X n ω‖))

/-- Scalar product of $O_p(a_n)$ with $O_p(b_n)$ is $O_p(a_n b_n)$. -/
theorem IsBigOProbArray.smul {𝕜 : Type w} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {C : ∀ n, Ω n → 𝕜} (hC : IsBigOProbArray μ C a) (hX : IsBigOProbArray μ X b) :
    IsBigOProbArray μ (fun n ω ↦ C n ω • X n ω) (fun n ↦ a n * b n) :=
  isBigOProbArray_of_mul_norm_le hC hX (fun n ω ↦ norm_smul_le (C n ω) (X n ω))

/-- Product of $o_p(a_n)$ with $O_p(b_n)$ in a seminormed ring is $o_p(a_n b_n)$. -/
theorem IsLittleOProbArray.mul_isBigOProbArray {R : Type v} [SeminormedRing R]
    {X Y : ∀ n, Ω n → R} (hX : IsLittleOProbArray μ X a) (hY : IsBigOProbArray μ Y b) :
    IsLittleOProbArray μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ a n * b n) :=
  isLittleOProbArray_of_mul_norm_le hX hY (fun n ω ↦ norm_mul_le (X n ω) (Y n ω))

/-- Product of $O_p(a_n)$ with $o_p(b_n)$ in a seminormed ring is $o_p(a_n b_n)$. -/
theorem IsBigOProbArray.mul_isLittleOProbArray {R : Type v} [SeminormedRing R]
    {X Y : ∀ n, Ω n → R} (hX : IsBigOProbArray μ X a) (hY : IsLittleOProbArray μ Y b) :
    IsLittleOProbArray μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ a n * b n) := by
  have hmul : (fun n ↦ a n * b n) = (fun n ↦ b n * a n) := funext fun n ↦ mul_comm (a n) (b n)
  rw [hmul]
  exact isLittleOProbArray_of_mul_norm_le hY hX
    (fun n ω ↦ (norm_mul_le (X n ω) (Y n ω)).trans_eq (mul_comm ‖X n ω‖ ‖Y n ω‖))

/-- Product of two $O_p$ arrays in a seminormed ring is $O_p(a_n b_n)$. -/
theorem IsBigOProbArray.mul {R : Type v} [SeminormedRing R]
    {X Y : ∀ n, Ω n → R} (hX : IsBigOProbArray μ X a) (hY : IsBigOProbArray μ Y b) :
    IsBigOProbArray μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ a n * b n) :=
  isBigOProbArray_of_mul_norm_le hX hY (fun n ω ↦ norm_mul_le (X n ω) (Y n ω))

/-! ### Moment and Markov criteria -/

private lemma measure_norm_gt_le_of_lintegral_le {α : Type u} [MeasurableSpace α]
    {ν : Measure α} {f : α → E} (hf : AEMeasurable (fun ω ↦ ‖f ω‖ₑ) ν)
    {t C : ℝ} (ht : 0 ≤ t) (hb : ∫⁻ ω, ‖f ω‖ₑ ∂ν ≤ ENNReal.ofReal (C * t))
    {M : ℝ} (hM : 0 < M) : ν {ω | M * t < ‖f ω‖} ≤ ENNReal.ofReal (C / M) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb ⊢
    rw [measure_mono_null (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.mpr hω).ne')
      (ae_iff.mp ((lintegral_eq_zero_iff' hf).mp hb))]
    exact zero_le
  · have hMt : 0 < M * t := mul_pos hM ht_pos
    have hsub : {ω | M * t < ‖f ω‖} ⊆ {ω | ENNReal.ofReal (M * t) ≤ ‖f ω‖ₑ} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hω.le
    calc
      ν {ω | M * t < ‖f ω‖} ≤ ν {ω | ENNReal.ofReal (M * t) ≤ ‖f ω‖ₑ} := measure_mono hsub
      _ ≤ (∫⁻ ω, ‖f ω‖ₑ ∂ν) / ENNReal.ofReal (M * t) :=
        meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.mpr hMt).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * t) / ENNReal.ofReal (M * t) := ENNReal.div_le_div_right hb _
      _ = ENNReal.ofReal ((C * t) / (M * t)) := (ENNReal.ofReal_div_of_pos hMt).symm
      _ = ENNReal.ofReal (C / M) := by rw [mul_div_mul_right C M ht_pos.ne']

private lemma lintegral_enorm_of_integrable {α : Type u} [MeasurableSpace α]
    {ν : Measure α} {f : α → E} (hf : Integrable (fun ω ↦ ‖f ω‖) ν) :
    AEMeasurable (fun ω ↦ ‖f ω‖ₑ) ν ∧ ∫⁻ ω, ‖f ω‖ₑ ∂ν = ENNReal.ofReal (∫ ω, ‖f ω‖ ∂ν) := by
  have hEq : (fun ω ↦ ‖f ω‖ₑ) = (fun ω ↦ ENNReal.ofReal ‖f ω‖) :=
    funext fun _ ↦ (ofReal_norm _).symm
  rw [hEq]
  exact ⟨hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
    (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm⟩

/-- Markov's inequality for Lebesgue integrals. -/
theorem IsBigOProbArray.of_lintegral_le {C : ℝ}
    (hmeas : ∀ᶠ n in atTop, AEMeasurable (fun ω ↦ ‖X n ω‖ₑ) (μ n))
    (hb : ∀ᶠ n in atTop, ∫⁻ ω, ‖X n ω‖ₑ ∂(μ n) ≤ ENNReal.ofReal (C * |a n|)) :
    IsBigOProbArray μ X a := fun ε hε ↦ by
  set K : ℝ := max C 0
  have hK1 : 0 < K + 1 := by linarith [le_max_right C 0]
  refine ⟨(K + 1) / ε, div_pos hK1 hε, ?_⟩
  filter_upwards [hmeas, hb] with n hmn hbn
  have hbn' := hbn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _)))
  refine (measure_norm_gt_le_of_lintegral_le hmn (abs_nonneg (a n)) hbn'
    (div_pos hK1 hε)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_div_eq_mul_div, div_le_iff₀ hK1]; nlinarith [le_max_right C 0]

/-- Markov's inequality for Bochner integrals. -/
theorem IsBigOProbArray.of_integral_norm_le {C : ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖) (μ n))
    (hb : ∀ᶠ n in atTop, ∫ ω, ‖X n ω‖ ∂(μ n) ≤ C * |a n|) : IsBigOProbArray μ X a := by
  refine IsBigOProbArray.of_lintegral_le (C := C)
    (hint.mono fun _ hn ↦ (lintegral_enorm_of_integrable hn).1) ?_
  filter_upwards [hint, hb] with _ hn hbn
  rw [(lintegral_enorm_of_integrable hn).2]; exact ENNReal.ofReal_le_ofReal hbn

/-- $L^1$ negligibility implies $o_p$: `∫ ω, ‖X n ω‖ ∂(μ n) ≪ a n` implies `X` is $o_p(a_n)$. -/
theorem IsLittleOProbArray.of_integral_norm_isAsympNegligible
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖) (μ n))
    (h : IsAsympNegligible (fun n ↦ ∫ ω, ‖X n ω‖ ∂(μ n)) a) : IsLittleOProbArray μ X a :=
  fun ε hε ↦ tendsto_ennreal_zero_of_forall_ofReal fun δ hδ ↦ by
    filter_upwards [hint, h (ε * δ) (mul_pos hε hδ)] with n hn hrate
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hrate
    rcases lintegral_enorm_of_integrable hn with ⟨hm, hEq⟩
    have hb := measure_norm_gt_le_of_lintegral_le hm (abs_nonneg (a n))
      (hEq.symm ▸ ENNReal.ofReal_le_ofReal hrate) hε
    rwa [mul_div_cancel_left₀ δ hε.ne'] at hb

/-- $L^1$ convergence to zero at rate `a` implies $o_p(a_n)$. -/
theorem IsLittleOProbArray.of_integral_norm_tendsto_zero
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖) (μ n))
    (h : Tendsto (fun n ↦ (∫ ω, ‖X n ω‖ ∂(μ n)) / |a n|) atTop (𝓝 0)) :
    IsLittleOProbArray μ X a := by
  refine IsLittleOProbArray.of_integral_norm_isAsympNegligible hint ?_
  have hneg := (isAsympNegligible_iff_tendsto_div (ha.mono fun _ ↦ abs_ne_zero.mpr)).mpr h
  exact fun ε hε ↦ (hneg ε hε).mono fun _ hn ↦ by simpa [abs_abs] using hn

/-- $L^2$ negligibility implies $o_p$: `∫ ω, ‖X n ω‖ ^ 2 ∂(μ n) ≪ (a n) ^ 2` implies $o_p(a_n)$. -/
theorem IsLittleOProbArray.of_integral_norm_sq_isAsympNegligible
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) (μ n))
    (h : IsAsympNegligible (fun n ↦ ∫ ω, ‖X n ω‖ ^ 2 ∂(μ n)) (fun n ↦ (a n) ^ 2)) :
    IsLittleOProbArray μ X a := by
  have hSq : IsLittleOProbArray μ (fun n ω ↦ ‖X n ω‖ ^ 2) (fun n ↦ (a n) ^ 2) :=
    IsLittleOProbArray.of_integral_norm_isAsympNegligible
      (hint.mono fun n hn ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖X n _‖))] using hn)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖X _ _‖))] using h)
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hSq (ε ^ 2) (sq_pos_of_pos hε)) (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a n)),
    abs_of_nonneg (sq_nonneg (‖X n ω‖))] at hω ⊢
  simpa [mul_pow, sq_abs] using
    sq_lt_sq' (by linarith [mul_nonneg hε.le (abs_nonneg (a n)), norm_nonneg (X n ω)]) hω

/-- $L^2$ convergence to zero at rate `a` implies $o_p(a_n)$. -/
theorem IsLittleOProbArray.of_integral_norm_sq_tendsto_zero
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) (μ n))
    (h : Tendsto (fun n ↦ (∫ ω, ‖X n ω‖ ^ 2 ∂(μ n)) / (a n) ^ 2) atTop (𝓝 0)) :
    IsLittleOProbArray μ X a :=
  IsLittleOProbArray.of_integral_norm_sq_isAsympNegligible hint
    ((isAsympNegligible_iff_tendsto_div (ha.mono fun _ ↦ pow_ne_zero 2)).mpr h)

end ArrayCalculus

/-! ### Fixed-space corollaries and witnesses -/

section FixedSpace

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [SeminormedAddCommGroup E]

/-- The identically zero sequence on a fixed measure space is $o_p(a_n)$. -/
@[simp]
theorem isLittleOInProb_zero (μ : Measure Ω) (a : ℕ → ℝ) :
    IsLittleOInProb μ (0 : ℕ → Ω → E) a := isLittleOProbArray_zero (fun _ ↦ μ) a

/-- The identically zero sequence on a fixed measure space is $O_p(a_n)$. -/
@[simp]
theorem isBigOInProb_zero (μ : Measure Ω) (a : ℕ → ℝ) :
    IsBigOInProb μ (0 : ℕ → Ω → E) a := isBigOProbArray_zero (fun _ ↦ μ) a

/-- On a fixed measure space, every $o_p(a_n)$ sequence is $O_p(a_n)$. -/
theorem IsLittleOInProb.isBigOInProb {μ : Measure Ω} {X : ℕ → Ω → E} {a : ℕ → ℝ}
    (h : IsLittleOInProb μ X a) : IsBigOInProb μ X a := IsLittleOProbArray.isBigOProbArray h

end FixedSpace

private noncomputable def rademacherMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure :=
  ⟨by simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]⟩

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> simp [rademacherSign]

/-- Non-vacuity witness: a vanishing Rademacher sequence on a two-point probability space is both
$o_p(1)$ and $O_p(1)$. -/
theorem exists_isLittleOInProb_witness :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsLittleOInProb μ X (fun _ ↦ 1) ∧ IsBigOInProb μ X (fun _ ↦ 1) := by
  have hLittle : IsLittleOInProb rademacherMeasure
      (fun n b ↦ ((n : ℝ) + 1)⁻¹ * rademacherSign b) (fun _ ↦ 1) := by
    rw [isLittleOInProb_def]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : ((n : ℝ) + 1)⁻¹ < ε := (inv_lt_comm₀ hpos hε).mpr
      (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn])
    have hE : {b : Bool | ε * |(1 : ℝ)| < ‖((n : ℝ) + 1)⁻¹ * rademacherSign b‖} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_one,
        mul_one, Real.norm_eq_abs, abs_mul, abs_rademacherSign, abs_of_pos (inv_pos.mpr hpos)]
      exact hlt.le
    simp only [hE, measure_empty]
  exact ⟨rademacherMeasure, fun n b ↦ ((n : ℝ) + 1)⁻¹ * rademacherSign b,
    isProbabilityMeasure_rademacherMeasure, hLittle, hLittle.isBigOInProb⟩

/-- Sharpness witness: a constant Rademacher sequence on a two-point probability space is $O_p(1)$
but not $o_p(1)$. -/
theorem exists_isBigOInProb_not_isLittleOInProb :
    ∃ (μ : Measure Bool) (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsBigOInProb μ X (fun _ ↦ 1) ∧
        ¬ IsLittleOInProb μ X (fun _ ↦ 1) := by
  refine ⟨rademacherMeasure, fun _ b ↦ rademacherSign b,
    isProbabilityMeasure_rademacherMeasure, ?_, ?_⟩
  · rw [isBigOInProb_def]; intro ε _
    refine ⟨2, two_pos, Eventually.of_forall fun _ ↦ ?_⟩
    have hE : {b : Bool | 2 * |(1 : ℝ)| < ‖rademacherSign b‖} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_one,
        mul_one, Real.norm_eq_abs, abs_rademacherSign]; norm_num
    simp only [hE, measure_empty, zero_le]
  · intro hLittle
    rw [isLittleOInProb_def] at hLittle
    have hT := hLittle (1 / 2) (by norm_num)
    have hU : {b : Bool | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖rademacherSign b‖} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, abs_one, mul_one,
        Real.norm_eq_abs, abs_rademacherSign]; norm_num
    simp only [hU, isProbabilityMeasure_rademacherMeasure.measure_univ] at hT
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hT)

end ProbabilityTheory
