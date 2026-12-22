module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.LogDensity
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Zero-Order Logarithmic Density, Dilation Bounds, and `q`-Shift Divisors

Logarithmic upper density (factored onto `ValueDistribution.HasZeroLogDensity`), logarithmic
small-error calculus `IsLogSmallError`, zero-order multiplicative dilation comparisons for monotone
functions and divisor counting functions, and the affine `q`-shift divisor pullback `qShiftDivisor`
with exact pure-scaling identities and affine order invariance.

## Main declarations

* `ValueDistribution.HasZeroLogarithmicDensity`, `ValueDistribution.IsLogSmallError`,
  `ValueDistribution.HasZeroUpperDensity.hasZeroLogarithmicDensity`,
  `ValueDistribution.isLogSmallError_of_forall_add`,
  `ValueDistribution.isLogSmallError_of_characteristic_le`
* `ValueDistribution.monotone_mul_shift_sub_isLogSmallError`,
  `ValueDistribution.characteristic_mul_shift_sub_isLogSmallError`,
  `ValueDistribution.logCounting_divisor_mul_shift_sub_isLogSmallError`
* `ValueDistribution.meromorphic_qShift`, `ValueDistribution.qShiftDivisor`,
  `ValueDistribution.divisor_qShift_univ`, `ValueDistribution.logCounting_qShift_zero`,
  `ValueDistribution.proximity_qShift_zero`, `ValueDistribution.characteristic_qShift_zero`,
  `ValueDistribution.nevanlinnaOrder_qShift`,
  `ValueDistribution.logCounting_divisor_qShift_sub_isLogSmallError`

## References

* Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
  Sharing Two Sets*, arXiv:2103.03630 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Function Function.locallyFinsuppWithin MeasureTheory MeromorphicOn Metric Real
  Set Topology
open scoped ENNReal NNReal

namespace ValueDistribution

/-! ### Section 1: Zero Logarithmic Density and Logarithmic Small Error Class -/

section LogarithmicDensity

/-- `E ⊆ ℝ` has zero upper logarithmic density (factored onto `ValueDistribution.HasZeroLogDensity`,
equivalently `HasZeroUpperDensity (Real.exp ⁻¹' E)`). -/
abbrev HasZeroLogarithmicDensity (E : Set ℝ) : Prop :=
  HasZeroLogDensity E

/-- Definitional characterization of `ValueDistribution.HasZeroLogarithmicDensity`. -/
theorem hasZeroLogarithmicDensity_def (E : Set ℝ) :
    HasZeroLogarithmicDensity E ↔ HasZeroUpperDensity (Real.exp ⁻¹' E) :=
  hasZeroLogDensity_iff_hasZeroUpperDensity_preimage_exp E

/-- The empty set has zero upper logarithmic density. -/
theorem hasZeroLogarithmicDensity_empty : HasZeroLogarithmicDensity (∅ : Set ℝ) :=
  hasZeroLogDensity_empty

/-- Every subset of a set of zero upper logarithmic density has zero upper logarithmic density. -/
theorem hasZeroLogarithmicDensity_subset {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂)
    (h₂ : HasZeroLogarithmicDensity E₂) : HasZeroLogarithmicDensity E₁ :=
  hasZeroLogDensity_subset hsub h₂

/-- The union of two sets of zero upper logarithmic density has zero upper logarithmic density. -/
theorem hasZeroLogarithmicDensity_union {E₁ E₂ : Set ℝ}
    (h₁ : HasZeroLogarithmicDensity E₁) (h₂ : HasZeroLogarithmicDensity E₂) :
    HasZeroLogarithmicDensity (E₁ ∪ E₂) :=
  hasZeroLogDensity_union h₁ h₂

/-- Finite indexed unions preserve zero upper logarithmic density. -/
theorem hasZeroLogarithmicDensity_biUnion_finset {ι : Type*} (s : Finset ι) {E : ι → Set ℝ}
    (hE : ∀ i ∈ s, HasZeroLogarithmicDensity (E i)) :
    HasZeroLogarithmicDensity (⋃ i ∈ s, E i) :=
  hasZeroLogDensity_biUnion_finset s hE

/-- If `E` has zero upper logarithmic density, arbitrarily large real numbers lie outside `E`. -/
theorem HasZeroLogarithmicDensity.frequently_notMem {E : Set ℝ}
    (hE : HasZeroLogarithmicDensity E) : ∃ᶠ r : ℝ in atTop, r ∉ E :=
  HasZeroLogDensity.frequently_notMem hE

/-- `Set.univ` does not have zero upper logarithmic density. -/
theorem not_hasZeroLogarithmicDensity_univ : ¬ HasZeroLogarithmicDensity (univ : Set ℝ) :=
  not_hasZeroLogDensity_univ

/-- Countable diagonalization for sets of zero upper logarithmic density. -/
theorem exists_hasZeroLogarithmicDensity_diagonal (E : ℕ → Set ℝ)
    (hE : ∀ n : ℕ, HasZeroLogarithmicDensity (E n)) :
    ∃ E' : Set ℝ, HasZeroLogarithmicDensity E' ∧
      ∀ n : ℕ, ∃ R₀ : ℝ, ∀ r ≥ R₀, r ∈ E n → r ∈ E' :=
  exists_hasZeroLogDensity_diagonal E hE

/-- Every set of zero upper linear density has zero upper logarithmic density. -/
theorem HasZeroUpperDensity.hasZeroLogarithmicDensity {E : Set ℝ}
    (hE : HasZeroUpperDensity E) : HasZeroLogarithmicDensity E :=
  HasZeroUpperDensity.hasZeroLogDensity hE

/-- `S : ℝ → ℝ` is a logarithmic small error term `S_log(r, f)` if `|S r| ≤ ε * T(r, f)`
eventually outside some set `E` of zero upper logarithmic density for every `ε > 0`. -/
def IsLogSmallError (f : ℂ → ℂ) (S : ℝ → ℝ) : Prop :=
  ∃ E : Set ℝ, HasZeroLogarithmicDensity E ∧
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r

/-- Definitional characterization of `ValueDistribution.IsLogSmallError`. -/
theorem isLogSmallError_def (f : ℂ → ℂ) (S : ℝ → ℝ) :
    IsLogSmallError f S ↔ ∃ E : Set ℝ, HasZeroLogarithmicDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → |S r| ≤ ε * characteristic f ⊤ r := Iff.rfl

/-- The zero function is a logarithmic small error term for every `f`. -/
theorem IsLogSmallError.zero (f : ℂ → ℂ) : IsLogSmallError f (fun _ ↦ 0) :=
  ⟨∅, hasZeroLogarithmicDensity_empty, fun ε hε ↦ (eventually_ge_atTop (1 : ℝ)).mono fun _ hr _ ↦ by
    simpa using mul_nonneg hε.le (characteristic_nonneg hr)⟩

/-- Logarithmic small error terms are closed under negation. -/
theorem IsLogSmallError.neg {f : ℂ → ℂ} {S : ℝ → ℝ} (h : IsLogSmallError f S) :
    IsLogSmallError f (fun r ↦ -S r) :=
  let ⟨E, hE, hS⟩ := h; ⟨E, hE, fun ε hε ↦ (hS ε hε).mono fun _ hr hrE ↦ by simpa using hr hrE⟩

/-- Logarithmic small error terms are closed under addition. -/
theorem IsLogSmallError.add {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsLogSmallError f S₁) (h₂ : IsLogSmallError f S₂) :
    IsLogSmallError f (fun r ↦ S₁ r + S₂ r) := by
  obtain ⟨E₁, hE₁, hS₁⟩ := h₁; obtain ⟨E₂, hE₂, hS₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, hasZeroLogarithmicDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [hS₁ (ε / 2) (half_pos hε), hS₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  linarith [abs_add_le (S₁ r) (S₂ r), hr₁ fun h ↦ hrE (Or.inl h), hr₂ fun h ↦ hrE (Or.inr h)]

/-- Logarithmic small error terms are closed under subtraction. -/
theorem IsLogSmallError.sub {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsLogSmallError f S₁) (h₂ : IsLogSmallError f S₂) :
    IsLogSmallError f (fun r ↦ S₁ r - S₂ r) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Logarithmic small error terms are closed under multiplication by real constants. -/
theorem IsLogSmallError.const_mul {f : ℂ → ℂ} {S : ℝ → ℝ} (c : ℝ) (h : IsLogSmallError f S) :
    IsLogSmallError f (fun r ↦ c * S r) := by
  by_cases hc : c = 0
  · subst hc; simpa using IsLogSmallError.zero f
  · obtain ⟨E, hE, hS⟩ := h; have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨E, hE, fun ε hε ↦ (hS (ε / |c|) (div_pos hε hc_pos)).mono fun r hr hrE ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr hrE) hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])

/-- Logarithmic small error terms are closed under finite sums. -/
theorem IsLogSmallError.sum {ι : Type*} {f : ℂ → ℂ} (s : Finset ι) {S : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsLogSmallError f (S i)) : IsLogSmallError f (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsLogSmallError.zero f
  | insert a s ha ih => simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any function dominated in absolute value by a logarithmic small error term is itself one. -/
theorem IsLogSmallError.of_abs_le {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : ∀ᶠ r : ℝ in atTop, |S₁ r| ≤ |S₂ r|) (h₂ : IsLogSmallError f S₂) :
    IsLogSmallError f S₁ :=
  let ⟨E, hE, hS⟩ := h₂
  ⟨E, hE, fun ε hε ↦ (h₁.and (hS ε hε)).mono fun _ ⟨h1, h2⟩ hrE ↦ h1.trans (h2 hrE)⟩

/-- Congruence of `IsLogSmallError` under eventual equality at `+∞`. -/
theorem IsLogSmallError.congr_eventually {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (heq : S₁ =ᶠ[atTop] S₂) (h : IsLogSmallError f S₁) : IsLogSmallError f S₂ :=
  IsLogSmallError.of_abs_le (heq.mono fun _ hr ↦ by rw [hr]) h

/-- Every linear-density small error term `IsSmallError f S` is a logarithmic small error term. -/
theorem IsSmallError.isLogSmallError {f : ℂ → ℂ} {S : ℝ → ℝ} (h : IsSmallError f S) :
    IsLogSmallError f S :=
  let ⟨E, hE, hS⟩ := h; ⟨E, hE.hasZeroLogarithmicDensity, hS⟩

/-- For any non-constant meromorphic function `f`, every constant is `IsLogSmallError f`. -/
theorem IsLogSmallError.of_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) :
    IsLogSmallError f (fun _ ↦ c) :=
  ⟨∅, hasZeroLogarithmicDensity_empty, fun ε hε ↦
    ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (|c| / ε)).mono
      fun _ hr _ ↦ (div_le_iff₀' hε).mp hr⟩

/-- For any non-constant meromorphic function `f`, any `S = O(1)` is `IsLogSmallError f`. -/
theorem IsLogSmallError.of_isBigO_one_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {S : ℝ → ℝ}
    (hO : S =O[atTop] (1 : ℝ → ℝ)) : IsLogSmallError f S :=
  let ⟨C, hC⟩ := hO.bound
  IsLogSmallError.of_abs_le (hC.mono fun _ hr ↦ by
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hr; exact hr.trans (le_abs_self C))
    (IsLogSmallError.of_const_of_not_const hf hne C)

/-- For a transcendental meromorphic function `f`, any `S = O(log r)` is `IsLogSmallError f`. -/
theorem IsLogSmallError.of_isBigO_log {f : ℂ → ℂ} (hf : IsTranscendental f) {S : ℝ → ℝ}
    (hO : S =O[atTop] Real.log) : IsLogSmallError f S :=
  (IsSmallError.of_isBigO_log hf hO).isLogSmallError

/-- For any non-constant meromorphic `f`, `characteristic f ⊤` is not `IsLogSmallError f`. -/
theorem not_isLogSmallError_characteristic_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ¬ IsLogSmallError f (characteristic f ⊤) := by
  rintro ⟨E, hE, hS⟩
  obtain ⟨r, hrE, hT, hr_le⟩ := (hE.frequently_notMem.and_eventually
    (((tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop 0).and
      (hS (1 / 2) (by norm_num)))).exists
  have h1 := hr_le hrE; rw [abs_of_pos hT] at h1; linarith

/-- Diagonalization criterion for `IsLogSmallError`. -/
theorem isLogSmallError_of_forall_add {f : ℂ → ℂ} {h : ℝ → ℝ}
    (hT_nn : ∀ᶠ r : ℝ in atTop, 0 ≤ characteristic f ⊤ r)
    (hall : ∀ k : ℕ, ∃ S : ℝ → ℝ, IsLogSmallError f S ∧
      ∀ᶠ r : ℝ in atTop, |h r| ≤ (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r + S r) :
    IsLogSmallError f h := by
  choose S hS hle using hall; choose E hE_dens hE_bd using hS
  obtain ⟨E', hE'_dens, hE'_diag⟩ := exists_hasZeroLogarithmicDensity_diagonal E hE_dens
  refine ⟨E', hE'_dens, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_le : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hk_pos]; nlinarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨R₀, hR₀⟩ := hE'_diag k
  filter_upwards [hT_nn, hle k, hE_bd k (1 / (2 * ((k : ℝ) + 1))) (by positivity),
    eventually_ge_atTop R₀] with r hT hr_le hr_S hr_R₀ hrE'
  have hSk := hr_S fun hmem ↦ hrE' (hR₀ r hr_R₀ hmem)
  have hhalf : (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r +
      (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r =
      (1 / ((k : ℝ) + 1)) * characteristic f ⊤ r := by field_simp [hk_pos.ne']; ring
  exact (show |h r| ≤ (1 / ((k : ℝ) + 1)) * characteristic f ⊤ r by
    linarith [le_abs_self (S k r)]).trans (mul_le_mul_of_nonneg_right hinv_le hT)

/-- Transfer of `IsLogSmallError` under a linear characteristic bound outside zero log density. -/
theorem isLogSmallError_of_characteristic_le {f g : ℂ → ℂ} {S S₀ : ℝ → ℝ} {C : ℝ} {E₀ : Set ℝ}
    (hE₀ : HasZeroLogarithmicDensity E₀) (hS₀ : IsLogSmallError f S₀)
    (hle : ∀ᶠ r : ℝ in atTop, r ∉ E₀ → characteristic g ⊤ r ≤ C * characteristic f ⊤ r + S₀ r)
    (hS : IsLogSmallError g S) : IsLogSmallError f S := by
  obtain ⟨E₁, hE₁, hS₁⟩ := hS₀; obtain ⟨E₂, hE₂, hS₂⟩ := hS
  set C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by dsimp [C']; linarith [le_max_right C 0]
  refine ⟨E₀ ∪ (E₁ ∪ E₂),
    hasZeroLogarithmicDensity_union hE₀ (hasZeroLogarithmicDensity_union hE₁ hE₂),
    fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hle, hS₁ 1 zero_lt_one,
    hS₂ (ε / C') (div_pos hε hC'_pos)] with r hr1 hr_le hr_S₀ hr_S hrE
  have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  have hS₀_le : S₀ r ≤ characteristic f ⊤ r := by
    have := hr_S₀ fun h ↦ hrE (Or.inr (Or.inl h)); rw [one_mul] at this
    exact (le_abs_self _).trans this
  have hTg_le : characteristic g ⊤ r ≤ C' * characteristic f ⊤ r := by
    have h1 := hr_le fun h ↦ hrE (Or.inl h)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) hTf_nn; dsimp [C']; linarith
  calc |S r| ≤ (ε / C') * characteristic g ⊤ r := hr_S fun h ↦ hrE (Or.inr (Or.inr h))
    _ ≤ (ε / C') * (C' * characteristic f ⊤ r) :=
        mul_le_mul_of_nonneg_left hTg_le (div_nonneg hε.le hC'_pos.le)
    _ = ε * characteristic f ⊤ r := by field_simp [hC'_pos.ne']

/-- Congruence of `IsLogSmallError` under codiscrete equality of the reference function `f`. -/
theorem isLogSmallError_congr_codiscrete {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hfg : f =ᶠ[codiscrete ℂ] g) : IsLogSmallError f S ↔ IsLogSmallError g S := by
  constructor <;> rintro ⟨E, hE, hS⟩ <;> refine ⟨E, hE, fun ε hε ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hS ε hε] with r hr hle hrE
    rw [← characteristic_congr_codiscrete hfg hr.ne']; exact hle hrE
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hS ε hε] with r hr hle hrE
    rw [characteristic_congr_codiscrete hfg hr.ne']; exact hle hrE

end LogarithmicDensity

/-! ### Section 2: Zero-Order Multiplicative Dilation Comparison -/

section ZeroOrderDilation

private lemma tendsto_log_characteristic_exp_div_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0) :
    Tendsto (fun t : ℝ ↦ Real.log (characteristic f ⊤ (Real.exp t)) / t) atTop (𝓝 0) := by
  have hHas0 : HasOrderLE f 0 := (nevanlinnaOrder_le_coe_iff (σ := 0)).mp (by simp [hord])
  have hT_ge1 : ∀ᶠ t : ℝ in atTop, 1 ≤ characteristic f ⊤ (Real.exp t) :=
    Real.tendsto_exp_atTop.eventually
      ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop 1)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC_pos, hC⟩ := (hHas0 (ε / 2) (half_pos hε)).exists_pos
  have hC_exp : ∀ᶠ t : ℝ in atTop,
      characteristic f ⊤ (Real.exp t) ≤ C * (Real.exp t) ^ (ε / 2) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hC.bound, hT_ge1] with t ht hT1
    rwa [Real.norm_of_nonneg (zero_le_one.trans hT1),
      Real.norm_of_nonneg (rpow_nonneg (Real.exp_pos t).le _)] at ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hT_ge1.and (hC_exp.and
    (((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id).eventually
      (Iio_mem_nhds (half_pos hε))))))
  refine ⟨T₀, fun t ht ↦ ?_⟩
  obtain ⟨ht_pos, hT1, hTle, hltC⟩ := hT₀ t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hT1) ht_pos.le)]
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp] at hTle
  have hlog_le : Real.log (characteristic f ⊤ (Real.exp t)) ≤ Real.log C + t * (ε / 2) :=
    (Real.log_le_log (zero_lt_one.trans_le hT1) hTle).trans_eq
      (by rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
  have hltC' : Real.log C / t < ε / 2 := hltC
  calc Real.log (characteristic f ⊤ (Real.exp t)) / t
      ≤ (Real.log C + t * (ε / 2)) / t := div_le_div_of_nonneg_right hlog_le ht_pos.le
    _ = Real.log C / t + ε / 2 := by rw [add_div, mul_div_cancel_left₀ _ ht_pos.ne']
    _ < ε := by linarith

private lemma monotone_mul_shift_sub_isLogSmallError_of_one_le {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hord : nevanlinnaOrder f = 0) {C lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂)
    (hg_mono : MonotoneOn g (Ioi 0))
    (hg_bd : ∀ᶠ r : ℝ in atTop, 0 ≤ g r ∧ g r ≤ C * characteristic f ⊤ r) :
    IsLogSmallError f (fun r ↦ g (lam₂ * r) - g (lam₁ * r)) := by
  have hT_ge1_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ characteristic f ⊤ (Real.exp t) :=
    Real.tendsto_exp_atTop.eventually
      ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop 1)
  have hg_bd_ev : ∀ᶠ t : ℝ in atTop,
      0 ≤ g (Real.exp t) ∧ g (Real.exp t) ≤ max C 1 * characteristic f ⊤ (Real.exp t) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually hg_bd, hT_ge1_ev] with t ⟨hg0, hgC⟩ hT1
    exact ⟨hg0, hgC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (zero_le_one.trans hT1))⟩
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hT_ge1_ev
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp hg_bd_ev
  obtain ⟨F, hF_dens, hF_bd⟩ := monotone_shift_sub_isSmallError (r₀ := max (max t₁ t₂) 1)
    (zero_lt_one.trans_le (le_max_right _ 1)) (zero_lt_one.trans_le (le_max_right C 1))
    (fun a _ b _ hab ↦ characteristic_monotoneOn hf (mem_Ioi.mpr (Real.exp_pos a))
      (mem_Ioi.mpr (Real.exp_pos b)) (Real.exp_le_exp.mpr hab))
    (fun t ht ↦ ht₁ t ((le_max_left t₁ t₂).trans ((le_max_left _ 1).trans ht)))
    (tendsto_log_characteristic_exp_div_zero hf hne hord)
    (fun a _ b _ hab ↦ hg_mono (mem_Ioi.mpr (Real.exp_pos a)) (mem_Ioi.mpr (Real.exp_pos b))
      (Real.exp_le_exp.mpr hab))
    (fun t ht ↦ ht₂ t ((le_max_right t₁ t₂).trans ((le_max_left _ 1).trans ht)))
    (Real.log_nonneg hlam₁) (Real.log_lt_log (zero_lt_one.trans_le hlam₁) hlam₁₂)
  refine ⟨Real.exp '' F, ?_, fun ε hε ↦ ?_⟩
  · rw [hasZeroLogarithmicDensity_def, preimage_image_eq F Real.exp_injective]
    exact hF_dens
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (hF_bd ε hε)] with r hr hle hrE
  have hstep := hle fun hmem ↦ hrE ⟨Real.log r, hmem, Real.exp_log hr⟩
  rw [Real.exp_add, Real.exp_add, Real.exp_log hr, Real.exp_log (zero_lt_one.trans_le hlam₁),
    Real.exp_log (zero_lt_one.trans (hlam₁.trans_lt hlam₁₂)), mul_comm r lam₁, mul_comm r lam₂]
    at hstep
  have hpos₁ : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  rwa [abs_of_nonneg (sub_nonneg.mpr (hg_mono (mem_Ioi.mpr (mul_pos hpos₁ hr))
    (mem_Ioi.mpr (mul_pos (hpos₁.trans hlam₁₂) hr)) (mul_le_mul_of_nonneg_right hlam₁₂.le hr.le)))]

/-- **Zero-order multiplicative dilation comparison**: for `f : ℂ → ℂ` meromorphic of order `0`,
monotone `g` on `(0, ∞)` eventually with `0 ≤ g r ≤ C * T(r, f)`, and `0 < lam₁ ≤ lam₂`,
`r ↦ g (lam₂ * r) - g (lam₁ * r)` is `IsLogSmallError f`. -/
theorem monotone_mul_shift_sub_isLogSmallError {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {C lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂)
    (hg_mono : MonotoneOn g (Ioi 0))
    (hg_bd : ∀ᶠ r : ℝ in atTop, 0 ≤ g r ∧ g r ≤ C * characteristic f ⊤ r) :
    IsLogSmallError f (fun r ↦ g (lam₂ * r) - g (lam₁ * r)) := by
  rcases hlam₁₂.eq_or_lt with rfl | hlam_lt
  · simpa using IsLogSmallError.zero f
  · by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
    · obtain ⟨w, hw⟩ := hconst
      rcases le_or_gt ‖w‖ 1 with hw1 | hw1
      · have hg0 : ∀ᶠ r : ℝ in atTop, g r = 0 := by
          filter_upwards [eventually_gt_atTop (0 : ℝ), hg_bd] with r hr ⟨h0, hle⟩
          rw [characteristic_congr_codiscrete hw hr.ne', characteristic_const,
            (posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (norm_nonneg w)]), mul_zero] at hle
          linarith
        refine (IsLogSmallError.zero f).congr_eventually ?_
        filter_upwards [(tendsto_id.const_mul_atTop hlam₁).eventually hg0,
          (tendsto_id.const_mul_atTop (hlam₁.trans hlam_lt)).eventually hg0] with r h1 h2
        dsimp only [id_eq] at h1 h2; linarith
      · have hlogw : 0 < posLog ‖w‖ := by
          rw [posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg w)]; exact hw1.le)]
          exact Real.log_pos hw1
        obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hg_bd
        set R₀ := max R₁ 1; have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
        set S := g '' Ici R₀
        have hbdd : BddAbove S := ⟨C * posLog ‖w‖, by
          rintro _ ⟨r, hr, rfl⟩; have hbd := (hR₁ r ((le_max_left _ _).trans hr)).2
          rwa [characteristic_congr_codiscrete hw (hR₀_pos.trans_le hr).ne',
            characteristic_const] at hbd⟩
        have hL : Tendsto g atTop (𝓝 (sSup S)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
            (⟨g R₀, R₀, le_rfl, rfl⟩ : S.Nonempty) (sub_lt_self (sSup S) hε)
          refine ⟨r₁, fun r hr ↦ ?_⟩
          have hle := le_csSup hbdd ⟨r, hr₁.trans hr, rfl⟩
          have hge := hg_mono (mem_Ioi.mpr (hR₀_pos.trans_le hr₁))
            (mem_Ioi.mpr (hR₀_pos.trans_le (hr₁.trans hr))) hr
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
        have hdiff : Tendsto (fun r : ℝ ↦ g (lam₂ * r) - g (lam₁ * r)) atTop (𝓝 0) := by
          simpa using (hL.comp (tendsto_id.const_mul_atTop (hlam₁.trans hlam_lt))).sub
            (hL.comp (tendsto_id.const_mul_atTop hlam₁))
        refine ⟨∅, hasZeroLogarithmicDensity_empty, fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) (ε * posLog ‖w‖) (mul_pos hε hlogw)
        filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop N] with r hr hrN _
        rw [characteristic_congr_codiscrete hw hr.ne', characteristic_const]
        have hd := hN r hrN; rw [Real.dist_eq, sub_zero] at hd; exact hd.le
    · rcases le_or_gt 1 lam₁ with h1 | hlt1
      · exact monotone_mul_shift_sub_isLogSmallError_of_one_le hf hconst hord h1 hlam_lt
          hg_mono hg_bd
      · have hh_bd : ∀ᶠ r : ℝ in atTop,
            0 ≤ g (lam₁ * r) ∧ g (lam₁ * r) ≤ C * characteristic f ⊤ r := by
          filter_upwards [eventually_gt_atTop (0 : ℝ), hg_bd,
            (tendsto_id.const_mul_atTop hlam₁).eventually hg_bd] with r hr ⟨_, hrC⟩ ⟨hlam0, _⟩
          exact ⟨hlam0, (hg_mono (mem_Ioi.mpr (mul_pos hlam₁ hr)) (mem_Ioi.mpr hr)
            (by nlinarith)).trans hrC⟩
        exact (monotone_mul_shift_sub_isLogSmallError_of_one_le hf hconst hord le_rfl
          ((one_lt_div hlam₁).mpr hlam_lt)
          (fun a ha b hb hab ↦ hg_mono (mem_Ioi.mpr (mul_pos hlam₁ ha))
            (mem_Ioi.mpr (mul_pos hlam₁ hb)) (mul_le_mul_of_nonneg_left hab hlam₁.le))
          hh_bd).congr_eventually (Eventually.of_forall fun r ↦ by
            rw [one_mul, show lam₁ * (lam₂ / lam₁ * r) = lam₂ * r by field_simp [hlam₁.ne']])

private lemma monotone_mul_shift_sub_one_isLogSmallError {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0) {C lam : ℝ} (hlam : 0 < lam)
    (hg_mono : MonotoneOn g (Ioi 0))
    (hg_bd : ∀ᶠ r : ℝ in atTop, 0 ≤ g r ∧ g r ≤ C * characteristic f ⊤ r) :
    IsLogSmallError f (fun r ↦ g (lam * r) - g r) := by
  rcases le_or_gt 1 lam with h1 | hlt1
  · simpa using monotone_mul_shift_sub_isLogSmallError hf hord zero_lt_one h1 hg_mono hg_bd
  · exact (monotone_mul_shift_sub_isLogSmallError hf hord hlam hlt1.le hg_mono
      hg_bd).neg.congr_eventually (Eventually.of_forall fun r ↦ by simp)

/-- For `f` meromorphic of order `0` and `lam > 0`, `T(lam * r, f) - T(r, f)` is
`IsLogSmallError f`. -/
theorem characteristic_mul_shift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {lam : ℝ} (hlam : 0 < lam) :
    IsLogSmallError f (fun r ↦ characteristic f ⊤ (lam * r) - characteristic f ⊤ r) :=
  monotone_mul_shift_sub_one_isLogSmallError hf hord (C := 1) hlam (characteristic_monotoneOn hf)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ ⟨characteristic_nonneg hr, by linarith⟩)

private lemma eq_zero_of_logCounting_bddAbove {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    {M : ℝ} (hM : ∀ᶠ r : ℝ in atTop, D.logCounting r ≤ M) : D = 0 := by
  classical
  ext z; by_contra hne
  have h1 : 1 ≤ D z := by have h0 : (0 : ℤ) ≤ D z := hD z; change D z ≠ 0 at hne; omega
  have hsingle : Function.locallyFinsuppWithin.single z 1 ≤ D := fun w ↦ by
    by_cases hw : w = z
    · subst hw; simpa using h1
    · simpa [hw] using hD w
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r - Real.log ‖z‖) atTop atTop :=
    Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  obtain ⟨r, hr1, hrz, hrM, hrgt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop ‖z‖).and (hM.and (hlog.eventually_gt_atTop M)))).exists
  have hle : Real.log r - Real.log ‖z‖ ≤ D.logCounting r := by
    calc Real.log r - Real.log ‖z‖
        = (Function.locallyFinsuppWithin.single z 1).logCounting r := by
            rw [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hrz]; simp
      _ ≤ D.logCounting r := Function.locallyFinsuppWithin.logCounting_le hsingle hr1
  linarith

/-- For `f` meromorphic of order `0`, `0 ≤ D` with `D.logCounting r ≤ C * T(r, f) + C'`, and
`lam > 0`, `D.logCounting (lam * r) - D.logCounting r` is `IsLogSmallError f`. -/
theorem logCounting_divisor_mul_shift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    {C C' lam : ℝ} (hlam : 0 < lam)
    (hD_le : ∀ᶠ r : ℝ in atTop, D.logCounting r ≤ C * characteristic f ⊤ r + C') :
    IsLogSmallError f (fun r ↦ D.logCounting (lam * r) - D.logCounting r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hD0 : D = 0 := eq_zero_of_logCounting_bddAbove hD (M := C * posLog ‖w‖ + C') (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hD_le] with r hr hle
      rwa [characteristic_congr_codiscrete hw hr.ne', characteristic_const] at hle)
    simpa [hD0] using IsLogSmallError.zero f
  · refine monotone_mul_shift_sub_one_isLogSmallError hf hord (C := max C 0 + max C' 0) hlam
      (Function.locallyFinsuppWithin.logCounting_mono hD) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_characteristic_top_atTop hf hconst).eventually_ge_atTop 1, hD_le]
      with r hr1 hT1 hle
    refine ⟨Function.locallyFinsuppWithin.logCounting_nonneg hD hr1, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) (zero_le_one.trans hT1)
    have h2 := (le_max_left C' 0).trans (le_mul_of_one_le_right (le_max_right C' 0) hT1)
    linarith

end ZeroOrderDilation

/-! ### Section 3: Affine `q`-Shift Divisors and Pure-Scaling Identities -/

section QShiftDivisors

/-- Precomposing a meromorphic function `f : ℂ → ℂ` with an affine map `z ↦ q * z + c` (`q ≠ 0`)
preserves global meromorphicity. -/
theorem meromorphic_qShift {f : ℂ → ℂ} (hf : Meromorphic f) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    Meromorphic (fun z ↦ f (q * z + c)) := fun z ↦ by
  have hd : HasDerivAt (fun w : ℂ ↦ q * w + c) q z := by
    simpa using ((hasDerivAt_id z).const_mul q).add_const c
  exact (meromorphicAt_comp_iff_of_deriv_ne_zero (by fun_prop) (by rwa [hd.deriv])).mpr
    (hf (q * z + c))

/-- Pullback of a locally finitely supported divisor `D : Function.locallyFinsupp ℂ ℤ` along the
affine map `z ↦ q * z + c` (`q ≠ 0`), defined pointwise by `z ↦ D (q * z + c)`. -/
noncomputable def qShiftDivisor {q : ℂ} (hq : q ≠ 0) (c : ℂ)
    (D : Function.locallyFinsupp ℂ ℤ) : Function.locallyFinsupp ℂ ℤ where
  toFun z := D (q * z + c)
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain (q * z + c) (mem_univ _)
    refine ⟨(fun x : ℂ ↦ q * x + c) ⁻¹' t,
      (show ContinuousAt (fun x : ℂ ↦ q * x + c) z by fun_prop).preimage_mem_nhds ht, ?_⟩
    have hsupp : (fun x : ℂ ↦ q * x + c) ⁻¹' t ∩ Function.support (fun x ↦ D (q * x + c)) =
        (fun x : ℂ ↦ q * x + c) ⁻¹' (t ∩ D.support) := by ext x; simp [Function.mem_support]
    rw [hsupp]
    have hinj : Function.Injective (fun x : ℂ ↦ q * x + c) := fun _ _ hxy ↦
      mul_left_cancel₀ hq (add_right_cancel hxy)
    exact hfin.preimage hinj.injOn

/-- Function-level unfolding of `ValueDistribution.qShiftDivisor`. -/
theorem qShiftDivisor_def {q : ℂ} (hq : q ≠ 0) (c : ℂ) (D : Function.locallyFinsupp ℂ ℤ) :
    (qShiftDivisor hq c D : ℂ → ℤ) = fun z ↦ D (q * z + c) := by rfl

/-- Pointwise evaluation of `ValueDistribution.qShiftDivisor`. -/
@[simp]
theorem qShiftDivisor_apply {q : ℂ} (hq : q ≠ 0) (c : ℂ) (D : Function.locallyFinsupp ℂ ℤ)
    (z : ℂ) : qShiftDivisor hq c D z = D (q * z + c) := by rfl

/-- `qShiftDivisor` preserves non-negativity of divisors. -/
theorem qShiftDivisor_nonneg {q : ℂ} (hq : q ≠ 0) (c : ℂ) {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) : 0 ≤ qShiftDivisor hq c D := fun z ↦ hD (q * z + c)

/-- `qShiftDivisor` commutes with taking the positive part. -/
theorem qShiftDivisor_posPart {q : ℂ} (hq : q ≠ 0) (c : ℂ) (D : Function.locallyFinsupp ℂ ℤ) :
    (qShiftDivisor hq c D)⁺ = qShiftDivisor hq c D⁺ := by ext z; simp

/-- `qShiftDivisor` commutes with taking the negative part. -/
theorem qShiftDivisor_negPart {q : ℂ} (hq : q ≠ 0) (c : ℂ) (D : Function.locallyFinsupp ℂ ℤ) :
    (qShiftDivisor hq c D)⁻ = qShiftDivisor hq c D⁻ := by ext z; simp

/-- `qShiftDivisor` commutes with `truncate₁`. -/
theorem qShiftDivisor_truncate₁ {q : ℂ} (hq : q ≠ 0) (c : ℂ) (D : Function.locallyFinsupp ℂ ℤ) :
    (qShiftDivisor hq c D).truncate₁ = qShiftDivisor hq c D.truncate₁ := by
  ext z; simp [Function.locallyFinsuppWithin.truncate₁]

/-- Unconditional compatibility of the global meromorphic divisor with affine argument changes
`z ↦ q * z + c` (`q ≠ 0`). -/
theorem divisor_qShift_univ (f : ℂ → ℂ) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    MeromorphicOn.divisor (fun z ↦ f (q * z + c)) Set.univ =
      qShiftDivisor hq c (MeromorphicOn.divisor f Set.univ) := by
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ q * w + c) z := fun _ ↦ by fun_prop
  have hg_deriv : ∀ z : ℂ, deriv (fun w : ℂ ↦ q * w + c) z = q := fun z ↦
    (show HasDerivAt (fun w : ℂ ↦ q * w + c) q z by
      simpa using ((hasDerivAt_id z).const_mul q).add_const c).deriv
  have hmero_iff : MeromorphicOn (fun z ↦ f (q * z + c)) Set.univ ↔ MeromorphicOn f Set.univ := by
    refine ⟨fun h w _ ↦ ?_, fun h z _ ↦
      (meromorphicAt_comp_iff_of_deriv_ne_zero (hg_an z) (by rw [hg_deriv]; exact hq)).mpr
        (h _ (mem_univ _))⟩
    have h1 := (meromorphicAt_comp_iff_of_deriv_ne_zero (hg_an ((w - c) / q))
      (by rw [hg_deriv]; exact hq)).mp (h ((w - c) / q) (mem_univ _))
    rwa [show q * ((w - c) / q) + c = w by field_simp [hq]; ring] at h1
  ext z; rw [qShiftDivisor_apply]
  by_cases hf : MeromorphicOn f Set.univ
  · rw [divisor_apply (hmero_iff.mpr hf) (mem_univ z), divisor_apply hf (mem_univ (q * z + c))]
    exact congrArg WithTop.untop₀ (meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (hg_an z)
      (by rw [hg_deriv]; exact hq))
  · rw [divisor_eq_zero_of_not_meromorphicOn (mt hmero_iff.mp hf),
      divisor_eq_zero_of_not_meromorphicOn hf]

/-- Exact pure-scaling identity for the logarithmic counting function of any divisor `D`. -/
theorem logCounting_qShift_zero (D : Function.locallyFinsupp ℂ ℤ) {q : ℂ} (hq : q ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (qShiftDivisor hq 0 D).logCounting r =
      D.logCounting (‖q‖ * r) - (D 0 : ℝ) * Real.log ‖q‖ := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqr_pos : 0 < ‖q‖ * r := mul_pos hq_pos hr
  simp only [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    qShiftDivisor_apply, mul_zero, add_zero]
  have hfin_eq :
      (∑ᶠ z : ℂ, (((qShiftDivisor hq 0 D).toClosedBall r z : ℤ) : ℝ) * Real.log (r * ‖z‖⁻¹)) =
        ∑ᶠ w : ℂ, ((D.toClosedBall (‖q‖ * r) w : ℤ) : ℝ) * Real.log ((‖q‖ * r) * ‖w‖⁻¹) := by
    conv_rhs => rw [← finsum_comp_equiv (Equiv.mulLeft₀ q hq)]
    refine finsum_congr fun z ↦ ?_
    change (((qShiftDivisor hq 0 D).toClosedBall r z : ℤ) : ℝ) * Real.log (r * ‖z‖⁻¹) =
      ((D.toClosedBall (‖q‖ * r) (q * z) : ℤ) : ℝ) * Real.log ((‖q‖ * r) * ‖q * z‖⁻¹)
    have hmem : z ∈ closedBall (0 : ℂ) |r| ↔ q * z ∈ closedBall (0 : ℂ) |‖q‖ * r| := by
      simp only [mem_closedBall_zero_iff, abs_of_pos hr, abs_of_pos hqr_pos, norm_mul]
      exact (mul_le_mul_iff_right₀ hq_pos).symm
    have hcoeff : (qShiftDivisor hq 0 D).toClosedBall r z = D.toClosedBall (‖q‖ * r) (q * z) := by
      by_cases hz : z ∈ closedBall (0 : ℂ) |r|
      · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hz,
          Function.locallyFinsuppWithin.toClosedBall_eval_within _ (hmem.mp hz)]
        simp [qShiftDivisor_apply]
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
          Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ (mt hmem.mpr hz)]
    have hlog : Real.log (r * ‖z‖⁻¹) = Real.log ((‖q‖ * r) * ‖q * z‖⁻¹) := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · rw [norm_mul]; congr 1; field_simp [hq_pos.ne', (norm_pos_iff.mpr hz0).ne']
    rw [hcoeff, hlog]
  rw [hfin_eq, show Real.log r = Real.log (‖q‖ * r) - Real.log ‖q‖ by
    rw [Real.log_mul hq_pos.ne' hr.ne']; ring]; ring

/-- Exact pure-scaling identity for the proximity function: for any `q : ℂ` and `r : ℝ`,
`proximity (fun z ↦ f (q * z)) ⊤ r = proximity f ⊤ (‖q‖ * r)`. -/
theorem proximity_qShift_zero (f : ℂ → ℂ) (q : ℂ) (r : ℝ) :
    proximity (fun z ↦ f (q * z)) ⊤ r = proximity f ⊤ (‖q‖ * r) := by
  rw [proximity_top, proximity_top, circleAverage_def, Real.circleAverage_eq_integral_add q.arg]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : q * circleMap 0 r θ = circleMap 0 (‖q‖ * r) (θ + q.arg) := by
    simp only [circleMap, zero_add, Complex.ofReal_mul]
    have hexp : Complex.exp ((↑(θ + q.arg) : ℂ) * Complex.I) =
        Complex.exp (q.arg * Complex.I) * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I q).symm]
    rw [hexp]; ring
  rw [hcm]

/-- Exact pure-scaling identity for the Nevanlinna characteristic (`q ≠ 0`, `0 < r`). -/
theorem characteristic_qShift_zero (f : ℂ → ℂ) {q : ℂ} (hq : q ≠ 0) {r : ℝ} (hr : 0 < r) :
    characteristic (fun z ↦ f (q * z)) ⊤ r =
      characteristic f ⊤ (‖q‖ * r) -
        (((MeromorphicOn.divisor f Set.univ)⁻ 0 : ℤ) : ℝ) * Real.log ‖q‖ := by
  have hdiv : (MeromorphicOn.divisor (fun z ↦ f (q * z)) Set.univ)⁻ =
      qShiftDivisor hq 0 (MeromorphicOn.divisor f Set.univ)⁻ := by
    have h1 := divisor_qShift_univ f hq 0; simp only [add_zero] at h1
    rw [h1, qShiftDivisor_negPart]
  change proximity (fun z ↦ f (q * z)) ⊤ r + logCounting (fun z ↦ f (q * z)) ⊤ r =
    (proximity f ⊤ (‖q‖ * r) + logCounting f ⊤ (‖q‖ * r)) - _
  rw [proximity_qShift_zero f q r, logCounting_top, hdiv, logCounting_qShift_zero _ hq hr,
    ← logCounting_top]; ring

private lemma hasOrderLE_qShift_zero_iff (f : ℂ → ℂ) {q : ℂ} (hq : q ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    HasOrderLE (fun z ↦ f (q * z)) σ ↔ HasOrderLE f σ := by
  have hdir : ∀ (g : ℂ → ℂ) {a : ℂ} (_ha : a ≠ 0),
      HasOrderLE g σ → HasOrderLE (fun z ↦ g (a * z)) σ := fun g a ha hord σ' hσ' ↦ by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hscale : (fun r : ℝ ↦ characteristic g ⊤ (‖a‖ * r)) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
      ((hord σ' hσ').comp_tendsto (tendsto_id.const_mul_atTop ha_pos)).trans
        (Asymptotics.IsBigO.of_bound (‖a‖ ^ σ') ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
          have hr0 : 0 ≤ r ^ σ' := rpow_nonneg hr σ'
          dsimp only [Function.comp_apply, id]
          rw [mul_rpow ha_pos.le hr, Real.norm_of_nonneg hr0,
            Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ha_pos.le σ') hr0)]))
    have hconst : (fun _ : ℝ ↦ (((MeromorphicOn.divisor g Set.univ)⁻ 0 : ℤ) : ℝ) * Real.log ‖a‖)
        =O[atTop] fun r : ℝ ↦ r ^ σ' :=
      (Asymptotics.isLittleO_const_left.mpr <| .inr <|
        tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (hσ.trans_lt hσ'))).isBigO
    exact EventuallyEq.trans_isBigO ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      characteristic_qShift_zero g ha hr) (hscale.sub hconst)
  refine ⟨fun h ↦ ?_, hdir f hq⟩
  have hback := hdir (fun z ↦ f (q * z)) (inv_ne_zero hq) h
  rwa [show (fun z ↦ f (q * (q⁻¹ * z))) = f by
    ext z; rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]] at hback

/-- **Affine `q`-shift invariance of the Nevanlinna order**:
`nevanlinnaOrder (fun z ↦ f (q * z + c)) = nevanlinnaOrder f` for meromorphic `f` and `q ≠ 0`. -/
@[simp]
theorem nevanlinnaOrder_qShift {f : ℂ → ℂ} (hf : Meromorphic f) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    nevanlinnaOrder (fun z ↦ f (q * z + c)) = nevanlinnaOrder f := by
  have heq : (fun z ↦ f (q * z + c)) = fun z ↦ (fun w ↦ f (q * w)) (z + c / q) := by
    ext z; field_simp [hq]
  have hq0 : Meromorphic (fun w ↦ f (q * w)) := by simpa using meromorphic_qShift hf hq 0
  rw [heq, nevanlinnaOrder_shift hq0 (c / q), nevanlinnaOrder_def, nevanlinnaOrder_def]
  congr 1; ext ρ
  exact ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h1, (hasOrderLE_qShift_zero_iff f hq σ.coe_nonneg).mp h2⟩,
    fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h1, (hasOrderLE_qShift_zero_iff f hq σ.coe_nonneg).mpr h2⟩⟩

/-- **Zero-order `q`-shift counting invariance for general non-negative divisors**:
`(qShiftDivisor hq c D).logCounting r - D.logCounting r` is `IsLogSmallError f`. -/
theorem logCounting_divisor_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ)
    {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) {C C' : ℝ}
    (hD_le : ∀ᶠ r : ℝ in atTop, D.logCounting r ≤ C * characteristic f ⊤ r + C') :
    IsLogSmallError f (fun r ↦ (qShiftDivisor hq c D).logCounting r - D.logCounting r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hD0 : D = 0 := eq_zero_of_logCounting_bddAbove hD (M := C * posLog ‖w‖ + C') (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hD_le] with r hr hle
      rwa [characteristic_congr_codiscrete hw hr.ne', characteristic_const] at hle)
    have hqD0 : qShiftDivisor hq c D = 0 := by ext z; simp [hD0]
    rw [hqD0, hD0]; simpa using IsLogSmallError.zero f
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let D₁ := qShiftDivisor hq 0 D
    have hD_trans : qShiftDivisor hq c D = Function.locallyFinsupp.translate (c / q) D₁ := by
      ext z; simp only [qShiftDivisor_apply, Function.locallyFinsupp.translate_apply, D₁, add_zero]
      congr 1; field_simp [hq]
    have hD₁_trans : D₁ = Function.locallyFinsupp.translate (-(c / q)) (qShiftDivisor hq c D) := by
      rw [hD_trans, Function.locallyFinsupp.translate_translate, neg_add_cancel,
        Function.locallyFinsupp.translate_zero]; rfl
    set r₀ := shiftRadiusThreshold 2 (c / q)
    set K := |(D 0 : ℝ) * Real.log ‖q‖| + |(qShiftDivisor hq c D).logCounting r₀| +
      |D₁.logCounting r₀|
    have hdom : IsLogSmallError f (fun r ↦
        |D.logCounting (2 * ‖q‖ * r) - D.logCounting r| +
        |D.logCounting ((‖q‖ / 2) * r) - D.logCounting r| + K) :=
      ((IsLogSmallError.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_abs])
          (logCounting_divisor_mul_shift_sub_isLogSmallError hf hord hD (C := C) (C' := C')
            (lam := 2 * ‖q‖) (by positivity) hD_le)).add
        (IsLogSmallError.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_abs])
          (logCounting_divisor_mul_shift_sub_isLogSmallError hf hord hD (C := C) (C' := C')
            (lam := ‖q‖ / 2) (by positivity) hD_le))).add
        (IsLogSmallError.of_const_of_not_const hf hconst K)
    refine IsLogSmallError.of_abs_le ?_ hdom
    filter_upwards [eventually_ge_atTop (max (2 * r₀) 1)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
    have hr2 : 2 * r₀ ≤ r := (le_max_left _ _).trans hr
    have hup : (qShiftDivisor hq c D).logCounting r ≤
        D.logCounting (2 * ‖q‖ * r) - (D 0 : ℝ) * Real.log ‖q‖ +
          (qShiftDivisor hq c D).logCounting r₀ := by
      have h1 := Function.locallyFinsuppWithin.logCounting_translate_le
        (qShiftDivisor_nonneg hq 0 hD) (c / q) (lam := 2) (r := r) (by norm_num)
        (by linarith [shiftRadiusThreshold_pos 2 (c / q)])
      rw [← hD_trans, logCounting_qShift_zero D hq (by positivity : 0 < 2 * r)] at h1
      simpa [mul_assoc, mul_left_comm] using h1
    have hlo : D.logCounting ((‖q‖ / 2) * r) - (D 0 : ℝ) * Real.log ‖q‖ ≤
        (qShiftDivisor hq c D).logCounting r + D₁.logCounting r₀ := by
      have h1 := Function.locallyFinsuppWithin.logCounting_translate_le
        (qShiftDivisor_nonneg hq c hD) (-(c / q)) (lam := 2) (r := r / 2) (by norm_num)
        (by rw [shiftRadiusThreshold_neg]; linarith)
      rw [← hD₁_trans, shiftRadiusThreshold_neg, show 2 * (r / 2) = r by ring,
        logCounting_qShift_zero D hq (by positivity : 0 < r / 2)] at h1
      simpa [show ‖q‖ * (r / 2) = (‖q‖ / 2) * r by ring] using h1
    have hdom_nn : 0 ≤ |D.logCounting (2 * ‖q‖ * r) - D.logCounting r| +
        |D.logCounting ((‖q‖ / 2) * r) - D.logCounting r| + K := by dsimp [K]; positivity
    rw [abs_of_nonneg hdom_nn, abs_le]; dsimp [K]
    exact ⟨by linarith [neg_abs_le (D.logCounting ((‖q‖ / 2) * r) - D.logCounting r),
        abs_nonneg (D.logCounting (2 * ‖q‖ * r) - D.logCounting r),
        le_abs_self ((D 0 : ℝ) * Real.log ‖q‖),
        abs_nonneg ((qShiftDivisor hq c D).logCounting r₀), le_abs_self (D₁.logCounting r₀)],
      by linarith [le_abs_self (D.logCounting (2 * ‖q‖ * r) - D.logCounting r),
        abs_nonneg (D.logCounting ((‖q‖ / 2) * r) - D.logCounting r),
        neg_abs_le ((D 0 : ℝ) * Real.log ‖q‖),
        le_abs_self ((qShiftDivisor hq c D).logCounting r₀), abs_nonneg (D₁.logCounting r₀)]⟩

end QShiftDivisors

end ValueDistribution
