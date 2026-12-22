module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.PointProcess.CountingIntensity.Survival
import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Counting-Process Jump Integrals, Compensator Identities, and Jump HJB Verification

Pathwise Lebesgue–Stieltjes jump integration against orderly counting processes, dyadic
left-endpoint Riemann-sum approximation, martingale compensator expectation identities for
adapted bounded left-continuous integrands, pathwise piecewise-constant jump Dynkin formulas,
and finite-horizon Hamilton–Jacobi–Bellman (HJB) verification theorems for multi-channel
controlled Markov jump processes.

## Main declarations

- `ProbabilityTheory.jumpIntegralOn`, `ProbabilityTheory.jumpIntegralOn_def`,
  `ProbabilityTheory.jumpIntegralOn_apply`, `ProbabilityTheory.jumpIntegralOn_one`,
  `ProbabilityTheory.jumpIntegralOn_add`, `ProbabilityTheory.jumpIntegralOn_const_mul`,
  `ProbabilityTheory.jumpIntegralOn_mono`, `ProbabilityTheory.abs_jumpIntegralOn_le`,
  `ProbabilityTheory.tendsto_dyadicSum_jumpIntegralOn`
- `ProbabilityTheory.integrable_jumpIntegralOn_of_isStochasticIntensity`,
  `ProbabilityTheory.integral_jumpIntegralOn_eq_of_isStochasticIntensity`
- `ProbabilityTheory.piecewiseConstant_jump_dynkin_pathwise`,
  `ProbabilityTheory.controlledJump_hjb_verification_le`,
  `ProbabilityTheory.controlledJump_hjb_verification_eq`
- `ProbabilityTheory.exists_nontrivial_jumpIntegralOn_eq`

## References

* Leonardo Baggiani, Martin Herdegen, Leandro Sanchez-Betancourt, *Competition between DEXs
  through Dynamic Fees*, arXiv:2603.09669 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [integral_add (hf x (Finset.mem_insert_self x s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section PathwiseJumpIntegral

/-- Pathwise Lebesgue–Stieltjes counting-process jump integral over `(t, T]`:
`∑_{n : τ_n(ω) ≤ T} 1_{t < τ_n(ω)} H(τ_n(ω), ω)`. -/
def jumpIntegralOn {Ω : Type*} (τ : ℕ → Ω → ℝ) (H : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (epochCount (fun k ↦ τ k ω) T),
    if t < τ n ω then H (τ n ω) ω else 0

/-- Defining equation for `jumpIntegralOn`. -/
theorem jumpIntegralOn_def {Ω : Type*} (τ : ℕ → Ω → ℝ) (H : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    jumpIntegralOn τ H t T ω = ∑ n ∈ Finset.range (epochCount (fun k ↦ τ k ω) T),
      if t < τ n ω then H (τ n ω) ω else 0 := rfl

/-- Pointwise evaluation of `jumpIntegralOn`. -/
@[simp, grind =]
theorem jumpIntegralOn_apply {Ω : Type*} (τ : ℕ → Ω → ℝ) (H : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    jumpIntegralOn τ H t T ω = ∑ n ∈ Finset.range (epochCount (fun k ↦ τ k ω) T),
      if t < τ n ω then H (τ n ω) ω else 0 := rfl

/-- For an orderly jump sequence `τ`, `jumpIntegralOn τ H t T ω` vanishes when `T ≤ t`. -/
theorem jumpIntegralOn_eq_zero_of_le {Ω : Type*} {τ : ℕ → Ω → ℝ} (H : ℝ → Ω → ℝ)
    {t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω)) (hTt : T ≤ t) :
    jumpIntegralOn τ H t T ω = 0 :=
  Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_lt.mpr
    (((add_one_le_epochCount_iff hτ n T).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))).trans
      hTt))

/-- Pathwise counting increment `N_b(ω) - N_a(ω)` expressed as a finite sum over jump epochs
up to `T` for `a ≤ b ≤ T`. -/
theorem seqCountingProcess_sub_eq_sum_range {Ω : Type*} {τ : ℕ → Ω → ℝ} {a b T : ℝ} {ω : Ω}
    (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω)) (hab : a ≤ b) (hbT : b ≤ T) :
    seqCountingProcess τ b ω - seqCountingProcess τ a ω =
      ∑ n ∈ Finset.range (epochCount (fun k ↦ τ k ω) T),
        if a < τ n ω ∧ τ n ω ≤ b then (1 : ℝ) else 0 := by
  rw [seqCountingProcess_eq_epochCount hτ b, seqCountingProcess_eq_epochCount hτ a]
  set ka := epochCount (fun k ↦ τ k ω) a
  set kb := epochCount (fun k ↦ τ k ω) b
  set kT := epochCount (fun k ↦ τ k ω) T
  have hakb : ka ≤ kb := epochCount_mono hτ hab
  have hbkT : kb ≤ kT := epochCount_mono hτ hbT
  have hiff (n : ℕ) : (a < τ n ω ∧ τ n ω ≤ b) ↔ (ka ≤ n ∧ n < kb) := by
    rw [← not_le (a := τ n ω), ← add_one_le_epochCount_iff hτ n a,
      ← add_one_le_epochCount_iff hτ n b]
    omega
  have hfilt : (Finset.range kT).filter (fun n ↦ ka ≤ n ∧ n < kb) = Finset.Ico ka kb := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Nat.cast_sub hakb, ← Nat.card_Ico ka kb, ← hfilt, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : ka ≤ n ∧ n < kb
  · rw [ite_eq_left hn, ite_eq_left ((hiff n).mpr hn), Nat.cast_one]
  · rw [ite_eq_right hn, ite_eq_right (mt (hiff n).mp hn), Nat.cast_zero]

/-- Integrating the unit integrand `1` against `jumpIntegralOn` over `(t, T]` recovers
`seqCountingProcess τ T ω - seqCountingProcess τ t ω` for orderly `τ` and `t ≤ T`. -/
theorem jumpIntegralOn_one {Ω : Type*} {τ : ℕ → Ω → ℝ} {t T : ℝ} {ω : Ω}
    (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω)) (htT : t ≤ T) :
    jumpIntegralOn τ (fun _ _ ↦ 1) t T ω =
      seqCountingProcess τ T ω - seqCountingProcess τ t ω := by
  rw [jumpIntegralOn_apply, seqCountingProcess_sub_eq_sum_range hτ htT le_rfl]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnT := (add_one_le_epochCount_iff hτ n T).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
  simp [hnT]

/-- Congruence of `jumpIntegralOn` for integrands agreeing on `Set.Ioc t T`. -/
theorem jumpIntegralOn_congr {Ω : Type*} {τ : ℕ → Ω → ℝ} {H₁ H₂ : ℝ → Ω → ℝ}
    {t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hH : ∀ u ∈ Set.Ioc t T, H₁ u ω = H₂ u ω) :
    jumpIntegralOn τ H₁ t T ω = jumpIntegralOn τ H₂ t T ω := by
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnT := (add_one_le_epochCount_iff hτ n T).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
  split_ifs with hlt
  · exact hH (τ n ω) ⟨hlt, hnT⟩
  · rfl

/-- Additivity of `jumpIntegralOn` in the integrand. -/
theorem jumpIntegralOn_add {Ω : Type*} (τ : ℕ → Ω → ℝ) (H₁ H₂ : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    jumpIntegralOn τ (fun u ω' ↦ H₁ u ω' + H₂ u ω') t T ω =
      jumpIntegralOn τ H₁ t T ω + jumpIntegralOn τ H₂ t T ω := by
  simp only [jumpIntegralOn_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Subtraction of integrands in `jumpIntegralOn`. -/
theorem jumpIntegralOn_sub {Ω : Type*} (τ : ℕ → Ω → ℝ) (H₁ H₂ : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    jumpIntegralOn τ (fun u ω' ↦ H₁ u ω' - H₂ u ω') t T ω =
      jumpIntegralOn τ H₁ t T ω - jumpIntegralOn τ H₂ t T ω := by
  simp only [jumpIntegralOn_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Scalar homogeneity of `jumpIntegralOn` in the integrand. -/
theorem jumpIntegralOn_const_mul {Ω : Type*} (τ : ℕ → Ω → ℝ) (c : ℝ) (H : ℝ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) :
    jumpIntegralOn τ (fun u ω' ↦ c * H u ω') t T ω = c * jumpIntegralOn τ H t T ω := by
  simp only [jumpIntegralOn_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Monotonicity of `jumpIntegralOn` for orderly `τ` when `H₁ · ω ≤ H₂ · ω` on `Set.Ioc t T`. -/
theorem jumpIntegralOn_mono {Ω : Type*} {τ : ℕ → Ω → ℝ} {H₁ H₂ : ℝ → Ω → ℝ}
    {t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hH : ∀ u ∈ Set.Ioc t T, H₁ u ω ≤ H₂ u ω) :
    jumpIntegralOn τ H₁ t T ω ≤ jumpIntegralOn τ H₂ t T ω := by
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnT := (add_one_le_epochCount_iff hτ n T).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
  split_ifs with hlt
  · exact hH (τ n ω) ⟨hlt, hnT⟩
  · exact le_rfl

/-- Nonnegativity of `jumpIntegralOn` for orderly `τ` when `0 ≤ H · ω` on `Set.Ioc t T`. -/
theorem jumpIntegralOn_nonneg {Ω : Type*} {τ : ℕ → Ω → ℝ} {H : ℝ → Ω → ℝ}
    {t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hH : ∀ u ∈ Set.Ioc t T, 0 ≤ H u ω) : 0 ≤ jumpIntegralOn τ H t T ω :=
  (by simp [jumpIntegralOn_apply] : jumpIntegralOn τ (fun _ _ ↦ 0) t T ω = 0) ▸
    jumpIntegralOn_mono hτ hH

/-- Triangle inequality for `jumpIntegralOn` against the integral of `|H|`. -/
theorem abs_jumpIntegralOn_le_jumpIntegralOn_abs {Ω : Type*} (τ : ℕ → Ω → ℝ)
    (H : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    |jumpIntegralOn τ H t T ω| ≤ jumpIntegralOn τ (fun u ω' ↦ |H u ω'|) t T ω :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)

/-- Uniform-bound estimate `|jumpIntegralOn τ H t T ω| ≤ C * (N_T(ω) - N_t(ω))` when
`|H u ω| ≤ C` on `Set.Ioc t T`. -/
theorem abs_jumpIntegralOn_le {Ω : Type*} {τ : ℕ → Ω → ℝ} {H : ℝ → Ω → ℝ}
    {t T C : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω)) (htT : t ≤ T)
    (hC : ∀ u ∈ Set.Ioc t T, |H u ω| ≤ C) :
    |jumpIntegralOn τ H t T ω| ≤
      C * (seqCountingProcess τ T ω - seqCountingProcess τ t ω) := by
  have hmul : jumpIntegralOn τ (fun _ _ ↦ C) t T ω =
      C * jumpIntegralOn τ (fun _ _ ↦ 1) t T ω := by
    simpa only [mul_one] using jumpIntegralOn_const_mul τ C (fun _ _ ↦ 1) t T ω
  refine (abs_jumpIntegralOn_le_jumpIntegralOn_abs τ H t T ω).trans
    ((jumpIntegralOn_mono (H₁ := fun u ω' ↦ |H u ω'|) (H₂ := fun _ _ ↦ C) hτ hC).trans_eq ?_)
  rw [hmul, jumpIntegralOn_one hτ htT]

/-- Interval additivity of `jumpIntegralOn` over `(s, T] = (s, t] ∪ (t, T]` for `s ≤ t ≤ T`. -/
theorem jumpIntegralOn_split {Ω : Type*} {τ : ℕ → Ω → ℝ} (H : ℝ → Ω → ℝ)
    {s t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hst : s ≤ t) (htT : t ≤ T) :
    jumpIntegralOn τ H s T ω = jumpIntegralOn τ H s t ω + jumpIntegralOn τ H t T ω := by
  simp only [jumpIntegralOn_apply]
  set kt := epochCount (fun k ↦ τ k ω) t
  set kT := epochCount (fun k ↦ τ k ω) T
  have hktT : kt ≤ kT := epochCount_mono hτ htT
  have hz : (∑ n ∈ Finset.range kt, if t < τ n ω then H (τ n ω) ω else 0) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_lt.mpr
      ((add_one_le_epochCount_iff hτ n t).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))))
  have hright : (∑ n ∈ Finset.Ico kt kT, if s < τ n ω then H (τ n ω) ω else 0) =
      (∑ n ∈ Finset.Ico kt kT, if t < τ n ω then H (τ n ω) ω else 0) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have htn : t < τ n ω := by
      rw [← not_le, ← add_one_le_epochCount_iff hτ n t]
      exact not_le.mpr (Nat.lt_succ_of_le (Finset.mem_Ico.mp hn).1)
    rw [ite_eq_left (hst.trans_lt htn), ite_eq_left htn]
  rw [← Finset.sum_range_add_sum_Ico (fun n ↦ if s < τ n ω then H (τ n ω) ω else 0) hktT,
    ← Finset.sum_range_add_sum_Ico (fun n ↦ if t < τ n ω then H (τ n ω) ω else 0) hktT,
    hz, zero_add, hright]

/-! ### Dyadic Left-Endpoint Approximation Helpers -/

private def dyadicPt (t T : ℝ) (m k : ℕ) : ℝ := t + (k : ℝ) * (T - t) / (2 ^ m : ℝ)

private lemma dyadicPt_self (t : ℝ) (m k : ℕ) : dyadicPt t t m k = t := by simp [dyadicPt]

private lemma dyadicPt_zero (t T : ℝ) (m : ℕ) : dyadicPt t T m 0 = t := by simp [dyadicPt]

private lemma dyadicPt_pow (t T : ℝ) (m : ℕ) : dyadicPt t T m (2 ^ m) = T := by
  dsimp [dyadicPt]
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity), add_sub_cancel]

private lemma dyadicPt_mono {t T : ℝ} (htT : t ≤ T) (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dyadicPt t T m k₁ ≤ dyadicPt t T m k₂ := by
  dsimp [dyadicPt]; have hsub : (0 : ℝ) ≤ T - t := sub_nonneg.mpr htT; gcongr

private lemma dyadicPt_mem_Icc {t T : ℝ} (htT : t ≤ T) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicPt t T m k ∈ Set.Icc t T :=
  ⟨le_trans (dyadicPt_zero t T m).symm.le (dyadicPt_mono htT m (Nat.zero_le k)),
    (dyadicPt_mono htT m hk).trans (dyadicPt_pow t T m).le⟩

private lemma dyadicPt_sub_dyadicPt (t T : ℝ) (m k : ℕ) :
    dyadicPt t T m (k + 1) - dyadicPt t T m k = (T - t) / (2 ^ m : ℝ) := by
  dsimp [dyadicPt]; push_cast; ring

private lemma Ioc_dyadicPt_subset_Ioc {t T : ℝ} (htT : t ≤ T) (m : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)) ⊆ Set.Ioc t T :=
  Set.Ioc_subset_Ioc (dyadicPt_mem_Icc htT m hk.le).1
    (dyadicPt_mem_Icc htT m (Nat.succ_le_of_lt hk)).2

private def dyadicIdx (t T : ℝ) (m : ℕ) (u : ℝ) : ℕ :=
  Nat.ceil ((u - t) / (T - t) * (2 ^ m : ℝ)) - 1

private lemma dyadicIdx_add_one {t T u : ℝ} (htT : t < T) (hu : u ∈ Set.Ioc t T) (m : ℕ) :
    dyadicIdx t T m u + 1 = Nat.ceil ((u - t) / (T - t) * (2 ^ m : ℝ)) :=
  Nat.sub_add_cancel (Nat.ceil_pos.mpr
    (mul_pos (div_pos (sub_pos.mpr hu.1) (sub_pos.mpr htT)) (by positivity)))

private lemma dyadicIdx_lt_two_pow {t T u : ℝ} (htT : t < T) (hu : u ∈ Set.Ioc t T) (m : ℕ) :
    dyadicIdx t T m u < 2 ^ m := by
  have hle : (u - t) / (T - t) * (2 ^ m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (sub_pos.mpr htT)).mpr (sub_le_sub_right hu.2 t))
  have hceil := Nat.ceil_le.mpr hle
  have hadd := dyadicIdx_add_one htT hu m
  omega

private lemma mem_Ioc_dyadicPt_iff {t T u : ℝ} (htT : t < T) (hu : u ∈ Set.Ioc t T) (m k : ℕ) :
    u ∈ Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)) ↔ k = dyadicIdx t T m u := by
  have hstep : 0 < (T - t) / (2 ^ m : ℝ) := div_pos (sub_pos.mpr htT) (by positivity)
  have hrew : (u - t) / ((T - t) / (2 ^ m : ℝ)) = (u - t) / (T - t) * (2 ^ m : ℝ) := by
    rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
  have h1 : dyadicPt t T m k < u ↔ k < Nat.ceil ((u - t) / (T - t) * (2 ^ m : ℝ)) := by
    dsimp [dyadicPt]
    rw [← lt_sub_iff_add_lt', mul_div_assoc, ← lt_div_iff₀ hstep, hrew, Nat.lt_ceil]
  have h2 : u ≤ dyadicPt t T m (k + 1) ↔
      Nat.ceil ((u - t) / (T - t) * (2 ^ m : ℝ)) ≤ k + 1 := by
    dsimp [dyadicPt]
    rw [← sub_le_iff_le_add', mul_div_assoc, ← div_le_iff₀ hstep, hrew, Nat.ceil_le]
  rw [Set.mem_Ioc, h1, h2, ← dyadicIdx_add_one htT hu m]; omega

private lemma tendsto_dyadicPt_nhdsWithin_Iic {t T u : ℝ} (htT : t < T) (hu : u ∈ Set.Ioc t T) :
    Tendsto (fun m : ℕ ↦ dyadicPt t T m (dyadicIdx t T m u)) atTop (𝓝[≤] u) := by
  have hmem (m : ℕ) := (mem_Ioc_dyadicPt_iff htT hu m (dyadicIdx t T m u)).mpr rfl
  have h_le (m : ℕ) : dyadicPt t T m (dyadicIdx t T m u) ≤ u := (hmem m).1.le
  have h_ge (m : ℕ) : u - (T - t) / (2 ^ m : ℝ) ≤ dyadicPt t T m (dyadicIdx t T m u) := by
    have h2 := (hmem m).2; rw [← dyadicPt_sub_dyadicPt t T m (dyadicIdx t T m u)]; linarith
  have hstep_zero : Tendsto (fun m : ℕ ↦ (T - t) / (2 ^ m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul
        (T - t)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hstep_zero) tendsto_const_nhds h_ge h_le)
    (Eventually.of_forall h_le)

/-- Dyadic left-endpoint Riemann-sum approximation of `jumpIntegralOn τ H t T ω`:
for an orderly jump sequence `τ`, `t ≤ T`, and `H · ω` left-continuous on `Set.Ioc t T`,
the left-endpoint dyadic Riemann sums converge to `jumpIntegralOn τ H t T ω`. -/
theorem tendsto_dyadicSum_jumpIntegralOn {Ω : Type*} {τ : ℕ → Ω → ℝ} {H : ℝ → Ω → ℝ}
    {t T : ℝ} {ω : Ω} (hτ : IsOrderlyJumpSeq (fun k ↦ τ k ω)) (htT : t ≤ T)
    (hH : ∀ u ∈ Set.Ioc t T, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iic u) u) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
      H (t + (k : ℝ) * (T - t) / (2 ^ m : ℝ)) ω *
        (seqCountingProcess τ (t + ((k + 1 : ℕ) : ℝ) * (T - t) / (2 ^ m : ℝ)) ω -
          seqCountingProcess τ (t + (k : ℝ) * (T - t) / (2 ^ m : ℝ)) ω))
      atTop (𝓝 (jumpIntegralOn τ H t T ω)) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · rw [jumpIntegralOn_eq_zero_of_le H hτ le_rfl]; simp
  set kT : ℕ := epochCount (fun n ↦ τ n ω) T
  have hrew (m : ℕ) :
      (∑ k ∈ Finset.range (2 ^ m), H (dyadicPt t T m k) ω *
        (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
          seqCountingProcess τ (dyadicPt t T m k) ω)) =
      ∑ n ∈ Finset.range kT, ∑ k ∈ Finset.range (2 ^ m),
        if dyadicPt t T m k < τ n ω ∧ τ n ω ≤ dyadicPt t T m (k + 1) then
          H (dyadicPt t T m k) ω else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [seqCountingProcess_sub_eq_sum_range hτ (dyadicPt_mono htT m (Nat.le_succ k))
      (dyadicPt_mem_Icc htT m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> ring
  dsimp only [dyadicPt] at hrew
  simp_rw [hrew, jumpIntegralOn_apply]
  refine tendsto_finset_sum' (Finset.range kT) fun n hn ↦ ?_
  by_cases htn : t < τ n ω
  · rw [ite_eq_left htn]
    have hnT := (add_one_le_epochCount_iff hτ n T).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
    have hτn_Ioc : τ n ω ∈ Set.Ioc t T := ⟨htn, hnT⟩
    have hinner (m : ℕ) :
        (∑ k ∈ Finset.range (2 ^ m),
          if dyadicPt t T m k < τ n ω ∧ τ n ω ≤ dyadicPt t T m (k + 1) then
            H (dyadicPt t T m k) ω else 0) =
        H (dyadicPt t T m (dyadicIdx t T m (τ n ω))) ω := by
      rw [Finset.sum_eq_single (dyadicIdx t T m (τ n ω))]
      · exact ite_eq_left ((mem_Ioc_dyadicPt_iff htT_lt hτn_Ioc m _).mpr rfl)
      · intro k _ hkne; exact ite_eq_right (mt (mem_Ioc_dyadicPt_iff htT_lt hτn_Ioc m k).mp hkne)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (dyadicIdx_lt_two_pow htT_lt hτn_Ioc m)) hnot
    dsimp only [dyadicPt] at hinner
    simp_rw [hinner]
    exact (hH (τ n ω) hτn_Ioc).tendsto.comp (tendsto_dyadicPt_nhdsWithin_Iic htT_lt hτn_Ioc)
  · rw [ite_eq_right htn]
    have hzero (m : ℕ) :
        (∑ k ∈ Finset.range (2 ^ m),
          if dyadicPt t T m k < τ n ω ∧ τ n ω ≤ dyadicPt t T m (k + 1) then
            H (dyadicPt t T m k) ω else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h ↦
        htn ((dyadicPt_mem_Icc htT m (Finset.mem_range.mp hk).le).1.trans_lt h.1)
    dsimp only [dyadicPt] at hzero
    simp_rw [hzero]; exact tendsto_const_nhds

end PathwiseJumpIntegral

section CompensatorExpectation

private def dyadicStepFun (g : ℝ → ℝ) (t T : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ m),
    (Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1))).indicator
      (fun _ ↦ g (dyadicPt t T m k)) u

private lemma dyadicStepFun_eq_of_lt (g : ℝ → ℝ) {t T u : ℝ} (htT : t < T)
    (hu : u ∈ Set.Ioc t T) (m : ℕ) :
    dyadicStepFun g t T m u = g (dyadicPt t T m (dyadicIdx t T m u)) := by
  dsimp only [dyadicStepFun]
  rw [Finset.sum_eq_single (dyadicIdx t T m u)]
  · exact Set.indicator_of_mem ((mem_Ioc_dyadicPt_iff htT hu m _).mpr rfl) _
  · intro k _ hkne; exact Set.indicator_of_notMem (mt (mem_Ioc_dyadicPt_iff htT hu m k).mp hkne) _
  · intro hnot; exact absurd (Finset.mem_range.mpr (dyadicIdx_lt_two_pow htT hu m)) hnot

private lemma abs_dyadicStepFun_le {g : ℝ → ℝ} {t T C : ℝ} (htT : t < T) (hC : 0 ≤ C)
    (hg : ∀ u ∈ Set.Icc t T, |g u| ≤ C) (m : ℕ) (u : ℝ) :
    |dyadicStepFun g t T m u| ≤ C := by
  by_cases hu : u ∈ Set.Ioc t T
  · rw [dyadicStepFun_eq_of_lt g htT hu m]
    exact hg _ (dyadicPt_mem_Icc htT.le m (dyadicIdx_lt_two_pow htT hu m).le)
  · have hz : dyadicStepFun g t T m u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
        (fun hmem ↦ hu (Ioc_dyadicPt_subset_Ioc htT.le m (Finset.mem_range.mp hk) hmem)) _
    rw [hz, abs_zero]; exact hC

private lemma setIntegral_dyadicStepFun_mul (g : ℝ → ℝ) {f : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hf : IntegrableOn f (Set.Ioc t T)) (m : ℕ) :
    ∫ u in Set.Ioc t T, dyadicStepFun g t T m u * f u =
      ∑ k ∈ Finset.range (2 ^ m),
        g (dyadicPt t T m k) *
          ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), f u := by
  have hmul : (fun u ↦ dyadicStepFun g t T m u * f u) = fun u ↦ ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1))).indicator
        (fun v ↦ g (dyadicPt t T m k) * f v) u := by
    ext u; dsimp only [dyadicStepFun]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hmem : u ∈ Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)) <;> simp [hmem]
  have hint_ind : ∀ k ∈ Finset.range (2 ^ m), IntegrableOn
      ((Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1))).indicator
        (fun v ↦ g (dyadicPt t T m k) * f v)) (Set.Ioc t T) := fun k hk ↦
    (IntegrableOn.mono_set (hf.const_mul (g (dyadicPt t T m k)))
      (Ioc_dyadicPt_subset_Ioc htT m (Finset.mem_range.mp hk))).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  rw [hmul, integral_finset_sum' _ hint_ind]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_dyadicPt_subset_Ioc htT m (Finset.mem_range.mp hk)),
      integral_const_mul]

private lemma integrableOn_mul_of_leftContinuous {g f : ℝ → ℝ} {t T C : ℝ}
    (htT : t ≤ T) (hC : 0 ≤ C) (hg_bd : ∀ u ∈ Set.Icc t T, |g u| ≤ C)
    (hg_lc : ∀ u ∈ Set.Ioc t T, ContinuousWithinAt g (Set.Iic u) u)
    (hf : IntegrableOn f (Set.Ioc t T)) :
    IntegrableOn (fun u ↦ g u * f u) (Set.Ioc t T) ∧
      Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        g (dyadicPt t T m k) *
          ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), f u)
        atTop (𝓝 (∫ u in Set.Ioc t T, g u * f u)) := by
  rcases eq_or_lt_of_le htT with rfl | htT_lt
  · simp [integrableOn_empty, dyadicPt_self]
  have hlim_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc t T)),
      Tendsto (fun m : ℕ ↦ dyadicStepFun g t T m u * f u) atTop (𝓝 (g u * f u)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    have hg_lim : Tendsto (fun m : ℕ ↦ dyadicStepFun g t T m u) atTop (𝓝 (g u)) := by
      simp_rw [dyadicStepFun_eq_of_lt g htT_lt hu]
      exact (hg_lc u hu).tendsto.comp (tendsto_dyadicPt_nhdsWithin_Iic htT_lt hu)
    exact hg_lim.mul tendsto_const_nhds
  have haesm_step (m : ℕ) :
      AEStronglyMeasurable (fun u ↦ dyadicStepFun g t T m u * f u)
        (volume.restrict (Set.Ioc t T)) :=
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.restrict.mul
      hf.aestronglyMeasurable
  have hbound_int : Integrable (fun u ↦ C * ‖f u‖) (volume.restrict (Set.Ioc t T)) :=
    hf.norm.const_mul C
  refine ⟨hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop haesm_step hlim_ae)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_bd u ⟨hu.1.le, hu.2⟩) (abs_nonneg (f u))
  · have htend := tendsto_integral_of_dominated_convergence (fun u ↦ C * ‖f u‖) haesm_step
      hbound_int (fun m ↦ ae_of_all _ fun u ↦ ?_) hlim_ae
    · simpa only [setIntegral_dyadicStepFun_mul g htT hf] using htend
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_dyadicStepFun_le htT_lt hC hg_bd m u)
        (abs_nonneg (f u))

private lemma integral_mul_sub_eq_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P]
    {N r : ℝ → Ω → ℝ} (hr : IsStochasticIntensity ℱ P N r)
    {W : Ω → ℝ} {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hW_meas : Measurable[ℱ a] W) (hW_bdd : ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * (N b ω - N a ω) ∂P =
      ∫ ω, W ω * (∫ u in Set.Ioc a b, r u ω) ∂P := by
  let M := compensatedCount N r
  have hM : Martingale M ℱ P := hr.martingale_compensatedCount
  have hD_int : Integrable (M b - M a) P := (hM.integrable b).sub (hM.integrable a)
  have hW_sm : StronglyMeasurable[ℱ a] W := hW_meas.stronglyMeasurable
  have hW_int : Integrable (fun ω ↦ W ω * (M b ω - M a ω)) P :=
    hD_int.bdd_mul (c := C) (hW_sm.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω)
  have hD_cond : P[M b - M a | ℱ a] =ᵐ[P] 0 := by
    have hMa_cond := condExp_of_stronglyMeasurable (ℱ.le a) (hM.stronglyAdapted a) (hM.integrable a)
    filter_upwards [condExp_sub (hM.integrable b) (hM.integrable a) (ℱ a),
      hM.condExp_ae_eq hab] with ω hsub hmb
    change P[M b - M a | ℱ a] ω = 0
    rw [hsub, Pi.sub_apply, hmb, hMa_cond, sub_self]
  have h1 : P[fun ω ↦ W ω * (M b ω - M a ω) | ℱ a] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hW_sm hW_int hD_int).trans ?_
    filter_upwards [hD_cond] with ω hω
    change W ω * P[M b - M a | ℱ a] ω = 0
    rw [hω, Pi.zero_apply, mul_zero]
  have hzero : ∫ ω, W ω * (M b ω - M a ω) ∂P = 0 := by
    rw [← integral_condExp (ℱ.le a), integral_congr_ae h1, Pi.zero_def, integral_zero]
  have hrew : (fun ω ↦ W ω * (M b ω - M a ω)) =
      (fun ω ↦ W ω * (N b ω - N a ω)) - (fun ω ↦ W ω * (∫ u in Set.Ioc a b, r u ω)) := by
    ext ω
    have hsub := integratedIntensity_sub_eq_setIntegral_Ioc ha hab
      (hr.integrableOn_Ioc (ha.trans hab) ω)
    simp only [Pi.sub_apply, M, compensatedCount_apply]
    rw [show (N b ω - integratedIntensity r b ω) - (N a ω - integratedIntensity r a ω) =
      (N b ω - N a ω) - (integratedIntensity r b ω - integratedIntensity r a ω) by ring, hsub]
    ring
  have hsub_eq := integral_sub
    ((hr.integrable_sub a b).bdd_mul (c := C) (hW_sm.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω))
    ((hr.integrable_setIntegral_Ioc ha hab).bdd_mul (c := C)
      (hW_sm.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω))
  have hsub_eq' : ∫ ω, W ω * (M b ω - M a ω) ∂P =
      (∫ ω, W ω * (N b ω - N a ω) ∂P) - ∫ ω, W ω * (∫ u in Set.Ioc a b, r u ω) ∂P :=
    (integral_congr_ae (ae_of_all P fun ω ↦ congrFun hrew ω)).trans hsub_eq
  rw [hzero] at hsub_eq'
  exact sub_eq_zero.mp hsub_eq'.symm

private lemma continuousWithinAt_Iic_cutoff_Ioc {H : ℝ → ℝ} {t T u : ℝ}
    (hu : u ∈ Set.Ioc 0 T)
    (hH : ∀ v ∈ Set.Ioc t T, ContinuousWithinAt H (Set.Iic v) v) :
    ContinuousWithinAt (fun s ↦ if s ∈ Set.Ioc t T then H s else 0) (Set.Iic u) u := by
  by_cases htu : t < u
  · have hu_Ioc : u ∈ Set.Ioc t T := ⟨htu, hu.2⟩
    refine (hH u hu_Ioc).congr_of_eventuallyEq ?_ (ite_eq_left hu_Ioc)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htu), self_mem_nhdsWithin]
      with s hs_gt hs_le
    exact ite_eq_left ⟨hs_gt, hs_le.trans hu.2⟩
  · have hut : u ≤ t := not_lt.mp htu
    have hnot : u ∉ Set.Ioc t T := fun (h : u ∈ Set.Ioc t T) ↦ hut.not_gt h.1
    exact continuousWithinAt_const.congr
      (fun s hs ↦ ite_eq_right fun (h : s ∈ Set.Ioc t T) ↦ (hs.trans hut).not_gt h.1)
      (ite_eq_right hnot)

/-- Integrability and compensator expectation identity for `jumpIntegralOn` with hypotheses
restricted to `Set.Ioc t T`. -/
theorem integrable_and_integral_jumpIntegralOn_eq_on_Ioc {Ω : Type*}
    {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → ℝ} {r H : ℝ → Ω → ℝ} {t T : ℝ}
    (hτ_adap : IsAdaptedStoppingSeq ℱ τ) (hτ_ord : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hr : IsStochasticIntensity ℱ P (seqCountingProcess τ) r)
    (hH_adap : ∀ u ∈ Set.Ioc t T, Measurable[ℱ u] (H u))
    (hH_bdd : ∃ C : ℝ, ∀ u ∈ Set.Ioc t T, ∀ ω, |H u ω| ≤ C)
    (hH_lc : ∀ ω, ∀ u ∈ Set.Ioc t T, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iic u) u)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Integrable (jumpIntegralOn τ H t T) P ∧
      Integrable (fun ω ↦ ∫ u in Set.Ioc t T, H u ω * r u ω) P ∧
      (∀ ω, IntegrableOn (fun u ↦ H u ω * r u ω) (Set.Ioc t T)) ∧
      ∫ ω, jumpIntegralOn τ H t T ω ∂P = ∫ ω, (∫ u in Set.Ioc t T, H u ω * r u ω) ∂P := by
  obtain ⟨C₀, hC₀⟩ := hH_bdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  let H' : ℝ → Ω → ℝ := fun u ω ↦ if u ∈ Set.Ioc t T then H u ω else 0
  have hH'_bdd : ∀ u ω, |H' u ω| ≤ C := fun u ω ↦ by
    dsimp only [H']; split_ifs with hu
    · exact (hC₀ u hu ω).trans (le_max_left _ _)
    · simpa [abs_zero] using hC_nn
  have hH'_adap : Adapted ℱ H' := fun u ↦ by
    dsimp only [H']; split_ifs with hu
    · exact hH_adap u hu
    · exact @measurable_const ℝ Ω _ (ℱ u) _
  have hH'_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ H' s ω) (Set.Iic u) u :=
    fun ω u hu ↦ continuousWithinAt_Iic_cutoff_Ioc hu (hH_lc ω)
  have hN_adap : Adapted ℱ (seqCountingProcess τ) :=
    hτ_adap.adapted_seqCountingProcess fun u ω ↦ (hτ_ord ω).exists_forall_gt u
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    H' (dyadicPt t T m k) ω * (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
      seqCountingProcess τ (dyadicPt t T m k) ω)
  let R : ℕ → Ω → ℝ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    H' (dyadicPt t T m k) ω * ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), r u ω
  have hS_meas (m : ℕ) : Measurable (S m) := Finset.measurable_sum _ fun _ _ ↦
    ((hH'_adap _).mono (ℱ.le _) le_rfl).mul
      (((hN_adap _).mono (ℱ.le _) le_rfl).sub ((hN_adap _).mono (ℱ.le _) le_rfl))
  have hS_lim (ω : Ω) : Tendsto (fun m ↦ S m ω) atTop (𝓝 (jumpIntegralOn τ H t T ω)) := by
    have hcongr_J : jumpIntegralOn τ H' t T ω = jumpIntegralOn τ H t T ω :=
      jumpIntegralOn_congr (hτ_ord ω) fun u hu ↦ ite_eq_left hu
    exact hcongr_J ▸ tendsto_dyadicSum_jumpIntegralOn (hτ_ord ω) htT
      (fun u hu ↦ hH'_lc ω u ⟨ht.trans_lt hu.1, hu.2⟩)
  have hS_bd (m : ℕ) (ω : Ω) :
      |S m ω| ≤ C * (seqCountingProcess τ T ω - seqCountingProcess τ t ω) := by
    have hterm (k : ℕ) : |H' (dyadicPt t T m k) ω *
        (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
          seqCountingProcess τ (dyadicPt t T m k) ω)| ≤
        C * (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
          seqCountingProcess τ (dyadicPt t T m k) ω) := by
      have hdiff_nn : 0 ≤ seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
          seqCountingProcess τ (dyadicPt t T m k) ω := by
        rw [seqCountingProcess_eq_epochCount (hτ_ord ω),
          seqCountingProcess_eq_epochCount (hτ_ord ω)]
        exact sub_nonneg.mpr (Nat.cast_le.mpr
          (epochCount_mono (hτ_ord ω) (dyadicPt_mono htT m (Nat.le_succ k))))
      rw [abs_mul, abs_of_nonneg hdiff_nn]; exact mul_le_mul_of_nonneg_right (hH'_bdd _ ω) hdiff_nn
    calc |S m ω|
        ≤ ∑ k ∈ Finset.range (2 ^ m), |H' (dyadicPt t T m k) ω *
            (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
              seqCountingProcess τ (dyadicPt t T m k) ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ m), C * (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
            seqCountingProcess τ (dyadicPt t T m k) ω) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = C * (seqCountingProcess τ T ω - seqCountingProcess τ t ω) := by
          rw [← Finset.mul_sum,
            Finset.sum_range_sub (fun k ↦ seqCountingProcess τ (dyadicPt t T m k) ω),
            dyadicPt_zero, dyadicPt_pow]
  have hS_dom_int := (hr.integrable_sub t T).const_mul C
  have hJ_int : Integrable (jumpIntegralOn τ H t T) P :=
    hS_dom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hS_meas m).aestronglyMeasurable) (ae_of_all P hS_lim))
      (ae_of_all P fun ω ↦ abs_jumpIntegralOn_le (hτ_ord ω) htT fun u hu ↦
        (hC₀ u hu ω).trans (le_max_left _ _))
  have hS_int_tend := tendsto_integral_of_dominated_convergence _
    (fun m ↦ (hS_meas m).aestronglyMeasurable) hS_dom_int
    (fun m ↦ ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bd m ω)
    (ae_of_all P hS_lim)
  have hR_meas (m : ℕ) : Measurable (R m) := by
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hfactor : (fun ω ↦ H' (dyadicPt t T m k) ω *
        ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), r u ω) =
        fun ω ↦ H' (dyadicPt t T m k) ω * (integratedIntensity r (dyadicPt t T m (k + 1)) ω -
          integratedIntensity r (dyadicPt t T m k) ω) :=
      funext fun ω ↦ congrArg (H' (dyadicPt t T m k) ω * ·)
        (integratedIntensity_sub_eq_setIntegral_Ioc
          (ht.trans (dyadicPt_mem_Icc htT m hk_lt.le).1) (dyadicPt_mono htT m (Nat.le_succ k))
          (hr.integrableOn_Ioc (ht.trans (dyadicPt_mem_Icc htT m (Nat.succ_le_of_lt hk_lt)).1)
            ω)).symm
    rw [hfactor]
    exact ((hH'_adap _).mono (ℱ.le _) le_rfl).mul
      (((hr.adapted_integratedIntensity _).mono (ℱ.le _) le_rfl).sub
        ((hr.adapted_integratedIntensity _).mono (ℱ.le _) le_rfl))
  have hR_path (ω : Ω) : IntegrableOn (fun u ↦ H u ω * r u ω) (Set.Ioc t T) ∧
      Tendsto (fun m ↦ R m ω) atTop (𝓝 (∫ u in Set.Ioc t T, H u ω * r u ω)) := by
    obtain ⟨hint_ω, htend_ω⟩ := integrableOn_mul_of_leftContinuous htT hC_nn
      (fun u hu ↦ hH'_bdd u ω) (fun u hu ↦ hH'_lc ω u ⟨ht.trans_lt hu.1, hu.2⟩)
      (hr.integrableOn_Ioc_of_nonneg ht htT ω)
    have hcongr_val : ∫ u in Set.Ioc t T, H' u ω * r u ω = ∫ u in Set.Ioc t T, H u ω * r u ω :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by dsimp only [H']; rw [ite_eq_left hu]
    exact ⟨hint_ω.congr_fun (fun u hu ↦ by dsimp only [H']; rw [ite_eq_left hu])
      measurableSet_Ioc, hcongr_val ▸ htend_ω⟩
  have hR_bd (m : ℕ) (ω : Ω) : |R m ω| ≤ C * ∫ u in Set.Ioc t T, r u ω := by
    let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1))
    have hterm : ∀ k ∈ Finset.range (2 ^ m),
        |H' (dyadicPt t T m k) ω * ∫ u in I k, r u ω| ≤ C * ∫ u in I k, r u ω := fun k hk ↦ by
      have ha_nn := ht.trans (dyadicPt_mem_Icc htT m (Finset.mem_range.mp hk).le).1
      have hint_nn : 0 ≤ ∫ u in I k, r u ω :=
        setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hr.nonneg (ha_nn.trans hu.1.le) ω
      rw [abs_mul, abs_of_nonneg hint_nn]; exact mul_le_mul_of_nonneg_right (hH'_bdd _ ω) hint_nn
    have hsum_r : ∑ k ∈ Finset.range (2 ^ m), ∫ u in I k, r u ω = ∫ u in Set.Ioc t T, r u ω := by
      rcases eq_or_lt_of_le htT with rfl | htT_lt
      · simp [I, dyadicPt_self]
      · have hstep := (setIntegral_dyadicStepFun_mul (fun _ ↦ 1) htT
          (hr.integrableOn_Ioc_of_nonneg ht htT ω) m).symm
        simp_rw [one_mul] at hstep
        refine hstep.trans (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
        rw [dyadicStepFun_eq_of_lt _ htT_lt hu, one_mul]
    calc |R m ω|
        ≤ ∑ k ∈ Finset.range (2 ^ m), |H' (dyadicPt t T m k) ω * ∫ u in I k, r u ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ m), C * ∫ u in I k, r u ω := Finset.sum_le_sum hterm
      _ = C * ∫ u in Set.Ioc t T, r u ω := by rw [← Finset.mul_sum, hsum_r]
  have hR_dom_int := (hr.integrable_setIntegral_Ioc ht htT).const_mul C
  have hI_int : Integrable (fun ω ↦ ∫ u in Set.Ioc t T, H u ω * r u ω) P := by
    refine hR_dom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hR_meas m).aestronglyMeasurable) (ae_of_all P fun ω ↦ (hR_path ω).2))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ u in Set.Ioc t T, H u ω * r u ω|
        ≤ ∫ u in Set.Ioc t T, |H u ω * r u ω| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Ioc t T, C * r u ω := by
          refine setIntegral_mono_on (hR_path ω).1.abs
            ((hr.integrableOn_Ioc_of_nonneg ht htT ω).const_mul C) measurableSet_Ioc
            fun u hu ↦ ?_
          have hr_nn := hr.nonneg (ht.trans hu.1.le) ω
          rw [abs_mul, abs_of_nonneg hr_nn]
          exact mul_le_mul_of_nonneg_right ((hC₀ u hu ω).trans (le_max_left _ _)) hr_nn
      _ = C * ∫ u in Set.Ioc t T, r u ω := integral_const_mul C _
  have hR_int_tend := tendsto_integral_of_dominated_convergence _
    (fun m ↦ (hR_meas m).aestronglyMeasurable) hR_dom_int
    (fun m ↦ ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_bd m ω)
    (ae_of_all P fun ω ↦ (hR_path ω).2)
  have hSR_eq (m : ℕ) : ∫ ω, S m ω ∂P = ∫ ω, R m ω ∂P := by
    have hS_term : ∀ k ∈ Finset.range (2 ^ m), Integrable (fun ω ↦
        H' (dyadicPt t T m k) ω * (seqCountingProcess τ (dyadicPt t T m (k + 1)) ω -
          seqCountingProcess τ (dyadicPt t T m k) ω)) P :=
      fun k _ ↦ (hr.integrable_sub _ _).bdd_mul (c := C)
        ((hH'_adap _).mono (ℱ.le _) le_rfl).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hH'_bdd _ ω)
    have hR_term : ∀ k ∈ Finset.range (2 ^ m), Integrable (fun ω ↦
        H' (dyadicPt t T m k) ω *
          ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), r u ω) P :=
      fun k hk ↦ (hr.integrable_setIntegral_Ioc
        (ht.trans (dyadicPt_mem_Icc htT m (Finset.mem_range.mp hk).le).1)
        (dyadicPt_mono htT m (Nat.le_succ k))).bdd_mul (c := C)
        ((hH'_adap _).mono (ℱ.le _) le_rfl).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hH'_bdd _ ω)
    dsimp only [S, R]
    rw [integral_finset_sum' _ hS_term, integral_finset_sum' _ hR_term]
    refine Finset.sum_congr rfl fun k hk ↦ integral_mul_sub_eq_of_martingale hr
      (ht.trans (dyadicPt_mem_Icc htT m (Finset.mem_range.mp hk).le).1)
      (dyadicPt_mono htT m (Nat.le_succ k)) (hH'_adap _) (fun ω ↦ hH'_bdd _ ω)
  simp_rw [hSR_eq] at hS_int_tend
  exact ⟨hJ_int, hI_int, fun ω ↦ (hR_path ω).1, tendsto_nhds_unique hS_int_tend hR_int_tend⟩

/-- `P`-integrability of `jumpIntegralOn τ H t T` for an orderly adapted counting process `τ`
with stochastic intensity `r` and bounded adapted left-continuous integrand `H`. -/
theorem integrable_jumpIntegralOn_of_isStochasticIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → ℝ}
    {r H : ℝ → Ω → ℝ} {t T : ℝ} (hτ_adap : IsAdaptedStoppingSeq ℱ τ)
    (hτ_ord : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hr : IsStochasticIntensity ℱ P (seqCountingProcess τ) r)
    (hH_adap : Adapted ℱ (fun u ω ↦ H u ω)) (hH_bdd : ∃ C : ℝ, ∀ u ω, |H u ω| ≤ C)
    (hH_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iic u) u)
    (ht : 0 ≤ t) (htT : t ≤ T) : Integrable (jumpIntegralOn τ H t T) P :=
  (integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ_adap hτ_ord hr
    (fun u _ ↦ hH_adap u) (let ⟨C, hC⟩ := hH_bdd; ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ hH_lc ω u ⟨ht.trans_lt hu.1, hu.2⟩) ht htT).1

/-- Martingale compensator expectation identity for `jumpIntegralOn`:
`∫ ω, jumpIntegralOn τ H t T ω ∂P = ∫ ω, (∫ u in Set.Ioc t T, H u ω * r u ω) ∂P`
for an orderly adapted counting process `τ` with stochastic intensity `r` and an adapted,
uniformly bounded, left-continuous integrand `H`. -/
theorem integral_jumpIntegralOn_eq_of_isStochasticIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → ℝ}
    {r H : ℝ → Ω → ℝ} {t T : ℝ} (hτ_adap : IsAdaptedStoppingSeq ℱ τ)
    (hτ_ord : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hr : IsStochasticIntensity ℱ P (seqCountingProcess τ) r)
    (hH_adap : Adapted ℱ (fun u ω ↦ H u ω)) (hH_bdd : ∃ C : ℝ, ∀ u ω, |H u ω| ≤ C)
    (hH_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iic u) u)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω, jumpIntegralOn τ H t T ω ∂P = ∫ ω, (∫ u in Set.Ioc t T, H u ω * r u ω) ∂P :=
  (integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ_adap hτ_ord hr
    (fun u _ ↦ hH_adap u) (let ⟨C, hC⟩ := hH_bdd; ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ hH_lc ω u ⟨ht.trans_lt hu.1, hu.2⟩) ht htT).2.2.2

end CompensatorExpectation

section PiecewiseDynkinAndHJB

private lemma intervalIntegral_dU_of_const_Ioo {S : Type*} {Y : ℝ → S}
    {U dU : ℝ → S → ℝ} {t a b T : ℝ} (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T))
    {y₀ : S} (hY_eq : ∀ u ∈ Set.Ioo a b, Y u = y₀) :
    IntervalIntegrable (fun u ↦ dU u (Y u)) volume a b ∧
      ∫ u in a..b, dU u (Y u) = U b y₀ - U a y₀ := by
  have hint_y₀ : IntervalIntegrable (fun u ↦ dU u y₀) volume a b :=
    ((hdU_cont y₀).mono (Set.Icc_subset_Icc hta hbT)).intervalIntegrable_of_Icc hab
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → dU u (Y u) = dU u y₀ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with u hub hu_mem
    rw [Set.uIoc_of_le hab] at hu_mem; rw [hY_eq u ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hub⟩]
  exact ⟨hint_y₀.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ h m ↦ (h m).symm)),
    (intervalIntegral.integral_congr_ae hae).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ U s y₀) (f' := fun u ↦ dU u y₀)
        (fun u hu ↦ hU_deriv y₀ u (Set.Icc_subset_Icc hta hbT (Set.uIcc_of_le hab ▸ hu)))
        hint_y₀)⟩

private lemma Y_eq_and_YLeft_eq_of_no_jump_Ioo {Ω E S : Type*}
    {τ : E → ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → S} {t a b T : ℝ} {ω : Ω}
    (hta : t ≤ a) (hab : a < b) (hbT : b ≤ T)
    (hY_const : ∀ u v, t ≤ u → u ≤ v → v ≤ T → (∀ e n, τ e n ω ∉ Set.Ioc u v) → Y v ω = Y u ω)
    (hY_left : ∀ v ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, v - δ < u → u < v → Y u ω = YLeft v ω)
    (hno : ∀ e n, τ e n ω ∉ Set.Ioo a b) :
    (∀ u ∈ Set.Ioo a b, Y u ω = Y a ω) ∧ YLeft b ω = Y a ω := by
  have hY_Ico : ∀ u ∈ Set.Ico a b, Y u ω = Y a ω := fun u hu ↦
    hY_const a u hta hu.1 (hu.2.le.trans hbT) fun e n hmem ↦ hno e n ⟨hmem.1, hmem.2.trans_lt hu.2⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hY_left b ⟨hta.trans_lt hab, hbT⟩
  set u₀ : ℝ := max a (b - δ / 2)
  have hu₀_lt : u₀ < b := max_lt hab (sub_lt_self b (half_pos hδ_pos))
  exact ⟨fun u hu ↦ hY_Ico u ⟨hu.1.le, hu.2⟩,
    (hδ u₀ (lt_of_lt_of_le (sub_lt_sub_left (half_lt_self hδ_pos) b) (le_max_right _ _))
      hu₀_lt).symm.trans (hY_Ico u₀ ⟨le_max_left _ _, hu₀_lt⟩)⟩

private def pairEmb {E : Type*} (e : E) : ℕ ↪ E × ℕ :=
  ⟨Prod.mk e, fun _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma activeJumpPairs_disj {Ω E : Type*} [Fintype E] (τ : E → ℕ → Ω → ℝ)
    (t s : ℝ) (ω : Ω) :
    (↑(Finset.univ : Finset E) : Set E).PairwiseDisjoint (fun e ↦
      ((Finset.range (epochCount (fun k ↦ τ e k ω) s)).filter (fun n ↦ t < τ e n ω)).map
        (pairEmb e)) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    rw [Finset.mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
    exact hne (congrArg Prod.fst heq).symm

private def activeJumpPairs {Ω E : Type*} [Fintype E] (τ : E → ℕ → Ω → ℝ)
    (t s : ℝ) (ω : Ω) : Finset (E × ℕ) :=
  Finset.univ.disjiUnion _ (activeJumpPairs_disj τ t s ω)

private lemma mem_activeJumpPairs_iff {Ω E : Type*} [Fintype E] (τ : E → ℕ → Ω → ℝ)
    {t s : ℝ} {ω : Ω} (hτ_ord : ∀ e, IsOrderlyJumpSeq (fun n ↦ τ e n ω)) (p : E × ℕ) :
    p ∈ activeJumpPairs τ t s ω ↔ τ p.1 p.2 ω ∈ Set.Ioc t s := by
  rcases p with ⟨e, n⟩
  rw [activeJumpPairs, Finset.mem_disjiUnion]
  simp only [Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
    pairEmb, Set.mem_Ioc]
  exact ⟨fun ⟨e', k, ⟨hk, htk⟩, heq⟩ ↦ let ⟨rfl, rfl⟩ := Prod.mk.inj heq
      ⟨htk, (add_one_le_epochCount_iff (hτ_ord e') k s).mp hk⟩,
    fun ⟨htn, hns⟩ ↦ ⟨e, n, ⟨(add_one_le_epochCount_iff (hτ_ord e) n s).mpr hns, htn⟩, rfl⟩⟩

private lemma piecewiseConstant_jump_dynkin_aux {Ω E S : Type*} [Fintype E]
    {τ : E → ℕ → Ω → ℝ} {jumpState : E → S → S} {Y YLeft : ℝ → Ω → S}
    {U dU : ℝ → S → ℝ} {t T : ℝ} {ω : Ω} (_htT : t ≤ T)
    (hτ_ord : ∀ e, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hτ_disj : Pairwise (fun e₁ e₂ ↦
      ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω))
    (hY_const : ∀ a b, t ≤ a → a ≤ b → b ≤ T →
      (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jump : ∀ e n, τ e n ω ∈ Set.Ioc t T →
      Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω))
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T)) :
    ∀ M : ℕ, ∀ T' ∈ Set.Icc t T, (activeJumpPairs τ t T' ω).card = M →
      IntervalIntegrable (fun u ↦ dU u (Y u ω)) volume t T' ∧
      U T' (Y T' ω) - U t (Y t ω) =
        (∫ u in t..T', dU u (Y u ω)) +
          ∑ p ∈ activeJumpPairs τ t T' ω,
            (U (τ p.1 p.2 ω) (jumpState p.1 (YLeft (τ p.1 p.2 ω) ω)) -
              U (τ p.1 p.2 ω) (YLeft (τ p.1 p.2 ω) ω)) := by
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro T' hT' hcard; classical
    rcases eq_or_ne M 0 with rfl | hM_ne
    · have hemp : activeJumpPairs τ t T' ω = ∅ := Finset.card_eq_zero.mp hcard
      have hno : ∀ e n, τ e n ω ∉ Set.Ioc t T' := fun e n hmem ↦
        Finset.notMem_empty _ (hemp ▸ (mem_activeJumpPairs_iff τ hτ_ord (e, n)).mpr hmem)
      obtain ⟨hint, hint_eq⟩ := intervalIntegral_dU_of_const_Ioo le_rfl hT'.1 hT'.2 hU_deriv
        hdU_cont fun u hu ↦ hY_const t u le_rfl hu.1.le (hu.2.le.trans hT'.2) fun e n hmem ↦
          hno e n ⟨hmem.1, hmem.2.trans hu.2.le⟩
      rw [hemp, Finset.sum_empty, add_zero, hY_const t T' le_rfl hT'.1 hT'.2 hno]
      exact ⟨hint, hint_eq.symm⟩
    · have hne_J : (activeJumpPairs τ t T' ω).Nonempty :=
        Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hM_ne)
      let time : E × ℕ → ℝ := fun p ↦ τ p.1 p.2 ω
      have hinj : Set.InjOn time (activeJumpPairs τ t T' ω) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [Finset.mem_coe, mem_activeJumpPairs_iff τ hτ_ord] at hp₁ hp₂
        rcases eq_or_ne p₁.1 p₂.1 with he | hne
        · have hn := (hτ_ord p₁.1).strictMono.injective (by simpa [time, he] using heq)
          ext <;> assumption
        · exact absurd heq (hτ_disj hne p₁.2 p₂.2 ⟨hp₁.1, hp₁.2.trans hT'.2⟩)
      have hne_S : ((activeJumpPairs τ t T' ω).image time).Nonempty := hne_J.image time
      set s : ℝ := ((activeJumpPairs τ t T' ω).image time).max' hne_S
      obtain ⟨p_max, hp_max_mem, hp_max_eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem ((activeJumpPairs τ t T' ω).image time) hne_S)
      have hs_eq : s = time p_max := hp_max_eq.symm
      have hs_Ioc : s ∈ Set.Ioc t T' :=
        hs_eq ▸ (mem_activeJumpPairs_iff τ hτ_ord p_max).mp hp_max_mem
      have hs_IocT : s ∈ Set.Ioc t T := ⟨hs_Ioc.1, hs_Ioc.2.trans hT'.2⟩
      have hno_sT' : ∀ e n, τ e n ω ∉ Set.Ioc s T' := fun e n hmem ↦
        (Finset.le_max' _ _ (Finset.mem_image_of_mem time
          ((mem_activeJumpPairs_iff τ hτ_ord (e, n)).mpr
            ⟨hs_Ioc.1.trans hmem.1, hmem.2⟩))).not_gt hmem.1
      have hYT'_s : Y T' ω = Y s ω := hY_const s T' hs_Ioc.1.le hs_Ioc.2 hT'.2 hno_sT'
      obtain ⟨hint_sT', hval_sT'⟩ := intervalIntegral_dU_of_const_Ioo hs_Ioc.1.le hs_Ioc.2 hT'.2
        hU_deriv hdU_cont fun u hu ↦ hY_const s u hs_Ioc.1.le hu.1.le (hu.2.le.trans hT'.2)
          fun e n hmem ↦ hno_sT' e n ⟨hmem.1, hmem.2.trans hu.2.le⟩
      have hYs_jump : Y s ω = jumpState p_max.1 (YLeft s ω) := by
        have hp_mem : τ p_max.1 p_max.2 ω ∈ Set.Ioc t T := by
          change time p_max ∈ Set.Ioc t T; rw [← hs_eq]; exact hs_IocT
        rw [hs_eq]; exact hY_jump p_max.1 p_max.2 hp_mem
      let J_lt : Finset (E × ℕ) := (activeJumpPairs τ t T' ω).erase p_max
      have hJ_lt_iff (p : E × ℕ) : p ∈ J_lt ↔ τ p.1 p.2 ω ∈ Set.Ioo t s := by
        rw [Finset.mem_erase, mem_activeJumpPairs_iff τ hτ_ord]
        exact ⟨fun ⟨hpne, hmem⟩ ↦ ⟨hmem.1, lt_of_le_of_ne (Finset.le_max' _ _
            (Finset.mem_image_of_mem time ((mem_activeJumpPairs_iff τ hτ_ord p).mpr hmem)))
            fun heq ↦ hpne (hinj ((mem_activeJumpPairs_iff τ hτ_ord p).mpr hmem)
              hp_max_mem (heq.trans hp_max_eq.symm))⟩,
          fun ⟨htp, hps⟩ ↦ ⟨fun heq ↦ hps.ne (heq ▸ hp_max_eq), ⟨htp, hps.le.trans hs_Ioc.2⟩⟩⟩
      let φ : E × ℕ → ℝ := fun p ↦
        U (τ p.1 p.2 ω) (jumpState p.1 (YLeft (τ p.1 p.2 ω) ω)) -
          U (τ p.1 p.2 ω) (YLeft (τ p.1 p.2 ω) ω)
      have hsum_split : (∑ p ∈ activeJumpPairs τ t T' ω, φ p) =
          (∑ p ∈ J_lt, φ p) + (U s (jumpState p_max.1 (YLeft s ω)) - U s (YLeft s ω)) := by
        dsimp only [J_lt, φ]; rw [← Finset.sum_erase_add _ _ hp_max_mem, hs_eq]
      rcases eq_or_ne J_lt.card 0 with hJ0 | hJne0
      · have hJ_emp : J_lt = ∅ := Finset.card_eq_zero.mp hJ0
        obtain ⟨hY_ts_Ioo, hYLeft_s⟩ := Y_eq_and_YLeft_eq_of_no_jump_Ioo
          le_rfl hs_Ioc.1 hs_IocT.2 hY_const hY_left fun e n hmem ↦
            Finset.notMem_empty _ (hJ_emp ▸ (hJ_lt_iff (e, n)).mpr hmem)
        obtain ⟨hint_ts, hval_ts⟩ := intervalIntegral_dU_of_const_Ioo
          le_rfl hs_Ioc.1.le hs_IocT.2 hU_deriv hdU_cont hY_ts_Ioo
        refine ⟨hint_ts.trans hint_sT', ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_ts hint_sT', hval_ts, hval_sT',
          hsum_split, hJ_emp, Finset.sum_empty, zero_add, hYT'_s, hYs_jump, hYLeft_s]; ring
      · have hne_Jlt : J_lt.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hJne0)
        have hne_S' : (J_lt.image time).Nonempty := hne_Jlt.image time
        set s' : ℝ := (J_lt.image time).max' hne_S'
        obtain ⟨p', hp'_mem, hp'_eq⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (J_lt.image time) hne_S')
        have hs'_eq : s' = time p' := hp'_eq.symm
        have hs'_Ioo : s' ∈ Set.Ioo t s := hs'_eq ▸ (hJ_lt_iff p').mp hp'_mem
        have hno_s's : ∀ e n, τ e n ω ∉ Set.Ioo s' s := fun e n hmem ↦
          (Finset.le_max' _ _ (Finset.mem_image_of_mem time
            ((hJ_lt_iff (e, n)).mpr ⟨hs'_Ioo.1.trans hmem.1, hmem.2⟩))).not_gt hmem.1
        obtain ⟨hY_s's_Ioo, hYLeft_s⟩ := Y_eq_and_YLeft_eq_of_no_jump_Ioo
          hs'_Ioo.1.le hs'_Ioo.2 hs_IocT.2 hY_const hY_left hno_s's
        obtain ⟨hint_s's, hval_s's⟩ := intervalIntegral_dU_of_const_Ioo
          hs'_Ioo.1.le hs'_Ioo.2.le hs_IocT.2 hU_deriv hdU_cont hY_s's_Ioo
        have hJs'_eq : activeJumpPairs τ t s' ω = J_lt := by
          ext p; rw [mem_activeJumpPairs_iff τ hτ_ord, hJ_lt_iff]
          exact ⟨fun hp ↦ ⟨hp.1, hp.2.trans_lt hs'_Ioo.2⟩, fun hp ↦ ⟨hp.1, Finset.le_max' _ _
            (Finset.mem_image_of_mem time ((hJ_lt_iff p).mpr hp))⟩⟩
        obtain ⟨hint_ts', hval_ts'⟩ := ih J_lt.card
          (hcard ▸ Finset.card_erase_lt_of_mem hp_max_mem) s'
          ⟨hs'_Ioo.1.le, hs'_Ioo.2.le.trans hs_IocT.2⟩ (by rw [hJs'_eq])
        rw [hJs'_eq] at hval_ts'
        refine ⟨(hint_ts'.trans hint_s's).trans hint_sT', ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ts'.trans hint_s's) hint_sT',
          ← intervalIntegral.integral_add_adjacent_intervals hint_ts' hint_s's, hval_s's, hval_sT',
          hsum_split, hYT'_s, hYs_jump, hYLeft_s]; linarith [hval_ts']

/-- **Pathwise piecewise-constant jump Dynkin identity**: for a piecewise-constant càdlàg
process `Y` with left-limit process `YLeft` driven by finite pairwise-disjoint orderly jump
channels `τ : E → ℕ → Ω → ℝ` and jump maps `jumpState : E → S → S`, and any `U : ℝ → S → ℝ`
differentiable in time with continuous derivative `dU` on `[t, T]`,
`U T (Y T ω) - U t (Y t ω) = (∫ u in t..T, dU u (Y u ω)) + ∑ e, jumpIntegralOn (τ e) ...`. -/
theorem piecewiseConstant_jump_dynkin_pathwise {Ω E S : Type*} [Fintype E]
    {τ : E → ℕ → Ω → ℝ} {jumpState : E → S → S} {Y YLeft : ℝ → Ω → S}
    {U dU : ℝ → S → ℝ} {t T : ℝ} {ω : Ω} (htT : t ≤ T)
    (hτ_ord : ∀ e, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hτ_disj : Pairwise (fun e₁ e₂ ↦ ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω))
    (hY_const : ∀ a b, t ≤ a → a ≤ b → b ≤ T → (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jump : ∀ e n, τ e n ω ∈ Set.Ioc t T → Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω))
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T)) :
    U T (Y T ω) - U t (Y t ω) = (∫ u in t..T, dU u (Y u ω)) +
      ∑ e : E, jumpIntegralOn (τ e)
        (fun u ω' ↦ U u (jumpState e (YLeft u ω')) - U u (YLeft u ω')) t T ω := by
  obtain ⟨_, hdyn⟩ := piecewiseConstant_jump_dynkin_aux htT hτ_ord hτ_disj hY_const hY_left
    hY_jump hU_deriv hdU_cont (activeJumpPairs τ t T ω).card T (right_mem_Icc.mpr htT) rfl
  refine hdyn.trans (congrArg _ ?_)
  rw [activeJumpPairs, Finset.sum_disjiUnion]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [Finset.sum_map, pairEmb, Finset.sum_filter, jumpIntegralOn_apply]; rfl

private lemma YLeft_locally_const_left_and_ae_eq {Ω E S : Type*} [Finite E]
    {τ : E → ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → S} {t T : ℝ} {ω : Ω}
    (hτ_ord : ∀ e, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hY_const : ∀ a b, t ≤ a → a ≤ b → b ≤ T →
      (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω) :
    (∀ u ∈ Set.Ioc t T, ∃ δ > 0, ∀ s, u - δ < s → s ≤ u → YLeft s ω = YLeft u ω) ∧
      (∀ᵐ u ∂(volume.restrict (Set.Ioc t T)), Y u ω = YLeft u ω) := by
  have := Fintype.ofFinite E
  let S_jump : Finset ℝ := (activeJumpPairs τ t T ω).image (fun p ↦ τ p.1 p.2 ω)
  have hjump_mem (u : ℝ) (hu : u ∈ Set.Ioc t T) : u ∈ S_jump ↔ ∃ e n, τ e n ω = u := by
    simp only [S_jump, Finset.mem_image, mem_activeJumpPairs_iff τ hτ_ord, Prod.exists]
    exact ⟨fun ⟨e, n, _, heq⟩ ↦ ⟨e, n, heq⟩, fun ⟨e, n, heq⟩ ↦ ⟨e, n, heq ▸ hu, heq⟩⟩
  have hloc : ∀ u ∈ Set.Ioc t T, ∃ δ > 0, ∀ s, u - δ < s → s ≤ u → YLeft s ω = YLeft u ω := by
    intro u hu
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hY_left u hu
    refine ⟨min δ₁ (u - t), lt_min hδ₁_pos (sub_pos.mpr hu.1), fun s hsu_gt hsu_le ↦ ?_⟩
    rcases eq_or_lt_of_le hsu_le with rfl | hsu_lt
    · rfl
    · have hts : t < s := by linarith [min_le_right δ₁ (u - t)]
      obtain ⟨δs, hδs_pos, hδs⟩ := hY_left s ⟨hts, hsu_lt.le.trans hu.2⟩
      have huδ₁_lt : u - δ₁ < s := by linarith [min_le_left δ₁ (u - t)]
      let v : ℝ := (max (u - δ₁) (s - δs) + s) / 2
      have hm_lt : max (u - δ₁) (s - δs) < s := max_lt huδ₁_lt (sub_lt_self s hδs_pos)
      have hmv : max (u - δ₁) (s - δs) < v := by dsimp only [v]; linarith
      have hvs : v < s := by dsimp only [v]; linarith
      exact (hδs v ((le_max_right _ _).trans_lt hmv) hvs).symm.trans
        (hδ₁ v ((le_max_left _ _).trans_lt hmv) (hvs.trans hsu_lt))
  refine ⟨hloc, ?_⟩
  have hae_not : ∀ᵐ u ∂(volume.restrict (Set.Ioc t T)), u ∉ (S_jump : Set ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (S_jump.finite_toSet.measure_zero volume)] with u hu _
    exact hu
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_not] with u hu hu_not
  have hno_u : ∀ e n, τ e n ω ≠ u := fun e n heq ↦ hu_not ((hjump_mem u hu).mpr ⟨e, n, heq⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hY_left u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.isOpen_iff.mp S_jump.finite_toSet.isClosed.isOpen_compl u hu_not
  let m : ℝ := max t (max (u - δ₁) (u - δ₂))
  have hm_lt : m < u := max_lt hu.1 (max_lt (sub_lt_self u hδ₁_pos) (sub_lt_self u hδ₂_pos))
  let v : ℝ := (m + u) / 2
  have hmv : m < v := by dsimp only [v]; linarith
  have hvu : v < u := by dsimp only [v]; linarith
  have htv : t < v := (le_max_left _ _).trans_lt hmv
  have hv_δ₂ : u - δ₂ < v := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hmv
  refine (hY_const v u htv.le hvu.le hu.2 fun e n hmem ↦ ?_).trans
    (hδ₁ v (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmv) hvu)
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · exact hno_u e n heq
  · have hdist : dist (τ e n ω) u < δ₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]; linarith [hmem.1]
    exact hδ₂ hdist ((hjump_mem (τ e n ω) ⟨htv.trans hmem.1, hmem.2.trans hu.2⟩).mpr ⟨e, n, rfl⟩)

private lemma continuousWithinAt_Iic_comp_YLeft {Ω E S : Type*} [Finite E]
    {τ : E → ℕ → Ω → ℝ} {Y YLeft : ℝ → Ω → S} {f : ℝ → S → ℝ} {t T : ℝ} {ω : Ω}
    (hτ_ord : ∀ e, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hY_const : ∀ a b, t ≤ a → a ≤ b → b ≤ T →
      (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hf_cont : ∀ y, ContinuousOn (fun u ↦ f u y) (Set.Icc t T)) :
    ∀ u ∈ Set.Ioc t T, ContinuousWithinAt (fun s ↦ f s (YLeft s ω)) (Set.Iic u) u := by
  have hloc := (YLeft_locally_const_left_and_ae_eq hτ_ord hY_const hY_left).1
  intro u hu; obtain ⟨δ, hδ_pos, hδ⟩ := hloc u hu
  have hcont_u : ContinuousWithinAt (fun s ↦ f s (YLeft u ω)) (Set.Iic u) u :=
    ((hf_cont (YLeft u ω)) u ⟨hu.1.le, hu.2⟩).mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu.1), self_mem_nhdsWithin]
        with s hts hsu
      exact ⟨hts.le, hsu.trans hu.2⟩))
  refine hcont_u.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self u hδ_pos)),
    self_mem_nhdsWithin] with s hs_gt hs_le
  exact congrArg (f s) (hδ s hs_gt hs_le)

private lemma controlledJump_hjb_gap_identity {Ω E S : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype E] [MeasurableSpace S]
    {τ : E → ℕ → Ω → ℝ} {r reward : E → ℝ → Ω → ℝ} {jumpState : E → S → S}
    {Y YLeft : ℝ → Ω → S} {U dU : ℝ → S → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hτ_adap : ∀ e, IsAdaptedStoppingSeq ℱ (τ e))
    (hτ_ord : ∀ e ω, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hτ_disj : ∀ ω, Pairwise (fun e₁ e₂ ↦ ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω))
    (hr : ∀ e, IsStochasticIntensity ℱ P (seqCountingProcess (τ e)) (r e))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, t ≤ a → a ≤ b → b ≤ T → (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jump : ∀ ω e n, τ e n ω ∈ Set.Ioc t T → Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω))
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T))
    (hU_meas : ∀ u ∈ Set.Icc t T, Measurable (U u))
    (hdU_meas : ∀ u ∈ Set.Icc t T, Measurable (dU u))
    (hjump_meas : ∀ e, Measurable (jumpState e))
    (hU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |U u y| ≤ C)
    (hdU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |dU u y| ≤ C) (hU_term : ∀ y, U T y = 0)
    (hrew_adap : ∀ e, Adapted ℱ (reward e)) (hrew_bdd : ∃ C : ℝ, ∀ e u ω, |reward e u ω| ≤ C)
    (hrew_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ reward e s ω) (Set.Iic u) u) :
    (∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P) - (∫ ω, U t (Y t ω) ∂P) =
      ∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω) + ∑ e : E,
        r e u ω * (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω)) ∂P := by
  classical
  obtain ⟨CU₀, hCU₀⟩ := hU_bdd; let CU : ℝ := max CU₀ 0
  have hCU : ∀ u ∈ Set.Icc t T, ∀ y, |U u y| ≤ CU :=
    fun u hu y ↦ (hCU₀ u hu y).trans (le_max_left _ _)
  obtain ⟨CdU₀, hCdU₀⟩ := hdU_bdd; let CdU : ℝ := max CdU₀ 0
  have hCdU_nn : 0 ≤ CdU := le_max_right _ _
  have hCdU : ∀ u ∈ Set.Icc t T, ∀ y, |dU u y| ≤ CdU :=
    fun u hu y ↦ (hCdU₀ u hu y).trans (le_max_left _ _)
  have hU_cont (y : S) : ContinuousOn (fun u ↦ U u y) (Set.Icc t T) :=
    fun u hu ↦ (hU_deriv y u hu).continuousAt.continuousWithinAt
  let ΔU : E → ℝ → Ω → ℝ := fun e u ω ↦ U u (jumpState e (YLeft u ω)) - U u (YLeft u ω)
  have hΔU_prop (e : E) :=
    integrable_and_integral_jumpIntegralOn_eq_on_Ioc (hτ_adap e) (hτ_ord e) (hr e)
      (fun u hu ↦ ((hU_meas u ⟨hu.1.le, hu.2⟩).comp ((hjump_meas e).comp (hYLeft_adap u))).sub
        ((hU_meas u ⟨hu.1.le, hu.2⟩).comp (hYLeft_adap u)))
      ⟨2 * CU, fun u hu ω ↦ (abs_sub (U u (jumpState e (YLeft u ω))) (U u (YLeft u ω))).trans
        ((add_le_add (hCU u ⟨hu.1.le, hu.2⟩ _) (hCU u ⟨hu.1.le, hu.2⟩ _)).trans_eq (by ring))⟩
      (fun ω u hu ↦ (continuousWithinAt_Iic_comp_YLeft (hτ_ord · ω) (hY_const ω) (hY_left ω)
        (fun y ↦ hU_cont (jumpState e y)) u hu).sub
        (continuousWithinAt_Iic_comp_YLeft (hτ_ord · ω) (hY_const ω) (hY_left ω)
          hU_cont u hu)) ht htT
  obtain ⟨Cr, hCr⟩ := hrew_bdd
  have hrew_prop (e : E) :=
    integrable_and_integral_jumpIntegralOn_eq_on_Ioc (hτ_adap e) (hτ_ord e) (hr e)
      (fun u _ ↦ hrew_adap e u) ⟨Cr, fun u _ ω ↦ hCr e u ω⟩
      (fun ω u hu ↦ hrew_lc e ω u ⟨ht.trans_lt hu.1, hu.2⟩) ht htT
  have hdU_path (ω : Ω) : IntegrableOn (fun u ↦ dU u (YLeft u ω)) (Set.Ioc t T) ∧
      Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        dU (dyadicPt t T m k) (YLeft (dyadicPt t T m k) ω) *
          ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), (1 : ℝ))
        atTop (𝓝 (∫ u in Set.Ioc t T, dU u (YLeft u ω))) := by
    obtain ⟨h1, h2⟩ := integrableOn_mul_of_leftContinuous htT hCdU_nn (fun u hu ↦ hCdU u hu _)
      (continuousWithinAt_Iic_comp_YLeft (hτ_ord · ω) (hY_const ω) (hY_left ω) hdU_cont)
      (integrableOn_const measure_Ioc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc t T))
    simp only [mul_one] at h1 h2; exact ⟨h1, h2⟩
  have hdU_meas_int (m : ℕ) : Measurable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
      dU (dyadicPt t T m k) (YLeft (dyadicPt t T m k) ω) *
        ∫ u in Set.Ioc (dyadicPt t T m k) (dyadicPt t T m (k + 1)), (1 : ℝ)) :=
    Finset.measurable_sum _ fun k hk ↦
      (((hdU_meas _ (dyadicPt_mem_Icc htT m (Finset.mem_range.mp hk).le)).comp
        (hYLeft_adap _)).mono (ℱ.le _) le_rfl).mul measurable_const
  have hdU_int : Integrable (fun ω ↦ ∫ u in Set.Ioc t T, dU u (YLeft u ω)) P := by
    refine (integrable_const (CdU * (T - t))).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hdU_meas_int m).aestronglyMeasurable) (ae_of_all P fun ω ↦ (hdU_path ω).2))
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ u in Set.Ioc t T, dU u (YLeft u ω)|
        ≤ ∫ u in Set.Ioc t T, |dU u (YLeft u ω)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioc t T, CdU :=
          setIntegral_mono_on (hdU_path ω).1.abs (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc fun u hu ↦ hCdU u ⟨hu.1.le, hu.2⟩ _
      _ = CdU * (T - t) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le htT, mul_comm]
  have hdU_eq_Y (ω : Ω) : (∫ u in t..T, dU u (Y u ω)) = ∫ u in Set.Ioc t T, dU u (YLeft u ω) := by
    rw [intervalIntegral.integral_of_le htT]
    exact setIntegral_congr_ae measurableSet_Ioc (((ae_restrict_iff' measurableSet_Ioc).mp
      (YLeft_locally_const_left_and_ae_eq (hτ_ord · ω) (hY_const ω) (hY_left ω)).2).mono
      fun u hu hmem ↦ congrArg (dU u) (hu hmem))
  have hUt_int : Integrable (fun ω ↦ U t (Y t ω)) P := (integrable_const CU).mono'
    (((hU_meas t (left_mem_Icc.mpr htT)).comp hYt_meas).mono (ℱ.le t) le_rfl).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hCU t (left_mem_Icc.mpr htT) _)
  have hdyn_int : - ∫ ω, U t (Y t ω) ∂P =
      (∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω)) ∂P) +
        ∑ e : E, ∫ ω, jumpIntegralOn (τ e) (ΔU e) t T ω ∂P := by
    have hpath : (fun ω ↦ - U t (Y t ω)) =
        (fun ω ↦ ∫ u in Set.Ioc t T, dU u (YLeft u ω)) +
          ∑ e : E, jumpIntegralOn (τ e) (ΔU e) t T := by
      ext ω
      have hdyn := piecewiseConstant_jump_dynkin_pathwise htT (hτ_ord · ω) (hτ_disj ω)
        (hY_const ω) (hY_left ω) (hY_jump ω) hU_deriv hdU_cont
      rw [hU_term, zero_sub, hdU_eq_Y] at hdyn; simpa [ΔU] using hdyn
    have hint_Δ : ∀ e : E, Integrable (jumpIntegralOn (τ e) (ΔU e) t T) P :=
      fun e ↦ (hΔU_prop e).1
    have hcongr := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) hpath
    rw [integral_neg] at hcongr
    change -∫ ω, U t (Y t ω) ∂P = ∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω)) +
      ((∑ e : E, jumpIntegralOn (τ e) (ΔU e) t T) ω) ∂P at hcongr
    simp_rw [Finset.sum_apply] at hcongr
    rw [integral_add hdU_int (integrable_finset_sum' _ fun e _ ↦ hint_Δ e),
      integral_finset_sum' _ fun e _ ↦ hint_Δ e] at hcongr
    exact hcongr
  have hrew_sum_eq : (∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P) =
      ∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, reward e u ω * r e u ω) ∂P := by
    rw [integral_finset_sum' _ fun e _ ↦ (hrew_prop e).1]
    exact Finset.sum_congr rfl fun e _ ↦ (hrew_prop e).2.2.2
  have hΔU_sum_eq : (∑ e : E, ∫ ω, jumpIntegralOn (τ e) (ΔU e) t T ω ∂P) =
      ∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) ∂P :=
    Finset.sum_congr rfl fun e _ ↦ (hΔU_prop e).2.2.2
  have hint_IΔ : ∀ e : E, Integrable (fun ω ↦ ∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) P :=
    fun e ↦ (hΔU_prop e).2.1
  have hsum_int : Integrable (fun ω ↦ ∑ e : E,
      ((∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) +
        (∫ u in Set.Ioc t T, reward e u ω * r e u ω))) P :=
    integrable_finset_sum' Finset.univ
      (f := fun (e : E) (ω : Ω) ↦ (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) +
        (∫ u in Set.Ioc t T, reward e u ω * r e u ω))
      fun e _ ↦ (hint_IΔ e).add (hrew_prop e).2.1
  have hcomb : (∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω)) ∂P) +
      ((∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) ∂P) +
        (∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, reward e u ω * r e u ω) ∂P)) =
      ∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω) + ∑ e : E, r e u ω *
        (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω)) ∂P := by
    have h1_sum := integral_finset_sum' Finset.univ
      (f := fun (e : E) (ω : Ω) ↦ (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) +
        (∫ u in Set.Ioc t T, reward e u ω * r e u ω))
      (fun e _ ↦ (hint_IΔ e).add (hrew_prop e).2.1)
    have h1_split : (∑ e : E, ((∫ ω, (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) ∂P) +
        (∫ ω, (∫ u in Set.Ioc t T, reward e u ω * r e u ω) ∂P))) = _ :=
      Finset.sum_congr rfl fun e _ ↦ (integral_add (hint_IΔ e) (hrew_prop e).2.1).symm
    have h1 : (∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) ∂P) +
        (∑ e : E, ∫ ω, (∫ u in Set.Ioc t T, reward e u ω * r e u ω) ∂P) =
        ∫ ω, ∑ e : E, ((∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) +
          (∫ u in Set.Ioc t T, reward e u ω * r e u ω)) ∂P :=
      (Finset.sum_add_distrib.symm.trans h1_split).trans h1_sum.symm
    rw [h1, ← integral_add hdU_int hsum_int]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    let g : E → ℝ → ℝ := fun e u ↦ ΔU e u ω * r e u ω + reward e u ω * r e u ω
    have hg_int : ∀ e ∈ Finset.univ, IntegrableOn (g e) (Set.Ioc t T) :=
      fun e _ ↦ ((hΔU_prop e).2.2.1 ω).add ((hrew_prop e).2.2.1 ω)
    have h2_split : (∑ e : E, ((∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) +
        (∫ u in Set.Ioc t T, reward e u ω * r e u ω))) = ∑ e : E, ∫ u in Set.Ioc t T, g e u :=
      Finset.sum_congr rfl fun e _ ↦
        (integral_add ((hΔU_prop e).2.2.1 ω) ((hrew_prop e).2.2.1 ω)).symm
    have hadd_eq := integral_add (hdU_path ω).1 (integrable_finset_sum' Finset.univ (f := g) hg_int)
    change (∫ u in Set.Ioc t T, dU u (YLeft u ω)) + ∑ e : E,
      ((∫ u in Set.Ioc t T, ΔU e u ω * r e u ω) + (∫ u in Set.Ioc t T, reward e u ω * r e u ω)) = _
    rw [h2_split, ← integral_finset_sum' Finset.univ (f := g) hg_int]
    have hcongr_in : (∫ u in Set.Ioc t T, ((fun s ↦ dU s (YLeft s ω)) +
        fun s ↦ ∑ e : E, g e s) u) =
        ∫ u in Set.Ioc t T, dU u (YLeft u ω) + ∑ e : E, r e u ω *
          (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      dsimp only [g, ΔU, Pi.add_apply]; congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_; ring
    exact hadd_eq.symm.trans hcongr_in
  linarith

/-- **Finite-horizon controlled jump HJB verification (upper bound)**:
if `U T y = 0` for all `y : S` and `U` satisfies the HJB supersolution inequality
`dU u y + ∑ e, r e u ω * (U u (jumpState e y) - U u y + reward e u ω) ≤ 0` on `[t, T]`, then
`∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P ≤ ∫ ω, U t (Y t ω) ∂P`. -/
theorem controlledJump_hjb_verification_le {Ω E S : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype E] [MeasurableSpace S]
    {τ : E → ℕ → Ω → ℝ} {r reward : E → ℝ → Ω → ℝ} {jumpState : E → S → S}
    {Y YLeft : ℝ → Ω → S} {U dU : ℝ → S → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hτ_adap : ∀ e, IsAdaptedStoppingSeq ℱ (τ e))
    (hτ_ord : ∀ e ω, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hτ_disj : ∀ ω, Pairwise (fun e₁ e₂ ↦ ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω))
    (hr : ∀ e, IsStochasticIntensity ℱ P (seqCountingProcess (τ e)) (r e))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, t ≤ a → a ≤ b → b ≤ T → (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jump : ∀ ω e n, τ e n ω ∈ Set.Ioc t T → Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω))
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T))
    (hU_meas : ∀ u ∈ Set.Icc t T, Measurable (U u))
    (hdU_meas : ∀ u ∈ Set.Icc t T, Measurable (dU u))
    (hjump_meas : ∀ e, Measurable (jumpState e)) (hU_term : ∀ y, U T y = 0)
    (hU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |U u y| ≤ C)
    (hdU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |dU u y| ≤ C)
    (hrew_adap : ∀ e, Adapted ℱ (reward e)) (hrew_bdd : ∃ C : ℝ, ∀ e u ω, |reward e u ω| ≤ C)
    (hrew_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ reward e s ω) (Set.Iic u) u)
    (hhjb : ∀ ω, ∀ u ∈ Set.Icc t T, ∀ y,
      dU u y + ∑ e : E, r e u ω * (U u (jumpState e y) - U u y + reward e u ω) ≤ 0) :
    ∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P ≤ ∫ ω, U t (Y t ω) ∂P := by
  have hgap := controlledJump_hjb_gap_identity ht htT hτ_adap hτ_ord hτ_disj hr hYt_meas
    hYLeft_adap hY_const hY_left hY_jump hU_deriv hdU_cont hU_meas hdU_meas hjump_meas hU_bdd
    hdU_bdd hU_term hrew_adap hrew_bdd hrew_lc
  have hnonpos : ∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω) +
      ∑ e : E, r e u ω * (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω)) ∂P ≤ 0 :=
    integral_nonpos fun ω ↦ setIntegral_nonpos measurableSet_Ioc
      fun u hu ↦ hhjb ω u ⟨hu.1.le, hu.2⟩ (YLeft u ω)
  linarith

/-- **Finite-horizon controlled jump HJB verification (optimality attainment)**:
if `U T y = 0` for all `y : S` and the HJB equation holds with equality along `(u, YLeft u ω)`
for all `u ∈ Set.Icc t T`, then
`∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P = ∫ ω, U t (Y t ω) ∂P`. -/
theorem controlledJump_hjb_verification_eq {Ω E S : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype E] [MeasurableSpace S]
    {τ : E → ℕ → Ω → ℝ} {r reward : E → ℝ → Ω → ℝ} {jumpState : E → S → S}
    {Y YLeft : ℝ → Ω → S} {U dU : ℝ → S → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hτ_adap : ∀ e, IsAdaptedStoppingSeq ℱ (τ e))
    (hτ_ord : ∀ e ω, IsOrderlyJumpSeq (fun n ↦ τ e n ω))
    (hτ_disj : ∀ ω, Pairwise (fun e₁ e₂ ↦ ∀ n₁ n₂, τ e₁ n₁ ω ∈ Set.Ioc t T → τ e₁ n₁ ω ≠ τ e₂ n₂ ω))
    (hr : ∀ e, IsStochasticIntensity ℱ P (seqCountingProcess (τ e)) (r e))
    (hYt_meas : Measurable[ℱ t] (Y t)) (hYLeft_adap : Adapted ℱ YLeft)
    (hY_const : ∀ ω a b, t ≤ a → a ≤ b → b ≤ T → (∀ e n, τ e n ω ∉ Set.Ioc a b) → Y b ω = Y a ω)
    (hY_left : ∀ ω, ∀ b ∈ Set.Ioc t T, ∃ δ > 0, ∀ u, b - δ < u → u < b → Y u ω = YLeft b ω)
    (hY_jump : ∀ ω e n, τ e n ω ∈ Set.Ioc t T → Y (τ e n ω) ω = jumpState e (YLeft (τ e n ω) ω))
    (hU_deriv : ∀ y, ∀ u ∈ Set.Icc t T, HasDerivAt (fun s ↦ U s y) (dU u y) u)
    (hdU_cont : ∀ y, ContinuousOn (fun u ↦ dU u y) (Set.Icc t T))
    (hU_meas : ∀ u ∈ Set.Icc t T, Measurable (U u))
    (hdU_meas : ∀ u ∈ Set.Icc t T, Measurable (dU u))
    (hjump_meas : ∀ e, Measurable (jumpState e)) (hU_term : ∀ y, U T y = 0)
    (hU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |U u y| ≤ C)
    (hdU_bdd : ∃ C : ℝ, ∀ u ∈ Set.Icc t T, ∀ y, |dU u y| ≤ C)
    (hrew_adap : ∀ e, Adapted ℱ (reward e)) (hrew_bdd : ∃ C : ℝ, ∀ e u ω, |reward e u ω| ≤ C)
    (hrew_lc : ∀ e ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ reward e s ω) (Set.Iic u) u)
    (hhjb : ∀ ω, ∀ u ∈ Set.Icc t T, dU u (YLeft u ω) +
      ∑ e : E, r e u ω * (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω) = 0) :
    ∫ ω, (∑ e : E, jumpIntegralOn (τ e) (reward e) t T ω) ∂P = ∫ ω, U t (Y t ω) ∂P := by
  have hgap := controlledJump_hjb_gap_identity ht htT hτ_adap hτ_ord hτ_disj hr hYt_meas
    hYLeft_adap hY_const hY_left hY_jump hU_deriv hdU_cont hU_meas hdU_meas hjump_meas hU_bdd
    hdU_bdd hU_term hrew_adap hrew_bdd hrew_lc
  have hzero : ∫ ω, (∫ u in Set.Ioc t T, dU u (YLeft u ω) +
      ∑ e : E, r e u ω * (U u (jumpState e (YLeft u ω)) - U u (YLeft u ω) + reward e u ω)) ∂P = 0 :=
    integral_eq_zero_of_ae (ae_of_all P fun ω ↦
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hhjb ω u ⟨hu.1.le, hu.2⟩)
  linarith

end PiecewiseDynkinAndHJB

section Witnesses

private def GoodPoissonPath (μ : Measure ℝ) : Prop :=
  ((μ.restrict (Set.Ioi 0)).IsIntegerValued) ∧ (∀ x > 0, μ {x} ≤ 1) ∧
  (∀ T ≥ 0, μ (Set.Ioc 0 T) < ∞) ∧ (∀ n : ℕ, ∃ m : ℕ, (n + 1 : ℝ≥0∞) ≤ μ (Set.Ioc 0 (m : ℝ)))

private lemma ae_goodPoissonPath :
    ∀ᵐ μ ∂((volume : Measure ℝ).poissonLaw), GoodPoissonPath μ := by
  filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℝ),
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).ae_eq_top
      measurableSet_Ioi Real.volume_Ioi] with μ ⟨hlf, hint, hsimp⟩ htop
  have : IsLocallyFiniteMeasure μ := hlf
  have hfin : ∀ T ≥ 0, μ (Set.Ioc 0 T) < ∞ :=
    fun T _ ↦ (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  refine ⟨hint.restrict, fun x _ ↦ hsimp x, hfin, fun n ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hle (m : ℕ) : μ (Set.Ioc 0 (m : ℝ)) ≤ n := by
    obtain ⟨k, hk⟩ := hint.exists_eq_natCast measurableSet_Ioc (hfin m (Nat.cast_nonneg m))
    have hm := hnot m; rw [hk] at hm ⊢; norm_cast at hm ⊢; omega
  have hunion : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ioc 0 (m : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun hx ↦ let ⟨m, hm⟩ := exists_nat_ge x; ⟨m, hx, hm⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have htend : Tendsto (fun m : ℕ ↦ μ (Set.Ioc 0 (m : ℝ))) atTop (𝓝 (μ (Set.Ioi 0))) :=
    hunion ▸ tendsto_measure_iUnion_atTop
      fun _ _ hab ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hab)
  change μ (Set.Ioi 0) = ∞ at htop; rw [htop] at htend
  exact ENNReal.natCast_ne_top n (top_le_iff.mp (le_of_tendsto htend (Eventually.of_forall hle)))

private abbrev PoissonPathSpace : Type := {μ : Measure ℝ // GoodPoissonPath μ}

private lemma nullMeasurableSet_image_subtypeVal {α : Type*} [MeasurableSpace α]
    {p : α → Prop} {μ : Measure α} (hp : ∀ᵐ x ∂μ, p x) (s : Set {x // p x}) (hs : MeasurableSet s) :
    NullMeasurableSet ((Subtype.val : {x // p x} → α) '' s) μ := by
  rw [MeasurableSpace.measurableSet_comap] at hs; obtain ⟨u, hu, rfl⟩ := hs
  have himg : ((Subtype.val : {x // p x} → α) '' (Subtype.val ⁻¹' u)) = u ∩ {x | p x} := by
    ext x; simp
  rw [himg, ← compl_compl {x | p x}]
  exact hu.nullMeasurableSet.inter (NullMeasurableSet.of_null (ae_iff.mp hp)).compl

private lemma isProbabilityMeasure_comap_goodPoissonPath :
    IsProbabilityMeasure (((volume : Measure ℝ).poissonLaw).comap
      (Subtype.val : PoissonPathSpace → Measure ℝ)) := by
  refine ⟨?_⟩
  have h1 := Measure.comap_preimage (Subtype.val : PoissonPathSpace → Measure ℝ)
    ((volume : Measure ℝ).poissonLaw) Subtype.val_injective measurable_subtypeVal
    (nullMeasurableSet_image_subtypeVal ae_goodPoissonPath) MeasurableSet.univ
  have hcompl : ((volume : Measure ℝ).poissonLaw) {μ | GoodPoissonPath μ}ᶜ = 0 :=
    ae_iff.mp ae_goodPoissonPath
  have huniv_eq := measure_compl₀ (NullMeasurableSet.of_null hcompl)
    (by rw [hcompl]; exact ENNReal.zero_ne_top)
  rw [compl_compl, hcompl, measure_univ, tsub_zero] at huniv_eq
  rw [Set.preimage_univ, Set.univ_inter, Subtype.range_val] at h1
  exact h1.trans huniv_eq

private lemma good_countingJumpTime_ne_top {μ : Measure ℝ} (hμ : GoodPoissonPath μ) (n : ℕ) :
    countingJumpTime μ n ≠ ∞ :=
  let ⟨m, hm⟩ := hμ.2.2.2 n
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((countingJumpTime_le_ofReal_iff hμ.2.2.1 n (Nat.cast_nonneg m)).mpr hm)

private lemma good_countingJumpTime_pos {μ : Measure ℝ} (hμ : GoodPoissonPath μ) (n : ℕ) :
    0 < (countingJumpTime μ n).toReal :=
  ENNReal.toReal_pos (countingJumpTime_pos hμ.2.2.1 n).ne' (good_countingJumpTime_ne_top hμ n)

private lemma good_isOrderlyJumpSeq {μ : Measure ℝ} (hμ : GoodPoissonPath μ) :
    IsOrderlyJumpSeq (fun n ↦ (countingJumpTime μ n).toReal) := by
  refine ⟨(good_countingJumpTime_pos hμ 0).le, fun j k hjk ↦
    (ENNReal.toReal_lt_toReal (good_countingJumpTime_ne_top hμ j)
      (good_countingJumpTime_ne_top hμ k)).mpr (countingJumpTime_strictMono_of_lt_top
        hμ.1 hμ.2.1 hμ.2.2.1 hjk (good_countingJumpTime_ne_top hμ j)),
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt b
  obtain ⟨k, hk⟩ := hμ.1.exists_eq_natCast measurableSet_Ioc
    (by rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
        exact hμ.2.2.1 m (Nat.cast_nonneg m))
  rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self] at hk
  refine ⟨k, fun n hn ↦ ?_⟩
  have hnot : ¬ ((n + 1 : ℝ≥0∞) ≤ μ (Set.Ioc 0 (m : ℝ))) := by rw [hk]; norm_cast; omega
  have hlt : ENNReal.ofReal (m : ℝ) < countingJumpTime μ n := by
    rwa [← not_le, countingJumpTime_le_ofReal_iff hμ.2.2.1 n (Nat.cast_nonneg m)]
  have hlt_real : (m : ℝ) < (countingJumpTime μ n).toReal := by
    simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg m)] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (good_countingJumpTime_ne_top hμ n)).mpr hlt
  exact hm.le.trans hlt_real.le

private lemma good_seqCountingProcess_eq_measureReal {μ : Measure ℝ} (hμ : GoodPoissonPath μ)
    (t : ℝ) :
    seqCountingProcess (fun n (_ : Unit) ↦ (countingJumpTime μ n).toReal) t () =
      μ.real (Set.Ioc 0 t) := by
  have hord := good_isOrderlyJumpSeq hμ
  rcases le_or_gt t 0 with ht | ht
  · rw [seqCountingProcess_eq_epochCount hord t,
      (epochCount_eq_zero_iff hord t).mpr (ht.trans_lt (good_countingJumpTime_pos hμ 0)),
      Nat.cast_zero, Set.Ioc_eq_empty (not_lt.mpr ht), measureReal_empty]
  · obtain ⟨k, _, hkr⟩ := orderly_count_nat hμ.1 hμ.2.2.1 ht.le
    rw [hkr, seqCountingProcess_eq_epochCount hord t]; congr 1
    obtain ⟨hle, hgt⟩ := (orderly_count_eq_iff hμ.1 hμ.2.2.1 k ht.le).mp hkr
    refine le_antisymm ((epochCount_le_iff_lt hord k t).mpr (by
      simpa [ENNReal.toReal_ofReal ht.le] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
          (good_countingJumpTime_ne_top hμ k)).mpr hgt)) ?_
    cases k with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [add_one_le_epochCount_iff hord j t]
      simpa [ENNReal.toReal_ofReal ht.le] using (ENNReal.toReal_le_toReal
        (good_countingJumpTime_ne_top hμ j) ENNReal.ofReal_ne_top).mpr (hle ⟨j, Nat.lt_succ_self j⟩)

/-- **Nontrivial intended-domain witness**: on the canonical Poisson point process space
over `(0, ∞)` with stochastic intensity `r = 1` and jump-dependent integrand
`H t ω = exp (-max t 0) * (if τ 0 ω < t then 2 else 1)`, the compensator expectation identity
`∫ ω, jumpIntegralOn τ H 0 1 ω ∂P = ∫ ω, (∫ u in Set.Ioc 0 1, H u ω * r u ω) ∂P`
holds with strictly positive expectation. -/
theorem exists_nontrivial_jumpIntegralOn_eq :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (ℱ : Filtration ℝ m) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (τ : ℕ → Ω → ℝ) (r H : ℝ → Ω → ℝ),
      IsAdaptedStoppingSeq ℱ τ ∧
      (∀ ω, IsOrderlyJumpSeq (fun k ↦ τ k ω)) ∧
      (∀ ω, 0 < τ 0 ω) ∧
      IsStochasticIntensity ℱ P (seqCountingProcess τ) r ∧
      Adapted ℱ (fun u ω ↦ H u ω) ∧
      (∃ C : ℝ, ∀ u ω, |H u ω| ≤ C) ∧
      (∀ ω, ∀ u ∈ Set.Ioc 0 1, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iic u) u) ∧
      (∫ ω, jumpIntegralOn τ H 0 1 ω ∂P = ∫ ω, (∫ u in Set.Ioc 0 1, H u ω * r u ω) ∂P) ∧
      0 < ∫ ω, jumpIntegralOn τ H 0 1 ω ∂P := by
  let P₀ : Measure PoissonPathSpace := ((volume : Measure ℝ).poissonLaw).comap Subtype.val
  let ℱ₀ : Filtration ℝ inferInstance :=
    poissonRestrictionFiltration (Subtype.val : PoissonPathSpace → Measure ℝ)
  let τ₀ : ℕ → PoissonPathSpace → ℝ := fun n ω ↦ (countingJumpTime ω.val n).toReal
  let r₀ : ℝ → PoissonPathSpace → ℝ := fun _ _ ↦ 1
  let H₀ : ℝ → PoissonPathSpace → ℝ := fun t ω ↦ Real.exp (-max t 0) * (if τ₀ 0 ω < t then 2 else 1)
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_comap_goodPoissonPath
  have hmap : P₀.map Subtype.val = (volume : Measure ℝ).poissonLaw := by
    ext s hs
    rw [Measure.map_apply measurable_subtypeVal hs,
      Measure.comap_preimage Subtype.val _ Subtype.val_injective measurable_subtypeVal
        (nullMeasurableSet_image_subtypeVal ae_goodPoissonPath) hs, Subtype.range_val]
    exact measure_congr (ae_goodPoissonPath.mono fun μ hμ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hμ⟩⟩)
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P₀ Subtype.val
      ((volume : Measure ℝ).withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) := by
    rw [show (volume : Measure ℝ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = volume by simp]
    have hbase := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
    exact hbase.of_identDistrib measurable_subtypeVal
      ⟨measurable_id.aemeasurable, measurable_subtypeVal.aemeasurable, by simp [hmap]⟩
  have hseq_eq : seqCountingProcess τ₀ = fun t ω ↦ ω.val.real (Set.Ioc 0 t) :=
    funext fun t ↦ funext fun ω ↦ good_seqCountingProcess_eq_measureReal ω.property t
  have hr₀ : IsStochasticIntensity ℱ₀ P₀ (seqCountingProcess τ₀) r₀ :=
    hseq_eq ▸ hprm.isStochasticIntensity_withDensity (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  have hτ_adap : IsAdaptedStoppingSeq ℱ₀ τ₀ := fun n t ↦ by
    rcases lt_or_ge t 0 with ht | ht
    · have hemp : {ω : PoissonPathSpace | τ₀ n ω ≤ t} = ∅ := by
        ext ω; exact iff_false_intro (ht.trans (good_countingJumpTime_pos ω.property n)).not_ge
      rw [hemp]; exact @MeasurableSet.empty PoissonPathSpace (ℱ₀ t)
    · have hset : {ω : PoissonPathSpace | τ₀ n ω ≤ t} =
          {ω : PoissonPathSpace | (n + 1 : ℝ≥0∞) ≤ ω.val (Set.Ioc 0 t)} := by
        ext ω
        have hle := countingJumpTime_le_ofReal_iff ω.property.2.2.1 n ht
        simp only [Set.mem_ofPred_eq, τ₀]
        refine ⟨fun h ↦ hle.mp ((ENNReal.ofReal_toReal
            (good_countingJumpTime_ne_top ω.property n)) ▸
            ENNReal.ofReal_le_ofReal h),
          fun h ↦ ?_⟩
        have hto := (ENNReal.toReal_le_toReal (good_countingJumpTime_ne_top ω.property n)
          ENNReal.ofReal_ne_top).mpr (hle.mpr h)
        rwa [ENNReal.toReal_ofReal ht] at hto
      rw [hset, poissonRestrictionFiltration_apply_of_measurable measurable_subtypeVal t]
      have hcomp : (fun ω : PoissonPathSpace ↦ ω.val (Set.Ioc 0 t)) =
          (fun ν : Measure ℝ ↦ ν Set.univ) ∘
            (fun ω : PoissonPathSpace ↦ ω.val.restrict (Set.Ioc 0 t)) :=
        funext fun ω ↦ by simp [Measure.restrict_apply MeasurableSet.univ]
      exact measurableSet_le
        (@measurable_const ℝ≥0∞ PoissonPathSpace _ (MeasurableSpace.comap _ _) _)
        (hcomp ▸ (Measure.measurable_coe MeasurableSet.univ).comp (comap_measurable _))
  have hτ_ord : ∀ ω, IsOrderlyJumpSeq (fun k ↦ τ₀ k ω) := fun ω ↦ good_isOrderlyJumpSeq ω.property
  have hτ0 : ∀ ω, 0 < τ₀ 0 ω := fun ω ↦ good_countingJumpTime_pos ω.property 0
  have hH_adap : Adapted ℱ₀ (fun u ω ↦ H₀ u ω) := fun u ↦ by
    refine (@measurable_const ℝ PoissonPathSpace _ (ℱ₀ u) _).mul ?_
    have hset : MeasurableSet[ℱ₀ u] {ω : PoissonPathSpace | τ₀ 0 ω < u} := by
      rcases le_or_gt u 0 with hu | hu
      · have hemp : {ω : PoissonPathSpace | τ₀ 0 ω < u} = ∅ := by
          ext ω; exact iff_false_intro (hu.trans_lt (hτ0 ω)).not_gt
        rw [hemp]; exact @MeasurableSet.empty PoissonPathSpace (ℱ₀ u)
      · have hunion : {ω : PoissonPathSpace | τ₀ 0 ω < u} = ⋃ q : ℚ,
            if hq : (q : ℝ) < u then {ω : PoissonPathSpace | τ₀ 0 ω ≤ (q : ℝ)} else ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun hlt ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn hlt
              ⟨q, by rw [dite_eq_left h2]; exact h1.le⟩,
            fun ⟨q, hmem⟩ ↦ by
              by_cases hq : (q : ℝ) < u
              · rw [dite_eq_left hq] at hmem; exact lt_of_le_of_lt hmem hq
              · rw [dite_eq_right hq] at hmem; exact (Set.notMem_empty _ hmem).elim⟩
        rw [hunion]; let : MeasurableSpace PoissonPathSpace := ℱ₀ u
        refine MeasurableSet.iUnion fun q : ℚ ↦ ?_
        split_ifs with hq
        · exact ℱ₀.mono hq.le _ (hτ_adap 0 (q : ℝ))
        · exact MeasurableSet.empty
    exact (@measurable_const ℝ PoissonPathSpace _ (ℱ₀ u) _).ite hset
      (@measurable_const ℝ PoissonPathSpace _ (ℱ₀ u) _)
  have hH_bdd : ∀ u ω, |H₀ u ω| ≤ 2 := fun u ω ↦ by
    dsimp only [H₀]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hite : |if τ₀ 0 ω < u then (2 : ℝ) else 1| ≤ 2 := by split_ifs <;> norm_num
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right u 0))) hite
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hH_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 1, ContinuousWithinAt (fun s ↦ H₀ s ω) (Set.Iic u) u := by
    intro ω u _
    refine (Real.continuous_exp.comp
      (continuous_id.max continuous_const).neg).continuousWithinAt.mul ?_
    by_cases hlt : τ₀ 0 ω < u
    · exact (continuousWithinAt_const (b := (2 : ℝ))).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with s hs; exact ite_eq_left hs)
        (ite_eq_left hlt)
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun s hs ↦ ite_eq_right (not_lt.mpr (hs.trans (not_lt.mp hlt)))) (ite_eq_right hlt)
  obtain ⟨_, hint_rhs, hint_on, heq⟩ := integrable_and_integral_jumpIntegralOn_eq_on_Ioc
    hτ_adap hτ_ord hr₀ (fun u _ ↦ hH_adap u) ⟨2, fun u _ ω ↦ hH_bdd u ω⟩
    (fun ω u hu ↦ hH_lc ω u ⟨le_rfl.trans_lt hu.1, hu.2⟩) le_rfl zero_le_one
  have hpos : 0 < ∫ ω, jumpIntegralOn τ₀ H₀ 0 1 ω ∂P₀ := by
    have hc_val : ∫ _ in Set.Ioc (0 : ℝ) 1, Real.exp (-1) = Real.exp (-1) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul]
    have hlow : ∀ ω, Real.exp (-1) ≤ ∫ u in Set.Ioc 0 1, H₀ u ω * r₀ u ω := fun ω ↦
      hc_val ▸ setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint_on ω)
        measurableSet_Ioc fun u hu ↦ by
          have hite : (1 : ℝ) ≤ if τ₀ 0 ω < u then 2 else 1 := by split_ifs <;> norm_num
          dsimp only [H₀, r₀]; rw [max_eq_left hu.1.le, mul_one]
          exact (Real.exp_le_exp.mpr (neg_le_neg hu.2)).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le hite)
    rw [heq]; exact (Real.exp_pos (-1)).trans_le
      ((by simp : ∫ _ : PoissonPathSpace, Real.exp (-1) ∂P₀ = Real.exp (-1)) ▸
        integral_mono (integrable_const _) hint_rhs hlow)
  exact ⟨PoissonPathSpace, inferInstance, ℱ₀, P₀, inferInstance, τ₀, r₀, H₀,
    hτ_adap, hτ_ord, hτ0, hr₀, hH_adap, ⟨2, hH_bdd⟩, hH_lc, heq, hpos⟩

end Witnesses

end ProbabilityTheory
