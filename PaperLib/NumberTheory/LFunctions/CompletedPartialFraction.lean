module

public import PaperLib.NumberTheory.LSeries.SelfDual
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Divisor

/-!
# Hadamard Partial Fraction for Order-At-Most-One Self-Dual Completed $L$-Functions

Global Hadamard partial-fraction expansion for the logarithmic derivative of arbitrary
order-at-most-one self-dual completed $L$-function records
`TauCeti.LFunctions.AnalyticLFunctionData`, without constructing infinite Weierstrass products:

1. **Completed zero support, multiplicities, and symmetries**: `completedZeroSupport`,
   `completedZeroMult`, support characterization when `d.entireCompletion` is not identically zero,
   `1 - s` and `conj s` zero-multiplicity symmetries, countability,
   `d.entireCompletion = d.completed` when `d.polarOrder = 0`, and nonvanishing at `-1` from
   `d.completed 2 ≠ 0`.
2. **Shifted normalization and divisor summability**: `shiftedCompletion` centered at `w₀ = 2`
   (avoiding `Λ(0) ≠ 0`), transporting `TauCeti.OrderLE.summable_divisor_mul_norm_rpow` to `d`.
3. **Blaschke–Borel–Carathéodory & paired partial fraction**: proves
   `deriv (logDeriv d.entireCompletion) w = -∑' ρ, m(ρ) / (w - ρ)^2` and integrates on
   `ℂ \ Z(Λ₀)` via `s ↔ 1 - s`, yielding `(logDeriv d.gammaFactor s).re` via `digamma` and
   `-(logDeriv (LSeries d.coeff) s).re` on `1 < s.re`.

## Main declarations

- `TauCeti.LFunctions.AnalyticLFunctionData.completedZeroSupport`, `completedZeroMult`,
  `completedZeroMult_pos_iff`, `mem_completedZeroSupport_iff`, `completedZeroMult_one_sub`,
  `completedZeroMult_conj`, `countable_completedZeroSupport`.
- `TauCeti.LFunctions.AnalyticLFunctionData.entireCompletion_eq_completed_of_polarOrder_eq_zero`,
  `entireCompletion_neg_one_ne_zero`.
- `TauCeti.LFunctions.AnalyticLFunctionData.shiftedCompletion`, `shiftedCompletion_zero`,
  `differentiable_shiftedCompletion`, `orderLE_shiftedCompletion`,
  `summable_completedZeroMult_div_norm_rpow`, `summable_completedZeroMult_div_norm_sq`,
  `summable_completedZeroMult_div_sub_sq`.
- `TauCeti.LFunctions.AnalyticLFunctionData.deriv_logDeriv_entireCompletion_eq`,
  `logDeriv_entireCompletion_eq`.
- `TauCeti.LFunctions.AnalyticLFunctionData.summable_completedZeroMult_mul_re_inv_sub`,
  `re_logDeriv_completed_eq_tsum`, `re_logDeriv_gammaFactor_eq`, `neg_re_logDeriv_LSeries_eq_tsum`.

## References

* Steven Creech, Alia Hamieh, Simran Khunger, Kaneenika Sinha, Jakob Streipel, et al., *Explicit
  zero-free regions for automorphic $L$-functions*, arXiv:2509.20873 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Real Filter Metric Set Topology ComplexConjugate
open PaperLib.LSeries
open scoped BigOperators ComplexOrder

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-! ### Zero support, multiplicities, and symmetries -/

/-- The support of the zero divisor of `d.entireCompletion` on `ℂ`. -/
noncomputable def completedZeroSupport (d : AnalyticLFunctionData) : Set ℂ :=
  (MeromorphicOn.divisor d.entireCompletion Set.univ).support

/-- Definitional expansion of `AnalyticLFunctionData.completedZeroSupport`. -/
theorem completedZeroSupport_def (d : AnalyticLFunctionData) :
    d.completedZeroSupport = (MeromorphicOn.divisor d.entireCompletion Set.univ).support := (rfl)

/-- The zero multiplicity of `d.entireCompletion` at `ρ : ℂ`. -/
noncomputable def completedZeroMult (d : AnalyticLFunctionData) (ρ : ℂ) : ℕ :=
  (MeromorphicOn.divisor d.entireCompletion Set.univ ρ).toNat

/-- Definitional expansion of `AnalyticLFunctionData.completedZeroMult`. -/
theorem completedZeroMult_def (d : AnalyticLFunctionData) (ρ : ℂ) :
    d.completedZeroMult ρ = (MeromorphicOn.divisor d.entireCompletion Set.univ ρ).toNat := (rfl)

/-- Records agreeing away from index zero have identical entire completions. -/
theorem EqOffZero.entireCompletion_eq {d e : AnalyticLFunctionData} (h : d.EqOffZero e) :
    d.entireCompletion = e.entireCompletion := by
  have hpol : d.polarPolynomial = e.polarPolynomial := by
    rw [polarPolynomial_def, polarPolynomial_def, h.polarOrder_eq]
  rw [entireCompletion_def, entireCompletion_def, hpol, h.completed_eq]

private lemma mem_divisor_of_mem_completedZeroSupport {d : AnalyticLFunctionData} {z : ℂ}
    (hz : z ∈ d.completedZeroSupport) : MeromorphicOn.divisor d.entireCompletion Set.univ z ≠ 0 :=
  by rw [completedZeroSupport_def] at hz; exact Function.mem_support.mp hz

private lemma mem_completedZeroSupport_of_mem_divisor {d : AnalyticLFunctionData} {z : ℂ}
    (hz : MeromorphicOn.divisor d.entireCompletion Set.univ z ≠ 0) : z ∈ d.completedZeroSupport :=
  by rw [completedZeroSupport_def]; exact Function.mem_support.mpr hz

section ZeroSupport

variable {d : AnalyticLFunctionData}

private lemma divisor_entireCompletion_eq_natCast (hM : d.HasMeromorphicContinuation) (ρ : ℂ) :
    MeromorphicOn.divisor d.entireCompletion Set.univ ρ = (d.completedZeroMult ρ : ℤ) := by
  rw [completedZeroMult_def, Int.toNat_of_nonneg (hM.divisor_entireCompletion_nonneg Set.univ ρ)]

/-- A point is a zero of `d.entireCompletion` iff its multiplicity `d.completedZeroMult` is
positive, provided `d.entireCompletion` is not identically zero. -/
theorem completedZeroMult_pos_iff (hM : d.HasMeromorphicContinuation)
    (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0) {ρ : ℂ} :
    0 < d.completedZeroMult ρ ↔ d.entireCompletion ρ = 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hana := hM.analyticAt_entireCompletion ρ
  have hd := MeromorphicOn.divisor_eq_analyticOrderNatAt hM.meromorphicOn_entireCompletion hana
    (Set.mem_univ ρ)
  have hmult : d.completedZeroMult ρ = analyticOrderNatAt d.entireCompletion ρ := by
    rw [completedZeroMult_def, hd, Int.toNat_natCast]
  have hne_top : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun z _ ↦ hM.analyticAt_entireCompletion z) isPreconnected_univ
      (Set.mem_univ z₀) (Set.mem_univ ρ) ?_
    rw [(hM.analyticAt_entireCompletion z₀).analyticOrderAt_eq_zero.mpr hz₀]; simp
  rw [hmult, ← hana.analyticOrderAt_ne_zero]
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hne_top
  | coe n => simp [analyticOrderNatAt, ho, Nat.pos_iff_ne_zero]

/-- Membership in `d.completedZeroSupport` is equivalent to vanishing of `d.entireCompletion`,
provided `d.entireCompletion` is not identically zero. -/
theorem mem_completedZeroSupport_iff (hM : d.HasMeromorphicContinuation)
    (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0) {ρ : ℂ} :
    ρ ∈ d.completedZeroSupport ↔ d.entireCompletion ρ = 0 := by
  rw [← completedZeroMult_pos_iff hM hne, completedZeroSupport_def]
  change MeromorphicOn.divisor d.entireCompletion Set.univ ρ ≠ 0 ↔ _
  rw [divisor_entireCompletion_eq_natCast hM]; omega

/-- Self-duality and the functional equation preserve zero multiplicities under `ρ ↦ 1 - ρ`. -/
theorem completedZeroMult_one_sub (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) (ρ : ℂ) :
    d.completedZeroMult (1 - ρ) = d.completedZeroMult ρ := by
  have h := hfe.divisor_entireCompletion_one_sub hM ρ
  rw [EqOffZero.entireCompletion_eq ((isSelfDualOffZero_iff d).mp hsd)] at h
  rw [completedZeroMult_def, completedZeroMult_def, h]

/-- Self-duality preserves zero multiplicities under complex conjugation:
`d.completedZeroMult (conj ρ) = d.completedZeroMult ρ`. -/
theorem completedZeroMult_conj (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (ρ : ℂ) :
    d.completedZeroMult (conj ρ) = d.completedZeroMult ρ := by
  have h := hM.divisor_dual_entireCompletion_conj ρ
  rw [EqOffZero.entireCompletion_eq ((isSelfDualOffZero_iff d).mp hsd)] at h
  rw [completedZeroMult_def, completedZeroMult_def, h]

/-- For a pole-free (`d.polarOrder = 0`) meromorphically continued card, the entire completion
equals the completed function `d.completed` identically on `ℂ`. -/
theorem entireCompletion_eq_completed_of_polarOrder_eq_zero (hp : d.polarOrder = 0)
    (hM : d.HasMeromorphicContinuation) : d.entireCompletion = d.completed := by
  ext s
  have hpol : d.polarPolynomial = 1 := by rw [polarPolynomial_def, hp]; simp
  rw [hM.entireCompletion_eq (by simp [hp]), hpol, Polynomial.eval_one, one_mul]

/-- If `d.completed s ≠ 0` under `HasMeromorphicContinuation`, then `d.entireCompletion s ≠ 0`. -/
theorem entireCompletion_ne_zero_of_completed_ne_zero (hM : d.HasMeromorphicContinuation)
    {s : ℂ} (hs : d.completed s ≠ 0) : d.entireCompletion s ≠ 0 := by
  by_cases hp : d.polarOrder s = 0
  · rw [hM.entireCompletion_eq hp]
    exact mul_ne_zero ((d.polarPolynomial_eval_eq_zero_iff s).not.mpr (not_not.mpr hp)) hs
  · exact hM.entireCompletion_ne_zero_of_pole hp

/-- For a self-dual card with functional equation and meromorphic continuation, nonvanishing of
`d.entireCompletion` at `s` implies nonvanishing at `1 - s`. -/
theorem entireCompletion_one_sub_ne_zero (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    {s : ℂ} (hs : d.entireCompletion s ≠ 0) : d.entireCompletion (1 - s) ≠ 0 := by
  rw [entireCompletion_one_sub hsd hM hfe]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber]))) hs

/-- For a self-dual card with functional equation and meromorphic continuation, `d.completed 2 ≠ 0`
implies `d.entireCompletion (-1) ≠ 0`. -/
theorem entireCompletion_neg_one_ne_zero (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (h2 : d.completed 2 ≠ 0) : d.entireCompletion (-1) ≠ 0 := by
  simpa only [(by norm_num : (1 : ℂ) - 2 = -1)] using d.entireCompletion_one_sub_ne_zero hsd hM hfe
    (d.entireCompletion_ne_zero_of_completed_ne_zero hM h2)

end ZeroSupport

/-- `d.completedZeroSupport` is countable for every `d : AnalyticLFunctionData`. -/
theorem countable_completedZeroSupport (d : AnalyticLFunctionData) :
    d.completedZeroSupport.Countable := by
  have hcov : d.completedZeroSupport ⊆
      ⋃ n : ℕ, {z : ℂ | z ∈ d.completedZeroSupport ∧ ‖z‖ ≤ (n : ℝ)} := fun z hz ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖; exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hcov
  refine ((MeromorphicOn.divisor_norm_sublevel_finite d.entireCompletion (n : ℝ)).image
    (Subtype.val : d.completedZeroSupport → ℂ)).countable.mono ?_
  rintro z ⟨hz, hzn⟩; exact ⟨⟨z, hz⟩, hzn, rfl⟩

/-! ### Shifted completion at `w₀ = 2` and divisor summability -/

/-- The entire completion shifted to `w₀ = 2` and normalized by `(d.completed 2)⁻¹` so that it
evaluates to `1` at `0` whenever `d.polarOrder = 0` and `d.completed 2 ≠ 0`. -/
noncomputable def shiftedCompletion (d : AnalyticLFunctionData) (z : ℂ) : ℂ :=
  (d.completed 2)⁻¹ * d.entireCompletion (z + 2)

/-- Definitional expansion of `AnalyticLFunctionData.shiftedCompletion`. -/
theorem shiftedCompletion_def (d : AnalyticLFunctionData) (z : ℂ) :
    d.shiftedCompletion z = (d.completed 2)⁻¹ * d.entireCompletion (z + 2) := (rfl)

section ShiftedAndSummability

variable {d : AnalyticLFunctionData}

/-- Under `d.polarOrder = 0`, `HasMeromorphicContinuation`, and `d.completed 2 ≠ 0`,
`d.shiftedCompletion 0 = 1`. -/
@[simp]
theorem shiftedCompletion_zero (hp : d.polarOrder = 0) (hM : d.HasMeromorphicContinuation)
    (h2 : d.completed 2 ≠ 0) : d.shiftedCompletion 0 = 1 := by
  rw [shiftedCompletion_def, zero_add,
    d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM, inv_mul_cancel₀ h2]

/-- `d.shiftedCompletion` is entire under `HasMeromorphicContinuation`. -/
theorem differentiable_shiftedCompletion (hM : d.HasMeromorphicContinuation) :
    Differentiable ℂ d.shiftedCompletion := by
  rw [funext d.shiftedCompletion_def]
  exact ((hM.differentiable_entireCompletion).comp (differentiable_id.add_const 2)).const_mul _

/-- `d.shiftedCompletion` inherits growth order at most `1` from `d.entireCompletion`. -/
theorem orderLE_shiftedCompletion (hord : TauCeti.OrderLE d.entireCompletion 1) :
    TauCeti.OrderLE d.shiftedCompletion 1 := by
  rw [funext d.shiftedCompletion_def]
  simpa only [one_mul] using (hord.comp_mul_add 1 2).const_mul (d.completed 2)⁻¹

private lemma divisor_shift_mul_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} (hc : c ≠ 0) (z₀ z : ℂ) :
    MeromorphicOn.divisor (fun u ↦ c * f (u + z₀)) Set.univ z =
      MeromorphicOn.divisor f Set.univ (z + z₀) := by
  have hg : AnalyticOnNhd ℂ (fun u ↦ c * f (u + z₀)) Set.univ := fun u _ ↦
    ((hf.comp (differentiable_id.add_const z₀)).const_mul c).analyticAt u
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun u _ ↦ hf.analyticAt u
  rw [hg.meromorphicOn.divisor_apply (Set.mem_univ z),
    hf_an.meromorphicOn.divisor_apply (Set.mem_univ (z + z₀)),
    show (fun u ↦ c * f (u + z₀)) = c • (f ∘ fun u ↦ u + z₀) from
      funext fun u ↦ by simp [Function.comp_apply, smul_eq_mul],
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc,
    meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)]

private noncomputable def shiftZeroEquiv (hM : d.HasMeromorphicContinuation) {c z₀ : ℂ}
    (hc : c ≠ 0) :
    d.completedZeroSupport ≃
      (MeromorphicOn.divisor (fun u ↦ c * d.entireCompletion (u + z₀)) Set.univ).support where
  toFun ρ := ⟨(ρ : ℂ) - z₀, by
    rw [Function.mem_support, divisor_shift_mul_eq hM.differentiable_entireCompletion hc z₀,
      sub_add_cancel]
    exact mem_divisor_of_mem_completedZeroSupport ρ.property⟩
  invFun w := ⟨(w : ℂ) + z₀, by
    have hmem := Function.mem_support.mp w.property
    rw [divisor_shift_mul_eq hM.differentiable_entireCompletion hc z₀] at hmem
    exact mem_completedZeroSupport_of_mem_divisor hmem⟩
  left_inv ρ := Subtype.ext (by ring)
  right_inv w := Subtype.ext (by ring)

/-- For every `p > 1`, `∑' ρ, m(ρ) * ‖ρ‖ ^ (-p)` is summable over `d.completedZeroSupport`. -/
theorem summable_completedZeroMult_div_norm_rpow (hM : d.HasMeromorphicContinuation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : d.completedZeroSupport ↦ (d.completedZeroMult ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-p)) := by
  obtain ⟨z₀, _⟩ := hne
  let g : ℂ → ℂ := fun z ↦ 1 * d.entireCompletion (z + z₀)
  have hsum_g := (by simpa [g] using (hord.comp_mul_add 1 z₀).const_mul 1 :
    TauCeti.OrderLE g 1).summable_divisor_mul_norm_rpow
    ((hM.differentiable_entireCompletion.comp (differentiable_id.add_const z₀)).const_mul 1) hp
  have hdiv_eq := divisor_shift_mul_eq hM.differentiable_entireCompletion one_ne_zero z₀
  let e := shiftZeroEquiv hM (c := 1) (z₀ := z₀) one_ne_zero
  have hshifted : Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) * ‖(ρ : ℂ) - z₀‖ ^ (-p)) := by
    refine (hsum_g.comp_injective e.injective).congr fun ρ ↦ ?_
    have hev : (e ρ : ℂ) = (ρ : ℂ) - z₀ := rfl
    simp only [Function.comp_apply]
    rw [hev, hdiv_eq, sub_add_cancel, divisor_entireCompletion_eq_natCast hM]; norm_cast
  refine Summable.of_norm_bounded_eventually (g := fun ρ : d.completedZeroSupport ↦
      (2 : ℝ) ^ p * ((d.completedZeroMult ρ : ℝ) * ‖(ρ : ℂ) - z₀‖ ^ (-p)))
    (hshifted.mul_left ((2 : ℝ) ^ p)) ?_
  filter_upwards [(MeromorphicOn.divisor_norm_sublevel_finite d.entireCompletion
    (2 * ‖z₀‖ + 1)).eventually_cofinite_notMem] with ρ hρ
  have hgt : 2 * ‖z₀‖ + 1 < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by linarith [norm_nonneg z₀]
  have hsub_pos : 0 < ‖(ρ : ℂ) - z₀‖ := by
    have := norm_sub_norm_le (ρ : ℂ) z₀; linarith [norm_nonneg z₀]
  have hrpow_le := Real.rpow_le_rpow_of_nonpos hsub_pos
    (by have := norm_sub_le (ρ : ℂ) z₀; linarith : ‖(ρ : ℂ) - z₀‖ ≤ 2 * ‖(ρ : ℂ)‖)
    (by linarith : -p ≤ 0)
  rw [Real.mul_rpow (by norm_num) hρpos.le, Real.rpow_neg (by norm_num)] at hrpow_le
  have hrpow_norm : ‖(ρ : ℂ)‖ ^ (-p) ≤ (2 : ℝ) ^ p * ‖(ρ : ℂ) - z₀‖ ^ (-p) := by
    calc ‖(ρ : ℂ)‖ ^ (-p) = (2 : ℝ) ^ p * ((2 : ℝ) ^ p)⁻¹ * ‖(ρ : ℂ)‖ ^ (-p) := by
          field_simp [(Real.rpow_pos_of_pos zero_lt_two p).ne']
      _ ≤ (2 : ℝ) ^ p * ‖(ρ : ℂ) - z₀‖ ^ (-p) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hrpow_norm (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The inverse-square zero sum `∑' ρ, m(ρ) / ‖ρ‖ ^ 2` converges over `d.completedZeroSupport`. -/
theorem summable_completedZeroMult_div_norm_sq (hM : d.HasMeromorphicContinuation)
    (hord : TauCeti.OrderLE d.entireCompletion 1) (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0) :
    Summable (fun ρ : d.completedZeroSupport ↦ (d.completedZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  refine (summable_completedZeroMult_div_norm_rpow hM hord hne (p := 2) (by norm_num)).congr
    fun ρ ↦ ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]

/-- For any `w : ℂ`, the inverse-square zero sum `∑' ρ, m(ρ) / (w - ρ)²` is summable. -/
theorem summable_completedZeroMult_div_sub_sq (hM : d.HasMeromorphicContinuation)
    (hord : TauCeti.OrderLE d.entireCompletion 1) (hne : ∃ z : ℂ, d.entireCompletion z ≠ 0)
    {w : ℂ} :
    Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2) := by
  refine Summable.of_norm (Summable.of_norm_bounded_eventually
    (g := fun ρ : d.completedZeroSupport ↦ 4 * ((d.completedZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2))
    ((summable_completedZeroMult_div_norm_sq hM hord hne).mul_left 4) ?_)
  filter_upwards [(MeromorphicOn.divisor_norm_sublevel_finite d.entireCompletion
    (2 * ‖w‖)).eventually_cofinite_notMem] with ρ hρ
  have hgt : 2 * ‖w‖ < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hsub : ‖(ρ : ℂ)‖ / 2 ≤ ‖w - (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ : ℂ) w; rw [norm_sub_rev] at this; linarith
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by linarith [norm_nonneg w]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast, norm_pow]
  have hsq : (‖(ρ : ℂ)‖ / 2) ^ 2 ≤ ‖w - (ρ : ℂ)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w - (ρ : ℂ))]) hsub
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq).trans_eq
    (by field_simp [hρpos.ne']; ring)

end ShiftedAndSummability

/-! ### Blaschke–Borel–Carathéodory second-derivative identity -/

private lemma norm_blaschkeFactor_eq_one {R : ℝ} (hR : 0 < R) {ρ ζ : ℂ}
    (hρ : ‖ρ‖ < R) (hζ : ‖ζ‖ = R) :
    ‖((R : ℂ) * (ζ - ρ)) / ((R : ℂ) ^ 2 - conj ρ * ζ)‖ = 1 := by
  have hne : ζ - ρ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hζ; linarith
  have hR2 : (R : ℂ) ^ 2 = conj ζ * ζ := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; push_cast; rfl
  have hden : (R : ℂ) ^ 2 - conj ρ * ζ = conj (ζ - ρ) * ζ := by rw [hR2, map_sub]; ring
  rw [hden, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    Complex.norm_conj, hζ]
  field_simp [hR.ne', norm_ne_zero_iff.mpr hne]

private lemma analyticOnNhd_divisor_apply_natCast {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ρ : ℂ) :
    MeromorphicOn.divisor f Set.univ ρ = ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℤ) := by
  have hnn : 0 ≤ MeromorphicOn.divisor f Set.univ ρ := by
    simpa using MeromorphicOn.AnalyticOnNhd.divisor_nonneg (U := Set.univ)
      (fun z _ ↦ hf.analyticAt z) ρ
  exact (Int.toNat_of_nonneg hnn).symm

private lemma mem_divisor_support_iff_of_zero_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) {ρ : ℂ} : ρ ∈ (MeromorphicOn.divisor f Set.univ).support ↔ f ρ = 0 := by
  have hana : AnalyticAt ℂ f ρ := hf.analyticAt ρ
  have ha_univ : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hne_top : meromorphicOrderAt f ρ ≠ ⊤ := ha_univ.meromorphicOrderAt_ne_top_of_exists_ne_zero
    isConnected_univ ⟨0, Set.mem_univ _, hf0⟩ (Set.mem_univ ρ)
  have hm : meromorphicOrderAt f ρ = 0 ↔ f ρ ≠ 0 := by
    rw [hana.meromorphicOrderAt_eq, ← hana.analyticOrderAt_eq_zero]
    cases analyticOrderAt f ρ <;> simp
  rw [Function.mem_support, ha_univ.meromorphicOn.divisor_apply (Set.mem_univ ρ), ne_eq,
    ← WithTop.coe_inj, WithTop.coe_untop₀_of_ne_top hne_top, WithTop.coe_zero, hm, not_ne_iff]

private lemma exists_good_radius_of_zero_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (R₀ : ℝ) : ∃ R ∈ Ioo R₀ (R₀ + 1), ∀ ζ ∈ sphere (0 : ℂ) R, f ζ ≠ 0 := by
  have hA : ((fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ ‖(ρ : ℂ)‖) ''
      {ρ : (MeromorphicOn.divisor f Set.univ).support | ‖(ρ : ℂ)‖ ≤ R₀ + 1}).Finite :=
    (MeromorphicOn.divisor_norm_sublevel_finite f (R₀ + 1)).image _
  obtain ⟨R, hR, hRnot⟩ := ((Set.Ioo_infinite (lt_add_one R₀)).sdiff hA).nonempty
  refine ⟨R, hR, fun ζ hζ hzero ↦ hRnot ?_⟩
  have hζR : ‖ζ‖ = R := by simpa [mem_sphere_iff_norm] using hζ
  exact ⟨⟨ζ, (mem_divisor_support_iff_of_zero_ne hf hf0).mpr hzero⟩, by simp [hζR, hR.2.le], hζR⟩

private lemma blaschke_prod_order_eq {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0_ne : g 0 ≠ 0)
    {R R₁ : ℝ} (hRpos : 0 < R) (hgood : ∀ ζ ∈ sphere (0 : ℂ) R, g ζ ≠ 0) {S : Finset ℂ}
    (hmemS : ∀ ρ : ℂ, ρ ∈ S ↔ ‖ρ‖ < R ∧ ρ ∈ (MeromorphicOn.divisor g Set.univ).support)
    (hden_ne : ∀ ρ ∈ S, ∀ z ∈ ball (0 : ℂ) R₁, (R : ℂ) ^ 2 - conj ρ * z ≠ 0)
    (hout : ∀ z ∈ ball (0 : ℂ) R₁, R < ‖z‖ → g z ≠ 0) :
    let b : ℂ → ℂ → ℂ := fun ρ z ↦ ((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj ρ * z)
    let mult : ℂ → ℕ := fun ρ ↦ (MeromorphicOn.divisor g Set.univ ρ).toNat
    let B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (b ρ z) ^ mult ρ
    (∀ ρ ∈ S, AnalyticOnNhd ℂ (b ρ) (ball 0 R₁)) ∧ AnalyticOnNhd ℂ B (ball 0 R₁) ∧
      MeromorphicOn.divisor g (ball 0 R₁) = MeromorphicOn.divisor B (ball 0 R₁) ∧
      B 0 ≠ 0 ∧ ‖B 0‖ ≤ 1 ∧ ∀ ζ ∈ sphere (0 : ℂ) R, ‖B ζ‖ = 1 := by
  classical
  intro b mult B
  have hb_ana : ∀ ρ ∈ S, AnalyticOnNhd ℂ (b ρ) (ball 0 R₁) := fun ρ hρ z hz ↦
    ((by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ (R : ℂ) * (x - ρ)) z)).div
      (by fun_prop) (hden_ne ρ hρ z hz)
  have hB_ana : AnalyticOnNhd ℂ B (ball 0 R₁) := fun z hz ↦
    Finset.analyticAt_fun_prod S fun ρ hρ ↦ (hb_ana ρ hρ z hz).pow _
  have ha_univ : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg.analyticAt z
  have hmult_pos : ∀ ρ : ℂ, 0 < mult ρ ↔ g ρ = 0 := fun ρ ↦ by
    have hnn : 0 ≤ MeromorphicOn.divisor g Set.univ ρ := by
      simpa using MeromorphicOn.AnalyticOnNhd.divisor_nonneg (U := Set.univ)
        (fun z _ ↦ hg.analyticAt z) ρ
    rw [← mem_divisor_support_iff_of_zero_ne hg hg0_ne, Function.mem_support]
    dsimp [mult]; constructor <;> intro h <;> omega
  have hB_ord : ∀ z ∈ ball (0 : ℂ) R₁, meromorphicOrderAt B z = meromorphicOrderAt g z := by
    intro z hz
    have hprod_ord := meromorphicOrderAt_fun_prod (s := S)
      (f := fun ρ x ↦ (b ρ x) ^ mult ρ) (x := z)
      fun ρ hρ ↦ ((hb_ana ρ hρ z hz).pow _).meromorphicAt
    have hterm : ∀ ρ ∈ S, meromorphicOrderAt (fun x ↦ (b ρ x) ^ mult ρ) z =
        if z = ρ then ((mult ρ : ℕ) : WithTop ℤ) else 0 := fun ρ hρ ↦ by
      have hfactor : b ρ = (fun x : ℂ ↦ x - ρ) *
          (fun x : ℂ ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * x)) := by funext x; dsimp [b]; ring
      have hg_ana : AnalyticAt ℂ (fun x : ℂ ↦ (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * x)) z :=
        analyticAt_const.div (by fun_prop) (hden_ne ρ hρ z hz)
      have hg_ne : (R : ℂ) / ((R : ℂ) ^ 2 - conj ρ * z) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (hden_ne ρ hρ z hz)
      have hb_ord : meromorphicOrderAt (b ρ) z = if z = ρ then 1 else 0 := by
        rw [hfactor, meromorphicOrderAt_mul (by fun_prop) hg_ana.meromorphicAt,
          hg_ana.meromorphicOrderAt_eq, hg_ana.analyticOrderAt_eq_zero.mpr hg_ne]
        simp only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, add_zero]
        split_ifs with hzr
        · subst hzr; exact meromorphicOrderAt_id_sub_const (𝕜 := ℂ)
        · have hsub : AnalyticAt ℂ (fun x : ℂ ↦ x - ρ) z := by fun_prop
          rw [hsub.meromorphicOrderAt_eq, hsub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzr)]
          simp [ENat.map_zero]
      rw [show (fun x ↦ (b ρ x) ^ mult ρ) = (b ρ) ^ mult ρ from rfl,
        meromorphicOrderAt_pow (hb_ana ρ hρ z hz).meromorphicAt, hb_ord]
      split_ifs <;> simp
    have hne_top := ha_univ.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨0, Set.mem_univ _, hg0_ne⟩ (Set.mem_univ z)
    have hmg : meromorphicOrderAt g z = (mult z : ℤ) := by
      have hd := ha_univ.meromorphicOn.divisor_apply (Set.mem_univ z)
      rw [analyticOnNhd_divisor_apply_natCast hg z] at hd
      rw [← WithTop.coe_untop₀_of_ne_top hne_top, ← hd]
    rw [hprod_ord, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq S z (fun ρ ↦ ((mult ρ : ℕ) : WithTop ℤ)), hmg]
    split_ifs with hzS
    · rfl
    · have hz_ne : g z ≠ 0 := fun hzero ↦ by
        rcases lt_trichotomy ‖z‖ R with hlt | heq | hgt
        · exact hzS ((hmemS z).mpr ⟨hlt, (mem_divisor_support_iff_of_zero_ne hg hg0_ne).mpr hzero⟩)
        · exact hgood z (by simpa [Metric.mem_sphere, dist_zero_right] using heq) hzero
        · exact hout z hz hgt hzero
      have h0 : mult z = 0 := by
        by_contra hne; exact hz_ne ((hmult_pos z).mp (Nat.pos_of_ne_zero hne))
      simp [h0]
  have hdiv_eq : MeromorphicOn.divisor g (ball 0 R₁) = MeromorphicOn.divisor B (ball 0 R₁) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) R₁
    · rw [(ha_univ.mono (Set.subset_univ _)).meromorphicOn.divisor_apply hz,
        hB_ana.meromorphicOn.divisor_apply hz, hB_ord z hz]
    · simp [hz]
  have hB0 : B 0 ≠ 0 := by
    change (∏ ρ ∈ S, (b ρ 0) ^ mult ρ) ≠ 0; rw [Finset.prod_ne_zero_iff]; intro ρ hρ
    have hρ0 : ρ ≠ 0 := fun h0 ↦ hg0_ne <| by
      have h := (mem_divisor_support_iff_of_zero_ne hg hg0_ne).mp ((hmemS ρ).mp hρ).2
      rwa [h0] at h
    refine pow_ne_zero _ (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne')
      (by simpa using hρ0)) ?_)
    dsimp [b]; simpa using pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hRpos.ne')
  have hB0_le : ‖B 0‖ ≤ 1 := by
    dsimp [B]; rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
    rw [norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_; dsimp [b]
    simp only [zero_sub, mul_zero, sub_zero, norm_div, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    have hρR : ‖ρ‖ < R := ((hmemS ρ).mp hρ).1
    rw [div_le_one (by positivity)]; nlinarith
  have hB_sphere : ∀ ζ ∈ sphere (0 : ℂ) R, ‖B ζ‖ = 1 := fun ζ hζ ↦ by
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    dsimp [B]; rw [norm_prod]
    exact Finset.prod_eq_one fun ρ hρ ↦ by
      rw [norm_pow, norm_blaschkeFactor_eq_one hRpos ((hmemS ρ).mp hρ).1 hζR, one_pow]
  exact ⟨hb_ana, hB_ana, hdiv_eq, hB0, hB0_le, hB_sphere⟩

private lemma blaschke_exp_second_deriv_bound {g B L : ℂ → ℂ} {R R₁ C : ℝ} (hR : 4 < R)
    (hRR₁ : R < R₁) (hC : 1 ≤ C) (hg0 : g 0 = 1) (hB0 : B 0 ≠ 0) (hB0_le : ‖B 0‖ ≤ 1)
    (hB_sphere : ∀ ζ ∈ sphere (0 : ℂ) R, ‖B ζ‖ = 1)
    (hgrowth : ∀ ζ ∈ sphere (0 : ℂ) R, ‖g ζ‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ)))
    (hL_diff : DifferentiableOn ℂ L (ball 0 R₁))
    (hL_eq : EqOn g (fun z ↦ B z * Complex.exp (L z)) (ball 0 R₁)) :
    ‖deriv (deriv L) 0‖ ≤ 64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hR₁_pos : 0 < R₁ := hRpos.trans hRR₁
  have hcl_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) R₁ := Metric.closedBall_subset_ball hRR₁
  have hL_re_le : ∀ z ∈ ball (0 : ℂ) R, (L z).re ≤ Real.log C + R ^ (3 / 2 : ℝ) := fun z hz ↦ by
    have hd : DifferentiableOn ℂ (fun x ↦ Complex.exp (L x)) (ball 0 R₁) :=
      fun x hx ↦ (hL_diff x hx).cexp
    have hexp_diff : DiffContOnCl ℂ (fun x ↦ Complex.exp (L x)) (ball 0 R) :=
      ⟨hd.mono (Metric.ball_subset_ball hRR₁.le),
        by rw [closure_ball (0 : ℂ) hRpos.ne']; exact hd.continuousOn.mono hcl_sub⟩
    have hbd_fr : ∀ ζ ∈ frontier (ball (0 : ℂ) R),
        ‖Complex.exp (L ζ)‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ)) := fun ζ hζ ↦ by
      have hζs : ζ ∈ sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hζ
      have heq := congrArg norm (hL_eq (hcl_sub (Metric.sphere_subset_closedBall hζs)))
      rw [norm_mul, hB_sphere ζ hζs, one_mul] at heq; exact heq ▸ hgrowth ζ hζs
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hexp_diff
      hbd_fr (subset_closure hz)
    rw [Complex.norm_exp] at hmax
    rw [← (by rw [Real.log_mul (by linarith : 0 < C).ne' (Real.exp_ne_zero _), Real.log_exp] :
      Real.log (C * Real.exp (R ^ (3 / 2 : ℝ))) = Real.log C + R ^ (3 / 2 : ℝ))]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hmax
  set M : ℝ := Real.log C + R ^ (3 / 2 : ℝ) + 1
  have hMpos : 0 < M := by have := Real.log_nonneg hC; dsimp [M]; positivity
  set f : ℂ → ℂ := fun z ↦ L z - L 0
  have hf_diff : DifferentiableOn ℂ f (ball 0 R₁) := hL_diff.sub_const (L 0)
  have hf_re : Set.MapsTo f (ball (0 : ℂ) R) {z : ℂ | z.re ≤ M} := fun z hz ↦ by
    change (L z - L 0).re ≤ M
    have hL0_re : 0 ≤ (L 0).re := by
      have hnorm := congrArg norm (hL_eq (Metric.mem_ball_self hR₁_pos))
      rw [hg0, norm_one, norm_mul, Complex.norm_exp] at hnorm
      have hexp_ge : 1 ≤ Real.exp (L 0).re := by
        have hpos : 0 < ‖B 0‖ := norm_pos_iff.mpr hB0; nlinarith [Real.exp_pos (L 0).re]
      exact Real.one_le_exp_iff.mp hexp_ge
    simp only [sub_re]; linarith [hL_re_le z hz]
  have hf_half : ∀ z ∈ closedBall (0 : ℂ) (R / 2), ‖f z‖ ≤ 2 * M := fun z hz ↦ by
    have hzR2 : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzball : z ∈ ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
    refine (Complex.borelCaratheodory_zero hMpos (hf_diff.mono (Metric.ball_subset_ball hRR₁.le))
      hf_re hRpos hzball (by simp [f])).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsub : closedBall (0 : ℂ) (R / 4) ⊆ closedBall (0 : ℂ) (R / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsub1 : closedBall (0 : ℂ) (R / 2) ⊆ ball (0 : ℂ) R₁ :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcl_sub
  have hf_cl : DiffContOnCl ℂ f (ball 0 (R / 4)) :=
    ⟨hf_diff.mono (Metric.ball_subset_closedBall.trans (hsub.trans hsub1)), by
      rw [closure_ball (0 : ℂ) (by positivity)]; exact hf_diff.continuousOn.mono (hsub.trans hsub1)⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by positivity : 0 < R / 4) hf_cl (C := 2 * M)
    fun z hz ↦ hf_half z (hsub (Metric.sphere_subset_closedBall hz))
  have hderiv_eq : iteratedDeriv 2 f 0 = deriv (deriv L) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hR₁_pos)] with z hz
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const _).deriv)
  rw [hderiv_eq] at hcauchy
  refine hcauchy.trans (le_of_eq ?_)
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac]; field_simp [hRpos.ne']; ring

private lemma blaschke_second_deriv_bound_at_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 1) {R C : ℝ} (hR : 4 < R) (hC : 1 ≤ C)
    (hgood : ∀ ζ ∈ sphere (0 : ℂ) R, g ζ ≠ 0)
    (hgrowth : ∀ ζ ∈ sphere (0 : ℂ) R, ‖g ζ‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ))) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ ∈ (MeromorphicOn.divisor g Set.univ).support ∧ ‖ρ‖ < R) ∧
      (∀ ρ : (MeromorphicOn.divisor g Set.univ).support, ‖(ρ : ℂ)‖ < R → (ρ : ℂ) ∈ S) ∧
      ‖deriv (logDeriv g) 0 +
          ∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - ρ) ^ 2‖ ≤
        (1 / R ^ 2) * (∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 := by
  classical
  have hRpos : 0 < R := by linarith
  have hg0_ne : g 0 ≠ 0 := by simp [hg0]
  let supp := (MeromorphicOn.divisor g Set.univ).support
  let mult : ℂ → ℕ := fun ρ ↦ (MeromorphicOn.divisor g Set.univ ρ).toNat
  set S : Finset ℂ := (MeromorphicOn.divisor_finite_inter_support (f := g)
    (R := ball (0 : ℂ) R) isBounded_ball (Set.subset_univ _)).toFinset with hS_def
  have hmemS : ∀ ρ : ℂ, ρ ∈ S ↔ ‖ρ‖ < R ∧ ρ ∈ supp := fun ρ ↦ by
    simp [hS_def, Metric.mem_ball, dist_zero_right, supp]
  have hfin_out : ({z : ℂ | (z ∈ supp ∧ R < ‖z‖) ∧ ‖z‖ ≤ R + 1}).Finite :=
    (MeromorphicOn.divisor_finite_inter_support (f := g)
      (R := closedBall (0 : ℂ) (R + 1)) isBounded_closedBall (Set.subset_univ _)).subset
      fun _ ⟨⟨hz, _⟩, hle⟩ ↦ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hz⟩
  set T : Finset ℂ := hfin_out.toFinset
  set r_out : ℝ := if hT : T.Nonempty then T.inf' hT (fun z ↦ ‖z‖) else R + 1
  have hr_out_gt : R < r_out := by
    dsimp [r_out]; split_ifs with hT
    · rw [Finset.lt_inf'_iff]; intro z hz
      exact (by simpa [T] using hz : (z ∈ supp ∧ R < ‖z‖) ∧ ‖z‖ ≤ R + 1).1.2
    · linarith
  have hr_out_le : r_out ≤ R + 1 := by
    dsimp [r_out]; split_ifs with hT
    · obtain ⟨z, hz⟩ := hT
      exact (Finset.inf'_le (fun z ↦ ‖z‖) hz).trans
        (by simpa [T] using hz : (z ∈ supp ∧ R < ‖z‖) ∧ ‖z‖ ≤ R + 1).2
    · exact le_rfl
  set r_pole : ℝ := if hS : S.Nonempty then S.inf' hS (fun ρ ↦ R ^ 2 / ‖ρ‖) else R + 1
  have hρ_pos_of_mem : ∀ ρ ∈ S, 0 < ‖ρ‖ := fun ρ hρ ↦ norm_pos_iff.mpr fun h0 ↦ by
    have hz0 := (mem_divisor_support_iff_of_zero_ne hg hg0_ne).mp ((hmemS ρ).mp hρ).2
    rw [h0] at hz0; exact hg0_ne hz0
  have hr_pole_gt : R < r_pole := by
    dsimp [r_pole]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro ρ hρ
      have hρR : ‖ρ‖ < R := ((hmemS ρ).mp hρ).1
      rw [lt_div_iff₀ (hρ_pos_of_mem ρ hρ)]; nlinarith
    · linarith
  set R₁ : ℝ := min ((R + r_out) / 2) ((R + r_pole) / 2)
  have hRR₁ : R < R₁ := lt_min (by linarith) (by linarith)
  have hR₁_pos : 0 < R₁ := hRpos.trans hRR₁
  have hden_ne : ∀ ρ ∈ S, ∀ z ∈ ball (0 : ℂ) R₁, (R : ℂ) ^ 2 - conj ρ * z ≠ 0 := by
    intro ρ hρ z hz h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hRpos] at hnorm
    have hzR₁ : ‖z‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hρ0 := hρ_pos_of_mem ρ hρ
    have hle : r_pole ≤ R ^ 2 / ‖ρ‖ := by
      dsimp [r_pole]; split_ifs with hS
      · exact Finset.inf'_le (fun x ↦ R ^ 2 / ‖x‖) hρ
      · exact absurd ⟨ρ, hρ⟩ hS
    have h2 : ‖ρ‖ * R₁ < R ^ 2 := by
      rw [← lt_div_iff₀' hρ0]; exact ((min_le_right _ _).trans_lt (by linarith)).trans_le hle
    have h1 : ‖ρ‖ * ‖z‖ < ‖ρ‖ * R₁ := mul_lt_mul_of_pos_left hzR₁ hρ0
    linarith
  have hout : ∀ z ∈ ball (0 : ℂ) R₁, R < ‖z‖ → g z ≠ 0 := fun z hz hgt hzero ↦ by
    have hzR₁ : ‖z‖ < R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hR₁_out : R₁ < r_out := (min_le_left _ _).trans_lt (by linarith)
    have hzT : z ∈ T := by
      simpa [T] using ⟨⟨(mem_divisor_support_iff_of_zero_ne hg hg0_ne).mpr hzero, hgt⟩,
        hzR₁.le.trans (hR₁_out.le.trans hr_out_le)⟩
    have hr_le : r_out ≤ ‖z‖ := by
      dsimp [r_out]; split_ifs with hT
      · exact Finset.inf'_le (fun x ↦ ‖x‖) hzT
      · exact absurd ⟨z, hzT⟩ hT
    linarith
  set b : ℂ → ℂ → ℂ := fun ρ z ↦ ((R : ℂ) * (z - ρ)) / ((R : ℂ) ^ 2 - conj ρ * z)
  set B : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (b ρ z) ^ mult ρ
  obtain ⟨hb_ana, hB_ana, hdiv_eq, hB0, hB0_le, hB_sphere⟩ :=
    blaschke_prod_order_eq hg hg0_ne hRpos hgood hmemS hden_ne hout
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    ((convex_ball (0 : ℂ) R₁).isSimplyConnected (Metric.nonempty_ball.mpr hR₁_pos))
    isOpen_ball (fun z _ ↦ hg.analyticAt z) hB_ana
    ⟨0, Metric.mem_ball_self hR₁_pos, hg0_ne⟩ ⟨0, Metric.mem_ball_self hR₁_pos, hB0⟩ hdiv_eq
  have hiter_bd := blaschke_exp_second_deriv_bound hR hRR₁ hC hg0 hB0 hB0_le hB_sphere hgrowth
    hL_diff hL_eq
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) R₁ := Metric.mem_ball_self hR₁_pos
  have hlogDeriv_ev : logDeriv g =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (∑ ρ ∈ S, (mult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))) + deriv L z := by
    filter_upwards [isOpen_ball.mem_nhds h0_ball,
      (hB_ana 0 h0_ball).continuousAt.eventually_ne hB0] with z hz hBz
    have hg_ev : g =ᶠ[𝓝 z] fun x ↦ B x * Complex.exp (L x) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx using hL_eq hx
    have hld_eq : logDeriv g z = logDeriv (fun x ↦ B x * Complex.exp (L x)) z := by
      rw [logDeriv_apply, logDeriv_apply, hg_ev.deriv_eq, hg_ev.eq_of_nhds]
    have hdL : DifferentiableAt ℂ L z := hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hld_mul := logDeriv_fun_mul (f := B) (g := fun x ↦ Complex.exp (L x)) z hBz
      (Complex.exp_ne_zero (L z)) (hB_ana z hz).differentiableAt hdL.cexp
    have hld_exp : logDeriv (fun x ↦ Complex.exp (L x)) z = deriv L z := by
      rw [logDeriv_apply, (hdL.hasDerivAt.cexp).deriv,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hld_B : logDeriv B z = ∑ ρ ∈ S, (mult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)) := by
      have hne_fac : ∀ ρ ∈ S, (b ρ z) ^ mult ρ ≠ 0 :=
        fun ρ hρ ↦ (Finset.prod_ne_zero_iff.mp hBz) ρ hρ
      rw [show B = fun x ↦ ∏ ρ ∈ S, (b ρ x) ^ mult ρ from rfl,
        logDeriv_fun_prod (s := S) (f := fun ρ x ↦ (b ρ x) ^ mult ρ) (x := z)
          hne_fac (fun ρ hρ ↦ ((hb_ana ρ hρ z hz).pow _).differentiableAt)]
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hbz_ne : b ρ z ≠ 0 := fun h0 ↦ by
        have hne_d := Function.mem_support.mp ((hmemS ρ).mp hρ).2
        have hnn : 0 ≤ MeromorphicOn.divisor g Set.univ ρ := by
          simpa using MeromorphicOn.AnalyticOnNhd.divisor_nonneg (U := Set.univ)
            (fun x _ ↦ hg.analyticAt x) ρ
        have hpos : 0 < mult ρ := by dsimp [mult]; omega
        have h1 := hne_fac ρ hρ; rw [h0, zero_pow hpos.ne'] at h1; exact h1 rfl
      have hzr : z - ρ ≠ 0 := fun h0 ↦ hbz_ne (by simp [b, h0])
      have hdenz : (R : ℂ) ^ 2 - conj ρ * z ≠ 0 := hden_ne ρ hρ z hz
      rw [logDeriv_fun_pow (hb_ana ρ hρ z hz).differentiableAt]; congr 1
      have hnum : HasDerivAt (fun x : ℂ ↦ (R : ℂ) * (x - ρ)) (R : ℂ) z := by
        simpa using ((hasDerivAt_id' z).sub_const ρ).const_mul (R : ℂ)
      have hden : HasDerivAt (fun x : ℂ ↦ (R : ℂ) ^ 2 - conj ρ * x) (-conj ρ) z :=
        (((hasDerivAt_id' z).const_mul (conj ρ)).const_sub ((R : ℂ) ^ 2)).congr_deriv (by ring)
      have hdb : HasDerivAt (b ρ)
          (((R : ℂ) * ((R : ℂ) ^ 2 - conj ρ * z) - (R : ℂ) * (z - ρ) * (-conj ρ)) /
            ((R : ℂ) ^ 2 - conj ρ * z) ^ 2) z := hnum.div hden hdenz
      rw [logDeriv_apply, hdb.deriv]; dsimp [b]
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
      field_simp [hRc, hzr, hdenz]; ring
    rw [hld_eq, hld_mul, hld_exp, hld_B]
  have hderiv_rhs : HasDerivAt (fun z ↦ (∑ ρ ∈ S, (mult ρ : ℂ) *
        ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))) + deriv L z)
      ((∑ ρ ∈ S, (mult ρ : ℂ) *
        (-((0 - ρ) ^ 2)⁻¹ + (conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * 0) ^ 2)) +
        deriv (deriv L) 0) 0 := by
    have hsum_d : HasDerivAt (fun z ↦ ∑ ρ ∈ S, (mult ρ : ℂ) *
          ((z - ρ)⁻¹ + conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)))
        (∑ ρ ∈ S, (mult ρ : ℂ) *
          (-((0 - ρ) ^ 2)⁻¹ + (conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * 0) ^ 2)) 0 := by
      refine HasDerivAt.fun_sum fun ρ hρ ↦ ?_
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - ρ)⁻¹) (-((0 - ρ) ^ 2)⁻¹) 0 :=
        (((hasDerivAt_id' 0).sub_const ρ).inv
          (by simpa using norm_pos_iff.mp (hρ_pos_of_mem ρ hρ))).congr_deriv (by ring)
      have hden : HasDerivAt (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj ρ * z) (-conj ρ) 0 :=
        (((hasDerivAt_id' 0).const_mul (conj ρ)).const_sub ((R : ℂ) ^ 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun z : ℂ ↦ conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))
          ((conj ρ) ^ 2 / ((R : ℂ) ^ 2 - conj ρ * 0) ^ 2) 0 :=
        ((hasDerivAt_const 0 (conj ρ)).div hden (hden_ne ρ hρ 0 h0_ball)).congr_deriv (by ring)
      exact (h1.add h2).const_mul _
    exact hsum_d.add
      ((hL_diff.analyticOnNhd isOpen_ball 0 h0_ball).deriv.differentiableAt).hasDerivAt
  refine ⟨S, fun ρ hρ ↦ ⟨((hmemS ρ).mp hρ).2, ((hmemS ρ).mp hρ).1⟩,
    fun ρ hρ ↦ (hmemS ρ).mpr ⟨hρ, ρ.property⟩, ?_⟩
  have hcancel : deriv (logDeriv g) 0 + ∑ ρ ∈ S, (mult ρ : ℂ) / (0 - ρ) ^ 2 =
      (∑ ρ ∈ S, (mult ρ : ℂ) * ((conj ρ) ^ 2 / (R : ℂ) ^ 4)) + deriv (deriv L) 0 := by
    rw [hlogDeriv_ev.deriv_eq, hderiv_rhs.deriv, add_right_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_; simp only [mul_zero, sub_zero]; ring
  rw [hcancel]
  have hsum_bd : ‖∑ ρ ∈ S, (mult ρ : ℂ) * ((conj ρ) ^ 2 / (R : ℂ) ^ 4)‖ ≤
      (1 / R ^ 2) * ∑ ρ ∈ S, (mult ρ : ℝ) := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    have hρR : ‖ρ‖ < R := ((hmemS ρ).mp hρ).1
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow, Complex.norm_conj, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    have hnum : ‖ρ‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg ρ]) hρR.le
    have hterm_le : ‖ρ‖ ^ 2 / R ^ 4 ≤ 1 / R ^ 2 :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hRpos.ne'])
    exact (mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (_root_.add_le_add hsum_bd hiter_bd)

private lemma deriv_logDeriv_at_zero_eq_of_zero_eq_one {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 = 1) (hg_ord : TauCeti.OrderLE g 1) :
    deriv (logDeriv g) 0 =
      -∑' ρ : (MeromorphicOn.divisor g Set.univ).support,
        ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - (ρ : ℂ)) ^ 2 := by
  classical
  have hg0_ne : g 0 ≠ 0 := by simp [hg0]
  have hsum_sq : Summable (fun ρ : (MeromorphicOn.divisor g Set.univ).support ↦
      ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - (ρ : ℂ)) ^ 2) := by
    refine Summable.of_norm
      ((hg_ord.summable_divisor_mul_norm_rpow hg (p := 2) (by norm_num)).congr fun ρ ↦ ?_)
    have hcast : ((MeromorphicOn.divisor g Set.univ ρ : ℤ) : ℝ) =
        ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ) := by
      rw [analyticOnNhd_divisor_apply_natCast hg ρ]; norm_cast
    rw [hcast, norm_div, Complex.norm_natCast, norm_pow, zero_sub, norm_neg,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]
  rw [eq_neg_iff_add_eq_zero]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hsum_sq.hasSum) (ε / 3) (by linarith)
  set R_F : ℝ := if h : F₀.Nonempty then F₀.sup' h (fun ρ ↦ ‖(ρ : ℂ)‖) + 1 else 1
  obtain ⟨C_g, _, hgrowth_ev⟩ := (hg_ord.isBigO (by norm_num : (1 : ℝ) < 3 / 2)).exists_pos
  obtain ⟨L_g, _, hL_g⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hgrowth_ev.bound
  obtain ⟨C_cnt, _, hcnt_ev⟩ :=
    hg_ord.eventually_sum_divisor_le hg (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨L_cnt, hL_cnt⟩ := Filter.eventually_atTop.mp hcnt_ev
  set C : ℝ := max C_g 1; have hC1 : 1 ≤ C := le_max_right _ _
  have hsqrt_tendsto : Tendsto (fun R : ℝ ↦
      (C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R) atTop (𝓝 0) := by
    have hsq : Tendsto Real.sqrt atTop atTop := Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩
    simpa using tendsto_const_nhds.div_atTop hsq
  obtain ⟨L_eps, hL_eps⟩ := (Metric.tendsto_atTop.mp hsqrt_tendsto) (ε / 3) (by linarith)
  obtain ⟨R, hR_mem, hgood⟩ :=
    exists_good_radius_of_zero_ne hg hg0_ne (max (max 4 (max R_F L_g)) (max L_cnt L_eps))
  have hR_gt : 4 < R := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hR_mem.1
  have hRpos : 0 < R := by linarith
  have hR_RF : R_F < R :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt hR_mem.1
  have hR_Lg : L_g ≤ R :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hR_mem.1.le
  have hgrowth : ∀ ζ ∈ sphere (0 : ℂ) R, ‖g ζ‖ ≤ C * Real.exp (R ^ (3 / 2 : ℝ)) := fun ζ hζ ↦ by
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hb := hL_g (show ζ ∈ {x : ℂ | L_g ≤ ‖x‖} by simp [hζR, hR_Lg])
    change ‖g ζ‖ ≤ C_g * ‖Real.exp (‖ζ‖ ^ (3 / 2 : ℝ))‖ at hb
    simp only [Real.norm_eq_abs, Real.abs_exp, hζR] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  obtain ⟨S, hS_sub, hS_sup, hbd⟩ := blaschke_second_deriv_bound_at_zero hg hg0 hR_gt hC1 hgood
    hgrowth
  set F : Finset (MeromorphicOn.divisor g Set.univ).support := S.attach.map
    ⟨fun x ↦ ⟨x.val, (hS_sub x.val x.property).1⟩, fun _ _ h ↦
      Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hF_sup : F₀ ⊆ F := fun ρ hρ ↦ by
    have hρR : ‖(ρ : ℂ)‖ < R := by
      have hle : ‖(ρ : ℂ)‖ + 1 ≤ R_F := by
        dsimp [R_F]; split_ifs with hF0
        · linarith [Finset.le_sup' (fun x : (MeromorphicOn.divisor g Set.univ).support ↦
            ‖(x : ℂ)‖) hρ]
        · exact absurd ⟨ρ, hρ⟩ hF0
      linarith
    exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hS_sup ρ hρR⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  set sumS : ℂ := ∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - ρ) ^ 2
  set sumT : ℂ := ∑' ρ : (MeromorphicOn.divisor g Set.univ).support,
    ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - (ρ : ℂ)) ^ 2
  have htail : ‖sumS - sumT‖ < ε / 3 := by
    have hsum_eq : ∑ ρ ∈ F, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - (ρ : ℂ)) ^ 2 =
        sumS := by
      rw [Finset.sum_map]
      exact Finset.sum_attach S fun ρ ↦
        ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℂ) / (0 - ρ) ^ 2
    rw [← hsum_eq, ← dist_eq_norm]; exact hF₀ F hF_sup
  have hcnt : (∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)) ≤
      C_cnt * R ^ (3 / 2 : ℝ) := by
    let subS := {ρ : (MeromorphicOn.divisor g Set.univ).support | (ρ : ℂ) ∈ S}
    let emb : {x // x ∈ S} ↪ subS :=
      ⟨fun x ↦ ⟨⟨x.val, (hS_sub x.val x.property).1⟩, x.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun u : subS ↦ (u.val : ℂ)) h)⟩
    have hF_count : (∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)) =
        ∑' ρ : subS, (MeromorphicOn.divisor g Set.univ ρ.val : ℝ) := by
      rw [tsum_eq_sum (s := S.attach.map emb) (fun x hx ↦ absurd (Finset.mem_map.mpr
        ⟨⟨(x.val : ℂ), x.property⟩, Finset.mem_attach _ _, Subtype.ext (Subtype.ext rfl)⟩) hx),
        Finset.sum_map, ← Finset.sum_attach S fun ρ ↦
          ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ((MeromorphicOn.divisor g Set.univ x.val).toNat : ℝ) =
        (MeromorphicOn.divisor g Set.univ x.val : ℝ)
      rw [analyticOnNhd_divisor_apply_natCast hg x.val]; norm_cast
    rw [hF_count]
    exact (AnalyticOnNhd.tsum_divisor_subtype_le_sum_closedBall (fun z _ ↦ hg.analyticAt z)
      subS fun ρ hρ ↦ (hS_sub ρ hρ).2.le).trans
      (hL_cnt R ((le_max_left _ _).trans (le_max_right _ _) |>.trans hR_mem.1.le))
  have hR_32 : R ^ (3 / 2 : ℝ) / R ^ 2 = 1 / Real.sqrt R := by
    rw [show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, Real.rpow_sub hRpos, Real.rpow_two,
      ← Real.sqrt_eq_rpow]; field_simp [hRpos.ne', (Real.sqrt_pos.mpr hRpos).ne']
  have h1_le : 1 / R ^ 2 ≤ 1 / Real.sqrt R := by
    rw [_root_.one_div_le_one_div (by positivity) (Real.sqrt_pos.mpr hRpos)]
    have hsq : Real.sqrt R ≤ R := Real.sqrt_le_iff.mpr ⟨hRpos.le, by nlinarith⟩; nlinarith
  have herr_le : (1 / R ^ 2) * (∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)) +
      64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 ≤
      (C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R := by
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
    calc (1 / R ^ 2) * (∑ ρ ∈ S, ((MeromorphicOn.divisor g Set.univ ρ).toNat : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2
        ≤ (1 / R ^ 2) * (C_cnt * R ^ (3 / 2 : ℝ)) +
          64 * (Real.log C + R ^ (3 / 2 : ℝ) + 1) / R ^ 2 := by gcongr
      _ = (C_cnt + 64) * (R ^ (3 / 2 : ℝ) / R ^ 2) + 64 * (Real.log C + 1) * (1 / R ^ 2) := by ring
      _ ≤ (C_cnt + 64) * (1 / Real.sqrt R) + 64 * (Real.log C + 1) * (1 / Real.sqrt R) := by
          rw [hR_32]; gcongr
      _ = (C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R := by ring
  have herr_lt : (C_cnt + 64 * (Real.log C + 1) + 64) / Real.sqrt R < ε / 3 := by
    have h := hL_eps R (((le_max_right _ _).trans (le_max_right _ _)).trans hR_mem.1.le)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by have := Real.log_nonneg hC1; positivity)] at h
  have htri : ‖deriv (logDeriv g) 0 + sumT‖ ≤ ‖deriv (logDeriv g) 0 + sumS‖ + ‖sumS - sumT‖ := by
    rw [show deriv (logDeriv g) 0 + sumT = (deriv (logDeriv g) 0 + sumS) - (sumS - sumT) by ring]
    exact norm_sub_le _ _
  linarith

section PartialFraction

variable {d : AnalyticLFunctionData}

/-- Exact derivative of `logDeriv d.entireCompletion`: away from the zeros of `d.entireCompletion`,
$$(Λ_0'/Λ_0)'(w) = -\sum_{\rho} \frac{m(\rho)}{(w - \rho)^2}.$$ -/
theorem deriv_logDeriv_entireCompletion_eq (hM : d.HasMeromorphicContinuation)
    (hord : TauCeti.OrderLE d.entireCompletion 1) {w : ℂ} (hw : d.entireCompletion w ≠ 0) :
    deriv (logDeriv d.entireCompletion) w =
      -∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) / (w - (ρ : ℂ)) ^ 2 := by
  let g : ℂ → ℂ := fun z ↦ (d.entireCompletion w)⁻¹ * d.entireCompletion (z + w)
  have hg_diff : Differentiable ℂ g :=
    (hM.differentiable_entireCompletion.comp (differentiable_id.add_const w)).const_mul _
  have hderiv_g := deriv_logDeriv_at_zero_eq_of_zero_eq_one hg_diff
    (by simp [g, inv_mul_cancel₀ hw])
    (by simpa [g] using (hord.comp_mul_add 1 w).const_mul (d.entireCompletion w)⁻¹)
  have hlogDeriv_eq : logDeriv g = fun z ↦ logDeriv d.entireCompletion (z + w) := by
    funext z
    rw [logDeriv_const_mul z (d.entireCompletion w)⁻¹ (inv_ne_zero hw),
      logDeriv_apply, logDeriv_apply]
    have hd : deriv (fun u ↦ d.entireCompletion (u + w)) z = deriv d.entireCompletion (z + w) := by
      simpa [Function.comp_def] using
        ((hM.differentiable_entireCompletion (z + w)).hasDerivAt.comp z
          ((hasDerivAt_id' z).add_const w)).deriv
    rw [hd]
  have hd_eq : deriv (logDeriv g) 0 = deriv (logDeriv d.entireCompletion) w := by
    rw [hlogDeriv_eq]
    have hana := hM.analyticAt_entireCompletion w
    have hld_diff : DifferentiableAt ℂ (logDeriv d.entireCompletion) w :=
      (hana.deriv.div hana hw).differentiableAt
    simpa [Function.comp_def] using
      (hld_diff.hasDerivAt.comp_of_eq (0 : ℂ) ((hasDerivAt_id' 0).add_const w)
        (zero_add w).symm).deriv
  have hdiv_eq := divisor_shift_mul_eq hM.differentiable_entireCompletion (inv_ne_zero hw) w
  let e := shiftZeroEquiv hM (c := (d.entireCompletion w)⁻¹) (z₀ := w) (inv_ne_zero hw)
  have he_val : ∀ ρ : d.completedZeroSupport, (e ρ : ℂ) = (ρ : ℂ) - w := fun _ ↦ rfl
  rw [← hd_eq, hderiv_g]; congr 1; rw [← e.tsum_eq]; congr 1; funext ρ
  rw [he_val, hdiv_eq, sub_add_cancel, completedZeroMult_def]; congr 1; ring

/-! ### Paired Hadamard partial fraction -/

private noncomputable def reflEquivCompletedZeros (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation) :
    d.completedZeroSupport ≃ d.completedZeroSupport where
  toFun ρ := ⟨1 - (ρ : ℂ), by
    have h := hfe.divisor_entireCompletion_one_sub hM (ρ : ℂ)
    rw [EqOffZero.entireCompletion_eq ((isSelfDualOffZero_iff d).mp hsd)] at h
    exact mem_completedZeroSupport_of_mem_divisor
      (h ▸ mem_divisor_of_mem_completedZeroSupport ρ.property)⟩
  invFun ρ := ⟨1 - (ρ : ℂ), by
    have h := hfe.divisor_entireCompletion_one_sub hM (ρ : ℂ)
    rw [EqOffZero.entireCompletion_eq ((isSelfDualOffZero_iff d).mp hsd)] at h
    exact mem_completedZeroSupport_of_mem_divisor
      (h ▸ mem_divisor_of_mem_completedZeroSupport ρ.property)⟩
  left_inv ρ := Subtype.ext (by ring)
  right_inv ρ := Subtype.ext (by ring)

private lemma summable_paired_term (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hord : TauCeti.OrderLE d.entireCompletion 1)
    {s : ℂ} (hs : d.entireCompletion s ≠ 0) :
    Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)) := by
  refine Summable.of_norm (Summable.of_norm_bounded_eventually
    (g := fun ρ : d.completedZeroSupport ↦
      4 * ‖2 * s - 1‖ * ((d.completedZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2))
    ((summable_completedZeroMult_div_norm_sq hM hord ⟨s, hs⟩).mul_left (4 * ‖2 * s - 1‖)) ?_)
  filter_upwards [(MeromorphicOn.divisor_norm_sublevel_finite d.entireCompletion
    (2 * ‖s‖ + 2)).eventually_cofinite_notMem] with ρ hρ
  have hgt : 2 * ‖s‖ + 2 < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by linarith [norm_nonneg s]
  have hsρ : s - (ρ : ℂ) ≠ 0 := fun h0 ↦ hs <| by
    rw [sub_eq_zero.mp h0]; exact (mem_completedZeroSupport_iff hM ⟨s, hs⟩).mp ρ.property
  have hs1ρ : s - (1 - (ρ : ℂ)) ≠ 0 := fun h0 ↦ hs <| by
    rw [sub_eq_zero.mp h0, entireCompletion_one_sub hsd hM hfe,
      (mem_completedZeroSupport_iff hM ⟨s, hs⟩).mp ρ.property, mul_zero]
  have hid : (s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹ =
      (2 * s - 1) / ((s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))) := by field_simp [hsρ, hs1ρ]; ring
  have hd1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ : ℂ) s; rw [norm_sub_rev] at this; linarith
  have hd2 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (1 - (ρ : ℂ))‖ := by
    rw [show s - (1 - (ρ : ℂ)) = (ρ : ℂ) - (1 - s) by ring]
    have h2 := norm_sub_norm_le (ρ : ℂ) (1 - s)
    have h3 : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := by simpa using norm_sub_le (1 : ℂ) s
    linarith
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast,
    norm_div, norm_mul]
  have hden : (‖(ρ : ℂ)‖ / 2) ^ 2 ≤ ‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖ := by nlinarith
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden)
    (Nat.cast_nonneg _)).trans_eq (by field_simp [hρpos.ne']; ring)

private lemma hasDerivAt_paired_sum (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hord : TauCeti.OrderLE d.entireCompletion 1)
    {z₀ : ℂ} (hz₀ : d.entireCompletion z₀ ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))
      (-∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) z₀ := by
  classical
  have hopenU : IsOpen {z : ℂ | d.entireCompletion z ≠ 0} :=
    hM.differentiable_entireCompletion.continuous.isOpen_preimage _ isOpen_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenU z₀ hz₀
  set r' : ℝ := r / 2; have hr'_pos : 0 < r' := by dsimp [r']; positivity
  have hsep : ∀ ρ : d.completedZeroSupport, ∀ y ∈ ball z₀ r', r' ≤ ‖y - (ρ : ℂ)‖ := by
    intro ρ y hy
    have hρ_out : r ≤ ‖(ρ : ℂ) - z₀‖ := by
      rw [← dist_eq_norm]; by_contra hlt
      exact hr_sub (not_le.mp hlt) ((mem_completedZeroSupport_iff hM ⟨z₀, hz₀⟩).mp ρ.property)
    have hdist : ‖y - z₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri := norm_add_le ((ρ : ℂ) - y) (y - z₀)
    rw [sub_add_sub_cancel, norm_sub_rev (ρ : ℂ) y] at htri; dsimp [r'] at *; linarith
  have hsep1 : ∀ ρ : d.completedZeroSupport, ∀ y ∈ ball z₀ r', r' ≤ ‖y - (1 - (ρ : ℂ))‖ :=
    fun ρ y hy ↦ by
      simpa [reflEquivCompletedZeros] using hsep (reflEquivCompletedZeros hsd hM hfe ρ) y hy
  set K : ℝ := 2 * (‖z₀‖ + r') + 2
  have hfinK := MeromorphicOn.divisor_norm_sublevel_finite d.entireCompletion K
  set F_small : Finset d.completedZeroSupport := hfinK.toFinset
  set u : d.completedZeroSupport → ℝ := fun ρ ↦
    if ρ ∈ F_small then (d.completedZeroMult ρ : ℝ) * (2 / r' ^ 2)
    else 8 * ((d.completedZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
  have hu_sum : Summable u := by
    refine ((summable_completedZeroMult_div_norm_sq hM hord ⟨z₀, hz₀⟩).mul_left 8).congr_cofinite ?_
    filter_upwards [F_small.finite_toSet.eventually_cofinite_notMem] with ρ hρ
    simp [u, Finset.mem_coe.not.mp hρ]
  have hg : ∀ ρ : d.completedZeroSupport, ∀ y ∈ ball z₀ r',
      HasDerivAt (fun s : ℂ ↦ (d.completedZeroMult ρ : ℂ) *
          ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))
        ((d.completedZeroMult ρ : ℂ) * (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹))
        y := fun ρ y hy ↦ by
    have hd1 : HasDerivAt (fun s : ℂ ↦ (s - (ρ : ℂ))⁻¹) (-((y - (ρ : ℂ)) ^ 2)⁻¹) y :=
      (((hasDerivAt_id' y).sub_const _).inv
        (norm_pos_iff.mp (hr'_pos.trans_le (hsep ρ y hy)))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℂ ↦ (s - (1 - (ρ : ℂ)))⁻¹)
        (-((y - (1 - (ρ : ℂ))) ^ 2)⁻¹) y :=
      (((hasDerivAt_id' y).sub_const _).inv
        (norm_pos_iff.mp (hr'_pos.trans_le (hsep1 ρ y hy)))).congr_deriv (by ring)
    exact ((hd1.add hd2).const_mul _).congr_deriv (by ring)
  have hg' : ∀ ρ : d.completedZeroSupport, ∀ y ∈ ball z₀ r',
      ‖(d.completedZeroMult ρ : ℂ) * (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹)‖ ≤
        u ρ := fun ρ y hy ↦ by
    have hnorm_tri : ‖(d.completedZeroMult ρ : ℂ) *
          (-((y - (ρ : ℂ)) ^ 2)⁻¹ - ((y - (1 - (ρ : ℂ))) ^ 2)⁻¹)‖ ≤
        (d.completedZeroMult ρ : ℝ) * (1 / ‖y - (ρ : ℂ)‖ ^ 2 + 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2) := by
      rw [norm_mul, Complex.norm_natCast]; gcongr; refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_inv, norm_inv, norm_pow, norm_pow, one_div, one_div]
    refine hnorm_tri.trans ?_; dsimp [u]; split_ifs with hmem
    · have h1 : 1 / ‖y - (ρ : ℂ)‖ ^ 2 ≤ 1 / r' ^ 2 := by gcongr; exact hsep ρ y hy
      have h2 : 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2 ≤ 1 / r' ^ 2 := by gcongr; exact hsep1 ρ y hy
      exact (mul_le_mul_of_nonneg_left (_root_.add_le_add h1 h2) (Nat.cast_nonneg _)).trans_eq
        (by ring)
    · have hgt : K < ‖(ρ : ℂ)‖ := by
        by_contra hle; exact hmem (hfinK.mem_toFinset.2 (not_lt.mp hle))
      have hy_norm : ‖y‖ ≤ ‖z₀‖ + r' := by
        have h := Metric.mem_ball.mp hy; rw [dist_eq_norm] at h
        have := norm_add_le (y - z₀) z₀; rw [sub_add_cancel] at this; linarith
      have hρpos : 0 < ‖(ρ : ℂ)‖ := by dsimp [K] at hgt; linarith [norm_nonneg z₀]
      have hd1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖y - (ρ : ℂ)‖ := by
        have := norm_sub_norm_le (ρ : ℂ) y; rw [norm_sub_rev] at this; dsimp [K] at hgt; linarith
      have hd2 : ‖(ρ : ℂ)‖ / 2 ≤ ‖y - (1 - (ρ : ℂ))‖ := by
        rw [show y - (1 - (ρ : ℂ)) = (ρ : ℂ) - (1 - y) by ring]
        have h2 := norm_sub_norm_le (ρ : ℂ) (1 - y)
        have h3 : ‖(1 : ℂ) - y‖ ≤ 1 + ‖y‖ := by simpa using norm_sub_le (1 : ℂ) y
        dsimp [K] at hgt; linarith
      have h1 : 1 / ‖y - (ρ : ℂ)‖ ^ 2 ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (sq_le_sq' (by linarith [norm_nonneg (y - (ρ : ℂ))]) hd1)).trans_eq
          (by field_simp [hρpos.ne']; ring)
      have h2 : 1 / ‖y - (1 - (ρ : ℂ))‖ ^ 2 ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (sq_le_sq' (by linarith [norm_nonneg (y - (1 - (ρ : ℂ)))]) hd2)).trans_eq
          (by field_simp [hρpos.ne']; ring)
      exact (mul_le_mul_of_nonneg_left (_root_.add_le_add h1 h2) (Nat.cast_nonneg _)).trans_eq
        (by ring)
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
    (convex_ball z₀ r').isPreconnected hg hg' (Metric.mem_ball_self hr'_pos)
    (summable_paired_term hsd hM hfe hord hz₀) (Metric.mem_ball_self hr'_pos)
  have hsum1 := summable_completedZeroMult_div_sub_sq hM hord ⟨z₀, hz₀⟩ (w := z₀)
  have hsum2 : Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2) := by
    refine (hsum1.comp_injective (reflEquivCompletedZeros hsd hM hfe).injective).congr fun ρ ↦ ?_
    simp [reflEquivCompletedZeros, completedZeroMult_one_sub hsd hM hfe]
  have heq_refl : ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 =
      ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2 := by
    rw [← (reflEquivCompletedZeros hsd hM hfe).tsum_eq
      (fun ρ : d.completedZeroSupport ↦ (d.completedZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2)]
    congr 1; funext ρ; simp [reflEquivCompletedZeros, completedZeroMult_one_sub hsd hM hfe]
  refine (hd_tsum.const_mul (1 / 2 : ℂ)).congr_deriv ?_
  have hsplit : ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) *
        (-((z₀ - (ρ : ℂ)) ^ 2)⁻¹ - ((z₀ - (1 - (ρ : ℂ))) ^ 2)⁻¹) =
      -(∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) -
        ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 := by
    have hfun : (fun ρ : d.completedZeroSupport ↦ (d.completedZeroMult ρ : ℂ) *
          (-((z₀ - (ρ : ℂ)) ^ 2)⁻¹ - ((z₀ - (1 - (ρ : ℂ))) ^ 2)⁻¹)) =
        fun ρ : d.completedZeroSupport ↦ -((d.completedZeroMult ρ : ℂ) / (z₀ - (ρ : ℂ)) ^ 2) -
          (d.completedZeroMult ρ : ℂ) / (z₀ - (1 - (ρ : ℂ))) ^ 2 := by funext ρ; ring
    rw [hfun, hsum1.neg.tsum_sub hsum2, tsum_neg]
  rw [hsplit, heq_refl]; ring

/-- **Exact paired Hadamard partial fraction for `d.entireCompletion`**: for every `s` where
`d.entireCompletion s ≠ 0`,
$$\frac{\Lambda_0'(s)}{\Lambda_0(s)} = \frac{1}{2} \sum_{\rho} m(\rho)
\left(\frac{1}{s - \rho} + \frac{1}{s - (1 - \rho)}\right).$$ -/
theorem logDeriv_entireCompletion_eq (hsd : IsSelfDualOffZero d)
    (hM : d.HasMeromorphicContinuation) (hfe : d.HasFunctionalEquation)
    (hord : TauCeti.OrderLE d.entireCompletion 1)
    {s : ℂ} (hs : d.entireCompletion s ≠ 0) :
    logDeriv d.entireCompletion s =
      (1 / 2 : ℂ) * ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹) := by
  set U : Set ℂ := {z : ℂ | d.entireCompletion z ≠ 0}
  set S : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * ∑' ρ : d.completedZeroSupport,
    (d.completedZeroMult ρ : ℂ) * ((z - (ρ : ℂ))⁻¹ + (z - (1 - (ρ : ℂ)))⁻¹)
  have hUo : IsOpen U := hM.differentiable_entireCompletion.continuous.isOpen_preimage _ isOpen_ne
  have hUc : IsPreconnected U := by
    have hcompl : U = d.completedZeroSupportᶜ := by
      ext z; rw [Set.mem_compl_iff, mem_completedZeroSupport_iff hM ⟨s, hs⟩]; rfl
    rw [hcompl]
    exact ((countable_completedZeroSupport d).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hdiff_ld : DifferentiableOn ℂ (logDeriv d.entireCompletion) U := fun z hz ↦ by
    have hana := hM.analyticAt_entireCompletion z
    exact (hana.deriv.div hana hz).differentiableAt.differentiableWithinAt
  have hdiff_S : DifferentiableOn ℂ S U := fun z hz ↦
    (hasDerivAt_paired_sum hsd hM hfe hord hz).differentiableAt.differentiableWithinAt
  have hderiv_eq : U.EqOn (deriv (logDeriv d.entireCompletion)) (deriv S) := fun z hz ↦ by
    rw [deriv_logDeriv_entireCompletion_eq hM hord hz,
      (hasDerivAt_paired_sum hsd hM hfe hord hz).deriv]
  obtain ⟨B, hB⟩ := hUo.exists_eq_add_of_deriv_eq hUc hdiff_ld hdiff_S hderiv_eq
  have h1sU : (1 - s) ∈ U := d.entireCompletion_one_sub_ne_zero hsd hM hfe hs
  have hld_refl : logDeriv d.entireCompletion s + logDeriv d.entireCompletion (1 - s) = 0 := by
    have h1 : logDeriv (fun z : ℂ ↦ d.entireCompletion (1 - z)) s =
        -logDeriv d.entireCompletion (1 - s) := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, neg_div]
    have hfun : (fun z : ℂ ↦ d.entireCompletion (1 - z)) =
        fun z : ℂ ↦ ((-1 : ℂ) ^ totalPolarOrder d * d.rootNumber) * d.entireCompletion z :=
      funext fun z ↦ entireCompletion_one_sub hsd hM hfe z
    have hc : (-1 : ℂ) ^ totalPolarOrder d * d.rootNumber ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (norm_ne_zero_iff.mp (by simp [hfe.norm_rootNumber]))
    rw [hfun, logDeriv_const_mul s _ hc] at h1; linear_combination h1
  have hS_refl : S s + S (1 - s) = 0 := by
    have hterm : ∀ ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℂ) * ((1 - s - (ρ : ℂ))⁻¹ + (1 - s - (1 - (ρ : ℂ)))⁻¹) =
          -((d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)) := by
      intro ρ
      rw [show 1 - s - (ρ : ℂ) = -(s - (1 - (ρ : ℂ))) by ring,
        show 1 - s - (1 - (ρ : ℂ)) = -(s - (ρ : ℂ)) by ring, inv_neg, inv_neg]; ring
    dsimp [S]; simp_rw [hterm, tsum_neg]; ring
  have hB0 : B = 0 := by
    have es := hB hs; have e1s := hB h1sU
    have h2B : 2 * B = 0 := by linear_combination hld_refl - es - e1s - hS_refl
    exact (_root_.mul_eq_zero.mp h2B).resolve_left two_ne_zero
  simpa [S, hB0] using hB hs

/-! ### Strip localization, Gamma logarithmic derivative, and `LSeries` real-part identity -/

private lemma re_inv_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]
  refine _root_.div_pos hz (Complex.normSq_pos.mpr fun h ↦ ?_)
  rw [h, zero_re] at hz; exact lt_irrefl 0 hz

/-- For `1 < s.re` and zeros confined to `0 ≤ ρ.re ≤ 1`, the positive real-part series
`∑' ρ, m(ρ) * Re(1 / (s - ρ))` is summable over `d.completedZeroSupport`. -/
theorem summable_completedZeroMult_mul_re_inv_sub (hp : d.polarOrder = 0)
    (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) := by
  have hent := d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM
  have hs_ne : d.entireCompletion s ≠ 0 := fun h0 ↦ by rw [hent] at h0; linarith [(hz s h0).2]
  have hre_pair : Summable (fun ρ : d.completedZeroSupport ↦
      ((d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re) :=
    Complex.reCLM.summable (summable_paired_term hsd hM hfe hord hs_ne)
  refine Summable.of_nonneg_of_le (fun ρ ↦ ?_) (fun ρ ↦ ?_) hre_pair
  · have hρ := hz (ρ : ℂ) (hent ▸ (mem_completedZeroSupport_iff hM ⟨s, hs_ne⟩).mp ρ.property)
    exact mul_nonneg (Nat.cast_nonneg _) (re_inv_pos_of_re_pos (by simp; linarith)).le
  · have hρ := hz (ρ : ℂ) (hent ▸ (mem_completedZeroSupport_iff hM ⟨s, hs_ne⟩).mp ρ.property)
    have hpos2 := re_inv_pos_of_re_pos (z := s - (1 - (ρ : ℂ))) (by simp; linarith)
    have hre_eq : ((d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re =
        (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re +
        (d.completedZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re := by simp [mul_add]
    rw [hre_eq]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d.completedZeroMult ρ)) hpos2.le]

/-- For `1 < s.re` and a pole-free self-dual card whose zeros satisfy `0 ≤ ρ.re ≤ 1`,
the real part of `logDeriv d.completed s` equals `∑' ρ, m(ρ) * Re(1 / (s - ρ))`. -/
theorem re_logDeriv_completed_eq_tsum (hp : d.polarOrder = 0)
    (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    (logDeriv d.completed s).re =
      ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have hent := d.entireCompletion_eq_completed_of_polarOrder_eq_zero hp hM
  have hs_ne : d.entireCompletion s ≠ 0 := fun h0 ↦ by rw [hent] at h0; linarith [(hz s h0).2]
  rw [← hent, logDeriv_entireCompletion_eq hsd hM hfe hord hs_ne]
  have hre_half : (((1 / 2 : ℂ) * ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹))).re =
      (1 / 2 : ℝ) * ∑' ρ : d.completedZeroSupport,
        ((d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re := by
    have hmap := Complex.reCLM.map_tsum (summable_paired_term hsd hM hfe hord hs_ne)
    simp only [Complex.reCLM_apply] at hmap; rw [← hmap]; simp [mul_re]
  rw [hre_half]
  have hsum1 := summable_completedZeroMult_mul_re_inv_sub hp hsd hM hfe hord hz hs
  have hsum2 : Summable (fun ρ : d.completedZeroSupport ↦
      (d.completedZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re) := by
    refine (hsum1.comp_injective (reflEquivCompletedZeros hsd hM hfe).injective).congr fun ρ ↦ ?_
    simp [reflEquivCompletedZeros, completedZeroMult_one_sub hsd hM hfe]
  have hsplit : ∑' ρ : d.completedZeroSupport,
        ((d.completedZeroMult ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)).re =
      (∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re) +
        ∑' ρ : d.completedZeroSupport,
          (d.completedZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re := by
    rw [← hsum1.tsum_add hsum2]; congr 1; funext ρ; simp [mul_add]
  have hrefl : ∑' ρ : d.completedZeroSupport,
        (d.completedZeroMult ρ : ℝ) * ((s - (1 - (ρ : ℂ)))⁻¹).re =
      ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
    rw [← (reflEquivCompletedZeros hsd hM hfe).tsum_eq
      (fun ρ : d.completedZeroSupport ↦ (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re)]
    congr 1; funext ρ; simp [reflEquivCompletedZeros, completedZeroMult_one_sub hsd hM hfe]
  rw [hsplit, hrefl]; ring

private lemma logDeriv_multiset_map_prod {α : Type*} (m : Multiset α) (F : α → ℂ → ℂ) (s : ℂ)
    (h : ∀ a ∈ m, DifferentiableAt ℂ (F a) s ∧ F a s ≠ 0) :
    DifferentiableAt ℂ (fun z ↦ (m.map fun a ↦ F a z).prod) s ∧
      (m.map fun a ↦ F a s).prod ≠ 0 ∧
      logDeriv (fun z ↦ (m.map fun a ↦ F a z).prod) s = (m.map fun a ↦ logDeriv (F a) s).sum := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨differentiableAt_const _, by simp, by simp [logDeriv_apply]⟩
  | cons a m ih =>
    obtain ⟨hd_a, hne_a⟩ := h a (Multiset.mem_cons_self a m)
    obtain ⟨hd_m, hne_m, hld_m⟩ := ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    have heq : (fun z ↦ ((a ::ₘ m).map fun x ↦ F x z).prod) =
        F a * (fun z ↦ (m.map fun x ↦ F x z).prod) := by funext z; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]; exact hd_a.mul hd_m
    · simp [hne_a, hne_m]
    · rw [heq, logDeriv_mul s hne_a hne_m hd_a hd_m, hld_m]; simp

private lemma differentiableAt_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gammaℝ z := by
  have h := (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
  rw [show (fun s ↦ (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ from funext fun x ↦ inv_inv _] at h
  exact h.differentiableAt

private lemma differentiableAt_Gammaℂ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gammaℂ z := by
  have h := (differentiable_Gammaℂ_inv.analyticAt z).inv (inv_ne_zero (Gammaℂ_ne_zero_of_re_pos hz))
  rw [show (fun s ↦ (Gammaℂ s)⁻¹)⁻¹ = Gammaℂ from funext fun x ↦ inv_inv _] at h
  exact h.differentiableAt

/-- Complex logarithmic derivative of `d.gammaFactor s` when all shifted arguments lie in the
open right half-plane. -/
theorem logDeriv_gammaFactor_eq {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, 0 < (s + μ).re) (hC : ∀ ν ∈ d.gammaC, 0 < (s + ν).re) :
    logDeriv d.gammaFactor s =
      (d.gammaR.map fun μ ↦ digamma ((s + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum +
        (d.gammaC.map fun ν ↦ digamma (s + ν) - (Real.log (2 * Real.pi) : ℂ)).sum := by
  have hR_prod := logDeriv_multiset_map_prod d.gammaR (fun μ z ↦ Gammaℝ (z + μ)) s fun μ hμ ↦
    ⟨(differentiableAt_Gammaℝ_of_re_pos (hR μ hμ)).comp s (differentiableAt_id.add_const μ),
      Gammaℝ_ne_zero_of_re_pos (hR μ hμ)⟩
  have hC_prod := logDeriv_multiset_map_prod d.gammaC (fun ν z ↦ Gammaℂ (z + ν)) s fun ν hν ↦
    ⟨(differentiableAt_Gammaℂ_of_re_pos (hC ν hν)).comp s (differentiableAt_id.add_const ν),
      Gammaℂ_ne_zero_of_re_pos (hC ν hν)⟩
  have heq : d.gammaFactor =
      (fun z ↦ (d.gammaR.map fun μ ↦ Gammaℝ (z + μ)).prod) *
        (fun z ↦ (d.gammaC.map fun ν ↦ Gammaℂ (z + ν)).prod) := funext d.gammaFactor_def
  rw [heq, logDeriv_mul s hR_prod.2.1 hC_prod.2.1 hR_prod.1 hC_prod.1, hR_prod.2.2, hC_prod.2.2]
  congr 1
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun μ hμ ↦ ?_)
    have hpos := hR μ hμ
    have hd : deriv (fun z ↦ Gammaℝ (z + μ)) s = deriv Gammaℝ (s + μ) := by
      simpa [Function.comp_def] using ((differentiableAt_Gammaℝ_of_re_pos hpos).hasDerivAt.comp s
        ((hasDerivAt_id' s).add_const μ)).deriv
    rw [logDeriv_apply, hd, ← logDeriv_apply]
    exact Complex.logDeriv_Gammaℝ fun n hn ↦ by
      have := congrArg Complex.re hn
      rw [add_re] at hpos; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun ν hν ↦ ?_)
    have hpos := hC ν hν
    have hd : deriv (fun z ↦ Gammaℂ (z + ν)) s = deriv Gammaℂ (s + ν) := by
      simpa [Function.comp_def] using ((differentiableAt_Gammaℂ_of_re_pos hpos).hasDerivAt.comp s
        ((hasDerivAt_id' s).add_const ν)).deriv
    rw [logDeriv_apply, hd, ← logDeriv_apply]
    exact Complex.logDeriv_Gammaℂ fun n hn ↦ by
      have := congrArg Complex.re hn
      rw [add_re] at hpos; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_multiset_map_sum {α : Type*} (m : Multiset α) (f : α → ℂ) :
    (m.map f).sum.re = (m.map fun a ↦ (f a).re).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

/-- Real part of `logDeriv d.gammaFactor s` when all shifted arguments lie in the open right
half-plane. -/
theorem re_logDeriv_gammaFactor_eq {s : ℂ}
    (hR : ∀ μ ∈ d.gammaR, 0 < (s + μ).re) (hC : ∀ ν ∈ d.gammaC, 0 < (s + ν).re) :
    (logDeriv d.gammaFactor s).re =
      (d.gammaR.map fun μ ↦ (digamma ((s + μ) / 2)).re / 2 - Real.log Real.pi / 2).sum +
        (d.gammaC.map fun ν ↦ (digamma (s + ν)).re - Real.log (2 * Real.pi)).sum := by
  simp only [logDeriv_gammaFactor_eq hR hC, add_re, re_multiset_map_sum, sub_re, div_ofNat_re,
    ofReal_re]

/-- Real-part Hadamard identity for `-(logDeriv (LSeries d.coeff) s).re` on `1 < s.re`. -/
theorem neg_re_logDeriv_LSeries_eq_tsum (hp : d.polarOrder = 0)
    (hsd : IsSelfDualOffZero d) (hM : d.HasMeromorphicContinuation)
    (hfe : d.HasFunctionalEquation) (hord : TauCeti.OrderLE d.entireCompletion 1)
    (hD : d.HasDirichletAgreement)
    (hz : ∀ ρ : ℂ, d.completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    {s : ℂ} (hs : 1 < s.re)
    (hL_diff : DifferentiableOn ℂ (LSeries d.coeff) {z | 1 < z.re})
    (hL_ne : LSeries d.coeff s ≠ 0) (hγ_ne : d.gammaFactor s ≠ 0) :
    -(logDeriv (LSeries d.coeff) s).re =
      Real.log (d.conductor : ℕ) / 2 + (logDeriv d.gammaFactor s).re -
        ∑' ρ : d.completedZeroSupport, (d.completedZeroMult ρ : ℝ) * ((s - (ρ : ℂ))⁻¹).re := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hcomp_ev : d.completed =ᶠ[𝓝 s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z * LSeries d.coeff z := by
    filter_upwards [hopen.mem_nhds hs] with z hz'; exact hD.completed_eq z hz'
  have hld_eq : logDeriv d.completed s =
      logDeriv (fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z * LSeries d.coeff z)
        s := by rw [logDeriv_apply, logDeriv_apply, hcomp_ev.deriv_eq, hcomp_ev.eq_of_nhds]
  have hNpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
  have hN_ne : ((d.conductor : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hpow_ne : ((d.conductor : ℕ) : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN_ne)
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s := by
    have hre : 0 < (((d.conductor : ℕ) : ℂ)).re := by exact_mod_cast d.conductor.pos
    fun_prop (disch := exact Or.inl hre)
  have hγ_diff : DifferentiableAt ℂ d.gammaFactor s :=
    (d.analyticAt_gammaFactor hγ_ne).differentiableAt
  have hL_diff_at : DifferentiableAt ℂ (LSeries d.coeff) s :=
    (hL_diff s hs).differentiableAt (hopen.mem_nhds hs)
  have hld1 := logDeriv_fun_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
    (g := LSeries d.coeff) s (mul_ne_zero hpow_ne hγ_ne) hL_ne (hpow_diff.mul hγ_diff) hL_diff_at
  have hld2 := logDeriv_fun_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2))
    (g := d.gammaFactor) s hpow_ne hγ_ne hpow_diff hγ_diff
  have hld_pow : logDeriv (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2)) s =
      (Real.log (d.conductor : ℕ) : ℂ) / 2 := by
    have hlog : Complex.log ((d.conductor : ℕ) : ℂ) = (Real.log (d.conductor : ℕ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hNpos.le]
    have hd : HasDerivAt (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (z / 2))
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * Complex.log ((d.conductor : ℕ) : ℂ) * (1 / 2)) s :=
      ((hasDerivAt_id' s).div_const 2).const_cpow (Or.inl hN_ne)
    rw [logDeriv_apply, hd.deriv, hlog]; field_simp [hpow_ne]
  rw [hld1, hld2, hld_pow] at hld_eq
  have hre := congrArg Complex.re hld_eq
  simp only [add_re, div_ofNat_re, ofReal_re] at hre
  rw [re_logDeriv_completed_eq_tsum hp hsd hM hfe hord hz hs] at hre; linarith

end PartialFraction

end TauCeti.LFunctions.AnalyticLFunctionData
