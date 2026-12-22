module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.TruncatedCounting
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Liouville

/-!
# Cartan Convexity, Ramified Second Main Theorem, and Zero-Order Rigidity

This module develops four interconnected foundational results in classical Nevanlinna theory on `ℂ`:

1. **Cartan log-convexity and growth dichotomy** (`convexOn_logCounting_exp`,
   `convexOn_characteristic_exp`, `isBigO_characteristic_log_or_isTranscendental`): for every
   non-negative locally finitely supported divisor `D` on `ℂ`, `t ↦ D.logCounting (Real.exp t)` is
   convex on `[0, ∞)`; integrating via Cartan's formula gives convexity of
   `t ↦ characteristic f ⊤ (Real.exp t)` for every meromorphic `f : ℂ → ℂ`, whence either
   `characteristic f ⊤ =O[atTop] Real.log` or `IsTranscendental f`.
2. **Universal logarithmic-derivative smallness and the Lahiri–Dewan bound**
   (`proximity_iteratedDeriv_div_isSmallError_of_not_const`,
   `proximity_deriv_div_isSmallError_of_not_const`, `lahiri_dewan_deriv_zeros`): for every
   non-constant meromorphic function `f` (rational or transcendental) and every `k : ℕ`,
   `m(r, f⁽ᵏ⁾ / f) = S(r, f)`, and when `f⁽ᵏ⁾` does not vanish codiscretely, the off-zero
   counting function `N(r, 0; f⁽ᵏ⁾ | f ≠ 0)` satisfies the Lahiri–Dewan inequality.
3. **Ramified Second Main Theorem** (`ramified_second_main_theorem_quantitative`,
   `ramified_second_main_theorem`): quantitative and asymptotic truncated Second Main Theorems
   with explicit ramification term `N₀(r, 0; f', A)` / `N̄₀(r, 0; f', A)` for every non-constant
   meromorphic function `f` and every nonempty finite target set `A : Finset ℂ`.
4. **Zero-order Picard–Hadamard rigidity and Jacobi zero-order entire functions**
   (`exists_eventuallyEq_const_of_order_zero_divisor_eq_zero`,
   `exists_eq_const_of_differentiable_order_zero_omits`, `jacobiZeroOrder` and its API): every
   order-zero meromorphic function with trivial divisor is codiscretely constant, every order-zero
   entire function omitting a finite value is constant, and the lacunary Jacobi-type series
   `∑' n, (2 ^ (n ^ 2))⁻¹ * z ^ (d * n)` furnishes transcendental entire functions of order `0`
   invariant under `d`-th roots of unity.

## Main declarations

* `ValueDistribution.convexOn_logCounting_exp`, `ValueDistribution.convexOn_characteristic_exp`,
  `ValueDistribution.isBigO_characteristic_log_or_isTranscendental`
* `ValueDistribution.proximity_iteratedDeriv_div_isSmallError_of_not_const`,
  `ValueDistribution.proximity_deriv_div_isSmallError_of_not_const`,
  `ValueDistribution.lahiri_dewan_deriv_zeros`
* `ValueDistribution.ramified_second_main_theorem_quantitative`,
  `ValueDistribution.ramified_second_main_theorem`
* `ValueDistribution.exists_eventuallyEq_const_of_order_zero_divisor_eq_zero`,
  `ValueDistribution.exists_eq_const_of_differentiable_order_zero_omits`
* `ValueDistribution.jacobiZeroOrder`, `ValueDistribution.jacobiZeroOrder_def`,
  `ValueDistribution.differentiable_jacobiZeroOrder`,
  `ValueDistribution.meromorphic_jacobiZeroOrder`,
  `ValueDistribution.jacobiZeroOrder_mul_root`,
  `ValueDistribution.nevanlinnaOrder_jacobiZeroOrder`,
  `ValueDistribution.isTranscendental_jacobiZeroOrder`,
  `ValueDistribution.not_eventuallyEq_codiscrete_const_jacobiZeroOrder`

Classical Nevanlinna theory (Hayman, *Meromorphic Functions*, Oxford, 1964; Yang–Yi, *Uniqueness
Theory of Meromorphic Functions*, Kluwer, 2003; Lahiri–Dewan, *Kodai Math. J.* 26 (2003), 95–100);

## References

* Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
  Sharing Two Sets*, arXiv:2103.03630 (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter Function Function.locallyFinsuppWithin MeromorphicOn Metric
  Polynomial Real Set Topology
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Part 1: Cartan Log-Convexity and Growth Dichotomy -/

section CartanConvexity

private lemma logCounting_exp_eq_sum {D : Function.locallyFinsupp ℂ ℤ} {T t : ℝ} (htT : t ≤ T) :
    let hfin := (D.toClosedBall (Real.exp T)).finiteSupport
      (isCompact_closedBall (0 : ℂ) |Real.exp T|)
    let S : Finset ℂ := by classical exact hfin.toFinset.erase 0
    D.logCounting (Real.exp t) =
      (D 0 : ℝ) * t + ∑ z ∈ S, (D z : ℝ) * max 0 (t - Real.log ‖z‖) := by
  classical
  intro hfin S
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_le : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr htT
  have habs_t : |Real.exp t| = Real.exp t := abs_of_pos hexp_pos
  have habs_T : |Real.exp T| = Real.exp T := abs_of_pos (Real.exp_pos T)
  rw [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Real.log_exp, add_comm]
  congr 1
  have hsupp : Function.support (fun z : ℂ ↦
      (D.toClosedBall (Real.exp t) z : ℝ) * Real.log (Real.exp t * ‖z‖⁻¹)) ⊆ S := by
    intro z hz
    rw [Function.mem_support] at hz
    have hz0 : z ≠ 0 := by
      intro h0
      subst h0
      simp at hz
    have hmem_t : z ∈ closedBall (0 : ℂ) |Real.exp t| := by
      by_contra hnot
      simp [apply_eq_zero_of_notMem _ hnot] at hz
    have hmem_T : z ∈ closedBall (0 : ℂ) |Real.exp T| := by
      rw [mem_closedBall_zero_iff, habs_T]
      rw [mem_closedBall_zero_iff, habs_t] at hmem_t
      exact hmem_t.trans hexp_le
    have hDz : D z ≠ 0 := by
      intro h0
      rw [toClosedBall_eval_within _ hmem_t, h0] at hz
      simp at hz
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz0, hfin.mem_toFinset.mpr ?_⟩)
    rw [Function.mem_support, toClosedBall_eval_within _ hmem_T]
    exact hDz
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_cases hle : ‖z‖ ≤ Real.exp t
  · have hmem : z ∈ closedBall (0 : ℂ) |Real.exp t| := by
      rwa [mem_closedBall_zero_iff, habs_t]
    have hlog_le : Real.log ‖z‖ ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log hznorm_pos hle
    rw [toClosedBall_eval_within _ hmem, ← div_eq_mul_inv,
      Real.log_div hexp_pos.ne' hznorm_pos.ne', Real.log_exp, max_eq_right (sub_nonneg.mpr hlog_le)]
  · push Not at hle
    have hnot : z ∉ closedBall (0 : ℂ) |Real.exp t| := by
      rw [mem_closedBall_zero_iff, habs_t, not_le]
      exact hle
    have hlog_lt : t < Real.log ‖z‖ := by
      rw [← Real.log_exp t]
      exact Real.log_lt_log hexp_pos hle
    rw [apply_eq_zero_of_notMem _ hnot, max_eq_left (by linarith : t - Real.log ‖z‖ ≤ 0)]
    simp

/-- For every non-negative locally finitely supported integer divisor `D` on `ℂ`, the function
`t ↦ D.logCounting (Real.exp t)` is convex on `[0, ∞)`. -/
theorem convexOn_logCounting_exp {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ D.logCounting (Real.exp t)) := by
  classical
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set T : ℝ := max x y
  have hxT : x ≤ T := le_max_left x y
  have hyT : y ≤ T := le_max_right x y
  have hcombT : a * x + b * y ≤ T := by
    calc a * x + b * y
        ≤ a * T + b * T :=
          add_le_add (mul_le_mul_of_nonneg_left hxT ha) (mul_le_mul_of_nonneg_left hyT hb)
      _ = (a + b) * T := by ring
      _ = T := by rw [hab, one_mul]
  have hcx := logCounting_exp_eq_sum (D := D) hxT
  have hcy := logCounting_exp_eq_sum (D := D) hyT
  have hcc := logCounting_exp_eq_sum (D := D) hcombT
  dsimp only at hcx hcy hcc ⊢
  simp only [smul_eq_mul]
  rw [hcx, hcy, hcc]
  set S : Finset ℂ :=
    ((D.toClosedBall (Real.exp T)).finiteSupport
      (isCompact_closedBall (0 : ℂ) |Real.exp T|)).toFinset.erase 0
  have hsum_le : ∑ z ∈ S, (D z : ℝ) * max 0 (a * x + b * y - Real.log ‖z‖) ≤
      a * ∑ z ∈ S, (D z : ℝ) * max 0 (x - Real.log ‖z‖) +
        b * ∑ z ∈ S, (D z : ℝ) * max 0 (y - Real.log ‖z‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hDz : 0 ≤ (D z : ℝ) := Int.cast_nonneg (hD z)
    have hmax : max 0 (a * x + b * y - Real.log ‖z‖) ≤
        a * max 0 (x - Real.log ‖z‖) + b * max 0 (y - Real.log ‖z‖) := by
      refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
        (mul_nonneg hb (le_max_left _ _))) ?_
      have h1 : x - Real.log ‖z‖ ≤ max 0 (x - Real.log ‖z‖) := le_max_right _ _
      have h2 : y - Real.log ‖z‖ ≤ max 0 (y - Real.log ‖z‖) := le_max_right _ _
      have hlin : a * x + b * y - Real.log ‖z‖ =
          a * (x - Real.log ‖z‖) + b * (y - Real.log ‖z‖) := by
        calc a * x + b * y - Real.log ‖z‖
            = a * x + b * y - (a + b) * Real.log ‖z‖ := by rw [hab, one_mul]
          _ = a * (x - Real.log ‖z‖) + b * (y - Real.log ‖z‖) := by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    calc (D z : ℝ) * max 0 (a * x + b * y - Real.log ‖z‖)
        ≤ (D z : ℝ) * (a * max 0 (x - Real.log ‖z‖) + b * max 0 (y - Real.log ‖z‖)) :=
          mul_le_mul_of_nonneg_left hmax hDz
      _ = a * ((D z : ℝ) * max 0 (x - Real.log ‖z‖)) +
            b * ((D z : ℝ) * max 0 (y - Real.log ‖z‖)) := by ring
  linarith

/-- **Cartan log-convexity of the Nevanlinna characteristic**: for every meromorphic function
`f : ℂ → ℂ`, the function `t ↦ characteristic f ⊤ (Real.exp t)` is convex on `[0, ∞)`. -/
theorem convexOn_characteristic_exp {f : ℂ → ℂ} (hf : Meromorphic f) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ characteristic f ⊤ (Real.exp t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [characteristic_top_eq_circleAverage_add_cartanConstant hf (Real.exp_pos _).ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf (Real.exp_pos _).ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf (Real.exp_pos _).ne']
  have hint_c : CircleIntegrable (logCounting f · (Real.exp (a * x + b * y))) 0 1 :=
    circleIntegrable_logCounting hf
  have hint_x : CircleIntegrable (logCounting f · (Real.exp x)) 0 1 :=
    circleIntegrable_logCounting hf
  have hint_y : CircleIntegrable (logCounting f · (Real.exp y)) 0 1 :=
    circleIntegrable_logCounting hf
  have havg : circleAverage (logCounting f · (Real.exp (a * x + b * y))) 0 1 ≤
      a * circleAverage (logCounting f · (Real.exp x)) 0 1 +
        b * circleAverage (logCounting f · (Real.exp y)) 0 1 := by
    have hsmul_x : a * circleAverage (logCounting f · (Real.exp x)) 0 1 =
        circleAverage (fun u : ℂ ↦ a • logCounting f u (Real.exp x)) 0 1 := by
      rw [circleAverage_fun_smul, smul_eq_mul]
    have hsmul_y : b * circleAverage (logCounting f · (Real.exp y)) 0 1 =
        circleAverage (fun u : ℂ ↦ b • logCounting f u (Real.exp y)) 0 1 := by
      rw [circleAverage_fun_smul, smul_eq_mul]
    rw [hsmul_x, hsmul_y, ← circleAverage_fun_add hint_x.const_fun_smul hint_y.const_fun_smul]
    refine circleAverage_mono hint_c (hint_x.const_fun_smul.add hint_y.const_fun_smul) fun u _ ↦ ?_
    have hconv := (convexOn_logCounting_exp (D := (divisor (f · - u) univ)⁺) (posPart_nonneg _)).2
      hx hy ha hb hab
    simpa only [logCounting_coe, smul_eq_mul] using hconv
  have hconst : cartanConstant f = a * cartanConstant f + b * cartanConstant f := by
    calc cartanConstant f = (a + b) * cartanConstant f := by rw [hab, one_mul]
      _ = a * cartanConstant f + b * cartanConstant f := by ring
  linarith

/-- **Nevanlinna growth dichotomy**: for every meromorphic function `f : ℂ → ℂ`, either its
characteristic satisfies `characteristic f ⊤ =O[Filter.atTop] Real.log` (the rational growth
regime), or `f` is transcendental (`IsTranscendental f`, i.e.,
`log r / characteristic f ⊤ r → 0`). -/
theorem isBigO_characteristic_log_or_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f) :
    characteristic f ⊤ =O[atTop] Real.log ∨ IsTranscendental f := by
  let φ : ℝ → ℝ := fun t ↦ characteristic f ⊤ (Real.exp t)
  have hconv : ConvexOn ℝ (Set.Ici 0) φ := convexOn_characteristic_exp hf
  let ψ : ℝ → ℝ := fun t ↦ (φ t - φ 0) / t
  have hψ_mono : MonotoneOn ψ (Set.Ioi 0) := by
    intro s hs t ht hst
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hcomb : (1 - s / t) * 0 + (s / t) * t = s := by
      field_simp [ht_pos.ne']; ring
    have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
    have hb : 0 ≤ s / t := div_nonneg hs_pos.le ht_pos.le
    have hab : (1 - s / t) + s / t = 1 := by ring
    have hle := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht_pos.le) ha hb hab
    simp only [smul_eq_mul, hcomb] at hle
    have hdiff : φ s - φ 0 ≤ (s / t) * (φ t - φ 0) := by linarith
    dsimp only [ψ]
    rw [div_le_div_iff₀ hs_pos ht_pos]
    have hmul := mul_le_mul_of_nonneg_right hdiff ht_pos.le
    have hsimp : (s / t) * (φ t - φ 0) * t = (φ t - φ 0) * s := by field_simp [ht_pos.ne']
    linarith
  by_cases hbdd : BddAbove (ψ '' Set.Ioi 0)
  · left
    obtain ⟨M, hM⟩ := hbdd
    refine IsBigO.of_bound (|φ 0| + |M|) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
    have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hlog1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
    have hlog_pos : 0 < Real.log r := zero_lt_one.trans_le hlog1
    have hψ_le : ψ (Real.log r) ≤ M := hM ⟨Real.log r, hlog_pos, rfl⟩
    have hφ_eq : φ (Real.log r) = characteristic f ⊤ r := by
      dsimp only [φ]; rw [Real.exp_log hr_pos]
    have hbound : characteristic f ⊤ r ≤ φ 0 + M * Real.log r := by
      have h1 := (div_le_iff₀ hlog_pos).mp hψ_le
      linarith
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Real.norm_of_nonneg hlog_pos.le]
    have hφ0_le : φ 0 ≤ |φ 0| * Real.log r :=
      (le_abs_self (φ 0)).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
    have hM_le : M * Real.log r ≤ |M| * Real.log r :=
      mul_le_mul_of_nonneg_right (le_abs_self M) hlog_pos.le
    linarith
  · right
    have hψ_atTop : Tendsto ψ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro A
      have hnot : ¬ ∀ y ∈ ψ '' Set.Ioi 0, y ≤ A := fun h ↦ hbdd ⟨A, h⟩
      push Not at hnot
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hA⟩ := hnot
      refine ⟨t₀, fun t ht ↦ hA.le.trans (hψ_mono ht₀ (ht₀.trans_le ht) ht)⟩
    have hφ0_nn : 0 ≤ φ 0 := by
      dsimp only [φ]; rw [Real.exp_zero]; exact characteristic_nonneg le_rfl
    have hratio_t : Tendsto (fun t : ℝ ↦ φ t / t) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hψ_atTop
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [ψ]
      rw [sub_div]
      linarith [div_nonneg hφ0_nn ht.le]
    have hratio_r : Tendsto (fun r : ℝ ↦ characteristic f ⊤ r / Real.log r) atTop atTop := by
      refine (hratio_t.comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Function.comp_apply, φ, Real.exp_log hr]
    refine ⟨hf, ?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hratio_r.eventually_gt_atTop 1] with r hr1 hgt
      have hlog_pos : 0 < Real.log r := Real.log_pos hr1
      have h1 := (lt_div_iff₀ hlog_pos).mp hgt
      linarith
    · refine (tendsto_inv_atTop_zero.comp hratio_r).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r _
      simp only [Function.comp_apply, inv_div]

end CartanConvexity

/-! ### Part 2: Universal Log-Derivative Smallness and the Lahiri–Dewan Bound -/

section UniversalLogDeriv

private lemma isSmallError_of_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) := by
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  have hlim := tendsto_characteristic_top_atTop hf hne
  filter_upwards [hlim.eventually_ge_atTop (|c| / ε)] with r hr _
  exact (div_le_iff₀ hε).mp hr |>.trans_eq (mul_comm _ _)

private lemma isSmallError_of_isLittleO_log_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {S : ℝ → ℝ} (hS : S =o[atTop] Real.log) :
    IsSmallError f S := by
  obtain ⟨C₀, hC₀⟩ := exists_log_sub_le_characteristic_top hf hne
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp (2 * |C₀|))),
    hS.bound (half_pos hε)] with r hr hSr _
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hlog_ge : 2 * |C₀| ≤ Real.log r := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_right 1 _).trans hr)
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hT_ge : Real.log r / 2 ≤ characteristic f ⊤ r := by
    linarith [hC₀ r hr1, le_abs_self C₀]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hSr
  nlinarith

private lemma isSmallError_of_shift_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : ℂ) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ f z - a) S) :
    IsSmallError f S := by
  obtain ⟨E, hE, hSE⟩ := hS
  have hlim := tendsto_characteristic_top_atTop hf hne
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hSE (ε / 2) (half_pos hε),
    hlim.eventually_ge_atTop (Real.posLog ‖a‖ + Real.log 2)] with r hrS hrT hrE
  have hshift :=
    (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf)).1
  have hle : characteristic (fun z ↦ f z - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
  have h1 := hrS hrE
  nlinarith

private lemma deriv_eventuallyEq_zero_codiscrete' {g : ℂ → ℂ} (hg : Meromorphic g)
    (hzero : g =ᶠ[codiscrete ℂ] 0) : deriv g =ᶠ[codiscrete ℂ] 0 :=
  (hg.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
    (Meromorphic.const (0 : ℂ)).meromorphicOn hzero).mono fun _ hz ↦ by
    simpa [deriv_const] using hz

private lemma proximity_deriv_div_isLittleO_log_of_isBigO_log {g : ℂ → ℂ} (hg : Meromorphic g)
    (hO : characteristic g ⊤ =O[atTop] Real.log) :
    (fun r ↦ proximity (fun z ↦ deriv g z / g z) ⊤ r) =o[atTop] Real.log ∧
      characteristic (deriv g) ⊤ =O[atTop] Real.log := by
  obtain ⟨C, _, hgg⟩ := proximity_deriv_div_le hg
  obtain ⟨M, hM_pos, hM⟩ := hO.exists_pos
  have h2r : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop two_pos
  have hbound : ∀ᶠ r : ℝ in atTop,
      0 ≤ proximity (fun z ↦ deriv g z / g z) ⊤ r ∧
        proximity (fun z ↦ deriv g z / g z) ⊤ r ≤
          (C + 2 * Real.log 2 + 2 * Real.posLog (2 * M)) + 2 * Real.log (Real.log r) := by
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
      h2r.eventually hM.bound] with r hr hrM
    have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
    have hr1 : 1 ≤ r := one_le_two.trans hr2
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hlog_ge1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hr)
    have hlog2_le : Real.log 2 ≤ Real.log r := Real.log_le_log two_pos hr2
    have h2r_ge1 : 1 ≤ 2 * r := by linarith
    have hT2r_nn : 0 ≤ characteristic g ⊤ (2 * r) := characteristic_nonneg h2r_ge1
    have hlog2r_nn : 0 ≤ Real.log (2 * r) := Real.log_nonneg h2r_ge1
    rw [Real.norm_of_nonneg hT2r_nn, Real.norm_of_nonneg hlog2r_nn] at hrM
    have hlog2r_le : Real.log (2 * r) ≤ 2 * Real.log r := by
      rw [Real.log_mul two_ne_zero hr_pos.ne']; linarith
    have hT2r_le : characteristic g ⊤ (2 * r) ≤ (2 * M) * Real.log r := by
      calc characteristic g ⊤ (2 * r) ≤ M * Real.log (2 * r) := hrM
        _ ≤ M * (2 * Real.log r) := mul_le_mul_of_nonneg_left hlog2r_le hM_pos.le
        _ = (2 * M) * Real.log r := by ring
    have hpl_T : Real.posLog (characteristic g ⊤ (2 * r)) ≤
        Real.posLog (2 * M) + Real.log (Real.log r) := by
      have h1 := (Real.posLog_le_posLog (by linarith) hT2r_le).trans Real.posLog_mul
      have h2 : Real.posLog (Real.log r) = Real.log (Real.log r) :=
        Real.posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hlog_ge1)]; exact hlog_ge1)
      linarith
    have hratio : (2 * r) / (2 * r - r) = 2 := by
      rw [show 2 * r - r = r by ring, mul_div_cancel_right₀ _ hr_pos.ne']
    have hpl2 : Real.posLog ((2 * r) / (2 * r - r)) = Real.log 2 := by
      rw [hratio, Real.posLog_eq_log (by rw [abs_of_nonneg zero_le_two]; exact one_le_two)]
    have hstep := hgg hr1 (by linarith : r < 2 * r)
    rw [hpl2] at hstep
    exact ⟨proximity_nonneg r, by linarith⟩
  have hlim : Tendsto (fun r : ℝ ↦
      ((C + 2 * Real.log 2 + 2 * Real.posLog (2 * M)) + 2 * Real.log (Real.log r)) / Real.log r)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦
        (C + 2 * Real.log 2 + 2 * Real.posLog (2 * M)) / Real.log r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hlogx : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h2 : Tendsto (fun r : ℝ ↦ 2 * (Real.log (Real.log r) / Real.log r)) atTop (𝓝 0) := by
      simpa using (hlogx.comp Real.tendsto_log_atTop).const_mul 2
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    exact hsum.congr fun r ↦ by ring
  have hlittle : (fun r ↦ proximity (fun z ↦ deriv g z / g z) ⊤ r) =o[atTop] Real.log := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (1 : ℝ), hbound] with r hr1 ⟨hnn, hle⟩
      have hlog_pos : 0 < Real.log r := Real.log_pos hr1
      rw [Real.norm_of_nonneg (div_nonneg hnn hlog_pos.le)]
      exact div_le_div_of_nonneg_right hle hlog_pos.le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1 h0
      exact absurd h0 (Real.log_pos hr1).ne'
  refine ⟨hlittle, ?_⟩
  have hcomb :
      (fun r ↦ 2 * characteristic g ⊤ r + proximity (fun z ↦ deriv g z / g z) ⊤ r) =O[atTop]
        Real.log := (hO.const_mul_left 2).add hlittle.isBigO
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hcomb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1)]
  exact characteristic_deriv_le_two_mul_add_proximity hg hr1

/-- **Universal higher-order logarithmic derivative lemma**: for every non-constant meromorphic
function `f : ℂ → ℂ` (rational or transcendental) and every `k : ℕ`,
`m(r, f⁽ᵏ⁾ / f) = S(r, f)`. -/
theorem proximity_iteratedDeriv_div_isSmallError_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (k : ℕ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) := by
  rcases isBigO_characteristic_log_or_isTranscendental hf with hO | htr
  · suffices hboth :
        characteristic (iteratedDeriv k f) ⊤ =O[atTop] Real.log ∧
          (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) =o[atTop] Real.log by
      exact isSmallError_of_isLittleO_log_of_not_const hf hne hboth.2
    induction k with
    | zero =>
      refine ⟨by simpa [iteratedDeriv_zero] using hO, ?_⟩
      have hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
        hne ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩⟩
      have h1 : (fun z ↦ iteratedDeriv 0 f z / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) :=
        (hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono
          fun _ hz ↦ by simp [iteratedDeriv_zero, div_self hz]
      refine (Asymptotics.isLittleO_zero Real.log atTop).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [proximity_congr_codiscrete h1 (by linarith), proximity_const]; simp
    | succ k ih =>
      have hgk : Meromorphic (iteratedDeriv k f) := meromorphic_iteratedDeriv hf k
      obtain ⟨hlit_step, hO_step⟩ := proximity_deriv_div_isLittleO_log_of_isBigO_log hgk ih.1
      refine ⟨by simpa [iteratedDeriv_succ] using hO_step, ?_⟩
      by_cases hntop : ∀ z, meromorphicOrderAt (iteratedDeriv k f) z ≠ ⊤
      · have hfac : (fun z ↦ iteratedDeriv (k + 1) f z / f z) =ᶠ[codiscrete ℂ]
            (fun z ↦ deriv (iteratedDeriv k f) z / iteratedDeriv k f z) *
              (fun z ↦ iteratedDeriv k f z / f z) :=
          (hgk.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop u).mono
            fun z hz ↦ by simp only [iteratedDeriv_succ, Pi.mul_apply]; field_simp [hz]
        refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO (hlit_step.add ih.2)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [Real.norm_of_nonneg (proximity_nonneg r), proximity_congr_codiscrete hfac (by linarith)]
        exact proximity_mul_top_le (hgk.deriv.div hgk) (hgk.div hf) r
      · push Not at hntop
        have hzero :=
          (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hgk).mp hntop
        have hdzero : iteratedDeriv (k + 1) f =ᶠ[codiscrete ℂ] 0 := by
          rw [iteratedDeriv_succ]; exact deriv_eventuallyEq_zero_codiscrete' hgk hzero
        have hdiv0 : (fun z ↦ iteratedDeriv (k + 1) f z / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
          hdzero.mono fun _ hz ↦ by simp [hz]
        refine (Asymptotics.isLittleO_zero Real.log atTop).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [proximity_congr_codiscrete hdiv0 (by linarith), proximity_const]; simp
  · exact proximity_iteratedDeriv_div_isSmallError htr k

/-- **Universal logarithmic derivative lemma**: for every non-constant meromorphic function
`f : ℂ → ℂ`, `m(r, f' / f) = S(r, f)`. -/
theorem proximity_deriv_div_isSmallError_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / f z) ⊤ r) := by
  simpa [iteratedDeriv_one] using proximity_iteratedDeriv_div_isSmallError_of_not_const hf hne 1

private lemma meromorphicOrderAt_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hnn : 0 ≤ meromorphicOrderAt f z) (k : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hnn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨G, hGa, hGeq⟩ :=
      ((meromorphic_iteratedDeriv hf k) z).meromorphicOrderAt_nonneg_iff.mp ih
    rw [meromorphicOrderAt_congr hGeq.nhdsNE_deriv]
    exact hGa.deriv.meromorphicOrderAt_nonneg

private lemma meromorphicOrderAt_iteratedDeriv_of_lt_zero {f : ℂ → ℂ} {z : ℂ} {n : ℤ}
    (hn : n < 0) (hord : meromorphicOrderAt f z = (n : WithTop ℤ)) (k : ℕ) :
    meromorphicOrderAt (iteratedDeriv k f) z = ((n - k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hord
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hstep := meromorphicOrderAt_deriv_eq_sub_one
      (n := n - k) (Int.cast_ne_zero.mpr (by omega)) ih
    simpa [sub_sub, Nat.cast_add, Nat.cast_one, add_comm] using hstep

private lemma meromorphicOrderAt_iteratedDeriv_of_le {f : ℂ → ℂ} {z : ℂ} {n : ℤ} {k : ℕ}
    (hkn : (k : ℤ) ≤ n) (hord : meromorphicOrderAt f z = (n : WithTop ℤ)) :
    meromorphicOrderAt (iteratedDeriv k f) z = ((n - k : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hord
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hprev := ih (by omega)
    have hstep := meromorphicOrderAt_deriv_eq_sub_one
      (n := n - k) (Int.cast_ne_zero.mpr (by omega)) hprev
    simpa [sub_sub, Nat.cast_add, Nat.cast_one, add_comm] using hstep

private lemma valueDivisor_iteratedDeriv_top {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    valueDivisor (iteratedDeriv k f) ⊤ =
      valueDivisor f ⊤ + k • (valueDivisor f ⊤).truncate₁ := by
  have hg := meromorphic_iteratedDeriv hf k
  ext z
  simp only [valueDivisor_top, coe_add, Pi.add_apply, coe_nsmul, Pi.smul_apply, truncate_apply]
  rw [nsmul_eq_mul]
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
  · cases hord : meromorphicOrderAt f z with
    | top => simp [hord] at hneg
    | coe n =>
      have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
      have hgord := meromorphicOrderAt_iteratedDeriv_of_lt_zero hn hord k
      have hf_val : (divisor f univ)⁻ z = -n := by
        change max (-(divisor f univ z)) 0 = -n
        rw [hf.meromorphicOn.divisor_apply (mem_univ z), hord]
        simp only [WithTop.untop₀_coe]; omega
      have hg_val : (divisor (iteratedDeriv k f) univ)⁻ z = -n + k := by
        change max (-(divisor (iteratedDeriv k f) univ z)) 0 = -n + k
        rw [hg.meromorphicOn.divisor_apply (mem_univ z), hgord]
        simp only [WithTop.untop₀_coe]; omega
      rw [hf_val, hg_val, min_eq_right (by omega : (1 : ℤ) ≤ -n)]
      ring
  · have hg_nn : 0 ≤ meromorphicOrderAt (iteratedDeriv k f) z :=
      meromorphicOrderAt_iteratedDeriv_nonneg hf hnn k
    have hf_div : 0 ≤ divisor f univ z := by
      rw [hf.meromorphicOn.divisor_apply (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hnn
    have hg_div : 0 ≤ divisor (iteratedDeriv k f) univ z := by
      rw [hg.meromorphicOn.divisor_apply (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hg_nn
    rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.negPart_apply,
      negPart_eq_zero.mpr hg_div, negPart_eq_zero.mpr hf_div]
    simp

private lemma logCounting_iteratedDeriv_top_eq {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) (r : ℝ) :
    logCounting (iteratedDeriv k f) ⊤ r =
      logCounting f ⊤ r + (k : ℝ) * truncatedLogCounting f ⊤ r := by
  rw [← logCounting_valueDivisor, ← logCounting_valueDivisor, ← logCounting_valueDivisor_truncate₁,
    valueDivisor_iteratedDeriv_top hf k, map_add, map_nsmul]
  simp [nsmul_eq_mul]

private lemma lahiri_dewan_divisor_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop : ∀ z, meromorphicOrderAt f z ≠ ⊤) (k : ℕ) :
    filterDivisor (valueDivisor (iteratedDeriv k f) 0)
        (fun z _ ↦ valueDivisor f 0 z = 0 ∧ valueDivisor f ⊤ z = 0) +
      valueDivisor f 0 ≤
    valueDivisor (iteratedDeriv k f) 0 +
      filterDivisor (valueDivisor f 0) (fun _ y ↦ y.toNat < k) +
      k • (filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat)).truncate₁ := by
  have hg := meromorphic_iteratedDeriv hf k
  intro z
  simp only [coe_add, Pi.add_apply, coe_nsmul, Pi.smul_apply, truncate_apply]
  rw [nsmul_eq_mul]
  cases hord : meromorphicOrderAt f z with
  | top => exact absurd hord (hntop z)
  | coe n =>
    have hdivf : divisor f univ z = n := by
      rw [hf.meromorphicOn.divisor_apply (mem_univ z), hord]; rfl
    have hf0 : valueDivisor f 0 z = max n 0 := by
      rw [valueDivisor_zero]; change max (divisor f univ z) 0 = max n 0; rw [hdivf]
    have hfTop : valueDivisor f ⊤ z = max (-n) 0 := by
      rw [valueDivisor_top]; change max (-(divisor f univ z)) 0 = max (-n) 0; rw [hdivf]
    have hg0_nn : 0 ≤ valueDivisor (iteratedDeriv k f) 0 z :=
      valueDivisor_nonneg (iteratedDeriv k f) 0 z
    have hfilt_ge_nn : 0 ≤ filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat) z :=
      filterDivisor_nonneg (valueDivisor_nonneg f 0) _ z
    have hfilt_lt_nn : 0 ≤ filterDivisor (valueDivisor f 0) (fun _ y ↦ y.toNat < k) z :=
      filterDivisor_nonneg (valueDivisor_nonneg f 0) _ z
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have h1 : valueDivisor f 0 z = 0 := by rw [hf0]; omega
      have h2 : valueDivisor f ⊤ z ≠ 0 := by rw [hfTop]; omega
      rw [filterDivisor_apply_of_neg (fun h ↦ h2 h.2), h1, add_zero]
      have hmin_nn : 0 ≤ min (filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat) z) 1 :=
        le_min hfilt_ge_nn zero_le_one
      have hmul_nn : 0 ≤ (k : ℤ) *
          min (filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat) z) 1 :=
        mul_nonneg (Nat.cast_nonneg k) hmin_nn
      linarith
    · have h1 : valueDivisor f 0 z = 0 := by rw [hf0]; simp
      have h2 : valueDivisor f ⊤ z = 0 := by rw [hfTop]; simp
      rw [filterDivisor_apply_of_pos ⟨h1, h2⟩, h1, add_zero]
      have hmin_nn : 0 ≤ min (filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat) z) 1 :=
        le_min hfilt_ge_nn zero_le_one
      have hmul_nn : 0 ≤ (k : ℤ) *
          min (filterDivisor (valueDivisor f 0) (fun _ y ↦ k ≤ y.toNat) z) 1 :=
        mul_nonneg (Nat.cast_nonneg k) hmin_nn
      linarith
    · have h1 : valueDivisor f 0 z = n := by rw [hf0]; omega
      have h1ne : valueDivisor f 0 z ≠ 0 := by omega
      rw [filterDivisor_apply_of_neg (fun h ↦ h1ne h.1), zero_add]
      by_cases hkn : (k : ℤ) ≤ n
      · have hgord := meromorphicOrderAt_iteratedDeriv_of_le hkn hord
        have hg_val : valueDivisor (iteratedDeriv k f) 0 z = n - k := by
          rw [valueDivisor_zero]
          change max (divisor (iteratedDeriv k f) univ z) 0 = n - k
          rw [hg.meromorphicOn.divisor_apply (mem_univ z), hgord]
          simp only [WithTop.untop₀_coe]; omega
        have hlt_false : ¬ (valueDivisor f 0 z).toNat < k := by rw [h1]; omega
        have hge_true : k ≤ (valueDivisor f 0 z).toNat := by rw [h1]; omega
        rw [hg_val, filterDivisor_apply_of_neg hlt_false, filterDivisor_apply_of_pos hge_true,
          h1, min_eq_right (by omega : (1 : ℤ) ≤ n)]
        ring_nf; exact le_rfl
      · have hlt_true : (valueDivisor f 0 z).toNat < k := by rw [h1]; omega
        have hge_false : ¬ k ≤ (valueDivisor f 0 z).toNat := by rw [h1]; omega
        rw [filterDivisor_apply_of_pos hlt_true, filterDivisor_apply_of_neg hge_false, h1]
        simp; linarith

/-- **Lahiri–Dewan derivative zero-counting inequality**: for every non-constant meromorphic
function `f : ℂ → ℂ` and every `k : ℕ` such that `iteratedDeriv k f` does not vanish codiscretely,
`N(r, 0; f⁽ᵏ⁾ | f ≠ 0) ≤ k N̄(r, ∞; f) + N(r, 0; f | < k) + k N̄(r, 0; f | ≥ k) + S(r, f)`. -/
theorem lahiri_dewan_deriv_zeros {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (k : ℕ)
    (hfk : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      derivZeroOffLogCounting f k r ≤
        (k : ℝ) * truncatedLogCounting f ⊤ r +
        restrictedLogCounting f 0 (· < k) r +
        (k : ℝ) * restrictedTruncatedLogCounting f 0 (k ≤ ·) r + S r := by
  set g : ℂ → ℂ := iteratedDeriv k f
  have hg : Meromorphic g := meromorphic_iteratedDeriv hf k
  have hntop_f : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hne ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩⟩
  have hntop_g : ∀ z, meromorphicOrderAt g z ≠ ⊤ := fun z htop ↦
    hfk ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hg).mp ⟨z, htop⟩)
  set Cf : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  set Cg : ℝ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  let S : ℝ → ℝ := fun r ↦ 2 * proximity (fun z ↦ g z / f z) ⊤ r + (Cf + Cg)
  have hS : IsSmallError f S :=
    ((proximity_iteratedDeriv_div_isSmallError_of_not_const hf hne k).const_mul 2).add
      (isSmallError_of_const_of_not_const hf hne (Cf + Cg))
  refine ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop_f u
  have hg_ne : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    hg.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop_g u
  have hfac1 : f⁻¹ =ᶠ[codiscrete ℂ] (fun z ↦ g z / f z) * g⁻¹ :=
    hg_ne.mono fun z hz ↦ by simp only [Pi.inv_apply, Pi.mul_apply]; field_simp [hz]
  have hfac2 : g =ᶠ[codiscrete ℂ] (fun z ↦ g z / f z) * f :=
    hf_ne.mono fun z hz ↦ by simp only [Pi.mul_apply]; field_simp [hz]
  have hm1 : proximity f 0 r ≤ proximity (fun z ↦ g z / f z) ⊤ r + proximity g 0 r := by
    rw [← proximity_inv, ← proximity_inv, proximity_congr_codiscrete hfac1 (by linarith)]
    exact proximity_mul_top_le (hg.div hf) hg.inv r
  have hm2 : proximity g ⊤ r ≤ proximity (fun z ↦ g z / f z) ⊤ r + proximity f ⊤ r := by
    rw [proximity_congr_codiscrete hfac2 (by linarith)]
    exact proximity_mul_top_le (hg.div hf) hf r
  have hfmt_f : proximity f ⊤ r + logCounting f ⊤ r ≤
      proximity f 0 r + logCounting f 0 r + Cf := by
    have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).2
    have h2 : characteristic f⁻¹ ⊤ r = proximity f 0 r + logCounting f 0 r := by
      change proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r = _
      rw [proximity_inv, logCounting_inv]
    change (proximity f ⊤ r + logCounting f ⊤ r) - characteristic f⁻¹ ⊤ r ≤ Cf at h1
    linarith
  have hfmt_g : proximity g 0 r + logCounting g 0 r ≤
      proximity g ⊤ r + logCounting g ⊤ r + Cg := by
    have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1
    have h2 : characteristic g⁻¹ ⊤ r = proximity g 0 r + logCounting g 0 r := by
      change proximity g⁻¹ ⊤ r + logCounting g⁻¹ ⊤ r = _
      rw [proximity_inv, logCounting_inv]
    change -Cg ≤ (proximity g ⊤ r + logCounting g ⊤ r) - characteristic g⁻¹ ⊤ r at h1
    linarith
  have hN_top := logCounting_iteratedDeriv_top_eq hf k r
  have hN_div := Function.locallyFinsuppWithin.logCounting_le (lahiri_dewan_divisor_le hf hntop_f k)
    hr
  simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, logCounting_valueDivisor] at hN_div
  rw [nsmul_eq_mul, ← derivZeroOffLogCounting_def] at hN_div
  rw [restrictedLogCounting_def, restrictedTruncatedLogCounting_def]
  dsimp only [S]
  linarith

end UniversalLogDeriv

/-! ### Part 3: Ramified Second Main Theorem -/

section RamifiedSMT

private lemma meromorphicOrderAt_deriv_ne_top_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z : ℂ) :
    meromorphicOrderAt (deriv f) z ≠ ⊤ := by
  intro htop
  have hdzero : deriv f =ᶠ[codiscrete ℂ] 0 :=
    (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf.deriv).mp ⟨z, htop⟩
  have hf_nn : ∀ u : ℂ, 0 ≤ meromorphicOrderAt f u := by
    intro u
    by_contra! hneg
    cases hord : meromorphicOrderAt f u with
    | top => simp [hord] at hneg
    | coe n =>
      have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
      have hdu := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord
      have hdu_top : meromorphicOrderAt (deriv f) u = ⊤ := by
        rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hdzero u),
          show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, meromorphicOrderAt_const]
        simp
      rw [hdu_top] at hdu
      exact WithTop.top_ne_coe hdu
  set f₀ : ℂ → ℂ := toMeromorphicNFOn f univ
  have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hff₀ : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hf₀_an : ∀ u : ℂ, AnalyticAt ℂ f₀ u := fun u ↦ by
    rw [← (hf₀_nf (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ u)]
    exact hf_nn u
  have hf₀_diff : Differentiable ℂ f₀ := fun u ↦ (hf₀_an u).differentiableAt
  have hdf₀_cod : deriv f₀ =ᶠ[codiscrete ℂ] 0 :=
    (hf.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
      (hf.congr_codiscrete hff₀).meromorphicOn hff₀).symm.trans hdzero
  have hdf₀_zero : ∀ u : ℂ, deriv f₀ u = 0 := fun u ↦ by
    have hcont : ContinuousAt (deriv f₀) u := (hf₀_an u).deriv.continuousAt
    have hlim1 : Tendsto (deriv f₀) (𝓝[≠] u) (𝓝 (deriv f₀ u)) :=
      hcont.continuousWithinAt.tendsto
    have hlim2 : Tendsto (deriv f₀) (𝓝[≠] u) (𝓝 0) := by
      have hu : deriv f₀ =ᶠ[𝓝[≠] u] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hdf₀_cod u
      exact tendsto_const_nhds.congr' hu.symm
    exact tendsto_nhds_unique hlim1 hlim2
  refine hne ⟨f₀ 0, hff₀.mono fun u hu ↦ ?_⟩
  rw [hu]
  exact is_const_of_deriv_eq_zero hf₀_diff hdf₀_zero u 0

private lemma ramification_divisor_identity {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (A : Finset ℂ) :
    (∑ a ∈ A, valueDivisor f a) - valueDivisor (deriv f) 0 =
      (∑ a ∈ A, (valueDivisor f a).truncate₁) -
        filterDivisor (valueDivisor (deriv f) 0)
          (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧ ∀ a ∈ A, valueDivisor f a z = 0) := by
  ext z
  simp only [coe_sub, Pi.sub_apply, coe_sum, Finset.sum_apply, truncate_apply]
  have hsub_ne_top : ∀ a : ℂ, meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun a htop ↦ by
    have heq : (fun w ↦ f w - a) =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
        (hf.fun_sub (Meromorphic.const a))).mp ⟨z, htop⟩
    exact hne ⟨a, heq.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
  · have hpole_pos : valueDivisor f ⊤ z ≠ 0 := by
      cases hord : meromorphicOrderAt f z with
      | top => simp [hord] at hneg
      | coe n =>
        have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
        rw [valueDivisor_top]
        change max (-(divisor f univ z)) 0 ≠ 0
        rw [hf.meromorphicOn.divisor_apply (mem_univ z), hord]
        simp only [WithTop.untop₀_coe]; omega
    have hfa_zero : ∀ a ∈ A, valueDivisor f a z = 0 := fun a _ ↦ by
      have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z < 0 := by
        have hsub : (fun w ↦ f w - a) = f + fun _ ↦ -a := by ext w; simp [sub_eq_add_neg]
        rw [hsub, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-a) z)
          (hneg.trans_le analyticAt_const.meromorphicOrderAt_nonneg)]
        exact hneg
      rw [valueDivisor_coe]
      change max (divisor (fun w ↦ f w - a) univ z) 0 = 0
      rw [(hf.fun_sub (Meromorphic.const a)).meromorphicOn.divisor_apply (mem_univ z)]
      cases h : meromorphicOrderAt (fun w ↦ f w - a) z with
      | top => simp [h] at hord_a
      | coe m =>
        have hm : m < 0 := WithTop.coe_lt_coe.mp (h ▸ hord_a)
        simp only [WithTop.untop₀_coe]; omega
    have hdf_zero : valueDivisor (deriv f) 0 z = 0 := by
      cases hord : meromorphicOrderAt f z with
      | top => simp [hord] at hneg
      | coe n =>
        have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
        have hd := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord
        rw [valueDivisor_zero]
        change max (divisor (deriv f) univ z) 0 = 0
        rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z), hd]
        simp only [WithTop.untop₀_coe]; omega
    rw [filterDivisor_apply_of_neg (fun h ↦ hpole_pos h.1), hdf_zero]
    have hs1 : ∑ a ∈ A, valueDivisor f a z = 0 := Finset.sum_eq_zero hfa_zero
    have hs2 : ∑ a ∈ A, min (valueDivisor f a z) 1 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hfa_zero a ha]; simp
    rw [hs1, hs2]
  · obtain ⟨g, hga, hgeq⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hnn
    have htop0 : valueDivisor f ⊤ z = 0 := by
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply]
      exact negPart_eq_zero.mpr (by
        rw [hf.meromorphicOn.divisor_apply (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hnn)
    have hfa_ne : ∀ a : ℂ, a ≠ g z → valueDivisor f a z = 0 := fun a ha ↦ by
      have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
        rw [meromorphicOrderAt_congr (hgeq.mono fun w hw ↦ show f w - a = g w - a by rw [hw]),
          (hga.fun_sub analyticAt_const).meromorphicOrderAt_eq,
          (hga.fun_sub analyticAt_const).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr ha.symm)]
        simp
      rw [valueDivisor_coe]
      change max (divisor (fun w ↦ f w - a) univ z) 0 = 0
      rw [(hf.fun_sub (Meromorphic.const a)).meromorphicOn.divisor_apply (mem_univ z), hord_a]
      simp
    by_cases hmem : g z ∈ A
    · set a₀ := g z
      have hga₀ : meromorphicOrderAt (fun w ↦ f w - a₀) z > 0 := by
        have hpos : 0 < analyticOrderAt (fun w ↦ g w - a₀) z :=
          pos_iff_ne_zero.mpr
            ((hga.fun_sub analyticAt_const).analyticOrderAt_eq_zero.not.mpr (by simp [a₀]))
        rw [meromorphicOrderAt_congr (hgeq.mono fun w hw ↦ show f w - a₀ = g w - a₀ by rw [hw]),
          (hga.fun_sub analyticAt_const).meromorphicOrderAt_eq]
        cases ha : analyticOrderAt (fun w ↦ g w - a₀) z with
        | top => simp
        | coe n =>
          rw [ha] at hpos
          have hn : 0 < n := by exact_mod_cast hpos
          simp only [ENat.map_natCast]
          exact_mod_cast hn
      cases hord₀ : meromorphicOrderAt (fun w ↦ f w - a₀) z with
      | top => exact absurd hord₀ (hsub_ne_top a₀)
      | coe m =>
        have hm : 0 < m := WithTop.coe_lt_coe.mp (hord₀ ▸ hga₀)
        have hfa₀ : valueDivisor f a₀ z = m := by
          rw [valueDivisor_coe]
          change max (divisor (fun w ↦ f w - a₀) univ z) 0 = m
          rw [(hf.fun_sub (Meromorphic.const a₀)).meromorphicOn.divisor_apply (mem_univ z), hord₀]
          simp only [WithTop.untop₀_coe]; omega
        have hdf_eq : deriv (fun w ↦ f w - a₀) = deriv f := by
          ext w; exact deriv_sub_const a₀
        have hdord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) := by
          rw [← hdf_eq]
          exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord₀
        have hdf_val : valueDivisor (deriv f) 0 z = m - 1 := by
          rw [valueDivisor_zero]
          change max (divisor (deriv f) univ z) 0 = m - 1
          rw [hf.deriv.meromorphicOn.divisor_apply (mem_univ z), hdord]
          simp only [WithTop.untop₀_coe]; omega
        have hs1 : ∑ a ∈ A, valueDivisor f a z = m := by
          rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ hfa_ne a ha) (fun h ↦ absurd hmem h), hfa₀]
        have hs2 : ∑ a ∈ A, min (valueDivisor f a z) 1 = 1 := by
          rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by rw [hfa_ne a ha]; simp)
            (fun h ↦ absurd hmem h), hfa₀, min_eq_right (by omega : (1 : ℤ) ≤ m)]
        have hnot_cond : ¬ (valueDivisor f ⊤ z = 0 ∧ ∀ a ∈ A, valueDivisor f a z = 0) := fun h ↦ by
          have := h.2 a₀ hmem; omega
        rw [filterDivisor_apply_of_neg hnot_cond, hs1, hs2, hdf_val]
        omega
    · have hall : ∀ a ∈ A, valueDivisor f a z = 0 := fun a ha ↦
        hfa_ne a fun heq ↦ hmem (heq ▸ ha)
      have hs1 : ∑ a ∈ A, valueDivisor f a z = 0 := Finset.sum_eq_zero hall
      have hs2 : ∑ a ∈ A, min (valueDivisor f a z) 1 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by rw [hall a ha]; simp
      rw [filterDivisor_apply_of_pos ⟨htop0, hall⟩, hs1, hs2]

/-- **Quantitative ramified Second Main Theorem**: for every non-constant meromorphic function
`f : ℂ → ℂ` and every nonempty finite set `A : Finset ℂ`, there exists `C ≥ 0` such that for all
`r ≥ 1`,
`(#A - 1) * T(r, f) ≤ N̄(r, ∞; f) + ∑ a ∈ A, N̄(r, a; f) - N₀(r, 0; f', A) +
  m(r, f' / f) + ∑ a ∈ A, m(r, f' / (f - a)) + C`. -/
theorem ramified_second_main_theorem_quantitative {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (A : Finset ℂ) (hA : A.Nonempty) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ((A.card : ℝ) - 1) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + ∑ a ∈ A, truncatedLogCounting f a r -
        ramificationLogCounting f A r +
        proximity (fun z ↦ deriv f z / f z) ⊤ r +
        ∑ a ∈ A, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r + C := by
  obtain ⟨C_sep, hC_sep⟩ := Real.exists_sum_posLog_inv_norm_sub_le A
  let K : ℂ → ℝ := fun a ↦
    (Real.posLog ‖a‖ + Real.log 2) +
      max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - a) 0‖|
  set C_df : ℝ := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  set C_raw : ℝ := (∑ a ∈ A, K a) + C_sep + Real.log (A.card : ℝ) + C_df
  refine ⟨max C_raw 0, le_max_right _ _, fun r hr ↦ ?_⟩
  have hA_pos : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hntop_f : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hne ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩⟩
  have hntop_df : ∀ z, meromorphicOrderAt (deriv f) z ≠ ⊤ :=
    meromorphicOrderAt_deriv_ne_top_of_not_const hf hne
  let F : ℂ → ℂ := fun z ↦ ∑ a ∈ A, (f z - a)⁻¹
  let G : ℂ → ℂ := fun z ↦ ∑ a ∈ A, deriv f z / (f z - a)
  have hF_mero : Meromorphic F :=
    Meromorphic.fun_sum fun a _ ↦ (hf.fun_sub (Meromorphic.const a)).fun_inv
  have hG_mero : Meromorphic G :=
    Meromorphic.fun_sum fun a _ ↦ hf.deriv.fun_div (hf.fun_sub (Meromorphic.const a))
  have hfmt_A : (A.card : ℝ) * characteristic f ⊤ r - ∑ a ∈ A, logCounting f a r -
      ∑ a ∈ A, K a ≤ ∑ a ∈ A, proximity f a r := by
    have hpt : ∀ a ∈ A, characteristic f ⊤ r - logCounting f a r - K a ≤ proximity f a r := by
      intro a _
      have h1 :=
        (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r) hf)).2
      have hfa : Meromorphic (fun z ↦ f z - a) := hf.fun_sub (Meromorphic.const a)
      have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hfa (R := r))).2
      have hinv : characteristic (fun z ↦ f z - a)⁻¹ ⊤ r = proximity f a r + logCounting f a r := by
        change proximity (fun z ↦ f z - a)⁻¹ ⊤ r + logCounting (fun z ↦ f z - a)⁻¹ ⊤ r = _
        rw [proximity_inv, logCounting_inv, proximity_coe_eq_proximity_sub_const_zero,
          logCounting_coe_eq_logCounting_sub_const_zero]
        rfl
      dsimp only [K]
      linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum
  have hsep : ∑ a ∈ A, proximity f a r ≤ proximity F ⊤ r + C_sep := by
    have hint_a : ∀ a ∈ A, CircleIntegrable (fun z ↦ Real.posLog ‖f z - a‖⁻¹) 0 r := fun a _ ↦ by
      simpa only [norm_inv] using
        ((hf.fun_sub (Meromorphic.const a)).fun_inv).meromorphicOn.circleIntegrable_posLog_norm
    have hsum_int : CircleIntegrable (fun z ↦ ∑ a ∈ A, Real.posLog ‖f z - a‖⁻¹) 0 r := by
      convert CircleIntegrable.sum A hint_a using 1
      ext z; simp
    have hint_F : CircleIntegrable (fun z ↦ Real.posLog ‖F z‖) 0 r :=
      hF_mero.meromorphicOn.circleIntegrable_posLog_norm
    have hsum_avg : ∑ a ∈ A, proximity f a r =
        circleAverage (fun z ↦ ∑ a ∈ A, Real.posLog ‖f z - a‖⁻¹) 0 r := by
      simp only [proximity_coe]
      rw [← circleAverage_fun_sum hint_a]
    rw [hsum_avg, proximity_top, ← circleAverage_const C_sep 0 r,
      ← circleAverage_fun_add hint_F (circleIntegrable_const C_sep 0 r)]
    exact circleAverage_mono hsum_int (hint_F.add (circleIntegrable_const C_sep 0 r))
      fun z _ ↦ hC_sep (f z)
  have hFG : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * G :=
    (hf.deriv.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop_df u).mono
      fun z hz ↦ by
        simp only [F, G, Pi.mul_apply, Pi.inv_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        field_simp [hz]
  have hprox_F : proximity F ⊤ r ≤ proximity (deriv f) 0 r + proximity G ⊤ r := by
    rw [proximity_congr_codiscrete hFG (by linarith), ← proximity_inv]
    exact proximity_mul_top_le hf.deriv.inv hG_mero r
  have hprox_G : proximity G ⊤ r ≤
      ∑ a ∈ A, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r + Real.log (A.card : ℝ) := by
    have hG_eq : (∑ a ∈ A, fun z ↦ deriv f z / (f z - a)) = G := by ext z; simp [G]
    have h := proximity_sum_top_le A (fun a z ↦ deriv f z / (f z - a))
      (fun a _ ↦ hf.deriv.fun_div (hf.fun_sub (Meromorphic.const a))) r
    rw [hG_eq] at h
    simpa only [Finset.sum_apply, Pi.add_apply] using h
  have hfmt_df : proximity (deriv f) 0 r + logCounting (deriv f) 0 r ≤
      proximity (deriv f) ⊤ r + logCounting (deriv f) ⊤ r + C_df := by
    have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf.deriv (R := r))).1
    have hinv : characteristic (deriv f)⁻¹ ⊤ r =
        proximity (deriv f) 0 r + logCounting (deriv f) 0 r := by
      change proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r = _
      rw [proximity_inv, logCounting_inv]
    change -C_df ≤ (proximity (deriv f) ⊤ r + logCounting (deriv f) ⊤ r) -
      characteristic (deriv f)⁻¹ ⊤ r at h1
    linarith
  have hprox_df : proximity (deriv f) ⊤ r ≤
      proximity (fun z ↦ deriv f z / f z) ⊤ r + proximity f ⊤ r := by
    have hfac : deriv f =ᶠ[codiscrete ℂ] (fun z ↦ deriv f z / f z) * f :=
      (hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun u _ ↦ hntop_f u).mono
        fun z hz ↦ by simp only [Pi.mul_apply]; field_simp [hz]
    rw [proximity_congr_codiscrete hfac (by linarith)]
    exact proximity_mul_top_le (hf.deriv.div hf) hf r
  have hN_pole : logCounting (deriv f) ⊤ r - logCounting f ⊤ r = truncatedLogCounting f ⊤ r := by
    have h1 := logCounting_iteratedDeriv_top_eq hf 1 r
    rw [iteratedDeriv_one, Nat.cast_one, one_mul] at h1
    linarith
  have hN_ram : ∑ a ∈ A, logCounting f a r - logCounting (deriv f) 0 r =
      ∑ a ∈ A, truncatedLogCounting f a r - ramificationLogCounting f A r := by
    have h1 := congrFun (congrArg Function.locallyFinsuppWithin.logCounting
      (ramification_divisor_identity hf hne A)) r
    simp only [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply,
      logCounting_valueDivisor, logCounting_valueDivisor_truncate₁] at h1
    rw [← ramificationLogCounting_def] at h1
    exact h1
  have hT_eq : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  have hC_ge : C_raw ≤ max C_raw 0 := le_max_left _ _
  have _ : 0 ≤ Real.log (A.card : ℝ) := Real.log_nonneg hA_pos
  dsimp only [C_raw] at hC_ge
  linarith

/-- **Ramified Second Main Theorem**: for every non-constant meromorphic function `f : ℂ → ℂ` and
every nonempty finite set `A : Finset ℂ`, there exists a small error term `S` (`IsSmallError f S`)
such that eventually as `r → ∞`,
`(#A - 1) * T(r, f) ≤ N̄(r, ∞; f) + ∑ a ∈ A, N̄(r, a; f) - N̄₀(r, 0; f', A) + S(r)`. -/
theorem ramified_second_main_theorem {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (A : Finset ℂ) (hA : A.Nonempty) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      ((A.card : ℝ) - 1) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + ∑ a ∈ A, truncatedLogCounting f a r -
        ramificationTruncatedLogCounting f A r + S r := by
  obtain ⟨C, _, hquant⟩ := ramified_second_main_theorem_quantitative hf hne A hA
  let S : ℝ → ℝ := fun r ↦
    proximity (fun z ↦ deriv f z / f z) ⊤ r +
      (∑ a ∈ A, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r) + C
  have hS_a : ∀ a ∈ A,
      IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r) := by
    intro a _
    have hfa : Meromorphic (fun z ↦ f z - a) := hf.fun_sub (Meromorphic.const a)
    have hnea : ¬ ∃ w : ℂ, (fun z ↦ f z - a) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro ⟨w, hw⟩
      exact hne ⟨w + a, hw.mono fun z hz ↦ by dsimp at hz; linear_combination hz⟩
    have hda : (fun z ↦ deriv (fun u ↦ f u - a) z / (f z - a)) =
        fun z ↦ deriv f z / (f z - a) := by
      ext z; rw [deriv_sub_const]
    have hSa := proximity_deriv_div_isSmallError_of_not_const hfa hnea
    rw [hda] at hSa
    exact isSmallError_of_shift_const hf hne a hSa
  have hS : IsSmallError f S :=
    ((proximity_deriv_div_isSmallError_of_not_const hf hne).add
      (IsSmallError.sum A hS_a)).add (isSmallError_of_const_of_not_const hf hne C)
  refine ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have h1 := hquant r hr
  have hram := ramificationTruncatedLogCounting_le_ramificationLogCounting f A hr
  dsimp only [S]
  linarith

end RamifiedSMT

/-! ### Part 4: Zero-Order Picard–Hadamard Rigidity and Jacobi Zero-Order Entire Functions -/

section ZeroOrderRigidity

/-- **Zero-order Picard–Hadamard rigidity**: if `f : ℂ → ℂ` is meromorphic of Nevanlinna order `0`
and has trivial divisor (`divisor f univ = 0`), then `f` is codiscretely constant. -/
theorem exists_eventuallyEq_const_of_order_zero_divisor_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) (hdiv : divisor f Set.univ = 0) :
    ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  by_cases hntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤
  · have hord_zero : ∀ z : ℂ, meromorphicOrderAt f z = 0 := fun z ↦ by
      have hdz : divisor f univ z = 0 := by rw [hdiv]; rfl
      rw [hf.meromorphicOn.divisor_apply (mem_univ z)] at hdz
      cases h : meromorphicOrderAt f z with
      | top => exact absurd h (hntop z)
      | coe n =>
        simp only [h, WithTop.untop₀_coe] at hdz
        subst hdz; rfl
    set h : ℂ → ℂ := toMeromorphicNFOn f univ
    have hh_nf : MeromorphicNFOn h univ := meromorphicNFOn_toMeromorphicNFOn f univ
    have hfh : f =ᶠ[codiscrete ℂ] h := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    have hh_ord0 : ∀ z : ℂ, meromorphicOrderAt h z = 0 := fun z ↦ by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ z), hord_zero z]
    have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := fun z ↦ by
      rw [← (hh_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt, hh_ord0 z]
    have hh_diff : Differentiable ℂ h := fun z ↦ (hh_an z).differentiableAt
    have hh_ne : ∀ z : ℂ, h z ≠ 0 := fun z ↦ by
      have h1 := (hh_an z).meromorphicOrderAt_eq
      rw [hh_ord0 z] at h1
      have h2 : analyticOrderAt h z = 0 := by
        cases ha : analyticOrderAt h z with
        | top => simp [ha] at h1
        | coe n =>
          have hn : (n : ℤ) = 0 := WithTop.coe_eq_coe.mp (by simpa [ha] using h1.symm)
          have : n = 0 := Int.ofNat_eq_zero.mp hn
          subst this; rfl
      exact (hh_an z).analyticOrderAt_eq_zero.mp h2
    have hHasOrd_f : HasOrderLE f 0 :=
      (nevanlinnaOrder_le_coe_iff (σ := 0)).mp hord.le
    have hHasOrd_h : HasOrderLE h 0 := fun σ' hσ' ↦ by
      refine (hHasOrd_f σ' hσ').congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      exact characteristic_congr_codiscrete hfh (by linarith)
    have hOrder_h : TauCeti.OrderLE h 0 := (hasOrderLE_iff_orderLE hh_diff le_rfl).mp hHasOrd_h
    have hU_sc : IsSimplyConnected (univ : Set ℂ) := by
      have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨g, hg_diffOn, hgh⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hU_sc isOpen_univ
      hh_diff.differentiableOn (by rintro ⟨z, -, hz⟩; exact hh_ne z hz)
    have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp hg_diffOn
    have hcexp_eq : (fun z ↦ Complex.exp (g z)) = h := funext fun z ↦ hgh (mem_univ z)
    have hg_bigO : g =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ) := by
      refine hg_diff.isBigO_of_cexp_isBigO (p := 1 / 2) (by norm_num) ?_
      rw [hcexp_eq]
      exact hOrder_h.isBigO (by norm_num)
    have hrpow_o : (fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ)) =o[cobounded ℂ] (fun z : ℂ ↦ z ^ (0 + 1)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have ht : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (-(1 / 2 : ℝ))) (cobounded ℂ) (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_norm_cobounded_atTop
      filter_upwards [eventually_cobounded_le_norm 1,
        ht.eventually (Iio_mem_nhds hc)] with z hz1 hzc
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
      rw [zero_add, pow_one, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
      have hmul : ‖z‖ ^ (1 / 2 : ℝ) = ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖z‖ := by
        rw [← Real.rpow_add_one hz_pos.ne']; norm_num
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hzc.le hz_pos.le
    obtain ⟨p, hp_deg, hgp⟩ := hg_diff.exists_eq_polynomial_eval_of_isLittleO_pow
      (hg_bigO.trans_isLittleO hrpow_o)
    have hp_const : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp_deg
    refine ⟨Complex.exp (p.coeff 0), hfh.mono fun z hz ↦ ?_⟩
    rw [hz, ← hgh (mem_univ z), Function.comp_apply, hgp, hp_const]
    simp
  · push Not at hntop
    exact ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop⟩

/-- **Zero-order Picard theorem for entire functions**: an entire function of Nevanlinna order `0`
that omits a finite complex value `a` is constant. -/
theorem exists_eq_const_of_differentiable_order_zero_omits {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : nevanlinnaOrder f = 0) {a : ℂ} (hom : ∀ z : ℂ, f z ≠ a) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c := by
  let h : ℂ → ℂ := fun z ↦ f z - a
  have hh_diff : Differentiable ℂ h := hf.sub (differentiable_const a)
  have hh_an : AnalyticOnNhd ℂ h univ := hh_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hh_mero : Meromorphic h := fun z ↦ (hh_an z trivial).meromorphicAt
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hh_ord : nevanlinnaOrder h = 0 := by
    have hconst_ord : nevanlinnaOrder (fun _ : ℂ ↦ a) = 0 := by
      have hP : (Polynomial.C a).eval = fun _ : ℂ ↦ a := by ext z; simp
      rw [← hP]; exact nevanlinnaOrder_polynomial_eval (Polynomial.C a)
    have hle : nevanlinnaOrder h ≤ max (nevanlinnaOrder f) (nevanlinnaOrder (fun _ : ℂ ↦ a)) :=
      nevanlinnaOrder_sub_le hf_mero (Meromorphic.const a)
    rw [hord, hconst_ord, max_self] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hh_div : divisor h univ = 0 := by
    ext z
    rw [hh_mero.meromorphicOn.divisor_apply (mem_univ z),
      (hh_an z trivial).meromorphicOrderAt_eq,
      (hh_an z trivial).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (hom z))]
    simp
  obtain ⟨c₀, hc₀⟩ := exists_eventuallyEq_const_of_order_zero_divisor_eq_zero hh_mero hh_ord hh_div
  refine ⟨c₀ + a, fun z ↦ ?_⟩
  have hlim1 : Tendsto h (𝓝[≠] z) (𝓝 (h z)) :=
    hh_diff.continuous.continuousAt.continuousWithinAt.tendsto
  have hlim2 : Tendsto h (𝓝[≠] z) (𝓝 c₀) := by
    have hz : h =ᶠ[𝓝[≠] z] fun _ ↦ c₀ := mem_codiscrete_iff_forall_mem_nhdsNE.mp hc₀ z
    exact tendsto_const_nhds.congr' hz.symm
  have hhz : h z = c₀ := tendsto_nhds_unique hlim1 hlim2
  dsimp only [h] at hhz
  linear_combination hhz

/-- Lacunary Jacobi-type entire function of order `0` and `d`-fold rotational symmetry:
`jacobiZeroOrder d z = ∑' n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)`. -/
noncomputable def jacobiZeroOrder (d : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)

/-- Definitional formula for `ValueDistribution.jacobiZeroOrder`. -/
theorem jacobiZeroOrder_def (d : ℕ) (z : ℂ) :
    jacobiZeroOrder d z = ∑' n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n) := by
  rfl

private lemma jacobiZeroOrder_term_le (d : ℕ) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ((2 : ℝ) ^ (n ^ 2))⁻¹ * R ^ (d * n) ≤
      (2⁻¹ : ℝ) ^ n * Real.exp ((d * Real.log R + Real.log 2) ^ 2 / (4 * Real.log 2)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlhs_pos : 0 < ((2 : ℝ) ^ (n ^ 2))⁻¹ * R ^ (d * n) := by positivity
  have hrhs_pos : 0 < (2⁻¹ : ℝ) ^ n *
      Real.exp ((d * Real.log R + Real.log 2) ^ 2 / (4 * Real.log 2)) := by positivity
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_inv, Real.log_exp]
  push_cast
  have hsq : 0 ≤ (2 * (n : ℝ) * Real.log 2 - ((d : ℝ) * Real.log R + Real.log 2)) ^ 2 :=
    sq_nonneg _
  have hle : (n : ℝ) * ((d : ℝ) * Real.log R + Real.log 2) - (n : ℝ) ^ 2 * Real.log 2 ≤
      ((d : ℝ) * Real.log R + Real.log 2) ^ 2 / (4 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log 2)]
    nlinarith
  nlinarith

private lemma summable_jacobiZeroOrder_majorant (d : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Summable fun n : ℕ ↦ ((2 : ℝ) ^ (n ^ 2))⁻¹ * R ^ (d * n) := by
  have hgeom : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using summable_geometric_two
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (jacobiZeroOrder_term_le d hR)
    (hgeom.mul_right _)

private lemma norm_jacobiZeroOrder_le (d : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖jacobiZeroOrder d z‖ ≤
      2 * Real.exp ((d * Real.log ‖z‖ + Real.log 2) ^ 2 / (4 * Real.log 2)) := by
  have hR_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hterm : ∀ n : ℕ, ‖((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)‖ =
      ((2 : ℝ) ^ (n ^ 2))⁻¹ * ‖z‖ ^ (d * n) := fun n ↦ by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_pow]
  have hmaj : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (n ^ 2))⁻¹ * ‖z‖ ^ (d * n) :=
    summable_jacobiZeroOrder_majorant d hz
  have hnorm_sum : Summable fun n : ℕ ↦ ‖((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)‖ := by
    simpa only [hterm] using hmaj
  have hgeom : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using summable_geometric_two
  rw [jacobiZeroOrder_def]
  calc ‖∑' n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)‖
      ≤ ∑' n : ℕ, ‖((2 : ℂ) ^ (n ^ 2))⁻¹ * z ^ (d * n)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ, ((2 : ℝ) ^ (n ^ 2))⁻¹ * ‖z‖ ^ (d * n) := by simp_rw [hterm]
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ n *
          Real.exp ((d * Real.log ‖z‖ + Real.log 2) ^ 2 / (4 * Real.log 2)) :=
        hmaj.tsum_le_tsum (jacobiZeroOrder_term_le d hz) (hgeom.mul_right _)
    _ = (∑' n : ℕ, (2⁻¹ : ℝ) ^ n) *
          Real.exp ((d * Real.log ‖z‖ + Real.log 2) ^ 2 / (4 * Real.log 2)) := tsum_mul_right
    _ = 2 * Real.exp ((d * Real.log ‖z‖ + Real.log 2) ^ 2 / (4 * Real.log 2)) := by
        rw [show (∑' n : ℕ, (2⁻¹ : ℝ) ^ n) = 2 by simpa [one_div] using tsum_geometric_two]

/-- For every `d : ℕ`, `jacobiZeroOrder d` is an entire function. -/
theorem differentiable_jacobiZeroOrder (d : ℕ) : Differentiable ℂ (jacobiZeroOrder d) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z₀]
  have hdiffOn : DifferentiableOn ℂ (jacobiZeroOrder d) (ball 0 R) := by
    have hfun : jacobiZeroOrder d = fun w ↦ ∑' n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * w ^ (d * n) := by
      ext w; exact jacobiZeroOrder_def d w
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_jacobiZeroOrder_majorant d hR1)
      (fun n ↦ by fun_prop) isOpen_ball fun n w hw ↦ ?_
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR (d * n)) (by positivity)
  exact hdiffOn.differentiableAt (isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith))

/-- For every `d : ℕ`, `jacobiZeroOrder d` is meromorphic on `ℂ`. -/
theorem meromorphic_jacobiZeroOrder (d : ℕ) : Meromorphic (jacobiZeroOrder d) :=
  fun z ↦ (((differentiable_jacobiZeroOrder d).differentiableOn.analyticOnNhd isOpen_univ)
    z trivial).meromorphicAt

/-- `jacobiZeroOrder d` is invariant under multiplication of the argument by any `d`-th root of
unity `ζ`. -/
theorem jacobiZeroOrder_mul_root {d : ℕ} {ζ : ℂ} (hζ : ζ ^ d = 1) (z : ℂ) :
    jacobiZeroOrder d (ζ * z) = jacobiZeroOrder d z := by
  rw [jacobiZeroOrder_def, jacobiZeroOrder_def]
  congr 1
  ext n
  rw [mul_pow, pow_mul, hζ, one_pow, one_mul]

/-- For every `d : ℕ`, `jacobiZeroOrder d` has Nevanlinna order `0`. -/
theorem nevanlinnaOrder_jacobiZeroOrder (d : ℕ) : nevanlinnaOrder (jacobiZeroOrder d) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine (nevanlinnaOrder_le_coe_iff (σ := 0)).mpr
    ((hasOrderLE_iff_orderLE (differentiable_jacobiZeroOrder d) le_rfl).mpr
      (TauCeti.orderLE_def.mpr fun A' hA' ↦ ?_))
  have hlog_o : (fun r : ℝ ↦ Real.log r) =o[atTop] fun r : ℝ ↦ r ^ (A' / 2) :=
    isLittleO_log_rpow_atTop (half_pos hA')
  have hconst_o : (fun _ : ℝ ↦ Real.log 2) =o[atTop] fun r : ℝ ↦ r ^ (A' / 2) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_rpow_atTop (half_pos hA'))))
  have hlin_o : (fun r : ℝ ↦ (d : ℝ) * Real.log r + Real.log 2) =o[atTop]
      fun r : ℝ ↦ r ^ (A' / 2) := (hlog_o.const_mul_left (d : ℝ)).add hconst_o
  have hsq_o : (fun r : ℝ ↦ ((d : ℝ) * Real.log r + Real.log 2) ^ 2 / (4 * Real.log 2)) =o[atTop]
      fun r : ℝ ↦ r ^ A' := by
    have hmul := (hlin_o.mul hlin_o).const_mul_left (4 * Real.log 2)⁻¹
    refine hmul.congr' (Eventually.of_forall fun r ↦ by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_add hr, add_halves]
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_cobounded_le_norm 1,
    tendsto_norm_cobounded_atTop.eventually (hsq_o.bound zero_lt_one)] with z hz1 hzb
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_le : ((d : ℝ) * Real.log ‖z‖ + Real.log 2) ^ 2 / (4 * Real.log 2) ≤ ‖z‖ ^ A' := by
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)),
      Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le A'), one_mul] at hzb
    exact hzb
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (norm_jacobiZeroOrder_le d hz1).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two)

/-- For every `d ≥ 1`, `jacobiZeroOrder d` is transcendental meromorphic. -/
theorem isTranscendental_jacobiZeroOrder {d : ℕ} (hd : 1 ≤ d) :
    IsTranscendental (jacobiZeroOrder d) := by
  have hdiff := differentiable_jacobiZeroOrder d
  have hmero := meromorphic_jacobiZeroOrder d
  have hterm_lower : ∀ (m : ℕ) {r : ℝ}, 2 ≤ r →
      (d * m : ℝ) * Real.log r - ((m ^ 2 + d * m : ℕ) : ℝ) * Real.log 2 ≤
        3 * characteristic (jacobiZeroOrder d) ⊤ r := by
    intro m r hr2
    have hr_pos : 0 < r := by linarith
    set x : ℝ := r / 2
    have hx1 : 1 ≤ x := by dsimp [x]; linarith
    have hx_pos : 0 < x := zero_lt_one.trans_le hx1
    set w : ℂ := (x : ℂ)
    have hw_norm : ‖w‖ = x := by
      simp only [w, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hmaj : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (n ^ 2))⁻¹ * x ^ (d * n) :=
      summable_jacobiZeroOrder_majorant d hx1
    have hre_eq : (jacobiZeroOrder d w).re = ∑' n : ℕ, ((2 : ℝ) ^ (n ^ 2))⁻¹ * x ^ (d * n) := by
      have hcast : ∀ n : ℕ, ((2 : ℂ) ^ (n ^ 2))⁻¹ * w ^ (d * n) =
          ((((2 : ℝ) ^ (n ^ 2))⁻¹ * x ^ (d * n) : ℝ) : ℂ) := fun n ↦ by
        simp [w]
      rw [jacobiZeroOrder_def]
      simp_rw [hcast]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    have hge_term : ((2 : ℝ) ^ (m ^ 2))⁻¹ * x ^ (d * m) ≤ ‖jacobiZeroOrder d w‖ := by
      calc ((2 : ℝ) ^ (m ^ 2))⁻¹ * x ^ (d * m)
          ≤ ∑' n : ℕ, ((2 : ℝ) ^ (n ^ 2))⁻¹ * x ^ (d * n) :=
            hmaj.le_tsum m fun _ _ ↦ by positivity
        _ = (jacobiZeroOrder d w).re := hre_eq.symm
        _ ≤ ‖jacobiZeroOrder d w‖ := Complex.re_le_norm _
    have hpos_term : 0 < ((2 : ℝ) ^ (m ^ 2))⁻¹ * x ^ (d * m) := by positivity
    have hlog_le : Real.log (((2 : ℝ) ^ (m ^ 2))⁻¹ * x ^ (d * m)) ≤
        Real.posLog ‖jacobiZeroOrder d w‖ :=
      (Real.log_le_log hpos_term hge_term).trans (by rw [Real.posLog]; exact le_max_right _ _)
    have hlog_eval : Real.log (((2 : ℝ) ^ (m ^ 2))⁻¹ * x ^ (d * m)) =
        (d * m : ℝ) * Real.log r - ((m ^ 2 + d * m : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow,
        show Real.log x = Real.log r - Real.log 2 from Real.log_div hr_pos.ne' two_ne_zero]
      push_cast; ring
    have hpj := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
      (by rw [hw_norm]; dsimp [x]; linarith)
    have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
      rw [hw_norm]; dsimp [x]; field_simp [hr_pos.ne']; ring
    rw [hratio] at hpj
    linarith
  have hT_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic (jacobiZeroOrder d) ⊤ r := by
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp ((1 + d + 1 : ℕ) * Real.log 2)))]
      with r hr
    have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
    have hlog_ge : ((1 + d + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hr)
    have h1 := hterm_lower 1 hr2
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    push_cast at h1 hlog_ge
    have hlog_pos : 0 < Real.log r := by nlinarith
    nlinarith
  refine ⟨hmero, hT_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ε)
  have hm_pos : 0 < (m : ℝ) := (by positivity : (0 : ℝ) < 6 / ε).trans hm
  set C_m : ℝ := ((m ^ 2 + d * m : ℕ) : ℝ) * Real.log 2
  have hCm_nn : 0 ≤ C_m := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  refine ⟨max 2 (Real.exp (2 * C_m / (m : ℝ) + 1)), fun r hr ↦ ?_⟩
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hlog_ge : 2 * C_m / (m : ℝ) + 1 ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hr)
  have hlog_pos : 0 < Real.log r := by
    have : 0 ≤ 2 * C_m / (m : ℝ) := by positivity
    linarith
  have hCm_le : C_m ≤ ((m : ℝ) / 2) * Real.log r := by
    have h1 : 2 * C_m / (m : ℝ) ≤ Real.log r := by linarith
    have h2 := (div_le_iff₀ hm_pos).mp h1
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm : (m : ℝ) ≤ (d : ℝ) * (m : ℝ) := le_mul_of_one_le_left hm_pos.le hd1
  have hlow := hterm_lower m hr2
  have hT_big : ((m : ℝ) / 6) * Real.log r ≤ characteristic (jacobiZeroOrder d) ⊤ r := by
    have hmul : (m : ℝ) * Real.log r ≤ (d : ℝ) * (m : ℝ) * Real.log r :=
      mul_le_mul_of_nonneg_right hdm hlog_pos.le
    dsimp only [C_m] at hCm_le
    linarith
  have hT_r_pos : 0 < characteristic (jacobiZeroOrder d) ⊤ r := by
    have : 0 < ((m : ℝ) / 6) * Real.log r := by positivity
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hT_r_pos.le),
    div_lt_iff₀ hT_r_pos]
  have hmε : 6 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  nlinarith

/-- For every `d ≥ 1`, `jacobiZeroOrder d` is not codiscretely constant. -/
theorem not_eventuallyEq_codiscrete_const_jacobiZeroOrder {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ w : ℂ, jacobiZeroOrder d =ᶠ[codiscrete ℂ] fun _ ↦ w :=
  (isTranscendental_jacobiZeroOrder hd).not_eventuallyEq_codiscrete_const

end ZeroOrderRigidity

end ValueDistribution
