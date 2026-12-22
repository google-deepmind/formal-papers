module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Polynomial.Order

/-!
# Nevanlinna Characteristic Bounds for Polynomial Compositions

This module proves the Jank–Volkmann characteristic comparison theorem for compositions
`z ↦ y (P.eval z)` of a meromorphic function `y : ℂ → ℂ` with a nonconstant complex polynomial
`P : Polynomial ℂ`, completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Asymptotic modulus bounds (`exists_norm_eval_bounds_of_natDegree_pos`)**: for any complex
   polynomial `P` of degree `d ≥ 1` and `d₁ < ‖P.leadingCoeff‖ < d₂`, eventually
   `d₁ * ‖z‖ ^ d ≤ ‖P.eval z‖ ≤ d₂ * ‖z‖ ^ d`.
2. **Zero multiplicity chain rule (`zeroMultiplicity_comp_polynomial_eq_mul`)**: for a meromorphic
   function `y` not eventually constant on `codiscrete ℂ` and `P` of degree `d ≥ 1`,
   `zeroMultiplicity (y ∘ P - a) z = zeroMultiplicity (y - a) (P.eval z) *
     (P - Polynomial.C (P.eval z)).rootMultiplicity z`.
3. **Unintegrated counting comparison (`unintegratedCounting_comp_polynomial_bounds`)**: for
   `0 < d₁ < ‖P.leadingCoeff‖ < d₂` and sufficiently large `t`,
   `d * n(d₁ t^d, (y - a)⁻¹) ≤ n(t, (y ∘ P - a)⁻¹) ≤ d * n(d₂ t^d, (y - a)⁻¹)`.
4. **Power-rescaled Stieltjes integral (`integral_unintegratedCounting_comp_pow_div`)**: for
   `d ≥ 1`, `c > 0`, and `0 < r₀ ≤ r`,
   `∫ t in r₀..r, d * n(c t^d, f) / t = N(c r^d, f) - N(c r₀^d, f)`.
5. **Integrated counting comparison (`logCounting_comp_polynomial_bounds`)**: integrating the
   unintegrated bounds yields two-sided bounds on `N(r, a, y ∘ P) - N(r₀, a, y ∘ P)` uniformly
   in `a : ℂ`.
6. **Jank–Volkmann characteristic bounds (`characteristic_comp_polynomial_bounds`)**: averaging
   over the unit circle via Cartan's identity gives constants `K₁, K₂ : ℝ` such that eventually
   `T(d₁ r^d, y) - K₁ ≤ T(r, y ∘ P) ≤ T(d₂ r^d, y) + K₂`.

## Main declarations

* `ValueDistribution.exists_norm_eval_bounds_of_natDegree_pos`
* `ValueDistribution.zeroMultiplicity_comp_polynomial_eq_mul`
* `ValueDistribution.unintegratedCounting_comp_polynomial_bounds`
* `ValueDistribution.integral_unintegratedCounting_comp_pow_div`
* `ValueDistribution.logCounting_comp_polynomial_bounds`
* `ValueDistribution.characteristic_comp_polynomial_bounds`
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Finset

namespace ValueDistribution

/-! ### Section 1: Asymptotic Modulus Bounds for Complex Polynomials -/

/-- For a complex polynomial `P` of positive degree `d` and constants
`d₁ < ‖P.leadingCoeff‖ < d₂`, the modulus `‖P.eval z‖` satisfies
`d₁ * ‖z‖ ^ d ≤ ‖P.eval z‖ ≤ d₂ * ‖z‖ ^ d` for all sufficiently large `‖z‖`. -/
theorem exists_norm_eval_bounds_of_natDegree_pos {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {d₁ d₂ : ℝ} (hd₁ : d₁ < ‖P.leadingCoeff‖) (hd₂ : ‖P.leadingCoeff‖ < d₂) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      d₁ * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ ∧ ‖P.eval z‖ ≤ d₂ * ‖z‖ ^ P.natDegree := by
  set d := P.natDegree
  let S : ℝ := ∑ i ∈ Finset.range d, ‖P.coeff i‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ : ℝ := min (‖P.leadingCoeff‖ - d₁) (d₂ - ‖P.leadingCoeff‖)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hd₁) (sub_pos.mpr hd₂)
  refine ⟨max 1 (S / δ), le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (S / δ)).trans hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hz_sd : S / δ ≤ ‖z‖ := (le_max_right 1 (S / δ)).trans hz
  have hS_le : S ≤ δ * ‖z‖ := by
    have h := (div_le_iff₀ hδ_pos).mp hz_sd
    linarith
  have heval : P.eval z = P.leadingCoeff * z ^ d + ∑ i ∈ Finset.range d, P.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
  let rest : ℂ := ∑ i ∈ Finset.range d, P.coeff i * z ^ i
  have hrest : ‖rest‖ ≤ S * ‖z‖ ^ (d - 1) := by
    calc ‖rest‖
        ≤ ∑ i ∈ Finset.range d, ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.range d, ‖P.coeff i‖ * ‖z‖ ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hid) (norm_nonneg _)
      _ = S * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hpow : ‖z‖ * ‖z‖ ^ (d - 1) = ‖z‖ ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hrest_le : ‖rest‖ ≤ δ * ‖z‖ ^ d := by
    calc ‖rest‖ ≤ S * ‖z‖ ^ (d - 1) := hrest
      _ ≤ (δ * ‖z‖) * ‖z‖ ^ (d - 1) := mul_le_mul_of_nonneg_right hS_le (by positivity)
      _ = δ * (‖z‖ * ‖z‖ ^ (d - 1)) := by ring
      _ = δ * ‖z‖ ^ d := by rw [hpow]
  have hlead_norm : ‖P.leadingCoeff * z ^ d‖ = ‖P.leadingCoeff‖ * ‖z‖ ^ d := by
    rw [norm_mul, norm_pow]
  have hδ1 : δ ≤ ‖P.leadingCoeff‖ - d₁ := min_le_left _ _
  have hδ2 : δ ≤ d₂ - ‖P.leadingCoeff‖ := min_le_right _ _
  constructor
  · have htri : ‖P.leadingCoeff * z ^ d‖ - ‖rest‖ ≤ ‖P.eval z‖ := by
      have h1 : ‖P.leadingCoeff * z ^ d‖ ≤ ‖P.eval z‖ + ‖rest‖ := by
        calc ‖P.leadingCoeff * z ^ d‖ = ‖P.eval z - rest‖ := by rw [heval, add_sub_cancel_right]
          _ ≤ ‖P.eval z‖ + ‖rest‖ := norm_sub_le _ _
      linarith
    have hpow_nn : 0 ≤ ‖z‖ ^ d := by positivity
    have hmul : d₁ * ‖z‖ ^ d ≤ (‖P.leadingCoeff‖ - δ) * ‖z‖ ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    rw [hlead_norm] at htri
    linarith
  · have htri : ‖P.eval z‖ ≤ ‖P.leadingCoeff * z ^ d‖ + ‖rest‖ := by
      rw [heval]; exact norm_add_le _ _
    have hpow_nn : 0 ≤ ‖z‖ ^ d := by positivity
    have hmul : (‖P.leadingCoeff‖ + δ) * ‖z‖ ^ d ≤ d₂ * ‖z‖ ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    rw [hlead_norm] at htri
    linarith

/-! ### Section 2: Zero Multiplicity Chain Rule for Polynomial Compositions -/

private lemma meromorphic_comp_poly {y : ℂ → ℂ} (hy : Meromorphic y) (P : Polynomial ℂ) :
    Meromorphic (fun z ↦ y (P.eval z)) := fun z ↦
  (hy (P.eval z)).comp_analyticAt (g := P.eval)
    ((P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z))

private lemma not_eventuallyConst_polynomial_eval {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    (z : ℂ) : ¬ EventuallyConst P.eval (𝓝 z) := by
  intro hc
  rw [eventuallyConst_iff_exists_eventuallyEq] at hc
  obtain ⟨c, hc⟩ := hc
  have hcz : P.eval z = c := hc.self_of_nhds
  let Q : Polynomial ℂ := P - Polynomial.C (P.eval z)
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  have hQev : Q.eval =ᶠ[𝓝 z] 0 := hc.mono fun u hu ↦ by
    simp [Q, Polynomial.eval_sub, Polynomial.eval_C, hu, hcz]
  have htop : analyticOrderAt Q.eval z = ⊤ := analyticOrderAt_eq_top.mpr hQev
  rw [Polynomial.analyticOrderAt_eval hQne z] at htop
  exact ENat.natCast_ne_top _ htop

/-- Zero multiplicity chain rule for compositions with nonconstant complex polynomials: for a
meromorphic function `y : ℂ → ℂ` not eventually constant on `codiscrete ℂ` and a polynomial `P`
of degree `≥ 1`, the zero multiplicity of `y ∘ P - a` at `z` equals the zero multiplicity of
`y - a` at `P.eval z` times the root multiplicity of `P - C (P.eval z)` at `z`. -/
theorem zeroMultiplicity_comp_polynomial_eq_mul {y : ℂ → ℂ} (hy : Meromorphic y)
    (hnc : ¬ ∃ c : ℂ, y =ᶠ[codiscrete ℂ] fun _ ↦ c) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    (a z : ℂ) :
    zeroMultiplicity (fun u ↦ y (P.eval u) - a) z =
      zeroMultiplicity (fun w ↦ y w - a) (P.eval z) *
        (P - Polynomial.C (P.eval z)).rootMultiplicity z := by
  let Q : Polynomial ℂ := P - Polynomial.C (P.eval z)
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  have hm_sub : Meromorphic (fun w ↦ y w - a) := fun w ↦ (hy w).sub (MeromorphicAt.const a w)
  have hm_comp : Meromorphic (fun u ↦ y (P.eval u) - a) := meromorphic_comp_poly hm_sub P
  have hord_ne_top : meromorphicOrderAt (fun w ↦ y w - a) (P.eval z) ≠ ⊤ := by
    intro htop
    have hev : (fun w ↦ y w - a) =ᶠ[codiscrete ℂ] 0 :=
      (hm_sub.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨P.eval z, htop⟩
    exact hnc ⟨a, hev.mono fun w hw ↦ sub_eq_zero.mp hw⟩
  have hP_an : AnalyticAt ℂ P.eval z :=
    (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hP_nc : ¬ EventuallyConst P.eval (𝓝 z) := not_eventuallyConst_polynomial_eval hdeg z
  have hQ_eq : (fun u : ℂ ↦ P.eval u - P.eval z) = Q.eval := by
    ext u
    simp [Q, Polynomial.eval_sub, Polynomial.eval_C]
  have hQ_ord : analyticOrderAt (fun u ↦ P.eval u - P.eval z) z =
      (Q.rootMultiplicity z : ENat) := by
    rw [hQ_eq]
    exact Polynomial.analyticOrderAt_eval hQne z
  set m : ℤ := (meromorphicOrderAt (fun w ↦ y w - a) (P.eval z)).untop₀
  have hm_eq : meromorphicOrderAt (fun w ↦ y w - a) (P.eval z) = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hord_ne_top).symm
  have hcomp_ord : meromorphicOrderAt (fun u ↦ y (P.eval u) - a) z =
      ((m * (Q.rootMultiplicity z : ℤ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((fun w ↦ y w - a) ∘ P.eval) z = _
    rw [(hm_sub (P.eval z)).meromorphicOrderAt_comp hP_an hP_nc, hm_eq, hQ_ord]
    simp
  rw [zeroMultiplicity_def, zeroMultiplicity_def,
    divisor_apply hm_comp.meromorphicOn (mem_univ z),
    divisor_apply hm_sub.meromorphicOn (mem_univ (P.eval z)), hcomp_ord, hm_eq]
  simp only [WithTop.untop₀_coe]
  by_cases hm0 : 0 ≤ m
  · have hm_nat : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm0).symm
    conv_lhs => rw [hm_nat]
    norm_cast
  · have hm_neg : m ≤ 0 := le_of_not_ge hm0
    have hprod_le : m * (Q.rootMultiplicity z : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hm_neg (Nat.cast_nonneg _)
    rw [Int.toNat_of_nonpos hprod_le, Int.toNat_of_nonpos hm_neg, zero_mul]

/-! ### Section 3: Unintegrated Counting Comparison -/

private lemma finite_poles_in_closedBall_poly (f : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : ℂ) |r| := closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
  linarith [hz.2]

private lemma unintegratedCounting_eq_sum_of_subset_poly (f : ℂ → ℂ) (r : ℝ) {s : Finset ℂ}
    (hs : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ s) :
    unintegratedCounting f r =
      ∑ z ∈ s, (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z := by
  classical
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset (fun w ↦ (poleMultiplicity f w : ℝ))
    (t := s.filter (· ∈ closedBall (0 : ℂ) r))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hs ⟨hz.1, Nat.pos_of_ne_zero (by exact_mod_cast Function.mem_support.mp hz.2)⟩, hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hmem : z ∈ closedBall (0 : ℂ) r <;> simp [Set.indicator, hmem]

private lemma sum_rootMultiplicity_sub_C_eq_natDegree (P : Polynomial ℂ) (w : ℂ) :
    ∑ z ∈ (P - Polynomial.C w).roots.toFinset, ((P - Polynomial.C w).rootMultiplicity z : ℝ) =
      (P.natDegree : ℝ) := by
  classical
  let Q : Polynomial ℂ := P - Polynomial.C w
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = P.natDegree := by
    rw [← hsplits.natDegree_eq_card_roots, hQdeg]
  have hnat : ∑ z ∈ Q.roots.toFinset, Q.rootMultiplicity z = P.natDegree := by
    calc ∑ z ∈ Q.roots.toFinset, Q.rootMultiplicity z
        = ∑ z ∈ Q.roots.toFinset, Q.roots.count z := by
          refine Finset.sum_congr rfl fun z _ ↦ (Polynomial.count_roots Q).symm
      _ = Q.roots.card := Multiset.toFinset_sum_count_eq Q.roots
      _ = P.natDegree := hcard
  exact_mod_cast hnat

private lemma mem_roots_toFinset_sub_C_iff {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    (w z : ℂ) : z ∈ (P - Polynomial.C w).roots.toFinset ↔ P.eval z = w := by
  let Q : Polynomial ℂ := P - Polynomial.C w
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]

/-- Two-sided unintegrated counting function bounds under composition with a nonconstant complex
polynomial `P`: for `0 < d₁ < ‖P.leadingCoeff‖ < d₂`, there exists `r₀ ≥ 1` such that for all
`t ≥ r₀` and all `a : ℂ`,
`(P.natDegree : ℝ) * n(d₁ t^d, (y - a)⁻¹) ≤ n(t, (y ∘ P - a)⁻¹) ≤
  (P.natDegree : ℝ) * n(d₂ t^d, (y - a)⁻¹)`. -/
theorem unintegratedCounting_comp_polynomial_bounds {y : ℂ → ℂ} (hy : Meromorphic y)
    (hnc : ¬ ∃ c : ℂ, y =ᶠ[codiscrete ℂ] fun _ ↦ c) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁ : d₁ < ‖P.leadingCoeff‖) (hd₂ : ‖P.leadingCoeff‖ < d₂) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ t : ℝ, r₀ ≤ t → ∀ a : ℂ,
      (P.natDegree : ℝ) * unintegratedCounting (fun w ↦ (y w - a)⁻¹) (d₁ * t ^ P.natDegree) ≤
        unintegratedCounting (fun z ↦ (y (P.eval z) - a)⁻¹) t ∧
      unintegratedCounting (fun z ↦ (y (P.eval z) - a)⁻¹) t ≤
        (P.natDegree : ℝ) * unintegratedCounting (fun w ↦ (y w - a)⁻¹) (d₂ * t ^ P.natDegree) := by
  classical
  set d := P.natDegree
  obtain ⟨Rstar, hRstar1, hRstar⟩ := exists_norm_eval_bounds_of_natDegree_pos hdeg hd₁ hd₂
  let Mstar : ℝ := ∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖ * Rstar ^ i
  have hMstar_nn : 0 ≤ Mstar := Finset.sum_nonneg fun i _ ↦ by positivity
  have hMstar_bound : ∀ z : ℂ, ‖z‖ ≤ Rstar → ‖P.eval z‖ ≤ Mstar := fun z hz ↦ by
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (d + 1), P.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖P.coeff i‖ * Rstar ^ i := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz i) (norm_nonneg _)
  let r₀ : ℝ := max Rstar ((Mstar + 1) / d₁)
  have hr₀_ge_R : Rstar ≤ r₀ := le_max_left _ _
  have hr₀1 : 1 ≤ r₀ := hRstar1.trans hr₀_ge_R
  have hr₀_M : Mstar < d₁ * r₀ ^ d := by
    have h1 : (Mstar + 1) / d₁ ≤ r₀ := le_max_right _ _
    have h2 : Mstar + 1 ≤ d₁ * r₀ := by rwa [div_le_iff₀ hd₁0, mul_comm] at h1
    have hpow : r₀ ≤ r₀ ^ d := by
      calc r₀ = r₀ ^ 1 := (pow_one r₀).symm
        _ ≤ r₀ ^ d := pow_le_pow_right₀ hr₀1 hdeg
    have h3 : d₁ * r₀ ≤ d₁ * r₀ ^ d := mul_le_mul_of_nonneg_left hpow hd₁0.le
    linarith
  have hd₁_le_d₂ : d₁ ≤ d₂ := (hd₁.trans hd₂).le
  refine ⟨r₀, hr₀1, fun t ht a ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hr₀1) ht
  have ht_ge_R : Rstar ≤ t := hr₀_ge_R.trans ht
  let f_a : ℂ → ℂ := fun w ↦ y w - a
  let f_c : ℂ → ℂ := fun z ↦ y (P.eval z) - a
  let Rset : ℂ → Finset ℂ := fun w ↦ (P - Polynomial.C w).roots.toFinset
  have hRset_eval : ∀ w z : ℂ, z ∈ Rset w ↔ P.eval z = w := mem_roots_toFinset_sub_C_iff hdeg
  have hRset_sum : ∀ w : ℂ,
      ∑ z ∈ Rset w, ((P - Polynomial.C w).rootMultiplicity z : ℝ) = (d : ℝ) :=
    sum_rootMultiplicity_sub_C_eq_natDegree P
  constructor
  · -- Lower bound: d * n(d₁ t^d, (y - a)⁻¹) ≤ n(t, (y ∘ P - a)⁻¹)
    have hfin_y := finite_poles_in_closedBall_poly (fun w ↦ (f_a w)⁻¹) (d₁ * t ^ d)
    let W₁ : Finset ℂ := hfin_y.toFinset
    have hW₁_sum : unintegratedCounting (fun w ↦ (f_a w)⁻¹) (d₁ * t ^ d) =
        ∑ w ∈ W₁, (zeroMultiplicity f_a w : ℝ) := by
      rw [unintegratedCounting_eq_sum_of_subset_poly _ (d₁ * t ^ d)
        (fun w hw ↦ Finset.mem_coe.mpr (hfin_y.mem_toFinset.mpr hw))]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Set.indicator_of_mem (hfin_y.mem_toFinset.mp hw).1]
      change (poleMultiplicity (fun w ↦ f_a w)⁻¹ w : ℝ) = _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity]
    have hpre_mem : ∀ w ∈ W₁, ∀ z ∈ Rset w, z ∈ closedBall (0 : ℂ) t := by
      intro w hw z hz
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      push Not at hlt
      have hzR : Rstar ≤ ‖z‖ := ht_ge_R.trans hlt.le
      have hlow : d₁ * ‖z‖ ^ d ≤ ‖P.eval z‖ := (hRstar z hzR).1
      have hw_norm : ‖w‖ ≤ d₁ * t ^ d := by
        simpa [mem_closedBall_zero_iff] using (hfin_y.mem_toFinset.mp hw).1
      rw [(hRset_eval w z).mp hz] at hlow
      have hpow_lt : t ^ d < ‖z‖ ^ d := pow_lt_pow_left₀ hlt ht_pos.le (by omega)
      have hmul_lt : d₁ * t ^ d < d₁ * ‖z‖ ^ d := mul_lt_mul_of_pos_left hpow_lt hd₁0
      linarith
    have hdisj : (W₁ : Set ℂ).PairwiseDisjoint Rset := fun w₁ _ w₂ _ hne ↦
      Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne (((hRset_eval w₁ z).mp hz₁).symm.trans ((hRset_eval w₂ z).mp hz₂))
    have hfin_c := finite_poles_in_closedBall_poly (fun z ↦ (f_c z)⁻¹) t
    let A : Finset ℂ := W₁.biUnion Rset ∪ hfin_c.toFinset
    have hc_sum : unintegratedCounting (fun z ↦ (f_c z)⁻¹) t =
        ∑ z ∈ A, (closedBall (0 : ℂ) t).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
      rw [unintegratedCounting_eq_sum_of_subset_poly _ t
        (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_c.mem_toFinset.mpr hz)))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hmem : z ∈ closedBall (0 : ℂ) t
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        change (poleMultiplicity (fun z ↦ f_c z)⁻¹ z : ℝ) = _
        rw [poleMultiplicity_inv_eq_zeroMultiplicity]
      · simp [Set.indicator, hmem]
    rw [hW₁_sum, Finset.mul_sum]
    calc ∑ w ∈ W₁, (d : ℝ) * (zeroMultiplicity f_a w : ℝ)
        = ∑ w ∈ W₁, ∑ z ∈ Rset w, (zeroMultiplicity f_c z : ℝ) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← hRset_sum w, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hPz : P.eval z = w := (hRset_eval w z).mp hz
          have hzm := zeroMultiplicity_comp_polynomial_eq_mul hy hnc hdeg a z
          dsimp only [f_a, f_c]
          rw [hzm, hPz]
          push_cast
          ring
      _ = ∑ z ∈ W₁.biUnion Rset,
            (closedBall (0 : ℂ) t).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
          rw [← Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
          rw [Set.indicator_of_mem (hpre_mem w hw z hzw)]
      _ ≤ unintegratedCounting (fun z ↦ (f_c z)⁻¹) t := by
          rw [hc_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)
  · -- Upper bound: n(t, (y ∘ P - a)⁻¹) ≤ d * n(d₂ t^d, (y - a)⁻¹)
    have hfin_c := finite_poles_in_closedBall_poly (fun z ↦ (f_c z)⁻¹) t
    let Z : Finset ℂ := hfin_c.toFinset
    let W₂ : Finset ℂ := Z.image P.eval
    have hZ_sum : unintegratedCounting (fun z ↦ (f_c z)⁻¹) t =
        ∑ z ∈ Z, (zeroMultiplicity f_c z : ℝ) := by
      rw [unintegratedCounting_eq_sum_of_subset_poly _ t
        (fun z hz ↦ Finset.mem_coe.mpr (hfin_c.mem_toFinset.mpr hz))]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Set.indicator_of_mem (hfin_c.mem_toFinset.mp hz).1]
      change (poleMultiplicity (fun z ↦ f_c z)⁻¹ z : ℝ) = _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity]
    have hW₂_mem : ∀ w ∈ W₂, w ∈ closedBall (0 : ℂ) (d₂ * t ^ d) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [mem_closedBall_zero_iff]
      have hz_le : ‖z‖ ≤ t := by
        simpa [mem_closedBall_zero_iff] using (hfin_c.mem_toFinset.mp hz).1
      by_cases hzR : ‖z‖ ≤ Rstar
      · have h1 : ‖P.eval z‖ ≤ Mstar := hMstar_bound z hzR
        have hpow_le : r₀ ^ d ≤ t ^ d := pow_le_pow_left₀ (by linarith) ht d
        have h2 : d₁ * r₀ ^ d ≤ d₂ * t ^ d := by
          calc d₁ * r₀ ^ d ≤ d₁ * t ^ d := mul_le_mul_of_nonneg_left hpow_le hd₁0.le
            _ ≤ d₂ * t ^ d := mul_le_mul_of_nonneg_right hd₁_le_d₂ (by positivity)
        linarith
      · have h1 : ‖P.eval z‖ ≤ d₂ * ‖z‖ ^ d := (hRstar z (le_of_not_ge hzR)).2
        have h2 : d₂ * ‖z‖ ^ d ≤ d₂ * t ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le d) (by linarith)
        exact h1.trans h2
    have hfin_y := finite_poles_in_closedBall_poly (fun w ↦ (f_a w)⁻¹) (d₂ * t ^ d)
    let B : Finset ℂ := W₂ ∪ hfin_y.toFinset
    have hy_sum : unintegratedCounting (fun w ↦ (f_a w)⁻¹) (d₂ * t ^ d) =
        ∑ w ∈ B, (closedBall (0 : ℂ) (d₂ * t ^ d)).indicator
          (fun w ↦ (zeroMultiplicity f_a w : ℝ)) w := by
      rw [unintegratedCounting_eq_sum_of_subset_poly _ (d₂ * t ^ d)
        (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_y.mem_toFinset.mpr hw)))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hmem : w ∈ closedBall (0 : ℂ) (d₂ * t ^ d)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        change (poleMultiplicity (fun w ↦ f_a w)⁻¹ w : ℝ) = _
        rw [poleMultiplicity_inv_eq_zeroMultiplicity]
      · simp [Set.indicator, hmem]
    rw [hZ_sum]
    calc ∑ z ∈ Z, (zeroMultiplicity f_c z : ℝ)
        = ∑ w ∈ W₂, ∑ z ∈ Z.filter (fun z ↦ P.eval z = w), (zeroMultiplicity f_c z : ℝ) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun z hz ↦ Finset.mem_image_of_mem P.eval hz)]
      _ ≤ ∑ w ∈ W₂, (d : ℝ) * (zeroMultiplicity f_a w : ℝ) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hsub : Z.filter (fun z ↦ P.eval z = w) ⊆ Rset w := fun z hz ↦
            (hRset_eval w z).mpr (Finset.mem_filter.mp hz).2
          have hrew : ∑ z ∈ Z.filter (fun z ↦ P.eval z = w), (zeroMultiplicity f_c z : ℝ) =
              (zeroMultiplicity f_a w : ℝ) *
                ∑ z ∈ Z.filter (fun z ↦ P.eval z = w),
                  ((P - Polynomial.C w).rootMultiplicity z : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            have hPz : P.eval z = w := (Finset.mem_filter.mp hz).2
            have hzm := zeroMultiplicity_comp_polynomial_eq_mul hy hnc hdeg a z
            dsimp only [f_a, f_c]
            rw [hzm, hPz]
            push_cast
            rfl
          rw [hrew, mul_comm (d : ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ∑ z ∈ Z.filter (fun z ↦ P.eval z = w),
                ((P - Polynomial.C w).rootMultiplicity z : ℝ)
              ≤ ∑ z ∈ Rset w, ((P - Polynomial.C w).rootMultiplicity z : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
            _ = (d : ℝ) := hRset_sum w
      _ = (d : ℝ) * ∑ w ∈ W₂,
            (closedBall (0 : ℂ) (d₂ * t ^ d)).indicator
              (fun w ↦ (zeroMultiplicity f_a w : ℝ)) w := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun w hw ↦
            (Set.indicator_of_mem (hW₂_mem w hw) (fun w ↦ (zeroMultiplicity f_a w : ℝ))).symm
      _ ≤ (d : ℝ) * unintegratedCounting (fun w ↦ (f_a w)⁻¹) (d₂ * t ^ d) := by
          rw [hy_sum]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _)

/-! ### Section 4: Power-Rescaled Stieltjes Integral Identity -/

private lemma le_mul_pow_iff_rpow_le {a c t : ℝ} {d : ℕ} (ha : 0 ≤ a) (hc : 0 < c)
    (ht : 0 ≤ t) (hd : 1 ≤ d) :
    a ≤ c * t ^ d ↔ (a / c) ^ ((1 : ℝ) / d) ≤ t := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hac_nn : 0 ≤ a / c := div_nonneg ha hc.le
  rw [← div_le_iff₀' hc]
  constructor
  · intro h
    calc (a / c) ^ ((1 : ℝ) / d)
        ≤ (t ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hac_nn h (by positivity)
      _ = (t ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) := by rw [Real.rpow_natCast, one_div]
      _ = t := Real.rpow_rpow_inv ht hd_ne
  · intro h
    calc a / c = ((a / c) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) := (Real.rpow_inv_rpow hac_nn hd_ne).symm
      _ = ((a / c) ^ ((1 : ℝ) / d)) ^ (d : ℝ) := by rw [one_div]
      _ ≤ t ^ (d : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hac_nn _) h hd_pos.le
      _ = t ^ d := Real.rpow_natCast t d

private lemma eqOn_indicator_div_zero_poly {a α : ℝ} :
    (uIoo a (max a α)).EqOn (fun t : ℝ ↦ (if α ≤ t then (1 : ℝ) else 0) / t) (fun _ ↦ 0) := by
  intro x hx
  rw [uIoo_of_le (le_max_left a α)] at hx
  have hxα : ¬ α ≤ x := fun hαx ↦ by
    rcases le_total α a with h | h
    · linarith [max_eq_left h, hx.1, hx.2]
    · linarith [max_eq_right h, hx.2]
  simp [hxα]

private lemma intervalIntegrable_indicator_div_poly {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (if α ≤ t then (1 : ℝ) else 0) / t) volume a b := by
  by_cases hαb : α ≤ b
  · set m := max a α
    have hmb : m ≤ b := max_le hab hαb
    have hm_pos : 0 < m := ha.trans_le (le_max_left a α)
    exact ((intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
        eqOn_indicator_div_zero_poly.symm).trans
      ((ContinuousOn.intervalIntegrable fun x hx ↦
        (continuousAt_inv₀ (by rw [uIcc_of_le hmb] at hx; exact (hm_pos.trans_le hx.1).ne')
          ).continuousWithinAt).congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le hmb] at hx; simp [(le_max_right a α).trans hx.1.le, one_div])
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le hab] at hx; simp [show ¬ α ≤ x from fun h ↦ hαb (h.trans hx.2.le)]

private lemma intervalIntegral_indicator_div_poly {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hαb : α ≤ b) :
    ∫ t in a..b, (if α ≤ t then (1 : ℝ) else 0) / t = Real.log b - Real.log (max a α) := by
  have hb : 0 < b := ha.trans_le hab
  set m := max a α
  have hmb : m ≤ b := max_le hab hαb
  have hm_pos : 0 < m := ha.trans_le (le_max_left a α)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_indicator_div_poly ha (le_max_left a α))
      (intervalIntegrable_indicator_div_poly hm_pos hmb),
    intervalIntegral.integral_congr_uIoo eqOn_indicator_div_zero_poly,
    intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_uIoo (g := fun t : ℝ ↦ t⁻¹) fun t ht ↦ by
      rw [uIoo_of_le hmb] at ht; simp [(le_max_right a α).trans ht.1.le, one_div],
    integral_inv_of_pos hm_pos hb, Real.log_div hb.ne' hm_pos.ne']

/-- Power-rescaled Stieltjes integral identity: for `f : ℂ → ℂ`, `d ≥ 1`, `c > 0`, and
`0 < r₀ ≤ r`,
`∫ t in r₀..r, (d : ℝ) * unintegratedCounting f (c * t ^ d) / t =
  logCounting f ⊤ (c * r ^ d) - logCounting f ⊤ (c * r₀ ^ d)`. -/
theorem integral_unintegratedCounting_comp_pow_div (f : ℂ → ℂ) {d : ℕ} (hd : 1 ≤ d)
    {c r₀ r : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hrr₀ : r₀ ≤ r) :
    ∫ t in r₀..r, (d : ℝ) * unintegratedCounting f (c * t ^ d) / t =
      logCounting f ⊤ (c * r ^ d) - logCounting f ⊤ (c * r₀ ^ d) := by
  classical
  have hr : 0 < r := hr₀.trans_le hrr₀
  have hcr₀_pos : 0 < c * r₀ ^ d := by positivity
  have hcr₀_le : c * r₀ ^ d ≤ c * r ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hrr₀ d) hc.le
  rw [← integral_unintegratedCounting_div_eq_logCounting_sub f hcr₀_pos hcr₀_le]
  have hfin := finite_poles_in_closedBall_poly f (c * r ^ d)
  let S : Finset ℂ := hfin.toFinset
  have hsub_u : ∀ u ∈ uIcc (c * r₀ ^ d) (c * r ^ d),
      {z : ℂ | z ∈ closedBall (0 : ℂ) u ∧ 0 < poleMultiplicity f z} ⊆ S := fun u hu z hz ↦ by
    rw [uIcc_of_le hcr₀_le] at hu
    exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr
      ⟨closedBall_subset_closedBall hu.2 hz.1, hz.2⟩)
  have hcongr_rhs : (uIcc (c * r₀ ^ d) (c * r ^ d)).EqOn (fun u ↦ unintegratedCounting f u / u)
      (fun u ↦ ∑ z ∈ S, (poleMultiplicity f z : ℝ) *
        ((if ‖z‖ ≤ u then (1 : ℝ) else 0) / u)) := by
    intro u hu; dsimp only
    rw [unintegratedCounting_eq_sum_of_subset_poly f u (hsub_u u hu), Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ ↦ by
      by_cases hzu : ‖z‖ ≤ u <;> simp [Set.indicator, hzu, div_eq_mul_inv]
  have hcongr_lhs : (uIcc r₀ r).EqOn (fun t ↦ (d : ℝ) * unintegratedCounting f (c * t ^ d) / t)
      (fun t ↦ ∑ z ∈ S, ((d : ℝ) * (poleMultiplicity f z : ℝ)) *
        ((if (‖z‖ / c) ^ ((1 : ℝ) / d) ≤ t then (1 : ℝ) else 0) / t)) := by
    intro t ht; dsimp only
    rw [uIcc_of_le hrr₀] at ht
    have ht_pos : 0 < t := hr₀.trans_le ht.1
    have hct_mem : c * t ^ d ∈ uIcc (c * r₀ ^ d) (c * r ^ d) := by
      rw [uIcc_of_le hcr₀_le]
      exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le ht.1 d) hc.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 d) hc.le⟩
    rw [unintegratedCounting_eq_sum_of_subset_poly f (c * t ^ d) (hsub_u _ hct_mem),
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hiff : ‖z‖ ≤ c * t ^ d ↔ (‖z‖ / c) ^ ((1 : ℝ) / d) ≤ t :=
      le_mul_pow_iff_rpow_le (norm_nonneg z) hc ht_pos.le hd
    by_cases hzt : ‖z‖ ≤ c * t ^ d
    · have hα : (‖z‖ / c) ^ ((1 : ℝ) / d) ≤ t := hiff.mp hzt
      rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hzt),
        ite_eq_left_iff.mpr fun h ↦ absurd hα h]
      ring
    · have hα : ¬ (‖z‖ / c) ^ ((1 : ℝ) / d) ≤ t := fun h ↦ hzt (hiff.mpr h)
      rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff]),
        ite_eq_right_iff.mpr fun h ↦ absurd h hα]
      ring
  rw [intervalIntegral.integral_congr hcongr_lhs, intervalIntegral.integral_congr hcongr_rhs,
    intervalIntegral.integral_finsetSum fun z _ ↦
      (intervalIntegrable_indicator_div_poly (α := (‖z‖ / c) ^ ((1 : ℝ) / d)) hr₀ hrr₀).const_mul _,
    intervalIntegral.integral_finsetSum fun z _ ↦
      (intervalIntegrable_indicator_div_poly (α := ‖z‖) hcr₀_pos hcr₀_le).const_mul _]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz_le : ‖z‖ ≤ c * r ^ d := by
    simpa [mem_closedBall_zero_iff] using (hfin.mem_toFinset.mp hz).1
  set α : ℝ := (‖z‖ / c) ^ ((1 : ℝ) / d)
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (div_nonneg (norm_nonneg z) hc.le) _
  have hα_le : α ≤ r := (le_mul_pow_iff_rpow_le (norm_nonneg z) hc hr.le hd).mp hz_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_indicator_div_poly hr₀ hrr₀ hα_le,
    intervalIntegral_indicator_div_poly hcr₀_pos hcr₀_le hz_le]
  have hα_pow : c * α ^ d = ‖z‖ := by
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have h1 : α ^ d = ‖z‖ / c := by
      dsimp only [α]
      rw [← Real.rpow_natCast, one_div, Real.rpow_inv_rpow (div_nonneg (norm_nonneg z) hc.le) hd_ne]
    rw [h1, mul_div_cancel₀ _ hc.ne']
  have hmax : c * (max r₀ α) ^ d = max (c * r₀ ^ d) ‖z‖ := by
    rcases le_total r₀ α with h | h
    · rw [max_eq_right h, hα_pow]
      have hle : c * r₀ ^ d ≤ ‖z‖ := by
        rw [← hα_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le h d) hc.le
      rw [max_eq_right hle]
    · rw [max_eq_left h]
      have hle : ‖z‖ ≤ c * r₀ ^ d := by
        rw [← hα_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_nn h d) hc.le
      rw [max_eq_left hle]
  have hm_pos : 0 < max r₀ α := hr₀.trans_le (le_max_left _ _)
  have hlog_eq : Real.log (c * r ^ d) - Real.log (max (c * r₀ ^ d) ‖z‖) =
      (d : ℝ) * (Real.log r - Real.log (max r₀ α)) := by
    rw [← hmax, Real.log_mul hc.ne' (pow_ne_zero d hr.ne'),
      Real.log_mul hc.ne' (pow_ne_zero d hm_pos.ne'), Real.log_pow, Real.log_pow]
    ring
  rw [hlog_eq]
  ring

/-! ### Section 5: Integrated Counting and Characteristic Comparison -/

private lemma logCounting_sub_eq_top_inv_poly (f : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    logCounting f (a : WithTop ℂ) r = logCounting (fun w ↦ (f w - a)⁻¹) ⊤ r := by
  rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
  rfl

private lemma intervalIntegrable_unintegratedCounting_comp_pow_div (f : ℂ → ℂ) {d : ℕ}
    {c r₀ r : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hrr₀ : r₀ ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ (d : ℝ) * unintegratedCounting f (c * t ^ d) / t)
      volume r₀ r := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (d : ℝ) * unintegratedCounting f (c * t ^ d))
      (uIcc r₀ r) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rw [uIcc_of_le hrr₀] at ht₁ ht₂
    refine mul_le_mul_of_nonneg_left (unintegratedCounting_mono f ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr₀.le.trans ht₁.1) h12 d) hc.le
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc r₀ r) := fun x hx ↦ by
    rw [uIcc_of_le hrr₀] at hx
    exact (continuousAt_inv₀ (hr₀.trans_le hx.1).ne').continuousWithinAt
  simpa [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hinv

/-- Two-sided integrated counting function bounds under composition with a nonconstant complex
polynomial `P`: for `0 < d₁ < ‖P.leadingCoeff‖ < d₂`, there exists `r₀ ≥ 1` such that for all
`r ≥ r₀` and all `a : ℂ`,
`N(d₁ r^d, a, y) - N(d₁ r₀^d, a, y) ≤ N(r, a, y ∘ P) - N(r₀, a, y ∘ P) ≤
  N(d₂ r^d, a, y) - N(d₂ r₀^d, a, y)`. -/
theorem logCounting_comp_polynomial_bounds {y : ℂ → ℂ} (hy : Meromorphic y)
    (hnc : ¬ ∃ c : ℂ, y =ᶠ[codiscrete ℂ] fun _ ↦ c) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁ : d₁ < ‖P.leadingCoeff‖) (hd₂ : ‖P.leadingCoeff‖ < d₂) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ a : ℂ,
      logCounting y (a : WithTop ℂ) (d₁ * r ^ P.natDegree) -
          logCounting y (a : WithTop ℂ) (d₁ * r₀ ^ P.natDegree) ≤
        logCounting (fun z ↦ y (P.eval z)) (a : WithTop ℂ) r -
          logCounting (fun z ↦ y (P.eval z)) (a : WithTop ℂ) r₀ ∧
      logCounting (fun z ↦ y (P.eval z)) (a : WithTop ℂ) r -
          logCounting (fun z ↦ y (P.eval z)) (a : WithTop ℂ) r₀ ≤
        logCounting y (a : WithTop ℂ) (d₂ * r ^ P.natDegree) -
          logCounting y (a : WithTop ℂ) (d₂ * r₀ ^ P.natDegree) := by
  obtain ⟨r₀, hr₀1, hunint⟩ :=
    unintegratedCounting_comp_polynomial_bounds hy hnc hdeg hd₁0 hd₁ hd₂
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀1
  have hd₂0 : 0 < d₂ := hd₁0.trans (hd₁.trans hd₂)
  refine ⟨r₀, hr₀1, fun r hr a ↦ ?_⟩
  simp_rw [logCounting_sub_eq_top_inv_poly]
  let fy : ℂ → ℂ := fun w ↦ (y w - a)⁻¹
  let fc : ℂ → ℂ := fun z ↦ (y (P.eval z) - a)⁻¹
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting fc t / t) volume r₀ r := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc r₀ r) := fun x hx ↦ by
      rw [uIcc_of_le hr] at hx
      exact (hr₀_pos.trans_le hx.1).ne' |> continuousAt_inv₀ |>.continuousWithinAt
    simpa [div_eq_mul_inv] using ((unintegratedCounting_mono fc).monotoneOn
      (uIcc r₀ r)).intervalIntegrable.mul_continuousOn hinv
  have hint_l : IntervalIntegrable
      (fun t : ℝ ↦ (P.natDegree : ℝ) * unintegratedCounting fy (d₁ * t ^ P.natDegree) / t)
      volume r₀ r :=
    intervalIntegrable_unintegratedCounting_comp_pow_div fy hd₁0 hr₀_pos hr
  have hint_u : IntervalIntegrable
      (fun t : ℝ ↦ (P.natDegree : ℝ) * unintegratedCounting fy (d₂ * t ^ P.natDegree) / t)
      volume r₀ r :=
    intervalIntegrable_unintegratedCounting_comp_pow_div fy hd₂0 hr₀_pos hr
  constructor
  · rw [← integral_unintegratedCounting_comp_pow_div fy hdeg hd₁0 hr₀_pos hr,
      ← integral_unintegratedCounting_div_eq_logCounting_sub fc hr₀_pos hr]
    exact intervalIntegral.integral_mono_on hr hint_l hint_c fun t ht ↦
      div_le_div_of_nonneg_right (hunint t ht.1 a).1 (hr₀_pos.trans_le ht.1).le
  · rw [← integral_unintegratedCounting_comp_pow_div fy hdeg hd₂0 hr₀_pos hr,
      ← integral_unintegratedCounting_div_eq_logCounting_sub fc hr₀_pos hr]
    exact intervalIntegral.integral_mono_on hr hint_c hint_u fun t ht ↦
      div_le_div_of_nonneg_right (hunint t ht.1 a).2 (hr₀_pos.trans_le ht.1).le

private lemma polynomial_eval_surjective {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    Function.Surjective P.eval := fun w ↦ by
  let Q : Polynomial ℂ := P - Polynomial.C w
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q (by
    rw [Polynomial.degree_eq_natDegree hQne, hQdeg]
    exact_mod_cast (by omega : P.natDegree ≠ 0))
  exact ⟨z, by simpa [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
    sub_eq_zero] using hz⟩

private lemma comp_polynomial_eventuallyEq_codiscrete_const {y : ℂ → ℂ} {c : ℂ}
    (hy : y =ᶠ[codiscrete ℂ] fun _ ↦ c) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree) :
    (fun z ↦ y (P.eval z)) =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hP_an : AnalyticOnNhd ℂ P.eval univ :=
    P.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hP_nc : ∀ z ∈ (univ : Set ℂ), ¬ EventuallyConst P.eval (𝓝 z) := fun z _ ↦
    not_eventuallyConst_polynomial_eval hdeg z
  have himg : P.eval '' univ = univ :=
    Set.image_univ.trans (polynomial_eval_surjective hdeg).range_eq
  have hs : {w : ℂ | y w = c} ∈ codiscreteWithin (P.eval '' univ) := by
    rw [himg]
    exact hy
  exact hP_an.preimage_mem_codiscreteWithin hP_nc hs

/-- **Jank–Volkmann characteristic bounds for polynomial compositions** (1985, §14, Satz 14.1 &
Satz 14.4): for any meromorphic function `y : ℂ → ℂ`, complex polynomial `P` of degree `d ≥ 1`,
and `0 < d₁ < ‖P.leadingCoeff‖ < d₂`, there exist constants `K₁, K₂ : ℝ` such that eventually
as `r → ∞`,
`characteristic y ⊤ (d₁ * r ^ d) - K₁ ≤ characteristic (fun z ↦ y (P.eval z)) ⊤ r ≤
  characteristic y ⊤ (d₂ * r ^ d) + K₂`. -/
theorem characteristic_comp_polynomial_bounds
    {y : ℂ → ℂ} (hy : Meromorphic y) {P : Polynomial ℂ} (hdeg : 1 ≤ P.natDegree)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁ : d₁ < ‖P.leadingCoeff‖)
    (hd₂ : ‖P.leadingCoeff‖ < d₂) :
    ∃ K₁ K₂ : ℝ, ∀ᶠ r : ℝ in Filter.atTop,
      characteristic y ⊤ (d₁ * r ^ P.natDegree) - K₁ ≤
        characteristic (fun z ↦ y (P.eval z)) ⊤ r ∧
      characteristic (fun z ↦ y (P.eval z)) ⊤ r ≤
        characteristic y ⊤ (d₂ * r ^ P.natDegree) + K₂ := by
  have hd₂0 : 0 < d₂ := hd₁0.trans (hd₁.trans hd₂)
  by_cases hconst : ∃ c : ℂ, y =ᶠ[codiscrete ℂ] fun _ ↦ c
  · obtain ⟨c, hc⟩ := hconst
    have hc_comp : (fun z ↦ y (P.eval z)) =ᶠ[codiscrete ℂ] fun _ ↦ c :=
      comp_polynomial_eventuallyEq_codiscrete_const hc hdeg
    refine ⟨0, 0, Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩⟩
    have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
    have h1 : d₁ * r ^ P.natDegree ≠ 0 := by positivity
    have h2 : d₂ * r ^ P.natDegree ≠ 0 := by positivity
    rw [characteristic_congr_codiscrete hc h1, characteristic_congr_codiscrete hc h2,
      characteristic_congr_codiscrete hc_comp hr0, characteristic_const]
    simp
  · obtain ⟨r₀, hr₀1, hN⟩ := logCounting_comp_polynomial_bounds hy hconst hdeg hd₁0 hd₁ hd₂
    have hy_comp : Meromorphic (fun z ↦ y (P.eval z)) := meromorphic_comp_poly hy P
    obtain ⟨Cy, hCy⟩ := characteristic_top_eq_circleAverage_add_const hy
    obtain ⟨Cyp, hCyp⟩ := characteristic_top_eq_circleAverage_add_const hy_comp
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀1
    let K₁ : ℝ := characteristic y ⊤ (d₁ * r₀ ^ P.natDegree) -
      characteristic (fun z ↦ y (P.eval z)) ⊤ r₀
    let K₂ : ℝ := characteristic (fun z ↦ y (P.eval z)) ⊤ r₀ -
      characteristic y ⊤ (d₂ * r₀ ^ P.natDegree)
    refine ⟨K₁, K₂, Filter.eventually_atTop.mpr ⟨r₀, fun r hr ↦ ?_⟩⟩
    have hr_pos : 0 < r := hr₀_pos.trans_le hr
    have h1r : d₁ * r ^ P.natDegree ≠ 0 := by positivity
    have h1r₀ : d₁ * r₀ ^ P.natDegree ≠ 0 := by positivity
    have h2r : d₂ * r ^ P.natDegree ≠ 0 := by positivity
    have h2r₀ : d₂ * r₀ ^ P.natDegree ≠ 0 := by positivity
    have hint_y1 : CircleIntegrable (fun a : ℂ ↦
        logCounting y a (d₁ * r ^ P.natDegree) - logCounting y a (d₁ * r₀ ^ P.natDegree)) 0 1 :=
      (circleIntegrable_logCounting hy).sub (circleIntegrable_logCounting hy)
    have hint_y2 : CircleIntegrable (fun a : ℂ ↦
        logCounting y a (d₂ * r ^ P.natDegree) - logCounting y a (d₂ * r₀ ^ P.natDegree)) 0 1 :=
      (circleIntegrable_logCounting hy).sub (circleIntegrable_logCounting hy)
    have hint_yp : CircleIntegrable (fun a : ℂ ↦
        logCounting (fun z ↦ y (P.eval z)) a r -
          logCounting (fun z ↦ y (P.eval z)) a r₀) 0 1 :=
      (circleIntegrable_logCounting hy_comp).sub (circleIntegrable_logCounting hy_comp)
    have havg_y1 : circleAverage (fun a : ℂ ↦
        logCounting y a (d₁ * r ^ P.natDegree) - logCounting y a (d₁ * r₀ ^ P.natDegree)) 0 1 =
        characteristic y ⊤ (d₁ * r ^ P.natDegree) -
          characteristic y ⊤ (d₁ * r₀ ^ P.natDegree) := by
      rw [circleAverage_fun_sub (circleIntegrable_logCounting hy) (circleIntegrable_logCounting hy),
        hCy _ h1r, hCy _ h1r₀]
      ring
    have havg_y2 : circleAverage (fun a : ℂ ↦
        logCounting y a (d₂ * r ^ P.natDegree) - logCounting y a (d₂ * r₀ ^ P.natDegree)) 0 1 =
        characteristic y ⊤ (d₂ * r ^ P.natDegree) -
          characteristic y ⊤ (d₂ * r₀ ^ P.natDegree) := by
      rw [circleAverage_fun_sub (circleIntegrable_logCounting hy) (circleIntegrable_logCounting hy),
        hCy _ h2r, hCy _ h2r₀]
      ring
    have havg_yp : circleAverage (fun a : ℂ ↦
        logCounting (fun z ↦ y (P.eval z)) a r -
          logCounting (fun z ↦ y (P.eval z)) a r₀) 0 1 =
        characteristic (fun z ↦ y (P.eval z)) ⊤ r -
          characteristic (fun z ↦ y (P.eval z)) ⊤ r₀ := by
      rw [circleAverage_fun_sub (circleIntegrable_logCounting hy_comp)
          (circleIntegrable_logCounting hy_comp),
        hCyp r hr_pos.ne', hCyp r₀ hr₀_pos.ne']
      ring
    constructor
    · have hlow := circleAverage_mono hint_y1 hint_yp fun a _ ↦ (hN r hr a).1
      rw [havg_y1, havg_yp] at hlow
      dsimp only [K₁]
      linarith
    · have hupp := circleAverage_mono hint_yp hint_y2 fun a _ ↦ (hN r hr a).2
      rw [havg_yp, havg_y2] at hupp
      dsimp only [K₂]
      linarith

end ValueDistribution
